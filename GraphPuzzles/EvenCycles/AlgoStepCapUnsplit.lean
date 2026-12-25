module

public import GraphPuzzles.EvenCycles.AlgoRec3

@[expose] public section

/-!
# Step `cap`: computable restoration of Operation II (`HasECD.unsplit`)

In §6, Case 2 of the paper (with `D_L` even; `Cap8.case2_even_restore`), an even-cycle
decomposition of the reduced graph is turned into one of the original graph by
**Operation II** of LWCY21 read backwards (`HasECD.unsplit`, `Local.lean`). The vertex `x`
of the graph
`H₁ = (s(x,a), α₁+c) ::ₘ (s(x,b), β₁+c) ::ₘ (s(x,a'), γ) ::ₘ (s(x,b'), δ) ::ₘ R`
(with `x` not on `R`) has degree four, so exactly two cycles of a decomposition pass through
`x`, each through two of its four edges (`IsDecomp.deg_four`). The target graph is
`H₂ = (s(x,a), α₁) ::ₘ (s(x,b), β₁) ::ₘ (s(Y,a'), γ) ::ₘ (s(Y,b'), δ) ::ₘ (digon x Y c c + R)`:
the *A-edges* `xa, xb` lose the sign `c`, the *B-edges* `xa', xb'` move to the new vertex `Y`,
and the digon `xY` with both signs `c` is added. As in the proof of `HasECD.unsplit`:

* if one cycle contains both A-edges and the other both B-edges, the first gets `+ c` on its
  two edges at `x` (`modA`), the second passes through `Y` instead of `x` (`modB`), and the
  digon `[(x, c), (Y, c)]` is a further cycle;
* otherwise each of the two cycles contains one A-edge and one B-edge at `x`, and one edge
  `xY` of sign `c` is inserted into each of them between its A-edge (sign `+ c`) and its
  B-edge (now at `Y`): `modPA` if the A-edge precedes `x`, `modNA` if it follows `x`.

The program `unsplitOut` works on the step lists of the cycles. The two cycles through `x`
are the first two cycles of the list passing through `x` (`pickC`); each is rotated so that
`x` is its second vertex (`rot2`), so that its two edges at `x` are the previous edge
`prevE` and the next edge `nextE`, encoded as (neighbour, sign). Several of the four edges
at `x` may coincide as signed edges, so the A/B labelling is chosen once for both cycles
(`plan`): first by the pair of edges of the first cycle, then the second cycle takes the
A-edge that the first one left (`otherOf`). The output lists the two modified cycles, then
the digon (if it is added), then the other cycles, unchanged and in their order.
`unsplitOut_spec` proves that the result is an even-cycle decomposition of `H₂`, and
`unsplitOut_size` bounds its total length.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Unsplit

/-! ### Picking cycles -/

/-- The first entry satisfying `p`, and the list of the other entries. -/
def pickC {β : Type*} (p : β → Bool) : List β → Option (β × List β)
  | [] => none
  | a :: l => if p a then some (a, l) else (pickC p l).map fun q => (q.1, a :: q.2)

theorem pickC_some {β : Type*} {p : β → Bool} : ∀ {l : List β} {b : β} {l' : List β},
    pickC p l = some (b, l') → p b = true ∧ l.Perm (b :: l')
  | [], _, _, h => by simp [pickC] at h
  | a :: l, b, l', h => by
    unfold pickC at h
    split_ifs at h with ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, List.Perm.refl _⟩
    · cases hq : pickC p l with
      | none => simp [hq] at h
      | some q =>
        obtain ⟨b', l''⟩ := q
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := pickC_some hq
        exact ⟨h1, (h2.cons a).trans (List.Perm.swap b' a l'')⟩

theorem pickC_isSome {β : Type*} {p : β → Bool} : ∀ {l : List β} {b : β}, b ∈ l →
    p b = true → ∃ q, pickC p l = some q
  | [], _, hb, _ => by simp at hb
  | a :: l, b, hb, hpb => by
    unfold pickC
    split_ifs with ha
    · exact ⟨_, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hpb ha
      · obtain ⟨q, hq⟩ := pickC_isSome hb hpb
        exact ⟨_, by rw [hq]; rfl⟩

theorem pickC_map {β γ : Type*} (f : β → γ) (p : γ → Bool) : ∀ l : List β,
    pickC p (l.map f) = (pickC (p ∘ f) l).map fun q => (f q.1, q.2.map f)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, pickC, Function.comp_apply]
    split_ifs with h
    · rfl
    · rw [pickC_map f p l, Option.map_map, Option.map_map]
      rfl

theorem pickC_cycles {p : List (ℕ × F₂) → Bool} {cs : List (SCycle ℕ)}
    {l : List (ℕ × F₂)} {o' : List (List (ℕ × F₂))}
    (h : pickC p (cs.map SCycle.steps) = some (l, o')) :
    ∃ (c : SCycle ℕ) (cs' : List (SCycle ℕ)), c.steps = l ∧ cs'.map SCycle.steps = o' ∧
      p c.steps = true ∧ cs.Perm (c :: cs') := by
  rw [pickC_map] at h
  cases hq : pickC (p ∘ SCycle.steps) cs with
  | none => rw [hq] at h; simp at h
  | some q =>
    obtain ⟨c, cs'⟩ := q
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := pickC_some hq
    exact ⟨c, cs', h.1, h.2, h1, h2⟩

/-- Does the cycle pass through `x`. -/
def hasX (x : ℕ) (l : List (ℕ × F₂)) : Bool := decide (x ∈ l.map Prod.fst)

theorem hasX_iff (c : SCycle ℕ) (x : ℕ) : hasX x c.steps = true ↔ x ∈ c.verts := by
  simp [hasX, SCycle.verts]

/-! ### Rotating `x` to the second position -/

/-- Split a step list at its first step at `x`: `l = l₁ ++ (x, s) :: l₂`. -/
def splitX (x : ℕ) : List (ℕ × F₂) → Option (List (ℕ × F₂) × F₂ × List (ℕ × F₂))
  | [] => none
  | p :: l => if p.1 = x then some ([], p.2, l) else (splitX x l).map fun t => (p :: t.1, t.2)

theorem splitX_spec {x : ℕ} : ∀ {l l₁ : List (ℕ × F₂)} {s : F₂} {l₂ : List (ℕ × F₂)},
    splitX x l = some (l₁, s, l₂) → l = l₁ ++ (x, s) :: l₂
  | [], _, _, _, h => by simp [splitX] at h
  | p :: l, l₁, s, l₂, h => by
    unfold splitX at h
    split_ifs at h with hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨p1, p2⟩ := p
      simp only at hp
      subst hp
      rfl
    · cases hq : splitX x l with
      | none => simp [hq] at h
      | some t =>
        obtain ⟨m₁, s', m₂⟩ := t
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [splitX_spec hq]
        rfl

theorem splitX_isSome {x : ℕ} : ∀ {l : List (ℕ × F₂)}, x ∈ l.map Prod.fst →
    ∃ t, splitX x l = some t
  | [], h => by simp at h
  | p :: l, h => by
    unfold splitX
    split_ifs with hp
    · exact ⟨_, rfl⟩
    · have hl : x ∈ l.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hp
        · exact h
      obtain ⟨t, ht⟩ := splitX_isSome hl
      exact ⟨_, by rw [ht]; rfl⟩

/-- The rotation of a step list with (the first occurrence of) `x` as second vertex. -/
def rot2 (x : ℕ) (l : List (ℕ × F₂)) : List (ℕ × F₂) :=
  match splitX x l with
  | none => l
  | some (l₁, s, l₂) =>
    match l₁.reverse with
    | p :: r => p :: (x, s) :: (l₂ ++ r.reverse)
    | [] =>
      match l₂.reverse with
      | p :: r => p :: (x, s) :: r.reverse
      | [] => l

theorem rot2_split (x : ℕ) (l : List (ℕ × F₂)) :
    ∃ L₁ L₂, l = L₁ ++ L₂ ∧ rot2 x l = L₂ ++ L₁ := by
  unfold rot2
  cases ht : splitX x l with
  | none => exact ⟨[], l, rfl, by simp⟩
  | some t =>
    obtain ⟨l₁, s, l₂⟩ := t
    have hl := splitX_spec ht
    simp only
    split
    · rename_i p r hr
      rw [List.reverse_eq_cons_iff] at hr
      subst hr
      exact ⟨r.reverse, p :: (x, s) :: l₂, by simp [hl], by simp⟩
    · rename_i hr
      rw [List.reverse_eq_nil_iff] at hr
      subst hr
      split
      · rename_i p r hr2
        rw [List.reverse_eq_cons_iff] at hr2
        subst hr2
        exact ⟨(x, s) :: r.reverse, [p], by simp [hl], by simp⟩
      · exact ⟨[], l, rfl, by simp⟩

theorem rot2_length (x : ℕ) (l : List (ℕ × F₂)) : (rot2 x l).length = l.length := by
  obtain ⟨L₁, L₂, h1, h2⟩ := rot2_split x l
  rw [h2, h1]
  simp only [List.length_append]
  omega

theorem rot2_shape {x : ℕ} {l : List (ℕ × F₂)} (hx : x ∈ l.map Prod.fst) (h2 : 2 ≤ l.length) :
    ∃ p s rest, rot2 x l = p :: (x, s) :: rest := by
  obtain ⟨⟨l₁, s, l₂⟩, ht⟩ := splitX_isSome hx
  have hl := splitX_spec ht
  unfold rot2
  rw [ht]
  simp only
  split
  · rename_i p r _
    exact ⟨p, s, _, rfl⟩
  · rename_i hr
    rw [List.reverse_eq_nil_iff] at hr
    subst hr
    split
    · rename_i p r _
      exact ⟨p, s, _, rfl⟩
    · rename_i hr2
      rw [List.reverse_eq_nil_iff] at hr2
      subst hr2
      simp [hl] at h2

/-- **The rotated cycle**: a rotation of `c` with `x` as second vertex. -/
theorem rotCyc (c : SCycle ℕ) {x : ℕ} (hx : x ∈ c.verts) :
    ∃ d : SCycle ℕ, SCycle.Equiv' c d ∧ d.steps = rot2 x c.steps ∧
      ∃ p s rest, d.steps = p :: (x, s) :: rest := by
  obtain ⟨L₁, L₂, h1, h2⟩ := rot2_split x c.steps
  obtain ⟨p, s, rest, h3⟩ := rot2_shape hx c.two_le
  refine ⟨c.rot L₁ L₂ h1, SCycle.Equiv'.rot c L₁ L₂ h1, ?_, p, s, rest, ?_⟩
  · show L₂ ++ L₁ = _
    rw [h2]
  · show L₂ ++ L₁ = _
    rw [← h2, h3]

/-! ### The modifications of a rotated cycle -/

/-- The previous edge at the second vertex, as (neighbour, sign). -/
def prevE : List (ℕ × F₂) → ℕ × F₂
  | p :: _ => p
  | [] => (0, 0)

/-- The next edge at the second vertex, as (neighbour, sign). -/
def nextE : List (ℕ × F₂) → ℕ × F₂
  | p :: q :: rest => (firstOr rest p.1, q.2)
  | _ => (0, 0)

/-- Both edges at `x` are A-edges: add `c` to their signs. -/
def modA (c : F₂) : List (ℕ × F₂) → List (ℕ × F₂)
  | p :: q :: rest => (p.1, p.2 + c) :: (q.1, q.2 + c) :: rest
  | l => l

/-- Both edges at `x` are B-edges: pass through `Y` instead of `x`. -/
def modB (Y : ℕ) : List (ℕ × F₂) → List (ℕ × F₂)
  | p :: q :: rest => p :: (Y, q.2) :: rest
  | l => l

/-- The previous edge is the A-edge: insert the edge `xY` after `x`. -/
def modPA (x Y : ℕ) (c : F₂) : List (ℕ × F₂) → List (ℕ × F₂)
  | p :: q :: rest => (p.1, p.2 + c) :: (x, c) :: (Y, q.2) :: rest
  | l => l

/-- The next edge is the A-edge: insert the edge `Yx` before `x`. -/
def modNA (x Y : ℕ) (c : F₂) : List (ℕ × F₂) → List (ℕ × F₂)
  | p :: q :: rest => p :: (Y, c) :: (x, q.2 + c) :: rest
  | l => l

/-- The modification with code `0` (`modA`), `1` (`modB`), `2` (`modPA`), `3` (`modNA`). -/
def applyMod (x Y : ℕ) (c : F₂) : ℕ → List (ℕ × F₂) → List (ℕ × F₂)
  | 0 => modA c
  | 1 => modB Y
  | 2 => modPA x Y c
  | _ + 3 => modNA x Y c

theorem applyMod_length (x Y : ℕ) (c : F₂) (k : ℕ) (l : List (ℕ × F₂)) :
    (applyMod x Y c k l).length ≤ l.length + 1 := by
  rcases l with _ | ⟨p, _ | ⟨q, rest⟩⟩ <;>
  rcases k with _ | _ | _ | k <;> simp [applyMod, modA, modB, modPA, modNA]

/-- The other one of `A1, A2` (`A2` if `v = A1`). -/
def otherOf {β : Type*} [DecidableEq β] (A1 A2 v : β) : β := if v = A1 then A2 else A1

/-- The code of the modification of the second cycle when the first one leaves the A-edge
`oA`: `modPA` if its previous edge is `oA`, else `modNA`. -/
def sideMod {β : Type*} [DecidableEq β] (oA P₂ : β) : ℕ := if P₂ = oA then 2 else 3

/-- **The plan**: the modifications of the two cycles through `x` (codes of `applyMod`) and
whether the digon is added, from the A-edges `A1, A2`, the B-edges `B1, B2`, the previous
and next edges `P₁, N₁` of the first cycle and the previous edge `P₂` of the second. -/
def plan {β : Type*} [DecidableEq β] (A1 A2 B1 B2 P₁ N₁ P₂ : β) : ℕ × ℕ × Bool :=
  if (P₁ = A1 ∧ N₁ = A2) ∨ (P₁ = A2 ∧ N₁ = A1) then (0, 1, true)
  else if (P₁ = B1 ∧ N₁ = B2) ∨ (P₁ = B2 ∧ N₁ = B1) then (1, 0, true)
  else if P₁ = A1 ∨ P₁ = A2 then (2, sideMod (otherOf A1 A2 P₁) P₂, false)
  else (3, sideMod (otherOf A1 A2 N₁) P₂, false)

/-! ### The plan: the four edges at `x` -/

section Plan

variable {β γ : Type*}

/-- The new edges replacing the edges `p` (previous) and `n` (next) at `x` of a cycle under
the modification with code `k`: `fA` for an A-edge, `fB` for a B-edge, `d` for an edge `xY`. -/
def newM (fA fB : β → γ) (d : γ) : ℕ → β → β → Multiset γ
  | 0, p, n => fA p ::ₘ fA n ::ₘ 0
  | 1, p, n => fB p ::ₘ fB n ::ₘ 0
  | 2, p, n => fA p ::ₘ d ::ₘ fB n ::ₘ 0
  | _ + 3, p, n => fB p ::ₘ d ::ₘ fA n ::ₘ 0

theorem pair_of {P N a b : β} (h : (P = a ∧ N = b) ∨ (P = b ∧ N = a)) :
    P ::ₘ N ::ₘ (0 : Multiset β) = a ::ₘ b ::ₘ 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Multiset.cons_swap _ _ _

theorem pair_cases {P N a b : β} (h : P ::ₘ N ::ₘ (0 : Multiset β) = a ::ₘ b ::ₘ 0) :
    (P = a ∧ N = b) ∨ (P = b ∧ N = a) := by
  have hP : P ∈ a ::ₘ b ::ₘ (0 : Multiset β) := by
    rw [← h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hP
  rcases hP with hP | hP
  · subst hP
    have := (Multiset.cons_inj_right _).mp h
    simp only [Multiset.cons_zero, Multiset.singleton_inj] at this
    exact Or.inl ⟨rfl, this⟩
  · subst hP
    rw [Multiset.cons_swap a] at h
    have := (Multiset.cons_inj_right _).mp h
    simp only [Multiset.cons_zero, Multiset.singleton_inj] at this
    exact Or.inr ⟨rfl, this⟩

theorem otherOf_spec [DecidableEq β] {A1 A2 v : β} (h : v = A1 ∨ v = A2) :
    v ::ₘ otherOf A1 A2 v ::ₘ (0 : Multiset β) = A1 ::ₘ A2 ::ₘ 0 := by
  unfold otherOf
  split_ifs with h1
  · rw [h1]
  · rw [h.resolve_left h1]
    exact Multiset.cons_swap _ _ _

theorem otherOf_eq [DecidableEq β] {A1 A2 v w : β} (h : v = A1 ∨ v = A2)
    (hw : w = otherOf A1 A2 v) : (v = A1 ∧ w = A2) ∨ (v = A2 ∧ w = A1) := by
  unfold otherOf at hw
  split_ifs at hw with h1
  · exact Or.inl ⟨h1, hw⟩
  · exact Or.inr ⟨h.resolve_left h1, hw⟩

/-- If the first cycle has the A-edge `X` and the B-edge `Z`, the second cycle has the other
A-edge `oA` and the other B-edge `oB`. -/
theorem mixed {X Z P₂ N₂ A1 A2 B1 B2 oA oB : β}
    (hM : X ::ₘ Z ::ₘ P₂ ::ₘ N₂ ::ₘ 0 = A1 ::ₘ A2 ::ₘ B1 ::ₘ B2 ::ₘ 0)
    (hA : X ::ₘ oA ::ₘ 0 = A1 ::ₘ A2 ::ₘ 0) (hB : Z ::ₘ oB ::ₘ 0 = B1 ::ₘ B2 ::ₘ 0) :
    P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) = oA ::ₘ oB ::ₘ 0 := by
  have e : X ::ₘ Z ::ₘ P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) = X ::ₘ Z ::ₘ oA ::ₘ oB ::ₘ 0 := by
    rw [hM]
    calc A1 ::ₘ A2 ::ₘ B1 ::ₘ B2 ::ₘ (0 : Multiset β) = (A1 ::ₘ A2 ::ₘ 0) + (B1 ::ₘ B2 ::ₘ 0) := by
          mabel
      _ = (X ::ₘ oA ::ₘ 0) + (Z ::ₘ oB ::ₘ 0) := by rw [hA, hB]
      _ = _ := by mabel
  exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp e)

theorem side_spec [DecidableEq β] (fA fB : β → γ) (d : γ) {oA oB P₂ N₂ : β}
    (h : P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) = oA ::ₘ oB ::ₘ 0) :
    newM fA fB d (sideMod oA P₂) P₂ N₂ = fA oA ::ₘ d ::ₘ fB oB ::ₘ 0 := by
  unfold sideMod
  split_ifs with h1
  · subst h1
    have := (Multiset.cons_inj_right _).mp h
    simp only [Multiset.cons_zero, Multiset.singleton_inj] at this
    subst this
    rfl
  · rcases pair_cases h with ⟨h2, -⟩ | ⟨h2, h3⟩
    · exact absurd h2 h1
    · subst h2 h3
      show fB _ ::ₘ d ::ₘ fA _ ::ₘ 0 = _
      mabel

/-- **The plan is correct**: the new edges at `x` and `Y` of the two modified cycles (and of
the digon, if it is added) are the A-edges with `+ c`, the B-edges at `Y` and the two edges
`xY`. -/
theorem plan_spec [DecidableEq β] (fA fB : β → γ) (d : γ) {P₁ N₁ P₂ N₂ A1 A2 B1 B2 : β}
    (hM : P₁ ::ₘ N₁ ::ₘ P₂ ::ₘ N₂ ::ₘ 0 = A1 ::ₘ A2 ::ₘ B1 ::ₘ B2 ::ₘ 0) :
    newM fA fB d (plan A1 A2 B1 B2 P₁ N₁ P₂).1 P₁ N₁ +
      newM fA fB d (plan A1 A2 B1 B2 P₁ N₁ P₂).2.1 P₂ N₂ +
      (if (plan A1 A2 B1 B2 P₁ N₁ P₂).2.2 then d ::ₘ d ::ₘ 0 else 0) =
    fA A1 ::ₘ fA A2 ::ₘ fB B1 ::ₘ fB B2 ::ₘ d ::ₘ d ::ₘ 0 := by
  have hsplit : A1 ::ₘ A2 ::ₘ B1 ::ₘ B2 ::ₘ (0 : Multiset β) =
      (A1 ::ₘ A2 ::ₘ 0) + (B1 ::ₘ B2 ::ₘ 0) := by mabel
  have e0 : (P₁ ::ₘ N₁ ::ₘ 0) + (P₂ ::ₘ N₂ ::ₘ (0 : Multiset β)) =
      (A1 ::ₘ A2 ::ₘ 0) + (B1 ::ₘ B2 ::ₘ 0) := by
    rw [← hsplit, ← hM]; mabel
  have fin : ∀ X oA Z oB : β, X ::ₘ oA ::ₘ 0 = A1 ::ₘ A2 ::ₘ 0 →
      Z ::ₘ oB ::ₘ 0 = B1 ::ₘ B2 ::ₘ 0 →
      fA X ::ₘ fA oA ::ₘ fB Z ::ₘ fB oB ::ₘ d ::ₘ d ::ₘ 0 =
        fA A1 ::ₘ fA A2 ::ₘ fB B1 ::ₘ fB B2 ::ₘ d ::ₘ d ::ₘ 0 := by
    intro X oA Z oB hA hB
    have eA := congrArg (Multiset.map fA) hA
    have eB := congrArg (Multiset.map fB) hB
    simp only [Multiset.map_cons, Multiset.map_zero] at eA eB
    calc fA X ::ₘ fA oA ::ₘ fB Z ::ₘ fB oB ::ₘ d ::ₘ d ::ₘ 0 =
          (fA X ::ₘ fA oA ::ₘ 0) + (fB Z ::ₘ fB oB ::ₘ 0) + (d ::ₘ d ::ₘ 0) := by mabel
      _ = _ := by rw [eA, eB]; mabel
  by_cases h1 : (P₁ = A1 ∧ N₁ = A2) ∨ (P₁ = A2 ∧ N₁ = A1)
  · -- both A-edges on the first cycle
    rw [plan, ite_eq_left h1]
    have hA := pair_of h1
    have hB : P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) = B1 ::ₘ B2 ::ₘ 0 := by
      rw [hA] at e0; exact add_left_cancel e0
    rw [← fin P₁ N₁ P₂ N₂ hA hB]
    simp only [newM, ↓reduceIte]
    mabel
  by_cases h2 : (P₁ = B1 ∧ N₁ = B2) ∨ (P₁ = B2 ∧ N₁ = B1)
  · -- both B-edges on the first cycle
    rw [plan, ite_eq_right h1, ite_eq_left h2]
    have hB := pair_of h2
    have hA : P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) = A1 ::ₘ A2 ::ₘ 0 := by
      rw [hB, add_comm (A1 ::ₘ A2 ::ₘ 0)] at e0; exact add_left_cancel e0
    rw [← fin P₂ N₂ P₁ N₁ hA hB]
    simp only [newM, ↓reduceIte]
    mabel
  by_cases h3 : P₁ = A1 ∨ P₁ = A2
  · -- the previous edge of the first cycle is an A-edge, its next edge a B-edge
    rw [plan, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    have hA := otherOf_spec h3
    have hne : N₁ ≠ otherOf A1 A2 P₁ := fun h => h1 (otherOf_eq h3 h)
    generalize otherOf A1 A2 P₁ = oA at hA hne ⊢
    have h' : N₁ ::ₘ P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) = oA ::ₘ B1 ::ₘ B2 ::ₘ 0 := by
      apply (Multiset.cons_inj_right P₁).mp
      calc P₁ ::ₘ N₁ ::ₘ P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) =
            (A1 ::ₘ A2 ::ₘ 0) + (B1 ::ₘ B2 ::ₘ 0) := by rw [hM, hsplit]
        _ = (P₁ ::ₘ oA ::ₘ 0) + (B1 ::ₘ B2 ::ₘ 0) := by rw [hA]
        _ = _ := by mabel
    have hN₁ : N₁ ∈ oA ::ₘ B1 ::ₘ B2 ::ₘ (0 : Multiset β) := by
      rw [← h']; exact Multiset.mem_cons_self _ _
    have hN₁' : N₁ = B1 ∨ N₁ = B2 := by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hN₁
      rcases hN₁ with h | h
      · exact absurd h hne
      · exact h
    have hB := otherOf_spec hN₁'
    generalize otherOf B1 B2 N₁ = oB at hB
    have h2' := mixed hM hA hB
    rw [side_spec fA fB d h2', ← fin P₁ oA N₁ oB hA hB]
    simp only [newM, Bool.false_eq_true, ↓reduceIte, add_zero]
    mabel
  · -- the previous edge of the first cycle is a B-edge, its next edge an A-edge
    rw [plan, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    have hP₁ : P₁ ∈ A1 ::ₘ A2 ::ₘ B1 ::ₘ B2 ::ₘ (0 : Multiset β) := by
      rw [← hM]; exact Multiset.mem_cons_self _ _
    have hP₁' : P₁ = B1 ∨ P₁ = B2 := by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hP₁
      rcases hP₁ with h | h | h | h
      · exact absurd (Or.inl h) h3
      · exact absurd (Or.inr h) h3
      · exact Or.inl h
      · exact Or.inr h
    have hB := otherOf_spec hP₁'
    have hne : N₁ ≠ otherOf B1 B2 P₁ := fun h => h2 (otherOf_eq hP₁' h)
    generalize otherOf B1 B2 P₁ = oB at hB hne
    have h' : N₁ ::ₘ P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) = A1 ::ₘ A2 ::ₘ oB ::ₘ 0 := by
      apply (Multiset.cons_inj_right P₁).mp
      calc P₁ ::ₘ N₁ ::ₘ P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) =
            (A1 ::ₘ A2 ::ₘ 0) + (B1 ::ₘ B2 ::ₘ 0) := by rw [hM, hsplit]
        _ = (A1 ::ₘ A2 ::ₘ 0) + (P₁ ::ₘ oB ::ₘ 0) := by rw [hB]
        _ = _ := by mabel
    have hN₁ : N₁ ∈ A1 ::ₘ A2 ::ₘ oB ::ₘ (0 : Multiset β) := by
      rw [← h']; exact Multiset.mem_cons_self _ _
    have hN₁' : N₁ = A1 ∨ N₁ = A2 := by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hN₁
      rcases hN₁ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne
    have hA := otherOf_spec hN₁'
    generalize otherOf A1 A2 N₁ = oA at hA ⊢
    have hM' : N₁ ::ₘ P₁ ::ₘ P₂ ::ₘ N₂ ::ₘ (0 : Multiset β) =
        A1 ::ₘ A2 ::ₘ B1 ::ₘ B2 ::ₘ 0 := by
      rw [← hM, Multiset.cons_swap]
    have h2' := mixed hM' hA hB
    rw [side_spec fA fB d h2', ← fin N₁ oA P₁ oB hA hB]
    simp only [newM, Bool.false_eq_true, ↓reduceIte, add_zero]
    mabel

end Plan

/-! ### The modified cycles -/

/-- The signed edge at `x` towards `p.1`, of sign `p.2`. -/
def ex (x : ℕ) (p : ℕ × F₂) : SEdge ℕ := (s(x, p.1), p.2)

theorem ex_injective (x : ℕ) : Function.Injective (ex x) := by
  intro p q h
  simp only [ex, Prod.mk.injEq, Sym2.congr_right] at h
  exact Prod.ext h.1 h.2

/-- The new edge of an A-edge: its sign gets `+ c`. -/
def fA (x : ℕ) (c : F₂) (p : ℕ × F₂) : SEdge ℕ := (s(x, p.1), p.2 + c)

/-- The new edge of a B-edge: it is moved from `x` to `Y`. -/
def fB (Y : ℕ) (p : ℕ × F₂) : SEdge ℕ := (s(Y, p.1), p.2)

/-- The edges of a cycle with `x` as second vertex. -/
theorem rotated_edges (d : SCycle ℕ) {x : ℕ} {p : ℕ × F₂} {s : F₂} {rest : List (ℕ × F₂)}
    (hd : d.steps = p :: (x, s) :: rest) :
    d.edges = ex x p ::ₘ ex x (firstOr rest p.1, s) ::ₘ (pathEdges rest p.1 : SGraph ℕ) ∧
      EvenCycles.star d.edges x = ex x p ::ₘ ex x (firstOr rest p.1, s) ::ₘ 0 := by
  have hnd : (p.1 :: x :: rest.map Prod.fst).Nodup := by
    have := d.nodup
    rw [hd] at this
    exact this
  have he : d.edges = ex x p ::ₘ ex x (firstOr rest p.1, s) ::ₘ
      (pathEdges rest p.1 : SGraph ℕ) := by
    simp only [SCycle.edges, hd, cycEdges_cons_cons, pathEdges_cons, ex]
    rw [Sym2.eq_swap (a := p.1)]
    rfl
  refine ⟨he, ?_⟩
  rw [he, star_cons_of_mem _ (by simp [ex]), star_cons_of_mem _ (by simp [ex]),
    star_eq_zero_of_forall
      (fun e he' => not_mem_of_mem_pathEdges_tail hnd (Multiset.mem_coe.mp he'))]

/-- **The four modifications** of a cycle with `x` as second vertex, `Y` a new vertex: the
new cycle has the new edges `newM` instead of its two edges at `x`, and the same parity. -/
theorem applyMod_spec (d : SCycle ℕ) {x Y : ℕ} (c : F₂) {p : ℕ × F₂} {s : F₂}
    {rest : List (ℕ × F₂)} (hd : d.steps = p :: (x, s) :: rest) (hY : Y ∉ d.verts)
    (hYx : Y ≠ x) (k : ℕ) :
    ∃ d' : SCycle ℕ, d'.steps = applyMod x Y c k d.steps ∧
      d'.edges = newM (fA x c) (fB Y) (s(x, Y), c) k p (firstOr rest p.1, s) +
        (pathEdges rest p.1 : SGraph ℕ) ∧ d'.parity = d.parity := by
  have hnd : (p.1 :: x :: rest.map Prod.fst).Nodup := by
    have := d.nodup
    rw [hd] at this
    exact this
  have hYv : Y ∉ p.1 :: x :: rest.map Prod.fst := by
    have h' : d.verts = p.1 :: x :: rest.map Prod.fst := by simp [SCycle.verts, hd]
    rw [← h']
    exact hY
  have hpar : d.parity = p.2 + (s + (rest.map Prod.snd).sum) := by
    simp [SCycle.parity, hd]
  simp only [List.mem_cons, not_or] at hYv
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hpx, hpr⟩, hxr, hr⟩ := hnd
  obtain ⟨hYp, -, hYr⟩ := hYv
  rcases k with _ | _ | _ | k
  · refine ⟨⟨(p.1, p.2 + c) :: (x, s + c) :: rest, by simp, ?_⟩, by rw [hd]; rfl, ?_, ?_⟩
    · simp [List.nodup_cons, hpx, hpr, hxr, hr]
    · simp only [SCycle.edges, cycEdges_cons_cons, pathEdges_cons, newM, fA]
      rw [Sym2.eq_swap (a := p.1)]
      mabel
    · rw [hpar]
      simp only [SCycle.parity, List.map_cons, List.sum_cons]
      rw [show p.2 + c + (s + c + (rest.map Prod.snd).sum) =
        p.2 + (s + (rest.map Prod.snd).sum) + (c + c) by abel, F₂_add_self, add_zero]
  · refine ⟨⟨p :: (Y, s) :: rest, by simp, ?_⟩, by rw [hd]; rfl, ?_, ?_⟩
    · simp [List.nodup_cons, hpr, hr, hYr, Ne.symm hYp]
    · simp only [SCycle.edges, cycEdges_cons_cons, pathEdges_cons, newM, fB]
      rw [Sym2.eq_swap (a := p.1)]
      mabel
    · rw [hpar]
      simp only [SCycle.parity, List.map_cons, List.sum_cons]
  · refine ⟨⟨(p.1, p.2 + c) :: (x, c) :: (Y, s) :: rest, by simp, ?_⟩, by rw [hd]; rfl, ?_, ?_⟩
    · simp [List.nodup_cons, hpx, hpr, hxr, hr, hYr, Ne.symm hYp, Ne.symm hYx]
    · simp only [SCycle.edges, cycEdges_cons_cons, pathEdges_cons, firstOr_cons, newM, fA, fB]
      rw [Sym2.eq_swap (a := p.1)]
      mabel
    · rw [hpar]
      simp only [SCycle.parity, List.map_cons, List.sum_cons]
      rw [show p.2 + c + (c + (s + (rest.map Prod.snd).sum)) =
        p.2 + (s + (rest.map Prod.snd).sum) + (c + c) by abel, F₂_add_self, add_zero]
  · refine ⟨⟨p :: (Y, c) :: (x, s + c) :: rest, by simp, ?_⟩, by rw [hd]; rfl, ?_, ?_⟩
    · simp [List.nodup_cons, hpx, hpr, hxr, hr, hYr, Ne.symm hYp, hYx]
    · simp only [SCycle.edges, cycEdges_cons_cons, pathEdges_cons, firstOr_cons, newM, fA, fB]
      rw [Sym2.eq_swap (a := p.1), Sym2.eq_swap (a := Y) (b := x)]
      mabel
    · rw [hpar]
      simp only [SCycle.parity, List.map_cons, List.sum_cons]
      rw [show p.2 + (c + (s + c + (rest.map Prod.snd).sum)) =
        p.2 + (s + (rest.map Prod.snd).sum) + (c + c) by abel, F₂_add_self, add_zero]

/-- Apply the plan `k` to the rotated cycles `r₁, r₂` through `x`; `o₂` are the other
cycles. -/
def applyPlan (x Y : ℕ) (c : F₂) (k : ℕ × ℕ × Bool) (r₁ r₂ : List (ℕ × F₂)) (o₂ : Out) :
    Out :=
  applyMod x Y c k.1 r₁ :: applyMod x Y c k.2.1 r₂ ::
    ((if k.2.2 then [[(x, c), (Y, c)]] else []) ++ o₂)

theorem applyPlan_size (x Y : ℕ) (c : F₂) (k : ℕ × ℕ × Bool) (r₁ r₂ : List (ℕ × F₂))
    (o₂ : Out) : ((applyPlan x Y c k r₁ r₂ o₂).map List.length).sum ≤
      r₁.length + r₂.length + (o₂.map List.length).sum + 4 := by
  obtain ⟨k₁, k₂, kb⟩ := k
  have h1 := applyMod_length x Y c k₁ r₁
  have h2 := applyMod_length x Y c k₂ r₂
  cases kb <;> simp [applyPlan] <;> omega

end Unsplit

open Unsplit

/-- The output once the two cycles `r₁, r₂` through `x` are rotated (`x` second) and `o₂` are
the other cycles. -/
def unsplitCore (x Y a b a' b' : ℕ) (α₁ β₁ γ δ c : F₂) (r₁ r₂ : List (ℕ × F₂)) (o₂ : Out) :
    Out :=
  applyPlan x Y c
    (plan (a, α₁ + c) (b, β₁ + c) (a', γ) (b', δ) (prevE r₁) (nextE r₁) (prevE r₂)) r₁ r₂ o₂

/-- **Operation II restored** (computable form of `HasECD.unsplit`): from the step lists of
an even-cycle decomposition of `H₁`, the step lists of one of `H₂`. -/
def unsplitOut (x Y a b a' b' : ℕ) (α₁ β₁ γ δ c : F₂) (o : Out) : Out :=
  match pickC (hasX x) o with
  | none => o
  | some (l₁, o₁) =>
    match pickC (hasX x) o₁ with
    | none => o
    | some (l₂, o₂) => unsplitCore x Y a b a' b' α₁ β₁ γ δ c (rot2 x l₁) (rot2 x l₂) o₂

/-- **Specification**: from an even-cycle decomposition of `H₁`, `unsplitOut` computes the
step lists of an even-cycle decomposition of `H₂` (`HasECD.unsplit`). -/
theorem unsplitOut_spec {x Y a b a' b' : ℕ} {α₁ β₁ γ δ c : F₂} {R : SGraph ℕ}
    {cs : List (SCycle ℕ)}
    (h : IsECD ((s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ R) cs)
    (hxR : ¬ VMem x R) (hYR : ¬ VMem Y R) (hYx : Y ≠ x)
    (ha : a ≠ x) (hb : b ≠ x) (ha' : a' ≠ x) (hb' : b' ≠ x)
    (hYa : Y ≠ a) (hYb : Y ≠ b) (hYa' : Y ≠ a') (hYb' : Y ≠ b') :
    ∃ cs' : List (SCycle ℕ),
      cs'.map SCycle.steps = unsplitOut x Y a b a' b' α₁ β₁ γ δ c (cs.map SCycle.steps) ∧
      IsECD ((s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
        (digon x Y c c + R)) cs' := by
  -- the conditions `a, b, a', b' ≠ x` of `HasECD.unsplit` are not needed for the restoration
  have _ : a ≠ x ∧ b ≠ x ∧ a' ≠ x ∧ b' ≠ x := ⟨ha, hb, ha', hb'⟩
  obtain ⟨H₁, hH₁⟩ : ∃ H₁ : SGraph ℕ, H₁ = (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ
      (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ R := ⟨_, rfl⟩
  rw [← hH₁] at h
  have hxR' : ∀ e ∈ R, x ∉ e.1 := fun e he hxe ↦ hxR ⟨e, he, hxe⟩
  have hst : EvenCycles.star H₁ x = (s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ
      (s(x, a'), γ) ::ₘ (s(x, b'), δ) ::ₘ 0 := by
    rw [hH₁, star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_eq_zero_of_forall hxR']
  have hcard : Multiset.card (EvenCycles.star H₁ x) = 4 := by rw [hst]; rfl
  have hYH : ¬ VMem Y H₁ := by
    rw [hH₁]
    simp only [vmem_cons, Sym2.mem_iff, not_or]
    exact ⟨⟨hYx, hYa⟩, ⟨hYx, hYb⟩, ⟨hYx, hYa'⟩, ⟨hYx, hYb'⟩, hYR⟩
  -- the first cycle through `x`
  obtain ⟨c₀, hc₀, hxc₀⟩ : ∃ c₀ ∈ cs, x ∈ c₀.verts := by
    obtain ⟨c₀, hc₀, he⟩ := h.1.exists_mem (by rw [hH₁]; exact Multiset.mem_cons_self _ _)
    exact ⟨c₀, hc₀, c₀.verts_mem_of_mem_edges he (Sym2.mem_mk_left _ _)⟩
  obtain ⟨⟨l₁, o₁⟩, hp1⟩ := pickC_isSome (List.mem_map_of_mem hc₀) ((hasX_iff c₀ x).mpr hxc₀)
  obtain ⟨c₁, cs₁, hc₁l, hcs₁, hxc₁, hperm₁⟩ := pickC_cycles hp1
  rw [hasX_iff] at hxc₁
  have hsum₁ : H₁ = c₁.edges + (cs₁.map SCycle.edges).sum := by
    have := h.1
    unfold IsDecomp at this
    rw [← this, (hperm₁.map SCycle.edges).sum_eq]
    simp
  -- the second cycle through `x`
  obtain ⟨c₀', hc₀', hxc₀'⟩ : ∃ c₀ ∈ cs₁, x ∈ c₀.verts := by
    have h2 : Multiset.card (EvenCycles.star (cs₁.map SCycle.edges).sum x) = 2 := by
      have := congrArg (fun H => Multiset.card (EvenCycles.star H x)) hsum₁
      simp only [star_add, Multiset.card_add] at this
      rw [hcard, c₁.card_star_edges, ite_eq_left hxc₁] at this
      omega
    obtain ⟨g, hg⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by omega : 0 < Multiset.card (EvenCycles.star (cs₁.map SCycle.edges).sum x))
    have hgx : x ∈ g.1 := (Multiset.mem_filter.mp hg).2
    have hdec : IsDecomp (cs₁.map SCycle.edges).sum cs₁ := rfl
    obtain ⟨c₀, hc₀, hgc⟩ := hdec.exists_mem (Multiset.mem_of_le (EvenCycles.star_le _ _) hg)
    exact ⟨c₀, hc₀, c₀.verts_mem_of_mem_edges hgc hgx⟩
  obtain ⟨⟨l₂, o₂⟩, hp2⟩ := pickC_isSome (List.mem_map_of_mem hc₀') ((hasX_iff c₀' x).mpr hxc₀')
  obtain ⟨c₂, cs₂, hc₂l, hcs₂, hxc₂, hperm₂⟩ := pickC_cycles hp2
  rw [hasX_iff] at hxc₂
  rw [hcs₁] at hp2
  have hsum : H₁ = c₁.edges + c₂.edges + (cs₂.map SCycle.edges).sum := by
    rw [hsum₁, (hperm₂.map SCycle.edges).sum_eq]
    simp [add_assoc]
  have hmem₁ : c₁ ∈ cs := hperm₁.symm.subset List.mem_cons_self
  have hmem₂ : c₂ ∈ cs :=
    hperm₁.symm.subset (List.mem_cons_of_mem _ (hperm₂.symm.subset List.mem_cons_self))
  have hmemr : ∀ d ∈ cs₂, d ∈ cs := fun d hd ↦
    hperm₁.symm.subset (List.mem_cons_of_mem _ (hperm₂.symm.subset (List.mem_cons_of_mem _ hd)))
  -- the two cycles rotated, `x` second
  obtain ⟨d₁, hq₁, hd₁r, p₁, s₁, rest₁, hd₁⟩ := rotCyc c₁ hxc₁
  obtain ⟨d₂, hq₂, hd₂r, p₂, s₂, rest₂, hd₂⟩ := rotCyc c₂ hxc₂
  have hout : unsplitOut x Y a b a' b' α₁ β₁ γ δ c (cs.map SCycle.steps) =
      applyPlan x Y c (plan (a, α₁ + c) (b, β₁ + c) (a', γ) (b', δ) p₁
        (firstOr rest₁ p₁.1, s₁) p₂) d₁.steps d₂.steps o₂ := by
    unfold unsplitOut
    rw [hp1]
    simp only
    rw [hp2]
    simp only
    rw [← hc₁l, ← hc₂l, ← hd₁r, ← hd₂r, unsplitCore, hd₁, hd₂]
    rfl
  obtain ⟨he₁, hst₁⟩ := rotated_edges d₁ hd₁
  obtain ⟨he₂, hst₂⟩ := rotated_edges d₂ hd₂
  rw [hq₁.edges] at he₁ hst₁
  rw [hq₂.edges] at he₂ hst₂
  -- the four edges at `x`
  have hM : p₁ ::ₘ (firstOr rest₁ p₁.1, s₁) ::ₘ p₂ ::ₘ (firstOr rest₂ p₂.1, s₂) ::ₘ 0 =
      (a, α₁ + c) ::ₘ (b, β₁ + c) ::ₘ (a', γ) ::ₘ (b', δ) ::ₘ (0 : Multiset (ℕ × F₂)) := by
    apply Multiset.map_injective (ex_injective x)
    have h1 := congrArg (EvenCycles.star · x) hsum
    simp only [star_add] at h1
    rw [hst, hst₁, hst₂] at h1
    have h0 : EvenCycles.star (cs₂.map SCycle.edges).sum x = 0 := by
      have := congrArg Multiset.card h1
      simp only [Multiset.card_cons, Multiset.card_zero, Multiset.card_add] at this
      exact Multiset.card_eq_zero.mp (by omega)
    rw [h0, add_zero] at h1
    simp only [Multiset.map_cons, Multiset.map_zero]
    calc _ = ex x p₁ ::ₘ ex x (firstOr rest₁ p₁.1, s₁) ::ₘ 0 +
          ex x p₂ ::ₘ ex x (firstOr rest₂ p₂.1, s₂) ::ₘ 0 := by mabel
      _ = _ := h1.symm
  -- the other edges
  have hRR : (pathEdges rest₁ p₁.1 : SGraph ℕ) + (pathEdges rest₂ p₂.1 : SGraph ℕ) +
      (cs₂.map SCycle.edges).sum = R := by
    have hS := congrArg (Multiset.map (ex x)) hM
    simp only [Multiset.map_cons, Multiset.map_zero] at hS
    apply add_left_cancel (a := ex x p₁ ::ₘ ex x (firstOr rest₁ p₁.1, s₁) ::ₘ ex x p₂ ::ₘ
      ex x (firstOr rest₂ p₂.1, s₂) ::ₘ (0 : SGraph ℕ))
    calc _ = (ex x p₁ ::ₘ ex x (firstOr rest₁ p₁.1, s₁) ::ₘ (pathEdges rest₁ p₁.1 : SGraph ℕ)) +
          (ex x p₂ ::ₘ ex x (firstOr rest₂ p₂.1, s₂) ::ₘ (pathEdges rest₂ p₂.1 : SGraph ℕ)) +
          (cs₂.map SCycle.edges).sum := by mabel
      _ = H₁ := by rw [← he₁, ← he₂, hsum]
      _ = _ := by rw [hS, hH₁]; simp only [ex]; mabel
  -- the plan and the modified cycles
  have hk := plan_spec (fA x c) (fB Y) (s(x, Y), c) hM
  generalize plan (a, α₁ + c) (b, β₁ + c) (a', γ) (b', δ) p₁ (firstOr rest₁ p₁.1, s₁) p₂ = k
    at hout hk
  obtain ⟨k₁, k₂, kb⟩ := k
  have hY₁ : Y ∉ d₁.verts := fun hy ↦ not_vmem_cycle h.1 hmem₁ hYH (hq₁.verts.subset hy)
  have hY₂ : Y ∉ d₂.verts := fun hy ↦ not_vmem_cycle h.1 hmem₂ hYH (hq₂.verts.subset hy)
  obtain ⟨d₁', hs₁', he₁', hp₁'⟩ := applyMod_spec d₁ c hd₁ hY₁ hYx k₁
  obtain ⟨d₂', hs₂', he₂', hp₂'⟩ := applyMod_spec d₂ c hd₂ hY₂ hYx k₂
  have hp₁0 : d₁'.parity = 0 := by rw [hp₁', hq₁.parity]; exact h.2 c₁ hmem₁
  have hp₂0 : d₂'.parity = 0 := by rw [hp₂', hq₂.parity]; exact h.2 c₂ hmem₂
  -- the digon `xY`
  let dg : SCycle ℕ :=
    { steps := [(x, c), (Y, c)]
      two_le := by simp
      nodup := by simpa using hYx.symm }
  have hdg : dg.edges = (s(x, Y), c) ::ₘ (s(x, Y), c) ::ₘ 0 := by
    simp only [dg, SCycle.edges, cycEdges, pathEdges, firstOr_cons, firstOr_nil]
    rw [Sym2.eq_swap (a := Y)]
    rfl
  have hdgp : dg.parity = 0 := by simp [dg, SCycle.parity, F₂_add_self]
  -- the target graph
  have hH₂ : (s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
      (digon x Y c c + R) = (fA x c (a, α₁ + c) ::ₘ fA x c (b, β₁ + c) ::ₘ fB Y (a', γ) ::ₘ
        fB Y (b', δ) ::ₘ (s(x, Y), c) ::ₘ (s(x, Y), c) ::ₘ 0) + R := by
    simp only [fA, fB, add_assoc, F₂_add_self, add_zero, digon]
    mabel
  have hmid : ∀ X : SGraph ℕ, newM (fA x c) (fB Y) (s(x, Y), c) k₁ p₁ (firstOr rest₁ p₁.1, s₁) +
      newM (fA x c) (fB Y) (s(x, Y), c) k₂ p₂ (firstOr rest₂ p₂.1, s₂) + X =
        fA x c (a, α₁ + c) ::ₘ fA x c (b, β₁ + c) ::ₘ fB Y (a', γ) ::ₘ fB Y (b', δ) ::ₘ
          (s(x, Y), c) ::ₘ (s(x, Y), c) ::ₘ 0 →
      d₁'.edges + (d₂'.edges + (X + (cs₂.map SCycle.edges).sum)) =
        (s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
          (digon x Y c c + R) := by
    intro X hX
    rw [hH₂, he₁', he₂', ← hX, ← hRR]
    abel
  cases kb
  · refine ⟨d₁' :: d₂' :: cs₂, ?_, ?_, ?_⟩
    · rw [hout, List.map_cons, List.map_cons, hs₁', hs₂', hcs₂]
      rfl
    · simp only [IsDecomp, List.map_cons, List.sum_cons]
      have := hmid 0 (by simpa using hk)
      rwa [zero_add] at this
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hp₁0
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hp₂0
      exact h.2 d (hmemr d hd)
  · refine ⟨d₁' :: d₂' :: dg :: cs₂, ?_, ?_, ?_⟩
    · rw [hout, List.map_cons, List.map_cons, List.map_cons, hs₁', hs₂', hcs₂]
      rfl
    · simp only [IsDecomp, List.map_cons, List.sum_cons]
      exact hmid _ (by rw [hdg]; simpa using hk)
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hp₁0
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hp₂0
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hdgp
      exact h.2 d (hmemr d hd)

/-- **Size**: the output is at most four steps longer than the input. -/
theorem unsplitOut_size (x Y a b a' b' : ℕ) (α₁ β₁ γ δ c : F₂) (o : Out) :
    ((unsplitOut x Y a b a' b' α₁ β₁ γ δ c o).map List.length).sum ≤
      (o.map List.length).sum + 4 := by
  unfold unsplitOut
  rcases hp1 : pickC (hasX x) o with _ | ⟨l₁, o₁⟩
  · simp
  · simp only
    rcases hp2 : pickC (hasX x) o₁ with _ | ⟨l₂, o₂⟩
    · simp
    · simp only
      have e1 := ((pickC_some hp1).2.map List.length).sum_eq
      have e2 := ((pickC_some hp2).2.map List.length).sum_eq
      simp only [List.map_cons, List.sum_cons] at e1 e2
      have h := applyPlan_size x Y c (plan (a, α₁ + c) (b, β₁ + c) (a', γ) (b', δ)
        (prevE (rot2 x l₁)) (nextE (rot2 x l₁)) (prevE (rot2 x l₂))) (rot2 x l₁) (rot2 x l₂) o₂
      rw [rot2_length, rot2_length] at h
      unfold unsplitCore
      omega

end GraphPuzzles.EvenCycles.Algo.StepCap
