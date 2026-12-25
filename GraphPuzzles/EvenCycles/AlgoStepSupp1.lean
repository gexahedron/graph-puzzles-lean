module

public import GraphPuzzles.EvenCycles.AlgoRec3

@[expose] public section

/-!
# Steps `supp` and `theta` of Theorem 1.3: computable surgery on cycles

The restorations in the proofs of Lemma 2.4 and of the theta case modify one or two cycles of
an even-cycle decomposition locally. Here these modifications are written as programs on the
step lists of the cycles (first-order data), and proved to agree with the cycle surgery of the
existential proof:

* `pick`: the first cycle satisfying a test, and the others;
* `rotL`: rotations of a cycle; `atV x` finds the rotation with `x` second, `atE a b t` the
  rotation whose first step is an edge `ab` of sign `t`;
* `replEdge`: replace an edge by a walk (`SCycle.replaceEdge`);
* `orientRe`: replace the two edges at a vertex by a walk (`SCycle.reroute_star`);
* `contr`: suppress a vertex of a cycle (`SCycle.contract`).

`OutECD H o` says that `o` is the list of step lists of an even-cycle decomposition of `H`.
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*}

/-! ### Outputs -/

/-- `o` is the list of step lists of an even-cycle decomposition of `H`. -/
def OutECD (H : SGraph α) (o : List (List (α × F₂))) : Prop :=
  ∃ cs : List (SCycle α), cs.map SCycle.steps = o ∧ IsECD H cs

theorem OutECD.congr {H K : SGraph α} {o : List (List (α × F₂))} (h : OutECD H o)
    (e : H = K) : OutECD K o := e ▸ h

theorem IsECD.perm' {H : SGraph α} {cs cs' : List (SCycle α)} (h : IsECD H cs)
    (hp : cs.Perm cs') : IsECD H cs' := by
  refine ⟨?_, fun c hc => h.2 c (hp.symm.subset hc)⟩
  unfold IsDecomp
  rw [← (hp.map SCycle.edges).sum_eq]
  exact h.1

/-- Replacing one cycle of a decomposition. -/
theorem IsECD.replace1 {H H' : SGraph α} {c : SCycle α} {cs : List (SCycle α)}
    (h : IsECD H (c :: cs)) (c' : SCycle α) (hc' : c'.parity = 0) {X Y : SGraph α}
    (hXY : X + c'.edges = Y + c.edges) (hH' : X + H' = Y + H) : IsECD H' (c' :: cs) := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    simp only [IsDecomp, List.map_cons, List.sum_cons] at h1 ⊢
    apply add_left_cancel (a := X)
    refine Eq.symm ?_
    calc X + H' = Y + H := hH'
      _ = Y + c.edges + (cs.map SCycle.edges).sum := by rw [← h1, add_assoc]
      _ = X + c'.edges + (cs.map SCycle.edges).sum := by rw [hXY]
      _ = X + (c'.edges + (cs.map SCycle.edges).sum) := add_assoc _ _ _
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc'
    · exact h.2 d (List.mem_cons_of_mem _ hd)

/-! ### Picking a cycle -/

/-- The first entry satisfying `p`, and the list of the other entries. -/
def pick {β : Type*} (p : β → Bool) : List β → Option (β × List β)
  | [] => none
  | a :: l => if p a then some (a, l) else (pick p l).map fun q => (q.1, a :: q.2)

theorem pick_some {β : Type*} {p : β → Bool} : ∀ {l : List β} {b : β} {l' : List β},
    pick p l = some (b, l') → p b = true ∧ l.Perm (b :: l')
  | [], _, _, h => by simp [pick] at h
  | a :: l, b, l', h => by
    unfold pick at h
    split_ifs at h with ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, List.Perm.refl _⟩
    · cases hq : pick p l with
      | none => simp [hq] at h
      | some q =>
        obtain ⟨b', l''⟩ := q
        rw [hq] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := pick_some hq
        exact ⟨h1, (h2.cons a).trans (List.Perm.swap b' a l'')⟩

theorem pick_none {β : Type*} {p : β → Bool} : ∀ {l : List β}, pick p l = none →
    ∀ b ∈ l, p b = false
  | [], _, _, hb => by simp at hb
  | a :: l, h, b, hb => by
    unfold pick at h
    split_ifs at h with ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · simpa using ha
      · cases hq : pick p l with
        | none => exact pick_none hq b hb
        | some q => rw [hq] at h; simp at h

theorem pick_map {β γ : Type*} (f : β → γ) (p : γ → Bool) : ∀ l : List β,
    pick p (l.map f) = (pick (p ∘ f) l).map fun q => (f q.1, q.2.map f)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, pick, Function.comp_apply]
    split_ifs with h
    · rfl
    · rw [pick_map f p l, Option.map_map, Option.map_map]
      rfl

theorem pick_cycles {p : List (α × F₂) → Bool} {cs : List (SCycle α)}
    {x : List (α × F₂)} {o' : List (List (α × F₂))}
    (h : pick p (cs.map SCycle.steps) = some (x, o')) :
    ∃ (c : SCycle α) (cs' : List (SCycle α)), c.steps = x ∧ cs'.map SCycle.steps = o' ∧
      p c.steps = true ∧ cs.Perm (c :: cs') := by
  rw [pick_map] at h
  cases hq : pick (p ∘ SCycle.steps) cs with
  | none => rw [hq] at h; simp at h
  | some q =>
    obtain ⟨c, cs'⟩ := q
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := pick_some hq
    exact ⟨c, cs', h.1, h.2, h1, h2⟩

theorem pick_cycles_none {p : List (α × F₂) → Bool} {cs : List (SCycle α)}
    (h : pick p (cs.map SCycle.steps) = none) : ∀ c ∈ cs, p c.steps = false := by
  rw [pick_map] at h
  cases hq : pick (p ∘ SCycle.steps) cs with
  | none => exact fun c hc => pick_none hq c hc
  | some q => rw [hq] at h; simp at h

/-! ### Rotations -/

/-- Rotate a list to start at position `i`. -/
def rotL {β : Type*} (i : ℕ) (l : List β) : List β := l.drop i ++ l.take i

/-- The rotation of a cycle to start at position `i`. -/
def rotC (c : SCycle α) (i : ℕ) : SCycle α :=
  c.rot (c.steps.take i) (c.steps.drop i) (List.take_append_drop i _).symm

theorem rotC_steps (c : SCycle α) (i : ℕ) : (rotC c i).steps = rotL i c.steps := rfl

theorem rotC_equiv (c : SCycle α) (i : ℕ) : SCycle.Equiv' c (rotC c i) :=
  SCycle.Equiv'.rot _ _ _ _

theorem rotL_append {β : Type*} (l₁ l₂ : List β) : rotL l₁.length (l₁ ++ l₂) = l₂ ++ l₁ := by
  simp [rotL]

theorem rotL_length {β : Type*} (i : ℕ) (l : List β) : (rotL i l).length = l.length := by
  simp only [rotL, List.length_append, List.length_drop, List.length_take]
  omega

variable [DecidableEq α]

/-- The rotation with `x` as second vertex. -/
def atV (x : α) (l : List (α × F₂)) : Option (List (α × F₂)) :=
  (List.range l.length).findSome? fun i =>
    match rotL i l with
    | p :: q :: r => if q.1 = x then some (p :: q :: r) else none
    | _ => none

/-- The rotation whose first step is an edge `ab` of sign `t`. -/
def atE (a b : α) (t : F₂) (l : List (α × F₂)) : Option (List (α × F₂)) :=
  (List.range l.length).findSome? fun i =>
    match rotL i l with
    | p :: q :: r => if p.2 = t ∧ s(p.1, q.1) = s(a, b) then some (p :: q :: r) else none
    | _ => none

theorem atV_spec {x : α} {l m : List (α × F₂)} (h : atV x l = some m) :
    ∃ i p q r, rotL i l = m ∧ m = p :: q :: r ∧ q.1 = x := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  revert hi
  generalize hm' : rotL i l = m'
  intro hi
  match m', hi with
  | p :: q :: r, hi =>
    simp only at hi
    split_ifs at hi with hq
    simp only [Option.some.injEq] at hi
    exact ⟨i, p, q, r, hm'.trans hi, hi.symm, hq⟩

theorem atE_spec {a b : α} {t : F₂} {l m : List (α × F₂)} (h : atE a b t l = some m) :
    ∃ i p q r, rotL i l = m ∧ m = p :: q :: r ∧ p.2 = t ∧ s(p.1, q.1) = s(a, b) := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  revert hi
  generalize hm' : rotL i l = m'
  intro hi
  match m', hi with
  | p :: q :: r, hi =>
    simp only at hi
    split_ifs at hi with hq
    simp only [Option.some.injEq] at hi
    exact ⟨i, p, q, r, hm'.trans hi, hi.symm, hq.1, hq.2⟩

theorem atV_isSome {x : α} {l : List (α × F₂)} (hx : x ∈ l.map Prod.fst) (h2 : 2 ≤ l.length) :
    ∃ m, atV x l = some m := by
  rcases hm : atV x l with _ | m
  · exfalso
    have hall := List.findSome?_eq_none_iff.mp hm
    simp only [List.mem_map] at hx
    obtain ⟨⟨x', s'⟩, hmem, rfl⟩ := hx
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    by_cases hl₁ : l₁ = []
    · subst hl₁
      simp only [List.nil_append, List.length_cons] at h2 hall
      have hl₂ : l₂ ≠ [] := by rintro rfl; simp at h2
      have e := List.dropLast_append_getLast hl₂
      set l₂' := l₂.dropLast
      set p := l₂.getLast hl₂
      have hrot : rotL ((x', s') :: l₂').length ([] ++ (x', s') :: l₂) =
          p :: (x', s') :: l₂' := by
        rw [List.nil_append, ← e, ← List.cons_append, rotL_append]; rfl
      have hlen : ((x', s') :: l₂').length < l₂.length + 1 := by
        have := congrArg List.length e
        simp only [List.length_append, List.length_singleton] at this
        simp only [List.length_cons]; omega
      have := hall ((x', s') :: l₂').length (by simpa using hlen)
      rw [List.nil_append] at hrot
      rw [hrot] at this
      simp at this
    · have e := List.dropLast_append_getLast hl₁
      set l₁' := l₁.dropLast
      set p := l₁.getLast hl₁
      have hrot : rotL l₁'.length (l₁ ++ (x', s') :: l₂) = p :: (x', s') :: (l₂ ++ l₁') := by
        rw [← e, List.append_assoc, rotL_append]; simp
      have hlen : l₁'.length < (l₁ ++ (x', s') :: l₂).length := by
        have := congrArg List.length e
        simp only [List.length_append, List.length_singleton] at this
        simp only [List.length_append, List.length_cons]; omega
      have := hall l₁'.length (by simpa using hlen)
      rw [hrot] at this
      simp at this
  · exact ⟨m, rfl⟩

theorem atE_isSome {a b : α} {t : F₂} {l : List (α × F₂)}
    (he : (s(a, b), t) ∈ cycEdges l) (h2 : 2 ≤ l.length) : ∃ m, atE a b t l = some m := by
  rcases hm : atE a b t l with _ | m
  · exfalso
    have hall := List.findSome?_eq_none_iff.mp hm
    obtain ⟨p₀, r₀, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (l := l) (by omega))
    change _ ∈ pathEdges (p₀ :: r₀) p₀.1 at he
    obtain ⟨l₁, p, l₂, hl, hx⟩ := mem_pathEdges.mp he
    obtain ⟨hx1, hx2⟩ := Prod.mk.inj hx
    rw [hl] at hall h2
    rcases l₂ with _ | ⟨q, l₂'⟩
    · -- the edge closes the cycle
      have hl₁ : l₁ ≠ [] := by rintro rfl; simp at h2
      obtain ⟨q, l₁', rfl⟩ := List.exists_cons_of_ne_nil hl₁
      have hq : p₀ = q := by
        simp only [List.cons_append, List.cons.injEq] at hl; exact hl.1
      have hrot : rotL (q :: l₁').length (q :: l₁' ++ [p]) = p :: q :: l₁' := by
        rw [rotL_append]; rfl
      have := hall (q :: l₁').length (by simp)
      rw [hrot] at this
      simp only [firstOr_nil, hq] at hx1
      simp only [hx2, ← hx1, and_self, ite_true] at this
      exact absurd this (by simp)
    · have hrot : rotL l₁.length (l₁ ++ p :: q :: l₂') = p :: q :: (l₂' ++ l₁) := by
        rw [rotL_append]; rfl
      have := hall l₁.length (by simp)
      rw [hrot] at this
      simp only [firstOr_cons] at hx1
      simp only [hx2, ← hx1, and_self, ite_true] at this
      exact absurd this (by simp)
  · exact ⟨m, rfl⟩

/-- Does the cycle contain the edge `ab` of sign `t`. -/
def hasE (a b : α) (t : F₂) (l : List (α × F₂)) : Bool := (atE a b t l).isSome

/-- Does the cycle pass through `x`. -/
def hasV (x : α) (l : List (α × F₂)) : Bool := decide (x ∈ l.map Prod.fst)

theorem hasV_iff (c : SCycle α) (x : α) : hasV x c.steps = true ↔ x ∈ c.verts := by
  simp [hasV, SCycle.verts]

omit [DecidableEq α] in
theorem mem_edges_of_rot (c : SCycle α) (i : ℕ) {p q : α × F₂} {r : List (α × F₂)}
    (h : rotL i c.steps = p :: q :: r) : (s(p.1, q.1), p.2) ∈ c.edges := by
  rw [← (rotC_equiv c i).edges, SCycle.mem_edges_iff, rotC_steps, h]
  simp [cycEdges_cons_cons]

theorem hasE_iff (c : SCycle α) (a b : α) (t : F₂) :
    hasE a b t c.steps = true ↔ (s(a, b), t) ∈ c.edges := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨i, p, q, r, hi, rfl, hp, hpq⟩ := atE_spec hm
    have := mem_edges_of_rot c i hi
    rwa [hpq, hp] at this
  · intro h
    obtain ⟨m, hm⟩ := atE_isSome ((SCycle.mem_edges_iff c _).mp h) c.two_le
    simp [hasE, hm]

/-! ### The cycle seen from a vertex -/

theorem firstOr_of_ne_nil {l : List (α × F₂)} (h : l ≠ []) (z z' : α) :
    firstOr l z = firstOr l z' := by
  cases l with
  | nil => exact absurd rfl h
  | cons p l => rfl

/-- The edges of a cycle whose step list starts with a walk `P`. -/
theorem cycEdges_front {P rest : List (α × F₂)} (hP : P ≠ []) {x0 : α}
    (hx : firstOr P x0 = x0) :
    cycEdges (P ++ rest) = pathEdges P (firstOr rest x0) ++ pathEdges rest x0 := by
  rw [cycEdges_eq _ x0, firstOr_append, firstOr_of_ne_nil hP _ x0, hx, pathEdges_append]

theorem atV_cycle (c : SCycle α) {x : α} {m : List (α × F₂)} (hm : atV x c.steps = some m) :
    ∃ y s s' r, m = (y, s) :: (x, s') :: r ∧
      c.edges = (s(y, x), s) ::ₘ (s(x, firstOr r y), s') ::ₘ (pathEdges r y : Multiset _) ∧
      (y :: x :: r.map Prod.fst).Nodup ∧ c.verts.Perm (y :: x :: r.map Prod.fst) ∧
      c.parity = s + s' + (r.map Prod.snd).sum := by
  obtain ⟨i, ⟨y, s⟩, ⟨x', s'⟩, r, hi, rfl, rfl⟩ := atV_spec hm
  have he := rotC_equiv c i
  have hst : (rotC c i).steps = (y, s) :: (x', s') :: r := by rw [rotC_steps, hi]
  refine ⟨y, s, s', r, rfl, ?_, ?_, ?_, ?_⟩
  · rw [← he.edges]
    simp [SCycle.edges, hst, cycEdges_cons_cons]
  · have := (rotC c i).nodup
    rw [hst] at this
    simpa using this
  · have := he.verts
    rw [SCycle.verts, hst] at this
    simpa using this.symm
  · rw [← he.parity]
    simp only [SCycle.parity, hst, List.map_cons, List.sum_cons]
    abel

theorem not_mem_pathEdges_of_nodup {y x : α} {r : List (α × F₂)}
    (hnd : (y :: x :: r.map Prod.fst).Nodup) :
    ∀ e : SEdge α, e ∈ ((pathEdges r y : List (SEdge α)) : Multiset (SEdge α)) → x ∉ e.1 :=
  fun _ he => not_mem_of_mem_pathEdges_tail hnd (Multiset.mem_coe.mp he)

theorem firstOr_ne_of_nodup {y x : α} {r : List (α × F₂)}
    (hnd : (y :: x :: r.map Prod.fst).Nodup) : firstOr r y ≠ x := by
  cases r with
  | nil => exact fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
  | cons q r =>
    intro h
    simp only [firstOr_cons] at h
    simp only [List.map_cons] at hnd
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (h ▸ List.mem_cons_self)

/-! ### Suppressing a vertex of a cycle -/

/-- Suppress the vertex `w` of a cycle: its two edges become one edge, of the sum of the
signs. -/
def contr (w : α) (l : List (α × F₂)) : List (α × F₂) :=
  match atV w l with
  | some ((y, s) :: (_, s') :: r) => (y, s + s') :: r
  | _ => l

/-- The sum of the signs of the two edges of a cycle at `w`. -/
def wsum (w : α) (l : List (α × F₂)) : F₂ :=
  match atV w l with
  | some ((_, s) :: (_, s') :: _) => s + s'
  | _ => 0

/-- **Contract a vertex `w` of a cycle** whose two edges at `w` go to `A` and `B`
(the computable form of `SCycle.contract`). -/
theorem contr_spec (c : SCycle α) {A w B : α} {u v : F₂} {Rc : SGraph α}
    (hc : c.edges = (s(w, B), u) ::ₘ Rc)
    (hst : star c.edges w = (s(w, B), u) ::ₘ (s(A, w), v) ::ₘ 0) (hAB : A ≠ B) :
    ∃ (d : SCycle α) (Rc' : SGraph α), d.steps = contr w c.steps ∧
      Rc = (s(A, w), v) ::ₘ Rc' ∧ d.edges = (s(A, B), v + u) ::ₘ Rc' ∧
      d.parity = c.parity ∧ wsum w c.steps = v + u := by
  have hwc : w ∈ c.verts :=
    c.verts_mem_of_mem_edges (by rw [hc]; exact Multiset.mem_cons_self _ _) (Sym2.mem_mk_left _ _)
  obtain ⟨m, hm⟩ := atV_isSome hwc c.two_le
  obtain ⟨y, s, s', r, rfl, hce, hnd, -, hpar⟩ := atV_cycle c hm
  obtain ⟨R₀, hR₀, hwR₀⟩ := c.split_star hst
  have hy : y ≠ w := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
  have hz : firstOr r y ≠ w := firstOr_ne_of_nodup hnd
  have h2 : (s(A, w), v) ::ₘ (s(w, B), u) ::ₘ R₀ =
      (s(y, w), s) ::ₘ (s(w, firstOr r y), s') ::ₘ (pathEdges r y : Multiset _) := by
    rw [Multiset.cons_swap, ← hR₀, hce]
  obtain ⟨hRR, hcase⟩ := star_two_match h2 hwR₀ (not_mem_pathEdges_of_nodup hnd) hy hz
  have hyz : y ≠ firstOr r y := by
    rcases hcase with ⟨rfl, -, h, -⟩ | ⟨rfl, -, h, -⟩
    · rw [h]; exact hAB
    · rw [h]; exact Ne.symm hAB
  have hr : r ≠ [] := by rintro rfl; exact hyz rfl
  have hRc : Rc = (s(A, w), v) ::ₘ R₀ := by
    rw [hc] at hR₀
    rw [(Multiset.cons_inj_right _).mp hR₀]
  let d : SCycle α :=
    { steps := (y, s + s') :: r
      two_le := by
        have := List.length_pos_iff.mpr hr
        simp; omega
      nodup := by
        simp only [List.map_cons] at hnd ⊢
        exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ h),
          (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩ }
  refine ⟨d, R₀, by unfold contr; rw [hm], hRc, ?_, ?_, ?_⟩
  · show ((cycEdges ((y, s + s') :: r) : List (SEdge α)) : Multiset (SEdge α)) = _
    simp only [cycEdges, pathEdges_cons]
    rw [hRR]
    rcases hcase with ⟨rfl, rfl, h, rfl⟩ | ⟨rfl, rfl, h, rfl⟩
    · rw [h]; rfl
    · rw [h, Sym2.eq_swap, add_comm]; rfl
  · rw [hpar]
    show (((y, s + s') :: r).map Prod.snd).sum = _
    simp only [List.map_cons, List.sum_cons]
  · show (match atV w c.steps with
      | some ((_, s) :: (_, s') :: _) => s + s'
      | _ => 0) = v + u
    rw [hm]
    rcases hcase with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩
    · rfl
    · exact add_comm _ _

/-! ### Replacing an edge by a walk -/

/-- Replace the edge `ab` of sign `t` of a cycle by the walk `P` from `a` to `b` (traversed
backwards if the cycle traverses the edge from `b` to `a`). -/
def replEdge (a b : α) (t : F₂) (P : List (α × F₂)) (l : List (α × F₂)) : List (α × F₂) :=
  match atE a b t l with
  | some (p :: r) => (if p.1 = a then P else revPath P b) ++ r
  | _ => l

/-- **Replace an edge by a walk** (the computable form of `SCycle.replaceEdge`). -/
theorem replEdge_spec (c : SCycle α) {a b : α} {t : F₂}
    (hx : (s(a, b), t) ∈ c.edges) (P : List (α × F₂)) (hP : P ≠ [])
    (ha : firstOr P b = a) (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, v ∉ c.verts) :
    ∃ c' : SCycle α, c'.steps = replEdge a b t P c.steps ∧
      (s(a, b), t) ::ₘ c'.edges = (pathEdges P b : Multiset _) + c.edges ∧
      c'.parity + t = (P.map Prod.snd).sum + c.parity ∧
      ∀ v, v ∈ c'.verts ↔ v ∈ c.verts ∨ v ∈ (P.map Prod.fst).tail := by
  obtain ⟨m, hm⟩ := atE_isSome ((SCycle.mem_edges_iff c _).mp hx) c.two_le
  obtain ⟨i, p, q, rest, hi, rfl, rfl, hab'⟩ := atE_spec hm
  have hab := hab'.symm
  set c₁ := rotC c i with hc₁def
  have hc₁ := rotC_equiv c i
  have hst : c₁.steps = p :: q :: rest := by rw [hc₁def, rotC_steps, hi]
  have hrep : replEdge a b p.2 P c.steps =
      (if p.1 = a then P else revPath P b) ++ q :: rest := by
    unfold replEdge; rw [hm]
  have hv₁ : c₁.verts = p.1 :: q.1 :: rest.map Prod.fst := by simp [SCycle.verts, hst]
  have hnd₁ : (p.1 :: q.1 :: rest.map Prod.fst).Nodup := hv₁ ▸ c₁.nodup
  have hmem : ∀ v, v ∈ c.verts ↔ v ∈ c₁.verts := fun v ↦ hc₁.verts.mem_iff.symm
  obtain ⟨p₀, P', rfl⟩ := List.exists_cons_of_ne_nil hP
  simp only [firstOr_cons] at ha
  subst ha
  simp only [List.map_cons, List.tail_cons] at hnd hfresh ⊢
  have hfresh' : ∀ v ∈ P'.map Prod.fst, v ∉ p.1 :: q.1 :: rest.map Prod.fst := by
    intro v hv
    rw [← hv₁, ← hmem]
    exact hfresh v hv
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the cycle traverses `a → b`
    rw [ite_eq_left h1.symm] at hrep
    have hnd' : ((p₀ :: P').map Prod.fst ++ (q :: rest).map Prod.fst).Nodup := by
      simp only [List.map_cons, List.cons_append]
      rw [h1]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hfresh' _ hm (List.mem_cons_self)
        · exact (List.nodup_cons.mp hnd₁).1 hm
      · refine List.nodup_append.mpr ⟨hnd, (List.nodup_cons.mp hnd₁).2, ?_⟩
        intro u hu w hw huw
        subst huw
        exact hfresh' u hu (List.mem_cons_of_mem _ hw)
    refine ⟨c₁.splice hst (p₀ :: P') (by simp) hnd', ?_, ?_, ?_, ?_⟩
    · rw [hrep]; rfl
    · have := c₁.splice_edges hst (p₀ :: P') (by simp) (by simp [h1]) hnd'
      rw [hab, this, ← h2, hc₁.edges]
    · have := c₁.splice_parity hst (p₀ :: P') (by simp) hnd'
      rw [hc₁.parity] at this
      exact this
    · intro v
      rw [SCycle.splice_verts, hmem, hv₁]
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
      rw [h1]
      tauto
  · -- the cycle traverses `b → a`: splice in the reversed walk
    have hne : ¬ p.1 = p₀.1 := fun h =>
      (List.nodup_cons.mp hnd₁).1 (by rw [h, h1]; exact List.mem_cons_self)
    rw [ite_eq_right hne] at hrep
    set Q := revPath (p₀ :: P') b with hQdef
    have hQne : Q ≠ [] := by
      intro h; have := congrArg List.length h; simp [Q, length_revPath] at this
    have hQperm : (Q.map Prod.fst).Perm (b :: P'.map Prod.fst) := by
      have := revPath_verts_perm (p₀ :: P') b (by simp)
      simpa using this
    have hnd' : (Q.map Prod.fst ++ (q :: rest).map Prod.fst).Nodup := by
      refine (List.Perm.nodup_iff (hQperm.append_right _)).mpr ?_
      simp only [List.map_cons, List.cons_append]
      rw [h2]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hfresh' _ hm (List.mem_cons_self)
        · exact (List.nodup_cons.mp hnd₁).1 hm
      · refine List.nodup_append.mpr ⟨hnd, (List.nodup_cons.mp hnd₁).2, ?_⟩
        intro u hu w hw huw
        subst huw
        exact hfresh' u hu (List.mem_cons_of_mem _ hw)
    refine ⟨c₁.splice hst Q hQne hnd', ?_, ?_, ?_, ?_⟩
    · rw [hrep]; rfl
    · have := c₁.splice_edges hst Q hQne
        (by rw [hQdef, firstOr_revPath _ _ (by simp) _, h2]) hnd'
      rw [hab, this, hc₁.edges]
      congr 1
      have hp := pathEdges_revPath_perm (p₀ :: P') b
      simp only [firstOr_cons] at hp
      rw [← h1]
      exact Multiset.coe_eq_coe.mpr hp
    · have := c₁.splice_parity hst Q hQne hnd'
      rw [hc₁.parity] at this
      rw [this, hQdef, map_snd_revPath_sum]
      simp
    · intro v
      rw [SCycle.splice_verts, hmem, hv₁, List.mem_append, hQperm.mem_iff]
      simp only [List.map_cons, List.mem_cons]
      rw [h2]
      tauto

/-! ### Re-routing a cycle at a vertex -/

/-- Replace the two edges of a cycle at `x` by a walk: by `P` (a walk from `p` to `q`) if the
edge of the cycle into `x` is `E = (xp, u₁)`, by `P` reversed otherwise. -/
def orientRe (x : α) (E : SEdge α) (P : List (α × F₂)) (q : α) (l : List (α × F₂)) :
    List (α × F₂) :=
  match atV x l with
  | some ((y, s) :: _ :: r) => (if (s(y, x), s) = E then P else revPath P q) ++ r
  | _ => l

/-- **Re-routing a cycle at a vertex with known star** (the computable form of
`SCycle.reroute_star`). -/
theorem orientRe_spec (c : SCycle α) {x p q : α} {u₁ u₂ : F₂}
    (hst : star c.edges x = (s(x, p), u₁) ::ₘ (s(x, q), u₂) ::ₘ 0)
    (P : List (α × F₂)) (hP : P ≠ []) (ha : firstOr P q = p)
    (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, v ∉ c.verts ∨ v = x)
    (hlen : P.length = 1 → p ≠ q) :
    ∃ (c' : SCycle α) (Rc : SGraph α), c'.steps = orientRe x (s(x, p), u₁) P q c.steps ∧
      c.edges = (s(x, p), u₁) ::ₘ (s(x, q), u₂) ::ₘ Rc ∧
      c'.edges = (pathEdges P q : Multiset _) + Rc ∧
      c'.parity + u₁ + u₂ = (P.map Prod.snd).sum + c.parity := by
  have hxc : x ∈ c.verts := by
    have : (s(x, p), u₁) ∈ star c.edges x := by rw [hst]; exact Multiset.mem_cons_self _ _
    exact c.verts_mem_of_mem_edges (Multiset.mem_of_le (star_le _ _) this)
      (Sym2.mem_mk_left _ _)
  obtain ⟨m, hm⟩ := atV_isSome hxc c.two_le
  obtain ⟨y, s, s', r, rfl, hce, hnd₁, hperm, hpar⟩ := atV_cycle c hm
  obtain ⟨Rc, hRc, hxRc⟩ := c.split_star hst
  have hy : y ≠ x := fun h => (List.nodup_cons.mp hnd₁).1 (h ▸ List.mem_cons_self)
  have hz : firstOr r y ≠ x := firstOr_ne_of_nodup hnd₁
  have h2 : (s(p, x), u₁) ::ₘ (s(x, q), u₂) ::ₘ Rc =
      (s(y, x), s) ::ₘ (s(x, firstOr r y), s') ::ₘ (pathEdges r y : Multiset _) := by
    rw [Sym2.eq_swap (a := p), ← hRc, hce]
  obtain ⟨hRR, hcase⟩ := star_two_match h2 hxRc (not_mem_pathEdges_of_nodup hnd₁) hy hz
  have hrep : orientRe x (s(x, p), u₁) P q c.steps =
      (if (s(y, x), s) = (s(x, p), u₁) then P else revPath P q) ++ r := by
    unfold orientRe; rw [hm]
  have hyc : y ∈ c.verts := hperm.symm.subset List.mem_cons_self
  have hPv : P.map Prod.fst = p :: (P.map Prod.fst).tail := by
    obtain ⟨p₀, P', rfl⟩ := List.exists_cons_of_ne_nil hP
    simp only [firstOr_cons] at ha
    simp [ha]
  -- the inserted walk goes from `y` to `z = firstOr r y`
  obtain ⟨Q, hQ, hQne, hQy, hQe, hQs, hQv, hQl, hyz⟩ : ∃ Q : List (α × F₂),
      (if (s(y, x), s) = (s(x, p), u₁) then P else revPath P q) = Q ∧ Q ≠ [] ∧
      firstOr Q y = y ∧
      ((pathEdges Q (firstOr r y) : List (SEdge α)) : Multiset (SEdge α)) =
        ((pathEdges P q : List (SEdge α)) : Multiset (SEdge α)) ∧
      (Q.map Prod.snd).sum = (P.map Prod.snd).sum ∧
      (Q.map Prod.fst).Perm (y :: (P.map Prod.fst).tail) ∧ Q.length = P.length ∧
      ((y = p ∧ firstOr r y = q) ∨ (y = q ∧ firstOr r y = p)) := by
    by_cases hE : (s(y, x), s) = (s(x, p), u₁)
    · rw [ite_eq_left hE]
      obtain ⟨hE1, -⟩ := Prod.mk.inj hE
      have hyp : y = p := by
        rcases Sym2.eq_iff.mp hE1 with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hy
        · exact h
      have hzq : firstOr r y = q := by
        rcases hcase with ⟨-, -, h, -⟩ | ⟨h1, -, h, -⟩
        · exact h
        · rw [h, ← hyp, h1]
      refine ⟨P, rfl, hP, ?_, by rw [hzq], rfl, ?_, rfl, Or.inl ⟨hyp, hzq⟩⟩
      · rw [firstOr_of_ne_nil hP y q, ha, hyp]
      · rw [hyp]; exact List.Perm.of_eq hPv
    · rw [ite_eq_right hE]
      have hc2 : y = q ∧ s = u₂ ∧ firstOr r y = p ∧ s' = u₁ := by
        rcases hcase with ⟨h1, h2, -, -⟩ | h
        · exact absurd (by rw [h1, h2, Sym2.eq_swap]) hE
        · exact h
      obtain ⟨hyq, -, hzp, -⟩ := hc2
      have hQne : revPath P q ≠ [] := by
        intro h; have := congrArg List.length h; simp [length_revPath] at this
        exact hP this
      refine ⟨revPath P q, rfl, hQne, ?_, ?_, map_snd_revPath_sum _ _, ?_, length_revPath _ _,
        Or.inr ⟨hyq, hzp⟩⟩
      · rw [firstOr_revPath _ _ hP, hyq]
      · rw [hzp, ← ha]
        exact Multiset.coe_eq_coe.mpr (pathEdges_revPath_perm P q)
      · rw [hyq]; exact revPath_verts_perm P q hP
  rw [hQ] at hrep
  have hyt : y ∉ (P.map Prod.fst).tail := fun h => by
    rcases hfresh y h with h' | h'
    · exact h' hyc
    · exact hy h'
  have hnodup : ((Q ++ r).map Prod.fst).Nodup := by
    rw [List.map_append]
    refine (List.Perm.nodup_iff (hQv.append_right _)).mpr ?_
    rw [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd, ?_, ?_⟩⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact hyt h
      · exact (List.nodup_cons.mp hnd₁).1 (List.mem_cons_of_mem _ h)
    · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd₁).2).2
    · intro u hu w hw huw
      subst huw
      have huc : u ∈ c.verts :=
        hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      rcases hfresh u hu with h' | h'
      · exact h' huc
      · subst h'
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd₁).2).1 hw
  have htwo : 2 ≤ (Q ++ r).length := by
    rcases r with _ | ⟨r₀, r⟩
    · simp only [List.append_nil]
      rw [hQl]
      rcases Nat.lt_or_ge P.length 2 with h | h
      · exfalso
        have h1 : P.length = 1 := by have := List.length_pos_iff.mpr hP; omega
        apply hlen h1
        rcases hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; rfl
        · rw [← h1, ← h2]; rfl
      · exact h
    · have := List.length_pos_iff.mpr hQne
      simp; omega
  let c' : SCycle α := ⟨Q ++ r, htwo, hnodup⟩
  refine ⟨c', Rc, hrep.symm, hRc, ?_, ?_⟩
  · show ((cycEdges (Q ++ r) : List (SEdge α)) : Multiset (SEdge α)) = _
    rw [cycEdges_front hQne hQy, ← Multiset.coe_add, hQe, hRR]
  · show ((Q ++ r).map Prod.snd).sum + u₁ + u₂ = _
    rw [List.map_append, List.sum_append, hQs, hpar]
    rcases hcase with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩
    · abel
    · abel

end GraphPuzzles.EvenCycles.Algo.Supp
