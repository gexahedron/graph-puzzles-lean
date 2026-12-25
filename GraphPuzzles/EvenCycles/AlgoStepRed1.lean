module

public import GraphPuzzles.EvenCycles.Identify

@[expose] public section

/-!
# Step `red` of Theorem 1.3 (Lemma 4.2), I: programs on the step lists of cycles

The proof of Lemma 4.2 (`Pres.reduce_unmarked`, `HasECD.identify`) modifies two cycles of a
decomposition by the elementary surgery of `Surgery.lean`: a vertex is suppressed
(`SCycle.removeVertex`), an edge is replaced by a path (`SCycle.replaceEdge`), the sign of an
edge is changed (`SCycle.resign`), and two vertices are identified (`IsECD.map`). Those lemmas
are existential (they rotate the cycle to a suitable position). Here each operation is a
computable function on step lists, and the lemmas are restated with the steps of the new cycle
given by the function:

* `pickL P l` — the first entry of `l` satisfying `P`, and the list without it;
* `renS w p` — rename `w` to `p` in a step list;
* `rotE e l` — rotate the step list of a cycle so that the edge `e` is its first edge;
* `replE a b t P l` — replace the edge `ab` of sign `t` by the walk `P` (`replaceEdgeC`,
  `resignC` for a walk of one step);
* `delV x l` — suppress the vertex `x` (`removeVertexC`);
* `IsECD.map_steps` — `IsECD.map` with the steps of the renamed cycles.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepRed

open GraphPuzzles GraphPuzzles.EvenCycles

variable {α β : Type*}

/-! ### Picking an entry of a list -/

/-- The first entry of a list satisfying `P`, with the remaining entries in their order. -/
def pickL (P : β → Bool) : List β → Option (β × List β)
  | [] => none
  | x :: l => if P x then some (x, l) else (pickL P l).map fun yr => (yr.1, x :: yr.2)

theorem pickL_some {P : β → Bool} {l : List β} {y : β} {r : List β}
    (h : pickL P l = some (y, r)) : P y = true ∧ ∃ l₁ l₂, l = l₁ ++ y :: l₂ ∧ r = l₁ ++ l₂ := by
  induction l generalizing y r with
  | nil => simp [pickL] at h
  | cons x l ih =>
    by_cases hx : P x = true
    · simp only [pickL, hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hx, [], l, rfl, rfl⟩
    · simp only [pickL, hx, Bool.false_eq_true, ite_false] at h
      cases h' : pickL P l with
      | none => rw [h'] at h; simp at h
      | some yr =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hP, l₁, l₂, h1, h2⟩ := ih (y := yr.1) (r := yr.2) h'
        exact ⟨hP, x :: l₁, l₂, by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem pickL_none {P : β → Bool} {l : List β} (h : pickL P l = none) : ∀ x ∈ l, P x = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : P x = true
    · simp [pickL, hx] at h
    · simp only [pickL, hx, Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa using hx
      · exact ih h y hy

theorem pickL_map (P : β → Bool) (f : α → β) (l : List α) :
    pickL P (l.map f) = (pickL (P ∘ f) l).map fun yr => (f yr.1, yr.2.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, pickL, Function.comp]
    by_cases hx : P (f x) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ite_false, ih, Option.map_map]
      rfl

/-! ### Renaming -/

/-- Rename the vertex `w` to `p` in a step list. -/
def renS [DecidableEq α] (w p : α) (s : List (α × F₂)) : List (α × F₂) :=
  s.map (Prod.map (fun x => if x = w then p else x) id)

/-- **`IsECD.map` with the steps of the renamed cycles.** -/
theorem IsECD.map_steps {H : SGraph α} {cs : List (SCycle α)} (h : IsECD H cs) (f : α → β)
    (hf : ∀ c ∈ cs, Set.InjOn f {v | v ∈ c.verts}) :
    ∃ cs' : List (SCycle β),
      cs'.map SCycle.steps = (cs.map SCycle.steps).map (List.map (Prod.map f id)) ∧
      IsECD (H.map (emap f)) cs' := by
  refine ⟨cs.attach.map fun c ↦ c.1.map f (hf c.1 c.2), ?_, ?_, ?_⟩
  · rw [List.map_map, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val cs, List.map_map]
    rfl
  · unfold IsDecomp
    rw [← h.1]
    rw [← map_list_sum, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val cs, List.map_map]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    exact SCycle.map_edges f c.1 _
  · intro d hd
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
    rw [SCycle.map_parity]
    exact h.2 c.1 c.2

/-- **`IsECD.identify_of_sep` with the steps of the renamed cycles.** -/
theorem IsECD.identify_of_sep_steps [DecidableEq α] {H : SGraph α} {cs : List (SCycle α)}
    (h : IsECD H cs) {p w : α} (hsep : ∀ c ∈ cs, ¬ (p ∈ c.verts ∧ w ∈ c.verts)) :
    ∃ cs' : List (SCycle α), cs'.map SCycle.steps = (cs.map SCycle.steps).map (renS w p) ∧
      IsECD (H.map (emap fun x ↦ if x = w then p else x)) cs' := by
  refine IsECD.map_steps h _ fun c hc x hx y hy hxy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx hy
  by_cases hxw : x = w <;> by_cases hyw : y = w
  · rw [hxw, hyw]
  · simp only [hxw, hyw, ite_true, ite_false] at hxy
    subst hxw; subst hxy
    exact absurd ⟨hy, hx⟩ (hsep c hc)
  · simp only [hxw, hyw, ite_true, ite_false] at hxy
    subst hyw; subst hxy
    exact absurd ⟨hx, hy⟩ (hsep c hc)
  · simpa [hxw, hyw] using hxy

/-! ### Rotations -/

theorem length_cycEdges' (l : List (α × F₂)) : (cycEdges l).length = l.length := by
  cases l with
  | nil => rfl
  | cons p l => exact length_pathEdges _ _

theorem cycEdges_append_swap (l₁ l₂ : List (α × F₂)) :
    cycEdges (l₂ ++ l₁) = (cycEdges (l₁ ++ l₂)).rotate l₁.length := by
  rcases l₁ with _ | ⟨p, r⟩
  · simp
  rcases l₂ with _ | ⟨q, r'⟩
  · simp only [List.nil_append, List.append_nil]
    rw [← length_cycEdges' (p :: r), List.rotate_length]
  rw [cycEdges_eq _ p.1, cycEdges_eq ((p :: r) ++ (q :: r')) p.1, pathEdges_append,
    pathEdges_append]
  simp only [firstOr_append, firstOr_cons]
  rw [show (p :: r).length = (pathEdges (p :: r) q.1).length by simp,
    List.rotate_append_length_eq]

/-- Rotating the steps of a cycle rotates its edges. -/
theorem cycEdges_rotate (l : List (α × F₂)) (n : ℕ) :
    cycEdges (l.rotate n) = (cycEdges l).rotate n := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]; rfl
  rw [← List.rotate_mod l, ← List.rotate_mod (cycEdges l), length_cycEdges']
  obtain ⟨m, hm, hle⟩ : ∃ m, n % l.length = m ∧ m ≤ l.length := ⟨_, rfl, (Nat.mod_lt _ hpos).le⟩
  rw [hm, List.rotate_eq_drop_append_take hle]
  conv_rhs => rw [← List.take_append_drop m l]
  rw [cycEdges_append_swap, List.length_take, min_eq_left hle]

/-- A rotation of a cycle. -/
theorem SCycle.exists_rotate (c : SCycle α) (n : ℕ) :
    ∃ c' : SCycle α, SCycle.Equiv' c c' ∧ c'.steps = c.steps.rotate n := by
  have hpos : 0 < c.steps.length := by have := c.two_le; omega
  obtain ⟨m, hm, hle⟩ : ∃ m, n % c.steps.length = m ∧ m ≤ c.steps.length :=
    ⟨_, rfl, (Nat.mod_lt _ hpos).le⟩
  refine ⟨c.rot (c.steps.take m) (c.steps.drop m) (List.take_append_drop m c.steps).symm,
    SCycle.Equiv'.rot _ _ _ _, ?_⟩
  simp only [SCycle.rot]
  rw [← List.rotate_mod, hm, List.rotate_eq_drop_append_take hle]

/-- Rotate the step list of a cycle so that the edge `e` comes first. -/
def rotE [DecidableEq α] (e : SEdge α) (l : List (α × F₂)) : List (α × F₂) :=
  l.rotate ((cycEdges l).idxOf e)

theorem rotE_spec [DecidableEq α] {e : SEdge α} {l : List (α × F₂)} (he : e ∈ cycEdges l)
    (h2 : 2 ≤ l.length) : ∃ p q rest, rotE e l = p :: q :: rest ∧ e = (s(p.1, q.1), p.2) := by
  have hlt : (cycEdges l).idxOf e < (cycEdges l).length := List.idxOf_lt_length_iff.mpr he
  have hlen : (rotE e l).length = l.length := List.length_rotate _ _
  obtain ⟨p, q, rest, hpq⟩ : ∃ p q rest, rotE e l = p :: q :: rest := by
    match h : rotE e l, hlen with
    | p :: q :: rest, _ => exact ⟨p, q, rest, rfl⟩
    | [], h' => simp at h'; omega
    | [p], h' => simp at h'; omega
  refine ⟨p, q, rest, hpq, ?_⟩
  have hc : cycEdges (rotE e l) = (cycEdges l).rotate ((cycEdges l).idxOf e) :=
    cycEdges_rotate _ _
  rw [hpq, cycEdges_cons_cons] at hc
  have h0 := congrArg (fun L : List (SEdge α) => L[0]?) hc
  simp only [List.getElem?_cons_zero] at h0
  rw [List.getElem?_rotate (by omega), zero_add, Nat.mod_eq_of_lt hlt,
    List.getElem?_idxOf he] at h0
  exact (Option.some.inj h0).symm

/-- Rotate a step list so that the vertex `x` is the second vertex. -/
def rot2 [DecidableEq α] (x : α) (l : List (α × F₂)) : List (α × F₂) :=
  l.rotate ((l.map Prod.fst).idxOf x + l.length - 1)

theorem rot2_spec [DecidableEq α] {x : α} {l : List (α × F₂)} (hx : x ∈ l.map Prod.fst)
    (h2 : 2 ≤ l.length) : ∃ y s s' rest, rot2 x l = (y, s) :: (x, s') :: rest := by
  have hlt : (l.map Prod.fst).idxOf x < l.length := by
    have := List.idxOf_lt_length_iff.mpr hx; simpa using this
  have hlen : (rot2 x l).length = l.length := List.length_rotate _ _
  obtain ⟨p, q, rest, hpq⟩ : ∃ p q rest, rot2 x l = p :: q :: rest := by
    match h : rot2 x l, hlen with
    | p :: q :: rest, _ => exact ⟨p, q, rest, rfl⟩
    | [], h' => simp at h'; omega
    | [p], h' => simp at h'; omega
  have h1 := congrArg (fun L : List (α × F₂) => (L.map Prod.fst)[1]?) hpq
  simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
  rw [rot2, List.map_rotate, List.getElem?_rotate (by simp; omega), List.length_map,
    show 1 + ((l.map Prod.fst).idxOf x + l.length - 1) = (l.map Prod.fst).idxOf x + l.length
      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by simpa using hlt),
    List.getElem?_idxOf hx] at h1
  refine ⟨p.1, p.2, q.2, rest, ?_⟩
  rw [hpq]
  obtain ⟨q1, q2⟩ := q
  simp only [Option.some.injEq] at h1
  subst h1
  rfl

/-! ### Replacing an edge by a walk -/

/-- **Replace the edge `ab` of sign `t` of a cycle by the walk `P` from `a` to `b`.** -/
def replE [DecidableEq α] (a b : α) (t : F₂) (P l : List (α × F₂)) : List (α × F₂) :=
  match rotE (s(a, b), t) l with
  | x :: q :: rest => if x.1 = a then P ++ q :: rest else revPath P b ++ q :: rest
  | _ => l

/-- **`SCycle.replaceEdge` with the steps given by `replE`.** -/
theorem replaceEdgeC [DecidableEq α] (c : SCycle α) {a b : α} {t : F₂}
    (hx : (s(a, b), t) ∈ c.edges) (P : List (α × F₂)) (hP : P ≠ [])
    (ha : firstOr P b = a) (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, v ∉ c.verts) :
    ∃ c' : SCycle α, c'.steps = replE a b t P c.steps ∧
      (s(a, b), t) ::ₘ c'.edges = (pathEdges P b : Multiset _) + c.edges ∧
      c'.parity + t = (P.map Prod.snd).sum + c.parity ∧
      ∀ v, v ∈ c'.verts ↔ v ∈ c.verts ∨ v ∈ (P.map Prod.fst).tail := by
  obtain ⟨p, q, rest, hrot, hpq⟩ := rotE_spec ((c.mem_edges_iff _).mp hx) c.two_le
  obtain ⟨c₁, hc₁, hst⟩ := SCycle.exists_rotate c ((cycEdges c.steps).idxOf (s(a, b), t))
  rw [show c.steps.rotate ((cycEdges c.steps).idxOf (s(a, b), t)) = rotE (s(a, b), t) c.steps
    from rfl, hrot] at hst
  have hrepl : replE a b t P c.steps =
      if p.1 = a then P ++ q :: rest else revPath P b ++ q :: rest := by
    simp only [replE, hrot]
  obtain ⟨hab, rfl⟩ := Prod.mk.inj hpq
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
  have hpq1 : p.1 ≠ q.1 := fun h ↦ (List.nodup_cons.mp hnd₁).1 (h ▸ List.mem_cons_self)
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the cycle traverses `a → b`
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
    · rw [hrepl, ite_eq_left h1.symm]; rfl
    · have := c₁.splice_edges hst (p₀ :: P') (by simp) (by simp [h1]) hnd'
      rw [hab, this, h2, hc₁.edges]
    · have := c₁.splice_parity hst (p₀ :: P') (by simp) hnd'
      rw [hc₁.parity] at this
      exact this
    · intro v
      rw [SCycle.splice_verts, hmem, hv₁]
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
      rw [h1]
      tauto
  · -- the cycle traverses `b → a`: splice in the reversed walk
    have hpa : ¬ p.1 = p₀.1 := by rw [h1]; exact hpq1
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
    · rw [hrepl, ite_eq_right hpa]; rfl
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

/-- **`SCycle.resign` with the steps given by `replE`.** -/
theorem resignC [DecidableEq α] (c : SCycle α) {a b : α} {t : F₂}
    (hx : (s(a, b), t) ∈ c.edges) (t' : F₂) :
    ∃ c' : SCycle α, c'.steps = replE a b t [(a, t')] c.steps ∧
      (s(a, b), t) ::ₘ c'.edges = (s(a, b), t') ::ₘ c.edges ∧
      c'.parity + t = t' + c.parity ∧ ∀ v, v ∈ c'.verts ↔ v ∈ c.verts := by
  obtain ⟨c', h0, h1, h2, h3⟩ := replaceEdgeC c hx [(a, t')] (by simp) rfl (by simp) (by simp)
  refine ⟨c', h0, ?_, ?_, fun v ↦ by simpa using h3 v⟩
  · rw [h1]; rfl
  · rw [h2]; simp

/-! ### Suppressing a vertex -/

/-- **Suppress the vertex `x` of a cycle**: its two edges become one edge, the sum of their
signs. -/
def delV [DecidableEq α] (x : α) (l : List (α × F₂)) : List (α × F₂) :=
  match rot2 x l with
  | p :: q :: rest => (p.1, p.2 + q.2) :: rest
  | _ => l

/-- **`SCycle.removeVertex` with the steps given by `delV`.** -/
theorem removeVertexC [DecidableEq α] (c : SCycle α) {x : α} (hx : x ∈ c.verts)
    (h3 : 3 ≤ c.verts.length) :
    ∃ (y z : α) (s s' : F₂) (R : SGraph α) (c' : SCycle α), c'.steps = delV x c.steps ∧
      c.edges = (s(y, x), s) ::ₘ (s(x, z), s') ::ₘ R ∧ c'.edges = (s(y, z), s + s') ::ₘ R ∧
      c'.parity = c.parity ∧ (∀ v, v ∈ c'.verts ↔ v ∈ c.verts ∧ v ≠ x) ∧
      (∀ e ∈ R, x ∉ e.1) ∧ y ≠ z := by
  obtain ⟨y, s, s', rest, hrot⟩ := rot2_spec hx c.two_le
  obtain ⟨c₁, hc₁, hst⟩ := SCycle.exists_rotate c ((c.steps.map Prod.fst).idxOf x + c.steps.length - 1)
  rw [show c.steps.rotate ((c.steps.map Prod.fst).idxOf x + c.steps.length - 1) =
    rot2 x c.steps from rfl, hrot] at hst
  have hdel : delV x c.steps = (y, s + s') :: rest := by simp only [delV, hrot]
  have hv₁ : c₁.verts = y :: x :: rest.map Prod.fst := by simp [SCycle.verts, hst]
  have hnd : (y :: x :: rest.map Prod.fst).Nodup := hv₁ ▸ c₁.nodup
  have hmem : ∀ v, v ∈ c.verts ↔ v ∈ c₁.verts := fun v ↦ hc₁.verts.mem_iff.symm
  have hlen : c.verts.length = rest.length + 2 := by
    rw [← hc₁.verts.length_eq, hv₁]; simp
  have hrest : rest ≠ [] := by rintro rfl; simp at hlen; omega
  obtain ⟨r, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
  let c' : SCycle α :=
    { steps := (y, s + s') :: r :: rest'
      two_le := by simp
      nodup := by
        simp only [List.map_cons] at hnd ⊢
        refine List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
        intro h
        exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ h) }
  refine ⟨y, r.1, s, s', (pathEdges (r :: rest') y : Multiset _), c', hdel.symm, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [← hc₁.edges]
    simp [SCycle.edges, hst, cycEdges_cons_cons]
  · simp [c', SCycle.edges, cycEdges_cons_cons]
  · rw [← hc₁.parity]
    simp only [c', SCycle.parity, hst, List.map_cons, List.sum_cons]
    abel
  · intro v
    rw [hmem, hv₁]
    simp only [c', SCycle.verts, List.map_cons, List.mem_cons]
    simp only [List.map_cons] at hnd
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hxr : x ∉ r.1 :: rest'.map Prod.fst := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    constructor
    · rintro (h | h | h)
      · exact ⟨Or.inl h, fun hv ↦ hxy (hv ▸ h)⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h)), fun hv ↦ hxr (hv ▸ h ▸ List.mem_cons_self)⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)),
          fun hv ↦ hxr (List.mem_cons_of_mem _ (hv ▸ h))⟩
    · rintro ⟨h | h | h | h, hne⟩
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro e he
    exact not_mem_of_mem_pathEdges_tail hnd (Multiset.mem_coe.mp he)
  · intro h
    simp only [List.map_cons] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))

end GraphPuzzles.EvenCycles.Algo.StepRed
