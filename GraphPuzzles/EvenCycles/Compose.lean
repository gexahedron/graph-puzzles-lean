module

public import GraphPuzzles.EvenCycles.Chains

@[expose] public section

/-!
# Composing two-track decompositions

`TwoTrack R A B t t'` is an even-cycle decomposition of `R` together with two parallel
`A`–`B` edges of signs `t, t'` lying on two distinct cycles: the two cycles traverse `R`
along two `A`–`B` paths `P₁, P₂` of parities `t, t'`. This is how the proof of Lemma 3.1
(Case 2) handles the pieces `H_i` (paths `P_{i,1}, P_{i,2}`) and the marks on the cut edges
(paths `Q_{j,1}, Q_{j,2}`).

* `TwoTrack.series`: the paths of two pieces that meet only at `B` are concatenated.
* `TwoTrack.close`: two pieces between the same two vertices whose paths have equal
  parities close up into the two cycles `L₁, L₂`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α : Type*}

/-- The rest of a cycle through the edge `ab` is a walk from `b` to `a`. -/
theorem SCycle.exists_path (c : SCycle α) {a b : α} {t : F₂} (he : (s(a, b), t) ∈ c.edges) :
    ∃ Q : List (α × F₂), Q ≠ [] ∧ firstOr Q a = b ∧
      c.edges = (s(a, b), t) ::ₘ (pathEdges Q a : Multiset _) ∧
      (a :: Q.map Prod.fst).Nodup ∧ (∀ v, v ∈ c.verts ↔ v = a ∨ v ∈ Q.map Prod.fst) ∧
      c.parity = t + (Q.map Prod.snd).sum := by
  obtain ⟨c₁, hc₁, p, q, rest, hst, hpq⟩ := c.exists_rot_first he
  obtain ⟨hab, rfl⟩ := Prod.mk.inj hpq
  have hv₁ : c₁.verts = p.1 :: q.1 :: rest.map Prod.fst := by simp [SCycle.verts, hst]
  have hnd₁ : (p.1 :: q.1 :: rest.map Prod.fst).Nodup := hv₁ ▸ c₁.nodup
  have hmem : ∀ v, v ∈ c.verts ↔ v ∈ c₁.verts := fun v ↦ hc₁.verts.mem_iff.symm
  have hed : c.edges = (s(p.1, q.1), p.2) ::ₘ (pathEdges (q :: rest) p.1 : Multiset _) := by
    rw [← hc₁.edges]; simp [SCycle.edges, hst, cycEdges_cons_cons]
  have hpar : c.parity = p.2 + ((q :: rest).map Prod.snd).sum := by
    rw [← hc₁.parity]; simp [SCycle.parity, hst]
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    refine ⟨q :: rest, by simp, rfl, hed, by simpa using hnd₁, ?_, hpar⟩
    intro v; rw [hmem, hv₁]; simp
  · subst h1; subst h2
    set Q := revPath (q :: rest) p.1 with hQ
    have hQne : Q ≠ [] := by
      intro h; have := congrArg List.length h; simp [Q, length_revPath] at this
    have hQperm : (Q.map Prod.fst).Perm (p.1 :: rest.map Prod.fst) := by
      have := revPath_verts_perm (q :: rest) p.1 (by simp)
      simpa using this
    have hperm : (q.1 :: Q.map Prod.fst).Perm (p.1 :: q.1 :: rest.map Prod.fst) :=
      (hQperm.cons _).trans (List.Perm.swap _ _ _)
    refine ⟨Q, hQne, firstOr_revPath _ _ (by simp) _, ?_, hperm.nodup_iff.mpr hnd₁, ?_, ?_⟩
    · rw [hed, Sym2.eq_swap]
      congr 1
      have hp := pathEdges_revPath_perm (q :: rest) p.1
      simp only [firstOr_cons] at hp
      exact (Multiset.coe_eq_coe.mpr hp).symm
    · intro v; rw [hmem, hv₁, ← hperm.mem_iff]; simp
    · rw [hpar, hQ, map_snd_revPath_sum]

theorem SCycle.vmem_of_mem_verts {c : SCycle α} {e : SEdge α} {R : SGraph α}
    (hc : c.edges = e ::ₘ R) {v : α} (hv : v ∈ c.verts) : v ∈ e.1 ∨ VMem v R := by
  obtain ⟨x, hx, hvx⟩ := c.exists_edge_of_mem_verts hv
  rw [hc] at hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact Or.inl hvx
  · exact Or.inr ⟨x, hx, hvx⟩

/-- **Gluing two cycles at a common vertex.** The cycles `A B … A` and `B C … B`, which meet
only at `B`, give the cycle `A C … B … A`. -/
theorem SCycle.glue (c d : SCycle α) {A B C : α} {t₁ t₂ : F₂} {Rc Rd : SGraph α}
    (hc : c.edges = (s(A, B), t₁) ::ₘ Rc) (hd : d.edges = (s(B, C), t₂) ::ₘ Rd)
    (hcd : ∀ v, v ∈ c.verts → v ∈ d.verts → v = B) :
    ∃ e : SCycle α, e.edges = (s(A, C), t₁ + t₂) ::ₘ (Rc + Rd) ∧
      e.parity = c.parity + d.parity := by
  obtain ⟨Q, hQne, hQf, hQe, hQnd, hQv, hQp⟩ :=
    d.exists_path (hd ▸ Multiset.mem_cons_self _ _ : (s(B, C), t₂) ∈ d.edges)
  have hRd : Rd = (pathEdges Q B : Multiset _) := by
    rw [hd] at hQe; exact (Multiset.cons_inj_right _).mp hQe
  have hAB : (s(A, B), t₁) ∈ c.edges := hc ▸ Multiset.mem_cons_self _ _
  obtain ⟨c', h1, h2, -⟩ := c.replaceEdge hAB ((A, t₁ + t₂) :: Q) (by simp) rfl
    (by simpa using (List.nodup_cons.mp hQnd).2)
    (by
      intro v hv hvc
      simp only [List.map_cons, List.tail_cons] at hv
      have hvB : v ≠ B := by rintro rfl; exact (List.nodup_cons.mp hQnd).1 hv
      exact hvB (hcd v hvc ((hQv v).mpr (Or.inr hv))))
  refine ⟨c', ?_, ?_⟩
  · rw [hc, pathEdges_cons, hQf] at h1
    have : (s(A, B), t₁) ::ₘ c'.edges =
        (s(A, B), t₁) ::ₘ ((s(A, C), t₁ + t₂) ::ₘ ((pathEdges Q B : Multiset _) + Rc)) := by
      rw [h1]; simp only [← Multiset.cons_coe]; mabel
    rw [(Multiset.cons_inj_right _).mp this, hRd, add_comm (↑(pathEdges Q B) : SGraph α)]
  · simp only [List.map_cons, List.sum_cons] at h2
    rw [hQp]
    linear_combination (norm := f2norm) h2

/-- **Closing two cycles.** The cycles `A B … A` and `A B … A`, whose other vertices are
distinct, give one cycle formed by their two `A`–`B` paths. -/
theorem SCycle.close (c d : SCycle α) {A B : α} {t₁ t₂ : F₂} {Rc Rd : SGraph α}
    (hc : c.edges = (s(A, B), t₁) ::ₘ Rc) (hd : d.edges = (s(A, B), t₂) ::ₘ Rd)
    (hcd : ∀ v, v ∈ c.verts → v ∈ d.verts → v = A ∨ v = B) :
    ∃ e : SCycle α, e.edges = Rc + Rd ∧ e.parity + t₁ + t₂ = c.parity + d.parity := by
  have hd' : d.edges = (s(B, A), t₂) ::ₘ Rd := by rw [hd, Sym2.eq_swap]
  obtain ⟨Q, hQne, hQf, hQe, hQnd, hQv, hQp⟩ :=
    d.exists_path (hd' ▸ Multiset.mem_cons_self _ _ : (s(B, A), t₂) ∈ d.edges)
  have hRd : Rd = (pathEdges Q B : Multiset _) := by
    rw [hd'] at hQe; exact (Multiset.cons_inj_right _).mp hQe
  have hAB : (s(A, B), t₁) ∈ c.edges := hc ▸ Multiset.mem_cons_self _ _
  obtain ⟨q, Q', rfl⟩ := List.exists_cons_of_ne_nil hQne
  simp only [firstOr_cons] at hQf
  obtain ⟨c', h1, h2, -⟩ := c.replaceEdge hAB (q :: Q') (by simp) hQf
    (by simpa using (List.nodup_cons.mp (List.nodup_cons.mp hQnd).2).2)
    (by
      intro v hv hvc
      simp only [List.map_cons, List.tail_cons] at hv
      have hvB : v ≠ B := by
        rintro rfl; exact (List.nodup_cons.mp hQnd).1 (List.mem_cons_of_mem _ hv)
      have hvA : v ≠ A := by
        rintro rfl
        rw [← hQf] at hv
        exact (List.nodup_cons.mp (List.nodup_cons.mp hQnd).2).1 hv
      rcases hcd v hvc ((hQv v).mpr (Or.inr (List.mem_cons_of_mem _ hv))) with h | h
      · exact hvA h
      · exact hvB h)
  refine ⟨c', ?_, ?_⟩
  · rw [hc, ← hRd] at h1
    have : (s(A, B), t₁) ::ₘ c'.edges = (s(A, B), t₁) ::ₘ (Rc + Rd) := by
      rw [h1]; mabel
    exact (Multiset.cons_inj_right _).mp this
  · rw [hQp]
    linear_combination (norm := f2norm) h2

theorem TwoTrack.verts {R : SGraph α} {A B : α} {t : F₂} {c : SCycle α} {R' : SGraph α}
    (hc : c.edges = (s(A, B), t) ::ₘ R') (hR : R' ≤ R) {v : α} (hv : v ∈ c.verts) :
    v = A ∨ v = B ∨ VMem v R := by
  rcases c.vmem_of_mem_verts hc hv with h | ⟨x, hx, hvx⟩
  · rcases Sym2.mem_iff.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨x, Multiset.mem_of_le hR hx, hvx⟩)

theorem TwoTrack.le₁ {R : SGraph α} {A B : α} {t t' : F₂} {c₁ c₂ : SCycle α}
    {rest : List (SCycle α)} {R₁ R₂ : SGraph α}
    (h : IsECD ((s(A, B), t) ::ₘ (s(A, B), t') ::ₘ R) (c₁ :: c₂ :: rest))
    (h₁ : c₁.edges = (s(A, B), t) ::ₘ R₁) (h₂ : c₂.edges = (s(A, B), t') ::ₘ R₂) :
    R₁ ≤ R ∧ R₂ ≤ R := by
  have hR := TwoTrack.R_eq h h₁ h₂
  constructor
  · rw [hR, add_assoc]; exact Multiset.le_add_right _ _
  · rw [hR, add_comm R₁, add_assoc]; exact Multiset.le_add_right _ _

/-- **Series composition** of two two-track decompositions meeting only at `B`. -/
theorem TwoTrack.series {R₁ R₂ : SGraph α} {A B C : α} {t₁ t₁' t₂ t₂' : F₂}
    (h₁ : TwoTrack R₁ A B t₁ t₁') (h₂ : TwoTrack R₂ B C t₂ t₂')
    (hdisj : ∀ v, (v = A ∨ v = B ∨ VMem v R₁) → (v = B ∨ v = C ∨ VMem v R₂) → v = B) :
    TwoTrack (R₁ + R₂) A C (t₁ + t₂) (t₁' + t₂') := by
  obtain ⟨c₁, c₂, rest, R₁₁, R₁₂, hE, hc₁, hc₂⟩ := h₁
  obtain ⟨d₁, d₂, rest', R₂₁, R₂₂, hE', hd₁, hd₂⟩ := h₂
  obtain ⟨l₁, l₂⟩ := TwoTrack.le₁ hE hc₁ hc₂
  obtain ⟨l₁', l₂'⟩ := TwoTrack.le₁ hE' hd₁ hd₂
  obtain ⟨e₁, he₁, hp₁⟩ := SCycle.glue c₁ d₁ hc₁ hd₁ fun v hv hv' ↦
    hdisj v (TwoTrack.verts hc₁ l₁ hv) (TwoTrack.verts hd₁ l₁' hv')
  obtain ⟨e₂, he₂, hp₂⟩ := SCycle.glue c₂ d₂ hc₂ hd₂ fun v hv hv' ↦
    hdisj v (TwoTrack.verts hc₂ l₂ hv) (TwoTrack.verts hd₂ l₂' hv')
  have hz : ∀ c ∈ c₁ :: c₂ :: rest, c.parity = 0 := hE.2
  have hz' : ∀ c ∈ d₁ :: d₂ :: rest', c.parity = 0 := hE'.2
  refine TwoTrack.mk' e₁ e₂ (rest ++ rest') (R₁₁ + R₂₁) (R₁₂ + R₂₂) he₁ he₂ ?_ ?_ ?_ ?_
  · rw [TwoTrack.R_eq hE hc₁ hc₂, TwoTrack.R_eq hE' hd₁ hd₂, List.map_append, List.sum_append]
    abel
  · rw [hp₁, hz c₁ (by simp), hz' d₁ (by simp), add_zero]
  · rw [hp₂, hz c₂ (by simp), hz' d₂ (by simp), add_zero]
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hz c (by simp [hc])
    · exact hz' c (by simp [hc])

/-- **Closing** two two-track decompositions between `A` and `B` with matching parities. -/
theorem TwoTrack.close {R₁ R₂ : SGraph α} {A B : α} {t₁ t₁' t₂ t₂' : F₂}
    (h₁ : TwoTrack R₁ A B t₁ t₁') (h₂ : TwoTrack R₂ A B t₂ t₂')
    (hdisj : ∀ v, VMem v R₁ → VMem v R₂ → v = A ∨ v = B) (ht : t₁ = t₂) (ht' : t₁' = t₂') :
    HasECD (R₁ + R₂) := by
  obtain ⟨c₁, c₂, rest, R₁₁, R₁₂, hE, hc₁, hc₂⟩ := h₁
  obtain ⟨d₁, d₂, rest', R₂₁, R₂₂, hE', hd₁, hd₂⟩ := h₂
  obtain ⟨l₁, l₂⟩ := TwoTrack.le₁ hE hc₁ hc₂
  obtain ⟨l₁', l₂'⟩ := TwoTrack.le₁ hE' hd₁ hd₂
  have key : ∀ (c d : SCycle α) (s s' : F₂) (Rc Rd : SGraph α), c.edges = (s(A, B), s) ::ₘ Rc →
      Rc ≤ R₁ → d.edges = (s(A, B), s') ::ₘ Rd → Rd ≤ R₂ →
      ∀ v, v ∈ c.verts → v ∈ d.verts → v = A ∨ v = B := by
    intro c d s s' Rc Rd hc hRc hd hRd v hv hv'
    rcases TwoTrack.verts hc hRc hv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    rcases TwoTrack.verts hd hRd hv' with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    exact hdisj v h h'
  obtain ⟨e₁, he₁, hp₁⟩ := SCycle.close c₁ d₁ hc₁ hd₁ (key _ _ _ _ _ _ hc₁ l₁ hd₁ l₁')
  obtain ⟨e₂, he₂, hp₂⟩ := SCycle.close c₂ d₂ hc₂ hd₂ (key _ _ _ _ _ _ hc₂ l₂ hd₂ l₂')
  have hz : ∀ c ∈ c₁ :: c₂ :: rest, c.parity = 0 := hE.2
  have hz' : ∀ c ∈ d₁ :: d₂ :: rest', c.parity = 0 := hE'.2
  refine ⟨e₁ :: e₂ :: (rest ++ rest'), ?_, ?_⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons, List.map_append, List.sum_append, he₁,
      he₂]
    rw [TwoTrack.R_eq hE hc₁ hc₂, TwoTrack.R_eq hE' hd₁ hd₂]
    abel
  · intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | hc
    · rw [hz c₁ (by simp), hz' d₁ (by simp), ht] at hp₁
      linear_combination (norm := f2norm) hp₁
    · rw [hz c₂ (by simp), hz' d₂ (by simp), ht'] at hp₂
      linear_combination (norm := f2norm) hp₂
    · exact hz c (by simp [hc])
    · exact hz' c (by simp [hc])

end GraphPuzzles.EvenCycles
