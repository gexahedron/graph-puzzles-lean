module

public import GraphPuzzles.EvenCycles.Transfer

@[expose] public section

/-!
# Re-routing a cycle at a vertex

`SCycle.reroute` replaces the two edges `ax`, `xb` of a cycle at a vertex `x` by an
`a`–`b` path through new vertices. It contains suppressing `x` (a path of length one),
renaming `x`, changing the signs of the two edges, and inserting new vertices.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α : Type*}

theorem sym2_eq_of_ne {a b c : α} (h : s(a, b) = s(c, b)) (hc : c ≠ b) : a = c := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · exact absurd h2.symm hc

theorem SCycle.not_diag_of_mem (c : SCycle α) {e : SEdge α} (he : e ∈ c.edges) :
    ¬ e.1.IsDiag := by
  obtain ⟨c', hc', p, q, rest, hst, rfl⟩ := c.exists_rot_first he
  have hnd := c'.nodup
  rw [hst] at hnd
  simp only [List.map_cons] at hnd
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)

variable [DecidableEq α]


/-- The edges of a cycle split into its star at `x` and the rest. -/
theorem SCycle.split_star (c : SCycle α) {x : α} {e₁ e₂ : SEdge α}
    (h : star c.edges x = e₁ ::ₘ e₂ ::ₘ 0) :
    ∃ R : SGraph α, c.edges = e₁ ::ₘ e₂ ::ₘ R ∧ ∀ e ∈ R, x ∉ e.1 := by
  refine ⟨c.edges.filter fun e ↦ x ∉ e.1, ?_, ?_⟩
  · conv_lhs => rw [← Multiset.filter_add_not (fun e : SEdge α ↦ x ∈ e.1) c.edges]
    unfold star at h
    rw [h]
    simp only [Multiset.cons_add, zero_add]
  · intro e he
    exact (Multiset.mem_filter.mp he).2

theorem pair_eq_pair {β : Type*} {p q p' q' : β}
    (h : p ::ₘ q ::ₘ (0 : Multiset β) = p' ::ₘ q' ::ₘ 0) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  rcases Multiset.cons_eq_cons.mp h with ⟨h1, h2⟩ | ⟨-, cs, h2, h3⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.mp h2⟩
  · have hc : cs = 0 := by
      have := congrArg Multiset.card h2
      simp at this
      exact this
    subst hc
    exact Or.inr ⟨(Multiset.singleton_inj.mp h3).symm, Multiset.singleton_inj.mp h2⟩

/-- Two presentations of the two edges of a cycle at `x`. -/
theorem star_two_match {a b y z x : α} {s₁ s₂ s s' : F₂} {R R' : SGraph α}
    (h : (s(a, x), s₁) ::ₘ (s(x, b), s₂) ::ₘ R = (s(y, x), s) ::ₘ (s(x, z), s') ::ₘ R')
    (hR : ∀ e ∈ R, x ∉ e.1) (hR' : ∀ e ∈ R', x ∉ e.1) (hy : y ≠ x) (hz : z ≠ x) :
    R = R' ∧ ((y = a ∧ s = s₁ ∧ z = b ∧ s' = s₂) ∨ (y = b ∧ s = s₂ ∧ z = a ∧ s' = s₁)) := by
  have hst := congrArg (star · x) h
  rw [star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
    star_eq_zero_of_forall hR, star_cons_of_mem _ (Sym2.mem_mk_right _ _),
    star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_eq_zero_of_forall hR'] at hst
  have hRR : R = R' := by
    have := congrArg (fun m : SGraph α ↦ m.filter fun e ↦ x ∉ e.1) h
    rw [Multiset.filter_cons_of_neg _ (by simp), Multiset.filter_cons_of_neg _ (by simp),
      Multiset.filter_cons_of_neg _ (by simp), Multiset.filter_cons_of_neg _ (by simp),
      Multiset.filter_eq_self.mpr hR, Multiset.filter_eq_self.mpr hR'] at this
    exact this
  refine ⟨hRR, ?_⟩
  rcases pair_eq_pair hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    have h2a' : s(b, x) = s(z, x) := by rw [Sym2.eq_swap, h2a, Sym2.eq_swap]
    exact Or.inl ⟨(sym2_eq_of_ne h1a hy).symm, h1b.symm, (sym2_eq_of_ne h2a' hz).symm, h2b.symm⟩
  · obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
    obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
    have h1a' : s(a, x) = s(z, x) := by rw [h1a, Sym2.eq_swap]
    have h2a' : s(b, x) = s(y, x) := by rw [Sym2.eq_swap, h2a]
    exact Or.inr ⟨(sym2_eq_of_ne h2a' hy).symm, h2b.symm, (sym2_eq_of_ne h1a' hz).symm, h1b.symm⟩

/-- **Re-routing a cycle at a vertex.** The two edges `ax`, `xb` of the cycle `c` at `x`
are replaced by the `a`–`b` walk `P`, whose further vertices are distinct and lie off the
cycle (they may include `x`). -/
theorem SCycle.reroute (c : SCycle α) {a x b : α} {s₁ s₂ : F₂} {R : SGraph α}
    (hc : c.edges = (s(a, x), s₁) ::ₘ (s(x, b), s₂) ::ₘ R) (hxR : ∀ e ∈ R, x ∉ e.1)
    (P : List (α × F₂)) (hP : P ≠ []) (ha : firstOr P b = a)
    (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, v ∉ c.verts ∨ v = x)
    (hlen : P.length = 1 → a ≠ b) :
    ∃ c' : SCycle α, c'.edges = (pathEdges P b : Multiset _) + R ∧
      c'.parity + s₁ + s₂ = (P.map Prod.snd).sum + c.parity ∧
      ∀ v, v ∈ c'.verts ↔ (v ∈ c.verts ∧ v ≠ x) ∨ v ∈ (P.map Prod.fst).tail := by
  have hxc : x ∈ c.verts :=
    c.verts_mem_of_mem_edges (by rw [hc]; exact Multiset.mem_cons_self _ _)
      (Sym2.mem_mk_right _ _)
  have hax : a ≠ x := by
    intro h; subst h
    exact c.not_diag_of_mem (by rw [hc]; exact Multiset.mem_cons_self _ _) (by simp)
  have hac : a ∈ c.verts :=
    c.verts_mem_of_mem_edges (by rw [hc]; exact Multiset.mem_cons_self _ _)
      (Sym2.mem_mk_left _ _)
  by_cases hab : a = b
  · -- `c` is the digon `a x a`
    subst hab
    have hle : (s(a, x), s₁) ::ₘ (s(a, x), s₂) ::ₘ 0 ≤ c.edges := by
      rw [hc, Sym2.eq_swap (a := x)]
      exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
    obtain ⟨hce, hcp⟩ := c.eq_digon_of_two_parallel hle
    have hR0 : R = 0 := by
      rw [hc, Sym2.eq_swap (a := x)] at hce
      exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hce)
    have hP2 : 2 ≤ P.length := by
      rcases Nat.lt_or_ge P.length 2 with h | h
      · have : P.length = 1 := by
          have := List.length_pos_iff.mpr hP; omega
        exact absurd rfl (hlen this)
      · exact h
    obtain ⟨p, P', rfl⟩ := List.exists_cons_of_ne_nil hP
    simp only [firstOr_cons] at ha
    have hcv : ∀ v, v ∈ c.verts ↔ v = a ∨ v = x := by
      intro v
      constructor
      · intro hv
        obtain ⟨e, he, hve⟩ := c.exists_edge_of_mem_verts hv
        rw [hce] at he
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at he
        rcases he with rfl | rfl <;> exact Sym2.mem_iff.mp hve
      · rintro (rfl | rfl)
        · exact hac
        · exact hxc
    let c' : SCycle α :=
      { steps := p :: P'
        two_le := hP2
        nodup := by
          simp only [List.map_cons, List.tail_cons] at hnd hfresh ⊢
          refine List.nodup_cons.mpr ⟨?_, hnd⟩
          intro hp
          rcases hfresh _ hp with h | h
          · exact h (ha ▸ hac)
          · exact hax (ha ▸ h) }
    refine ⟨c', ?_, ?_, ?_⟩
    · simp only [c', SCycle.edges, cycEdges, hR0, add_zero, ha]
    · rw [hcp]
      show ((p :: P').map Prod.snd).sum + s₁ + s₂ = ((p :: P').map Prod.snd).sum + (s₁ + s₂)
      abel
    · intro v
      rw [hcv]
      show v ∈ (p :: P').map Prod.fst ↔ _
      simp only [List.map_cons, List.tail_cons, List.mem_cons, ha]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨Or.inl h, fun h' ↦ hax (h ▸ h')⟩
        · exact Or.inr h
      · rintro (⟨h | h, hne⟩ | h)
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr h
  · -- suppress `x`, then replace the new edge `ab` by `P`
    obtain ⟨y, z, s, s', R', he', hR', hy, hz, -, -, hyz, -⟩ := c.nbhd hxc
    obtain ⟨-, hm⟩ := star_two_match (hc.symm.trans he') hxR hR' hy hz
    have hyz' : y ≠ z := by
      rcases hm with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩
      · exact hab
      · exact Ne.symm hab
    have h3 : 3 ≤ c.verts.length := by
      have h2 : 2 ≤ c.verts.length := by simpa [SCycle.verts] using c.two_le
      have : c.verts.length ≠ 2 := fun h ↦ hyz' (hyz.mpr h)
      omega
    obtain ⟨y, z, s, s', R', c₀, he', he₀, hp₀, hv₀, hR', -⟩ := c.removeVertex hxc h3
    have hy : y ≠ x := by
      intro h; subst h
      exact c.not_diag_of_mem (by rw [he']; exact Multiset.mem_cons_self _ _) (by simp)
    have hz : z ≠ x := by
      intro h; subst h
      exact c.not_diag_of_mem (e := (s(z, z), s')) (by rw [he']; simp) (by simp)
    obtain ⟨hRR, hm⟩ := star_two_match (hc.symm.trans he') hxR hR' hy hz
    subst hRR
    have he₀' : c₀.edges = (s(a, b), s₁ + s₂) ::ₘ R := by
      rw [he₀]
      rcases hm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rfl
      · rw [Sym2.eq_swap, add_comm]
    obtain ⟨c', hce, hcp, hcv⟩ := c₀.replaceEdge (by rw [he₀']; exact Multiset.mem_cons_self _ _)
      P hP ha hnd (fun v hv hv₀' ↦ by
        rcases hfresh v hv with h | h
        · exact h ((hv₀ v).mp hv₀').1
        · exact ((hv₀ v).mp hv₀').2 h)
    refine ⟨c', ?_, ?_, ?_⟩
    · rw [he₀', Multiset.add_cons] at hce
      exact (Multiset.cons_inj_right _).mp hce
    · rw [add_assoc, hcp, hp₀]
    · intro v
      rw [hcv, hv₀]

end GraphPuzzles.EvenCycles
