module

public import GraphPuzzles.EvenCycles.Transfer
public import GraphPuzzles.EvenCycles.Chains

@[expose] public section

/-!
# §6 (`sec:cap`), part 2: suppressing vertices of degree two of a cycle

In §6 the vertices `x_{c_0}, …, x_{c_{k-1}}` of the cycle `L_2` are suppressed, and an
even-cycle decomposition of the result gives one of `H^*` by restoring the paths of `L_2`
(Operation I read backwards, `HasECD.subdivide`). `SCycle.suppress` suppresses a list of
vertices of a cycle that do not occur in the rest `R` of the graph. The suppressed cycle has
the same parity; with two vertices it is a digon, with three a triangle.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem SCycle.verts_nodup (c : SCycle α) : c.verts.Nodup := c.nodup

theorem SCycle.length_verts_of_iff {c c' : SCycle α} {x : α} (hx : x ∈ c.verts)
    (h : ∀ v, v ∈ c'.verts ↔ v ∈ c.verts ∧ v ≠ x) : c'.verts.length + 1 = c.verts.length := by
  have h1 : c'.verts.toFinset = c.verts.toFinset.erase x := by
    ext v; simp [h, and_comm]
  have h2 := congrArg Finset.card h1
  rw [List.toFinset_card_of_nodup c'.verts_nodup, Finset.card_erase_of_mem
    (List.mem_toFinset.mpr hx), List.toFinset_card_of_nodup c.verts_nodup] at h2
  have : 0 < c.verts.length := List.length_pos_of_mem hx
  omega

/-- **Suppressing vertices of a cycle.** If the vertices `X` of a cycle `c` do not occur in
`R`, then suppressing them gives a cycle `c'` of the same parity on the other vertices, and an
even-cycle decomposition of `c' + R` gives one of `c + R`. -/
theorem SCycle.suppress {R : SGraph α} :
    ∀ (X : List α) (c : SCycle α), X.Nodup → (∀ x ∈ X, x ∈ c.verts) →
      (∀ x ∈ X, ¬ VMem x R) → X.length + 2 ≤ c.verts.length →
      ∃ c' : SCycle α, (∀ v, v ∈ c'.verts ↔ v ∈ c.verts ∧ v ∉ X) ∧
        c'.verts.length + X.length = c.verts.length ∧ c'.parity = c.parity ∧
        (HasECD (c'.edges + R) → HasECD (c.edges + R)) := by
  intro X
  induction X with
  | nil =>
    intro c _ _ _ _
    exact ⟨c, fun v ↦ by simp, by simp, rfl, id⟩
  | cons x X ih =>
    intro c hnd hXc hXR hlen
    have hxc : x ∈ c.verts := hXc x (List.mem_cons_self ..)
    have h3 : 3 ≤ c.verts.length := by simp at hlen; omega
    obtain ⟨y, z, s, s', R₀, c₁, hC, hc₁, hpar, hv, hR₀, -⟩ := c.removeVertex hxc h3
    have hl₁ := SCycle.length_verts_of_iff hxc hv
    have hxX : x ∉ X := (List.nodup_cons.mp hnd).1
    obtain ⟨c', hv', hl', hpar', himp⟩ := ih c₁ (List.nodup_cons.mp hnd).2
      (fun x' hx' ↦ (hv x').mpr ⟨hXc x' (List.mem_cons_of_mem _ hx'),
        fun h ↦ hxX (h ▸ hx')⟩)
      (fun x' hx' ↦ hXR x' (List.mem_cons_of_mem _ hx')) (by simp at hlen; omega)
    refine ⟨c', fun v ↦ ?_, by simp; omega, hpar'.trans hpar, fun h ↦ ?_⟩
    · rw [hv', hv]
      simp only [List.mem_cons, not_or]
      tauto
    · have h₁ := himp h
      have hy : y ∈ c₁.verts := c₁.verts_mem_of_mem_edges
        (by rw [hc₁]; exact Multiset.mem_cons_self _ _)
        (Sym2.mem_mk_left y z)
      have hz : z ∈ c₁.verts := c₁.verts_mem_of_mem_edges
        (by rw [hc₁]; exact Multiset.mem_cons_self _ _)
        (Sym2.mem_mk_right y z)
      have hxy : x ≠ y := fun h ↦ ((hv y).mp hy).2 h.symm
      have hxz : x ≠ z := fun h ↦ ((hv z).mp hz).2 h.symm
      rw [hc₁, Multiset.cons_add] at h₁
      have h₂ := HasECD.subdivide (p := x) h₁ (by
        rw [vmem_add]
        rintro (⟨e, he, hxe⟩ | h)
        · exact hR₀ e he hxe
        · exact hXR x (List.mem_cons_self ..) h) hxy hxz
      rw [hC]
      simpa only [Multiset.cons_add] using h₂

omit [DecidableEq α] in
/-- A cycle on two vertices is a digon. -/
theorem SCycle.edges_of_length_two (c : SCycle α) (h : c.verts.length = 2) :
    ∃ a b : α, ∃ s t : F₂, c.verts = [a, b] ∧ c.edges = digon a b s t ∧ s + t = c.parity := by
  obtain ⟨l, h2, hnd⟩ := c
  rcases l with _ | ⟨⟨a, s⟩, _ | ⟨⟨b, t⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [SCycle.verts] at h
  refine ⟨a, b, s, t, rfl, ?_, by simp [SCycle.parity]⟩
  show ((cycEdges [(a, s), (b, t)] : List (SEdge α)) : SGraph α) = _
  simp [cycEdges, digon, Sym2.eq_swap]; rfl

omit [DecidableEq α] in
/-- A cycle on three vertices is a triangle. -/
theorem SCycle.edges_of_length_three (c : SCycle α) (h : c.verts.length = 3) :
    ∃ a b d : α, ∃ s t u : F₂, c.verts = [a, b, d] ∧
      c.edges = (s(a, b), s) ::ₘ (s(b, d), t) ::ₘ (s(a, d), u) ::ₘ 0 ∧
      s + t + u = c.parity := by
  obtain ⟨l, h2, hnd⟩ := c
  rcases l with _ | ⟨⟨a, s⟩, _ | ⟨⟨b, t⟩, _ | ⟨⟨d, u⟩, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [SCycle.verts] at h
  refine ⟨a, b, d, s, t, u, rfl, ?_, by simp [SCycle.parity, add_assoc]⟩
  show ((cycEdges [(a, s), (b, t), (d, u)] : List (SEdge α)) : SGraph α) = _
  simp [cycEdges, Sym2.eq_swap]; rfl

end GraphPuzzles.EvenCycles
