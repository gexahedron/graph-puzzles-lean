module

public import GraphPuzzles.GroupColourings.Frame
public import GraphPuzzles.Graph.Bridgeless

@[expose] public section

/-!
# The example after Lemma 2.1: property (ii) does not follow from (i) (GP V.3, Section 2)

`G` is obtained from `K₄` by replacing each vertex with a circuit of length `3` (the truncated
`K₄`): vertex `3a + j` lies on the triangle `a`, and the vertex of the triangle `a` towards the
triangle `b` is `3a + ((b - a - 1) mod 4)`.  `M` consists of the six edges outside the triangles
(edges `12, …, 17`).  Then `Q = G/F` is isomorphic to `K₄` (`Q_iso_K4`), the spanning star `U` of
`Q` at the circuit `0` (edges `12, 13, 14`) is acyclic and satisfies (i) (`star_acyclic`,
`star_property_i`), but `R = Q − E(U)` has two components (`components_R`), containing one and
three vertices `C` with `deg_U(C)` odd (`odd_counts`), so (ii) fails (`not_property_ii`).

All finite statements are checked by `decide`; the circuits of `F` are identified with the four
triangles through the map `beta : Circ G M ≃ Fin 4`.
-/

namespace GraphPuzzles.GroupColourings.TruncatedK4

open Finset LoopMultigraph

/-- The ends of the edges: the twelve triangle edges, then the six edges of `M`. -/
def ends : Fin 18 → Fin 2 → Fin 12 :=
  ![![0, 1], ![1, 2], ![2, 0], ![3, 4], ![4, 5], ![5, 3], ![6, 7], ![7, 8], ![8, 6], ![9, 10],
    ![10, 11], ![11, 9], ![0, 5], ![1, 7], ![2, 9], ![3, 8], ![4, 10], ![6, 11]]

/-- The truncated `K₄`. -/
def G : LoopMultigraph (Fin 12) (Fin 18) := ⟨ends⟩

/-- The six edges outside the triangles. -/
def M : Finset (Fin 18) := {12, 13, 14, 15, 16, 17}

/-- The spanning star of `Q` at the circuit `0`. -/
def U : Finset (Fin 18) := {12, 13, 14}

/-- The triangle of a vertex. -/
def tri (v : Fin 12) : Fin 4 := ⟨v.val / 3, by omega⟩

/-- A vertex of each triangle. -/
def rep (i : Fin 4) : Fin 12 := ⟨3 * i.val, by omega⟩

theorem G_cubic : ∀ v, G.degree v = 3 := by decide

theorem M_perfect : ∀ v, G.degreeIn M v = 1 := by decide

/-! ### `G` is bridgeless -/

/-- Adjacency in `G − e`. -/
def adj (e : Fin 18) (x y : Fin 12) : Bool :=
  decide (∃ f : Fin 18, f ≠ e ∧ ((ends f 0 = x ∧ ends f 1 = y) ∨ (ends f 1 = x ∧ ends f 0 = y)))

/-- A walk `a, l, z` in `G − e`. -/
def walkOk (e : Fin 18) : Fin 12 → List (Fin 12) → Fin 12 → Bool
  | a, [], z => adj e a z
  | a, b :: l, z => adj e a b && walkOk e b l z

/-- The inner vertices of a walk between the ends of each edge avoiding it. -/
def mid : Fin 18 → List (Fin 12) :=
  ![[2], [0], [1], [5], [3], [4], [8], [6], [7], [11], [9], [10], [1, 7, 8, 3], [0, 5, 3, 8],
    [1, 7, 6, 11], [4, 10, 11, 6], [3, 8, 6, 11], [7, 1, 2, 9]]

theorem walks_ok : ∀ e, walkOk e (ends e 0) (mid e) (ends e 1) = true := by decide

theorem walk_const {e : Fin 18} (c : Fin 12 → Bool) (hc : ∀ x y, adj e x y = true → c x = c y) :
    ∀ (l : List (Fin 12)) (a z : Fin 12), walkOk e a l z = true → c a = c z
  | [], a, z, h => hc a z h
  | b :: l, a, z, h => by
    simp only [walkOk, Bool.and_eq_true] at h
    exact (hc a b h.1).trans (walk_const c hc l b z h.2)

theorem G_isBridgeless : G.IsBridgeless := by
  intro e c hc
  refine walk_const c (fun x y h ↦ ?_) (mid e) _ _ (walks_ok e)
  simp only [adj, decide_eq_true_eq] at h
  obtain ⟨f, hf, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · exact hc f hf
  · exact (hc f hf).symm

/-! ### The circuits of `F` are the triangles -/

theorem tri_of_notMem : ∀ e, e ∉ M → tri (ends e 0) = tri (ends e 1) := by decide

theorem rep_tri : ∀ v : Fin 12, v = rep (tri v) ∨
    (∃ e, e ∉ M ∧ ends e 0 = rep (tri v) ∧ ends e 1 = v) ∨
    (∃ e, e ∉ M ∧ ends e 0 = v ∧ ends e 1 = rep (tri v)) := by decide

theorem tri_rep : ∀ i : Fin 4, tri (rep i) = i := by decide

/-- The triangle of a circuit of `F`. -/
def betaFun : Circ G M → Fin 4 :=
  Quot.lift tri fun _ _ ⟨e, he, h0, h1⟩ ↦ h0 ▸ h1 ▸ tri_of_notMem e he

theorem betaFun_circ (v : Fin 12) : betaFun (circ G M v) = tri v := rfl

theorem circ_eq_rep (v : Fin 12) : circ G M v = circ G M (rep (tri v)) := by
  rcases rep_tri v with h | ⟨e, he, h0, h1⟩ | ⟨e, he, h0, h1⟩
  · exact congrArg _ h
  · exact (Quot.sound ⟨e, he, h0, h1⟩).symm
  · exact Quot.sound ⟨e, he, h0, h1⟩

theorem betaFun_bijective : Function.Bijective betaFun := by
  refine ⟨fun C C' h ↦ ?_, fun i ↦ ⟨circ G M (rep i), tri_rep i⟩⟩
  induction C using Quot.ind with
  | mk a =>
  induction C' using Quot.ind with
  | mk b =>
  change circ G M a = circ G M b
  change tri a = tri b at h
  rw [circ_eq_rep a, circ_eq_rep b, h]

/-- The circuits of `F` are the four triangles. -/
noncomputable def beta : Circ G M ≃ Fin 4 := Equiv.ofBijective betaFun betaFun_bijective

theorem beta_qEnds (e : Fin 18) (i : Fin 2) : beta (qEnds G M e i) = tri (ends e i) := rfl

theorem qEnds_eq_iff (e : Fin 18) (i : Fin 2) (C : Circ G M) :
    qEnds G M e i = C ↔ tri (ends e i) = beta C := by
  rw [← beta_qEnds]
  exact beta.injective.eq_iff.symm

theorem qdeg_eq (S : Finset (Fin 18)) (C : Circ G M) :
    qdeg G M S C = ((S ×ˢ (univ : Finset (Fin 2))).filter
      fun h ↦ tri (ends h.1 h.2) = beta C).card := by
  unfold qdeg
  congr 1
  exact Finset.filter_congr fun h _ ↦ qEnds_eq_iff h.1 h.2 C

theorem pdeg_eq (Z : Finset (Fin 18)) (C : Circ G M) :
    pdeg (qEnds G M) Z C = pdeg (fun e i ↦ tri (ends e i)) Z (beta C) := by
  unfold pdeg
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [qEnds_eq_iff]

/-! ### `Q ≅ K₄` and the star `U` -/

/-- The unordered ends of an edge of `Q`, as triangles. -/
def qPair (e : Fin 18) : Finset (Fin 4) := {tri (ends e 0), tri (ends e 1)}

theorem qPair_eq (e : Fin 18) : qPair e = {beta (qEnds G M e 0), beta (qEnds G M e 1)} := rfl

/-- **`Q` is isomorphic to `K₄`**: `beta` identifies the vertices of `Q` with `Fin 4`, and the
edges of `Q` (the edges of `M`) correspond bijectively to the two-element subsets of `Fin 4`. -/
theorem Q_iso_K4 : Function.Bijective beta ∧
    Set.BijOn (fun e ↦ ({beta (qEnds G M e 0), beta (qEnds G M e 1)} : Finset (Fin 4)))
      (M : Set (Fin 18)) ((univ : Finset (Fin 4)).powersetCard 2 : Set (Finset (Fin 4))) := by
  refine ⟨beta.bijective, ?_, ?_, ?_⟩
  · intro e he
    have : ∀ e ∈ M, qPair e ∈ (univ : Finset (Fin 4)).powersetCard 2 := by decide
    exact this e he
  · intro e he e' he' h
    have : ∀ e ∈ M, ∀ e' ∈ M, qPair e = qPair e' → e = e' := by decide
    exact this e he e' he' h
  · intro p hp
    have : ∀ p ∈ (univ : Finset (Fin 4)).powersetCard 2, ∃ e ∈ M, qPair e = p := by decide
    obtain ⟨e, he, rfl⟩ := this p hp
    exact ⟨e, he, rfl⟩

/-- `U` is the spanning star of `Q` at the circuit `0`: its edges join the circuit `0` to the
three other circuits, one each. -/
theorem U_star : U ⊆ M ∧ (∀ e ∈ U, beta (qEnds G M e 0) = 0) ∧
    U.image (fun e ↦ beta (qEnds G M e 1)) = {1, 2, 3} ∧ U.card = 3 := by
  refine ⟨by decide, fun e he ↦ ?_, ?_, by decide⟩
  · have : ∀ e ∈ U, tri (ends e 0) = 0 := by decide
    exact this e he
  · change U.image (fun e ↦ tri (ends e 1)) = {1, 2, 3}
    decide

/-- The star `U` is acyclic in `Q`. -/
theorem star_acyclic : IsAcyclicFor (qEnds G M) U := by
  intro Z hZ hne hev
  obtain ⟨e, he⟩ := hne
  have hleaf : ∀ e ∈ U, ∀ f ∈ U, ∀ j : Fin 2,
      (tri (ends f j) = tri (ends e 1)) ↔ (f = e ∧ j = 1) := by decide
  have h := hev (beta.symm (tri (ends e 1)))
  rw [pdeg_eq, Equiv.apply_symm_apply, pdeg] at h
  have hsum : ∑ f ∈ Z, ∑ j : Fin 2, (if tri (ends f j) = tri (ends e 1) then (1 : ZMod 2) else 0) =
      ∑ f ∈ Z, ∑ j : Fin 2, (if f = e ∧ j = 1 then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [if_congr (hleaf e (hZ he) f (hZ hf) j) rfl rfl]
  rw [hsum, Finset.sum_eq_single e (fun f _ hfe ↦ by simp [hfe]) (fun h' ↦ absurd he h')] at h
  simp at h

/-- **Property (i)** holds for the star: `R = Q − E(U)` is even. -/
theorem star_property_i : ∀ C, Even (qdeg G M (M \ U) C) := by
  intro C
  rw [qdeg_eq]
  have : ∀ i : Fin 4, Even (((M \ U) ×ˢ (univ : Finset (Fin 2))).filter
      fun h ↦ tri (ends h.1 h.2) = i).card := by decide
  exact this _

/-! ### The components of `R` -/

/-- A set of circuits is closed under the edges of `R = Q − E(U)`. -/
def IsClosed (Z : Finset (Circ G M)) : Prop :=
  ∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)

/-- The two components of `R`: the circuit `0`, and the three other circuits. -/
noncomputable def Z₀ : Finset (Circ G M) := ({0} : Finset (Fin 4)).map beta.symm.toEmbedding
noncomputable def Z₁ : Finset (Circ G M) := ({1, 2, 3} : Finset (Fin 4)).map beta.symm.toEmbedding

theorem Z_disjoint : Disjoint Z₀ Z₁ := by
  rw [Z₀, Z₁, Finset.disjoint_map]
  decide

theorem mem_map_beta {T : Finset (Fin 4)} {C : Circ G M} :
    C ∈ T.map beta.symm.toEmbedding ↔ beta C ∈ T := by
  simp only [Finset.mem_map_equiv, Equiv.symm_symm]

theorem map_map_beta (Z : Finset (Circ G M)) :
    (Z.map beta.toEmbedding).map beta.symm.toEmbedding = Z := by
  ext C
  rw [mem_map_beta, Finset.mem_map_equiv]
  simp

theorem isClosed_iff (Z : Finset (Circ G M)) :
    IsClosed Z ↔ ∀ e ∈ M \ U, (tri (ends e 0) ∈ Z.map beta.toEmbedding ↔
      tri (ends e 1) ∈ Z.map beta.toEmbedding) := by
  have h : ∀ e i, qEnds G M e i ∈ Z ↔ tri (ends e i) ∈ Z.map beta.toEmbedding := by
    intro e i
    conv_lhs => rw [← map_map_beta Z]
    rw [mem_map_beta, beta_qEnds]
  simp only [IsClosed, h]

theorem closed_fin4 : ∀ T : Finset (Fin 4),
    (∀ e ∈ M \ U, (tri (ends e 0) ∈ T ↔ tri (ends e 1) ∈ T)) ↔
    (T = ∅ ∨ T = {0} ∨ T = {1, 2, 3} ∨ T = univ) := by decide

/-- **The components of `R`.** The sets of circuits closed under the edges of `R` are exactly the
unions of `Z₀` and `Z₁`; so `R` has the two components `Z₀` (one circuit) and `Z₁` (three
circuits). -/
theorem components_R (Z : Finset (Circ G M)) :
    IsClosed Z ↔ (Z = ∅ ∨ Z = Z₀ ∨ Z = Z₁ ∨ Z = Z₀ ∪ Z₁) := by
  rw [isClosed_iff, closed_fin4]
  have hinj : ∀ T : Finset (Fin 4),
      Z.map beta.toEmbedding = T ↔ Z = T.map beta.symm.toEmbedding := by
    intro T
    constructor
    · rintro rfl; exact (map_map_beta Z).symm
    · rintro rfl
      ext i
      simp
  have hU : (univ : Finset (Fin 4)).map beta.symm.toEmbedding = Z₀ ∪ Z₁ := by
    rw [Z₀, Z₁, ← Finset.map_union]
    congr 1
  rw [hinj, hinj, hinj, hinj, Finset.map_empty, ← Z₀, ← Z₁, hU]

theorem qdeg_U : ∀ C, qdeg G M U C = if beta C = 0 then 3 else 1 := by
  intro C
  rw [qdeg_eq]
  have : ∀ i : Fin 4, ((U ×ˢ (univ : Finset (Fin 2))).filter
      fun h ↦ tri (ends h.1 h.2) = i).card = if i = 0 then 3 else 1 := by decide
  exact this _

/-- **The odd vertices of the components.** `Z₀` contains one and `Z₁` three circuits `C` with
`deg_U(C)` odd. -/
theorem odd_counts : (Z₀.filter fun C ↦ Odd (qdeg G M U C)).card = 1 ∧
    (Z₁.filter fun C ↦ Odd (qdeg G M U C)).card = 3 := by
  have hodd : ∀ C, Odd (qdeg G M U C) := by
    intro C
    rw [qdeg_U]
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  simp only [Finset.filter_true_of_mem fun C _ ↦ hodd C, Z₀, Z₁, Finset.card_map]
  decide

/-- **Property (ii) fails** for the star: the component `Z₀` of `R` contains an odd number of
circuits of odd `U`-degree. -/
theorem not_property_ii : ¬ ∀ Z : Finset (Circ G M),
    (∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)) →
      Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card := by
  intro h
  have hc : IsClosed Z₀ := (components_R Z₀).mpr (Or.inr (Or.inl rfl))
  have := h Z₀ hc
  rw [odd_counts.1] at this
  exact Nat.not_even_one this

end GraphPuzzles.GroupColourings.TruncatedK4
