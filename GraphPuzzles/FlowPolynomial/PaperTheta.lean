module

public import GraphPuzzles.FlowPolynomial.Mod16
public import GraphPuzzles.Planarity.Faces

@[expose] public section

/-!
# Theta graphs as in the paper: three internally disjoint paths

The paper defines a theta graph by two distinct branch vertices and three internally disjoint
paths joining them, and `Θ_{u,v}(G)` as the number of spanning subgraphs of `G` that are theta
graphs with branch vertices `u` and `v`.  Here a path is an edge set (`IsPathES`): its two ends
have degree `1`, every other vertex degree `0` or `2`, and the vertices it meets are connected
through it.  A spanning theta subgraph (`IsSpanningTheta`) is the union of three pairwise
edge-disjoint `u`–`v` paths no two of which share a vertex other than `u, v`, and which together
meet every vertex.

For loopless `G` this is equivalent to the encoding `IsTheta'` of `Theta.lean` (connected,
degrees `3` at `u, v` and `2` elsewhere, every edge at `v` on a cycle): `isSpanningTheta_iff`.
The three paths are recovered from the three non-zero `F₂`-flows of the subgraph (its cycle
space has dimension `2`): an edge lies on exactly two of the three cycles, and the path avoiding
a cycle is the set of edges on which that cycle's flow vanishes.

We also define Hamiltonian cycles as in the paper (a spanning subgraph that is a cycle, i.e.
connected and `2`-regular), `Θ(G)` as the number of spanning theta subgraphs, and prove
`2 Θ(G) = ∑_{u ≠ v} Θ_{u,v}(G)` (each theta subgraph has two ordered pairs of branch vertices).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph
open scoped BigOperators
open Classical

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Defs

variable (G : LoopMultigraph V E)

/-- A `u`–`v` path, as an edge set `P`: `u ≠ v` have degree `1` in `P`, every other vertex has
degree `0` or `2`, and the vertices met by `P` are connected through `P` (every two-colouring
constant along the edges of `P` is constant on them). -/
def IsPathES (P : Finset E) (u v : V) : Prop :=
  u ≠ v ∧ G.degreeIn P u = 1 ∧ G.degreeIn P v = 1 ∧
    (∀ y, y ≠ u → y ≠ v → G.degreeIn P y = 0 ∨ G.degreeIn P y = 2) ∧
    ∀ c : V → Bool, (∀ e ∈ P, c (G.endAt e 0) = c (G.endAt e 1)) →
      ∀ y, G.degreeIn P y ≠ 0 → c y = c u

/-- `J` is a spanning theta subgraph with branch vertices `u, v`: the union of three pairwise
edge-disjoint `u`–`v` paths, no two of which have a common vertex other than `u` and `v`, and
which together meet every vertex. -/
def IsSpanningTheta (J : Finset E) (u v : V) : Prop :=
  ∃ P : Fin 3 → Finset E, (∀ k, IsPathES G (P k) u v) ∧
    (∀ k l, k ≠ l → Disjoint (P k) (P l)) ∧ J = P 0 ∪ P 1 ∪ P 2 ∧
    (∀ y, y ≠ u → y ≠ v → ∀ k l, k ≠ l → G.degreeIn (P k) y = 0 ∨ G.degreeIn (P l) y = 0) ∧
    ∀ y, ∃ k, G.degreeIn (P k) y ≠ 0

/-- `Θ_{u,v}(G)`: the number of spanning theta subgraphs with branch vertices `u, v`. -/
noncomputable def thetaUV (u v : V) : ℕ :=
  (Finset.univ.filter fun J ↦ IsSpanningTheta G J u v).card

/-- `Θ(G)`: the number of spanning theta subgraphs. -/
noncomputable def thetaCount : ℕ :=
  (Finset.univ.filter fun J ↦ ∃ u v, IsSpanningTheta G J u v).card

/-- A Hamiltonian cycle: a spanning subgraph that is a cycle (connected and `2`-regular, loops
counted twice). -/
def IsHamiltonianCycle (J : Finset E) : Prop :=
  (restrictTo G J).IsConnected ∧ ∀ y, G.degreeIn J y = 2

end Defs

section Loopless

variable (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)

include hl in
/-- In a loopless multigraph the degree in an edge set is the number of its edges at the
vertex. -/
theorem degreeIn_eq_dg (F : Finset E) (y : V) : G.degreeIn F y = dg G F y := by
  unfold degreeIn dg
  have hF : F ∩ inc G y = F.filter fun e ↦ G.endAt e 0 = y ∨ G.endAt e 1 = y := by
    ext e; simp [inc]
  rw [hF, Finset.card_filter, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  by_cases h0 : G.endAt e 0 = y
  · have h1 : G.endAt e 1 ≠ y := fun h1 ↦ hl e (h0.trans h1.symm)
    simp [h0, h1]
  · by_cases h1 : G.endAt e 1 = y <;> simp [h0, h1]

theorem dg_union_disjoint {A B : Finset E} (h : Disjoint A B) (y : V) :
    dg G (A ∪ B) y = dg G A y + dg G B y := by
  unfold dg
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_left
    (Finset.disjoint_of_subset_right Finset.inter_subset_left h))

/-- The indicator of an edge set, as an `F₂`-function. -/
def ind (S : Finset E) : E → F₂ := fun e ↦ if e ∈ S then 1 else 0

include hl in
theorem inflow_ind (S : Finset E) (y : V) : inflow G (ind S) y = (dg G S y : F₂) := by
  rw [inflow_F₂ G hl, F₂_sum_eq_card]
  congr 2
  ext e
  by_cases he : e ∈ S <;> simp [ind, he]

include hl in
/-- The indicator of an edge set with even degrees inside `J` is a flow of `J`. -/
theorem ind_mem_Fl {S J : Finset E} (hSJ : S ⊆ J) (hev : ∀ y, Even (dg G S y)) :
    ind S ∈ Fl G J := by
  refine mem_Fl.mpr ⟨fun y ↦ ?_, fun e he ↦ ?_⟩
  · rw [inflow_ind G hl]
    obtain ⟨k, hk⟩ := hev y
    rw [hk, Nat.cast_add]
    exact F₂_add_self _
  · have : e ∉ S := fun h ↦ he (hSJ h)
    simp [ind, this]

/-- The colour of a vertex is the colour of the first end of an edge at it, if the edge is
monochromatic. -/
theorem colour_of_inc {c : V → Bool} {e : E} {y : V} (he : e ∈ inc G y)
    (hc : c (G.endAt e 0) = c (G.endAt e 1)) : c y = c (G.endAt e 0) := by
  rcases mem_inc.mp he with h | h
  · rw [h]
  · rw [← h, hc]

/-! ### Paths give an `IsTheta'` -/

include hl in
theorem isTheta'_of_isSpanningTheta {J : Finset E} {u v : V} (hT : IsSpanningTheta G J u v) :
    IsTheta' G u v J := by
  obtain ⟨P, hP, hdisj, hJ, hint, hcov⟩ := hT
  simp only [degreeIn_eq_dg G hl] at hint hcov
  have hP' : ∀ k, dg G (P k) u = 1 ∧ dg G (P k) v = 1 ∧
      (∀ y, y ≠ u → y ≠ v → dg G (P k) y = 0 ∨ dg G (P k) y = 2) := fun k ↦ by
    obtain ⟨-, h1, h2, h3, -⟩ := hP k
    simp only [degreeIn_eq_dg G hl] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have huv : u ≠ v := (hP 0).1
  have hd : ∀ y, dg G J y = dg G (P 0) y + dg G (P 1) y + dg G (P 2) y := fun y ↦ by
    rw [hJ, dg_union_disjoint G (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide),
      hdisj 1 2 (by decide)⟩), dg_union_disjoint G (hdisj 0 1 (by decide))]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc x w
    have hcP : ∀ k, ∀ e ∈ P k, c (G.endAt e 0) = c (G.endAt e 1) := fun k e he ↦
      hc ⟨e, by rw [hJ]; fin_cases k <;> simp_all⟩
    have hall : ∀ y, c y = c u := fun y ↦ by
      obtain ⟨k, hk⟩ := hcov y
      exact (hP k).2.2.2.2 c (hcP k) y (by rwa [degreeIn_eq_dg G hl])
    rw [hall x, hall w]
  · rw [hd, (hP' 0).1, (hP' 1).1, (hP' 2).1]
  · rw [hd, (hP' 0).2.1, (hP' 1).2.1, (hP' 2).2.1]
  · intro y hyu hyv
    obtain ⟨k, hk⟩ := hcov y
    have h01 := hint y hyu hyv 0 1 (by decide)
    have h02 := hint y hyu hyv 0 2 (by decide)
    have h12 := hint y hyu hyv 1 2 (by decide)
    have e0 := (hP' 0).2.2 y hyu hyv
    have e1 := (hP' 1).2.2 y hyu hyv
    have e2 := (hP' 2).2.2 y hyu hyv
    rw [hd]
    fin_cases k <;> simp at hk <;> omega
  · intro e he
    obtain ⟨heJ, hev⟩ := Finset.mem_inter.mp he
    obtain ⟨k, hk⟩ : ∃ k, e ∈ P k := by
      rw [hJ] at heJ
      simp only [Finset.mem_union] at heJ
      rcases heJ with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    have hkl : k ≠ k + 1 := by fin_cases k <;> decide
    refine ⟨ind (P k ∪ P (k + 1)), ind_mem_Fl G hl ?_ fun y ↦ ?_, by simp [ind, hk]⟩
    · intro f hf
      rw [hJ]
      rcases Finset.mem_union.mp hf with h | h <;> fin_cases k <;> simp_all
    · rw [dg_union_disjoint G (hdisj k (k + 1) hkl)]
      by_cases hyu : y = u
      · subst hyu; rw [(hP' k).1, (hP' (k + 1)).1]; decide
      by_cases hyv : y = v
      · subst hyv; rw [(hP' k).2.1, (hP' (k + 1)).2.1]; decide
      rcases (hP' k).2.2 y hyu hyv with h | h <;> rcases (hP' (k + 1)).2.2 y hyu hyv with h' | h' <;>
        rw [h, h'] <;> decide

/-! ### An `IsTheta'` gives three paths -/

theorem F₂_triple : ∀ t : Fin 3 → F₂, t 0 + t 1 + t 2 = 0 → (∃ k, t k = 1) →
    (∃ k, t k = 0) ∧ ∀ k l, k ≠ l → t k = 0 → t l = 1 := by
  decide

include hl in
theorem isSpanningTheta_of_isTheta' {J : Finset E} {u v : V} (huv : u ≠ v)
    (hT : IsTheta' G u v J) : IsSpanningTheta G J u v := by
  have hB : Bi G u v J := ⟨hT.1, hT.2.1, Ne.symm huv, hT.2.2.1, hT.2.2.2.1⟩
  have h4 := card_Fl_of_bi G hl hB
  have hNB := all_NB_of_theta' G hl huv hT
  obtain ⟨-, hu3, hv3, h2, -⟩ := hT
  -- the three non-zero flows of `J`
  obtain ⟨w₁, hw₁⟩ : ((Fl G J).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (zero_mem_Fl G J), h4]; decide
  obtain ⟨w₂, hw₂⟩ : (((Fl G J).erase 0).erase w₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hw₁,
      Finset.card_erase_of_mem (zero_mem_Fl G J), h4]; decide
  simp only [Finset.mem_erase] at hw₁ hw₂
  let W : Fin 3 → E → F₂ := ![w₁, w₂, w₁ + w₂]
  have hWmem : ∀ k, W k ∈ Fl G J := by
    intro k; fin_cases k
    · exact hw₁.2
    · exact hw₂.2.2
    · exact add_mem_Fl hw₁.2 hw₂.2.2
  have hall : ∀ w ∈ Fl G J, w = 0 ∨ ∃ k, w = W k := by
    intro w hw
    rcases eq_of_card_four h4 (zero_mem_Fl G J) hw₁.2 hw₂.2.2 (add_mem_Fl hw₁.2 hw₂.2.2) hw₁.1
      hw₂.2.1 (Ne.symm hw₂.1) w hw with h | h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨0, h⟩
    · exact Or.inr ⟨1, h⟩
    · exact Or.inr ⟨2, h⟩
  have hsum3 : ∀ e, W 0 e + W 1 e + W 2 e = 0 := fun e ↦ by
    simp only [W, Matrix.cons_val, Pi.add_apply]
    generalize w₁ e = a; generalize w₂ e = b; revert a b; decide
  have hone : ∀ e ∈ J, (∃ k, W k e = 0) ∧ ∀ k l, k ≠ l → W k e = 0 → W l e = 1 := by
    intro e he
    obtain ⟨w, hw, h1⟩ := hNB e he
    have : ∃ k, W k e = 1 := by
      rcases hall w hw with rfl | ⟨k, rfl⟩
      · exact absurd h1 (by simp)
      · exact ⟨k, h1⟩
    exact F₂_triple (fun k ↦ W k e) (hsum3 e) this
  let P : Fin 3 → Finset E := fun k ↦ J.filter fun e ↦ W k e = 0
  have hdisj : ∀ k l, k ≠ l → Disjoint (P k) (P l) := by
    intro k l hkl
    rw [Finset.disjoint_left]
    intro e hek hel
    simp only [P, Finset.mem_filter] at hek hel
    have := (hone e hek.1).2 k l hkl hek.2
    rw [hel.2] at this; exact zero_ne_one this
  have hJ : J = P 0 ∪ P 1 ∪ P 2 := by
    ext e
    simp only [P, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      obtain ⟨k, hk⟩ := (hone e he).1
      fin_cases k
      · exact Or.inl (Or.inl ⟨he, hk⟩)
      · exact Or.inl (Or.inr ⟨he, hk⟩)
      · exact Or.inr ⟨he, hk⟩
    · rintro ((h | h) | h) <;> exact h.1
  have hd : ∀ y, dg G J y = dg G (P 0) y + dg G (P 1) y + dg G (P 2) y := fun y ↦ by
    conv_lhs => rw [hJ]
    rw [dg_union_disjoint G (Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide),
      hdisj 1 2 (by decide)⟩), dg_union_disjoint G (hdisj 0 1 (by decide))]
  have hPy : ∀ k y, dg G (P k) y = ((J ∩ inc G y).filter fun e ↦ W k e = 0).card := by
    intro k y; unfold dg; congr 1; ext e
    simp only [P, Finset.mem_filter, Finset.mem_inter]; tauto
  have hpar : ∀ k y, ((J ∩ inc G y).filter fun e ↦ W k e = 0).card +
      ((J ∩ inc G y).filter fun e ↦ W k e = 1).card = dg G J y ∧
      Even ((J ∩ inc G y).filter fun e ↦ W k e = 1).card := by
    intro k y
    constructor
    · unfold dg
      rw [← Finset.card_filter_add_card_filter_not (s := J ∩ inc G y) (fun e ↦ W k e = 0)]
      congr 2
      exact Finset.filter_congr fun e _ ↦ (F₂_ne_zero_iff _).symm
    · have := flow_sum_inc_zero G hl (hWmem k) y
      rw [F₂_sum_eq_card] at this
      exact (ZMod.natCast_eq_zero_iff_even).mp this
  have hmid : ∀ k y, y ≠ u → y ≠ v → dg G (P k) y = 0 ∨ dg G (P k) y = 2 := by
    intro k y hyu hyv
    obtain ⟨hs, ⟨m, hm⟩⟩ := hpar k y
    rw [h2 y hyu hyv] at hs
    rw [hPy]
    omega
  have hend : ∀ k y, dg G J y = 3 → dg G (P k) y = 1 := by
    intro k y hy3
    have hodd : ∀ k, ∃ j, dg G (P k) y = 2 * j + 1 := by
      intro k
      obtain ⟨hs, ⟨m, hm⟩⟩ := hpar k y
      rw [hy3] at hs
      rw [hPy]
      exact ⟨1 - m, by omega⟩
    have hs := hd y
    rw [hy3] at hs
    obtain ⟨a0, ha0⟩ := hodd 0
    obtain ⟨a1, ha1⟩ := hodd 1
    obtain ⟨a2, ha2⟩ := hodd 2
    have e0 : dg G (P 0) y = 1 := by omega
    have e1 : dg G (P 1) y = 1 := by omega
    have e2 : dg G (P 2) y = 1 := by omega
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
  have hdu : ∀ k, dg G (P k) u = 1 := fun k ↦ hend k u hu3
  have hdv : ∀ k, dg G (P k) v = 1 := fun k ↦ hend k v hv3
  -- each `P k` is connected
  have hconnP : ∀ k (c : V → Bool), (∀ e ∈ P k, c (G.endAt e 0) = c (G.endAt e 1)) →
      ∀ y, dg G (P k) y ≠ 0 → c y = c u := by
    intro k c hc
    have hcol : ∀ y, ∀ e ∈ P k ∩ inc G y, c (G.endAt e 0) = c y := fun y e he ↦
      (colour_of_inc G (Finset.mem_inter.mp he).2 (hc e (Finset.mem_inter.mp he).1)).symm
    have hfil : ∀ (b : Bool) y, dg G ((P k).filter fun e ↦ decide (c (G.endAt e 0) = c u) = b) y =
        if decide (c y = c u) = b then dg G (P k) y else 0 := by
      intro b y
      unfold dg
      split_ifs with hy
      · congr 1; ext e
        simp only [Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨⟨h, by rw [hcol y e (Finset.mem_inter.mpr ⟨h, h'⟩)]; exact hy⟩, h'⟩
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        rintro e he
        simp only [Finset.mem_inter, Finset.mem_filter] at he
        exact hy (by rw [← hcol y e (Finset.mem_inter.mpr ⟨he.1.1, he.2⟩)]; exact he.1.2)
    have hcv : c v = c u := by
      by_contra hne
      have hs := sum_dg G hl ((P k).filter fun e ↦ decide (c (G.endAt e 0) = c u) = true)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)] at hs
      have heven : Even (∑ y ∈ (Finset.univ.erase u).erase v,
          dg G ((P k).filter fun e ↦ decide (c (G.endAt e 0) = c u) = true) y) := by
        apply Finset.even_sum
        intro y hy
        simp only [Finset.mem_erase] at hy
        rw [hfil]
        split_ifs
        · rcases hmid k y hy.2.1 hy.1 with h | h <;> rw [h] <;> decide
        · exact ⟨0, rfl⟩
      rw [hfil, hfil, ite_eq_left (by simp), ite_eq_right (by simpa using hne), hdu k] at hs
      obtain ⟨m, hm⟩ := heven
      omega
    -- the edges of `P k` of the other colour form a flow vanishing at `u`
    let C := (P k).filter fun e ↦ decide (c (G.endAt e 0) = c u) = false
    have hCflow : ind C ∈ Fl G J := by
      refine ind_mem_Fl G hl (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
        fun y ↦ ?_
      rw [hfil]
      split_ifs with hy
      · have hy' : c y ≠ c u := by simpa using hy
        have hyu : y ≠ u := fun h ↦ hy' (h ▸ rfl)
        have hyv : y ≠ v := fun h ↦ hy' (h ▸ hcv)
        rcases hmid k y hyu hyv with h | h <;> rw [h] <;> decide
      · exact ⟨0, rfl⟩
    have hCu : ∀ e ∈ J ∩ inc G u, ind C e = 0 := by
      intro e he
      have : e ∉ C := fun hC ↦ by
        simp only [C, Finset.mem_filter] at hC
        have := hcol u e (Finset.mem_inter.mpr ⟨hC.1, (Finset.mem_inter.mp he).2⟩)
        simp [this] at hC
      simp [ind, this]
    have hC0 : ind C = 0 := by
      rcases hall _ hCflow with h | ⟨m, hm⟩
      · exact h
      · exfalso
        obtain ⟨e, he, hWe⟩ : ∃ e ∈ J ∩ inc G u, W m e ≠ 0 := by
          by_contra hno
          push Not at hno
          have := hdu m
          rw [hPy, Finset.filter_true_of_mem hno] at this
          unfold dg at hu3
          omega
        exact hWe (by rw [← hm]; exact hCu e he)
    intro y hy
    obtain ⟨e, he⟩ : (P k ∩ inc G y).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hy)
    have heC : e ∉ C := fun hC ↦ by
      have := congrFun hC0 e
      simp [ind, hC] at this
    simp only [C, Finset.mem_filter, not_and] at heC
    have := heC (Finset.mem_inter.mp he).1
    rw [← hcol y e he]
    simpa using this
  refine ⟨P, fun k ↦ ⟨huv, ?_, ?_, ?_, ?_⟩, hdisj, hJ, ?_, ?_⟩
  · rw [degreeIn_eq_dg G hl]; exact hdu k
  · rw [degreeIn_eq_dg G hl]; exact hdv k
  · intro y hyu hyv; simp only [degreeIn_eq_dg G hl]; exact hmid k y hyu hyv
  · intro c hc y hy; rw [degreeIn_eq_dg G hl] at hy; exact hconnP k c hc y hy
  · intro y hyu hyv k l hkl
    simp only [degreeIn_eq_dg G hl]
    have hs := hd y
    rw [h2 y hyu hyv] at hs
    have := hmid 0 y hyu hyv
    have := hmid 1 y hyu hyv
    have := hmid 2 y hyu hyv
    fin_cases k <;> fin_cases l <;> simp only [Fin.reduceFinMk, Fin.isValue, ne_eq,
      not_true_eq_false] at hkl ⊢ <;> omega
  · intro y
    simp only [degreeIn_eq_dg G hl]
    by_cases hyu : y = u
    · exact ⟨0, by rw [hyu, hdu]; decide⟩
    by_cases hyv : y = v
    · exact ⟨0, by rw [hyv, hdv]; decide⟩
    have hs := hd y
    rw [h2 y hyu hyv] at hs
    by_cases h0 : dg G (P 0) y = 0
    · by_cases h1 : dg G (P 1) y = 0
      · exact ⟨2, by omega⟩
      · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩

include hl in
theorem isSpanningTheta_iff {J : Finset E} {u v : V} (huv : u ≠ v) :
    IsSpanningTheta G J u v ↔ IsTheta' G u v J :=
  ⟨isTheta'_of_isSpanningTheta G hl, isSpanningTheta_of_isTheta' G hl huv⟩

include hl in
theorem thetaUV_eq {u v : V} (huv : u ≠ v) :
    thetaUV G u v = (Finset.univ.filter (IsTheta' G u v)).card := by
  unfold thetaUV
  congr 1
  exact Finset.filter_congr fun J _ ↦ isSpanningTheta_iff G hl huv

include hl in
theorem isThetaSub_iff (J : Finset E) : IsThetaSub G J ↔ ∃ u v, IsSpanningTheta G J u v := by
  constructor
  · rintro ⟨hconn, hdeg, hD, hNB⟩
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hD
    have hmem : ∀ y, dg G J y = 3 ↔ y = a ∨ y = b := fun y ↦ by
      have : y ∈ Finset.univ.filter (fun y ↦ dg G J y = 3) ↔ y ∈ ({a, b} : Finset V) := by
        rw [hs]
      simpa using this
    refine ⟨a, b, (isSpanningTheta_iff G hl hab).mpr ⟨hconn, (hmem a).mpr (Or.inl rfl),
      (hmem b).mpr (Or.inr rfl), fun y hya hyb ↦ ?_, fun e he ↦ hNB e (Finset.mem_inter.mp he).1⟩⟩
    rcases hdeg y with h | h
    · exact h
    · rcases (hmem y).mp h with h' | h'
      · exact absurd h' hya
      · exact absurd h' hyb
  · rintro ⟨u, v, hT⟩
    have huv : u ≠ v := by obtain ⟨P, hP, -⟩ := hT; exact (hP 0).1
    have hT' := isTheta'_of_isSpanningTheta G hl hT
    have hall := all_NB_of_theta' G hl huv hT'
    obtain ⟨hconn, hu, hv, h2, -⟩ := hT'
    refine ⟨hconn, fun y ↦ ?_, ?_, hall⟩
    · by_cases hyu : y = u
      · right; rw [hyu, hu]
      by_cases hyv : y = v
      · right; rw [hyv, hv]
      left; exact h2 y hyu hyv
    · have : (Finset.univ.filter fun y ↦ dg G J y = 3) = {u, v} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          by_contra h
          push Not at h
          rw [h2 y h.1 h.2] at hy
          exact absurd hy (by decide)
        · rintro (rfl | rfl)
          · exact hu
          · exact hv
      rw [this, Finset.card_pair huv]

include hl in
theorem thetaCount_eq : thetaCount G = (Finset.univ.filter (IsThetaSub G)).card := by
  unfold thetaCount
  congr 1
  exact Finset.filter_congr fun J _ ↦ (isThetaSub_iff G hl J).symm

include hl in
/-- `Θ(G) = ∑_{\{u,v\}} Θ_{u,v}(G)`, in ordered form: every spanning theta subgraph is counted
once for each of the two orders of its branch vertices. -/
theorem two_mul_thetaCount :
    2 * thetaCount G = ∑ p ∈ (Finset.univ : Finset V).offDiag, thetaUV G p.1 p.2 := by
  unfold thetaUV thetaCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Finset.card_filter]
  by_cases hJ : ∃ u v, IsSpanningTheta G J u v
  · rw [ite_eq_left hJ]
    obtain ⟨hconn, hdeg, hD, hNB⟩ := (isThetaSub_iff G hl J).mpr hJ
    have hfil : (Finset.univ : Finset V).offDiag.filter (fun p ↦ IsSpanningTheta G J p.1 p.2) =
        (Finset.univ.filter fun y ↦ dg G J y = 3).offDiag := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huv, hT⟩
        obtain ⟨-, hu, hv, -, -⟩ := (isSpanningTheta_iff G hl huv).mp hT
        exact ⟨hu, hv, huv⟩
      · rintro ⟨hu, hv, huv⟩
        refine ⟨huv, (isSpanningTheta_iff G hl huv).mpr ⟨hconn, hu, hv, fun y hyu hyv ↦ ?_,
          fun e he ↦ hNB e (Finset.mem_inter.mp he).1⟩⟩
        rcases hdeg y with h | h
        · exact h
        · exfalso
          have hsub : ({u, v, y} : Finset V) ⊆ Finset.univ.filter fun y ↦ dg G J y = 3 := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> simp [*]
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm hyu]),
            Finset.card_pair (Ne.symm hyv), hD] at this
          omega
    rw [hfil, Finset.offDiag_card, hD]; rfl
  · rw [ite_eq_right hJ, mul_zero, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p _ hp ↦ hJ ⟨p.1, p.2, hp⟩

/-- **Lemma theta** (paper form): in a simple non-Hamiltonian cubic graph, `Θ_{u,v}(G)` is even
for every pair of distinct vertices. -/
theorem lemma_theta_simple (hs : Planarity.IsSimple G) (hc : ∀ v, G.degree v = 3)
    (hnh : ¬ ∃ J, IsHamiltonianCycle G J) {u v : V} (huv : u ≠ v) : Even (thetaUV G u v) := by
  rw [thetaUV_eq G hs.1 huv]
  refine theta'_even G hs.1 hc (fun J hJ h2 ↦ hnh ⟨J, hJ, fun y ↦ ?_⟩) huv
  rw [degreeIn_eq_dg G hs.1]
  exact h2 y

end Loopless

/-! ### Lemma mod16 for simple snarks -/

/-- A snark in the sense of the paper: a connected bridgeless cubic multigraph with no proper
`3`-edge-colouring. -/
def IsSnarkMultigraph (G : LoopMultigraph V E) : Prop :=
  G.IsConnected ∧ G.IsBridgeless ∧ (∀ v, G.degree v = 3) ∧ ¬ ∃ g : E → Color, G.ProperOff ∅ g

/-- A loopless cubic multigraph without proper `3`-edge-colouring has no Hamiltonian cycle. -/
theorem not_hamiltonian (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : ∀ v, G.degree v = 3) (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) :
    ¬ ∃ J, IsHamiltonianCycle G J := by
  rintro ⟨J, hJ, h2⟩
  exact false_of_ham G hl hc hnc hJ fun y ↦ by rw [← degreeIn_eq_dg G hl]; exact h2 y

/-- **Lemma mod16** (paper form): for every simple snark, `F_G(8) ≡ 8 Θ(G) ≡ 0 (mod 16)`. -/
theorem lemma_mod16_simple (G : LoopMultigraph V E) (hs : Planarity.IsSimple G)
    (hG : IsSnarkMultigraph G) :
    (flowPoly G).eval 8 ≡ 8 * (thetaCount G : ℤ) [ZMOD 16] ∧
      8 * (thetaCount G : ℤ) ≡ 0 [ZMOD 16] := by
  obtain ⟨-, -, hc, hnc⟩ := hG
  have hl := hs.1
  have h8 : (flowPoly G).eval 8 = nzCount Color3 G := by
    have := flowPoly_eval_card G Color3
    rwa [nat_card_color3] at this
  refine ⟨?_, ?_⟩
  · rw [h8]
    refine (ZMod.intCast_eq_intCast_iff _ _ 16).mp ?_
    push_cast
    rw [nzCount_color3_cast_eq G hl hc hnc, thetaCount_eq G hl]
  · rw [thetaCount_eq G hl]
    obtain ⟨k, hk⟩ := thetaSub_even G hl hc hnc
    rw [hk, Int.modEq_zero_iff_dvd]
    exact ⟨k, by push_cast; ring⟩

end GraphPuzzles.FlowPolynomial
