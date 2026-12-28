module

public import GraphPuzzles.SignedFlowSix.ReplStructCopy
public import GraphPuzzles.Bricks.Brick

@[expose] public section

/-!
# Proposition 6.1 (i) of *Graph Puzzles V.7*

The girth of `G^H`, and the contract theorem `replStruct`.

An even edge set of `G^H` is restricted to a copy `H_v` and completed by the edges `o o_i` for
the edges attached to that copy; the result is an even edge set of `H`.
-/

namespace GraphPuzzles.SignedFlowSix.ReplStruct

open LoopMultigraph

/-- Even edge sets through sums over edge ends. -/
theorem even_iff_sum (S : SG) (F : Finset S.E) :
    S.graph.IsEvenEdgeSet F ↔ ∀ v, ∑ e, ∑ i, (if S.graph.endAt e i = v then
      (if e ∈ F then (1 : F₂) else 0) else 0) = 0 := by
  refine forall_congr' fun v ↦ ?_
  have h : ∑ e ∈ F, S.graph.edgeIncidence v e = ∑ e, ∑ i, (if S.graph.endAt e i = v then
      (if e ∈ F then (1 : F₂) else 0) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ e ∈ F)
      (fun e ↦ ∑ i, (if S.graph.endAt e i = v then (if e ∈ F then (1 : F₂) else 0) else 0)),
      Finset.sum_eq_zero (s := Finset.univ.filter fun e ↦ e ∉ F), add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Fin.sum_univ_two, ite_eq_left he]
      rfl
    · intro e he
      simp [(Finset.mem_filter.mp he).2]
  rw [h]

/-- A sum over all edge ends of an edge function with values in `F₂` vanishes; hence evenness at
all vertices but one is enough. -/
theorem sum_zero_of_others (S : SG) (y : S.E → F₂) (o : S.V)
    (h : ∀ w, w ≠ o → ∑ e, ∑ i, (if S.graph.endAt e i = w then y e else 0) = 0) :
    ∑ e, ∑ i, (if S.graph.endAt e i = o then y e else 0) = 0 := by
  have h1 : ∑ w, ∑ e, ∑ i, (if S.graph.endAt e i = w then y e else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Finset.sum_comm, Fin.sum_univ_two]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact F₂_add_self _
  rwa [Finset.sum_eq_single o (fun w _ hw ↦ h w hw) (by simp)] at h1

variable {G H : SG} {o : H.V} {b : Fin 3 → H.E × Fin 2} {hb : H.IsStar o b}
  {num : G.E × Fin 2 → Fin 3}

/-- The edge `e` of the copy `H_v`, as an edge of `G^H`. -/
def inner (G H : SG) (o : H.V) (b : Fin 3 → H.E × Fin 2) (hb : H.IsStar o b)
    (num : G.E × Fin 2 → Fin 3) (v : G.V) (e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}) :
    (replace G H o b hb num).E := .inr (v, e)

/-- The edge `e^H` of `G^H`. -/
def outer (G H : SG) (o : H.V) (b : Fin 3 → H.E × Fin 2) (hb : H.IsStar o b)
    (num : G.E × Fin 2 → Fin 3) (e : G.E) : (replace G H o b hb num).E := .inl e

/-- The trace of an even edge set of `G^H` on the copy `H_v`, completed at `o`, is even. -/
theorem exists_trace {v : G.V} {a : Fin 3 → G.E × Fin 2} (ha : G.IsStar v a)
    (hna : ∀ i, num (a i) = i) (F : Finset (replace G H o b hb num).E)
    (hF : (replace G H o b hb num).graph.IsEvenEdgeSet F) :
    ∃ J : Finset H.E, H.graph.IsEvenEdgeSet J ∧
      (∀ e h, e ∈ J ↔ inner G H o b hb num v ⟨e, h⟩ ∈ F) ∧
      ∀ j, (b j).1 ∈ J ↔ outer G H o b hb num (a j).1 ∈ F := by
  let P : H.E → Prop := fun e ↦
    (∃ h, inner G H o b hb num v ⟨e, h⟩ ∈ F) ∨
      ∃ j, (b j).1 = e ∧ outer G H o b hb num (a j).1 ∈ F
  have : DecidablePred P := Classical.decPred P
  have h1 : ∀ e h, e ∈ Finset.univ.filter P ↔
      inner G H o b hb num v ⟨e, h⟩ ∈ F := by
    intro e h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · rintro (⟨_, h'⟩ | ⟨j, hj, _⟩)
      · exact h'
      · exact absurd h ((star_edge_iff hb e).mpr ⟨j, hj⟩)
    · exact fun h' ↦ Or.inl ⟨h, h'⟩
  have h2 : ∀ j, (b j).1 ∈ Finset.univ.filter P ↔
      outer G H o b hb num (a j).1 ∈ F := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · rintro (⟨h, _⟩ | ⟨k, hk, h'⟩)
      · exact absurd h ((star_edge_iff hb _).mpr ⟨j, rfl⟩)
      · rwa [star_fst_inj hb hk] at h'
    · exact fun h' ↦ Or.inr ⟨j, rfl, h'⟩
  refine ⟨Finset.univ.filter P, (even_iff_sum H _).mpr ?_, h1, h2⟩
  have hne : ∀ w, w ≠ o → ∑ e, ∑ i, (if H.graph.endAt e i = w then
      (if e ∈ Finset.univ.filter P then (1 : F₂) else 0) else 0) = 0 := by
    intro w hw
    have hy1 : ∀ e h, (if e ∈ Finset.univ.filter P then (1 : F₂) else 0) =
        if inner G H o b hb num v ⟨e, h⟩ ∈ F then 1 else 0 := fun e h ↦
      ite_congr (propext (h1 e h)) (fun _ ↦ rfl) fun _ ↦ rfl
    have hy2 : ∀ j, (if (b j).1 ∈ Finset.univ.filter P then (1 : F₂) else 0) =
        if outer G H o b hb num (a j).1 ∈ F then 1 else 0 := fun j ↦
      ite_congr (propext (h2 j)) (fun _ ↦ rfl) fun _ ↦ rfl
    have h3 := incidence_sum ha hna (fun f ↦ if f ∈ F then (1 : F₂) else 0)
      (fun e ↦ if e ∈ Finset.univ.filter P then (1 : F₂) else 0) hy1 hy2 ⟨w, hw⟩
    exact h3.symm.trans ((even_iff_sum _ F).mp hF (vtx G H o b hb num v ⟨w, hw⟩))
  intro w
  by_cases hw : w = o
  · rw [hw]
    exact sum_zero_of_others H _ o hne
  · exact hne w hw

/-- An even edge set contains at most two edges of a star. -/
theorem star_le_two (hb : H.IsStar o b) {J : Finset H.E} (hJ : H.graph.IsEvenEdgeSet J) :
    ∑ j, (if (b j).1 ∈ J then 1 else 0) ≤ 2 := by
  have h := (even_iff_sum H J).mp hJ o
  rw [star_ends_sum hb (fun e _ ↦ if e ∈ J then (1 : F₂) else 0)] at h
  rw [Fin.sum_univ_three] at h ⊢
  by_cases h0 : (b 0).1 ∈ J <;> by_cases h1 : (b 1).1 ∈ J <;> by_cases h2 : (b 2).1 ∈ J <;>
    simp only [h0, h1, h2, ite_true, ite_false] at h ⊢ <;>
    first
      | omega
      | exact absurd h (by decide)

/-- The number of edges of `F` inside the copy `H_v`. -/
def inside (F : Finset (replace G H o b hb num).E) (v : G.V) : ℕ :=
  ∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o},
    if inner G H o b hb num v e ∈ F then 1 else 0

theorem card_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α] (F : Finset α) :
    F.card = ∑ f, if f ∈ F then 1 else 0 := by
  simp

theorem sum_inside_le (F : Finset (replace G H o b hb num).E) : ∑ v, inside F v ≤ F.card := by
  have h : F.card = (∑ e : G.E, if outer G H o b hb num e ∈ F then 1 else 0) +
      ∑ v, inside F v := by
    rw [card_eq_sum_ite F]
    refine (Fintype.sum_sum_type _).trans ?_
    congr 1
    exact Fintype.sum_prod_type _
  omega

/-- A nonempty even edge set of a graph of girth at least `γ` has at least `γ` edges. -/
theorem le_card_of_even {S : SG} {γ : ℕ} (hg : S.GirthAtLeast γ) {J : Finset S.E}
    (hJ : S.graph.IsEvenEdgeSet J) (hne : J.Nonempty) : γ ≤ J.card := by
  obtain ⟨C, hC⟩ := exists_circuit_of_even hJ hne
  exact (hg C).trans (Finset.card_le_card hC)

/-- `G^H` has girth at least the girth of `H`. -/
theorem replace_girthAtLeast (hGc : G.IsCubic) (hGb : G.IsBridgeless) (hn : G.IsNumbering num)
    {γ : ℕ} (hγ : 4 ≤ γ) (hg : H.GirthAtLeast γ) :
    (replace G H o b hb num).GirthAtLeast γ := by
  intro C
  have hl := no_loop hGc hGb
  have htot := sum_inside_le C.edges
  -- the count in a copy met by the circuit
  have hcount : ∀ (v : G.V) (a : Fin 3 → G.E × Fin 2), G.IsStar v a → (∀ i, num (a i) = i) →
      ((∃ e, inner G H o b hb num v e ∈ C.edges) ∨
        ∃ j, outer G H o b hb num (a j).1 ∈ C.edges) →
      γ ≤ inside C.edges v +
        ∑ j, (if outer G H o b hb num (a j).1 ∈ C.edges then 1 else 0) ∧
      ∑ j, (if outer G H o b hb num (a j).1 ∈ C.edges then 1 else 0) ≤ 2 := by
    intro v a ha hna hex
    obtain ⟨J, hJ, h1, h2⟩ := exists_trace ha hna C.edges (C.even)
    have hne : J.Nonempty := by
      rcases hex with ⟨e, he⟩ | ⟨j, hj⟩
      · exact ⟨e.1, (h1 e.1 e.2).mpr he⟩
      · exact ⟨_, (h2 j).mpr hj⟩
    have h3 := le_card_of_even hg hJ hne
    have h4 := star_le_two hb hJ
    rw [card_eq_sum_ite J, star_edge_sum hb] at h3
    have h5 : ∑ e : {e : H.E // ∀ i, H.graph.endAt e i ≠ o}, (if e.1 ∈ J then 1 else 0) =
        inside C.edges v :=
      Finset.sum_congr rfl fun e _ ↦
        ite_congr (propext (h1 e.1 e.2)) (fun _ ↦ rfl) fun _ ↦ rfl
    have h6 : ∑ j, (if (b j).1 ∈ J then 1 else 0) =
        ∑ j, (if outer G H o b hb num (a j).1 ∈ C.edges then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦
        ite_congr (propext (h2 j)) (fun _ ↦ rfl) fun _ ↦ rfl
    rw [h5, h6] at h3
    rw [h6] at h4
    exact ⟨h3, h4⟩
  by_cases hinl : ∃ e, outer G H o b hb num e ∈ C.edges
  · obtain ⟨e, he⟩ := hinl
    have hside : ∀ i, γ ≤ inside C.edges (G.graph.endAt e i) + 2 := by
      intro i
      obtain ⟨a, ha, hna⟩ := exists_star hGc hl hn (G.graph.endAt e i)
      obtain ⟨j, hj⟩ := ha.all (e, i) rfl
      have h := hcount _ a ha hna (Or.inr ⟨j, by rw [hj]; exact he⟩)
      omega
    have h2 : inside C.edges (G.graph.endAt e 0) + inside C.edges (G.graph.endAt e 1) ≤
        ∑ v, inside C.edges v := by
      rw [← Finset.sum_pair (hl e)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h0 := hside 0
    have h1 := hside 1
    omega
  · obtain ⟨f, hf⟩ := C.nonempty
    rcases f with e | ⟨v, e⟩
    · exact absurd ⟨e, hf⟩ hinl
    · obtain ⟨a, ha, hna⟩ := exists_star hGc hl hn v
      have h := (hcount v a ha hna (Or.inl ⟨e, hf⟩)).1
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hinl ⟨_, h⟩] at h
      have h2 := Finset.single_le_sum (f := inside C.edges) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v)
      omega

/-- A graph of girth at least 4 (indeed 3) is simple. -/
theorem isSimple_of_girth {S : SG} {γ : ℕ} (hγ : 4 ≤ γ) (hg : S.GirthAtLeast γ) :
    S.IsSimple := by
  constructor
  · intro e he
    have h := le_card_of_even hg (S.graph.singleton_loop_even e he) (Finset.singleton_nonempty e)
    rw [Finset.card_singleton] at h
    omega
  · intro e f hef hpar
    have hev : S.graph.IsEvenEdgeSet {e, f} := by
      intro v
      rw [Finset.sum_pair hef, edgeIncidence, edgeIncidence]
      rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1]
        exact F₂_add_self _
      · rw [h0, h1, add_comm (if S.graph.endAt f 1 = v then (1 : F₂) else 0)]
        exact F₂_add_self _
    have h := le_card_of_even hg hev ⟨e, by simp⟩
    rw [Finset.card_pair hef] at h
    omega

/-- **Proposition 6.1 (i)**: `G^H` is simple, cubic, connected and bridgeless, and its girth is
at least the girth of `H`. -/
theorem replStruct : ReplStructStatement := by
  intro G H o b hb num γ hGc hGconn hGb hn hHc hHconn _ hHbip hγ hg
  have hHb := bridgeless_of_bipartite hHc hHbip
  have hgirth := replace_girthAtLeast (hb := hb) hGc hGb hn hγ hg
  exact ⟨isSimple_of_girth hγ hgirth, replace_isCubic hGc hGb hn hHc,
    replace_isConnected hGconn hHconn hHb,
    replace_isBridgeless hGc hGconn hGb hn hHconn hHb, hgirth⟩

end GraphPuzzles.SignedFlowSix.ReplStruct
