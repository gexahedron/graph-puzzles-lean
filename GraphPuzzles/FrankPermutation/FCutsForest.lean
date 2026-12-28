module

public import GraphPuzzles.FrankPermutation.FrankStatements
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The cut of a vertex set inducing a forest

Lemma 2.4 of *Graph Puzzles IV.9*: in a cubic graph a vertex set of size `k` that induces a forest
with `c` components has a cut of `k + 2c` edges. The set has `k - c` inner edges: at most that many
because each component is acyclic, at least that many because each component is connected.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FCuts

open LoopMultigraph FiveFlowOddness SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {X : Finset V}

open Classical in
/-- The component of `v` in the subgraph induced by `X`. -/
noncomputable def compAt (G : LoopMultigraph V E) (X : Finset V) (v : V) : Finset V :=
  X.filter fun w ↦ InConn G Finset.univ X v w

omit [DecidableEq V] [DecidableEq E] in
theorem mem_compAt {v w : V} : w ∈ compAt G X v ↔ w ∈ X ∧ InConn G Finset.univ X v w := by
  simp [compAt]

omit [DecidableEq E] in
theorem mem_compsIn {K : Finset V} : K ∈ compsIn G X ↔ ∃ v ∈ X, compAt G X v = K := by
  classical
  unfold compsIn compAt
  simp only [Finset.mem_image]

omit [DecidableEq V] [DecidableEq E] in
theorem inConn_symm {v w : V} (h : InConn G Finset.univ X v w) : InConn G Finset.univ X w v := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨e, he, hin, hj⟩ := hs
    exact .head ⟨e, he, hin, hj.symm⟩ ih

omit [DecidableEq V] [DecidableEq E] in
theorem compAt_eq {v w : V} (h : InConn G Finset.univ X v w) : compAt G X v = compAt G X w := by
  ext x
  rw [mem_compAt, mem_compAt]
  exact and_congr_right fun _ ↦ ⟨fun hx ↦ (inConn_symm h).trans hx, fun hx ↦ h.trans hx⟩

omit [DecidableEq V] [DecidableEq E] in
theorem compAt_eq_iff {v w : V} (hw : w ∈ X) : compAt G X w = compAt G X v ↔ w ∈ compAt G X v := by
  refine ⟨fun h ↦ ?_, fun h ↦ (compAt_eq (mem_compAt.1 h).2).symm⟩
  rw [← h]
  exact mem_compAt.2 ⟨hw, .refl⟩

omit [DecidableEq V] [DecidableEq E] in
theorem inConn_edge {e : E} (h : Inside G X e) :
    InConn G Finset.univ X (G.endAt e 0) (G.endAt e 1) :=
  .single ⟨e, Finset.mem_univ _, h, .inl ⟨rfl, rfl⟩⟩

omit [DecidableEq V] [DecidableEq E] in
theorem inside_compAt_iff {v : V} {e : E} (h : Inside G X e) :
    compAt G X (G.endAt e 0) = compAt G X v ↔ Inside G (compAt G X v) e := by
  rw [compAt_eq_iff h.1]
  refine ⟨fun h0 ↦ ⟨h0, ?_⟩, fun h0 ↦ h0.1⟩
  exact mem_compAt.2 ⟨h.2, (mem_compAt.1 h0).2.trans (inConn_edge h)⟩

omit [DecidableEq E] in
/-- The vertices of `X`, counted by components. -/
theorem card_eq_sum : X.card = ∑ K ∈ compsIn G X, K.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := compAt G X) (t := compsIn G X)
    fun v hv ↦ mem_compsIn.2 ⟨v, hv, rfl⟩]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  obtain ⟨v, hv, rfl⟩ := mem_compsIn.1 hK
  congr 1
  ext w
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ (compAt_eq_iff h.1).1 h.2,
    fun h ↦ ⟨(mem_compAt.1 h).1, (compAt_eq_iff (mem_compAt.1 h).1).2 h⟩⟩

omit [DecidableEq E] in
/-- The inner edges of `X`, counted by components. -/
theorem inside_eq_sum :
    insideCard G Finset.univ X = ∑ K ∈ compsIn G X, insideCard G Finset.univ K := by
  classical
  unfold insideCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e ↦ compAt G X (G.endAt e 0))
    (t := compsIn G X)
    fun e he ↦ mem_compsIn.2 ⟨_, (Finset.mem_filter.1 he).2.1, rfl⟩]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  obtain ⟨v, hv, rfl⟩ := mem_compsIn.1 hK
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ (inside_compAt_iff h.1).1 h.2, fun h ↦ ?_⟩
  have hX : Inside G X e := ⟨(mem_compAt.1 h.1).1, (mem_compAt.1 h.2).1⟩
  exact ⟨hX, (inside_compAt_iff hX).2 h⟩

omit [DecidableEq E] in
/-- A walk inside `X` from a vertex of `S` to a vertex outside `S` uses an edge that leaves `S`. -/
theorem exists_leaving {S : Finset V} {v w : V} (h : InConn G Finset.univ X v w) (hv : v ∈ S)
    (hw : w ∉ S) : ∃ a b, ∃ e, InConn G Finset.univ X v a ∧ a ∈ S ∧ b ∉ S ∧ Inside G X e ∧
      ((G.endAt e 0 = a ∧ G.endAt e 1 = b) ∨ (G.endAt e 0 = b ∧ G.endAt e 1 = a)) := by
  induction h with
  | refl => exact absurd hv hw
  | @tail a b h1 h2 ih =>
    by_cases ha : a ∈ S
    · obtain ⟨e, -, hin, hj⟩ := h2
      exact ⟨a, b, e, h1, ha, hw, hin, hj⟩
    · exact ih ha

omit [DecidableEq E] in
/-- A component contains connected parts of every size. -/
theorem exists_part {v : V} (hv : v ∈ X) (m : ℕ) (hm : m + 1 ≤ (compAt G X v).card) :
    ∃ S ⊆ compAt G X v, v ∈ S ∧ S.card = m + 1 ∧ m ≤ insideCard G Finset.univ S := by
  induction m with
  | zero =>
    exact ⟨{v}, Finset.singleton_subset_iff.2 (mem_compAt.2 ⟨hv, .refl⟩), by simp, by simp,
      Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨S, hS, hvS, hc, hi⟩ := ih (by omega)
    obtain ⟨w, hw, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S)
      (t := compAt G X v) (by omega)
    obtain ⟨a, b, e, hva, ha, hb, hin, hj⟩ := exists_leaving (mem_compAt.1 hw).2 hvS hwS
    have hab : InConn G Finset.univ X a b := .single ⟨e, Finset.mem_univ _, hin, hj⟩
    have hbX : b ∈ X := by
      rcases hj with h | h
      · rw [← h.2]; exact hin.2
      · rw [← h.1]; exact hin.1
    refine ⟨insert b S, Finset.insert_subset (mem_compAt.2 ⟨hbX, hva.trans hab⟩) hS,
      Finset.mem_insert_of_mem hvS, by rw [Finset.card_insert_of_notMem hb, hc], ?_⟩
    refine Nat.succ_le_of_lt (hi.trans_lt (Finset.card_lt_card ?_))
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun f hf ↦ ?_, fun h ↦ ?_⟩
    · have := (Finset.mem_filter.1 hf).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_of_mem this.1,
        Finset.mem_insert_of_mem this.2⟩
    · have h1 : e ∈ Finset.univ.filter (Inside G (insert b S)) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases hj with h | h <;> simp [Inside, h.1, h.2, ha]
      rw [← h] at h1
      have h2 := (Finset.mem_filter.1 h1).2
      rcases hj with h | h
      · exact hb (h.2 ▸ h2.2)
      · exact hb (h.1 ▸ h2.1)

/-- Every component of an acyclic set has one inner edge less than vertices. -/
theorem inside_comp (hX : ¬ HasCycle G X) {K : Finset V} (hK : K ∈ compsIn G X) :
    insideCard G Finset.univ K + 1 = K.card := by
  obtain ⟨v, hv, rfl⟩ := mem_compsIn.1 hK
  have hne : (compAt G X v).Nonempty := ⟨v, mem_compAt.2 ⟨hv, .refl⟩⟩
  have h1 : ¬ (compAt G X v).card ≤ insideCard G Finset.univ (compAt G X v) := fun h ↦ by
    obtain ⟨C, h1, h2, h3, h4⟩ := Forest.pigeonStatement V E G Finset.univ _ hne h
    exact hX ⟨C, h1, h2, h3, fun e he ↦
      ⟨(mem_compAt.1 (h4 e he).1).1, (mem_compAt.1 (h4 e he).2).1⟩⟩
  have hpos := Finset.card_pos.2 hne
  obtain ⟨S, hS, -, hc, hi⟩ := exists_part (G := G) hv ((compAt G X v).card - 1) (by omega)
  have : S = compAt G X v := Finset.eq_of_subset_of_card_le hS (by omega)
  rw [this] at hi
  omega

/-- Lemma 2.4. -/
theorem forestCut : ForestCutStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg X hX
  have h1 := Forest.cutCountStatement V E G hdeg X
  have h2 : insideCard G Finset.univ X + (compsIn G X).card = X.card := by
    rw [inside_eq_sum, card_eq_sum (G := G), Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K hK ↦ inside_comp hX hK
  omega

end FCuts
end FrankPermutation
end GraphPuzzles
