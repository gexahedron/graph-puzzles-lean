module

public import GraphPuzzles.CompatibleDecompositions.Runs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# The chain obstruction (2.1) and the order of the dimers in Lemma 2.3

* `IsFace.no_chain` is (2.1): in an allowed face no cycle of `Γ` is the union of runs of
  length at least two and of one-position gaps.
* `IsFace.not_adj_of_gap` and `IsFace.not_gap_triples`: the two neighbours of a one-position
  gap lie in different runs, and they are not both in triples.
* `IsFace.exists_unconstrained` gives the processing order of the dimers in the proof of
  Lemma 2.3: every nonempty union `Y` of dimers contains a position that is separated by no
  one-position gap from `Y` or from a triple.  The paper orders the dimers along the paths of
  its graph `H_dim`; the lemma states the property of that order which the proof uses, and
  its proof is the paper's argument (a component of `Γ` all of whose dimers are constrained
  on both sides is covered by dimers, the triple and gaps, against (2.1)), with the parity
  of the degree sum of `Γ[Y ∪ gaps]` in place of the description of `H_dim` as a union of
  paths.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

namespace TransitionSystem

/-! ### Small facts about `Γ` -/

/-- A position has at most two neighbours. -/
theorem three_nbrs {x a b c : E} (ha : T.conflict.Adj x a) (hb : T.conflict.Adj x b)
    (hc : T.conflict.Adj x c) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  have hsub : ({a, b, c} : Finset E) ⊆ T.nbrs x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (T.mem_nbrs).mpr (by assumption)
  have := (Finset.card_le_card hsub).trans (T.card_nbrs_le_two x)
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this
  omega

/-- The degree sum of an induced subgraph of `Γ` is even. -/
theorem even_sum_card_adj [DecidableRel T.conflict.Adj] (S : Finset E) :
    Even (∑ x ∈ S, (S.filter (T.conflict.Adj x)).card) := by
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
  have h1 : ∀ x ∈ S, ((S.filter (T.conflict.Adj x)).card : ZMod 2) =
      ∑ y ∈ S, if T.conflict.Adj x y then 1 else 0 := by
    intro x _
    rw [Finset.natCast_card_filter]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_product' (f := fun x y ↦
    if T.conflict.Adj x y then (1 : ZMod 2) else 0)]
  refine Finset.sum_involution (fun q _ ↦ q.swap) ?_ ?_ ?_ ?_
  · intro q _
    simp only [Prod.fst_swap, Prod.snd_swap]
    by_cases h : T.conflict.Adj q.1 q.2
    · rw [ite_eq_left h, ite_eq_left h.symm]; decide
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm)]; simp
  · intro q _ hq h
    have hadj : T.conflict.Adj q.1 q.2 := by
      by_contra h'
      exact hq (ite_eq_right h')
    have h2 : q.2 = q.1 := congrArg Prod.fst h
    rw [h2] at hadj
    exact T.conflict.loopless.irrefl _ hadj
  · intro q hq
    simp only [Finset.mem_product] at hq ⊢
    exact ⟨hq.2, hq.1⟩
  · intro q _
    exact Prod.swap_swap q

/-- A triangle of `Γ` is a component. -/
theorem comp_eq_triangle {x a b : E} (ha : T.conflict.Adj x a) (hb : T.conflict.Adj x b)
    (hab' : T.conflict.Adj a b) : T.comp x = {x, a, b} := by
  have hab : a ≠ b := hab'.ne
  refine T.comp_eq_of_closed (by simp) ?_ ?_
  · intro z hz y hzy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · rcases (T.adj_iff_of_two hab ha hb).mp hzy with rfl | rfl <;> simp
    · rcases (T.adj_iff_of_two hb.ne ha.symm hab').mp hzy with rfl | rfl <;> simp
    · rcases (T.adj_iff_of_two ha.ne hb.symm hab'.symm).mp hzy with rfl | rfl <;> simp
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact T.mem_comp_self _
    · exact T.mem_comp_of_adj (T.mem_comp_self _) ha
    · exact T.mem_comp_of_adj (T.mem_comp_self _) hb

theorem isTriangleComponent_of_triangle {x a b : E} (ha : T.conflict.Adj x a)
    (hb : T.conflict.Adj x b) (hab' : T.conflict.Adj a b) : T.IsTriangleComponent (T.comp x) := by
  rw [T.comp_eq_triangle ha hb hab']
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [ha.ne, hb.ne]), Finset.card_pair hab'.ne]
  · intro z hz y hy hzy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hy
    rcases hz with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact (hzy rfl).elim
      | assumption
      | exact SimpleGraph.Adj.symm (by assumption)
  · intro z hz y hzy
    have : T.comp x = {x, a, b} := T.comp_eq_triangle ha hb hab'
    rw [← this] at hz ⊢
    exact T.mem_comp_of_adj hz hzy

/-- A square of `Γ` is a component. -/
theorem comp_eq_square {a b c d : E} (hab : T.conflict.Adj a b) (hbc : T.conflict.Adj b c)
    (hcd : T.conflict.Adj c d) (hda : T.conflict.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    T.comp a = {a, b, c, d} := by
  refine T.comp_eq_of_closed (by simp) ?_ ?_
  · intro z hz y hzy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · rcases (T.adj_iff_of_two hbd hab hda.symm).mp hzy with rfl | rfl <;> simp
    · rcases (T.adj_iff_of_two hac hab.symm hbc).mp hzy with rfl | rfl <;> simp
    · rcases (T.adj_iff_of_two hbd hbc.symm hcd).mp hzy with rfl | rfl <;> simp
    · rcases (T.adj_iff_of_two hac hda hcd.symm).mp hzy with rfl | rfl <;> simp
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    have hb : b ∈ T.comp a := T.mem_comp_of_adj (T.mem_comp_self _) hab
    have hc : c ∈ T.comp a := T.mem_comp_of_adj hb hbc
    rcases hz with rfl | rfl | rfl | rfl
    · exact T.mem_comp_self _
    · exact hb
    · exact hc
    · exact T.mem_comp_of_adj hc hcd

theorem three_le_card_comp_of_cycle {e : E} (hcyc : T.IsCycleComp e) : 3 ≤ (T.comp e).card := by
  obtain ⟨a, b, hab, hnb⟩ := Finset.card_eq_two.mp (hcyc e (T.mem_comp_self e))
  have ha' : T.conflict.Adj e a := (T.mem_nbrs).mp (by rw [hnb]; simp)
  have hb' : T.conflict.Adj e b := (T.mem_nbrs).mp (by rw [hnb]; simp)
  have hsub : ({a, b, e} : Finset E) ⊆ T.comp e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact T.mem_comp_of_adj (T.mem_comp_self _) ha'
    · exact T.mem_comp_of_adj (T.mem_comp_self _) hb'
    · exact T.mem_comp_self _
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, ha'.ne.symm]),
    Finset.card_pair hb'.ne.symm] at this
  exact this

/-! ### Triples -/

variable {T}

/-- A triple lies on an odd cycle of length at least five. -/
theorem IsFace.triple_comp {I : Finset E} {p : E → Palette} (hF : T.IsFace I p) {i : E}
    (hi : i ∈ I) (h3 : (T.run I i).card = 3) :
    T.IsCycleComp i ∧ Odd (T.comp i).card ∧ 5 ≤ (T.comp i).card := by
  have hsub : T.run I i ⊆ I ∩ T.comp i :=
    fun j hj ↦ Finset.mem_inter.mpr ⟨T.run_subset I i hj, T.run_subset_comp I i hj⟩
  have hcard := Finset.card_le_card hsub
  by_cases htri : T.IsTriangleComponent (T.comp i)
  · have := hF.triangle i htri
    omega
  by_cases hpe : ¬ T.IsCycleComp i ∨ Even (T.comp i).card
  · have := hF.pathOrEven i hpe i (Finset.mem_inter.mpr ⟨hi, T.mem_comp_self i⟩)
    omega
  push Not at hpe
  obtain ⟨hcyc, hodd⟩ := hpe
  refine ⟨hcyc, hodd, ?_⟩
  have h3' := T.three_le_card_comp_of_cycle hcyc
  have hne : (T.comp i).card ≠ 3 := fun h ↦ htri (T.isTriangleComponent_of_cycle hcyc h)
  obtain ⟨k, hk⟩ := hodd
  omega

/-- At most one triple on a component. -/
theorem IsFace.run_eq_of_triples {I : Finset E} {p : E → Palette} (hF : T.IsFace I p) {i j : E}
    (hi : i ∈ I) (hj : j ∈ I) (hij : j ∈ T.comp i) (hi3 : (T.run I i).card = 3)
    (hj3 : (T.run I j).card = 3) : T.run I j = T.run I i := by
  obtain ⟨hcyc, hodd, h5⟩ := hF.triple_comp hi hi3
  exact ((hF.odd i hcyc hodd h5).2.2 i (Finset.mem_inter.mpr ⟨hi, T.mem_comp_self i⟩) j
    (Finset.mem_inter.mpr ⟨hj, hij⟩) hi3 hj3).symm

/-! ### Gaps -/

theorem IsGap.symm {I : Finset E} {g x y : E} (h : T.IsGap I g x y) : T.IsGap I g y x :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

theorem IsGap.nbrs_eq {I : Finset E} {g x y : E} (h : T.IsGap I g x y) : T.nbrs g = {x, y} :=
  T.nbrs_eq_of_two h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

/-- The two neighbours of a one-position gap are not adjacent. -/
theorem IsFace.not_adj_of_gap {I : Finset E} {p : E → Palette} (hF : T.IsFace I p)
    {g x y : E} (hgap : T.IsGap I g x y) : ¬ T.conflict.Adj x y := by
  intro hxy
  obtain ⟨_, hx, hy, hne, hgx, hgy⟩ := hgap
  have htri := T.isTriangleComponent_of_triangle hgx hgy hxy
  have h1 := hF.triangle g htri
  have hsub : ({x, y} : Finset E) ⊆ I ∩ T.comp g := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hx, T.mem_comp_of_adj (T.mem_comp_self _) hgx⟩
    · exact Finset.mem_inter.mpr ⟨hy, T.mem_comp_of_adj (T.mem_comp_self _) hgy⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at this
  omega

/-- The two neighbours of a one-position gap do not both lie in triples. -/
theorem IsFace.not_gap_triples {I : Finset E} {p : E → Palette} (hF : T.IsFace I p)
    {g x y : E} (hgap : T.IsGap I g x y) (hx3 : (T.run I x).card = 3)
    (hy3 : (T.run I y).card = 3) : False := by
  have hnadj := hF.not_adj_of_gap hgap
  obtain ⟨hg, hx, hy, hxy, hgx, hgy⟩ := hgap
  have hyC : y ∈ T.comp x :=
    T.mem_comp_of_adj (T.mem_comp_of_adj (T.mem_comp_self x) hgx.symm) hgy
  have hrun := hF.run_eq_of_triples hx hy hyC hx3 hy3
  obtain ⟨t₁, m, t₂, hR, h1m, hm2, h12, ha1, ha2, hn12⟩ := IsFace.triple_structure T hF hx hx3
  have hxR : x ∈ T.run I x := T.mem_run_self hx
  have hyR : y ∈ T.run I x := hrun ▸ T.mem_run_self hy
  rw [hR] at hxR hyR
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxR hyR
  have hmI : m ∈ I := T.run_subset I x (by rw [hR]; simp)
  have hmg : m ≠ g := fun h ↦ hg (h ▸ hmI)
  -- `x` and `y` are the two ends of the triple
  have key : ∀ a b, (a = t₁ ∨ a = m ∨ a = t₂) → (b = t₁ ∨ b = m ∨ b = t₂) → a ≠ b →
      ¬ T.conflict.Adj a b → (a = t₁ ∧ b = t₂) ∨ (a = t₂ ∧ b = t₁) := by
    intro a b ha hb hab hn
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact (hab rfl).elim
      | exact (hn (by assumption)).elim
      | exact (hn (SimpleGraph.Adj.symm (by assumption))).elim
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
  have hsq : T.conflict.Adj g t₁ → T.conflict.Adj g t₂ → (T.comp t₁).card = 4 := by
    intro hga hgb
    rw [T.comp_eq_square ha1 ha2 hgb.symm hga h12 hmg]
    have hg1 : t₁ ≠ g := fun h ↦ hg (h ▸ T.run_subset I x (by rw [hR]; simp))
    have hg2 : t₂ ≠ g := fun h ↦ hg (h ▸ T.run_subset I x (by rw [hR]; simp))
    rw [Finset.card_insert_of_notMem (by simp [h1m, h12, hg1]),
      Finset.card_insert_of_notMem (by simp [hm2, hmg]), Finset.card_pair hg2]
  have h4 : (T.comp t₁).card = 4 := by
    rcases key x y hxR hyR hxy hnadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsq (h1 ▸ hgx) (h2 ▸ hgy)
    · exact hsq (h2 ▸ hgy) (h1 ▸ hgx)
  have ht₁C : t₁ ∈ T.comp x := T.run_subset_comp I x (by rw [hR]; simp)
  have hcomp : T.comp x = T.comp t₁ := (T.comp_eq_of_mem ht₁C).symm
  have heven : Even (T.comp x).card := by rw [hcomp, h4]; decide
  have := hF.pathOrEven x (Or.inr heven) x (Finset.mem_inter.mpr ⟨hx, T.mem_comp_self x⟩)
  omega

/-! ### The chain obstruction (2.1) -/

/-- **(2.1).** In an allowed face, no cycle of `Γ` is the union of runs of length at least two
and of one-position gaps. -/
theorem IsFace.no_chain {I : Finset E} {p : E → Palette} (hF : T.IsFace I p) {e : E}
    (hcyc : T.IsCycleComp e) (hsel : ∀ x ∈ I ∩ T.comp e, 2 ≤ (T.run I x).card)
    (hgap : ∀ g ∈ T.comp e, g ∉ I → ∀ h, T.conflict.Adj g h → h ∈ I) : False := by
  classical
  -- a selected position on the cycle
  have hx₀ : ∃ x₀, x₀ ∈ I ∩ T.comp e := by
    by_cases he : e ∈ I
    · exact ⟨e, Finset.mem_inter.mpr ⟨he, T.mem_comp_self e⟩⟩
    · obtain ⟨a, b, _, hnb⟩ := Finset.card_eq_two.mp (hcyc e (T.mem_comp_self e))
      have ha : T.conflict.Adj e a := (T.mem_nbrs).mp (by rw [hnb]; simp)
      exact ⟨a, Finset.mem_inter.mpr ⟨hgap e (T.mem_comp_self e) he a ha,
        T.mem_comp_of_adj (T.mem_comp_self e) ha⟩⟩
  obtain ⟨x₀, hx₀⟩ := hx₀
  -- a selected neighbour of a selected position
  have hselnb : ∀ x ∈ I ∩ T.comp e, ∃ y ∈ I ∩ T.comp e, T.conflict.Adj x y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := T.exists_adj_of_two_le (T.mem_run_self (Finset.mem_inter.mp hx).1)
      (hsel x hx)
    exact ⟨y, Finset.mem_inter.mpr ⟨T.run_subset I x hy,
      T.mem_comp_of_adj (Finset.mem_inter.mp hx).2 hxy⟩, hxy⟩
  have h3 := T.three_le_card_comp_of_cycle hcyc
  by_cases hc3 : (T.comp e).card = 3
  · -- triangle component
    have h1 := hF.triangle e (T.isTriangleComponent_of_cycle hcyc hc3)
    obtain ⟨y, hy, hxy⟩ := hselnb x₀ hx₀
    have hsub : ({x₀, y} : Finset E) ⊆ I ∩ T.comp e := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx₀
      · exact hy
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hxy.ne] at this
    omega
  by_cases heven : Even (T.comp e).card
  · -- even cycle: the excluded pattern `110110⋯`
    exact hF.noPattern e hcyc heven ⟨fun i hi ↦ le_antisymm
      (hF.pathOrEven e (Or.inr heven) i hi) (hsel i hi), hgap⟩
  -- odd cycle of length at least five
  rw [Nat.not_even_iff_odd] at heven
  have h5 : 5 ≤ (T.comp e).card := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨hcount, hrun3, huniq⟩ := hF.odd e hcyc heven h5
  set C := T.comp e with hC
  set A := I ∩ C with hA
  set B := C.filter (· ∉ I) with hB
  have hAB : A.card + B.card = C.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [hA, hB, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.mem_filter.mp hxB).2 (Finset.mem_inter.mp hxA).1
  -- double counting of the edges between selected and unselected positions of `C`
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B)
    (r := T.conflict.Adj)
  have hRt : ∀ g ∈ B, (A.bipartiteBelow T.conflict.Adj g).card = 2 := by
    intro g hg
    obtain ⟨hgC, hgI⟩ := Finset.mem_filter.mp hg
    rw [← hcyc g hgC]
    congr 1
    ext x
    simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_inter, mem_nbrs, hA]
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · intro h; exact ⟨⟨hgap g hgC hgI x h, T.mem_comp_of_adj hgC h⟩, h.symm⟩
  have hLt : ∀ x ∈ A, (B.bipartiteAbove T.conflict.Adj x).card +
      (A.filter (T.conflict.Adj x)).card = 2 := by
    intro x hx
    obtain ⟨_, hxC⟩ := Finset.mem_inter.mp hx
    rw [← hcyc x hxC, ← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [Finset.bipartiteAbove, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        mem_nbrs, hA, hB]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        have hyC : y ∈ C := T.mem_comp_of_adj hxC h
        by_cases hyI : y ∈ I
        · exact Or.inr ⟨⟨hyI, hyC⟩, h⟩
        · exact Or.inl ⟨⟨hyC, hyI⟩, h⟩
    · rw [Finset.disjoint_left]
      intro y hyB hyA
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyB).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp hyA).1).1
  set B' := A.filter fun x ↦ (A.filter (T.conflict.Adj x)).card = 2 with hB'
  have hdeg : ∀ x ∈ A, (A.filter (T.conflict.Adj x)).card =
      1 + if (A.filter (T.conflict.Adj x)).card = 2 then 1 else 0 := by
    intro x hx
    have hle : (A.filter (T.conflict.Adj x)).card ≤ 2 := by
      have := hLt x hx
      omega
    have hpos : 1 ≤ (A.filter (T.conflict.Adj x)).card := by
      obtain ⟨y, hy, hxy⟩ := hselnb x hx
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩
    split_ifs <;> omega
  have hsumd : ∑ x ∈ A, (A.filter (T.conflict.Adj x)).card = A.card + B'.card := by
    rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, Finset.sum_boole]
    simp [hB']
  have hsumL : ∑ x ∈ A, (B.bipartiteAbove T.conflict.Adj x).card +
      ∑ x ∈ A, (A.filter (T.conflict.Adj x)).card = 2 * A.card := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hLt, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hsumR : ∑ g ∈ B, (A.bipartiteBelow T.conflict.Adj g).card = 2 * B.card := by
    rw [Finset.sum_congr rfl hRt, Finset.sum_const, smul_eq_mul, mul_comm]
  -- at most one position has two selected neighbours
  have hB'1 : B'.card ≤ 1 := by
    rw [Finset.card_le_one]
    have hstr : ∀ x ∈ B', ∃ a b, a ≠ b ∧ T.conflict.Adj x a ∧ T.conflict.Adj x b ∧
        a ∈ I ∧ b ∈ I ∧ (T.run I x).card = 3 ∧ T.run I x = {x, a, b} := by
      intro x hx
      obtain ⟨hxA, h2⟩ := Finset.mem_filter.mp hx
      obtain ⟨a, b, hab, hfab⟩ := Finset.card_eq_two.mp h2
      have haf : a ∈ A.filter (T.conflict.Adj x) := by rw [hfab]; simp
      have hbf : b ∈ A.filter (T.conflict.Adj x) := by rw [hfab]; simp
      obtain ⟨haA, hxa⟩ := Finset.mem_filter.mp haf
      obtain ⟨hbA, hxb⟩ := Finset.mem_filter.mp hbf
      have hxI := (Finset.mem_inter.mp hxA).1
      have haI := (Finset.mem_inter.mp haA).1
      have hbI := (Finset.mem_inter.mp hbA).1
      refine ⟨a, b, hab, hxa, hxb, haI, hbI, ?_⟩
      have hsub : ({x, a, b} : Finset E) ⊆ T.run I x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact T.mem_run_self hxI
        · exact T.mem_run_of_adj (T.mem_run_self hxI) haI hxa
        · exact T.mem_run_of_adj (T.mem_run_self hxI) hbI hxb
      have h3 : ({x, a, b} : Finset E).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxa.ne, hxb.ne]), Finset.card_pair hab]
      have hle := Finset.card_le_card hsub
      have hle' := hrun3 x hxA
      refine ⟨by omega, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
    intro x hx y hy
    by_contra hxy
    obtain ⟨a, b, hab, hxa, hxb, haI, hbI, hx3, hRx⟩ := hstr x hx
    obtain ⟨c, d, hcd, hyc, hyd, hcI, hdI, hy3, hRy⟩ := hstr y hy
    have hxA := (Finset.mem_filter.mp hx).1
    have hyA := (Finset.mem_filter.mp hy).1
    have hrun : T.run I x = T.run I y := huniq x hxA y hyA hx3 hy3
    have hyR : y ∈ T.run I x := by rw [hrun]; exact T.mem_run_self (Finset.mem_inter.mp hyA).1
    have hcR : c ∈ T.run I x := by rw [hrun, hRy]; simp
    have hdR : d ∈ T.run I x := by rw [hrun, hRy]; simp
    rw [hRx] at hyR hcR hdR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyR hcR hdR
    -- `x, a, b` form a triangle, so `C` has three positions
    have htri : T.conflict.Adj a b := by
      rcases hyR with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · -- `y = a`; its neighbours `c, d` lie in `{x, a, b}`
        rcases hcR with rfl | rfl | rfl <;> rcases hdR with rfl | rfl | rfl <;>
          first
          | exact (hcd rfl).elim
          | exact (T.conflict.loopless.irrefl _ (by assumption)).elim
          | assumption
      · rcases hcR with rfl | rfl | rfl <;> rcases hdR with rfl | rfl | rfl <;>
          first
          | exact (hcd rfl).elim
          | exact (T.conflict.loopless.irrefl _ (by assumption)).elim
          | exact SimpleGraph.Adj.symm (by assumption)
    have hxC := (Finset.mem_inter.mp hxA).2
    have hCx : T.comp x = C := T.comp_eq_of_mem hxC
    have := T.comp_eq_triangle hxa hxb htri
    rw [hCx] at this
    have hc' : C.card = 3 := by
      rw [this, Finset.card_insert_of_notMem (by simp [hxa.ne, hxb.ne]), Finset.card_pair hab]
    omega
  have hcount' : 2 * A.card ≤ C.card + 1 := hcount
  omega

/-! ### The processing order of the dimers -/

/-- A selected position `x` is *constrained* by `Y` if a one-position gap separates it from a
position of `Y` or of a triple. -/
def Constrained (I Y : Finset E) (x : E) : Prop :=
  ∃ g y, T.IsGap I g x y ∧ (y ∈ Y ∨ (y ∈ I ∧ (T.run I y).card = 3))

/-- The neighbours of a one-position gap inside a set `S`. -/
theorem IsGap.filter_adj {I : Finset E} {g a b : E} (hgap : T.IsGap I g a b) (S : Finset E)
    [DecidablePred (T.conflict.Adj g)] :
    S.filter (T.conflict.Adj g) = ({a, b} : Finset E).filter (· ∈ S) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  rw [T.adj_iff_of_two hgap.2.2.2.1 hgap.2.2.2.2.1 hgap.2.2.2.2.2]
  tauto

/-- **The order of the dimers in Lemma 2.3.**  Let `Y` be a nonempty set of positions of
dimers that contains, with each position, its partner.  Some position of `Y` is separated by no
one-position gap from `Y` or from a triple. -/
theorem IsFace.exists_unconstrained {I : Finset E} {p : E → Palette} (hF : T.IsFace I p)
    {Y : Finset E} (hYD : ∀ x ∈ Y, x ∈ I ∧ (T.run I x).card = 2)
    (hYc : ∀ x ∈ Y, ∀ y ∈ I, T.conflict.Adj x y → y ∈ Y) (hne : Y.Nonempty) :
    ∃ x ∈ Y, ¬ T.Constrained I Y x := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hne
  set C := T.comp x₀ with hC
  have hpart : ∀ x ∈ Y, ∃ j ∈ Y, T.conflict.Adj x j := by
    intro x hx
    obtain ⟨j, _, hxj, hR⟩ := T.dimer_structure (hYD x hx).1 (hYD x hx).2
    have hjI : j ∈ I := T.run_subset I x (by rw [hR]; simp)
    exact ⟨j, hYc x hx j hjI hxj, hxj⟩
  set Yc := Y.filter (· ∈ C) with hYcdef
  set Tc := I.filter (fun t ↦ (T.run I t).card = 3 ∧ t ∈ C) with hTcdef
  set G' := C.filter (fun g ↦ ∃ x y, T.IsGap I g x y ∧
    (x ∈ Y ∨ (x ∈ I ∧ (T.run I x).card = 3)) ∧ (y ∈ Y ∨ (y ∈ I ∧ (T.run I y).card = 3)))
    with hG'def
  have hx₀Yc : x₀ ∈ Yc := Finset.mem_filter.mpr ⟨hx₀, T.mem_comp_self x₀⟩
  have hYcI : ∀ x ∈ Yc, x ∈ I := fun x hx ↦ (hYD x (Finset.mem_filter.mp hx).1).1
  have hYc2 : ∀ x ∈ Yc, (T.run I x).card = 2 := fun x hx ↦ (hYD x (Finset.mem_filter.mp hx).1).2
  have hTcI : ∀ x ∈ Tc, x ∈ I := fun x hx ↦ (Finset.mem_filter.mp hx).1
  have hTc3 : ∀ x ∈ Tc, (T.run I x).card = 3 := fun x hx ↦ (Finset.mem_filter.mp hx).2.1
  have hG'gap : ∀ g ∈ G', ∃ x y, T.IsGap I g x y ∧ (x ∈ Yc ∨ x ∈ Tc) ∧ (y ∈ Yc ∨ y ∈ Tc) := by
    intro g hg
    obtain ⟨hgC, x, y, hgap, hx, hy⟩ := Finset.mem_filter.mp hg
    have hxC : x ∈ C := T.mem_comp_of_adj hgC hgap.2.2.2.2.1
    have hyC : y ∈ C := T.mem_comp_of_adj hgC hgap.2.2.2.2.2
    refine ⟨x, y, hgap, ?_, ?_⟩
    · rcases hx with hx | hx
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hxC⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hx.1, hx.2, hxC⟩)
    · rcases hy with hy | hy
      · exact Or.inl (Finset.mem_filter.mpr ⟨hy, hyC⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hy.1, hy.2, hyC⟩)
  have hG'I : ∀ g ∈ G', g ∉ I := by
    intro g hg
    obtain ⟨x, y, hgap, _⟩ := hG'gap g hg
    exact hgap.1
  have hG'C : ∀ g ∈ G', g ∈ C := fun g hg ↦ (Finset.mem_filter.mp hg).1
  have hG'card : ∀ g ∈ G', (T.nbrs g).card = 2 := by
    intro g hg
    obtain ⟨x, y, hgap, _⟩ := hG'gap g hg
    rw [hgap.nbrs_eq, Finset.card_pair hgap.2.2.2.1]
  -- neighbours of positions of `Yc`
  have hYnb : ∀ x ∈ Yc, ∀ z, T.conflict.Adj x z → z ∈ Yc ∨ z ∈ G' := by
    intro x hx z hxz
    obtain ⟨hxY, hxC⟩ := Finset.mem_filter.mp hx
    have hzC : z ∈ C := T.mem_comp_of_adj hxC hxz
    by_cases hzI : z ∈ I
    · exact Or.inl (Finset.mem_filter.mpr ⟨hYc x hxY z hzI hxz, hzC⟩)
    · obtain ⟨g, y, hgap, hy⟩ := hcon x hxY
      obtain ⟨j, hjY, hxj⟩ := hpart x hxY
      have hjI := (hYD j hjY).1
      have hgz : g = z := T.three_nbrs hxj hgap.2.2.2.2.1.symm hxz
        (fun h ↦ hgap.1 (h ▸ hjI)) (fun h ↦ hzI (h ▸ hjI))
      subst hgz
      exact Or.inr (Finset.mem_filter.mpr ⟨hzC, x, y, hgap, Or.inl hxY, hy⟩)
  have hYcard : ∀ x ∈ Yc, (T.nbrs x).card = 2 := by
    intro x hx
    obtain ⟨hxY, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨g, y, hgap, _⟩ := hcon x hxY
    obtain ⟨j, hjY, hxj⟩ := hpart x hxY
    have hjg : j ≠ g := fun h ↦ hgap.1 (h ▸ (hYD j hjY).1)
    rw [T.nbrs_eq_of_two hjg hxj hgap.2.2.2.2.1.symm, Finset.card_pair hjg]
  have hYcTc : ∀ x ∈ Yc, x ∉ Tc := by
    intro x hx hxT
    have h2 := hYc2 x hx
    have h3 := hTc3 x hxT
    omega
  -- the chain obstruction applied to `C`
  have hchain : C ⊆ Yc ∪ G' ∪ Tc → (∀ f ∈ Tc, (T.nbrs f).card = 2) → False := by
    intro hsub hTcard
    refine hF.no_chain (e := x₀) ?_ ?_ ?_
    · intro f hf
      rcases Finset.mem_union.mp (hsub hf) with hf | hf
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact hYcard f hf
        · exact hG'card f hf
      · exact hTcard f hf
    · intro x hx
      obtain ⟨hxI, hxC⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp (hsub hxC) with hx' | hx'
      · rcases Finset.mem_union.mp hx' with hx' | hx'
        · exact (hYc2 x hx').ge
        · exact (hG'I x hx' hxI).elim
      · exact (hTc3 x hx').ge.trans' (by norm_num)
    · intro g hgC hgI h hgh
      rcases Finset.mem_union.mp (hsub hgC) with hg' | hg'
      · rcases Finset.mem_union.mp hg' with hg' | hg'
        · exact (hgI (hYcI g hg')).elim
        · obtain ⟨x, y, hgap, _⟩ := hG'gap g hg'
          rcases (T.adj_iff_of_two hgap.2.2.2.1 hgap.2.2.2.2.1 hgap.2.2.2.2.2).mp hgh with
            rfl | rfl
          · exact hgap.2.1
          · exact hgap.2.2.1
      · exact (hgI (hTcI g hg')).elim
  set K := G'.filter (fun g ↦ ∃ t ∈ Tc, T.conflict.Adj g t) with hKdef
  by_cases hK : K = ∅
  · -- no gap of `G'` touches the triple: `C` is covered by `Yc` and `G'`
    have hclosed : ∀ x ∈ Yc ∪ G', ∀ y, T.conflict.Adj x y → y ∈ Yc ∪ G' := by
      intro x hx y hxy
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases hYnb x hx y hxy with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      · obtain ⟨a, b, hgap, ha, hb⟩ := hG'gap x hx
        have hnotT : ∀ t ∈ Tc, ¬ T.conflict.Adj x t := by
          intro t ht hxt
          have : x ∈ K := Finset.mem_filter.mpr ⟨hx, t, ht, hxt⟩
          rw [hK] at this
          simp at this
        rcases (T.adj_iff_of_two hgap.2.2.2.1 hgap.2.2.2.2.1 hgap.2.2.2.2.2).mp hxy with
          rfl | rfl
        · rcases ha with ha | ha
          · exact Finset.mem_union_left _ ha
          · exact (hnotT _ ha hxy).elim
        · rcases hb with hb | hb
          · exact Finset.mem_union_left _ hb
          · exact (hnotT _ hb hxy).elim
    have hCS : C = Yc ∪ G' := T.comp_eq_of_closed (Finset.mem_union_left _ hx₀Yc) hclosed
      (fun z hz ↦ by
        rcases Finset.mem_union.mp hz with hz | hz
        · exact (Finset.mem_filter.mp hz).2
        · exact hG'C z hz)
    refine hchain (by rw [hCS]; exact Finset.subset_union_left) ?_
    intro f hf
    have hfC := (Finset.mem_filter.mp hf).2.2
    rw [hCS] at hfC
    rcases Finset.mem_union.mp hfC with h | h
    · exact (hYcTc f h hf).elim
    · exact (hG'I f h (hTcI f hf)).elim
  · -- a gap of `G'` touches the triple of `C`
    obtain ⟨g₁, hg₁⟩ := Finset.ne_empty_iff_nonempty.mp hK
    obtain ⟨_, t, ht, _⟩ := Finset.mem_filter.mp hg₁
    have htI := hTcI t ht
    have ht3 := hTc3 t ht
    have htC : t ∈ C := (Finset.mem_filter.mp ht).2.2
    obtain ⟨t₁, m, t₂, hR, h1m, hm2, h12, ha1, ha2, hn12⟩ :=
      IsFace.triple_structure T hF htI ht3
    have hCt : T.comp t = C := T.comp_eq_of_mem htC
    have hTc : ∀ z, z ∈ Tc ↔ z = t₁ ∨ z = m ∨ z = t₂ := by
      intro z
      constructor
      · intro hz
        have hzt : z ∈ T.comp t := by rw [hCt]; exact (Finset.mem_filter.mp hz).2.2
        have := hF.run_eq_of_triples htI (hTcI z hz) hzt ht3 (hTc3 z hz)
        have hzR : z ∈ T.run I t := this ▸ T.mem_run_self (hTcI z hz)
        rw [hR] at hzR
        simpa using hzR
      · intro hz
        have hzR : z ∈ T.run I t := by rw [hR]; simpa using hz
        refine Finset.mem_filter.mpr ⟨T.run_subset I t hzR, ?_, ?_⟩
        · rw [T.run_eq_of_mem hzR]; exact ht3
        · rw [← hCt]; exact T.run_subset_comp I t hzR
    have ht₁ : t₁ ∈ Tc := (hTc t₁).mpr (Or.inl rfl)
    have hm : m ∈ Tc := (hTc m).mpr (Or.inr (Or.inl rfl))
    have ht₂ : t₂ ∈ Tc := (hTc t₂).mpr (Or.inr (Or.inr rfl))
    have hmnb : ∀ z, T.conflict.Adj m z → z = t₁ ∨ z = t₂ :=
      fun z hz ↦ (T.adj_iff_of_two h12 ha1.symm ha2).mp hz
    -- every gap of `K` touches an end of the triple
    have hKend : ∀ g ∈ K, T.conflict.Adj g t₁ ∨ T.conflict.Adj g t₂ := by
      intro g hg
      obtain ⟨hgG, t', ht', hgt'⟩ := Finset.mem_filter.mp hg
      rcases (hTc t').mp ht' with rfl | rfl | rfl
      · exact Or.inl hgt'
      · rcases hmnb g hgt'.symm with rfl | rfl
        · exact (hG'I _ hgG (hTcI _ ht₁)).elim
        · exact (hG'I _ hgG (hTcI _ ht₂)).elim
      · exact Or.inr hgt'
    have hKle : ∀ t' ∈ Tc, t' ≠ m → ∀ g ∈ K, ∀ g' ∈ K, T.conflict.Adj g t' →
        T.conflict.Adj g' t' → g = g' := by
      intro t' ht' htm g hg g' hg' hgt hg't
      have hadj : T.conflict.Adj t' m := by
        rcases (hTc t').mp ht' with rfl | rfl | rfl
        · exact ha1
        · exact (htm rfl).elim
        · exact ha2.symm
      have hmI := hTcI m hm
      exact T.three_nbrs hadj hgt.symm hg't.symm
        (fun h ↦ hG'I g (Finset.mem_filter.mp hg).1 (h ▸ hmI))
        (fun h ↦ hG'I g' (Finset.mem_filter.mp hg').1 (h ▸ hmI))
    set K₁ := K.filter (fun g ↦ T.conflict.Adj g t₁)
    set K₂ := K.filter (fun g ↦ T.conflict.Adj g t₂)
    have hK₁ : K₁.card ≤ 1 := Finset.card_le_one.mpr fun g hg g' hg' ↦
      hKle t₁ ht₁ h1m g (Finset.mem_filter.mp hg).1 g' (Finset.mem_filter.mp hg').1
        (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hg').2
    have hK₂ : K₂.card ≤ 1 := Finset.card_le_one.mpr fun g hg g' hg' ↦
      hKle t₂ ht₂ hm2.symm g (Finset.mem_filter.mp hg).1 g' (Finset.mem_filter.mp hg').1
        (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hg').2
    have hKsub : K ⊆ K₁ ∪ K₂ := by
      intro g hg
      rcases hKend g hg with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, h⟩)
    have hKcard : K.card ≤ K₁.card + K₂.card :=
      (Finset.card_le_card hKsub).trans (Finset.card_union_le _ _)
    -- parity of the degree sum of `Γ[Yc ∪ G']`
    set S₀ := Yc ∪ G' with hS₀
    have hdisj : Disjoint Yc G' := by
      rw [Finset.disjoint_left]
      intro x hx hxG
      exact hG'I x hxG (hYcI x hx)
    have hdY : ∀ x ∈ Yc, (S₀.filter (T.conflict.Adj x)).card = 2 := by
      intro x hx
      rw [← hYcard x hx]
      congr 1
      ext z
      simp only [Finset.mem_filter, mem_nbrs]
      constructor
      · exact fun h ↦ h.2
      · intro h
        refine ⟨?_, h⟩
        rcases hYnb x hx z h with h' | h'
        · exact Finset.mem_union_left _ h'
        · exact Finset.mem_union_right _ h'
    have hmemS₀ : ∀ z, z ∈ Yc ∨ z ∈ Tc → (z ∈ S₀ ↔ z ∈ Yc) := by
      intro z hz
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h
        · exact h
        · rcases hz with hz | hz
          · exact hz
          · exact (hG'I z h (hTcI z hz)).elim
      · exact fun h ↦ Finset.mem_union_left _ h
    have hdG : ∀ g ∈ G', (S₀.filter (T.conflict.Adj g)).card + (if g ∈ K then 1 else 0) = 2 := by
      intro g hg
      obtain ⟨a, b, hgap, ha, hb⟩ := hG'gap g hg
      have hab := hgap.2.2.2.1
      rw [hgap.filter_adj S₀]
      have hKiff : g ∈ K ↔ a ∈ Tc ∨ b ∈ Tc := by
        constructor
        · intro hgK
          obtain ⟨_, t', ht', hgt'⟩ := Finset.mem_filter.mp hgK
          rcases (T.adj_iff_of_two hab hgap.2.2.2.2.1 hgap.2.2.2.2.2).mp hgt' with rfl | rfl
          · exact Or.inl ht'
          · exact Or.inr ht'
        · rintro (h | h)
          · exact Finset.mem_filter.mpr ⟨hg, a, h, hgap.2.2.2.2.1⟩
          · exact Finset.mem_filter.mpr ⟨hg, b, h, hgap.2.2.2.2.2⟩
      have hnot : ¬ (a ∈ Tc ∧ b ∈ Tc) := fun h ↦
        hF.not_gap_triples hgap (hTc3 a h.1) (hTc3 b h.2)
      have haS := hmemS₀ a ha
      have hbS := hmemS₀ b hb
      rw [Finset.filter_insert, Finset.filter_singleton]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have hgK : g ∉ K := by
          rw [hKiff]
          rintro (h | h)
          · exact hYcTc a ha h
          · exact hYcTc b hb h
        have ha' : a ∈ S₀ := haS.mpr ha
        have hb' : b ∈ S₀ := hbS.mpr hb
        simp only [ha', hb', ite_true, hgK, ite_false, Finset.card_pair hab]
      · have hgK : g ∈ K := hKiff.mpr (Or.inr hb)
        have ha' : a ∈ S₀ := haS.mpr ha
        have hb' : b ∉ S₀ := fun h ↦ hYcTc b (hbS.mp h) hb
        simp only [ha', hb', ite_true, ite_false, hgK]
        simp
      · have hgK : g ∈ K := hKiff.mpr (Or.inl ha)
        have ha' : a ∉ S₀ := fun h ↦ hYcTc a (haS.mp h) ha
        have hb' : b ∈ S₀ := hbS.mpr hb
        simp only [ha', hb', ite_true, ite_false, hgK]
        simp
      · exact (hnot ⟨ha, hb⟩).elim
    have hsum : ∑ x ∈ S₀, (S₀.filter (T.conflict.Adj x)).card + K.card =
        2 * Yc.card + 2 * G'.card := by
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl hdY, Finset.sum_const, smul_eq_mul]
      have h1 : ∑ x ∈ G', (S₀.filter (T.conflict.Adj x)).card +
          ∑ x ∈ G', (if x ∈ K then 1 else 0) = 2 * G'.card := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hdG, Finset.sum_const, smul_eq_mul,
          mul_comm]
      have h2 : ∑ x ∈ G', (if x ∈ K then 1 else 0) = K.card := by
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        congr 1
        ext z
        simp only [Finset.mem_filter, hKdef]
        tauto
      omega
    obtain ⟨r, hr⟩ := T.even_sum_card_adj S₀
    have hKpos : 0 < K.card := Finset.card_pos.mpr ⟨g₁, hg₁⟩
    have hK₁1 : K₁.card = 1 := by omega
    have hK₂1 : K₂.card = 1 := by omega
    obtain ⟨g₁', hg₁'⟩ := Finset.card_eq_one.mp hK₁1
    obtain ⟨g₂', hg₂'⟩ := Finset.card_eq_one.mp hK₂1
    have hg₁K : g₁' ∈ K₁ := by rw [hg₁']; simp
    have hg₂K : g₂' ∈ K₂ := by rw [hg₂']; simp
    have hg₁G : g₁' ∈ G' := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁K).1).1
    have hg₂G : g₂' ∈ G' := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₂K).1).1
    have hag₁ : T.conflict.Adj t₁ g₁' := (Finset.mem_filter.mp hg₁K).2.symm
    have hag₂ : T.conflict.Adj t₂ g₂' := (Finset.mem_filter.mp hg₂K).2.symm
    have hmI := hTcI m hm
    have hmg₁ : m ≠ g₁' := fun h ↦ hG'I _ hg₁G (h ▸ hmI)
    have hmg₂ : m ≠ g₂' := fun h ↦ hG'I _ hg₂G (h ▸ hmI)
    -- `C` is covered by `Yc`, `G'` and the triple
    have hclosed : ∀ x ∈ Yc ∪ G' ∪ Tc, ∀ y, T.conflict.Adj x y → y ∈ Yc ∪ G' ∪ Tc := by
      intro x hx y hxy
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · rcases hYnb x hx y hxy with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        · obtain ⟨a, b, hgap, ha, hb⟩ := hG'gap x hx
          rcases (T.adj_iff_of_two hgap.2.2.2.1 hgap.2.2.2.2.1 hgap.2.2.2.2.2).mp hxy with
            rfl | rfl
          · rcases ha with ha | ha
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
            · exact Finset.mem_union_right _ ha
          · rcases hb with hb | hb
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
            · exact Finset.mem_union_right _ hb
      · rcases (hTc x).mp hx with rfl | rfl | rfl
        · rcases (T.adj_iff_of_two hmg₁ ha1 hag₁).mp hxy with rfl | rfl
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hg₁G)
        · rcases hmnb y hxy with rfl | rfl
          · exact Finset.mem_union_right _ ht₁
          · exact Finset.mem_union_right _ ht₂
        · rcases (T.adj_iff_of_two hmg₂ ha2.symm hag₂).mp hxy with rfl | rfl
          · exact Finset.mem_union_right _ hm
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hg₂G)
    have hCS : C = Yc ∪ G' ∪ Tc :=
      T.comp_eq_of_closed (Finset.mem_union_left _ (Finset.mem_union_left _ hx₀Yc)) hclosed
        (fun z hz ↦ by
          rcases Finset.mem_union.mp hz with hz | hz
          · rcases Finset.mem_union.mp hz with hz | hz
            · exact (Finset.mem_filter.mp hz).2
            · exact hG'C z hz
          · exact (Finset.mem_filter.mp hz).2.2)
    refine hchain hCS.le ?_
    intro f hf
    rcases (hTc f).mp hf with rfl | rfl | rfl
    · rw [T.nbrs_eq_of_two hmg₁ ha1 hag₁, Finset.card_pair hmg₁]
    · rw [T.nbrs_eq_of_two h12 ha1.symm ha2, Finset.card_pair h12]
    · rw [T.nbrs_eq_of_two hmg₂ ha2.symm hag₂, Finset.card_pair hmg₂]

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
