module

public import GraphPuzzles.CompatibleDecompositions.Faces

@[expose] public section

/-!
# Components and runs of the conflict graph

Elementary facts about components of `Γ`, runs of a set of selected positions, dimers and
triples, used in the proof of Lemma 2.3.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

namespace TransitionSystem

/-! ### Components -/

theorem mem_comp {e f : E} : f ∈ T.comp e ↔ Relation.ReflTransGen T.conflict.Adj e f := by
  classical
  simp [comp]

theorem mem_comp_self (e : E) : e ∈ T.comp e := (T.mem_comp).mpr Relation.ReflTransGen.refl

theorem mem_comp_of_adj {e f g : E} (hf : f ∈ T.comp e) (h : T.conflict.Adj f g) :
    g ∈ T.comp e :=
  (T.mem_comp).mpr (((T.mem_comp).mp hf).tail h)

theorem nbrs_subset_comp {e f : E} (hf : f ∈ T.comp e) : T.nbrs f ⊆ T.comp e := by
  intro g hg
  exact T.mem_comp_of_adj hf ((T.mem_nbrs).mp hg)

theorem comp_symm {e f : E} (hf : f ∈ T.comp e) : e ∈ T.comp f := by
  have h := (T.mem_comp).mp hf
  clear hf
  refine (T.mem_comp).mpr ?_
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

theorem comp_eq_of_mem {e f : E} (hf : f ∈ T.comp e) : T.comp f = T.comp e := by
  ext g
  simp only [mem_comp]
  constructor
  · intro h; exact ((T.mem_comp).mp hf).trans h
  · intro h; exact ((T.mem_comp).mp (T.comp_symm hf)).trans h

/-- A set closed under adjacency contains the component of each of its elements. -/
theorem comp_subset_of_closed {S : Finset E} {e : E} (he : e ∈ S)
    (hS : ∀ x ∈ S, ∀ y, T.conflict.Adj x y → y ∈ S) : T.comp e ⊆ S := by
  intro f hf
  have h := (T.mem_comp).mp hf
  clear hf
  induction h with
  | refl => exact he
  | tail _ hstep ih => exact hS _ ih _ hstep

/-- A position all of whose neighbours lie in a set of size at most two that contains two of
its neighbours has exactly those neighbours. -/
theorem nbrs_eq_of_two {x a b : E} (hab : a ≠ b) (ha : T.conflict.Adj x a)
    (hb : T.conflict.Adj x b) : T.nbrs x = {a, b} := by
  have hsub : ({a, b} : Finset E) ⊆ T.nbrs x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> exact (T.mem_nbrs).mpr (by assumption)
  exact (Finset.eq_of_subset_of_card_le hsub
    ((T.card_nbrs_le_two x).trans (Finset.card_pair hab).ge)).symm

theorem adj_iff_of_two {x a b : E} (hab : a ≠ b) (ha : T.conflict.Adj x a)
    (hb : T.conflict.Adj x b) {y : E} : T.conflict.Adj x y ↔ y = a ∨ y = b := by
  rw [← T.mem_nbrs, T.nbrs_eq_of_two hab ha hb]
  simp

/-- An explicitly given finite set closed under adjacency, all of whose elements are reachable
from `e`, is the component of `e`. -/
theorem comp_eq_of_closed {S : Finset E} {e : E} (he : e ∈ S)
    (hS : ∀ x ∈ S, ∀ y, T.conflict.Adj x y → y ∈ S) (hreach : ∀ x ∈ S, x ∈ T.comp e) :
    T.comp e = S :=
  Finset.Subset.antisymm (T.comp_subset_of_closed he hS) hreach

/-- A cycle component of three positions is a triangle component. -/
theorem isTriangleComponent_of_cycle {e : E} (hcyc : T.IsCycleComp e)
    (h3 : (T.comp e).card = 3) : T.IsTriangleComponent (T.comp e) := by
  refine ⟨h3, ?_, fun x hx y hxy ↦ T.mem_comp_of_adj hx hxy⟩
  intro x hx y hy hxy
  -- the two neighbours of `x` lie in `comp e \ {x}`, which has two elements
  have hsub : T.nbrs x ⊆ (T.comp e).erase x := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, T.nbrs_subset_comp hx hz⟩
    rintro rfl
    exact T.conflict.loopless.irrefl _ ((T.mem_nbrs).mp hz)
  have hc : (T.comp e).erase x = T.nbrs x := by
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_erase_of_mem hx, h3, hcyc x hx]
  have : y ∈ T.nbrs x := by rw [← hc]; exact Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  exact (T.mem_nbrs).mp this

/-! ### Runs -/

theorem mem_run {I : Finset E} {i j : E} : j ∈ T.run I i ↔ j ∈ I ∧ T.RunRel I i j := by
  classical
  simp [run]

theorem mem_run_self {I : Finset E} {i : E} (hi : i ∈ I) : i ∈ T.run I i :=
  (T.mem_run).mpr ⟨hi, Relation.ReflTransGen.refl⟩

theorem run_subset (I : Finset E) (i : E) : T.run I i ⊆ I := fun _ h ↦ ((T.mem_run).mp h).1

theorem mem_run_of_adj {I : Finset E} {i x y : E} (hx : x ∈ T.run I i) (hy : y ∈ I)
    (hxy : T.conflict.Adj x y) : y ∈ T.run I i := by
  obtain ⟨hxI, hrel⟩ := (T.mem_run).mp hx
  exact (T.mem_run).mpr ⟨hy, hrel.tail ⟨hxI, hy, hxy⟩⟩

theorem runRel_symm {I : Finset E} {i j : E} (h : T.RunRel I i j) : T.RunRel I j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

theorem run_eq_of_mem {I : Finset E} {i j : E} (hj : j ∈ T.run I i) : T.run I j = T.run I i := by
  obtain ⟨_, hrel⟩ := (T.mem_run).mp hj
  ext k
  simp only [mem_run]
  constructor
  · rintro ⟨hk, h⟩; exact ⟨hk, hrel.trans h⟩
  · rintro ⟨hk, h⟩; exact ⟨hk, (T.runRel_symm hrel).trans h⟩

/-- A set closed under adjacency inside `I` contains the runs of its elements. -/
theorem run_subset_of_closed {I S : Finset E} {i : E} (hi : i ∈ S)
    (hS : ∀ x ∈ S, ∀ y ∈ I, T.conflict.Adj x y → y ∈ S) : T.run I i ⊆ S := by
  intro j hj
  obtain ⟨hjI, hrel⟩ := (T.mem_run).mp hj
  clear hj hjI
  induction hrel with
  | refl => exact hi
  | tail _ hstep ih => exact hS _ ih _ hstep.2.1 hstep.2.2

theorem run_subset_comp (I : Finset E) (i : E) : T.run I i ⊆ T.comp i := by
  intro j hj
  obtain ⟨hjI, hrel⟩ := (T.mem_run).mp hj
  clear hj hjI
  refine (T.mem_comp).mpr ?_
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail hstep.2.2

/-- A position of a run of size at least two has a selected neighbour in the run. -/
theorem exists_adj_of_two_le {I : Finset E} {i x : E} (hx : x ∈ T.run I i)
    (h2 : 2 ≤ (T.run I i).card) : ∃ y ∈ T.run I i, T.conflict.Adj x y := by
  by_contra hcon
  push Not at hcon
  have hxI : x ∈ I := T.run_subset I i hx
  have hsub : T.run I x ⊆ {x} := by
    apply T.run_subset_of_closed (Finset.mem_singleton_self x)
    intro z hz y hy hzy
    rw [Finset.mem_singleton] at hz
    subst hz
    exact (hcon y (T.mem_run_of_adj hx hy hzy) hzy).elim
  rw [T.run_eq_of_mem hx] at hsub
  have := Finset.card_le_card hsub
  simp at this
  omega

/-- The structure of a dimer. -/
theorem dimer_structure {I : Finset E} {i : E} (hi : i ∈ I) (h2 : (T.run I i).card = 2) :
    ∃ j, j ≠ i ∧ T.conflict.Adj i j ∧ T.run I i = {i, j} := by
  obtain ⟨j, hj, hij⟩ := T.exists_adj_of_two_le (T.mem_run_self hi) h2.ge
  have hne : j ≠ i := fun h ↦ T.conflict.loopless.irrefl i (h ▸ hij)
  refine ⟨j, hne, hij, ?_⟩
  have hsub : ({i, j} : Finset E) ⊆ T.run I i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact T.mem_run_self hi
    · exact hj
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair (Ne.symm hne)])).symm

/-- In a face, runs have length at most three. -/
theorem IsFace.run_card_le_three {I : Finset E} {p : E → Palette} (hF : T.IsFace I p)
    {i : E} (hi : i ∈ I) : (T.run I i).card ≤ 3 := by
  by_cases htri : T.IsTriangleComponent (T.comp i)
  · have h1 := hF.triangle i htri
    have hsub : T.run I i ⊆ I ∩ T.comp i :=
      fun j hj ↦ Finset.mem_inter.mpr ⟨T.run_subset I i hj, T.run_subset_comp I i hj⟩
    have := Finset.card_le_card hsub
    omega
  by_cases hpe : ¬ T.IsCycleComp i ∨ Even (T.comp i).card
  · have := hF.pathOrEven i hpe i (Finset.mem_inter.mpr ⟨hi, T.mem_comp_self i⟩)
    omega
  · push Not at hpe
    obtain ⟨hcyc, hodd⟩ := hpe
    have h3 : 3 ≤ (T.comp i).card := by
      obtain ⟨a, b, hab, hnb⟩ := Finset.card_eq_two.mp (hcyc i (T.mem_comp_self i))
      have ha : a ∈ T.comp i := T.nbrs_subset_comp (T.mem_comp_self i) (by rw [hnb]; simp)
      have hb : b ∈ T.comp i := T.nbrs_subset_comp (T.mem_comp_self i) (by rw [hnb]; simp)
      have hai : a ≠ i := by
        rintro rfl
        exact T.conflict.loopless.irrefl _ ((T.mem_nbrs).mp (by rw [hnb]; simp))
      have hbi : b ≠ i := by
        rintro rfl
        exact T.conflict.loopless.irrefl _ ((T.mem_nbrs).mp (by rw [hnb]; simp))
      have hsub : ({a, b, i} : Finset E) ⊆ T.comp i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact T.mem_comp_self _
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hab, hai]),
        Finset.card_pair hbi] at this
      exact this
    by_cases h3' : (T.comp i).card = 3
    · exact (htri (T.isTriangleComponent_of_cycle hcyc h3')).elim
    · exact (hF.odd i hcyc hodd (by
        obtain ⟨k, hk⟩ := hodd
        omega)).2.1 i (Finset.mem_inter.mpr ⟨hi, T.mem_comp_self i⟩)

/-- The structure of a triple in a face: a path `t₁ – m – t₂`. -/
theorem IsFace.triple_structure {I : Finset E} {p : E → Palette} (hF : T.IsFace I p)
    {i : E} (hi : i ∈ I) (h3 : (T.run I i).card = 3) :
    ∃ t₁ m t₂, T.run I i = {t₁, m, t₂} ∧ t₁ ≠ m ∧ m ≠ t₂ ∧ t₁ ≠ t₂ ∧
      T.conflict.Adj t₁ m ∧ T.conflict.Adj m t₂ ∧ ¬ T.conflict.Adj t₁ t₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, hR⟩ := Finset.card_eq_three.mp h3
  have hmem : ∀ x, x ∈ T.run I i ↔ x = a ∨ x = b ∨ x = c := by
    intro x; rw [hR]; simp
  have hnb : ∀ x ∈ T.run I i, ∃ y ∈ T.run I i, T.conflict.Adj x y :=
    fun x hx ↦ T.exists_adj_of_two_le hx (by omega)
  have haR : a ∈ T.run I i := (hmem a).mpr (Or.inl rfl)
  have hbR : b ∈ T.run I i := (hmem b).mpr (Or.inr (Or.inl rfl))
  have hcR : c ∈ T.run I i := (hmem c).mpr (Or.inr (Or.inr rfl))
  -- not a triangle
  have hnotri : ¬ (T.conflict.Adj a b ∧ T.conflict.Adj a c ∧ T.conflict.Adj b c) := by
    rintro ⟨h1, h2, h3'⟩
    have hclosed : ∀ x ∈ T.run I i, ∀ y, T.conflict.Adj x y → y ∈ T.run I i := by
      intro x hx y hxy
      rcases (hmem x).mp hx with rfl | rfl | rfl
      · rcases (T.adj_iff_of_two hbc h1 h2).mp hxy with rfl | rfl <;> assumption
      · rcases (T.adj_iff_of_two hac h1.symm h3').mp hxy with rfl | rfl <;> assumption
      · rcases (T.adj_iff_of_two hab h2.symm h3'.symm).mp hxy with rfl | rfl <;> assumption
    have hcomp : T.comp i = T.run I i := T.comp_eq_of_closed (T.mem_run_self hi) hclosed
      (fun x hx ↦ T.run_subset_comp I i hx)
    have htri : T.IsTriangleComponent (T.comp i) := by
      rw [hcomp]
      refine ⟨h3, ?_, hclosed⟩
      intro x hx y hy hxy
      rcases (hmem x).mp hx with rfl | rfl | rfl <;> rcases (hmem y).mp hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | assumption | exact (by assumption : T.conflict.Adj _ _).symm
    have h1' := hF.triangle i htri
    have hsub : T.run I i ⊆ I ∩ T.comp i :=
      fun j hj ↦ Finset.mem_inter.mpr ⟨T.run_subset I i hj, T.run_subset_comp I i hj⟩
    have := Finset.card_le_card hsub
    omega
  -- each element has a neighbour among the other two
  have na : T.conflict.Adj a b ∨ T.conflict.Adj a c := by
    obtain ⟨y, hy, hay⟩ := hnb a haR
    rcases (hmem y).mp hy with rfl | rfl | rfl
    · exact (T.conflict.loopless.irrefl _ hay).elim
    · exact Or.inl hay
    · exact Or.inr hay
  have nb : T.conflict.Adj a b ∨ T.conflict.Adj b c := by
    obtain ⟨y, hy, hby⟩ := hnb b hbR
    rcases (hmem y).mp hy with rfl | rfl | rfl
    · exact Or.inl hby.symm
    · exact (T.conflict.loopless.irrefl _ hby).elim
    · exact Or.inr hby
  have nc : T.conflict.Adj a c ∨ T.conflict.Adj b c := by
    obtain ⟨y, hy, hcy⟩ := hnb c hcR
    rcases (hmem y).mp hy with rfl | rfl | rfl
    · exact Or.inl hcy.symm
    · exact Or.inr hcy.symm
    · exact (T.conflict.loopless.irrefl _ hcy).elim
  by_cases h1 : T.conflict.Adj a b <;> by_cases h2 : T.conflict.Adj a c <;>
    by_cases h3' : T.conflict.Adj b c
  · exact (hnotri ⟨h1, h2, h3'⟩).elim
  · -- path b – a – c
    refine ⟨b, a, c, by rw [hR]; ext x; simp; tauto, Ne.symm hab, hac, hbc, h1.symm, h2, h3'⟩
  · -- path a – b – c
    exact ⟨a, b, c, hR, hab, hbc, hac, h1, h3', h2⟩
  · tauto
  · -- path a – c – b
    refine ⟨a, c, b, by rw [hR]; ext x; simp; tauto, hac, Ne.symm hbc, hab, h2, h3'.symm, h1⟩
  · tauto
  · tauto
  · tauto

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
