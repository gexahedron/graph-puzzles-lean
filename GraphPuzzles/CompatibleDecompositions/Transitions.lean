module

public import GraphPuzzles.CompatibleDecompositions.CorAssembly

@[expose] public section

/-!
# Transition systems: the remarks of Section 1

The facts about transitions stated in the introduction of the paper:

* a partial `2`-transition system on a loopless Eulerian multigraph extends to a
  `2`-transition system, and every decomposition (or partition) compatible with the extension is
  compatible with the original system (`exists_full_extension`, `CompatibleWith.of_extends`);
* the transitions of a circuit decomposition form a `2`-transition system
  (`decompTransitions_isFull`);
* two circuit decompositions are mutually compatible if and only if each is compatible with the
  transitions of the other (`mutuallyCompatible_iff`);
* if the two edges of a transition form an edge cut, every circuit through one of them contains
  the other, and no circuit decomposition is compatible with the system
  (`not_compatible_of_edgeCut`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

namespace TransitionSystem

/-- A `2`-transition system: at every vertex `v` the transitions partition `E(v)` (they are
pairwise disjoint subsets of `E(v)` by definition, and every edge at `v` lies in one). -/
def IsFull (T : TransitionSystem G) : Prop :=
  ∀ v e, Incident G v e → ∃ t ∈ T.trans v, e ∈ t

/-- `T'` extends `T`: every transition of `T` is a transition of `T'`. -/
def Extends (T T' : TransitionSystem G) : Prop :=
  ∀ v, T.trans v ⊆ T'.trans v

end TransitionSystem

open TransitionSystem

/-- A decomposition compatible with an extension of `T` is compatible with `T`. -/
theorem CompatibleWith.of_extends {T T' : TransitionSystem G} (hTT' : T.Extends T')
    {S : G.OrdinaryCircuitDecomposition} (h : CompatibleWith S T') : CompatibleWith S T :=
  fun C hC v t ht ↦ h C hC v t (hTT' v ht)

/-- A partition compatible with an extension of `T` is compatible with `T`. -/
theorem IsCompatibleEvenColouring.of_extends {T T' : TransitionSystem G} (hTT' : T.Extends T')
    {c : E → Fin 4} (h : IsCompatibleEvenColouring G T' c) : IsCompatibleEvenColouring G T c :=
  ⟨h.1, fun v t ht ↦ h.2 v t (hTT' v ht)⟩

/-! ### Pairing an even set -/

/-- Every finite set of even size is partitioned into pairs. -/
theorem exists_pairing : ∀ (n : ℕ) (U : Finset E), U.card = 2 * n →
    ∃ P : Finset (Finset E), (∀ t ∈ P, t.card = 2 ∧ t ⊆ U) ∧
      (∀ t ∈ P, ∀ t' ∈ P, t ≠ t' → Disjoint t t') ∧ ∀ e ∈ U, ∃ t ∈ P, e ∈ t
  | 0, U, hU => by
    refine ⟨∅, by simp, by simp, fun e he ↦ ?_⟩
    have h0 : U = ∅ := card_eq_zero.mp (by simpa using hU)
    simp [h0] at he
  | n + 1, U, hU => by
    obtain ⟨a, ha⟩ : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hb⟩ : (U.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
    have hba : b ≠ a := ne_of_mem_erase hb
    have hbU : b ∈ U := mem_of_mem_erase hb
    set U' := (U.erase a).erase b with hU'
    have hU'card : U'.card = 2 * n := by
      rw [hU', card_erase_of_mem hb, card_erase_of_mem ha]; omega
    obtain ⟨P, hP1, hP2, hP3⟩ := exists_pairing n U' hU'card
    have hab : ({a, b} : Finset E) ∉ P := by
      intro h
      have := (hP1 _ h).2 (mem_insert_self a {b})
      simp [hU'] at this
    refine ⟨insert {a, b} P, ?_, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · refine ⟨card_pair hba.symm, ?_⟩
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ha
        · rw [mem_singleton.mp hx]; exact hbU
      · exact ⟨(hP1 t ht).1, (hP1 t ht).2.trans ((erase_subset _ _).trans (erase_subset _ _))⟩
    · have hdisj : ∀ t ∈ P, Disjoint ({a, b} : Finset E) t := by
        intro t ht
        rw [Finset.disjoint_left]
        intro x hx hxt
        have := (hP1 t ht).2 hxt
        rcases mem_insert.mp hx with rfl | hx
        · simp [hU'] at this
        · rw [mem_singleton.mp hx] at this; simp [hU'] at this
      intro t ht t' ht' hne
      rcases mem_insert.mp ht with rfl | ht <;> rcases mem_insert.mp ht' with rfl | ht'
      · exact absurd rfl hne
      · exact hdisj t' ht'
      · exact (hdisj t ht).symm
      · exact hP2 t ht t' ht' hne
    · intro e he
      by_cases hea : e = a
      · exact ⟨{a, b}, mem_insert_self _ _, by simp [hea]⟩
      by_cases heb : e = b
      · exact ⟨{a, b}, mem_insert_self _ _, by simp [heb]⟩
      obtain ⟨t, ht, het⟩ := hP3 e (by simp [hU', hea, heb, he])
      exact ⟨t, mem_insert_of_mem ht, het⟩

/-! ### Extension of a partial system -/

/-- The edges at `v` covered by the transitions of `T`. -/
theorem card_biUnion_trans (T : TransitionSystem G) (v : V) :
    ((T.trans v).biUnion id).card = 2 * (T.trans v).card := by
  rw [card_biUnion]
  · rw [sum_congr rfl fun t ht ↦ (T.card_eq_two v t ht : (id t).card = 2)]; simp [mul_comm]
  · intro t ht t' ht' hne
    exact T.disjoint v t ht t' ht' hne

/-- **Section 1.**  At every vertex of a loopless Eulerian multigraph a partial `2`-transition
system leaves an even number of edges unpaired; pairing these edges extends `T` to a
`2`-transition system. -/
theorem exists_full_extension (hloop : Loopless G) (hEul : Eulerian G) (T : TransitionSystem G) :
    ∃ T' : TransitionSystem G, T.Extends T' ∧ T'.IsFull := by
  classical
  set U : V → Finset E := fun v ↦ (univ.filter (Incident G v)) \ (T.trans v).biUnion id with hU
  have hsub : ∀ v, (T.trans v).biUnion id ⊆ univ.filter (Incident G v) := by
    intro v e he
    obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
    exact mem_filter.mpr ⟨mem_univ _, T.incident v t ht e het⟩
  have hcard : ∀ v, ∃ n, (U v).card = 2 * n := by
    intro v
    have hdeg : (univ.filter (Incident G v)).card = G.degree v := by
      rw [← degreeIn_eq_card_incident hloop, degree_eq_degreeIn_univ]
    obtain ⟨k, hk⟩ := hEul v
    refine ⟨k - (T.trans v).card, ?_⟩
    have h1 := card_sdiff_of_subset (hsub v)
    rw [hdeg, card_biUnion_trans] at h1
    have h2 : 2 * (T.trans v).card ≤ G.degree v := by
      rw [← card_biUnion_trans, ← hdeg]; exact card_le_card (hsub v)
    simp only [hU]; rw [h1]; omega
  choose n hn using hcard
  choose P hP1 hP2 hP3 using fun v ↦ exists_pairing (n v) (U v) (hn v)
  have hdisjTU : ∀ v, ∀ t ∈ T.trans v, ∀ t' ∈ P v, Disjoint t t' := by
    intro v t ht t' ht'
    rw [Finset.disjoint_left]
    intro x hxt hxt'
    have := (hP1 v t' ht').2 hxt'
    simp only [hU, mem_sdiff] at this
    exact this.2 (mem_biUnion.mpr ⟨t, ht, hxt⟩)
  refine ⟨⟨fun v ↦ T.trans v ∪ P v, ?_, ?_, ?_⟩, fun v ↦ subset_union_left, ?_⟩
  · intro v t ht
    rcases mem_union.mp ht with ht | ht
    · exact T.card_eq_two v t ht
    · exact (hP1 v t ht).1
  · intro v t ht e he
    rcases mem_union.mp ht with ht | ht
    · exact T.incident v t ht e he
    · have := (hP1 v t ht).2 he
      simp only [hU, mem_sdiff, mem_filter] at this
      exact this.1.2
  · intro v t ht t' ht' hne
    rcases mem_union.mp ht with ht | ht <;> rcases mem_union.mp ht' with ht' | ht'
    · exact T.disjoint v t ht t' ht' hne
    · exact hdisjTU v t ht t' ht'
    · exact (hdisjTU v t' ht' t ht).symm
    · exact hP2 v t ht t' ht' hne
  · intro v e he
    by_cases hc : e ∈ (T.trans v).biUnion id
    · obtain ⟨t, ht, het⟩ := mem_biUnion.mp hc
      exact ⟨t, mem_union_left _ ht, het⟩
    · obtain ⟨t, ht, het⟩ := hP3 v e (by simp [hU, he, hc])
      exact ⟨t, mem_union_right _ ht, het⟩

/-! ### The transitions of a circuit decomposition -/

theorem exists_circuit_mem (S : G.OrdinaryCircuitDecomposition) (e : E) :
    ∃ C ∈ S.circuits, e ∈ C.edges := by
  have h1 := S.coveredOnce e
  by_contra hcon
  push Not at hcon
  have : S.circuits.filter (fun D ↦ e ∈ D.edges) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun C hC ↦
      hcon C (List.mem_filter.mp hC).1 (by simpa using (List.mem_filter.mp hC).2)
  rw [this] at h1
  simp at h1

/-- **Section 1.**  The transitions of a circuit decomposition form a `2`-transition system. -/
theorem decompTransitions_isFull (hloop : Loopless G) (S : G.OrdinaryCircuitDecomposition) :
    (decompTransitions S).IsFull := by
  intro v e he
  obtain ⟨C, hC, heC⟩ := exists_circuit_mem S e
  obtain ⟨i, hi⟩ := he
  have hv : v ∈ G.edgeSupport C.edges := (G.mem_edgeSupport_iff).mpr ⟨e, heC, i, hi⟩
  refine ⟨C.edges.filter (Incident G v),
    (mem_decompTransitions S).mpr ⟨⟨C, hC, rfl⟩, circuit_card_incident hloop C hv⟩, ?_⟩
  exact mem_filter.mpr ⟨heC, i, hi⟩

/-- A transition of `S` contained in a circuit of `S'` is a transition of `S'`. -/
theorem mem_decompTransitions_of_subset (hloop : Loopless G)
    (S S' : G.OrdinaryCircuitDecomposition) {v : V} {t : Finset E}
    (ht : t ∈ (decompTransitions S).trans v) {C' : G.OrdinaryCircuit} (hC' : C' ∈ S'.circuits)
    (hsub : t ⊆ C'.edges) : t ∈ (decompTransitions S').trans v := by
  have htwo := (decompTransitions S).card_eq_two v t ht
  have hinc := (decompTransitions S).incident v t ht
  obtain ⟨e, he⟩ : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hinc e he
  have hv : v ∈ G.edgeSupport C'.edges := (G.mem_edgeSupport_iff).mpr ⟨e, hsub he, i, hi⟩
  have hfil : t ⊆ C'.edges.filter (Incident G v) :=
    fun x hx ↦ mem_filter.mpr ⟨hsub hx, hinc x hx⟩
  have heq : t = C'.edges.filter (Incident G v) :=
    eq_of_subset_of_card_le hfil (by rw [circuit_card_incident hloop C' hv, htwo])
  rw [heq]
  exact (mem_decompTransitions S').mpr ⟨⟨C', hC', rfl⟩, circuit_card_incident hloop C' hv⟩

/-- Having no transition in common is the same as being compatible with the transitions of
the first decomposition. -/
theorem mutuallyCompatible_iff_compatible (hloop : Loopless G)
    (S S' : G.OrdinaryCircuitDecomposition) :
    MutuallyCompatible S S' ↔ CompatibleWith S' (decompTransitions S) := by
  constructor
  · intro h C' hC' v t ht hsub
    exact Finset.disjoint_left.mp (h v) ht (mem_decompTransitions_of_subset hloop S S' ht hC' hsub)
  · exact fun h ↦ (mutuallyCompatible_of_compatible hloop S S' h).1

theorem mutuallyCompatible_comm (S S' : G.OrdinaryCircuitDecomposition) :
    MutuallyCompatible S S' ↔ MutuallyCompatible S' S :=
  ⟨fun h v ↦ (h v).symm, fun h v ↦ (h v).symm⟩

/-- **Section 1.**  Two circuit decompositions are mutually compatible (no transition in common)
if and only if each is compatible with the transitions of the other. -/
theorem mutuallyCompatible_iff (hloop : Loopless G) (S S' : G.OrdinaryCircuitDecomposition) :
    MutuallyCompatible S S' ↔
      CompatibleWith S' (decompTransitions S) ∧ CompatibleWith S (decompTransitions S') := by
  rw [← mutuallyCompatible_iff_compatible hloop, ← mutuallyCompatible_iff_compatible hloop,
    mutuallyCompatible_comm S' S, and_self]

/-! ### A transition that is an edge cut -/

/-- An even edge set meets every edge cut in an even number of edges. -/
theorem even_card_inter_edgeCut {F : Finset E} (hF : G.IsEvenEdgeSet F) (X : Finset V) :
    Even (F ∩ edgeCut G X).card := by
  classical
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h1 : ((F ∩ edgeCut G X).card : F₂) = ∑ e ∈ F, ∑ v ∈ X, G.edgeIncidence v e := by
    rw [Finset.inter_comm, edgeCut, Finset.filter_inter, Finset.univ_inter,
      Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro e _
    simp only [edgeIncidence, Finset.sum_add_distrib]
    by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1]
  rw [h1, Finset.sum_comm]
  exact Finset.sum_eq_zero fun v _ ↦ hF v

/-- **Section 1.**  If the two edges of a transition of `T` form an edge cut of `G`, then every
circuit through one of them contains the other, and no circuit decomposition is compatible with
`T`. -/
theorem not_compatible_of_edgeCut (T : TransitionSystem G) {v : V} {t : Finset E}
    (ht : t ∈ T.trans v) {X : Finset V} (hX : edgeCut G X = t) :
    (∀ C : G.OrdinaryCircuit, ∀ e ∈ t, e ∈ C.edges → t ⊆ C.edges) ∧
      ¬ ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T := by
  have key : ∀ C : G.OrdinaryCircuit, ∀ e ∈ t, e ∈ C.edges → t ⊆ C.edges := by
    intro C e he heC
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (T.card_eq_two v t ht)
    have hev := even_card_inter_edgeCut C.even X
    rw [hX] at hev
    intro x hx
    by_contra hxC
    have hsub : C.edges ∩ {a, b} = {e} := by
      ext y
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hyC, rfl | rfl⟩ <;>
        · by_contra hye
          apply hxC
          simp only [mem_insert, mem_singleton] at hx he
          rcases hx with rfl | rfl <;> rcases he with rfl | rfl <;> first
            | exact hyC | exact absurd rfl hye | exact heC
      · rintro rfl
        exact ⟨heC, by simpa using he⟩
    rw [hsub, card_singleton] at hev
    exact Nat.not_even_one hev
  refine ⟨key, ?_⟩
  rintro ⟨S, hS⟩
  obtain ⟨e, he⟩ : t.Nonempty := card_pos.mp (by rw [T.card_eq_two v t ht]; omega)
  obtain ⟨C, hC, heC⟩ := exists_circuit_mem S e
  exact hS C hC v t ht (key C e he heC)

end CompatibleDecompositions
end GraphPuzzles
