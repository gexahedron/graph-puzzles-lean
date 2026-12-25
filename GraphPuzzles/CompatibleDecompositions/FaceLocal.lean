module

public import GraphPuzzles.CompatibleDecompositions.Chains

@[expose] public section

/-!
# Allowed faces are local and hereditary

Definition 2.2 constrains each component of `Γ` separately (`isFace_iff_forall_at`): the rules
at a component only see the selected positions and palettes on it (`IsFaceAt.transfer`).
Hence faces on disjoint closed sets of positions combine (`IsFace.union_closed`), and every
subset of an allowed face is an allowed face (`IsFace.subset`; on an even cycle a proper subset
cannot be the excluded pattern `110110⋯`, since adding a position to it would create a run of
length at least four).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

namespace TransitionSystem

/-- A set of positions closed under adjacency in `Γ` (a union of components). -/
def IsClosed (S : Finset E) : Prop := ∀ x ∈ S, ∀ y, T.conflict.Adj x y → y ∈ S

variable {T}

theorem IsClosed.compl {S : Finset E} (hS : T.IsClosed S) : T.IsClosed Sᶜ := by
  intro x hx y hxy
  rw [Finset.mem_compl] at hx ⊢
  intro hy
  exact hx (hS y hy x hxy.symm)

theorem isClosed_comp (e : E) : T.IsClosed (T.comp e) := fun _ hx _ hxy ↦ T.mem_comp_of_adj hx hxy

theorem isClosed_univ : T.IsClosed (univ : Finset E) := fun _ _ _ _ ↦ mem_univ _

theorem IsClosed.union {S S' : Finset E} (hS : T.IsClosed S) (hS' : T.IsClosed S') :
    T.IsClosed (S ∪ S') := by
  intro x hx y hxy
  rcases mem_union.mp hx with h | h
  · exact mem_union_left _ (hS x h y hxy)
  · exact mem_union_right _ (hS' x h y hxy)

theorem IsClosed.comp_subset {S : Finset E} (hS : T.IsClosed S) {e : E} (he : e ∈ S) :
    T.comp e ⊆ S :=
  T.comp_subset_of_closed he hS

theorem run_mono {I J : Finset E} (hIJ : I ⊆ J) (i : E) : T.run I i ⊆ T.run J i := by
  intro j hj
  obtain ⟨hjI, hrel⟩ := (T.mem_run).mp hj
  refine (T.mem_run).mpr ⟨hIJ hjI, ?_⟩
  clear hj hjI
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail ⟨hIJ hstep.1, hIJ hstep.2.1, hstep.2.2⟩

/-- Runs inside a closed set only see the selected positions of that set. -/
theorem run_inter_closed {S : Finset E} (hS : T.IsClosed S) (I : Finset E) {i : E}
    (hi : i ∈ S) : T.run (I ∩ S) i = T.run I i := by
  refine Subset.antisymm (run_mono inter_subset_left i) ?_
  intro j hj
  obtain ⟨hjI, hrel⟩ := (T.mem_run).mp hj
  have key : ∀ k, T.RunRel I i k → k ∈ S ∧ T.RunRel (I ∩ S) i k := by
    intro k hk
    induction hk with
    | refl => exact ⟨hi, Relation.ReflTransGen.refl⟩
    | tail _ hstep ih =>
      obtain ⟨hbS, hb⟩ := ih
      have hcS : _ ∈ S := hS _ hbS _ hstep.2.2
      exact ⟨hcS, hb.tail ⟨mem_inter.mpr ⟨hstep.1, hbS⟩, mem_inter.mpr ⟨hstep.2.1, hcS⟩,
        hstep.2.2⟩⟩
  obtain ⟨hjS, hrel'⟩ := key j hrel
  exact (T.mem_run).mpr ⟨mem_inter.mpr ⟨hjI, hjS⟩, hrel'⟩

theorem run_eq_of_inter_eq {S : Finset E} (hS : T.IsClosed S) {I I' : Finset E}
    (h : I ∩ S = I' ∩ S) {i : E} (hi : i ∈ S) : T.run I i = T.run I' i := by
  rw [← run_inter_closed hS I hi, h, run_inter_closed hS I' hi]

variable (T)

/-- The rules of Definition 2.2 at the component of `e`. -/
structure IsFaceAt (I : Finset E) (p : E → Palette) (e : E) : Prop where
  compl : ∀ i ∈ I ∩ T.comp e, ∀ j ∈ I, T.conflict.Adj i j → p j = (p i).compl
  triangle : T.IsTriangleComponent (T.comp e) → (I ∩ T.comp e).card ≤ 1
  pathOrEven : (¬ T.IsCycleComp e ∨ Even (T.comp e).card) →
    ∀ i ∈ I ∩ T.comp e, (T.run I i).card ≤ 2
  noPattern : T.IsCycleComp e → Even (T.comp e).card → ¬ T.Pattern110 I (T.comp e)
  odd : T.IsCycleComp e → Odd (T.comp e).card → 5 ≤ (T.comp e).card →
    2 * (I ∩ T.comp e).card ≤ (T.comp e).card + 1 ∧
      (∀ i ∈ I ∩ T.comp e, (T.run I i).card ≤ 3) ∧
      ∀ i ∈ I ∩ T.comp e, ∀ j ∈ I ∩ T.comp e, (T.run I i).card = 3 → (T.run I j).card = 3 →
        T.run I i = T.run I j

variable {T}

theorem isFace_iff_forall_at {I : Finset E} {p : E → Palette} :
    T.IsFace I p ↔ ∀ e, T.IsFaceAt I p e := by
  constructor
  · intro h e
    exact ⟨fun i hi j hj hij ↦ h.compl i (mem_inter.mp hi).1 j hj hij, h.triangle e,
      h.pathOrEven e, h.noPattern e, h.odd e⟩
  · intro h
    exact ⟨fun i hi j hj hij ↦ (h i).compl i (mem_inter.mpr ⟨hi, T.mem_comp_self i⟩) j hj hij,
      fun e ↦ (h e).triangle, fun e ↦ (h e).pathOrEven, fun e ↦ (h e).noPattern,
      fun e ↦ (h e).odd⟩

/-- The rules at a component inside a closed set `S` only see the selected positions and the
palettes in `S`. -/
theorem IsFaceAt.transfer {S : Finset E} (hS : T.IsClosed S) {I I' : Finset E}
    {p p' : E → Palette} (hII' : I ∩ S = I' ∩ S) (hpp' : ∀ i ∈ I ∩ S, p i = p' i) {e : E}
    (he : e ∈ S) (h : T.IsFaceAt I p e) : T.IsFaceAt I' p' e := by
  have hCS : T.comp e ⊆ S := hS.comp_subset he
  have hint : I ∩ T.comp e = I' ∩ T.comp e := by
    ext x
    simp only [mem_inter]
    constructor
    · rintro ⟨hx, hxC⟩
      have : x ∈ I ∩ S := mem_inter.mpr ⟨hx, hCS hxC⟩
      rw [hII'] at this
      exact ⟨(mem_inter.mp this).1, hxC⟩
    · rintro ⟨hx, hxC⟩
      have : x ∈ I' ∩ S := mem_inter.mpr ⟨hx, hCS hxC⟩
      rw [← hII'] at this
      exact ⟨(mem_inter.mp this).1, hxC⟩
  have hrun : ∀ i ∈ T.comp e, T.run I' i = T.run I i := fun i hi ↦
    (run_eq_of_inter_eq hS hII' (hCS hi)).symm
  have hmem : ∀ x ∈ S, (x ∈ I' ↔ x ∈ I) := by
    intro x hx
    constructor
    · intro h'; have : x ∈ I' ∩ S := mem_inter.mpr ⟨h', hx⟩
      rw [← hII'] at this; exact (mem_inter.mp this).1
    · intro h'; have : x ∈ I ∩ S := mem_inter.mpr ⟨h', hx⟩
      rw [hII'] at this; exact (mem_inter.mp this).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have hiS : i ∈ S := hCS (mem_inter.mp hi).2
    have hjS : j ∈ S := hS i hiS j hij
    have hiI : i ∈ I := (hmem i hiS).mp (mem_inter.mp hi).1
    have hjI : j ∈ I := (hmem j hjS).mp hj
    rw [← hpp' j (mem_inter.mpr ⟨hjI, hjS⟩), ← hpp' i (mem_inter.mpr ⟨hiI, hiS⟩)]
    exact h.compl i (by rw [hint]; exact hi) j hjI hij
  · intro ht; rw [← hint]; exact h.triangle ht
  · intro hc i hi
    rw [hrun i (mem_inter.mp hi).2]
    exact h.pathOrEven hc i (by rw [hint]; exact hi)
  · intro hc hev hpat
    apply h.noPattern hc hev
    refine ⟨fun i hi ↦ ?_, fun g hg hgI x hgx ↦ ?_⟩
    · rw [← hrun i (mem_inter.mp hi).2]
      exact hpat.1 i (by rw [← hint]; exact hi)
    · have hgS : g ∈ S := hCS hg
      have hxS : x ∈ S := hS g hgS x hgx
      exact (hmem x hxS).mp (hpat.2 g hg (fun h' ↦ hgI ((hmem g hgS).mp h')) x hgx)
  · intro hc ho h5
    obtain ⟨h1, h2, h3⟩ := h.odd hc ho h5
    refine ⟨by rw [← hint]; exact h1, fun i hi ↦ ?_, fun i hi j hj hi3 hj3 ↦ ?_⟩
    · rw [hrun i (mem_inter.mp hi).2]; exact h2 i (by rw [hint]; exact hi)
    · rw [hrun i (mem_inter.mp hi).2] at hi3 ⊢
      rw [hrun j (mem_inter.mp hj).2] at hj3 ⊢
      exact h3 i (by rw [hint]; exact hi) j (by rw [hint]; exact hj) hi3 hj3

/-- The palettes off the selected positions do not matter. -/
theorem IsFace.congr {I : Finset E} {p q : E → Palette} (h : T.IsFace I p)
    (hpq : ∀ i ∈ I, p i = q i) : T.IsFace I q := by
  rw [isFace_iff_forall_at] at h ⊢
  intro e
  exact (h e).transfer isClosed_univ rfl (fun i hi ↦ hpq i (mem_inter.mp hi).1) (mem_univ e)

/-- Faces on two disjoint closed sets combine. -/
theorem IsFace.union_closed {S : Finset E} (hS : T.IsClosed S) {J K : Finset E}
    {p q : E → Palette} (hJ : T.IsFace J p) (hK : T.IsFace K q) (hJS : J ⊆ S)
    (hKS : Disjoint K S) :
    T.IsFace (J ∪ K) (fun i ↦ if i ∈ J then p i else q i) := by
  rw [isFace_iff_forall_at] at hJ hK ⊢
  intro e
  by_cases he : e ∈ S
  · refine (hJ e).transfer hS ?_ ?_ he
    · ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx, hxS⟩; exact ⟨Or.inl hx, hxS⟩
      · rintro ⟨hx | hx, hxS⟩
        · exact ⟨hx, hxS⟩
        · exact absurd hxS (Finset.disjoint_left.mp hKS hx)
    · intro i hi
      rw [ite_eq_left (mem_inter.mp hi).1]
  · have hSc : T.IsClosed Sᶜ := hS.compl
    refine (hK e).transfer hSc ?_ ?_ (Finset.mem_compl.mpr he)
    · ext x
      simp only [mem_inter, mem_union, Finset.mem_compl]
      constructor
      · rintro ⟨hx, hxS⟩; exact ⟨Or.inr hx, hxS⟩
      · rintro ⟨hx | hx, hxS⟩
        · exact absurd (hJS hx) hxS
        · exact ⟨hx, hxS⟩
    · intro i hi
      have hiS : i ∉ S := Finset.mem_compl.mp (mem_inter.mp hi).2
      rw [ite_eq_right (fun h' ↦ hiS (hJS h'))]

/-- Erasing a position keeps an allowed face. -/
theorem IsFace.erase {I : Finset E} {p : E → Palette} (h : T.IsFace I p) (x : E) :
    T.IsFace (I.erase x) p := by
  rw [isFace_iff_forall_at] at h ⊢
  intro e
  by_cases hxC : x ∈ T.comp e
  · have he := h e
    have hsub : I.erase x ⊆ I := erase_subset x I
    have hint : (I.erase x) ∩ T.comp e ⊆ I ∩ T.comp e := inter_subset_inter hsub subset_rfl
    refine ⟨fun i hi j hj hij ↦ he.compl i (hint hi) j (hsub hj) hij,
      fun ht ↦ (card_le_card hint).trans (he.triangle ht),
      fun hc i hi ↦ (card_le_card (run_mono hsub i)).trans (he.pathOrEven hc i (hint hi)),
      ?_, ?_⟩
    · intro hc hev hpat
      by_cases hxI : x ∈ I
      · -- `x` is unselected in `I.erase x`: its two neighbours are selected
        obtain ⟨a, b, hab, hnb⟩ := Finset.card_eq_two.mp (hc x hxC)
        have hxa : T.conflict.Adj x a := (T.mem_nbrs).mp (by rw [hnb]; simp)
        have hxb : T.conflict.Adj x b := (T.mem_nbrs).mp (by rw [hnb]; simp)
        have hnotx : x ∉ I.erase x := notMem_erase x I
        have haI : a ∈ I.erase x := hpat.2 x hxC hnotx a hxa
        have hbI : b ∈ I.erase x := hpat.2 x hxC hnotx b hxb
        have haC : a ∈ T.comp e := T.mem_comp_of_adj hxC hxa
        have h2 := hpat.1 a (mem_inter.mpr ⟨haI, haC⟩)
        obtain ⟨a', ha'a, haa', hrun⟩ := T.dimer_structure haI h2
        have ha'I : a' ∈ I.erase x := T.run_subset _ a (by rw [hrun]; simp)
        -- the run of `a` in `I` contains `a', a, x, b`
        have hR : ({a', a, x, b} : Finset E) ⊆ T.run I a := by
          have haR : a ∈ T.run I a := T.mem_run_self (hsub haI)
          have hxR : x ∈ T.run I a := T.mem_run_of_adj haR hxI hxa.symm
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact T.mem_run_of_adj haR (hsub ha'I) haa'
          · exact haR
          · exact hxR
          · exact T.mem_run_of_adj hxR (hsub hbI) hxb
        have ha'x : a' ≠ x := fun h' ↦ hnotx (h' ▸ ha'I)
        have hax : a ≠ x := hxa.ne.symm
        have hbx : b ≠ x := hxb.ne.symm
        have ha'b : a' ≠ b := by
          rintro rfl
          have htri := T.comp_eq_triangle hxa hxb haa'
          have : T.comp e = T.comp x := (T.comp_eq_of_mem hxC).symm
          rw [this, htri, card_insert_of_notMem (by simp [hax.symm, hbx.symm]),
            card_pair hab] at hev
          exact (Nat.not_even_iff_odd.mpr (by decide : Odd 3)) hev
        have hcard : ({a', a, x, b} : Finset E).card = 4 := by
          rw [card_insert_of_notMem (by simp [ha'a, ha'x, ha'b]),
            card_insert_of_notMem (by simp [hax, hab]), card_pair hbx.symm]
        have := (card_le_card hR).trans
          (he.pathOrEven (Or.inr hev) a (mem_inter.mpr ⟨hsub haI, haC⟩))
        omega
      · rw [erase_eq_of_notMem hxI] at hpat
        exact he.noPattern hc hev hpat
    · intro hc ho h5
      obtain ⟨h1, h2, h3⟩ := he.odd hc ho h5
      refine ⟨(Nat.mul_le_mul_left 2 (card_le_card hint)).trans h1,
        fun i hi ↦ (card_le_card (run_mono hsub i)).trans (h2 i (hint hi)),
        fun i hi j hj hi3 hj3 ↦ ?_⟩
      have ei : T.run (I.erase x) i = T.run I i :=
        eq_of_subset_of_card_le (run_mono hsub i) (by rw [hi3]; exact h2 i (hint hi))
      have ej : T.run (I.erase x) j = T.run I j :=
        eq_of_subset_of_card_le (run_mono hsub j) (by rw [hj3]; exact h2 j (hint hj))
      rw [ei, ej]
      rw [ei] at hi3; rw [ej] at hj3
      exact h3 i (hint hi) j (hint hj) hi3 hj3
  · refine (h e).transfer (isClosed_comp e) ?_ (fun i _ ↦ rfl) (T.mem_comp_self e)
    ext z
    simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨hz, hzC⟩; exact ⟨⟨fun h' ↦ hxC (h' ▸ hzC), hz⟩, hzC⟩
    · rintro ⟨⟨-, hz⟩, hzC⟩; exact ⟨hz, hzC⟩

/-- **Every subset of an allowed face is an allowed face.** -/
theorem IsFace.subset {I J : Finset E} {p : E → Palette} (h : T.IsFace I p) (hJ : J ⊆ I) :
    T.IsFace J p := by
  have key : ∀ D : Finset E, T.IsFace (I \ D) p := by
    intro D
    induction D using Finset.induction_on with
    | empty => simpa using h
    | insert a D _ ih =>
      have : I \ insert a D = (I \ D).erase a := by
        ext z; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [this]; exact ih.erase a
  have : J = I \ (I \ J) := by
    ext z; simp only [mem_sdiff]; constructor
    · intro hz; exact ⟨hJ hz, fun h' ↦ h'.2 hz⟩
    · rintro ⟨hz, hz'⟩; by_contra hzJ; exact hz' ⟨hz, hzJ⟩
  rw [this]; exact key _

/-- The empty face. -/
theorem isFace_empty (p : E → Palette) : T.IsFace ∅ p := by
  refine ⟨fun i hi ↦ absurd hi (notMem_empty i), fun e _ ↦ by simp,
    fun e _ i hi ↦ by simp at hi, fun e hc _ hpat ↦ ?_, fun e _ _ _ ↦ ⟨by simp, by simp, by simp⟩⟩
  obtain ⟨a, b, -, hnb⟩ := Finset.card_eq_two.mp (hc e (T.mem_comp_self e))
  have hea : T.conflict.Adj e a := (T.mem_nbrs).mp (by rw [hnb]; simp)
  exact notMem_empty a (hpat.2 e (T.mem_comp_self e) (notMem_empty e) a hea)

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
