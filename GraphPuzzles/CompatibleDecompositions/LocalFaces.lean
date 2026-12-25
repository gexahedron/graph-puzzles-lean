module

public import GraphPuzzles.CompatibleDecompositions.GlobalCx
public import GraphPuzzles.CompatibleDecompositions.CompList
public import GraphPuzzles.CompatibleDecompositions.EvenCycles
public import GraphPuzzles.CompatibleDecompositions.TriLocal

@[expose] public section

/-!
# The local chain spaces of the components of `Γ`

For a component `C` of `Γ`, `faceSp F C` is the local chain space `𝒞_C` of Section 3.  We
identify it with the local models of Sections 3–4:

* a triangle component: `triSp C` (at most one selected position, `faceSp_eq_triSp`);
* a path, listed by `L`: `pathCx L` (`faceSp_eq_pathCx`);
* an even cycle: `evenSp Γ.Adj C` (`faceSp_eq_evenSp`).

On paths and even cycles, "runs of length at most two" (rule (iii)) is the condition `run2` of
the local configurations (`runs_le_two_iff`), and the excluded pattern `110110⋯` is `Pat110`
(`pattern110_iff`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {T : TransitionSystem G}

namespace TransitionSystem

/-! ### Faces inside one component -/

theorem IsFaceAt.of_comp_eq {I : Finset E} {p : E → Palette} {e e' : E} (h : T.IsFaceAt I p e)
    (he : T.comp e = T.comp e') : T.IsFaceAt I p e' := by
  have hc : T.IsCycleComp e ↔ T.IsCycleComp e' := by unfold IsCycleComp; rw [he]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by rw [← he]; exact h1, by rw [← he]; exact h2, by rw [← hc, ← he]; exact h3,
    by rw [← hc, ← he]; exact h4, by rw [← hc, ← he]; exact h5⟩

/-- A face with selected positions in one component only has to satisfy the rules there. -/
theorem isFace_iff_at {I : Finset E} {p : E → Palette} {e : E} (hI : I ⊆ T.comp e) :
    T.IsFace I p ↔ T.IsFaceAt I p e := by
  refine ⟨fun h ↦ (isFace_iff_forall_at.mp h) e, fun h ↦ isFace_iff_forall_at.mpr fun e' ↦ ?_⟩
  by_cases he' : e' ∈ T.comp e
  · exact h.of_comp_eq (T.comp_eq_of_mem he').symm
  · have hdisj : I ∩ T.comp e' = ∅ := by
      ext x
      simp only [mem_inter, notMem_empty, iff_false, not_and]
      intro hx hx'
      apply he'
      have h1 : T.comp x = T.comp e := T.comp_eq_of_mem (hI hx)
      have h2 : T.comp x = T.comp e' := T.comp_eq_of_mem hx'
      rw [← h1, h2]; exact T.mem_comp_self e'
    refine ((isFace_iff_forall_at.mp (isFace_empty p)) e').transfer (isClosed_comp e')
      (by rw [hdisj, empty_inter]) (fun i hi ↦ absurd hi (by simp)) (T.mem_comp_self e')

/-! ### Runs of length at most two -/

/-- A run with at least three positions contains a path `a — b — c` with `a ≠ c`. -/
theorem exists_path2_of_three_le {I : Finset E} {i : E} (hi : i ∈ I)
    (h3 : 3 ≤ (T.run I i).card) :
    ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, T.conflict.Adj a b ∧ T.conflict.Adj b c ∧ a ≠ c := by
  obtain ⟨j, hjR, hij⟩ := T.exists_adj_of_two_le (T.mem_run_self hi) (by omega)
  have hjI : j ∈ I := T.run_subset I i hjR
  obtain ⟨k, hkR, hki, hkj⟩ : ∃ k ∈ T.run I i, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push Not at hcon
    have hsub : T.run I i ⊆ {i, j} := by
      intro z hz
      by_cases hzi : z = i
      · rw [hzi]; exact mem_insert_self _ _
      · rw [hcon z hz hzi]; exact mem_insert_of_mem (mem_singleton_self _)
    have := (card_le_card hsub).trans (card_le_two)
    omega
  have key : ∀ z, T.RunRel I i z → z = i ∨ z = j ∨
      ∃ w ∈ I, w ≠ i ∧ w ≠ j ∧ (T.conflict.Adj i w ∨ T.conflict.Adj j w) := by
    intro z hz
    induction hz with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rename_i b c _
      obtain ⟨hbI, hcI, hbc⟩ := hstep
      rcases ih with hb | hb | hw
      · rw [hb] at hbc
        by_cases hci : c = i
        · exact Or.inl hci
        · by_cases hcj : c = j
          · exact Or.inr (Or.inl hcj)
          · exact Or.inr (Or.inr ⟨c, hcI, hci, hcj, Or.inl hbc⟩)
      · rw [hb] at hbc
        by_cases hci : c = i
        · exact Or.inl hci
        · by_cases hcj : c = j
          · exact Or.inr (Or.inl hcj)
          · exact Or.inr (Or.inr ⟨c, hcI, hci, hcj, Or.inr hbc⟩)
      · exact Or.inr (Or.inr hw)
  rcases key k ((T.mem_run).mp hkR).2 with h | h | ⟨w, hwI, hwi, hwj, hw | hw⟩
  · exact absurd h hki
  · exact absurd h hkj
  · exact ⟨w, hwI, i, hi, j, hjI, hw.symm, hij, hwj⟩
  · exact ⟨i, hi, j, hjI, w, hwI, hij, hw, hwi.symm⟩

/-- Rule (iii) is the condition `run2` of the local configurations. -/
theorem runs_le_two_iff {I C : Finset E} (hI : I ⊆ C) :
    (∀ i ∈ I ∩ C, (T.run I i).card ≤ 2) ↔
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, T.conflict.Adj a b → T.conflict.Adj b c → a = c := by
  constructor
  · intro h a ha b hb c hc hab hbc
    by_contra hac
    have hsub : ({a, b, c} : Finset E) ⊆ T.run I b := by
      have hbR := T.mem_run_self hb
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact T.mem_run_of_adj hbR ha hab.symm
      · exact hbR
      · exact T.mem_run_of_adj hbR hc hbc
    have hcard : ({a, b, c} : Finset E).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab.ne, hac]), card_pair hbc.ne]
    have := (card_le_card hsub).trans (h b (mem_inter.mpr ⟨hb, hI hb⟩))
    omega
  · intro h i hi
    by_contra h3
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ :=
      exists_path2_of_three_le (T := T) (mem_inter.mp hi).1 (by omega)
    exact hac (h a ha b hb c hc hab hbc)

/-- With runs of length at most two, the excluded pattern is `Pat110`. -/
theorem pattern110_iff {I : Finset E} {e : E} (hI : I ⊆ T.comp e)
    (h2 : ∀ i ∈ I ∩ T.comp e, (T.run I i).card ≤ 2) :
    T.Pattern110 I (T.comp e) ↔ Pat110 T.conflict.Adj (T.comp e) I := by
  constructor
  · rintro ⟨h1, h1'⟩
    refine ⟨fun i hi ↦ ?_, fun g hg hgI h _ hgh ↦ h1' g hg hgI h hgh⟩
    obtain ⟨j, -, hij, hR⟩ := T.dimer_structure hi (h1 i (mem_inter.mpr ⟨hi, hI hi⟩))
    have hjR : j ∈ T.run I i := by rw [hR]; simp
    exact ⟨j, T.run_subset I i hjR, hij⟩
  · rintro ⟨h1, h1'⟩
    refine ⟨fun i hi ↦ ?_, fun g hg hgI h hgh ↦ h1' g hg hgI h (T.mem_comp_of_adj hg hgh) hgh⟩
    obtain ⟨j, hj, hij⟩ := h1 i (mem_inter.mp hi).1
    have hjR : j ∈ T.run I i := T.mem_run_of_adj (T.mem_run_self (mem_inter.mp hi).1) hj hij
    have hge : 2 ≤ (T.run I i).card := by
      have hsub : ({i, j} : Finset E) ⊆ T.run I i := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact T.mem_run_self (mem_inter.mp hi).1
        · exact hjR
      have := card_le_card hsub
      rwa [card_pair hij.ne] at this
    exact le_antisymm (h2 i hi) hge

/-! ### Triangle components are cycles -/

theorem IsTriangleComponent.isCycleComp {e : E} (ht : T.IsTriangleComponent (T.comp e)) :
    T.IsCycleComp e := by
  intro x hx
  have : T.nbrs x = (T.comp e).erase x := by
    ext y
    simp only [T.mem_nbrs, mem_erase]
    constructor
    · intro hxy; exact ⟨hxy.ne.symm, ht.2.2 x hx y hxy⟩
    · rintro ⟨hyx, hy⟩; exact ht.2.1 x hx y hy hyx.symm
  rw [this, card_erase_of_mem hx, ht.1]

/-! ### The three identifications -/

variable (F : Type*) [Field F]

/-- On a triangle component, `𝒞_C` is spanned by the faces with at most one position. -/
theorem faceSp_eq_triSp {e : E} (ht : T.IsTriangleComponent (T.comp e)) :
    T.faceSp F (T.comp e) = triSp (T.comp e) := by
  have key : ∀ I p, I ⊆ T.comp e → (T.IsFace I p ↔ I.card ≤ 1) := by
    intro I p hI
    rw [isFace_iff_at hI]
    have hIC : I ∩ T.comp e = I := inter_eq_left.mpr hI
    constructor
    · intro h; have := h.triangle ht; rwa [hIC] at this
    · intro h1
      refine ⟨fun i hi j hj hij ↦ ?_, fun _ ↦ by rw [hIC]; exact h1, fun _ i hi ↦ ?_,
        fun _ hev ↦ ?_, fun _ _ h5 ↦ ?_⟩
      · exfalso
        have hsub : ({i, j} : Finset E) ⊆ I := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (mem_inter.mp hi).1
          · exact hj
        have := (card_le_card hsub).trans h1
        rw [card_pair hij.ne] at this
        omega
      · exact (card_le_card (T.run_subset I i)).trans (h1.trans (by norm_num))
      · rw [ht.1] at hev; exact absurd hev (by decide)
      · rw [ht.1] at h5; omega
  apply le_antisymm
  · rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨hI, hF⟩, rfl⟩
    exact subset_span ⟨I, p, hI, (key I p hI).mp hF, rfl⟩
  · rw [triSp, span_le]
    rintro _ ⟨I, p, hI, h1, rfl⟩
    exact wedge_mem_faceSp hI ((key I p hI).mpr h1)

/-- On a path component, the faces are the local configurations. -/
theorem isFace_iff_cfgOK_of_path {e : E} (hpath : ¬ T.IsCycleComp e) {I : Finset E}
    {p : E → Palette} (hI : I ⊆ T.comp e) :
    T.IsFace I p ↔ CfgOK T.conflict.Adj (T.comp e) I p := by
  rw [isFace_iff_at hI]
  have hIC : I ∩ T.comp e = I := inter_eq_left.mpr hI
  constructor
  · intro h
    exact ⟨hI, fun i hi j hj hij ↦ h.compl i (by rw [hIC]; exact hi) j hj hij,
      (runs_le_two_iff hI).mp (h.pathOrEven (Or.inl hpath))⟩
  · intro h
    exact ⟨fun i hi j hj hij ↦ h.compl i (by rw [hIC] at hi; exact hi) j hj hij,
      fun ht ↦ absurd ht.isCycleComp hpath, fun _ ↦ (runs_le_two_iff hI).mpr h.run2,
      fun hc ↦ absurd hc hpath, fun hc ↦ absurd hc hpath⟩

theorem faceSp_eq_cfgSp_of_path {e : E} (hpath : ¬ T.IsCycleComp e) :
    T.faceSp F (T.comp e) = cfgSp T.conflict.Adj (T.comp e) := by
  apply le_antisymm
  · rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨hI, hF⟩, rfl⟩
    exact wedge_mem_cfgSp ((isFace_iff_cfgOK_of_path hpath hI).mp hF)
  · rw [cfgSp, span_le]
    rintro _ ⟨I, p, h, rfl⟩
    exact wedge_mem_faceSp h.sub ((isFace_iff_cfgOK_of_path hpath h.sub).mpr h)

/-- On a path component listed by `L`, `𝒞_C` is the path complex of `L`. -/
theorem faceSp_eq_pathCx {e : E} (hpath : ¬ T.IsCycleComp e) {L : List E} (hL : L.Nodup)
    (hLC : L.toFinset = T.comp e)
    (hadj : ∀ u ∈ T.comp e, ∀ v ∈ T.comp e, (T.conflict.Adj u v ↔ adjL L u v)) :
    T.faceSp F (T.comp e) = pathCx L := by
  rw [faceSp_eq_cfgSp_of_path F hpath, pathCx_eq_cfgSp L hL, hLC]
  exact cfgSp_congr hadj

/-- On an even cycle, the faces are the configurations without the pattern `110110⋯`. -/
theorem isFace_iff_even {e : E} (hcyc : T.IsCycleComp e) (hev : Even (T.comp e).card)
    {I : Finset E} {p : E → Palette} (hI : I ⊆ T.comp e) :
    T.IsFace I p ↔ CfgOK T.conflict.Adj (T.comp e) I p ∧
      ¬ Pat110 T.conflict.Adj (T.comp e) I := by
  rw [isFace_iff_at hI]
  have hIC : I ∩ T.comp e = I := inter_eq_left.mpr hI
  constructor
  · intro h
    have h2 := h.pathOrEven (Or.inr hev)
    exact ⟨⟨hI, fun i hi j hj hij ↦ h.compl i (by rw [hIC]; exact hi) j hj hij,
      (runs_le_two_iff hI).mp h2⟩, fun hpat ↦ h.noPattern hcyc hev
        ((pattern110_iff hI h2).mpr hpat)⟩
  · rintro ⟨h, hpat⟩
    have h2 := (runs_le_two_iff hI).mpr h.run2
    refine ⟨fun i hi j hj hij ↦ h.compl i (by rw [hIC] at hi; exact hi) j hj hij,
      fun ht ↦ ?_, fun _ ↦ h2, fun _ _ hp ↦ hpat ((pattern110_iff hI h2).mp hp),
      fun _ ho ↦ absurd hev (Nat.not_even_iff_odd.mpr ho)⟩
    rw [ht.1] at hev; exact absurd hev (by decide)

theorem faceSp_eq_evenSp {e : E} (hcyc : T.IsCycleComp e) (hev : Even (T.comp e).card) :
    T.faceSp F (T.comp e) = evenSp T.conflict.Adj (T.comp e) := by
  apply le_antisymm
  · rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨hI, hF⟩, rfl⟩
    obtain ⟨h, hpat⟩ := (isFace_iff_even hcyc hev hI).mp hF
    exact subset_span ⟨I, p, h, hpat, rfl⟩
  · rw [evenSp, span_le]
    rintro _ ⟨I, p, h, hpat, rfl⟩
    exact wedge_mem_faceSp h.sub ((isFace_iff_even hcyc hev h.sub).mpr ⟨h, hpat⟩)

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
