module

public import GraphPuzzles.CompatibleDecompositions.LocalFaces
public import GraphPuzzles.CompatibleDecompositions.CompCharge
public import GraphPuzzles.CompatibleDecompositions.OddWeights

@[expose] public section

/-!
# Odd-cycle components of `Γ` and the local complex `𝒞_C` of Section 4

On an odd cycle component `C` of length `2m+1 ≥ 5`, rule (iv) of Definition 2.2 (at most `m+1`
selected positions, runs of length at most three, at most one triple) says exactly that the face
is a configuration `Cfg3OK` of Section 4 (at most one selected position with two selected
neighbours) with at most `m+1` positions (`isFace_iff_cfg3`).  Hence `U_C = 𝒞_C`
(`faceSp_eq_oddSp`).  The weights `w_i` of Section 4 are the numbers of generators used in the
charges (`twt_eq_card_gpot`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {T : TransitionSystem G}

theorem twt_eq_card_gpot {F : Type*} [Field F] [Algebra (ZMod 2) F] (c : Fin 3 → F) : twt c = (gpot c).card := by
  rw [card_gpot, twt]

namespace TransitionSystem

/-- A component of at least four positions contains no triangle of `Γ`. -/
theorem not_triangle_of_four_le {e x y z : E} (hx : x ∈ T.comp e) (h4 : 4 ≤ (T.comp e).card)
    (hxy : T.conflict.Adj x y) (hyz : T.conflict.Adj y z) (hxz : T.conflict.Adj x z) : False := by
  have hne : ∀ {u v : E}, T.conflict.Adj u v → u ≠ v := fun h huv ↦
    T.conflict.loopless.irrefl _ (huv ▸ h)
  have hS : ∀ u ∈ ({x, y, z} : Finset E), ∀ v, T.conflict.Adj u v → v ∈ ({x, y, z} : Finset E) := by
    intro u hu v huv
    simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · rcases (T.adj_iff_of_two (hne hyz) hxy hxz).mp huv with h | h <;> simp [h]
    · rcases (T.adj_iff_of_two (hne hxz) hxy.symm hyz).mp huv with h | h <;> simp [h]
    · rcases (T.adj_iff_of_two (hne hxy) hxz.symm hyz.symm).mp huv with h | h <;> simp [h]
  have hsub := T.comp_subset_of_closed (e := x) (by simp) hS
  rw [T.comp_eq_of_mem hx] at hsub
  have := (card_le_card hsub).trans card_le_three
  omega

theorem runRel_run {I : Finset E} {i j : E} (h : T.RunRel I i j) :
    T.RunRel (T.run I i) i j := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hij hstep ih =>
    rename_i b c
    obtain ⟨hbI, hcI, hbc⟩ := hstep
    have hb : b ∈ T.run I i := (T.mem_run).mpr ⟨hbI, hij⟩
    exact ih.tail ⟨hb, T.mem_run_of_adj hb hcI hbc, hbc⟩

/-- A run of at least three positions contains a position with two selected neighbours. -/
theorem exists_mid_of_three_le {I : Finset E} {i : E} (hi : i ∈ I)
    (h3 : 3 ≤ (T.run I i).card) :
    ∃ a ∈ T.run I i, ∃ b ∈ T.run I i, ∃ c ∈ T.run I i,
      T.conflict.Adj a b ∧ T.conflict.Adj b c ∧ a ≠ c := by
  have hsub : T.run I i ⊆ T.run (T.run I i) i := fun j hj ↦
    (T.mem_run).mpr ⟨hj, runRel_run ((T.mem_run).mp hj).2⟩
  exact exists_path2_of_three_le (T := T) (T.mem_run_self hi) (h3.trans (card_le_card hsub))

theorem isMid_of {I : Finset E} {a b c : E} (hb : b ∈ I) (ha : a ∈ I) (hc : c ∈ I) (hac : a ≠ c)
    (hab : T.conflict.Adj a b) (hbc : T.conflict.Adj b c) : IsMid T.conflict.Adj I b :=
  ⟨hb, a, ha, c, hc, hac, hab, hbc⟩

/-- The run of a position with two selected neighbours contains both of them. -/
theorem triple_sub_run {I : Finset E} {a b c : E} (hb : b ∈ I) (ha : a ∈ I) (hc : c ∈ I)
    (hab : T.conflict.Adj a b) (hbc : T.conflict.Adj b c) : ({a, b, c} : Finset E) ⊆ T.run I b := by
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact T.mem_run_of_adj (T.mem_run_self hb) ha hab.symm
  · exact T.mem_run_self hb
  · exact T.mem_run_of_adj (T.mem_run_self hb) hc hbc

theorem card_triple {a b c : E} (hab : T.conflict.Adj a b) (hbc : T.conflict.Adj b c)
    (hac : a ≠ c) : ({a, b, c} : Finset E).card = 3 := by
  have hne : ∀ {u v : E}, T.conflict.Adj u v → u ≠ v := fun h huv ↦
    T.conflict.loopless.irrefl _ (huv ▸ h)
  rw [card_insert_of_notMem, card_pair (hne hbc)]
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨hne hab, hac⟩

/-- **Rule (iv) on an odd cycle is the configuration condition of Section 4.** -/
theorem isFace_iff_cfg3 {e : E} {m : ℕ} (hcyc : T.IsCycleComp e) (hn : (T.comp e).card = 2 * m + 1)
    (hm : 2 ≤ m) {I : Finset E} {p : E → Palette} (hI : I ⊆ T.comp e) :
    T.IsFace I p ↔ Cfg3OK T.conflict.Adj (T.comp e) I p ∧ I.card ≤ m + 1 := by
  rw [isFace_iff_at hI]
  have hIC : I ∩ T.comp e = I := inter_eq_left.mpr hI
  have hodd : Odd (T.comp e).card := ⟨m, hn⟩
  have h5 : 5 ≤ (T.comp e).card := by omega
  constructor
  · intro h
    obtain ⟨hcard, hrun, htri⟩ := h.odd hcyc hodd h5
    rw [hIC] at hcard hrun htri
    refine ⟨⟨hI, fun i hi j hj hij ↦ h.compl i (by rwa [hIC]) j hj hij, ?_⟩, by omega⟩
    -- uniqueness of the middle
    have hrun3 : ∀ {a b c : E}, b ∈ I → a ∈ I → c ∈ I → a ≠ c → T.conflict.Adj a b →
        T.conflict.Adj b c → T.run I b = {a, b, c} := by
      intro a b c hb ha hc hac hab hbc
      exact (eq_of_subset_of_card_le (triple_sub_run hb ha hc hab hbc)
        ((hrun b hb).trans (card_triple hab hbc hac).ge)).symm
    rintro b b' ⟨hb, a, ha, c, hc, hac, hab, hbc⟩ ⟨hb', a', ha', c', hc', hac', hab', hbc'⟩
    have hR := hrun3 hb ha hc hac hab hbc
    have hR' := hrun3 hb' ha' hc' hac' hab' hbc'
    have h3 : (T.run I b).card = 3 := by rw [hR]; exact card_triple hab hbc hac
    have h3' : (T.run I b').card = 3 := by rw [hR']; exact card_triple hab' hbc' hac'
    have hsame := htri b hb b' hb' h3 h3'
    by_contra hbb
    -- `b'` is adjacent to the two other positions of the run
    have hb'R : b' ∈ T.run I b := by rw [hsame, hR']; simp
    have hadj : ∀ x ∈ T.run I b, x ≠ b' → T.conflict.Adj b' x := by
      intro x hx hxb'
      rw [hsame, hR'] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hab'.symm
      · exact absurd rfl hxb'
      · exact hbc'
    have hcomp : b ∈ T.comp e := hI hb
    rw [hR] at hb'R
    simp only [mem_insert, mem_singleton] at hb'R
    rcases hb'R with rfl | rfl | rfl
    · exact not_triangle_of_four_le hcomp (by omega) hab.symm
        (hadj c (by rw [hR]; simp) hac.symm) hbc
    · exact hbb rfl
    · exact not_triangle_of_four_le hcomp (by omega) hab.symm
        (hadj a (by rw [hR]; simp) hac).symm hbc
  · rintro ⟨hcfg, hcard⟩
    have hntri : ¬ T.IsTriangleComponent (T.comp e) := fun ht ↦ by
      have := ht.1; omega
    have hnev : ¬ Even (T.comp e).card := Nat.not_even_iff_odd.mpr hodd
    -- every run of at least three positions is the triple of the unique middle
    have hbig : ∀ i ∈ I, 3 ≤ (T.run I i).card → ∃ b, IsMid T.conflict.Adj I b ∧
        T.run I i = T.run I b ∧ (T.run I b).card ≤ 3 := by
      intro i hi h3
      obtain ⟨a, haR, b, hbR, c, hcR, hab, hbc, hac⟩ := exists_mid_of_three_le hi h3
      have hrI := T.run_subset I i
      have hmid : IsMid T.conflict.Adj I b := isMid_of (hrI hbR) (hrI haR) (hrI hcR) hac hab hbc
      have hne : ∀ {u v : E}, T.conflict.Adj u v → u ≠ v := fun h huv ↦
        T.conflict.loopless.irrefl _ (huv ▸ h)
      refine ⟨b, hmid, (T.run_eq_of_mem hbR).symm, ?_⟩
      have hsub : T.run I b ⊆ {a, b, c} := by
        apply T.run_subset_of_closed (by simp)
        intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · by_contra hyb
          push Not at hyb
          have := hcfg.mid _ _ (isMid_of (hrI haR) (hrI hbR) hy (Ne.symm hyb.2.1) hab.symm hxy) hmid
          exact hne hab this
        · exact ((T.adj_iff_of_two hac hab.symm hbc).mp hxy).elim (fun h ↦ Or.inl h)
            (fun h ↦ Or.inr (Or.inr h))
        · by_contra hyb
          push Not at hyb
          have := hcfg.mid _ _ (isMid_of (hrI hcR) (hrI hbR) hy (Ne.symm hyb.2.1) hbc hxy) hmid
          exact hne hbc this.symm
      exact (card_le_card hsub).trans card_le_three
    refine ⟨fun i hi j hj hij ↦ hcfg.compl i (by rwa [hIC] at hi) j hj hij,
      fun ht ↦ absurd ht hntri, fun h ↦ ?_, fun _ hev ↦ absurd hev hnev, fun _ _ _ ↦ ?_⟩
    · exfalso
      rcases h with h | h
      · exact h hcyc
      · exact hnev h
    · rw [hIC]
      refine ⟨by omega, fun i hi ↦ ?_, fun i hi j hj hi3 hj3 ↦ ?_⟩
      · by_contra hlt
        push Not at hlt
        obtain ⟨b, -, hib, hb3⟩ := hbig i hi (by omega)
        rw [hib] at hlt
        omega
      · obtain ⟨b, hb, hib, -⟩ := hbig i hi (by omega)
        obtain ⟨b', hb', hjb, -⟩ := hbig j hj (by omega)
        rw [hib, hjb, hcfg.mid b b' hb hb']

/-- **`U_C = 𝒞_C`** for an odd cycle component of length `2m+1 ≥ 5`. -/
theorem faceSp_eq_oddSp (F : Type*) [Field F] {e : E} {m : ℕ} (hcyc : T.IsCycleComp e)
    (hn : (T.comp e).card = 2 * m + 1) (hm : 2 ≤ m) :
    T.faceSp F (T.comp e) = oddSp T.conflict.Adj (T.comp e) m := by
  apply le_antisymm
  · rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨hI, hF⟩, rfl⟩
    obtain ⟨h, hcard⟩ := (isFace_iff_cfg3 hcyc hn hm hI).mp hF
    exact subset_span ⟨I, p, h, hcard, rfl⟩
  · rw [oddSp, span_le]
    rintro _ ⟨I, p, h, hcard, rfl⟩
    exact wedge_mem_faceSp h.sub ((isFace_iff_cfg3 hcyc hn hm h.sub).mpr ⟨h, hcard⟩)

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
