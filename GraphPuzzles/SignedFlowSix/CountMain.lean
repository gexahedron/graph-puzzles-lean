module

public import GraphPuzzles.SignedFlowSix.Statements
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Counting the rings of words (Theorem 1.7 and Corollary 5.5)

A maximal set of words of length `4m+1` with `2m` letters `true` whose rings have pairwise
non-isomorphic underlying graphs meets every class of words up to rotation and reflection, and
there are at most `2(4m+1)` rotations and reflections.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Count

open LoopMultigraph

/-! ### Isomorphisms of the underlying graphs -/

theorem graphIso_symm {S T : SG} (h : GraphIso S T) : GraphIso T S :=
  h.elim fun f ↦ ⟨f.symm⟩

theorem graphIso_trans {S T U : SG} (h : GraphIso S T) (h' : GraphIso T U) : GraphIso S U := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := h'
  exact ⟨{ vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
           edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
           endEquiv := fun e ↦ (f.endEquiv e).trans (g.endEquiv (f.edgeEquiv e))
           map_endAt := fun e i ↦ by
             simp only [Equiv.trans_apply]
             rw [f.map_endAt, g.map_endAt] }⟩

theorem graphIso_card {S T : SG} (h : GraphIso S T) : Fintype.card S.V = Fintype.card T.V :=
  h.elim fun f ↦ Fintype.card_congr f.vertexEquiv

/-- Switching does not change the underlying graph. -/
theorem graphIso_of_switchIso {S T : SG} (h : SwitchIso S T) : GraphIso S T := by
  obtain ⟨X, f, -⟩ := h
  exact ⟨{ vertexEquiv := f.vertexEquiv
           edgeEquiv := f.edgeEquiv
           endEquiv := f.endEquiv
           map_endAt := f.map_endAt }⟩

/-! ### The number of rotations and reflections -/

/-- A map that intertwines `finRotate` with `g` is determined by its value at `0`. -/
theorem eq_of_intertwine {n : ℕ} (g : Fin (n + 1) → Fin (n + 1)) (σ τ : Fin (n + 1) ≃ Fin (n + 1))
    (hσ : ∀ i, σ (finRotate (n + 1) i) = g (σ i)) (hτ : ∀ i, τ (finRotate (n + 1) i) = g (τ i))
    (h : σ 0 = τ 0) : σ = τ := by
  ext i
  congr 1
  induction i using Fin.induction with
  | zero => exact h
  | succ i ih =>
    have e : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [← e, hσ, hτ, ih]

open Classical in
theorem card_intertwine_le {n : ℕ} (g : Fin (n + 1) → Fin (n + 1)) :
    (Finset.univ.filter fun σ : Fin (n + 1) ≃ Fin (n + 1) ↦
      ∀ i, σ (finRotate (n + 1) i) = g (σ i)).card ≤ n + 1 := by
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin (n + 1))))
    (s := Finset.univ.filter fun σ : Fin (n + 1) ≃ Fin (n + 1) ↦
      ∀ i, σ (finRotate (n + 1) i) = g (σ i)) (fun σ ↦ σ 0) (fun _ _ ↦ Finset.mem_univ _)
    (fun σ hσ τ hτ h ↦ eq_of_intertwine g σ τ (by simpa using hσ) (by simpa using hτ) h)
  simpa using this

open Classical in
/-- There are at most `2k` rotations and reflections of `Fin k`. -/
theorem card_dihedral_le (n : ℕ) :
    (Finset.univ.filter fun σ : Fin (n + 1) ≃ Fin (n + 1) ↦ IsDihedral σ).card ≤ 2 * (n + 1) := by
  have h : (Finset.univ.filter fun σ : Fin (n + 1) ≃ Fin (n + 1) ↦ IsDihedral σ) =
      (Finset.univ.filter fun σ : Fin (n + 1) ≃ Fin (n + 1) ↦
        ∀ i, σ (finRotate (n + 1) i) = finRotate (n + 1) (σ i)) ∪
      (Finset.univ.filter fun σ : Fin (n + 1) ≃ Fin (n + 1) ↦
        ∀ i, σ (finRotate (n + 1) i) = (finRotate (n + 1)).symm (σ i)) := by
    ext σ
    simp [IsDihedral]
  rw [h]
  have h₁ := card_intertwine_le (n := n) (finRotate (n + 1))
  have h₂ := card_intertwine_le (n := n) (finRotate (n + 1)).symm
  exact (Finset.card_union_le _ _).trans (by omega)

/-! ### Words of given weight -/

/-- The words of length `k` with exactly `r` letters `true`. -/
def words (k r : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter fun w ↦ (Finset.univ.filter fun i ↦ w i = true).card = r

theorem mem_words {k r : ℕ} {w : Fin k → Bool} :
    w ∈ words k r ↔ (Finset.univ.filter fun i ↦ w i = true).card = r := by
  simp [words]

theorem choose_le_card_words (k r : ℕ) : k.choose r ≤ (words k r).card := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.powersetCard r (Finset.univ : Finset (Fin k))) (t := words k r)
    (fun s i ↦ decide (i ∈ s)) (fun s hs ↦ by
      have hs' := (Finset.mem_powersetCard.mp hs).2
      exact mem_words.mpr (by simpa using hs'))
    (fun s _ t _ h ↦ by
      ext i
      simpa using congrFun h i)
  simpa using h

theorem exists_false {k r : ℕ} (hr : r < k) {w : Fin k → Bool} (hw : w ∈ words k r) :
    ∃ i, w i = false := by
  by_contra h
  have h' : ∀ i, w i = true := fun i ↦ by
    cases hi : w i with
    | false => exact absurd ⟨i, hi⟩ h
    | true => rfl
  have := mem_words.mp hw
  simp [h'] at this
  omega

/-- A set of representatives: rings with pairwise non-isomorphic underlying graphs. -/
theorem exists_representatives (hrec : WordRecoveryStatement) (m : ℕ) (hm : 1 ≤ m) :
    ∃ W : Finset (Fin (4 * m + 1) → Bool), W ⊆ words (4 * m + 1) (2 * m) ∧
      (4 * m + 1).choose (2 * m) ≤ 2 * (4 * m + 1) * W.card ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ GraphIso (wordRing w) (wordRing w') := by
  classical
  let good : Finset (Finset (Fin (4 * m + 1) → Bool)) :=
    (words (4 * m + 1) (2 * m)).powerset.filter fun W ↦
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ GraphIso (wordRing w) (wordRing w')
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image good Finset.card hne
  have hW' := Finset.mem_filter.mp hW
  have hsub := Finset.mem_powerset.mp hW'.1
  refine ⟨W, hsub, ?_, hW'.2⟩
  have hrep : ∀ w' ∈ words (4 * m + 1) (2 * m), w' ∉ W →
      ∃ w ∈ W, GraphIso (wordRing w) (wordRing w') := by
    intro w' hw' hnot
    by_contra hno
    have hno' : ∀ w ∈ W, ¬ GraphIso (wordRing w) (wordRing w') :=
      fun w hw h ↦ hno ⟨w, hw, h⟩
    have hins : insert w' W ∈ good := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hw' hsub), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haW
      · rcases Finset.mem_insert.mp hb with rfl | hbW
        · exact absurd rfl hab
        · exact fun h ↦ hno' b hbW (graphIso_symm h)
      · rcases Finset.mem_insert.mp hb with rfl | hbW
        · exact hno' a haW
        · exact hW'.2 a haW b hbW hab
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  let D := Finset.univ.filter fun σ : Fin (4 * m + 1) ≃ Fin (4 * m + 1) ↦ IsDihedral σ
  have hcover : words (4 * m + 1) (2 * m) ⊆
      (D ×ˢ W).image fun p ↦ fun i ↦ p.2 (p.1 i) := by
    intro w' hw'
    have hiso : ∃ w ∈ W, GraphIso (wordRing w) (wordRing w') := by
      by_cases h : w' ∈ W
      · exact ⟨w', h, ⟨⟨Equiv.refl _, Equiv.refl _, fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩⟩⟩
      · exact hrep w' hw' h
    obtain ⟨w, hw, h⟩ := hiso
    obtain ⟨σ, hσ, hσw⟩ := hrec (4 * m + 1) w w' (by omega)
      (exists_false (by omega) (hsub hw)) (exists_false (by omega) hw') h
    refine Finset.mem_image.mpr ⟨(σ, w), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, hw⟩, ?_⟩
    funext i
    exact (hσw i).symm
  calc (4 * m + 1).choose (2 * m) ≤ (words (4 * m + 1) (2 * m)).card := choose_le_card_words _ _
    _ ≤ ((D ×ˢ W).image fun p ↦ fun i ↦ p.2 (p.1 i)).card := Finset.card_le_card hcover
    _ ≤ (D ×ˢ W).card := Finset.card_image_le
    _ = D.card * W.card := Finset.card_product _ _
    _ ≤ 2 * (4 * m + 1) * W.card := Nat.mul_le_mul_right _ (card_dihedral_le (4 * m))

/-! ### The rings of these words -/

theorem card_wordRing (hstr : RingStructureStatement) (m : ℕ) (hm : 1 ≤ m)
    {w : Fin (4 * m + 1) → Bool} (hw : w ∈ words (4 * m + 1) (2 * m)) :
    Fintype.card (wordRing w).V = 20 * m + 2 := by
  have h : Fintype.card (wordRing w).V = ∑ i, (6 * (if w i then 1 else 0) + 2) :=
    (hstr (4 * m + 1) (fun i ↦ if w i then 1 else 0) (by omega)).2.2.2
  have hs : ∑ i, (if w i then 1 else 0) = 2 * m := by
    rw [← mem_words.mp hw, Finset.card_filter]
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  simp
  omega

theorem flowNumber_wordRing (hnum : RingFlowNumberStatement) (m : ℕ) (hm : 1 ≤ m)
    (w : Fin (4 * m + 1) → Bool) : (wordRing w).IsFlowNumber 6 :=
  (hnum (4 * m + 1) (fun i ↦ if w i then 1 else 0) (by omega)).2 ⟨2 * m, by omega⟩

/-- Theorem 1.7. -/
theorem count (hrec : WordRecoveryStatement) (hstr : RingStructureStatement)
    (hnum : RingFlowNumberStatement) (hirr : IrreducibleRingsStatement) : CountStatement := by
  intro m hm
  obtain ⟨W, hsub, hcard, hiso⟩ := exists_representatives hrec m hm
  refine ⟨W, hcard, hiso, fun w hw ↦ ?_⟩
  have hs := hstr (4 * m + 1) (fun i ↦ if w i then 1 else 0) (by omega)
  exact ⟨card_wordRing hstr m hm (hsub hw), hs.1, hs.2.1, hs.2.2.1,
    (hirr (4 * m + 1) (fun i ↦ if w i then 1 else 0) (by omega)).1,
    flowNumber_wordRing hnum m hm w⟩

/-- Corollary 5.5. -/
theorem basis (hrec : WordRecoveryStatement) (hstr : RingStructureStatement)
    (hnum : RingFlowNumberStatement) (hbal : BalancedCutStatement) (hgen : GeneratedStatement) :
    BasisStatement := by
  intro B hB
  have main : ∀ m : ℕ, 1 ≤ m →
      ∃ (W : Finset (Fin (4 * m + 1) → Bool)) (F : (Fin (4 * m + 1) → Bool) → SG),
      (4 * m + 1).choose (2 * m) ≤ 2 * (4 * m + 1) * W.card ∧
      (∀ w ∈ W, B (F w) ∧ Fintype.card (F w).V = 20 * m + 2) ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ¬ GraphIso (F w) (F w') := by
    intro m hm
    obtain ⟨W, hsub, hcard, hiso⟩ := exists_representatives hrec m hm
    have hex : ∀ w : Fin (4 * m + 1) → Bool, ∃ S, B S ∧ SwitchIso S (wordRing w) := by
      intro w
      have h6 := flowNumber_wordRing hnum m hm w
      obtain ⟨M, hM, hsw⟩ := hB (wordRing w) ⟨6, h6.1⟩ fun h5 ↦ by
        have : 6 ≤ 5 := h6.2 h5
        omega
      exact hgen B (wordRing w) M
        (hstr (4 * m + 1) (fun i ↦ if w i then 1 else 0) (by omega)).1
        (hbal (4 * m + 1) (fun i ↦ if w i then 1 else 0) (by omega)) hM hsw
    choose F hF using hex
    refine ⟨W, F, hcard, fun w hw ↦ ⟨(hF w).1, ?_⟩, fun w hw w' hw' hne h ↦ ?_⟩
    · rw [graphIso_card (graphIso_of_switchIso (hF w).2), card_wordRing hstr m hm (hsub hw)]
    · exact hiso w hw w' hw' hne
        (graphIso_trans (graphIso_symm (graphIso_of_switchIso (hF w).2))
          (graphIso_trans h (graphIso_of_switchIso (hF w').2)))
  refine ⟨main, fun N ↦ ?_⟩
  obtain ⟨W, F, hcard, hF, -⟩ := main (N + 1) (by omega)
  have hpos : 0 < (4 * (N + 1) + 1).choose (2 * (N + 1)) := Nat.choose_pos (by omega)
  have hW : W.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    rw [Finset.card_empty, Nat.mul_zero] at hcard
    omega
  obtain ⟨w, hw⟩ := hW
  exact ⟨F w, (hF w hw).1, by rw [(hF w hw).2]; omega⟩

end Count
end SignedFlowSix
end GraphPuzzles
