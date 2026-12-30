module

public import GraphPuzzles.NineHalves.S4SetMain
public import GraphPuzzles.NineHalves.S4EvnMain
public import GraphPuzzles.NineHalves.S4RotMain
public import GraphPuzzles.NineHalves.S3TwoMain
public import GraphPuzzles.NineHalves.S2FiveMain
public import GraphPuzzles.NineHalves.S2BasMain
public import GraphPuzzles.NineHalves.S2SymBasic
public import GraphPuzzles.NineHalves.S2NumBasic

@[expose] public section

/-!
# v1 Lemma 4.6 (`ac:seven`): the normalization, and the lemma

* `exists_fwd`: an interval of a rim as the labels `F.fwd c w i`, `i < K.card`;
* `exists_paths`: the labels of a shore with seven vertices, on either rim and in either direction;
* `exists_config`: the normalization by exchanging and reversing rims and renaming the labels;
* `acSevenShapeStatement`, `acSevenStatement`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Shp

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- An interval of the rim `c` consists of the first `K.card` labels from some label `w` on. -/
theorem exists_fwd {c : Bool} {K : Finset (Fin n)} (h : F.IsInterval c K) :
    ∃ w, (∀ i, i < n → (F.fwd c w i ∈ K ↔ i < K.card)) ∧
      ∀ u ∈ K, ∃ i, i < K.card ∧ F.fwd c w i = u := by
  obtain ⟨w, m, -, hm, hK⟩ := h
  have hK' : K = (Finset.range m).image (F.fwd c w) := hK
  have hinj : Set.InjOn (F.fwd c w) (Finset.range m : Finset ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    exact (S2Dist.fwd_inj F c w (by omega) (by omega)).1 hij
  have hcard : K.card = m := by
    rw [hK', Finset.card_image_of_injOn hinj, Finset.card_range]
  have hmem : ∀ u, u ∈ K ↔ ∃ i, i < m ∧ F.fwd c w i = u := by
    intro u
    rw [hK', Finset.mem_image]
    simp only [Finset.mem_range]
  refine ⟨w, fun i hi ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hmem, hcard]
    constructor
    · rintro ⟨j, hj, hij⟩
      have := (S2Dist.fwd_inj F c w (by omega) hi).1 hij
      omega
    · intro h1
      exact ⟨i, h1, rfl⟩
  · rw [hcard]
    exact (hmem u).1 hu

/-- Three labels that form an interval, two of which are not adjacent: the third one is in the
middle. -/
theorem middle {d : Bool} {I : Finset (Fin n)} (hI : F.IsInterval d I) (h3 : I.card = 3)
    {a b e : Fin n} (ha : a ∈ I) (hb : b ∈ I) (he : e ∈ I) (hab : a ≠ b) (hae : a ≠ e)
    (hbe : b ≠ e) (hadj : ¬ F.Adj d b e) :
    (F.succ d e = a ∧ F.succ d a = b) ∨ (F.succ d a = e ∧ F.succ d b = a) := by
  obtain ⟨w, -, hw⟩ := exists_fwd F hI
  rw [h3] at hw
  obtain ⟨i, hi, rfl⟩ := hw a ha
  obtain ⟨j, hj, rfl⟩ := hw b hb
  obtain ⟨k, hk, rfl⟩ := hw e he
  have h1 : i ≠ j := fun h ↦ hab (by rw [h])
  have h2 : i ≠ k := fun h ↦ hae (by rw [h])
  have h4 : j ≠ k := fun h ↦ hbe (by rw [h])
  have h5 : j + 1 ≠ k := fun h ↦ hadj (.inl (by rw [S2Dist.succ_fwd, h]))
  have h6 : k + 1 ≠ j := fun h ↦ hadj (.inr (by rw [S2Dist.succ_fwd, h]))
  have h7 : (k + 1 = i ∧ i + 1 = j) ∨ (i + 1 = k ∧ j + 1 = i) := by omega
  simp only [S2Dist.succ_fwd]
  rcases h7 with ⟨h8, h9⟩ | ⟨h8, h9⟩
  · exact .inl ⟨by rw [h8], by rw [h9]⟩
  · exact .inr ⟨by rw [h8], by rw [h9]⟩

/-- The path with the labels `a₀, a₁, a₂, a₃` on the rim `c` and the path with the labels
`a₃, a₀, a₂` on the other rim, each in one of the two directions; and `a₁`, `a₃` are not adjacent
on the other rim. -/
structure Paths (c : Bool) (a₀ a₁ a₂ a₃ : Fin n) : Prop where
  long : (F.succ c a₀ = a₁ ∧ F.succ c a₁ = a₂ ∧ F.succ c a₂ = a₃) ∨
    (F.succ c a₁ = a₀ ∧ F.succ c a₂ = a₁ ∧ F.succ c a₃ = a₂)
  short : (F.succ (!c) a₃ = a₀ ∧ F.succ (!c) a₀ = a₂) ∨
    (F.succ (!c) a₀ = a₃ ∧ F.succ (!c) a₂ = a₀)
  apart : ¬ F.Adj (!c) a₁ a₃

/-- The split label `t` is not adjacent on the rim of the short path to a full label: a rim edge and
the spoke of `t` in the cut would have a common end (l.1198). -/
theorem not_adj_split {X : Finset (Frame.Vertex n)} {c : Bool} {t v : Fin n}
    (hends : ∀ e e', Crosses F.graph X e → Crosses F.graph X e' → e ≠ e' →
      ∀ i j, F.graph.endAt e i ≠ F.graph.endAt e' j)
    (hsplit : Frame.IsSplit X t) (ht : (c, t) ∉ X) (hv : (c, v) ∈ X) : ¬ F.Adj c t v := by
  have hs : Crosses F.graph X (.inr t) := (S2Cut.crosses_inr_iff_isSplit F).2 hsplit
  have hend : ∃ j, F.graph.endAt (.inr t) j = (c, t) := by
    cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨j, hj⟩ := hend
  rintro (h | h)
  · have h1 : Crosses F.graph X (.inl (c, t)) := by
      rw [S2Cut.crosses_inl, h]
      tauto
    exact hends _ _ h1 hs (by simp) 0 j (by rw [hj]; rfl)
  · have h1 : Crosses F.graph X (.inl (c, v)) := by
      rw [S2Cut.crosses_inl, h]
      tauto
    refine hends _ _ h1 hs (by simp) 1 j ?_
    rw [hj, ← h]
    rfl

/-- The labels of a shore with seven vertices (l.1193–1196). -/
theorem exists_paths (h7 : 7 ≤ n) (hcyc : NoCyclicCutBelow F.graph 5)
    {X : Finset (Frame.Vertex n)} (hX : IsCyclicCut F.graph X) (hcut : cutCard F.graph X = 5)
    (hcard : X.card = 7) : ∃ c a₀ a₁ a₂ a₃, Paths F c a₀ a₁ a₂ a₃ := by
  obtain ⟨hends, -, hint, c, t, hlong, htI, hJ, hI, hsucc, hpred, -⟩ :=
    S2Five.preFivecutStatement n F hcyc h7 X hX hcut
  have hbasic := (S2Bas.preBasicStatement n F hcyc).2.2.1
  have hsize := (S2Five.preLongPathStatement n X c t hlong).2.2.2.1
  have hI3 : (Frame.fullLabels X).card = 3 := by omega
  have hintI := (hint (!c)).1
  have hintJ := (hint c).1
  rw [hI] at hintI
  rw [hJ] at hintJ
  have hJ4 : (insert t (Frame.fullLabels X)).card = 4 := by
    rw [Finset.card_insert_of_notMem htI, hI3]
  have hmemI : ∀ u, (!c, u) ∈ X ↔ u ∈ Frame.fullLabels X := by
    intro u
    rw [← hI, S2Cut.mem_onRim]
  -- the conclusion for a path in one of the two directions
  have key : ∀ a₀ a₂ a₃ : Fin n, a₀ ∈ Frame.fullLabels X → a₂ ∈ Frame.fullLabels X →
      a₃ ∈ Frame.fullLabels X → a₀ ≠ a₂ → a₀ ≠ a₃ → a₂ ≠ a₃ → F.Adj c a₂ a₃ →
      ((F.succ c a₀ = t ∧ F.succ c t = a₂ ∧ F.succ c a₂ = a₃) ∨
        (F.succ c t = a₀ ∧ F.succ c a₂ = t ∧ F.succ c a₃ = a₂)) →
      Paths F c a₀ t a₂ a₃ := by
    intro a₀ a₂ a₃ h0 h2 h3 h02 h03 h23 hadj hl
    refine ⟨hl, middle F hintI hI3 h0 h2 h3 h02 h03 h23 fun h ↦ hbasic a₂ a₃ ?_, ?_⟩
    · cases c
      · exact ⟨hadj, h⟩
      · exact ⟨h, hadj⟩
    · exact not_adj_split F hends ((hlong.1 t).2 rfl) (fun h ↦ htI ((hmemI t).1 h))
        ((hmemI a₃).2 h3)
  obtain ⟨w, hw, hw'⟩ := exists_fwd F hintJ
  rw [hJ4] at hw hw'
  obtain ⟨i, hi, hit⟩ := hw' t (Finset.mem_insert_self _ _)
  -- the split label is not an end of the path
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [S2Dist.fwd_zero] at hit
    have h1 : F.pred c t ∈ insert t (Frame.fullLabels X) := Finset.mem_insert_of_mem hpred
    have h2 : F.pred c t = F.fwd c w (n - 1) := by rw [S2Dist.fwd_pred, hit]
    rw [h2, hw (n - 1) (by omega)] at h1
    omega
  have hi3 : i ≠ 3 := by
    rintro rfl
    have h1 : F.succ c t ∈ insert t (Frame.fullLabels X) := Finset.mem_insert_of_mem hsucc
    have h2 : F.succ c t = F.fwd c w 4 := by rw [← hit, S2Dist.succ_fwd]
    rw [h2, hw 4 (by omega)] at h1
    omega
  have hne : ∀ j k, j < 4 → k < 4 → j ≠ k → F.fwd c w j ≠ F.fwd c w k := fun j k hj hk hjk h ↦
    hjk ((S2Dist.fwd_inj F c w (by omega) (by omega)).1 h)
  have hfull : ∀ j, j < 4 → j ≠ i → F.fwd c w j ∈ Frame.fullLabels X := fun j hj hji ↦
    Finset.mem_of_mem_insert_of_ne ((hw j (by omega)).2 hj) (by
      rw [← hit]
      exact hne j i hj hi hji)
  have hs : ∀ j, F.succ c (F.fwd c w j) = F.fwd c w (j + 1) := S2Dist.succ_fwd F c w
  have hi12 : i = 1 ∨ i = 2 := by omega
  rcases hi12 with rfl | rfl
  · exact ⟨c, F.fwd c w 0, t, F.fwd c w 2, F.fwd c w 3,
      key _ _ _ (hfull 0 (by omega) (by omega)) (hfull 2 (by omega) (by omega))
        (hfull 3 (by omega) (by omega)) (hne 0 2 (by omega) (by omega) (by omega))
        (hne 0 3 (by omega) (by omega) (by omega)) (hne 2 3 (by omega) (by omega) (by omega))
        (.inl (hs 2)) (.inl ⟨by rw [← hit]; exact hs 0, by rw [← hit]; exact hs 1, hs 2⟩)⟩
  · exact ⟨c, F.fwd c w 3, t, F.fwd c w 1, F.fwd c w 0,
      key _ _ _ (hfull 3 (by omega) (by omega)) (hfull 1 (by omega) (by omega))
        (hfull 0 (by omega) (by omega)) (hne 3 1 (by omega) (by omega) (by omega))
        (hne 3 0 (by omega) (by omega) (by omega)) (hne 1 0 (by omega) (by omega) (by omega))
        (.inr (hs 0)) (.inr ⟨by rw [← hit]; exact hs 2, by rw [← hit]; exact hs 1, hs 0⟩)⟩

/-- Renaming the labels: the paths `a₀, a₁, a₂, a₃` on `A` and `a₃, a₀, a₂` on `B`, both in the
direction of the rim, get the labels `0, 1, 2, 3` and `3, 0, 2`. -/
theorem config_of_directed (hF : F.IsCounter) {a₀ a₁ a₂ a₃ : Fin n}
    (h01 : F.succ false a₀ = a₁) (h12 : F.succ false a₁ = a₂) (h23 : F.succ false a₂ = a₃)
    (h30 : F.succ true a₃ = a₀) (h02 : F.succ true a₀ = a₂) (h13 : ¬ F.Adj true a₁ a₃) :
    ∃ F' : Frame n, F'.SevenConfig := by
  have h7 := hF.seven
  have v1 : (1 : Fin n).val = 1 := S4Rot.val_one (by omega)
  have v2 : (2 : Fin n).val = 2 := S4Rot.val_two (by omega)
  have v3 : (3 : Fin n).val = 3 := S4Rot.val_three (by omega)
  have e2 : (1 : Fin n) + 1 = 2 := Fin.ext (by
    rcases S4Rot.val_add_one (by omega) (1 : Fin n) with h | h <;> omega)
  have e3 : (2 : Fin n) + 1 = 3 := Fin.ext (by
    rcases S4Rot.val_add_one (by omega) (2 : Fin n) with h | h <;> omega)
  have hnum := S2Num.rotation_isNumbered F a₀
  have r0 := S2Num.rotation_zero F a₀
  generalize S2Num.rotation F a₀ = ρ at hnum r0
  have step : ∀ i, ρ (i + 1) = F.succ false (ρ i) := fun i ↦ by
    rw [← hnum i, S2Num.relabel_succ]
  have r1 : ρ 1 = a₁ := by
    have h := step 0
    rwa [zero_add, r0, h01] at h
  have r2 : ρ 2 = a₂ := by rw [← e2, step, r1, h12]
  have r3 : ρ 3 = a₃ := by rw [← e3, step, r2, h23]
  refine ⟨F.relabel ρ, (S2Num.relabel_isCounter F ρ).2 hF, hnum, ?_, ?_, fun h ↦ h13 (.inl ?_)⟩
  · exact ρ.injective (by rw [S2Num.relabel_succ, r3, h30, r0])
  · exact ρ.injective (by rw [S2Num.relabel_succ, r0, h02, r2])
  · rw [← r1, ← S2Num.relabel_succ, h, r3]

/-- The normalization for the long path on the rim `A`: reversals of the rims. -/
theorem config_of_paths (hF : F.IsCounter) {a₀ a₁ a₂ a₃ : Fin n}
    (h : Paths F false a₀ a₁ a₂ a₃) : ∃ F' : Frame n, F'.SevenConfig := by
  -- first the direction of `A`
  have hA : ∃ G : Frame n, G.IsCounter ∧ (G.succ false a₀ = a₁ ∧ G.succ false a₁ = a₂ ∧
      G.succ false a₂ = a₃) ∧ ((G.succ true a₃ = a₀ ∧ G.succ true a₀ = a₂) ∨
        (G.succ true a₀ = a₃ ∧ G.succ true a₂ = a₀)) ∧ ¬ G.Adj true a₁ a₃ := by
    rcases h.long with h1 | ⟨h1, h2, h3⟩
    · exact ⟨F, hF, h1, h.short, h.apart⟩
    · have hne : true ≠ false := by decide
      refine ⟨F.reverse false, (S2Sym.isCounter_reverse F false).2 hF, ?_, ?_, ?_⟩
      · simp only [S2Sym.reverse_succ]
        exact ⟨((S2Dist.succ_eq_iff F false).1 h1).symm, ((S2Dist.succ_eq_iff F false).1 h2).symm,
          ((S2Dist.succ_eq_iff F false).1 h3).symm⟩
      · simp only [S2Sym.reverse_succ_of_ne F hne]
        exact h.short
      · rw [S2Sym.reverse_adj]
        exact h.apart
  obtain ⟨G, hG, ⟨h01, h12, h23⟩, hB, h13⟩ := hA
  rcases hB with ⟨h30, h02⟩ | ⟨h03, h20⟩
  · exact config_of_directed G hG h01 h12 h23 h30 h02 h13
  · have hne : false ≠ true := by decide
    refine config_of_directed (G.reverse true) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (a₃ := a₃)
      ((S2Sym.isCounter_reverse G true).2 hG) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [S2Sym.reverse_succ_of_ne G hne, h01]
    · rw [S2Sym.reverse_succ_of_ne G hne, h12]
    · rw [S2Sym.reverse_succ_of_ne G hne, h23]
    · rw [S2Sym.reverse_succ, ← h03, S2Dist.pred_succ]
    · rw [S2Sym.reverse_succ, ← h20, S2Dist.pred_succ]
    · rwa [S2Sym.reverse_adj]

/-- The normalization at the beginning of the proof of v1 Lemma 4.6. -/
theorem acSevenShapeStatement : AcSevenShapeStatement := by
  intro n _ F hF X hX hcut hcard
  obtain ⟨c, a₀, a₁, a₂, a₃, h⟩ := exists_paths F hF.seven hF.cyc hX hcut hcard
  cases c
  · exact config_of_paths F hF h
  · exact config_of_paths F.swap ((S2Sym.isCounter_swap F).2 hF) ⟨h.long, h.short, h.apart⟩

/-- **v1 Lemma 4.6** (`ac:seven`): no cyclic cut with five edges of a counterexample has a shore with
exactly seven vertices. -/
theorem acSevenStatement : AcSevenStatement := by
  intro n _ F hF X hX hcut hcard
  obtain ⟨F', hF'⟩ := acSevenShapeStatement n F hF X hX hcut hcard
  have hodd : Odd (F'.succ true 1).val :=
    Nat.not_even_iff_odd.1 (S4Evn.acSevenEvenStatement S3Two.sgTworootStatement n F' hF')
  exact S4Rot.acSevenRootStatement S3Two.sgTworootStatement n F' hF'
    (S4Set.acSevenSetStatement n F' hF' hodd)

end S4Shp
end NineHalves
end GraphPuzzles
