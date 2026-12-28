module

public import GraphPuzzles.FrankNonStrong.OcContact

@[expose] public section

/-! # Section 4, Lemma 4.4: the contact test -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

theorem valueAt_flip_ne {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} (h : E → ℤ) {s e : E} (he : e ≠ s) (x : V) :
    valueAt G (flipAt h s) e x = valueAt G h e x :=
  valueAt_congr (by simp [flipAt, he]) x

/-- A lower bound for a sum over a vertex set from one for the terms. -/
theorem sum_ge {V : Type u} [DecidableEq V] {d : V → ℤ} {a b : V} {p q : ℤ}
    (h : ∀ x, (if x = a then p else 0) + (if x = b then q else 0) ≤ d x) (S : Finset V) :
    (if a ∈ S then p else 0) + (if b ∈ S then q else 0) ≤ ∑ x ∈ S, d x := by
  have := Finset.sum_le_sum fun x (_ : x ∈ S) ↦ h x
  rwa [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at this

/-- **Lemma 4.4, contact test** (`oc:contact`). -/
theorem contact (hstrong : StrongStatement.{u, v}) (hunit : UnitStatement.{u, v})
    (hread : ReadingStatement.{u, v}) : ContactStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 w Φ R T₀ r σ i₁ i₂ a₃ hC hneg
  have hs := hG.simple
  have hc := hC.pair
  have h0 := hC.even
  have hr := hC.reading
  have hy := cyc_of hread hs hc hr
  have h3 := hy.three
  have hodd := hy.odd
  obtain ⟨s₁, hs₁⟩ := hC.anchor₁
  obtain ⟨s₂, hs₂⟩ := hC.anchor₂
  obtain ⟨s₃, hs₃⟩ := hC.anchor₃
  obtain ⟨F, U, hA, hf0, hg0, hdf, hdg, hfs, hgs⟩ :=
    contactAssign hstrong hread V E G hG w Φ R T₀ r σ i₁ i₂ a₃ hC s₁ hs₁
  have hi₁ := Nat.odd_iff.1 hC.odd₁
  have hi₂ := Nat.even_iff.1 hC.even₂
  have hmw : r 0 ≠ w := ne_of_mem hc (reading_mem hr (by omega) 0)
  have haw : r i₁ ≠ w := ne_of_mem hc (reading_mem hr (by omega) i₁)
  have ham : r i₁ ≠ r 0 := fun h ↦ by have := hy.inj hC.lt₁ (by omega) h; omega
  have h12 : r i₁ ≠ r i₂ := fun h ↦ by have := hy.inj hC.lt₁ hC.lt₂ h; omega
  have h13 : r i₁ ≠ a₃ := fun h ↦ by have := hC.pos₁; rw [h, hC.neg₃] at this; simp at this
  have h23 : r i₂ ≠ a₃ := fun h ↦ by have := hC.pos₂; rw [h, hC.neg₃] at this; simp at this
  have h3w : a₃ ≠ w := ne_of_mem hc (hc.anchors _ _ hs₃)
  have h2w : r i₂ ≠ w := ne_of_mem hc (hc.anchors _ _ hs₂)
  have hs12 : s₁ ≠ s₂ := by rintro rfl; exact h12 (joins_other hs₁ hs₂)
  have hs13 : s₁ ≠ s₃ := by rintro rfl; exact h13 (joins_other hs₁ hs₃)
  have hs23 : s₂ ≠ s₃ := by rintro rfl; exact h23 (joins_other hs₂ hs₃)
  have hw : ∀ {e}, AtVertex G e w → e ∉ Φ := fun h ↦ not_mem_of_at hs hc h
  have hs₁n := hw (joins_at hs₁).1
  -- bounds for the divergences of vertex sets
  have hfS : ∀ S : Finset V, (if w ∈ S then (-2 : ℤ) else 0) + (if w ∈ S then 0 else 0) ≤
      ∑ x ∈ S, divergence G (fOf F U) x := sum_ge fun x ↦ by
    rw [hdf]
    by_cases h1 : x = r 0
    · simp only [h1, hmw, ↓reduceIte]; norm_num
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  have hgS : ∀ S : Finset V, (if r 0 ∈ S then (-1 : ℤ) else 0) + (if w ∈ S then -1 else 0) ≤
      ∑ x ∈ S, divergence G (flipAt (gOf F U) s₁) x := sum_ge fun x ↦ by
    rw [hdg]
    by_cases h1 : x = r 0
    · simp only [h1, hmw, ham.symm, true_or, ↓reduceIte]; norm_num
    · by_cases h2 : x = w
      · simp only [h2, hmw.symm, haw.symm, or_true, ↓reduceIte]; norm_num
      · simp only [h1, h2, or_self, ↓reduceIte]; split_ifs <;> norm_num
  have hfS2 : ∀ S : Finset V, -2 ≤ ∑ x ∈ S, divergence G (fOf F U) x := fun S ↦ by
    have := hfS S
    split_ifs at this <;> omega
  have hgS2 : ∀ S : Finset V, -2 ≤ ∑ x ∈ S, divergence G (flipAt (gOf F U) s₁) x := fun S ↦ by
    have := hgS S
    split_ifs at this <;> omega
  have hsU : ∀ e x, valueAt G U e x ≤ 1 ∧ -1 ≤ valueAt G U e x := fun e x ↦ by
    have h1 := hA.signsU.1 e
    have h2 := hA.signsU.2 e
    have : U e = 0 ∨ U e = 1 ∨ U e = -1 := by tauto
    unfold valueAt
    split_ifs <;> omega
  -- in `g` an edge of `Φ` leaves every vertex other than `w`, and one enters it
  have hside : ∀ x, x ≠ w → (∃ a ∈ Φ, 0 < valueAt G (flipAt (gOf F U) s₁) a x) ∧
      ∃ b ∈ Φ, valueAt G (flipAt (gOf F U) s₁) b x < 0 := by
    intro x hx
    obtain ⟨o, a, b, hst, -, h1, h2, -⟩ := star_values hG hc hA hx
    have h4 := hsU a x
    have h5 := hsU b x
    refine ⟨⟨a, hst.a_mem, ?_⟩, b, hst.b_mem, ?_⟩
    · rw [valueAt_flip_ne _ (e := a) (by rintro rfl; exact hs₁n hst.a_mem), valueAt_g, h1]; omega
    · rw [valueAt_flip_ne _ (e := b) (by rintro rfl; exact hs₁n hst.b_mem), valueAt_g, h2]; omega
  -- the value of `g` on an edge outside `Φ` other than `s₁`
  have hgo : ∀ e, e ∉ Φ → e ≠ s₁ → ∀ x, x ≠ w → AtVertex G e x →
      valueAt G (flipAt (gOf F U) s₁) e x = -signOf σ x := fun e he hne x hx hex ↦ by
    rw [valueAt_flip_ne _ hne, valueAt_g, valueAt_zero (hA.signsF.1 e he), hA.outer e he x hx hex]
    ring
  have hg1 : valueAt G (flipAt (gOf F U) s₁) s₁ (r i₁) = 1 := by
    rw [valueAt_flip, valueAt_g, valueAt_zero (hA.signsF.1 s₁ hs₁n),
      hA.outer s₁ hs₁n _ haw (joins_at hs₁).2]
    simp [signOf, hC.pos₁]
  have hg3 : valueAt G (flipAt (gOf F U) s₁) s₃ a₃ = 1 := by
    rw [hgo s₃ (hw (joins_at hs₃).1) hs13.symm _ h3w (joins_at hs₃).2]
    simp [signOf, hC.neg₃]
  have habs : ∀ {k : E → ℤ} {e x} {t : ℤ}, valueAt G k e x = t → t ≠ 0 → |k e| = |t| :=
    fun {k e x t} h ht ↦ by
      by_cases hx : AtVertex G e x
      · rw [← abs_valueAt hx, h]
      · exact absurd (h ▸ valueAt_not hx) ht
  refine ⟨_, _, hfs, hgs, fun e ↦ ?_⟩
  by_cases he : e ∈ Φ
  · by_cases hFU : U e = F e
    · -- `F` and `U` agree
      right
      have hF := hA.signsF.2 e he
      have hes : e ≠ s₁ := fun h ↦ hs₁n (h ▸ he)
      refine deletable_unit hunit hG h5 hg0 hgs ?_ ?_ hgS2
      · simp only [flipAt, hes, ↓reduceIte, gOf, hFU]
        rcases hF with h | h <;> rw [h] <;> norm_num
      · intro x hx
        have hval : valueAt G U e x = valueAt G F e x := valueAt_congr hFU x
        have hxw : x ≠ w := fun h ↦ hw (h ▸ hx) he
        rw [hdg]
        have hrank : ∀ j < R.card, (j = 0 ∨ j = i₁) → x ≠ r j := by
          rintro j hj hj' rfl
          obtain ⟨o, a, b, hst, -, -, h1, h2, h3', h4, h6, h7⟩ := rank_values hG hc h0 hr hy hA hj
          rcases hst.cases hG hx with rfl | rfl | rfl
          · exact hst.o_not he
          · rw [h2, h6] at hval
            rcases hj' with rfl | rfl
            · simp at hval
            · simp only [hi₁, ↓reduceIte, signOf, hC.pos₁] at hval
              omega
          · rw [h3', h7] at hval
            rcases hj' with rfl | rfl
            · simp at hval
            · simp only [hi₁, one_ne_zero, false_and, ↓reduceIte] at hval
              omega
        simp only [hrank 0 (by omega) (.inl rfl), hrank i₁ hC.lt₁ (.inr rfl), hxw, or_self,
          ↓reduceIte]
    · have hf1 : |fOf F U e| = 1 := by
        have h1 := hA.signsF.2 e he
        have h2 : U e = 0 ∨ U e = 1 ∨ U e = -1 := by
          have h1 := hA.signsU.1 e
          have h2 := hA.signsU.2 e
          tauto
        unfold fOf
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at hFU ⊢ <;>
          first | exact absurd rfl hFU | norm_num
      by_cases hem : AtVertex G e (r 0)
      · obtain ⟨o, a, b, hst, hja, hjb, h1, h2, h3', h4, h6, h7⟩ :=
          rank_values hG hc h0 hr hy hA (j := 0) (by omega)
        have hsm : signOf σ (r 0) = 1 := by simp [signOf, hC.mark]
        simp only [Nat.zero_mod, zero_ne_one, ne_eq, not_true_eq_false, and_false,
          ↓reduceIte] at h6 h7
        rw [Nat.zero_add] at hja hjb
        rcases hst.cases hG hem with rfl | rfl | rfl
        · exact absurd he hst.o_not
        · -- the edge from `m` to the next vertex
          left
          have hve : valueAt G F e (r 1) = -1 := by rw [valueAt_joins hs F hja, h2]
          obtain ⟨o', a', b', hst', -, -, h8, h9, h10, h11, h12', h13'⟩ :=
            rank_values hG hc h0 hr hy hA (j := 1) (by omega)
          simp only [Nat.one_mod, ↓reduceIte] at h12'
          have hea : a' ≠ e := by rintro rfl; omega
          have heo : o' ≠ e := by rintro rfl; omega
          have hd : ∀ S : Finset V, r 0 ∈ S → r 1 ∉ S → |fOf F U e| - 3 ≤
              ∑ v ∈ S, divergence G (fOf F U) v := fun S _ _ ↦ by
            have := hfS2 S
            omega
          have hpos : 0 < valueAt G (fOf F U) e (r 0) := by rw [valueAt_f, h2, h6]; norm_num
          have hpo : 0 < valueAt G (fOf F U) o (r 0) := by rw [valueAt_f, h1, h4, hsm]; norm_num
          rcases signOf_cases σ (r 1) with ⟨-, hs'⟩ | ⟨-, hs'⟩
          · exact deletable_of hunit hG h5 hf0 hfs hja hpos hst.oa hpo hea
              (by rw [valueAt_f, h9, h12', hs']; norm_num) hd
          · exact deletable_of hunit hG h5 hf0 hfs hja hpos hst.oa hpo heo
              (by rw [valueAt_f, h8, h11, hs']; norm_num) hd
        · -- the edge from the preceding vertex to `m`
          right
          have hes : e ≠ s₁ := fun h ↦ hs₁n (h ▸ he)
          have hv0 : valueAt G (flipAt (gOf F U) s₁) e (r 0) = -2 := by
            rw [valueAt_flip_ne _ hes, valueAt_g, h3', h7]; norm_num
          have hv1 : valueAt G (flipAt (gOf F U) s₁) e (r (R.card - 1)) = 2 := by
            rw [valueAt_joins hs _ hjb, hv0]; norm_num
          have hnw : r (R.card - 1) ≠ w := ne_of_mem hc (reading_mem hr (by omega) _)
          have hna : r (R.card - 1) ≠ r i₁ := fun h ↦ by
            rw [h, hC.pos₁] at hneg; simp at hneg
          obtain ⟨o', a', b', hst'⟩ := exists_star hG (hc.two _ hnw)
          have ho' : o' ≠ s₁ := by
            rintro rfl
            rcases joins_at_cases hs₁ hst'.ato with h | h
            · exact hnw h
            · exact hna h
          have ho : o ≠ s₁ := by
            rintro rfl
            rcases joins_at_cases hs₁ hst.ato with h | h
            · exact hmw h
            · exact ham h.symm
          refine deletable_of hunit hG h5 hg0 hgs (joins_symm hjb) (by rw [hv1]; norm_num)
            (a := o') (b := o) (fun h ↦ hst'.o_not (h ▸ he)) ?_ hst.ob ?_ ?_
          · rw [hgo o' hst'.o_not ho' _ hnw hst'.ato]
            simp [signOf, hneg]
          · rw [hgo o hst.o_not ho _ hmw hst.ato, hsm]; norm_num
          · intro S _ hS
            have h14 := hgS S
            rw [habs hv0 (by norm_num)]
            simp only [hS, ↓reduceIte] at h14
            split_ifs at h14 <;> norm_num <;> omega
      · left
        refine deletable_unit hunit hG h5 hf0 hfs hf1 (fun x hx ↦ ?_) hfS2
        have h1 : x ≠ r 0 := fun h ↦ hem (h ▸ hx)
        have h2 : x ≠ w := fun h ↦ hw (h ▸ hx) he
        rw [hdf]
        simp only [h1, h2, ↓reduceIte]
  · by_cases hew : AtVertex G e w
    · rcases at_cases hs (hG.cubic w) (joins_at hs₁).1 (joins_at hs₂).1 (joins_at hs₃).1 hs12 hs13
        hs23 hew with rfl | rfl | rfl
      · right
        obtain ⟨a, ha, hav⟩ := (hside _ haw).1
        refine deletable_of hunit hG h5 hg0 hgs (joins_symm hs₁) (by rw [hg1]; norm_num) (a := a)
          (b := s₃) (fun h ↦ he (h ▸ ha)) hav hs13.symm
          (by rw [valueAt_joins hs _ (joins_symm hs₃), hg3]; norm_num) fun S _ _ ↦ ?_
        have := hgS2 S
        rw [habs hg1 (by norm_num)]
        norm_num
        omega
      · left
        have h1 := hA.outer e he _ h2w (joins_at hs₂).2
        have h2 := hA.outer s₁ hs₁n _ haw (joins_at hs₁).2
        rw [show signOf σ (r i₂) = 1 by simp [signOf, hC.pos₂]] at h1
        rw [show signOf σ (r i₁) = 1 by simp [signOf, hC.pos₁]] at h2
        have hv : valueAt G (fOf F U) e (r i₂) = 2 := by
          rw [valueAt_f, valueAt_zero (hA.signsF.1 e he), h1]; norm_num
        obtain ⟨o, a, b, hst, -, -, -, h6, -, -, h7, -⟩ := rank_values hG hc h0 hr hy hA hC.lt₂
        refine deletable_of hunit hG h5 hf0 hfs (joins_symm hs₂) (by rw [hv]; norm_num) (a := a)
          (b := s₁) (fun h ↦ he (h ▸ hst.a_mem)) ?_ hs12 ?_ fun S _ hS ↦ ?_
        · rw [valueAt_f, h6, h7]
          simp [hi₂]
        · rw [valueAt_joins hs _ (joins_symm hs₁), valueAt_f,
            valueAt_zero (hA.signsF.1 s₁ hs₁n), h2]
          norm_num
        · have := hfS S
          rw [habs hv (by norm_num)]
          simp only [hS, ↓reduceIte] at this
          norm_num
          omega
      · right
        obtain ⟨a, ha, hav⟩ := (hside _ h3w).1
        refine deletable_of hunit hG h5 hg0 hgs (joins_symm hs₃) (by rw [hg3]; norm_num) (a := a)
          (b := s₁) (fun h ↦ he (h ▸ ha)) hav hs13
          (by rw [valueAt_joins hs _ (joins_symm hs₁), hg1]; norm_num) fun S _ _ ↦ ?_
        have := hgS2 S
        rw [habs hg3 (by norm_num)]
        norm_num
        omega
    · right
      have hes : e ≠ s₁ := by rintro rfl; exact hew (joins_at hs₁).1
      -- direct `e` from its negative to its positive end
      obtain ⟨x, y, hj, hx⟩ : ∃ x y, G.Joins e x y ∧
          valueAt G (flipAt (gOf F U) s₁) e x = 1 := by
        have hj : G.Joins e (G.endAt e 0) (G.endAt e 1) := .inl ⟨rfl, rfl⟩
        have h0w : G.endAt e 0 ≠ w := fun h ↦ hew ⟨0, h⟩
        have hv := hgo e he hes _ h0w ⟨0, rfl⟩
        rcases signOf_cases σ (G.endAt e 0) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hv
        · exact ⟨_, _, joins_symm hj, by rw [valueAt_joins hs _ hj, hv, neg_neg]⟩
        · exact ⟨_, _, hj, by rw [hv, neg_neg]⟩
      have hxw : x ≠ w := fun h ↦ hew (h ▸ (joins_at hj).1)
      have hyw : y ≠ w := fun h ↦ hew (h ▸ (joins_at hj).2)
      obtain ⟨a, ha, hav⟩ := (hside _ hxw).1
      obtain ⟨b, hb, hbv⟩ := (hside _ hyw).2
      refine deletable_of hunit hG h5 hg0 hgs hj (by rw [hx]; norm_num) (fun h ↦ he (h ▸ ha)) hav
        (fun h ↦ he (h ▸ hb)) hbv fun S _ _ ↦ ?_
      have := hgS2 S
      rw [habs hx (by norm_num)]
      norm_num
      omega

end Oc
end FrankNonStrong
end GraphPuzzles
