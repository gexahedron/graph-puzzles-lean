module

public import GraphPuzzles.FrankNonStrong.StatementsRepair
public import GraphPuzzles.Core.Tactics
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# The shore `A` is bipartite: the argument on positions

The part of the proof of Lemma 5.23 that uses only the positions `1, …, 2k + 1`: the holed matching
`μ` with hole `h`, the pair `{l, s}`, and a colouring `τ` of the other positions `A₀` in which
consecutive positions and pairs of `μ` have different colours.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

/-- The data on positions in the proof of Lemma 5.23. -/
structure Pos (k : ℕ) (μ : ℕ → ℕ) (h l s : ℕ) (τ : ℕ → Bool) : Prop where
  holed : IsHoled k μ h
  test : PassesPathTest k μ
  evenH : Even h
  oddL : Odd l
  pair : μ l = s
  l1 : 2 < l
  l2 : l < 2 * k
  s1 : 2 < s
  s2 : s < 2 * k
  h1 : 2 < h
  h2 : h < 2 * k
  ls : l ≠ s ∧ l ≠ s + 1 ∧ s ≠ l + 1
  lh : l ≠ h ∧ l ≠ h + 1 ∧ h ≠ l + 1
  sh : s ≠ h ∧ s ≠ h + 1 ∧ h ≠ s + 1
  chord : ∀ x, 1 ≤ x → x ≤ 2 * k + 1 → x ≠ l → x ≠ s → x ≠ h → τ x ≠ τ (μ x)
  cons : ∀ x, 1 ≤ x → x + 1 ≤ 2 * k + 1 → x ≠ l → x ≠ s → x ≠ h → x + 1 ≠ l → x + 1 ≠ s →
    x + 1 ≠ h → τ x ≠ τ (x + 1)

/-- The matching `T_j^I`: neighbouring positions, and an involution. -/
theorem iv_spec {j x : ℕ} (hj : Odd j) (hx : 1 ≤ x) (hxj : x ≠ j) :
    1 ≤ ivPartner j x ∧ ivPartner j x ≠ j ∧ (ivPartner j x = x + 1 ∨ x = ivPartner j x + 1) ∧
      (∀ k, Odd k → x ≤ k → j ≤ k → ivPartner j x ≤ k) ∧ ivPartner j (ivPartner j x) = x := by
  obtain ⟨a, ha⟩ := hj
  have key : ∀ y, ivPartner j x = y → 1 ≤ y → y ≠ j → (y = x + 1 ∨ x = y + 1) →
      ivPartner j y = x → (∀ k, Odd k → x ≤ k → j ≤ k → y ≤ k) →
      1 ≤ ivPartner j x ∧ ivPartner j x ≠ j ∧ (ivPartner j x = x + 1 ∨ x = ivPartner j x + 1) ∧
      (∀ k, Odd k → x ≤ k → j ≤ k → ivPartner j x ≤ k) ∧ ivPartner j (ivPartner j x) = x := by
    rintro y rfl h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h5, h4⟩
  rcases Nat.even_or_odd' x with ⟨b, hb | hb⟩ <;> rcases Nat.lt_or_ge x j with h | h
  · refine key (x - 1) ?_ (by omega) (by omega) (by omega) ?_ (by intros; omega) <;>
    · unfold ivPartner; split_ifs <;> omega
  · refine key (x + 1) ?_ (by omega) (by omega) (by omega) ?_ ?_
    · unfold ivPartner; split_ifs <;> omega
    · unfold ivPartner; split_ifs <;> omega
    · rintro k ⟨c, hc⟩ _ _; omega
  · refine key (x + 1) ?_ (by omega) (by omega) (by omega) ?_ (by intros; omega)
    · unfold ivPartner; split_ifs <;> omega
    · unfold ivPartner; split_ifs <;> omega
  · refine key (x - 1) ?_ (by omega) (by omega) (by omega) ?_ (by intros; omega) <;>
    · unfold ivPartner; split_ifs <;> omega

/-- The path `Π_j` with its elementary properties. -/
theorem exists_path {k : ℕ} {μ : ℕ → ℕ} {h : ℕ} (hH : IsHoled k μ h) (hT : PassesPathTest k μ)
    {j : ℕ} (hj : Odd j) (h1 : 1 ≤ j) (h2 : j ≤ 2 * k + 1) :
    ∃ p : ℕ → ℕ, p 0 = j ∧ p (2 * k) = h ∧ (∀ i < 2 * k + 1, 1 ≤ p i ∧ p i ≤ 2 * k + 1) ∧
      (∀ a < 2 * k + 1, ∀ b < 2 * k + 1, p a = p b → a = b) ∧
      (∀ i, 2 * i + 1 < 2 * k + 1 → μ (p (2 * i)) = p (2 * i + 1)) ∧
      (∀ i, 2 * i + 2 < 2 * k + 1 → ivPartner j (p (2 * i + 1)) = p (2 * i + 2)) ∧
      (1 < j → ∃ i, 2 * i < 2 * k + 1 ∧ p (2 * i) = j - 1) ∧
      (j < 2 * k + 1 → ∃ i, 2 * i < 2 * k + 1 ∧ p (2 * i) = j + 1) := by
  obtain ⟨p, p0, ⟨himg, hD, hTp⟩, hl, e1, e2⟩ :=
    hT j (Finset.mem_Icc.mpr ⟨h1, h2⟩) (Nat.odd_iff.mp hj)
  have hcard : (Finset.Icc 1 (2 * k + 1)).card = 2 * k + 1 := by rw [Nat.card_Icc]; omega
  rw [hcard] at himg hD hTp
  have hmem : ∀ i < 2 * k + 1, p i ∈ Finset.Icc 1 (2 * k + 1) := fun i hi ↦ by
    rw [← himg]; exact Finset.mem_image_of_mem p (Finset.mem_range.mpr hi)
  have hinj := Finset.card_image_iff.mp (by rw [himg, hcard, Finset.card_range] :
    ((Finset.range (2 * k + 1)).image p).card = (Finset.range (2 * k + 1)).card)
  refine ⟨p, p0, (hH.2 _ (hmem _ (by omega))).mp hl, fun i hi ↦ Finset.mem_Icc.mp (hmem i hi),
    fun a ha b hb hab ↦ hinj (by simpa using ha) (by simpa using hb) hab, hD, hTp, e1, e2⟩

/-- Along a path on which the colour changes at every step, even indices have the same colour. -/
theorem even_same (f : ℕ → Bool) (a b : ℕ) (hf : ∀ i, 2 * a ≤ i → i + 1 < 2 * b → f i ≠ f (i + 1)) :
    ∀ i, a ≤ i → i < b → f (2 * i) = f (2 * a) := by
  intro i hai
  induction i, hai using Nat.le_induction with
  | base => exact fun _ ↦ rfl
  | succ i hi ih =>
    intro hb
    rw [← ih (by omega)]
    have h1 := hf (2 * i) (by omega) (by omega)
    have h2 := hf (2 * i + 1) (by omega) (by omega)
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    revert h1 h2
    cases f (2 * i) <;> cases f (2 * i + 1) <;> cases f (2 * i + 1 + 1) <;> simp

namespace Pos

variable {k : ℕ} {μ : ℕ → ℕ} {h l s : ℕ} {τ : ℕ → Bool}

theorem mu_mu (P : Pos k μ h l s τ) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * k + 1) :
    1 ≤ μ x ∧ μ x ≤ 2 * k + 1 ∧ μ (μ x) = x := by
  obtain ⟨a, b⟩ := P.holed.1 x (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  exact ⟨(Finset.mem_Icc.mp a).1, (Finset.mem_Icc.mp a).2, b⟩

theorem mu_h (P : Pos k μ h l s τ) : μ h = h :=
  (P.holed.2 h (Finset.mem_Icc.mpr ⟨by have := P.h1; omega, by have := P.h2; omega⟩)).mpr rfl

theorem mu_s (P : Pos k μ h l s τ) : μ s = l := by
  have := (P.mu_mu (x := l) (by have := P.l1; omega) (by have := P.l2; omega)).2.2
  rwa [P.pair] at this

/-- `μ` maps `A₀` to `A₀`. -/
theorem mu_zero (P : Pos k μ h l s τ) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * k + 1) (hl : x ≠ l)
    (hs : x ≠ s) (hh : x ≠ h) : μ x ≠ l ∧ μ x ≠ s ∧ μ x ≠ h ∧ μ x ≠ x := by
  have h3 := (P.mu_mu h1 h2).2.2
  refine ⟨fun h ↦ hs ?_, fun h ↦ hl ?_, fun h ↦ hh ?_, fun h ↦ hh ?_⟩
  · rw [← h3, h, P.pair]
  · rw [← h3, h, P.mu_s]
  · rw [← h3, h, P.mu_h]
  · exact (P.holed.2 x (Finset.mem_Icc.mpr ⟨h1, h2⟩)).mp h

theorem cons' (P : Pos k μ h l s τ) {x y : ℕ} (hxy : y = x + 1 ∨ x = y + 1) (h1 : 1 ≤ x)
    (h2 : x ≤ 2 * k + 1) (h1' : 1 ≤ y) (h2' : y ≤ 2 * k + 1) (hl : x ≠ l) (hs : x ≠ s) (hh : x ≠ h)
    (hl' : y ≠ l) (hs' : y ≠ s) (hh' : y ≠ h) : τ x ≠ τ y := by
  rcases hxy with rfl | rfl
  · exact P.cons x h1 h2' hl hs hh hl' hs' hh'
  · exact (P.cons y h1' h2 hl' hs' hh' hl hs hh).symm

/-- The two neighbours of `l` have the same colour. -/
theorem nbrs_l (P : Pos k μ h l s τ) : τ (l - 1) = τ (l + 1) := by
  have hl1 := P.l1
  have hl2 := P.l2
  have hlh := P.lh
  obtain ⟨p, p0, pk, pm, pi, pD, pT, e1, e2⟩ :=
    exists_path P.holed P.test P.oddL (by omega) (by omega)
  have p1 : p 1 = s := by
    have := pD 0 (by omega)
    rw [Nat.mul_zero, p0, P.pair] at this
    exact this.symm
  have hz : ∀ i, 2 ≤ i → i < 2 * k → p i ≠ l ∧ p i ≠ s ∧ p i ≠ h := by
    intro i h2 hi
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := pi i (by omega) 0 (by omega) (h.trans p0.symm); omega
    · have := pi i (by omega) 1 (by omega) (h.trans p1.symm); omega
    · have := pi i (by omega) (2 * k) (by omega) (h.trans pk.symm); omega
  have halt : ∀ i, 2 * 1 ≤ i → i + 1 < 2 * k → τ (p i) ≠ τ (p (i + 1)) := by
    intro i h2 hi
    obtain ⟨a1, a2, a3⟩ := hz i h2 (by omega)
    obtain ⟨b1, b2, b3⟩ := hz (i + 1) (by omega) hi
    obtain ⟨c1, c2⟩ := pm i (by omega)
    obtain ⟨d1, d2⟩ := pm (i + 1) (by omega)
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [← pD m (by omega)]
      exact P.chord _ c1 c2 a1 a2 a3
    · have h3 := pT m (by omega)
      have h4 := (iv_spec P.oddL c1 a1).2.2.1
      rw [h3] at h4
      exact P.cons' h4 c1 c2 d1 d2 a1 a2 a3 b1 b2 b3
  have hs := even_same (fun i ↦ τ (p i)) 1 k halt
  have hidx : ∀ i, 2 * i < 2 * k + 1 → p (2 * i) ≠ l → p (2 * i) ≠ h → 1 ≤ i ∧ i < k := by
    intro i hi h1 h2
    constructor
    · by_contra h
      have : i = 0 := by omega
      subst this
      exact h1 p0
    · by_contra h
      have : i = k := by omega
      subst this
      exact h2 pk
  obtain ⟨a, ha, ha'⟩ := e1 (by omega)
  obtain ⟨b, hb, hb'⟩ := e2 (by omega)
  obtain ⟨a1, a2⟩ := hidx a ha (by omega) (by omega)
  obtain ⟨b1, b2⟩ := hidx b hb (by omega) (by omega)
  have h1 := hs a a1 a2
  have h2 := hs b b1 b2
  simp only [ha', hb'] at h1 h2
  exact h1.trans h2.symm

/-- The elements paired with `l` and `s` in `T_j^I` have the same colour, if `j` and a neighbour of
`j` are in `A₀` and at even distance on `Π_j`. -/
theorem partners (P : Pos k μ h l s τ) {j b : ℕ} (hj : Odd j) (h1 : 1 ≤ j) (h2 : j ≤ 2 * k + 1)
    (jl : j ≠ l) (js : j ≠ s) (jh : j ≠ h) (hb : b = j + 1 ∨ j = b + 1) (b1 : 1 ≤ b)
    (b2 : b ≤ 2 * k + 1) (bl : b ≠ l) (bs : b ≠ s) (bh : b ≠ h) :
    τ (ivPartner j l) = τ (ivPartner j s) := by
  have hl1 := P.l1
  have hl2 := P.l2
  have hs1 := P.s1
  have hs2 := P.s2
  have hls := P.ls
  have hlh := P.lh
  have hsh := P.sh
  obtain ⟨l1, l2, l3, l4, l5⟩ := iv_spec hj (x := l) (by omega) jl.symm
  obtain ⟨s1, s2, s3, s4, s5⟩ := iv_spec hj (x := s) (by omega) js.symm
  have t1 : ivPartner j l ≠ l := by omega
  have t2 : ivPartner j l ≠ s := by omega
  have t3 : ivPartner j s ≠ l := by omega
  have t4 : ivPartner j s ≠ s := by omega
  obtain ⟨p, p0, pk, pm, pi, pD, pT, e1, e2⟩ := exists_path P.holed P.test hj h1 h2
  by_contra hne
  let τ' : ℕ → Bool := fun x ↦ if x = l then !τ (ivPartner j l) else if x = s then
    !τ (ivPartner j s) else τ x
  have hτ : ∀ x, x ≠ l → x ≠ s → τ' x = τ x := fun x a b ↦ by simp only [τ', a, b, ↓reduceIte]
  have hτl : τ' l = !τ (ivPartner j l) := by simp only [τ', ↓reduceIte]
  have hτs : τ' s = !τ (ivPartner j s) := by simp only [τ', Ne.symm hls.1, ↓reduceIte]
  have hz : ∀ i, i < 2 * k → p i ≠ h := by
    intro i hi h
    have := pi i (by omega) (2 * k) (by omega) (h.trans pk.symm); omega
  have halt : ∀ i, 2 * 0 ≤ i → i + 1 < 2 * k → τ' (p i) ≠ τ' (p (i + 1)) := by
    intro i _ hi
    have a3 := hz i (by omega)
    have b3 := hz (i + 1) hi
    obtain ⟨c1, c2⟩ := pm i (by omega)
    obtain ⟨d1, d2⟩ := pm (i + 1) (by omega)
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [← pD m (by omega)]
      by_cases a1 : p (2 * m) = l
      · rw [a1, P.pair, hτl, hτs]
        simpa using hne
      · by_cases a2 : p (2 * m) = s
        · rw [a2, P.mu_s, hτl, hτs]
          simpa using Ne.symm hne
        · obtain ⟨m1, m2, -, -⟩ := P.mu_zero c1 c2 a1 a2 a3
          rw [hτ _ a1 a2, hτ _ m1 m2]
          exact P.chord _ c1 c2 a1 a2 a3
    · have h3 := pT m (by omega)
      have hpj : p (2 * m + 1) ≠ j := fun h ↦ by
        have := pi (2 * m + 1) (by omega) 0 (by omega) (h.trans p0.symm); omega
      obtain ⟨-, -, h4, -, h5⟩ := iv_spec hj c1 hpj
      rw [← h3]
      rw [← h3] at b3 d1 d2
      by_cases a1 : p (2 * m + 1) = l
      · rw [a1, hτl, hτ _ t1 t2]
        cases τ (ivPartner j l) <;> simp
      · by_cases a2 : p (2 * m + 1) = s
        · rw [a2, hτs, hτ _ t3 t4]
          cases τ (ivPartner j s) <;> simp
        · by_cases n1 : ivPartner j (p (2 * m + 1)) = l
          · rw [n1] at h5
            rw [n1, hτl, h5, hτ _ a1 a2]
            cases τ (p (2 * m + 1)) <;> simp
          · by_cases n2 : ivPartner j (p (2 * m + 1)) = s
            · rw [n2] at h5
              rw [n2, hτs, h5, hτ _ a1 a2]
              cases τ (p (2 * m + 1)) <;> simp
            · rw [hτ _ a1 a2, hτ _ n1 n2]
              exact P.cons' h4 c1 c2 d1 d2 a1 a2 a3 n1 n2 b3
  have hs := even_same (fun i ↦ τ' (p i)) 0 k halt
  obtain ⟨i, hi, hpi⟩ : ∃ i, 2 * i < 2 * k + 1 ∧ p (2 * i) = b := by
    rcases hb with hb | hb
    · obtain ⟨i, hi, h⟩ := e2 (by omega)
      exact ⟨i, hi, h.trans hb.symm⟩
    · obtain ⟨i, hi, h⟩ := e1 (by omega)
      exact ⟨i, hi, by omega⟩
  have hik : i < k := by
    by_contra h
    have : i = k := by omega
    subst this
    exact bh (hpi.symm.trans pk)
  have h3 := hs i (by omega) hik
  simp only [hpi, Nat.mul_zero, p0, hτ _ bl bs, hτ _ jl js] at h3
  exact P.cons' hb h1 h2 b1 b2 jl js jh bl bs bh h3.symm

/-- All neighbours of `l` and `s` have the same colour. -/
theorem all_nbrs (P : Pos k μ h l s τ) :
    τ (l + 1) = τ (l - 1) ∧ τ (s - 1) = τ (l - 1) ∧ τ (s + 1) = τ (l - 1) := by
  have hl1 := P.l1
  have hl2 := P.l2
  have hs1 := P.s1
  have hs2 := P.s2
  have hh1 := P.h1
  have hh2 := P.h2
  obtain ⟨a, ha⟩ := P.oddL
  have h0 := P.nbrs_l
  have h1 := P.partners (j := 1) (b := 2) odd_one le_rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := P.partners (j := 2 * k + 1) (b := 2 * k) ⟨k, rfl⟩ (by omega) le_rfl (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e1 : ivPartner 1 l = l - 1 := by unfold ivPartner; split_ifs <;> omega
  have e2 : ivPartner (2 * k + 1) l = l + 1 := by unfold ivPartner; split_ifs <;> omega
  rw [e1] at h1
  rw [e2] at h2
  rcases Nat.even_or_odd' s with ⟨b, hb | hb⟩
  · have e3 : ivPartner 1 s = s + 1 := by unfold ivPartner; split_ifs <;> omega
    have e4 : ivPartner (2 * k + 1) s = s - 1 := by unfold ivPartner; split_ifs <;> omega
    rw [e3] at h1
    rw [e4] at h2
    exact ⟨h0.symm, h2.symm.trans h0.symm, h1.symm⟩
  · have e3 : ivPartner 1 s = s - 1 := by unfold ivPartner; split_ifs <;> omega
    have e4 : ivPartner (2 * k + 1) s = s + 1 := by unfold ivPartner; split_ifs <;> omega
    rw [e3] at h1
    rw [e4] at h2
    exact ⟨h0.symm, h1.symm, h2.symm.trans h0.symm⟩

end Pos

/-- The sum of an alternating sequence with an odd number of terms is its first and its last
term. -/
theorem alt_sum (f : ℕ → ℤ) (a m : ℕ) (hf : ∀ i < 2 * m, f (a + i + 1) = -f (a + i)) :
    ∑ i ∈ Finset.range (2 * m + 1), f (a + i) = f a ∧ f (a + 2 * m) = f a := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (by omega)
    have h3 := hf (2 * m) (by omega)
    have h4 := hf (2 * m + 1) (by omega)
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, h1]
    rw [show a + 2 * m + 1 = a + (2 * m + 1) by omega] at h3
    rw [show a + (2 * m + 1) + 1 = a + (2 * m + 1 + 1) by omega] at h4
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    constructor <;> linarith

/-- **"Extending the colouring"** in the proof of Lemma 5.23. -/
theorem Pos.extend {k : ℕ} {μ : ℕ → ℕ} {h l s : ℕ} {τ : ℕ → Bool} (P : Pos k μ h l s τ) :
    ∃ χ : ℕ → Bool, (∀ x, 1 ≤ x → x + 1 ≤ 2 * k + 1 → χ x ≠ χ (x + 1)) ∧
      ∀ x, x ≠ l → x ≠ s → x ≠ h → χ x = τ x := by
  have hl1 := P.l1
  have hl2 := P.l2
  have hs1 := P.s1
  have hs2 := P.s2
  have hh1 := P.h1
  have hh2 := P.h2
  have hls := P.ls
  have hlh := P.lh
  have hsh := P.sh
  obtain ⟨n1, n2, n3⟩ := P.all_nbrs
  set c := τ (l - 1) with hc
  let χ : ℕ → Bool := fun x ↦ if x = l ∨ x = s then !c else if x = h then c else τ x
  have hχ : ∀ x, x ≠ l → x ≠ s → x ≠ h → χ x = τ x := fun x a b d ↦ by
    simp only [χ, a, b, d, or_self, ↓reduceIte]
  have hχl : χ l = !c := by simp only [χ, true_or, ↓reduceIte]
  have hχs : χ s = !c := by simp only [χ, or_true, ↓reduceIte]
  have hcc : ∀ {a b : Bool}, a = b → (!b) ≠ a := by rintro a b rfl; cases a <;> simp
  -- consecutive positions other than `h`
  have hcons : ∀ x, 1 ≤ x → x + 1 ≤ 2 * k + 1 → x ≠ h → x + 1 ≠ h → χ x ≠ χ (x + 1) := by
    intro x h1 h2 h3 h4
    by_cases a1 : x = l
    · subst a1
      rw [hχl, hχ _ (by omega) (by omega) h4]
      exact hcc n1
    by_cases a2 : x = s
    · subst a2
      rw [hχs, hχ _ (by omega) (by omega) h4]
      exact hcc n3
    by_cases a3 : x + 1 = l
    · rw [a3, hχl, hχ _ a1 a2 h3]
      have : x = l - 1 := by omega
      exact (hcc (by rw [this])).symm
    by_cases a4 : x + 1 = s
    · rw [a4, hχs, hχ _ a1 a2 h3]
      have : x = s - 1 := by omega
      exact (hcc (by rw [this]; exact n2)).symm
    rw [hχ _ a1 a2 h3, hχ _ a3 a4 h4]
    exact P.cons x h1 h2 a1 a2 h3 a3 a4 h4
  let f : ℕ → ℤ := fun x ↦ if x = h then 0 else if χ x = c then -1 else 1
  have hf : ∀ x, x ≠ h → f x = if χ x = c then -1 else 1 := fun x a ↦ by
    simp only [f, a, ↓reduceIte]
  have hneg : ∀ {x y : ℕ}, x ≠ h → y ≠ h → χ x ≠ χ y → f y = -f x := by
    intro x y a b h1
    rw [hf _ a, hf _ b]
    revert h1
    cases χ x <;> cases χ y <;> cases c <;> simp
  obtain ⟨a, ha⟩ := P.evenH
  -- the sum over the first interval, over the second, and over all positions
  have s1 := alt_sum f 1 (a - 1) fun i hi ↦ hneg (by omega) (by omega)
    (hcons (1 + i) (by omega) (by omega) (by omega) (by omega))
  have s2 := alt_sum f (h + 1) (k - a) fun i hi ↦ hneg (by omega) (by omega)
    (hcons (h + 1 + i) (by omega) (by omega) (by omega) (by omega))
  have htot : ∑ i ∈ Finset.range (2 * k + 1), f (1 + i) = f (h - 1) + f (h + 1) := by
    rw [show 2 * k + 1 = 2 * (a - 1) + 1 + (1 + (2 * (k - a) + 1)) by omega, Finset.sum_range_add,
      s1.1, Finset.sum_range_add]
    have e1 : ∀ i, 1 + (2 * (a - 1) + 1 + (1 + i)) = h + 1 + i := fun i ↦ by omega
    simp only [e1, s2.1]
    have e2 : 1 + 2 * (a - 1) = h - 1 := by omega
    rw [← s1.2, e2]
    have e3 : 1 + (2 * (a - 1) + 1 + 0) = h := by omega
    have e4 : f h = 0 := by simp only [f, ↓reduceIte]
    rw [Finset.sum_range_one, e3, e4]
    ring
  have hsum : ∑ x ∈ Finset.Icc 1 (2 * k + 1), f x = 2 := by
    have hzero : ∑ x ∈ (Finset.Icc 1 (2 * k + 1)).filter (fun x ↦ x ≠ l ∧ x ≠ s ∧ x ≠ h), f x =
        0 := by
      refine Finset.sum_involution (fun x _ ↦ μ x) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp hx
        obtain ⟨h1, h1'⟩ := Finset.mem_Icc.mp h1
        obtain ⟨m1, m2, m3, -⟩ := P.mu_zero h1 h1' h2 h3 h4
        rw [hneg h4 m3 (by
          rw [hχ _ h2 h3 h4, hχ _ m1 m2 m3]; exact P.chord x h1 h1' h2 h3 h4)]
        ring
      · intro x hx _
        obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp hx
        obtain ⟨h1, h1'⟩ := Finset.mem_Icc.mp h1
        exact (P.mu_zero h1 h1' h2 h3 h4).2.2.2
      · intro x hx
        obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp hx
        obtain ⟨h1, h1'⟩ := Finset.mem_Icc.mp h1
        obtain ⟨m1, m2, m3, -⟩ := P.mu_zero h1 h1' h2 h3 h4
        obtain ⟨k1, k2, -⟩ := P.mu_mu h1 h1'
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨k1, k2⟩, m1, m2, m3⟩
      · intro x hx
        obtain ⟨h1, -⟩ := Finset.mem_filter.mp hx
        obtain ⟨h1, h1'⟩ := Finset.mem_Icc.mp h1
        exact (P.mu_mu h1 h1').2.2
    have hset : Finset.Icc 1 (2 * k + 1) = insert l (insert s (insert h
        ((Finset.Icc 1 (2 * k + 1)).filter (fun x ↦ x ≠ l ∧ x ≠ s ∧ x ≠ h)))) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp [hls.1, hlh.1]), Finset.sum_insert (by simp [hsh.1]),
      Finset.sum_insert (by simp), hzero, hf l hlh.1, hf s hsh.1, hχl, hχs]
    simp [f]
  have hsum' : ∑ i ∈ Finset.range (2 * k + 1), f (1 + i) = 2 := by
    rw [← hsum]
    refine Finset.sum_nbij' (fun i ↦ 1 + i) (fun x ↦ x - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x hx
      have := Finset.mem_Icc.mp hx
      exact Finset.mem_range.mpr (by omega)
    · intro i _; omega
    · intro x hx
      have := Finset.mem_Icc.mp hx
      omega
    · intro i _; rfl
  rw [hsum'] at htot
  have hv : ∀ x, x ≠ h → f x = 1 → χ x ≠ c := by
    intro x a h1 h2
    rw [hf x a] at h1
    simp [h2] at h1
  have hle : ∀ x, f x ≤ 1 := by intro x; simp only [f]; split_ifs <;> norm_num
  have hlow := hv (h - 1) (by omega) (by have := hle (h - 1); have := hle (h + 1); omega)
  have hhigh := hv (h + 1) (by omega) (by have := hle (h - 1); have := hle (h + 1); omega)
  have hχh : χ h = c := by
    simp only [χ, Ne.symm hlh.1, Ne.symm hsh.1, or_self, ↓reduceIte]
  refine ⟨χ, fun x h1 h2 ↦ ?_, hχ⟩
  by_cases a1 : x = h
  · subst a1
    rw [hχh]; exact hhigh.symm
  by_cases a2 : x + 1 = h
  · rw [a2, hχh]
    have : x = h - 1 := by omega
    rw [this]; exact hlow
  exact hcons x h1 h2 a1 a2

end Repair
end FrankNonStrong
end GraphPuzzles
