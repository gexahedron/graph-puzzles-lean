module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Lemma 5.1: strips of length `m` over which jumps and through quadruples extend
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Easy

/-! ## Arithmetic in `𝔽₅` -/

/-- The sign `-1` if the two bits differ and `1` otherwise. -/
def sU (c c' : Bool) : ℤˣ := if c = c' then 1 else -1

theorem sg_mul (u v : ℤˣ) : sg (u * v) = sg u * sg v := by simp [sg]

theorem sg_sq (u : ℤˣ) : sg u * sg u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem hh_even {m : ℕ} (h : Even m) (c : Bool) : hh m c = hh 0 c := by
  simp [hh, h.neg_one_pow]

theorem hh_odd {m : ℕ} (h : Odd m) (c : Bool) : hh m c = hh 1 c := by
  simp [hh, h.neg_one_pow]

theorem pair_odd : ∀ a a' : ZMod 5, a ≠ 0 → a' ≠ 0 → a' ≠ a →
    ∃ c c' : Bool, (c && c') = false ∧ a = sg (sU c c') * (a' - a) * hh 0 c ∧
      a' = sg (sU c c') * (a' - a) * hh 1 c' := by
  decide +kernel

theorem pair_even : ∀ a a' : ZMod 5, a ≠ 0 → a' ≠ 0 → a' ≠ a → a' ≠ -a →
    ∃ p : Bool, a = sg (sU p false) * (3 * (a' - a)) * hh 0 p ∧
      a' = sg (sU p false) * (3 * (a' - a)) * hh 0 (!p) := by
  decide +kernel

theorem through_pair : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
    a = 3 * a * hh 0 false ∧
      ∃ s e : Bool, b = sg (sU s false) * (3 * a) * hh 0 e := by
  decide +kernel

/-! ## The bits with a given multiplier -/

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- The function `t` with multiplier `lam`. -/
def bits (lam : ℤˣ) (i : ι) : Bool :=
  decide (Odd (T.rkA i + T.rkB i + if T.ρ i ≠ lam then 1 else 0))

theorem hasMult_bits (lam : ℤˣ) : T.HasMult (bits T lam) lam := by
  intro i _
  simp only [bits, decide_eq_true_eq]

theorem card_labels : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup

theorem mem_labels {i : ι} : i ∈ T.labels ↔ i ∈ T.α := List.mem_toFinset

theorem labels_isBlockAt (h : 1 ≤ T.len) : T.IsBlockAt T.labels 0 0 := by
  have hc := card_labels T
  have hA : T.α.length = T.len := rfl
  have hB : T.β.length = T.len := T.perm.length_eq.symm
  refine ⟨Finset.card_pos.mp (by omega), by omega, by omega, ?_, ?_⟩
  · rw [Strip.segA, hc, List.drop_zero, ← hA, List.take_length]; rfl
  · rw [Strip.segB, hc, List.drop_zero, ← hB, List.take_length]
    exact (List.toFinset_eq_of_perm _ _ T.perm).symm

/-- Equation (5.1). -/
theorem tOdd_labels (hS : BlockSumStatement) (h : 1 ≤ T.len) {t : ι → Bool} {lam : ℤˣ}
    (ht : T.HasMult t lam) :
    Strip.tOdd t T.labels ↔ Odd (T.labels.filter fun i ↦ T.ρ i ≠ lam).card := by
  have := hS ι T t lam T.labels 0 0 ht (labels_isBlockAt T h)
  simpa using this

theorem card_ne_add (τ : ℤˣ) :
    (T.ratioClass τ).card + (T.labels.filter fun i ↦ T.ρ i ≠ τ).card = T.len := by
  rw [← card_labels T]
  exact Finset.card_filter_add_card_filter_not (s := T.labels) (fun i ↦ T.ρ i = τ)

theorem units_ne_neg (u τ : ℤˣ) : u ≠ -τ ↔ u = τ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or τ with rfl | rfl <;> decide

theorem card_ne_neg (τ : ℤˣ) :
    (T.labels.filter fun i ↦ T.ρ i ≠ -τ).card = (T.ratioClass τ).card := by
  simp only [units_ne_neg]; rfl

/-- If `m` and one ratio class are even, the sum of all bits is even for both multipliers. -/
theorem not_tOdd_of_even (hS : BlockSumStatement) (h : 1 ≤ T.len) (hm : Even T.len)
    (h1 : Even (T.ratioClass 1).card) {t : ι → Bool} {lam : ℤˣ} (ht : T.HasMult t lam) :
    ¬ Strip.tOdd t T.labels := by
  rw [tOdd_labels T hS h ht]
  rcases Int.units_eq_one_or lam with rfl | rfl
  · have := card_ne_add T 1
    grind
  · rw [card_ne_neg]; grind

/-! ## Obstructions for primitive and constant strips -/

section Obstruction

variable {T} {t : ι → Bool} {lam : ℤˣ} {c c' e e' : Bool} {𝒥 : Finset (Finset ι)}
  {sα sβ : ι → Bool}

/-- The set of all labels is not a block of an obstruction if some end is selected. -/
theorem labels_notMem (h : 1 ≤ T.len) (hO : T.IsObstruction t c c' e e' 𝒥 sα sβ)
    (hQ : (c || c' || e || e') = true) : T.labels ∉ 𝒥 := by
  intro hJ
  have hz := (hO.O1 _ hJ).2
  have hA : T.α ≠ [] := by
    intro h0; simp [Strip.len, h0] at h
  have hB : T.β ≠ [] := by
    intro h0; exact hA (List.perm_nil.mp (h0 ▸ T.perm))
  have e1 := hO.O3A.1 _ (List.head?_eq_some_head hA)
  have e2 := hO.O3A.2 _ (List.getLast?_eq_some_getLast hA)
  have e3 := hO.O3B.1 _ (List.head?_eq_some_head hB)
  have e4 := hO.O3B.2 _ (List.getLast?_eq_some_getLast hB)
  rw [(hz _ ((mem_labels T).2 (List.head_mem hA))).1] at e1
  rw [(hz _ ((mem_labels T).2 (List.getLast_mem hA))).1] at e2
  rw [(hz _ ((mem_labels T).2 (T.perm.mem_iff.2 (List.head_mem hB)))).2] at e3
  rw [(hz _ ((mem_labels T).2 (T.perm.mem_iff.2 (List.getLast_mem hB)))).2] at e4
  subst e1 e2 e3 e4
  simp at hQ

theorem block_subset {J : Finset ι} (hJ : T.IsBlock J) : J ⊆ T.labels := by
  obtain ⟨p, q, _, _, _, h, _⟩ := hJ
  intro i hi
  rw [← h, List.mem_toFinset] at hi
  exact (mem_labels T).2 (List.mem_of_mem_drop (List.mem_of_mem_take hi))

/-- An obstruction of a primitive strip has no blocks if some end is selected. -/
theorem blocks_empty (h : 1 ≤ T.len) (hO : T.IsObstruction t c c' e e' 𝒥 sα sβ)
    (hQ : (c || c' || e || e') = true) (hP : T.IsPrimitive) : 𝒥 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro J hJ
  obtain ⟨hb, h2⟩ := hO.blocks J hJ
  rcases hP J hb with h1 | h1
  · omega
  · have : J = T.labels :=
      Finset.eq_of_subset_of_card_le (block_subset hb) (by rw [card_labels, h1])
    exact labels_notMem h hO hQ (this ▸ hJ)

/-- All blocks of an obstruction of a constant strip have odd size. -/
theorem blocks_odd_of_constant (hS : BlockSumStatement) (ht : T.HasMult t lam)
    (hO : T.IsObstruction t c c' e e' 𝒥 sα sβ) (hC : T.IsConstant) :
    ∀ J ∈ 𝒥, Odd J.card := by
  intro J hJ
  obtain ⟨τ, hτ⟩ := hC
  obtain ⟨hb, _⟩ := hO.blocks J hJ
  have hsub := block_subset hb
  obtain ⟨p, q, hpq⟩ := hb
  have h1 := (hS ι T t lam J p q ht hpq).1 (hO.O1 J hJ).1
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have hf : Even (J.filter fun i ↦ T.ρ i ≠ lam).card := by
    by_cases hl : τ = lam
    · rw [Finset.filter_false_of_mem]
      · simp
      · intro i hi
        simp [hτ i ((mem_labels T).1 (hsub hi)), hl]
    · rw [Finset.filter_true_of_mem]
      · exact hodd
      · intro i hi
        rw [hτ i ((mem_labels T).1 (hsub hi))]; exact hl
  exact Nat.not_odd_iff_even.2 ((hodd.mul_right _).add hf) h1

theorem blocks_odd (hS : BlockSumStatement) (h : 1 ≤ T.len) (ht : T.HasMult t lam)
    (hO : T.IsObstruction t c c' e e' 𝒥 sα sβ) (hQ : (c || c' || e || e') = true)
    (hPC : T.IsPrimitive ∨ T.IsConstant) : ∀ J ∈ 𝒥, Odd J.card := by
  rcases hPC with hP | hC
  · simp [blocks_empty h hO hQ hP]
  · exact blocks_odd_of_constant hS ht hO hC

/-- Both compressed rows have a number of entries of the parity of `m`. -/
theorem parity_len (hAlt : AltStatement) (hPos : PosStatement) (h : 1 ≤ T.len)
    (hO : T.IsObstruction t c c' e e' 𝒥 sα sβ) (hJ : ∀ J ∈ 𝒥, Odd J.card) :
    (Odd T.len ↔ c = c') ∧ (Odd T.len ↔ e = e') := by
  obtain ⟨-, -, h1, h2⟩ := hAlt ι T t c c' e e' 𝒥 sα sβ h hO
  obtain ⟨-, h3, h4⟩ := hPos ι T 𝒥 (fun J hJ ↦ (hO.blocks J hJ).1) hO.disjoint
  have h0 : (𝒥.filter fun J ↦ Even J.card) = ∅ :=
    Finset.filter_false_of_mem fun J hJ' ↦ Nat.not_even_iff_odd.2 (hJ J hJ')
  rw [h0, Finset.card_empty, Nat.add_zero] at h3 h4
  rw [← h1, ← h2, Nat.odd_iff, Nat.odd_iff, Nat.odd_iff, h3, h4]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Outside the blocks, `s_α` and `s_β` are given by the parities of the ranks. -/
theorem s_eq (hAlt : AltStatement) (hPos : PosStatement) (h : 1 ≤ T.len)
    (hO : T.IsObstruction t c c' e e' 𝒥 sα sβ) (hJ : ∀ J ∈ 𝒥, Odd J.card) {i : ι}
    (hi : i ∈ T.α) (hiJ : ∀ J ∈ 𝒥, i ∉ J) :
    sα i = (c != decide (Odd (T.rkA i))) ∧ sβ i = (e != decide (Odd (T.rkB i))) := by
  obtain ⟨h1, h2, -, -⟩ := hAlt ι T t c c' e e' 𝒥 sα sβ h hO
  obtain ⟨h3, -, -⟩ := hPos ι T 𝒥 (fun J hJ ↦ (hO.blocks J hJ).1) hO.disjoint
  obtain ⟨h3, h4⟩ := h3 i hi hiJ
  have h0 : ∀ P : Finset ι → Prop, ∀ [DecidablePred fun J ↦ Even J.card ∧ P J],
      (𝒥.filter fun J ↦ Even J.card ∧ P J) = ∅ := fun P _ ↦
    Finset.filter_false_of_mem fun J hJ' hh ↦ Nat.not_even_iff_odd.2 (hJ J hJ') hh.1
  rw [h0, Finset.card_empty, Nat.add_zero] at h3 h4
  rw [h1 i hi hiJ, h2 i hi hiJ]
  simp only [Nat.odd_iff, h3, h4, and_self]

end Obstruction

/-! ## Lemma 5.1 (c) -/

theorem easyCStatement (hE : EncodeStatement) (hS : BlockSumStatement) (hA : FourAStatement) :
    EasyCStatement := by
  intro ι _ T hm h1
  have hle : (T.ratioClass 1).card ≤ T.len := by have := card_ne_add T 1; omega
  have h2 : 2 ≤ T.len := by grind
  have hodd : ∀ lam : ℤˣ, Strip.tOdd (bits T lam) T.labels := by
    intro lam
    rw [tOdd_labels T hS (by omega) (hasMult_bits T lam)]
    rcases Int.units_eq_one_or lam with rfl | rfl
    · have := card_ne_add T 1
      grind
    · rwa [card_ne_neg]
  constructor
  · have hM := hA ι T (bits T 1) true false false false h2 (by decide)
      (iff_of_true (by decide) (hodd 1))
    have := hE ι T _ 3 1 _ _ _ _ h2 (by decide) (hasMult_bits T 1) hM
    rw [hh_even hm] at this
    convert this using 1 <;> decide
  · have hM := hA ι T (bits T (-1)) false true false false h2 (by decide)
      (iff_of_true (by decide) (hodd (-1)))
    have := hE ι T _ 2 (-1) _ _ _ _ h2 (by decide) (hasMult_bits T (-1)) hM
    rw [hh_even hm, hh_even hm] at this
    convert this using 1 <;> decide

/-! ## Lemma 5.1 (a) -/

/-- A jump of ratio `ρ i` extends over the strip with the single label `i`. -/
theorem extends_of_len_one (h : T.len = 1) {τ : ℤˣ} (hτ : ∀ i ∈ T.α, T.ρ i = τ)
    {a a' b b' : ZMod 5} (hj : IsJump τ a a' b b') : T.Extends a a' b b' := by
  obtain ⟨ha, ha', hb, hb', hne, hr⟩ := hj
  have hB : T.β.length = 1 := T.perm.length_eq.symm.trans h
  have hkA : ∀ i ∈ T.α, T.rkA i = 0 := fun i hi ↦ by
    have : T.α.idxOf i < T.α.length := List.idxOf_lt_length_iff.2 hi
    have h' : T.α.length = 1 := h
    unfold Strip.rkA; omega
  have hkB : ∀ i ∈ T.α, T.rkB i = 0 := fun i hi ↦ by
    have : T.β.idxOf i < T.β.length := List.idxOf_lt_length_iff.2 (T.perm.mem_iff.1 hi)
    unfold Strip.rkB; omega
  refine ⟨fun j ↦ if j = 0 then a else a', fun j ↦ if j = 0 then b else b', ⟨?_, ?_, ?_, ?_⟩,
    by simp, by simp [h], by simp, by simp [h]⟩
  · intro j _; split_ifs <;> assumption
  · intro j _; split_ifs <;> assumption
  · intro i hi; simpa [hkA i hi, hkB i hi, hτ i hi] using hr
  · intro i hi; simpa [hkA i hi] using hne

theorem easyAStatement (hE : EncodeStatement) (hS : BlockSumStatement) (hA : FourAStatement)
    (hB : FourBStatement) (hAlt : AltStatement) (hPos : PosStatement) : EasyAStatement := by
  intro ι _ T τ hm hPC hτ a a' b b' hj
  have hsum := card_ne_add T τ
  by_cases h1 : T.len = 1
  · refine extends_of_len_one T h1 (fun i hi ↦ ?_) hj
    have h0 : (T.labels.filter fun i ↦ T.ρ i ≠ τ).card = 0 := by grind
    by_contra hne
    exact Finset.notMem_empty i
      (Finset.card_eq_zero.1 h0 ▸ Finset.mem_filter.2 ⟨(mem_labels T).2 hi, hne⟩)
  have h2 : 2 ≤ T.len := by grind
  obtain ⟨ha, ha', hb, hb', hne, hr⟩ := hj
  have hne' : b' ≠ b := by
    intro h
    rw [h, sub_self] at hr
    have h5 : ∀ d : ZMod 5, 0 = sg τ * d → d = 0 := by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> decide
    exact hne (sub_eq_zero.1 (h5 _ hr))
  obtain ⟨c, c', hcc, e1, e2⟩ := pair_odd a a' ha ha' hne
  obtain ⟨e, e', hee, e3, e4⟩ := pair_odd b b' hb hb' hne'
  let lam : ℤˣ := τ * sU c c' * sU e e'
  have hd : sg (sU c c') * (a' - a) ≠ 0 := by
    intro h; rw [h, zero_mul] at e1; exact ha e1
  have hd' : sg (sU e e') * (b' - b) = sg lam * (sg (sU c c') * (a' - a)) := by
    rw [hr, sg_mul, sg_mul]
    linear_combination (-(sg τ * sg (sU e e') * (a' - a))) * sg_sq (sU c c')
  have ht := hasMult_bits T lam
  have hpar : Odd (bcount c c' e e') ↔ Strip.tOdd (bits T lam) T.labels := by
    rw [tOdd_labels T hS (by omega) ht]
    have hl : (Odd (bcount c c' e e') ∧ lam = -τ) ∨ (¬ Odd (bcount c c' e e') ∧ lam = τ) := by
      revert hcc hee
      simp only [lam]
      cases c <;> cases c' <;> cases e <;> cases e' <;> simp [sU, bcount]
    rcases hl with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h', card_ne_neg]; exact iff_of_true h hτ
    · rw [h']; exact iff_of_false h (by grind)
  have hM : T.HasPM (bits T lam) (T.endSet c c' e e') := by
    by_cases hQ : bcount c c' e e' ≤ 1
    · exact hA ι T _ _ _ _ _ h2 hQ hpar
    · have hQ2 : bcount c c' e e' = 2 ∧ c ≠ c' ∧ (c || c' || e || e') = true := by
        revert hcc hee hQ
        cases c <;> cases c' <;> cases e <;> cases e' <;> decide
      obtain ⟨hQ2, hcne, hQ1⟩ := hQ2
      by_contra hM
      obtain ⟨𝒥, sα, sβ, hO⟩ := hB ι T _ _ _ _ _ h2 hQ2
        (fun h ↦ by have := hpar.2 h; rw [hQ2] at this; exact absurd this (by decide)) hM
      have hJ := blocks_odd hS (by omega) ht hO hQ1 hPC
      exact hcne ((parity_len hAlt hPos (by omega) hO hJ).1.1 hm)
  have := hE ι T _ _ lam _ _ _ _ h2 hd ht hM
  rwa [hh_odd hm, hh_odd hm, ← hd', ← e1, ← e2, ← e3, ← e4] at this

/-! ## Lemma 5.1 (b) -/

theorem easyBStatement (hE : EncodeStatement) (hS : BlockSumStatement) (hA : FourAStatement)
    (hB : FourBStatement) (hAlt : AltStatement) (hPos : PosStatement) : EasyBStatement := by
  intro ι _ T hm h2 h1 hPC
  have hl1 : 1 ≤ T.len := by omega
  have hsum : ∀ lam : ℤˣ, ¬ Strip.tOdd (bits T lam) T.labels := fun lam ↦
    not_tOdd_of_even T hS hl1 hm h1 (hasMult_bits T lam)
  constructor
  · intro a b ha hb
    obtain ⟨e1, s, e, e2⟩ := through_pair a b ha hb
    have ht := hasMult_bits T (sU s false)
    have hd : 3 * a ≠ 0 := by
      intro h; rw [h, zero_mul] at e1; exact ha e1
    have hM : T.HasPM (bits T (sU s false)) (T.endSet false false e e) := by
      cases e with
      | false => exact hA ι T _ _ _ _ _ h2 (by decide) (iff_of_false (by decide) (hsum _))
      | true =>
        by_contra hM
        obtain ⟨𝒥, sα, sβ, hO⟩ := hB ι T _ _ _ _ _ h2 (by decide) (hsum _) hM
        have hJ := blocks_odd hS hl1 ht hO (by decide) hPC
        exact Nat.not_odd_iff_even.2 hm ((parity_len hAlt hPos hl1 hO hJ).2.2 rfl)
    have := hE ι T _ _ _ _ _ _ _ h2 hd ht hM
    rwa [hh_even hm, hh_even hm, ← e1, ← e2] at this
  · intro τ a a' b b' hτ hj hna hnb
    obtain ⟨ha, ha', hb, hb', hne, hr⟩ := hj
    have hne' : b' ≠ b := by
      intro h
      rw [h, sub_self] at hr
      have h5 : ∀ d : ZMod 5, 0 = sg τ * d → d = 0 := by
        rcases Int.units_eq_one_or τ with rfl | rfl <;> decide
      exact hne (sub_eq_zero.1 (h5 _ hr))
    obtain ⟨p, e1, e2⟩ := pair_even a a' ha ha' hne hna
    obtain ⟨q, e3, e4⟩ := pair_even b b' hb hb' hne' hnb
    let lam : ℤˣ := τ * sU p false * sU q false
    have hd : sg (sU p false) * (3 * (a' - a)) ≠ 0 := by
      intro h; rw [h, zero_mul] at e1; exact ha e1
    have hd' : sg (sU q false) * (3 * (b' - b)) =
        sg lam * (sg (sU p false) * (3 * (a' - a))) := by
      rw [hr, sg_mul, sg_mul]
      linear_combination (-(sg τ * sg (sU q false) * (3 * (a' - a)))) * sg_sq (sU p false)
    have ht := hasMult_bits T lam
    have hM : T.HasPM (bits T lam) (T.endSet p (!p) q (!q)) := by
      by_contra hM
      obtain ⟨𝒥, sα, sβ, hO⟩ := hB ι T _ _ _ _ _ h2 (by cases p <;> cases q <;> rfl) (hsum _) hM
      have hQ1 : (p || !p || q || !q) = true := by cases p <;> cases q <;> rfl
      have hJ := blocks_odd hS hl1 ht hO hQ1 hPC
      -- a label of ratio `τ` outside the blocks
      obtain ⟨i, hi, hiJ, hρ⟩ : ∃ i ∈ T.α, (∀ J ∈ 𝒥, i ∉ J) ∧ T.ρ i = τ := by
        obtain ⟨i₀, hi₀⟩ := hτ
        obtain ⟨hi₀, hρ₀⟩ := Finset.mem_filter.1 hi₀
        rw [mem_labels] at hi₀
        rcases hPC with hP | ⟨σ, hσ⟩
        · exact ⟨i₀, hi₀, by simp [blocks_empty hl1 hO hQ1 hP], hρ₀⟩
        · have hne0 : T.α ≠ [] := List.ne_nil_of_mem hi₀
          have key : ∃ i ∈ T.α, sα i = true := by
            cases p with
            | true =>
              exact ⟨_, List.head_mem hne0, hO.O3A.1 _ (List.head?_eq_some_head hne0)⟩
            | false =>
              exact ⟨_, List.getLast_mem hne0, hO.O3A.2 _ (List.getLast?_eq_some_getLast hne0)⟩
          obtain ⟨i, hi, hs⟩ := key
          refine ⟨i, hi, fun J hJ' hiJ ↦ ?_, by rw [hσ i hi, ← hσ i₀ hi₀, hρ₀]⟩
          rw [((hO.O1 J hJ').2 i hiJ).1] at hs
          exact Bool.false_ne_true hs
      obtain ⟨s1, s2⟩ := s_eq hAlt hPos hl1 hO hJ hi hiJ
      have h4 := hO.O4 i hi hiJ
      have hl : (if T.ρ i ≠ lam then 1 else 0) = if p = q then 0 else 1 := by
        rw [hρ]
        simp only [lam]
        rcases Int.units_eq_one_or τ with rfl | rfl <;> cases p <;> cases q <;> decide
      rw [s1, s2, bits, hl] at h4
      rcases Nat.even_or_odd (T.rkA i) with hA' | hA' <;>
        rcases Nat.even_or_odd (T.rkB i) with hB' | hB' <;>
        cases p <;> cases q <;>
        simp [Nat.odd_add_one, hA', hB', ← Nat.not_even_iff_odd] at h4 <;> grind
    have := hE ι T _ _ lam _ _ _ _ h2 hd ht hM
    rwa [hh_even hm, hh_even hm, ← hd', ← e1, ← e2, ← e3, ← e4] at this

end Easy
end SignedPermutationSnarks
end GraphPuzzles
