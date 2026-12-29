module

public import GraphPuzzles.SignedPermutationSnarks.S9ThrCount

@[expose] public section

/-!
# Lemma 9.5: restrictions when there are three breaks

* `s9ThreeAStatement`: a nontrivial common interval inside a positive run is the whole run, and
  its size is even.
* `s9ThreeBStatement`: two `B`-adjacent labels of bit `1` meet every common interval with at least
  two labels.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Thr

open Strip

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ### Rows of a front form -/

theorem row_getElem? {k : ℕ} {i : ι} (h : T.β[k]? = some i) : (row T)[k]? = some (T.ρ i) := by
  rw [row, List.getElem?_map, h]; rfl

theorem exists_label {k : ℕ} (hk : k < T.len) : ∃ i ∈ T.α, T.β[k]? = some i := by
  obtain ⟨i, hi, hki⟩ := exists_rkB_eq hk
  exact ⟨i, hi, T.getElem?_β_iff.mpr ⟨hi, hki⟩⟩

theorem row_erase {U : Strip ι} {I : Finset ι} (hB : U.IsBlockAt I 0 0) :
    row (U.erase I) = (row U).drop I.card := by
  rw [row, hB.erase_β, List.take_zero, List.nil_append, zero_add, erase_ρ, row, List.map_drop]

theorem row_contract {U : Strip ι} {I : Finset ι} (hB : U.IsBlockAt I 0 0) {r : ι} (hr : r ∈ I)
    (τ : ℤˣ) : row (U.contract I r τ) = τ :: (row U).drop I.card := by
  rw [row, hB.contract_β hr, List.take_zero, List.nil_append, zero_add, List.map_cons,
    contract_ρ_self, row, ← List.map_drop]
  congr 1
  refine List.map_congr_left fun i hi ↦ contract_ρ_of_ne _ _ ?_ _
  rintro rfl
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
  rw [List.getElem?_drop] at hk
  have h1 := U.rkB_eq_of_getElem? hk
  have h2 := hB.rkB_lt hr
  omega

/-- **Lemma 9.4** for two labels at consecutive cyclic `β`-ranks. -/
theorem isBreakAt_bit (hBB : S9BreakBitStatement) (hT : Odd T.len) {k : ℕ} {i j : ι}
    (hi : T.β[k]? = some i) (hj : T.β[(k + 1) % T.len]? = some j) :
    T.IsBreakAt k ↔ T.bitR i = T.bitR j := by
  obtain ⟨hia, hki⟩ := T.getElem?_β_iff.mp hi
  have hn : cycNext T.β i = j := by
    rw [cycNext, ← T.rkB_def, hki, len_β, List.getD_eq_getElem?_getD, hj, Option.getD_some]
  have := (hBB ι T hT).1 i hia
  rwa [hki, hn] at this

/-! ### Lemma 9.5 (a) -/

/-- A positive run is not the whole rim if there are at least two breaks. -/
theorem run_lt {s ℓ : ℕ} (hs : s < T.len) (hℓ : ℓ ≤ T.len) (h2 : 2 ≤ T.breaks)
    (hin : ∀ j, j + 1 < ℓ → ¬ T.IsBreakAt ((s + j) % T.len)) : ℓ < T.len := by
  classical
  by_contra hge
  have hle : T.breaks ≤ 1 := by
    rw [Strip.breaks]
    refine (Finset.card_le_card (t := {(s + T.len - 1) % T.len}) fun k hk ↦ ?_).trans
      (Finset.card_singleton _).le
    obtain ⟨hk, hb⟩ := Finset.mem_filter.mp hk
    have hk := Finset.mem_range.mp hk
    rw [Finset.mem_singleton]
    obtain ⟨j, hj, hjk⟩ : ∃ j < T.len, (s + j) % T.len = k := by
      rcases Nat.lt_or_ge k s with h | h
      · exact ⟨k + T.len - s, by omega, by
          rw [show s + (k + T.len - s) = k + T.len by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hk]⟩
      · exact ⟨k - s, by omega, by
          rw [show s + (k - s) = k by omega, Nat.mod_eq_of_lt hk]⟩
    have : ¬ j + 1 < ℓ := fun h ↦ hin j h (by rw [hjk]; exact hb)
    rw [← hjk, show s + j = s + T.len - 1 by omega]
  omega

/-- **Lemma 9.5 (a).** -/
theorem s9ThreeAStatement (hIB : IntervalBlockStatement) (hS : BreaksSymStatement)
    (hNC : S9NeedNoConstantStatement) (hBB : S9BreakBitStatement) : S9ThreeAStatement := by
  intro ι _ T I P h1 h3 _ hD hI hP hIP
  obtain ⟨s, ℓ, hs, hℓ1, hℓn, hPe, hin, -, -⟩ := hP
  have hℓlt := run_lt hs hℓn (by omega) hin
  obtain ⟨a, b, hB⟩ := hIB ι T 1 (-1) I hI.1
  change (T.shiftPN a b).IsBlockAt I 0 0 at hB
  have hF : T.FrontForm I (T.shiftPN a b) := ⟨a, b, rfl, hB⟩
  have hUn : (T.shiftPN a b).len = T.len := shiftPN_len a b
  have hUb := breaks_shiftPN (T := T) hS (by omega) a b
  have hbit : ∀ i ∈ T.α, (T.shiftPN a b).bitR i = T.bitR i :=
    fun i hi ↦ bitR_shiftPN h1.odd a b hi
  have hUβ : ∀ k < T.len, (T.shiftPN a b).β[k]? = T.β[(k + b) % T.len]? := fun k hk ↦ by
    rw [shiftPN_β, List.getElem?_rotate (by rw [len_β]; exact hk), len_β]
  generalize T.shiftPN a b = U at *
  have hn5 := h1.five
  have hn0 : 0 < T.len := by omega
  have hNT : T.IsNontrivialCI I := hI
  obtain ⟨-, hm2, hmn⟩ := hI
  -- the breaks of the two cut forms
  have hbr : ∀ k < T.len, (U.IsBreakAt k ↔ T.IsBreakAt ((k + b) % T.len)) := by
    intro k hk
    obtain ⟨i, hi, hi'⟩ := exists_label (T := T) (Nat.mod_lt (k + b) hn0)
    obtain ⟨j, hj, hj'⟩ := exists_label (T := T) (Nat.mod_lt ((k + 1) % T.len + b) hn0)
    rw [isBreakAt_bit hBB (by rw [hUn]; exact h1.odd) (by rw [hUβ k hk]; exact hi')
      (by rw [hUn, hUβ _ (Nat.mod_lt _ hn0)]; exact hj'), hbit i hi, hbit j hj,
      isBreakAt_bit hBB h1.odd hi' (j := j)]
    rw [← hj', Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  -- the places of the labels of `I` in the run
  have hpos : ∀ k < I.card, ∃ j < ℓ, k + b ≡ s + j [MOD T.len] := by
    intro k hk
    obtain ⟨i, hi, hki⟩ := hB.exists_rkB hk
    rw [zero_add] at hki
    have h' : T.β[(k + b) % T.len]? = some i := by
      rw [← hUβ k (by omega)]
      exact U.getElem?_β_iff.mpr ⟨hB.mem_α hi, hki⟩
    have hiP := hIP hi
    rw [hPe, List.mem_toFinset] at hiP
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hiP
    have hjℓ : j < ℓ := by
      by_contra hcon
      rw [List.getElem?_eq_none ((List.length_take_le _ _).trans (by omega))] at hj
      cases hj
    rw [List.getElem?_take_of_lt hjℓ, List.getElem?_rotate (by rw [len_β]; omega), len_β] at hj
    refine ⟨j, hjℓ, ?_⟩
    rw [Nat.ModEq, ← T.rkB_eq_of_getElem? h', T.rkB_eq_of_getElem? hj, Nat.add_comm j s]
  have hnb : ∀ k, k + 1 < I.card → ¬ U.IsBreakAt k := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := hpos k (by omega)
    obtain ⟨j', hj', hkj'⟩ := hpos (k + 1) hk
    have e1 : s + (j + 1) ≡ s + j' [MOD T.len] := by
      refine Nat.ModEq.trans ?_ hkj'
      rw [Nat.add_right_comm k 1 b, ← Nat.add_assoc]
      exact (hkj.add_right 1).symm
    have e2 := (Nat.ModEq.add_left_cancel' s e1).eq_of_lt_of_lt (by omega) (by omega)
    rw [hbr k (by omega), hkj]
    exact hin j (by omega)
  -- so `I` is constant
  have hrow : row U = (row U).take I.card ++ (row U).drop I.card :=
    (List.take_append_drop _ _).symm
  have hlen : (row U).length = T.len := by rw [row_length, hUn]
  have hchg : chg ((row U).take I.card) = 0 := by
    refine chg_eq_zero fun k x y hx hy ↦ ?_
    have hk : k + 1 < I.card := by
      by_contra hcon
      rw [List.getElem?_eq_none ((List.length_take_le _ _).trans (by omega))] at hy
      cases hy
    rw [List.getElem?_take_of_lt (by omega)] at hx hy
    have := hnb k hk
    rw [isBreakAt_inner (by omega), not_not, hx, hy] at this
    exact Option.some.inj this
  have hmem : ∀ i ∈ I, U.ρ i ∈ (row U).take I.card := by
    intro i hi
    refine List.mem_iff_getElem?.mpr ⟨U.rkB i, ?_⟩
    have := hB.rkB_lt hi
    rw [List.getElem?_take_of_lt (by omega)]
    exact row_getElem? (getElem?_rkB (hB.mem_α hi))
  obtain ⟨i₀, hi₀⟩ := hB.nonempty
  have hconst : (U.restrict I).IsConstant :=
    ⟨U.ρ i₀, fun i hi ↦
      eq_of_chg_eq_zero hchg _ (hmem i (hB.mem_restrict.mp hi)) _ (hmem i₀ hi₀)⟩
  have heven : Even I.card := hNC ι T U I h1 h3 hNT hF hconst
  have hclass : Even ((U.restrict I).ratioClass 1).card := by
    have hsum := card_ratioClass_add (T := U.restrict I)
    rw [hB.len_restrict] at hsum
    rcases (isConstant_iff_empty _).mp hconst with h | h
    · rw [h, Finset.card_empty]; exact Even.zero
    · rw [h, Finset.card_empty, Nat.add_zero] at hsum; rw [hsum]; exact heven
  -- the standard replacement has one break, so both edges leaving `I` are breaks
  have her : (U.erase I).breaks = 1 :=
    h3 _ ⟨I, U, hNT, hF, .inr hconst, .inr ⟨heven, hclass, rfl⟩⟩
  rw [breaks_eq (by rw [hB.len_erase]; omega), row_erase hB] at her
  have hne₁ : (row U).take I.card ≠ [] := List.ne_nil_of_mem (hmem i₀ hi₀)
  have hne₂ : (row U).drop I.card ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop, hlen]; omega
  have h3' := breaks_eq (T := U) (by omega)
  have hchg' : chg (row U) = _ := (congrArg chg hrow).trans (chg_append hne₁ hne₂)
  rw [hUb, hD, hchg', hchg] at h3'
  have hlast : U.IsBreakAt (I.card - 1) := by
    rw [isBreakAt_inner (by omega)]
    intro h
    have : ((row U).take I.card).getLast? = ((row U).drop I.card).head? := by
      rw [List.getLast?_eq_getElem?, List.length_take, hlen,
        show min I.card T.len - 1 = I.card - 1 by omega, List.getElem?_take_of_lt (by omega), h,
        List.head?_eq_getElem?, List.getElem?_drop]
      congr 1
      omega
    simp only [this, ↓reduceIte] at h3'
    split_ifs at h3' her <;> omega
  have hclos : U.IsBreakAt (T.len - 1) := by
    rw [← hUn, isBreakAt_closing (by omega)]
    by_contra h
    simp only [h, ↓reduceIte] at h3'
    split_ifs at h3' her <;> omega
  -- hence `I` begins and ends where the run does
  obtain ⟨j₀, hj₀, hk₀⟩ := hpos 0 (by omega)
  obtain ⟨j₁, hj₁, hk₁⟩ := hpos (I.card - 1) (by omega)
  have e₁ : j₁ + 1 = ℓ := by
    by_contra hne
    rw [hbr _ (by omega), hk₁] at hlast
    exact hin j₁ (by omega) hlast
  have e₀ : j₀ = 0 := by
    by_contra hne
    have h' : T.len - 1 + b ≡ s + (j₀ - 1) [MOD T.len] := by
      refine Nat.ModEq.add_right_cancel' 1 ?_
      rw [show T.len - 1 + b + 1 = 0 + b + T.len by omega,
        show s + (j₀ - 1) + 1 = s + j₀ by omega]
      exact (Nat.add_mod_right _ _).trans hk₀
    rw [hbr _ (by omega), h'] at hclos
    exact hin (j₀ - 1) (by omega) hclos
  have hcard : I.card = ℓ := by
    rw [e₀, zero_add, Nat.add_zero] at hk₀
    have h' : I.card - 1 + b ≡ j₁ + b [MOD T.len] := by
      refine hk₁.trans ?_
      rw [Nat.add_comm s]
      exact (hk₀.symm.add_left j₁)
    have := (Nat.ModEq.add_right_cancel' b h').eq_of_lt_of_lt (by omega) (by omega)
    omega
  refine ⟨Finset.eq_of_subset_of_card_le hIP ?_, heven⟩
  rw [hPe, hcard]
  exact (List.toFinset_card_le _).trans (List.length_take_le _ _)

/-! ### Lemma 9.5 (b) -/

/-- The core of (b), in a front form `U` of `I`: the labels at the ranks `p` and `p + 1` lie
outside `I`, and both have the bit `1`. -/
theorem three_core {U : Strip ι} {I : Finset ι} {r s : ι} (hU : Odd U.len)
    (hB : U.IsBlockAt I 0 0) (hr : r ∈ U.α) (hs : s ∈ U.α) (hrI : r ∉ I)
    (hrs : U.rkB s = U.rkB r + 1) (hρ : U.ρ r ≠ U.ρ s) (hbit : U.bitR r = true)
    (hrep : (Odd I.card ∧ ∀ r ∈ I, ∀ τ : ℤˣ, Odd ((U.restrict I).ratioClass τ).card →
        (U.contract I r τ).breaks = 1) ∨
      (Even I.card ∧ Even ((U.restrict I).ratioClass 1).card ∧ (U.erase I).breaks = 1)) :
    False := by
  have hp : U.rkB r + 1 < U.len := hrs ▸ rkB_lt hs
  have hm : I.card ≤ U.rkB r := by have := hB.rkB_of_notMem hr hrI; omega
  have hneg : U.ρ s = -U.ρ r := by
    rcases Int.units_eq_one_or (U.ρ r) with h | h <;>
      rcases Int.units_eq_one_or (U.ρ s) with h' | h' <;> simp_all
  have hsum := card_ratioClass_add_neg (T := U.restrict I) (U.ρ r)
  rw [hB.len_restrict] at hsum
  -- the ratios outside `I`
  obtain ⟨C, hC⟩ : ∃ C, C = (row U).drop I.card := ⟨_, rfl⟩
  obtain ⟨C₁, h₁⟩ : ∃ C₁, C₁ = C.take (U.rkB r + 1 - I.card) := ⟨_, rfl⟩
  obtain ⟨C₂, h₂⟩ : ∃ C₂, C₂ = C.drop (U.rkB r + 1 - I.card) := ⟨_, rfl⟩
  have hsplit : C = C₁ ++ C₂ := by rw [h₁, h₂, List.take_append_drop]
  have hlen : (row U).length = U.len := row_length U
  have hCget : ∀ i ∈ U.α, I.card ≤ U.rkB i → C[U.rkB i - I.card]? = some (U.ρ i) := by
    intro i hi hge
    rw [hC, List.getElem?_drop, Nat.add_sub_cancel' hge]
    exact row_getElem? (getElem?_rkB hi)
  have hmem₁ : ∀ i ∈ U.α, I.card ≤ U.rkB i → U.rkB i ≤ U.rkB r → U.ρ i ∈ C₁ := by
    intro i hi hge hle
    refine List.mem_iff_getElem?.mpr ⟨U.rkB i - I.card, ?_⟩
    rw [h₁, List.getElem?_take_of_lt (by omega)]
    exact hCget i hi hge
  have hmem₂ : ∀ i ∈ U.α, U.rkB r < U.rkB i → U.ρ i ∈ C₂ := by
    intro i hi hge
    refine List.mem_iff_getElem?.mpr ⟨U.rkB i - (U.rkB r + 1), ?_⟩
    rw [h₂, List.getElem?_drop,
      show U.rkB r + 1 - I.card + (U.rkB i - (U.rkB r + 1)) = U.rkB i - I.card by omega]
    exact hCget i hi (by omega)
  have hne₁ : C₁ ≠ [] := List.ne_nil_of_mem (hmem₁ r hr hm le_rfl)
  have hne₂ : C₂ ≠ [] := List.ne_nil_of_mem (hmem₂ s hs (by omega))
  have hCne : C ≠ [] := by rw [hsplit]; exact List.append_ne_nil_of_left_ne_nil hne₁ _
  have hlast₁ : C₁.getLast? = some (U.ρ r) := by
    rw [List.getLast?_eq_getElem?, h₁, List.length_take, hC, List.length_drop, hlen,
      List.getElem?_take_of_lt (by omega), ← hC,
      show min (U.rkB r + 1 - I.card) (U.len - I.card) - 1 = U.rkB r - I.card by omega]
    exact hCget r hr hm
  have hhead₂ : C₂.head? = some (U.ρ s) := by
    rw [List.head?_eq_getElem?, h₂, List.getElem?_drop,
      show U.rkB r + 1 - I.card + 0 = U.rkB s - I.card by omega]
    exact hCget s hs (by omega)
  have hchg : chg C = chg C₁ + 1 + chg C₂ := by
    rw [hsplit, chg_append hne₁ hne₂, hlast₁, hhead₂]
    simp [hρ]
  -- a standard replacement has one break, so the ratio changes only once outside `I`
  have hle : chg C ≤ 1 := by
    rcases hrep with ⟨ho, h⟩ | ⟨-, -, h⟩
    · obtain ⟨x, hx⟩ := hB.nonempty
      have hτ : ∃ τ : ℤˣ, Odd ((U.restrict I).ratioClass τ).card := by
        by_contra hcon
        rw [not_exists] at hcon
        have e1 := Nat.not_odd_iff.mp (hcon (U.ρ r))
        have e2 := Nat.not_odd_iff.mp (hcon (-U.ρ r))
        rw [Nat.odd_iff] at ho
        omega
      obtain ⟨τ, hτ⟩ := hτ
      have hb := h x hx τ hτ
      rw [breaks_eq (by rw [hB.len_contract hx]; omega), row_contract hB hx, ← hC,
        ← List.singleton_append, chg_append (by simp) hCne] at hb
      omega
    · rw [breaks_eq (by rw [hB.len_erase]; omega), row_erase hB, ← hC] at h
      omega
  have hc₁ := eq_of_chg_eq_zero (l := C₁) (by omega)
  have hc₂ := eq_of_chg_eq_zero (l := C₂) (by omega)
  -- the number of labels of ratio `-ρ r`
  have hiff : ∀ i ∈ U.α, i ∉ I → (U.ρ i = -U.ρ r ↔ U.rkB r < U.rkB i) := by
    intro i hi hiI
    have hge : I.card ≤ U.rkB i := by have := hB.rkB_of_notMem hi hiI; omega
    constructor
    · intro h
      by_contra hcon
      have := hc₁ _ (hmem₁ i hi hge (by omega)) _ (hmem₁ r hr hm le_rfl)
      exact hρ (by rw [hneg, ← h, this])
    · intro h
      rw [← hneg]
      exact hc₂ _ (hmem₂ i hi h) _ (hmem₂ s hs (by omega))
  have hcount : (U.ratioClass (-U.ρ r)).card =
      ((U.restrict I).ratioClass (-U.ρ r)).card + (U.len - (U.rkB r + 1)) := by
    have e1 : (U.labels.filter fun i ↦ U.rkB r < U.rkB i).card = U.len - (U.rkB r + 1) := by
      rw [← Nat.card_Ico, ← Finset.card_image_of_injOn
        (U.rkB_injOn.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      congr 1
      ext k
      rw [Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_filter, mem_labels] at hi
        exact ⟨hi.2, rkB_lt hi.1⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi, rfl⟩ := exists_rkB_eq h2
        exact ⟨i, by rw [Finset.mem_filter, mem_labels]; exact ⟨hi, h1⟩, rfl⟩
    have e2 : U.ratioClass (-U.ρ r) = (U.restrict I).ratioClass (-U.ρ r) ∪
        U.labels.filter fun i ↦ U.rkB r < U.rkB i := by
      ext i
      rw [ratioClass_restrict, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        mem_labels, mem_ratioClass]
      by_cases hiI : i ∈ I
      · have := hB.rkB_lt hiI
        have h' : ¬ U.rkB r < U.rkB i := by omega
        simp [hiI, h']
      · by_cases hi : i ∈ U.α
        · simp [hiI, hi, hiff i hi hiI]
        · simp [hi]
    rw [e2, Finset.card_union_of_disjoint, e1]
    rw [Finset.disjoint_left]
    intro i hi h
    rw [ratioClass_restrict, Finset.mem_inter] at hi
    have := hB.rkB_lt hi.2
    have := (Finset.mem_filter.mp h).2
    omega
  -- it follows that `I` has an odd number of labels of ratio `-ρ r`
  have hodd : Odd ((U.restrict I).ratioClass (-U.ρ r)).card := by
    have h1 := bit_parity hU r
    have h2 := card_ratioClass_add (T := U)
    rw [hbit, Nat.even_iff] at h1
    rw [Nat.odd_iff] at hU ⊢
    rcases Int.units_eq_one_or (U.ρ r) with h | h <;> rw [h] at hcount h1 ⊢
    · simp only [decide_true, Bool.toNat_true] at h1
      omega
    · have e : decide ((-1 : ℤˣ) = 1) = false := by decide
      rw [e] at h1
      rw [neg_neg] at hcount ⊢
      simp only [Bool.toNat_true, Bool.toNat_false] at h1
      omega
  rcases hrep with ⟨ho, h⟩ | ⟨he, he1, -⟩
  · obtain ⟨x, hx⟩ := hB.nonempty
    have hb := h x hx _ hodd
    have hlast : C.getLast? = some (-U.ρ r) := by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne₂)
      rw [hsplit, List.getLast?_append_of_ne_nil _ hne₂, hy, ← hneg]
      exact congrArg some
        (hc₂ _ (List.mem_of_getLast? hy) _ (hmem₂ s hs (by omega)))
    have hτlast : (-U.ρ r :: C).getLast? = some (-U.ρ r) := by
      rw [← List.singleton_append, List.getLast?_append_of_ne_nil _ hCne, hlast]
    have hhead : C.head? = some (U.ρ r) := by
      obtain ⟨y, l, hy⟩ := List.exists_cons_of_ne_nil hne₁
      rw [hsplit, List.head?_append_of_ne_nil _ hne₁, hy]
      exact congrArg some (hc₁ _ (by rw [hy]; exact List.mem_cons_self) _
        (hmem₁ r hr hm le_rfl))
    rw [breaks_eq (by rw [hB.len_contract hx]; omega), row_contract hB hx, ← hC, hτlast,
      ← List.singleton_append, chg_append (by simp) hCne, hhead] at hb
    simp only [List.getLast?_singleton, List.singleton_append, List.head?_cons,
      ↓reduceIte] at hb
    rw [← hneg] at hb
    simp only [Option.some.injEq, hρ.symm, ↓reduceIte] at hb
    omega
  · rw [Nat.odd_iff] at hodd
    rw [Nat.even_iff] at he he1
    rcases Int.units_eq_one_or (U.ρ r) with h | h <;> rw [h] at hodd hsum
    · omega
    · rw [neg_neg] at hodd
      omega

/-- **Lemma 9.5 (b).** -/
theorem s9ThreeBStatement (hBB : S9BreakBitStatement) (hPA : S9PrimitiveAStatement)
    (hPB : S9PrimitiveBStatement) : S9ThreeBStatement := by
  intro ι _ T r s I₀ h1 h3 h4 _ hadj hbr hbs hI₀ h2
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hr, hs, hrs, -⟩ := (bAdj_iff _).mp hadj
  have hcard : I₀.card + 2 ≤ T.len := by
    have h : insert r (insert s I₀) ⊆ T.labels := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_insert] at hi
      rcases hi with rfl | rfl | hi
      exacts [T.mem_labels.mpr hr, T.mem_labels.mpr hs, hI₀.subset hi]
    have := Finset.card_le_card h
    rwa [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨hrs, hcon.1⟩),
      Finset.card_insert_of_notMem hcon.2, card_labels] at this
  obtain ⟨I, hII, hI, U, hU, hprim⟩ := hPA ι T I₀ ⟨hI₀, h2, hcard⟩
  obtain ⟨hrep, -⟩ := hPB ι T U I h1 h3 h4 hI hU hprim
  obtain ⟨a, b, rfl, hB⟩ := hU
  have hUn : (T.shiftPN a b).len = T.len := shiftPN_len a b
  have hodd : Odd (T.shiftPN a b).len := by rw [hUn]; exact h1.odd
  have hUα : ∀ i, i ∈ T.α → i ∈ (T.shiftPN a b).α := fun i hi ↦ by
    rw [shiftPN_α, List.mem_rotate]; exact hi
  have key : ∀ r s, r ∈ T.α → s ∈ T.α → r ∉ I → s ∉ I → T.bitR r = true → T.bitR s = true →
      ((T.shiftPN a b).rkB r + 1) % (T.shiftPN a b).len ≠ (T.shiftPN a b).rkB s := by
    intro r s hr hs hrI hsI hbr hbs h
    have hlt := rkB_lt (hUα r hr)
    have hm := hB.card_pos
    have hs' := hB.rkB_of_notMem (hUα s hs) hsI
    have hlt' : (T.shiftPN a b).rkB r + 1 < (T.shiftPN a b).len := by
      by_contra hge
      rw [show (T.shiftPN a b).rkB r + 1 = (T.shiftPN a b).len by omega, Nat.mod_self] at h
      omega
    have hbreak := (isBreakAt_bit hBB hodd (getElem?_rkB (hUα r hr))
      (by rw [h]; exact getElem?_rkB (hUα s hs))).mpr
      (by rw [bitR_shiftPN h1.odd a b hr, bitR_shiftPN h1.odd a b hs, hbr, hbs])
    rw [Nat.mod_eq_of_lt hlt'] at h
    rw [isBreakAt_inner hlt', h, row_getElem? (getElem?_rkB (hUα r hr)),
      row_getElem? (getElem?_rkB (hUα s hs))] at hbreak
    exact three_core hodd hB (hUα r hr) (hUα s hs) hrI h.symm (fun e ↦ hbreak (congrArg some e))
      (by rw [bitR_shiftPN h1.odd a b hr, hbr]) hrep
  have hrI : r ∉ I := fun h ↦ hcon.1 (hII h)
  have hsI : s ∉ I := fun h ↦ hcon.2 (hII h)
  obtain ⟨-, -, -, h | h⟩ := (bAdj_iff _).mp ((bAdj_shiftPN a b).mpr hadj)
  · exact key r s hr hs hrI hsI hbr hbs h
  · exact key s r hs hr hsI hrI hbs hbr h

end S9Thr
end SignedPermutationSnarks
end GraphPuzzles
