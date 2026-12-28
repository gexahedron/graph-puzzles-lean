module

public import GraphPuzzles.FrankPermutation.SignsFixBasic

@[expose] public section

/-!
# Corrections on the two lists: the cases with `Φ(N) = N` and with a horizontal stop

`signsFixedStatement` is Section 11.2 of *Graph Puzzles IV.9*; `signsTwoStatement` is case (ii) of
Sections 11.3 and 11.4. In case (ii) the links "next in the list" are constructed on the ordinary
labels, each list leaves at most one label with a requirement, and by parity a closed set of labels
contains both of these labels or none.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsFix

open PM

/-- **Section 11.2**: a vertical stop with `Φ(N) = N`. -/
theorem signsFixedStatement : SignsFixedStatement := signsFixed

/-! ### Case (ii) -/

/-- The second members of the horizontal pairs. -/
def secA : PM → Bool
  | U _ => false
  | P _ => true
  | V _ => true
  | W _ => false

/-- The second members of the vertical pairs. -/
def secB : PM → Bool
  | U _ => false
  | P _ => true
  | V _ => false
  | W _ => true

/-- The sign `h` of (`bm:eq:ht`). -/
def hh (z : PM) : ℤˣ := if secA z then -1 else 1

/-- The corrections of case (ii), for given signs `ξ` of the ordinary labels. -/
def dtwo (a k : ℕ) (ξ : PM → ℤˣ) (z : PM) : ℤˣ :=
  if z = U a then 1 else if z = V 1 then -1 else if z = V k then 1 else hh z * ξ z

/-- The ordinary labels of case (ii). -/
def ordi (a k : ℕ) : Finset PM := (((trim a k).erase (U a)).erase (V 1)).erase (V k)

theorem mem_ordi {a k : ℕ} {z : PM} :
    z ∈ ordi a k ↔ z ∈ trim a k ∧ z ≠ U a ∧ z ≠ V 1 ∧ z ≠ V k := by
  simp only [ordi, Finset.mem_erase]; tauto

theorem dtwo_ordi {a k : ℕ} {ξ : PM → ℤˣ} {z : PM} (h : z ∈ ordi a k) :
    dtwo a k ξ z = hh z * ξ z := by
  obtain ⟨-, h1, h2, h3⟩ := mem_ordi.1 h
  simp only [dtwo, h1, h2, h3, ↓reduceIte]

theorem eff_noShift {δ : PM → ℤˣ} {z : PM} : eff noShift δ z = δ z := by simp [eff, noShift]

/-- **Sections 11.3 and 11.4, case (ii)**: a horizontal stop. -/
theorem signsTwoStatement (hC : ChargeStatement) : SignsTwoStatement := by
  intro a k rA rB ha hk hA hAU hB hBU hBV
  have mUa : U a ∈ trim a k := mem_trim.2 (show InTrim a k (U a) from le_rfl)
  have mV1 : V 1 ∈ trim a k := mem_trim.2 (show InTrim a k (V 1) from ⟨le_rfl, by omega⟩)
  have mVk : V k ∈ trim a k := mem_trim.2 (show InTrim a k (V k) from ⟨by omega, le_rfl⟩)
  have mP1 : P 1 ∈ trim a k := mem_trim.2 (show InTrim a k (P 1) from ⟨le_rfl, ha⟩)
  have V1k : V 1 ≠ V k := by simp; omega
  -- the pairs of the first list
  have fstA : ∀ x ∈ trim a k, secA x = false → ∃ y, HPair x y = true ∧ secA y = true ∧
      Nxt (trim a k) rA x y := by
    intro x hx hs
    have hx' := mem_trim.1 hx
    have key : ∃ y ∈ trim a k, HPair x y = true ∧ secA y = true := by
      cases x with
      | U j =>
        rcases Nat.eq_zero_or_pos j with h | h
        · exact ⟨V 1, mV1, by simp [HPair, h], rfl⟩
        · exact ⟨P j, mem_trim.2 (show InTrim a k (P j) from ⟨h, hx'⟩), by simp [HPair]; omega, rfl⟩
      | W i =>
        exact ⟨V (i + 1), mem_trim.2 (show InTrim a k (V (i + 1)) from ⟨by omega, hx'.2⟩),
          by simp [HPair]; exact hx'.1, rfl⟩
      | P j => simp [secA] at hs
      | V i => simp [secA] at hs
    obtain ⟨y, hy, hp, hs'⟩ := key
    exact ⟨y, hp, hs', hx, hy, hA.pair x hx y hy hp⟩
  have sndA : ∀ y ∈ trim a k, secA y = true → ∃ x, HPair x y = true ∧ secA x = false ∧
      Nxt (trim a k) rA x y := by
    intro y hy hs
    have hy' := mem_trim.1 hy
    have key : ∃ x ∈ trim a k, HPair x y = true ∧ secA x = false := by
      cases y with
      | P j => exact ⟨U j, mem_trim.2 (show InTrim a k (U j) from hy'.2), by simp [HPair]; exact hy'.1,
          rfl⟩
      | V i =>
        have h1 : 1 ≤ i := hy'.1
        have h2 : i ≤ k := hy'.2
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · exact ⟨U 0, mem_trim.2 (show InTrim a k (U 0) from Nat.zero_le a), by simp [HPair, ← h], rfl⟩
        · exact ⟨W (i - 1), mem_trim.2 (show InTrim a k (W (i - 1)) from ⟨by omega, by omega⟩),
            by simp [HPair]; omega, rfl⟩
      | U j => simp [secA] at hs
      | W i => simp [secA] at hs
    obtain ⟨x, hx, hp, hs'⟩ := key
    exact ⟨x, hp, hs', hx, hy, hA.pair x hx y hy hp⟩
  -- the pairs of the second list
  have fstB : ∀ x ∈ trim a k, secB x = false → x ≠ U a → x ≠ V k → ∃ y, VPair x y = true ∧
      secB y = true ∧ Nxt (trim a k) rB x y := by
    intro x hx hs h1 h2
    have hx' := mem_trim.1 hx
    have key : ∃ y ∈ trim a k, VPair x y = true ∧ secB y = true := by
      cases x with
      | U j =>
        have h3 : j ≤ a := hx'
        have h4 : j ≠ a := fun h ↦ h1 (by rw [h])
        exact ⟨P (j + 1), mem_trim.2 (show InTrim a k (P (j + 1)) from ⟨by omega, by omega⟩),
          by simp [VPair], rfl⟩
      | V i =>
        have h3 : i ≤ k := hx'.2
        have h4 : i ≠ k := fun h ↦ h2 (by rw [h])
        exact ⟨W i, mem_trim.2 (show InTrim a k (W i) from ⟨hx'.1, by omega⟩),
          by simp [VPair]; exact hx'.1, rfl⟩
      | P j => simp [secB] at hs
      | W i => simp [secB] at hs
    obtain ⟨y, hy, hp, hs'⟩ := key
    exact ⟨y, hp, hs', hx, hy, hB.pair x hx y hy hp⟩
  have sndB : ∀ y ∈ trim a k, secB y = true → ∃ x, VPair x y = true ∧ secB x = false ∧
      Nxt (trim a k) rB x y := by
    intro y hy hs
    have hy' := mem_trim.1 hy
    have key : ∃ x ∈ trim a k, VPair x y = true ∧ secB x = false := by
      cases y with
      | P j =>
        have h1 : 1 ≤ j := hy'.1
        have h2 : j ≤ a := hy'.2
        exact ⟨U (j - 1), mem_trim.2 (show InTrim a k (U (j - 1)) from by simp only [InTrim]; omega),
          by simp [VPair]; omega, rfl⟩
      | W i =>
        exact ⟨V i, mem_trim.2 (show InTrim a k (V i) from ⟨hy'.1, hy'.2.le⟩),
          by simp [VPair]; exact hy'.1, rfl⟩
      | U j => simp [secB] at hs
      | V i => simp [secB] at hs
    obtain ⟨x, hx, hp, hs'⟩ := key
    exact ⟨x, hp, hs', hx, hy, hB.pair x hx y hy hp⟩
  -- the single labels `U a`, `V k` and `V 1` precede all others
  have ascV : ∀ i, 1 ≤ i → i ≤ k - 1 → rB (V 1) ≤ rB (V i) := by
    intro i h1 h2
    induction i, h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      have := hB.right i h (by omega)
      have := ih (by omega)
      omega
  have V1first : ∀ z ∈ trim a k, z ≠ U a → z ≠ V k → rB (V 1) ≤ rB z := by
    have base : ∀ z ∈ trim a k, z ≠ U a → z ≠ V k → secB z = false → rB (V 1) ≤ rB z := by
      intro z hz h1 h2 hs
      have hz' := mem_trim.1 hz
      cases z with
      | U j =>
        have h3 : j ≤ a := hz'
        have h4 : j ≠ a := fun h ↦ h1 (by rw [h])
        exact (hB.first j (by omega)).le
      | V i =>
        have h3 : i ≤ k := hz'.2
        have h4 : i ≠ k := fun h ↦ h2 (by rw [h])
        exact ascV i hz'.1 (by omega)
      | P j => simp [secB] at hs
      | W i => simp [secB] at hs
    intro z hz h1 h2
    by_cases hs : secB z = true
    · obtain ⟨x, hp, hs', hn⟩ := sndB z hz hs
      have hlt := hn.2.2.1
      have hx1 : x ≠ U a := by
        rintro rfl
        have := mem_trim.1 hz
        cases z <;> simp [VPair, InTrim] at hp this
        omega
      have hx2 : x ≠ V k := by
        rintro rfl
        have := mem_trim.1 hz
        cases z <;> simp [VPair, InTrim] at hp this
        omega
      have := base x hn.1 hx1 hx2 hs'
      omega
    · exact base z hz h1 h2 (by simpa using hs)
  -- the links
  let LA : PM → PM → Prop := fun x y ↦ Nxt (trim a k) rA x y ∧ secA x = true ∧ secA y = false ∧
    x ∈ ordi a k ∧ y ∈ ordi a k
  let LB : PM → PM → Prop := fun x y ↦ Nxt (trim a k) rB x y ∧ secB x = true ∧ secB y = false ∧
    x ∈ ordi a k ∧ y ∈ ordi a k
  obtain ⟨fA, fA2, fAL, fA3⟩ := exists_link LA (fun _ _ _ h h' ↦ h.1.right_unique hA.inj h'.1)
    (fun _ _ _ h h' ↦ h.1.left_unique hA.inj h'.1)
    (fun _ _ _ h h' ↦ by have := h.2.2.1; rw [h'.2.1] at this; exact absurd this (by decide))
  obtain ⟨fB, fB2, fBL, fB3⟩ := exists_link LB (fun _ _ _ h h' ↦ h.1.right_unique hB.inj h'.1)
    (fun _ _ _ h h' ↦ h.1.left_unique hB.inj h'.1)
    (fun _ _ _ h h' ↦ by have := h.2.2.1; rw [h'.2.1] at this; exact absurd this (by decide))
  -- the next label after a second member in the first list
  have nextA : ∀ x y, Nxt (trim a k) rA x y → secA x = true → secA y = false ∧ y ∈ ordi a k ∧
      (x ≠ V k → LA x y) := by
    intro x y h hs
    have hy : secA y = false := by
      by_contra hc
      obtain ⟨x', -, h2, h3⟩ := sndA y h.2.1 (by simpa using hc)
      rw [h3.left_unique hA.inj h, hs] at h2
      exact absurd h2 (by decide)
    have hyo : y ∈ ordi a k := by
      refine mem_ordi.2 ⟨h.2.1, ?_, ?_, ?_⟩
      · rintro rfl
        have := hAU x h.1
        have := h.2.2.1
        omega
      · rintro rfl; simp [secA] at hy
      · rintro rfl; simp [secA] at hy
    refine ⟨hy, hyo, fun hx ↦ ⟨h, hs, hy, mem_ordi.2 ⟨h.1, ?_, ?_, hx⟩, hyo⟩⟩
    · rintro rfl; simp [secA] at hs
    · rintro rfl
      have := hA.last y h.2.1
      have := h.2.2.1
      omega
  have nextB : ∀ x y, Nxt (trim a k) rB x y → secB x = true → LB x y := by
    intro x y h hs
    have hx1 : x ≠ U a := by rintro rfl; simp [secB] at hs
    have hx2 : x ≠ V k := by rintro rfl; simp [secB] at hs
    have hx3 : x ≠ V 1 := by rintro rfl; simp [secB] at hs
    have hlt := V1first x h.1 hx1 hx2
    have hlt' := h.2.2.1
    have hy : secB y = false := by
      by_contra hc
      obtain ⟨x', -, h2, h3⟩ := sndB y h.2.1 (by simpa using hc)
      rw [h3.left_unique hB.inj h, hs] at h2
      exact absurd h2 (by decide)
    refine ⟨h, hs, hy, mem_ordi.2 ⟨h.1, hx1, hx3, hx2⟩, mem_ordi.2 ⟨h.2.1, ?_, ?_, ?_⟩⟩ <;>
      (rintro rfl; omega)
  -- the labels with a requirement
  have fixA : ∀ x ∈ ordi a k, fA x = x → Nxt (trim a k) rA (V k) x := by
    intro x hx hf
    obtain ⟨hx0, h1, h2, h3⟩ := mem_ordi.1 hx
    have lt_last : ∀ {z}, z ∈ trim a k → z ≠ V 1 → rA z < rA (V 1) := fun hz hne ↦
      lt_of_le_of_ne (hA.last _ hz) fun e ↦ hne (hA.inj hz mV1 e)
    have noL : ∀ {x y}, LA x y → x ≠ y := by
      rintro x y h rfl
      exact absurd h.1.2.2.1 (lt_irrefl _)
    by_cases hs : secA x = true
    · obtain ⟨y, hy⟩ := exists_next hx0 mV1 (lt_last hx0 h2)
      have hL := (nextA x y hy hs).2.2 h3
      exact absurd (hf.symm.trans (fAL _ _ hL)) (noL hL)
    · obtain ⟨y, hy⟩ := exists_prev hx0 mUa
        (lt_of_le_of_ne (hAU x hx0) fun e ↦ h1 (hA.inj hx0 mUa e.symm))
      have hys : secA y = true := by
        by_contra hc
        obtain ⟨z, -, hz, hn⟩ := fstA y hy.1 (by simpa using hc)
        rw [hn.right_unique hA.inj hy] at hz
        exact hs hz
      by_cases hk' : y = V k
      · rwa [hk'] at hy
      · have hL := (nextA y x hy hys).2.2 hk'
        have := fAL _ _ hL
        have h5 := fA2 y
        rw [this, hf] at h5
        exact absurd h5.symm (noL hL)
  have fixB : ∀ x ∈ ordi a k, fB x = x → x = P 1 := by
    intro x hx hf
    obtain ⟨hx0, h1, h2, h3⟩ := mem_ordi.1 hx
    have noL : ∀ {x y}, LB x y → x ≠ y := by
      rintro x y h rfl
      exact absurd h.1.2.2.1 (lt_irrefl _)
    by_contra hne
    by_cases hs : secB x = true
    · obtain ⟨y, hy⟩ := exists_next hx0 mP1
        (lt_of_le_of_ne (hB.last _ hx0) fun e ↦ hne (hB.inj hx0 mP1 e))
      have hL := nextB x y hy hs
      exact absurd (hf.symm.trans (fBL _ _ hL)) (noL hL)
    · have hlt : rB (V 1) < rB x :=
        lt_of_le_of_ne (V1first x hx0 h1 h3) fun e ↦ h2 (hB.inj hx0 mV1 e.symm)
      obtain ⟨y, hy⟩ := exists_prev hx0 mV1 hlt
      have hge : rB (V 1) ≤ rB y := by
        by_contra hc
        exact hy.2.2.2 _ mV1 ⟨by omega, hlt⟩
      have hys : secB y = true := by
        by_contra hc
        obtain ⟨z, -, hz, hn⟩ := fstB y hy.1 (by simpa using hc) (by rintro rfl; omega)
          (by rintro rfl; omega)
        rw [hn.right_unique hB.inj hy] at hz
        exact hs hz
      have hL := nextB y x hy hys
      have := fBL _ _ hL
      have h5 := fB2 y
      rw [this, hf] at h5
      exact absurd h5.symm (noL hL)
  have closed : ∀ {L : PM → PM → Prop} {f : PM → PM}, (∀ x y, L x y → x ∈ ordi a k ∧ y ∈ ordi a k) →
      (∀ x, f x = x ∨ L x (f x) ∨ L (f x) x) → ∀ x ∈ ordi a k, f x ∈ ordi a k := by
    intro L f hL hf x hx
    rcases hf x with h | h | h
    · rwa [h]
    · exact (hL _ _ h).2
    · exact (hL _ _ h).1
  -- the charges
  obtain ⟨ξ, hξ⟩ := hC PM (ordi a k) fA fB (fun _ ↦ 1) (fun _ ↦ 1)
    (fun x hx ↦ ⟨closed (fun _ _ h ↦ h.2.2.2) fA3 x hx, fA2 x⟩)
    (fun x hx ↦ ⟨closed (fun _ _ h ↦ h.2.2.2) fB3 x hx, fB2 x⟩) (by
      intro T hT hcl
      have eA := card_fixed (fun x hx ↦ (hcl x hx).1) fA2
      have eB := card_fixed (fun x hx ↦ (hcl x hx).2) fB2
      have cA : (T.filter fun x ↦ fA x = x).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        exact (fixA x (hT hx.1) hx.2).right_unique hA.inj (fixA y (hT hy.1) hy.2)
      have cB : (T.filter fun x ↦ fB x = x).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        rw [fixB x (hT hx.1) hx.2, fixB y (hT hy.1) hy.2]
      have e : (T.filter fun x ↦ fA x = x).card = (T.filter fun x ↦ fB x = x).card := by
        rw [Nat.even_iff] at eA eB
        omega
      simp only [Units.val_one, Finset.sum_const, nsmul_eq_mul, mul_one, e, sub_self])
  have linkA : ∀ x y, LA x y → ξ y = -ξ x := fun x y h ↦ by
    have := (hξ x h.2.2.2.1).1
    rw [fAL x y h] at this
    exact this fun e ↦ by have := h.1.2.2.1; rw [e] at this; exact lt_irrefl _ this
  have linkB : ∀ x y, LB x y → ξ y = -ξ x := fun x y h ↦ by
    have := (hξ x h.2.2.2.1).2.2.1
    rw [fBL x y h] at this
    exact this fun e ↦ by have := h.1.2.2.1; rw [e] at this; exact lt_irrefl _ this
  have dU : dtwo a k ξ (U a) = 1 := by simp [dtwo]
  have dV1 : dtwo a k ξ (V 1) = -1 := by simp [dtwo]
  have dVk : dtwo a k ξ (V k) = 1 := by
    simp only [dtwo, V1k.symm, ↓reduceIte]; simp
  have eU : eff (leftShiftV k) (dtwo a k ξ) (U a) = -1 := by
    simp [eff, leftShiftV, isLeft, dU]
  have eV1 : eff (leftShiftV k) (dtwo a k ξ) (V 1) = -1 := by
    simp only [eff, leftShiftV, isLeft, V1k, dV1]; simp
  have eVk : eff (leftShiftV k) (dtwo a k ξ) (V k) = -1 := by
    simp [eff, leftShiftV, isLeft, dVk]
  have eO : ∀ z ∈ ordi a k, eff (leftShiftV k) (dtwo a k ξ) z = if secB z then ξ z else -ξ z := by
    intro z hz
    have hzk := (mem_ordi.1 hz).2.2.2
    rw [eff, dtwo_ordi hz]
    cases z <;> simp_all [leftShiftV, isLeft, hh, secA, secB]
  refine ⟨dtwo a k ξ, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hx y hy hxy hno hPr
    have hn : Nxt (trim a k) rA x y := ⟨hx, hy, hxy, hno⟩
    rw [eff_noShift, eff_noShift]
    have hs : secA x = true := by
      by_contra hc
      obtain ⟨z, hz, -, hn'⟩ := fstA x hx (by simpa using hc)
      rw [hn'.right_unique hA.inj hn, hPr] at hz
      exact absurd hz (by decide)
    obtain ⟨hys, hyo, hL⟩ := nextA x y hn hs
    by_cases hk' : x = V k
    · subst hk'
      have hfix : fA y = y := by
        rcases fA3 y with h | h | h
        · exact h
        · have := h.2.1; rw [hys] at this; exact absurd this (by decide)
        · have := h.1.left_unique hA.inj hn
          exact absurd this (mem_ordi.1 h.2.2.2.1).2.2.2
      rw [dVk, dtwo_ordi hyo, (hξ y hyo).2.1 hfix, hh, hys]
      simp
    · have h := hL hk'
      rw [dtwo_ordi hyo, dtwo_ordi h.2.2.2.1, linkA x y h, hh, hh, hs, hys]
      simp
  · intro x hx y hy hfst hlst
    have e1 : x = U a := hA.inj hx mUa (le_antisymm (hfst _ mUa) (hAU x hx))
    have e2 : y = V 1 := hA.inj hy mV1 (le_antisymm (hA.last y hy) (hlst _ mV1))
    rw [e1, e2, eff_noShift, eff_noShift, dU, dV1]
  · intro x hx y hy hxy hno hPr
    have hn : Nxt (trim a k) rB x y := ⟨hx, hy, hxy, hno⟩
    by_cases hsing : x = U a ∨ x = V k
    · have ex : eff (leftShiftV k) (dtwo a k ξ) x = -1 := by
        rcases hsing with rfl | rfl <;> assumption
      have hxV : rB x < rB (V 1) := by rcases hsing with rfl | rfl <;> assumption
      rw [ex]
      by_cases hy1 : y = U a
      · rw [hy1, eU]
      by_cases hy2 : y = V k
      · rw [hy2, eVk]
      have h1 := V1first y hy hy1 hy2
      have h2 := hno _ mV1
      rw [hB.inj hy mV1 (by omega), eV1]
    · rw [not_or] at hsing
      have hs : secB x = true := by
        by_contra hc
        obtain ⟨z, hz, -, hn'⟩ := fstB x hx (by simpa using hc) hsing.1 hsing.2
        rw [hn'.right_unique hB.inj hn, hPr] at hz
        exact absurd hz (by decide)
      have h := nextB x y hn hs
      rw [eO x h.2.2.2.1, eO y h.2.2.2.2, linkB x y h, hs, h.2.2.1]
      simp
  · intro x hx y hy hfst hlst
    have oP : P 1 ∈ ordi a k := mem_ordi.2 ⟨mP1, by simp, by simp, by simp⟩
    have e2 : y = P 1 := hB.inj hy mP1 (le_antisymm (hB.last y hy) (hlst _ mP1))
    have hfix : fB (P 1) = P 1 := by
      rcases fB3 (P 1) with h | h | h
      · exact h
      · have := hB.last _ h.1.2.1
        have := h.1.2.2.1
        omega
      · have := h.2.2.1; simp [secB] at this
    have ex : eff (leftShiftV k) (dtwo a k ξ) x = -1 := by
      by_cases h1 : x = U a
      · rw [h1, eU]
      by_cases h2 : x = V k
      · rw [h2, eVk]
      have := V1first x hx h1 h2
      have := hfst _ mUa
      omega
    rw [ex, e2, eO _ oP, (hξ _ oP).2.2.2 hfix]
    simp [secB]

end SignsFix
end FrankPermutation
end GraphPuzzles
