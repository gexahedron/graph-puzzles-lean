module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: tools for the strip `T̂` at `F`

Tools for the proof of equation (51): the order of the labels on one side of `F`, parities, and runs of odd parts.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Sec

variable {ι : Type} [DecidableEq ι]

/-! ## Signs -/

theorem pow_eq_neg_one_iff (q : ℕ) : ((-1 : ℤˣ) ^ q = -1) ↔ Odd q := by
  rcases Nat.even_or_odd q with h | h
  · rw [h.neg_one_pow]
    exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h (Nat.not_even_iff_odd.mpr h')⟩
  · rw [h.neg_one_pow]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

theorem mul_eq_one_iff_units (u v : ℤˣ) : u * v = 1 ↔ v = u := by
  rcases Int.units_eq_one_or u with h | h <;> rcases Int.units_eq_one_or v with h' | h' <;>
    subst h <;> subst h' <;> decide

/-! ## The order of the labels on one side of `F` -/

theorem idxOf_rotate_lt {l : List ι} (hl : l.Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l) {r : ℕ}
    (hr : r ≤ l.length) (h : l.idxOf i < r ↔ l.idxOf j < r) :
    (l.rotate r).idxOf i < (l.rotate r).idxOf j ↔ l.idxOf i < l.idxOf j := by
  have key : ∀ k ∈ l, (l.rotate r).idxOf k =
      if l.idxOf k < r then l.idxOf k + (l.length - r) else l.idxOf k - r := by
    intro k hk
    have hk' := List.idxOf_lt_length_iff.mpr hk
    rw [idxOf_rotate hl hk hr]
    split_ifs with h'
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show l.idxOf k + l.length - r = l.idxOf k - r + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [key i hi, key j hj]
  have hi' := List.idxOf_lt_length_iff.mpr hi
  have hj' := List.idxOf_lt_length_iff.mpr hj
  split_ifs <;> omega

/-- Labels on the same side of `F` in the first row of `T|O` keep their order. -/
theorem rkA_order {T : Strip ι} {E F : Finset ι} {p q : ℕ} (hlen : (T.erase E).len + E.card = T.len)
    (hrk : ∀ i ∈ (T.erase E).α, T.rkA i = E.card + (T.erase E).rkA i)
    (hF : (T.erase E).IsBlockAt F p q) (hB : (T.cutOff E p q).IsBlockAt F 0 0) {i j : ι}
    (hi : i ∈ (T.erase E).α) (hj : j ∈ (T.erase E).α) (hiF : i ∉ F) (hjF : j ∉ F)
    (h : (T.erase E).rkA i < p ↔ (T.erase E).rkA j < p) :
    ((T.cutOff E p q).erase F).rkA i < ((T.cutOff E p q).erase F).rkA j ↔
      (T.erase E).rkA i < (T.erase E).rkA j := by
  have hp := hF.leA
  have hiT := ((T.mem_erase_α).mp hi).1
  have hjT := ((T.mem_erase_α).mp hj).1
  have hiU : i ∈ (T.cutOff E p q).α := List.mem_rotate.mpr hiT
  have hjU : j ∈ (T.cutOff E p q).α := List.mem_rotate.mpr hjT
  have e1 := hrk i hi
  have e2 := hrk j hj
  have hrot : (T.cutOff E p q).rkA i < (T.cutOff E p q).rkA j ↔ T.rkA i < T.rkA j :=
    idxOf_rotate_lt T.nodup hiT hjT (r := E.card + p) (by rw [T.length_α]; omega)
      (by change T.rkA i < _ ↔ T.rkA j < _; omega)
  have hi' := hB.rkA_of_notMem hiU hiF
  have hj' := hB.rkA_of_notMem hjU hjF
  rw [hB.rkA_erase_of_le hiU (by omega), hB.rkA_erase_of_le hjU (by omega)]
  omega

/-- Labels on the same side of `F` in the second row of `T|O` keep their order. -/
theorem rkB_order {T : Strip ι} {E F : Finset ι} {p q : ℕ} (hlen : (T.erase E).len + E.card = T.len)
    (hrk : ∀ i ∈ (T.erase E).α, T.rkB i = E.card + (T.erase E).rkB i)
    (hF : (T.erase E).IsBlockAt F p q) (hB : (T.cutOff E p q).IsBlockAt F 0 0) {i j : ι}
    (hi : i ∈ (T.erase E).α) (hj : j ∈ (T.erase E).α) (hiF : i ∉ F) (hjF : j ∉ F)
    (h : (T.erase E).rkB i < q ↔ (T.erase E).rkB j < q) :
    ((T.cutOff E p q).erase F).rkB i < ((T.cutOff E p q).erase F).rkB j ↔
      (T.erase E).rkB i < (T.erase E).rkB j := by
  have hq := hF.leB
  have hiT := ((T.mem_erase_α).mp hi).1
  have hjT := ((T.mem_erase_α).mp hj).1
  have hiU : i ∈ (T.cutOff E p q).α := List.mem_rotate.mpr hiT
  have hjU : j ∈ (T.cutOff E p q).α := List.mem_rotate.mpr hjT
  have e1 := hrk i hi
  have e2 := hrk j hj
  have hrot : (T.cutOff E p q).rkB i < (T.cutOff E p q).rkB j ↔ T.rkB i < T.rkB j :=
    idxOf_rotate_lt T.nodup_β (T.mem_β_iff.mpr hiT) (T.mem_β_iff.mpr hjT) (r := E.card + q)
      (by rw [T.length_β]; omega) (by change T.rkB i < _ ↔ T.rkB j < _; omega)
  have hi' := hB.rkB_of_notMem hiU hiF
  have hj' := hB.rkB_of_notMem hjU hjF
  rw [hB.rkB_erase_of_le hiU (by omega), hB.rkB_erase_of_le hjU (by omega)]
  omega

/-! ## Parities of bits -/

omit [DecidableEq ι] in
/-- Bits that agree on `e` give the same parity. -/
theorem tOdd_congr {t t' : ι → Bool} {e : Finset ι} (h : ∀ i ∈ e, (t' i = true ↔ t i = true)) :
    Strip.tOdd t' e ↔ Strip.tOdd t e := by
  unfold Strip.tOdd
  rw [Finset.filter_congr h]

omit [DecidableEq ι] in
/-- Bits that are all changed: the parity of `t(e)` changes by `|e|`. -/
theorem tOdd_not {t t' : ι → Bool} {e : Finset ι} (h : ∀ i ∈ e, (t' i = true ↔ ¬ t i = true)) :
    Strip.tOdd t' e ↔ (Strip.tOdd t e ↔ Even e.card) := by
  unfold Strip.tOdd
  rw [Finset.filter_congr h]
  have := Finset.card_filter_add_card_filter_not (s := e) (fun i ↦ t i = true)
  rw [Nat.odd_iff, Nat.odd_iff, Nat.even_iff]
  omega

/-! ## Runs of odd parts -/

omit [DecidableEq ι] in
/-- `𝒲` occupies consecutive positions `pos'`, all its members have odd size and lie on the same
side of `F` for `pos`; the order of the parts on one side of `F` is the same for `pos` and `pos'`.
Then the same even parts precede (for `pos`) all members of `𝒲`. -/
theorem even_before_eq {𝓛 𝒲 : Finset (Finset ι)} {F : Finset ι} {pos pos' : Finset ι → ℕ} {j n : ℕ}
    (hW : ∀ e ∈ 𝒲, e ∈ 𝓛 ∧ e ≠ F ∧ ¬ Even e.card) (himg : 𝒲.image pos' = Finset.Ico j n)
    (hinj : ∀ L ∈ 𝓛, pos L = pos F → L = F)
    (hinj' : ∀ M ∈ 𝓛, M ≠ F → ∀ e ∈ 𝒲, pos' M = pos' e → M = e)
    (hside : ∀ e ∈ 𝒲, ∀ e' ∈ 𝒲, (pos e < pos F ↔ pos e' < pos F))
    (hord : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, L ≠ F → L' ≠ F → (pos L < pos F ↔ pos L' < pos F) →
      (pos' L < pos' L' ↔ pos L < pos L')) {e e' : Finset ι} (he : e ∈ 𝒲) (he' : e' ∈ 𝒲) :
    (𝓛.filter fun M ↦ Even M.card ∧ pos M < pos e) =
      𝓛.filter fun M ↦ Even M.card ∧ pos M < pos e' := by
  have key : ∀ e ∈ 𝒲, ∀ e' ∈ 𝒲, ∀ M ∈ 𝓛, Even M.card → pos M < pos e → pos M < pos e' := by
    intro e he e' he' M hM hMe h1
    by_contra h2
    obtain ⟨heL, heF, -⟩ := hW e he
    obtain ⟨heL', heF', -⟩ := hW e' he'
    have hs := hside e he e' he'
    have hne : pos e' ≠ pos F := fun h ↦ heF' (hinj _ heL' h)
    have hMF : M ≠ F := by
      rintro rfl
      omega
    have h3 := hord M hM e heL hMF heF (by omega)
    have h4 := hord M hM e' heL' hMF heF' (by omega)
    have m1 := himg ▸ Finset.mem_image_of_mem pos' he
    have m2 := himg ▸ Finset.mem_image_of_mem pos' he'
    rw [Finset.mem_Ico] at m1 m2
    have m3 : pos' M ∈ 𝒲.image pos' := by
      rw [himg, Finset.mem_Ico]
      omega
    obtain ⟨w, hw, hwM⟩ := Finset.mem_image.mp m3
    have := hinj' M hM hMF w hw hwM.symm
    subst this
    exact (hW _ hw).2.2 hMe
  refine Finset.filter_congr fun M hM ↦ and_congr_right fun hMe ↦ ?_
  exact ⟨key e he e' he' M hM hMe, key e' he' e he M hM hMe⟩

end S8Sec
end SignedPermutationSnarks
end GraphPuzzles
