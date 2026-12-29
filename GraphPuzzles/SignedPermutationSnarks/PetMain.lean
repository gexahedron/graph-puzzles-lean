module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.SignedFlowSix.ExtBasic
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The exceptional display is `P^σ` (the remark after Proposition 2.6)

If no two labels are adjacent on both rims of a display of length `5`, then `π i = c + d i` with
`d = 2` or `d = 3`. After the switching at the ends on the negative rim of the negative spokes,
exactly the edges of this rim are negative, and it is mapped to the outer circuit of `petersen`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Pet

open LoopMultigraph SignedFlowSix RemovableCircuits

/-- Consecutive positions on the first rim are not consecutive on the second. -/
def Far (π : Equiv.Perm (Fin 5)) : Prop :=
  ∀ i, π (i + 1) ≠ π i + 1 ∧ π (i + 1) + 1 ≠ π i

theorem Far.symm {π : Equiv.Perm (Fin 5)} (h : Far π) : Far π.symm := by
  intro j
  constructor
  · intro e
    apply (h (π.symm j)).1
    rw [← e]; simp
  · intro e
    apply (h (π.symm (j + 1))).2
    rw [e]; simp

/-! ## The isomorphism -/

theorem far_step : ∀ a b : Fin 5, b ≠ a → b ≠ a + 1 → b + 1 ≠ a → b = a + 2 ∨ b = a + 3 := by
  decide

theorem Far.affine {π : Equiv.Perm (Fin 5)} (h : Far π) :
    ∃ d : Fin 5, (d = 2 ∨ d = 3) ∧ ∀ i, π i = π 0 + d * i := by
  have hs : ∀ i, π (i + 1) = π i + 2 ∨ π (i + 1) = π i + 3 := fun i ↦
    far_step _ _ (π.injective.ne (by revert i; decide)) (h i).1 (h i).2
  have h2 : ∀ i, π (i + 2) ≠ π i := fun i ↦ π.injective.ne (by revert i; decide)
  have key : ∀ a b c : Fin 5, (b = a + 2 ∨ b = a + 3) → (c = b + 2 ∨ c = b + 3) → c ≠ a →
      (b = a + 2 ∧ c = b + 2) ∨ (b = a + 3 ∧ c = b + 3) := by decide
  have k0 := key _ _ _ (hs 0) (hs 1) (h2 0)
  have k1 := key _ _ _ (hs 1) (hs 2) (h2 1)
  have k2 := key _ _ _ (hs 2) (hs 3) (h2 2)
  have fin : ∀ a b c d e : Fin 5, (b = a + 2 ∧ c = b + 2) ∨ (b = a + 3 ∧ c = b + 3) →
      (c = b + 2 ∧ d = c + 2) ∨ (c = b + 3 ∧ d = c + 3) →
      (d = c + 2 ∧ e = d + 2) ∨ (d = c + 3 ∧ e = d + 3) →
      ∃ t : Fin 5, (t = 2 ∨ t = 3) ∧ a = a + t * 0 ∧ b = a + t * 1 ∧ c = a + t * 2 ∧
        d = a + t * 3 ∧ e = a + t * 4 := by decide +kernel
  obtain ⟨t, ht, e0, e1, e2, e3, e4⟩ := fin _ _ _ _ _ k0 k1 k2
  refine ⟨t, ht, fun i ↦ ?_⟩
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- The map of the vertices. -/
def fV (c d : Fin 5) : Bool × Fin 5 → Fin 10
  | (true, k) => Fin.castAdd 5 k
  | (false, i) => Fin.natAdd 5 (c + d * i)

/-- The map of the edges. -/
def fE (c d : Fin 5) : (Bool × Fin 5) ⊕ Fin 5 → Fin 15
  | .inl (true, k) => Fin.castAdd 10 k
  | .inl (false, i) => Fin.natAdd 10 (if d = 2 then c + d * i else c + d * (i + 1))
  | .inr i => Fin.castAdd 5 (Fin.natAdd 5 (c + d * i))

theorem fV_inj : ∀ c d : Fin 5, (d = 2 ∨ d = 3) → Function.Injective (fV c d) := by
  unfold Function.Injective
  decide +kernel

theorem fE_inj : ∀ c d : Fin 5, (d = 2 ∨ d = 3) → Function.Injective (fE c d) := by
  unfold Function.Injective
  decide +kernel

/-- `x`, `y` are the ends of the edge `e` of the Petersen graph. -/
def Ends (e : Fin 15) (x y : Fin 10) : Prop :=
  (petersen.endAt e 0 = x ∧ petersen.endAt e 1 = y) ∨
    (petersen.endAt e 0 = y ∧ petersen.endAt e 1 = x)

instance (e : Fin 15) (x y : Fin 10) : Decidable (Ends e x y) := by
  unfold Ends; infer_instance

theorem ends_rim : ∀ c d : Fin 5, (d = 2 ∨ d = 3) → ∀ b i,
    Ends (fE c d (.inl (b, i))) (fV c d (b, i)) (fV c d (b, i + 1)) := by
  decide +kernel

theorem ends_spoke : ∀ c d : Fin 5, (d = 2 ∨ d = 3) → ∀ i,
    Ends (fE c d (.inr i)) (fV c d (false, i)) (fV c d (true, c + d * i)) := by
  decide +kernel

theorem neg_true : ∀ c d k : Fin 5, decide ((fE c d (.inl (true, k))).val < 5) = true := by
  decide +kernel

theorem neg_false : ∀ c d k : Fin 5, decide ((fE c d (.inl (false, k))).val < 5) = false := by
  decide +kernel

theorem neg_spoke : ∀ c d k : Fin 5, decide ((fE c d (.inr k)).val < 5) = false := by
  decide +kernel

theorem rot (i : Fin 5) : finRotate 5 i = i + 1 := by revert i; decide

/-- The model with the negative rim `true`. -/
theorem isPSigma_of_far {π : Equiv.Perm (Fin 5)} {neg : (Bool × Fin 5) ⊕ Fin 5 → Bool}
    (h : Far π) (hA : ∀ i, neg (.inl (false, i)) = false)
    (hB : ∀ k, xor (neg (.inl (true, k)))
      (xor (neg (.inr (π.symm k))) (neg (.inr (π.symm (k + 1))))) = true) :
    IsPSigma (model π neg) := by
  obtain ⟨d, hd, hπ⟩ := h.affine
  have bV : Function.Bijective (fV (π 0) d) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fV_inj _ _ hd, by simp⟩
  have bE : Function.Bijective (fE (π 0) d) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fE_inj _ _ hd, by simp⟩
  refine Ext.switchIso_iff.2 ⟨fun v ↦ v.1 && neg (.inr (π.symm v.2)),
    Equiv.ofBijective _ bV, Equiv.ofBijective _ bE, ?_⟩
  rintro (⟨b, i⟩ | i)
  · constructor
    · have := ends_rim (π 0) d hd b i
      rw [← rot] at this
      exact this
    · cases b
      · refine (neg_false (π 0) d i).trans ?_
        change false = xor (neg (.inl (false, i))) (xor false false)
        rw [hA]; rfl
      · refine (neg_true (π 0) d i).trans ?_
        change true = xor (neg (.inl (true, i))) (xor (neg (.inr (π.symm i)))
          (neg (.inr (π.symm (finRotate 5 i)))))
        rw [rot, hB]
  · constructor
    · have := ends_spoke (π 0) d hd i
      rw [← hπ] at this
      exact this
    · refine (neg_spoke (π 0) d i).trans ?_
      change false = xor (neg (.inr i)) (xor false (neg (.inr (π.symm (π i)))))
      simp

/-! ## Exchange of the rims -/

/-- The signature after the exchange of the rims. -/
def swapNeg (π : Equiv.Perm (Fin 5)) (neg : (Bool × Fin 5) ⊕ Fin 5 → Bool) :
    (Bool × Fin 5) ⊕ Fin 5 → Bool
  | .inl (b, i) => neg (.inl (!b, i))
  | .inr i => neg (.inr (π.symm i))

/-- The exchange of the rims. -/
def boolNot : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

theorem swap_iso (π : Equiv.Perm (Fin 5)) (neg : (Bool × Fin 5) ⊕ Fin 5 → Bool) :
    SwitchIso (model π neg) (model π.symm (swapNeg π neg)) := by
  refine Ext.switchIso_iff.2 ⟨fun _ ↦ false, Equiv.prodCongr boolNot (Equiv.refl _),
    Equiv.sumCongr (Equiv.prodCongr boolNot (Equiv.refl _)) π, ?_⟩
  rintro (⟨b, i⟩ | i)
  · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    change neg (.inl (!(!b), i)) = xor (neg (.inl (b, i))) (xor false false)
    simp
  · refine ⟨Or.inr ⟨rfl, ?_⟩, ?_⟩
    · change (true, π.symm (π i)) = (true, i)
      simp
    · change neg (.inr (π.symm (π i))) = xor (neg (.inr i)) (xor false false)
      simp

/-! ## Reading the strip -/

theorem all_breaks {T : Strip (Fin 5)} {f : Fin 5 → Fin 5} (hl : T.len = 5)
    (hβ : T.β = (List.finRange 5).map f) (h : T.breaks = 5) (k : Fin 5) :
    if k.val + 1 = 5 then T.ρ (f k) = T.ρ (f (k + 1)) else T.ρ (f k) ≠ T.ρ (f (k + 1)) := by
  classical
  have hk : T.IsBreakAt k.val := by
    have hc : ((Finset.range T.len).filter fun k ↦ T.IsBreakAt k) = Finset.range T.len := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [Finset.card_range]
      unfold Strip.breaks at h
      refine hl.le.trans (h.ge.trans (le_of_eq ?_))
      congr
    have : k.val ∈ Finset.range T.len := by rw [hl]; exact Finset.mem_range.2 k.isLt
    rw [← hc] at this
    exact (Finset.mem_filter.1 this).2
  obtain ⟨i, i', h1, h2, h3⟩ := hk
  rw [hl] at h2 h3
  have e : ∀ j : Fin 5, T.β[j.val]? = some (f j) := by
    intro j; rw [hβ]; simp
  have e1 : (k.val + 1) % 5 = (k + 1 : Fin 5).val := by
    clear h1 h2 h3; revert k; decide
  rw [e] at h1
  rw [e1, e] at h2
  obtain rfl := Option.some.inj h1
  obtain rfl := Option.some.inj h2
  exact h3

theorem closing (neg : (Bool × Fin 5) ⊕ Fin 5 → Bool) (b : Bool) :
    closingSign neg b = if neg (.inl (b, 4)) = true then -1 else 1 := by
  have : (∃ i : Fin 5, i.val + 1 = 5 ∧ neg (.inl (b, i)) = true) ↔ neg (.inl (b, 4)) = true := by
    constructor
    · rintro ⟨i, hi, h⟩
      obtain rfl : i = 4 := Fin.ext (by simpa using hi)
      exact h
    · exact fun h ↦ ⟨4, rfl, h⟩
  unfold closingSign
  simp only [this]

theorem rim_pos {neg : (Bool × Fin 5) ⊕ Fin 5 → Bool} {b : Bool} (hc : InCutForm neg)
    (h : closingSign neg b = 1) (i : Fin 5) : neg (.inl (b, i)) = false := by
  by_cases hi : i.val + 1 < 5
  · exact hc b i hi
  · obtain rfl : i = 4 := Fin.ext (by have := i.isLt; change i.val = 4; omega)
    rw [closing] at h
    cases hn : neg (.inl (b, 4))
    · rfl
    · rw [hn] at h; exact absurd h (by decide)

theorem ratio_eq (a b : Bool) :
    ((if a then 1 else -1 : ℤˣ) = if b then 1 else -1) ↔ a = b := by
  revert a b; decide

theorem rim_neg {neg : (Bool × Fin 5) ⊕ Fin 5 → Bool} {b : Bool} (hc : InCutForm neg)
    (h : closingSign neg b = -1) {f : Fin 5 → Fin 5} {ρ : Fin 5 → ℤˣ}
    (hρ : ρ = fun i ↦ if neg (.inr i) then 1 else -1) (k : Fin 5)
    (hk : if k.val + 1 = 5 then ρ (f k) = ρ (f (k + 1)) else ρ (f k) ≠ ρ (f (k + 1))) :
    xor (neg (.inl (b, k))) (xor (neg (.inr (f k))) (neg (.inr (f (k + 1))))) = true := by
  subst hρ
  simp only [ne_eq, ratio_eq] at hk
  by_cases hi : k.val + 1 < 5
  · rw [hc b k hi]
    have : k.val + 1 ≠ 5 := by omega
    simp only [this, ↓reduceIte] at hk
    revert hk
    cases neg (.inr (f k)) <;> cases neg (.inr (f (k + 1))) <;> simp
  · have h5 : k.val + 1 = 5 := by have := k.isLt; omega
    simp only [h5, ↓reduceIte] at hk
    obtain rfl : k = 4 := Fin.ext (by change k.val = 4; omega)
    rw [closing] at h
    have : neg (.inl (b, 4)) = true := by
      cases hn : neg (.inl (b, 4))
      · rw [hn] at h; exact absurd h (by decide)
      · rfl
    rw [this, hk]; simp

theorem idx_beta (π : Equiv.Perm (Fin 5)) (x : Fin 5) :
    ((List.finRange 5).map π.symm).idxOf x = (π x).val := by
  have hn : ((List.finRange 5).map π.symm).Nodup :=
    (List.nodup_finRange 5).map π.symm.injective
  have hl : (π x).val < ((List.finRange 5).map π.symm).length := by simp
  have := hn.idxOf_getElem (π x).val hl
  simpa using this

theorem far_of_noCommonAdj {π : Equiv.Perm (Fin 5)} {neg : (Bool × Fin 5) ⊕ Fin 5 → Bool}
    (h : (modelStrip π neg).NoCommonAdj) : Far π := by
  have hv : ∀ i : Fin 5, (i.val + 1) % 5 = (i + 1).val := by decide
  have main : ∀ i, ¬ (π (i + 1) = π i + 1 ∨ π (i + 1) + 1 = π i) := by
    intro i hi
    have hne : i ≠ i + 1 := by clear hi; revert i; decide
    apply h i (i + 1)
    constructor
    · refine ⟨List.mem_finRange _, List.mem_finRange _, hne, Or.inl ?_⟩
      change ((List.finRange 5).idxOf i + 1) % (List.finRange 5).length =
        (List.finRange 5).idxOf (i + 1)
      rw [List.idxOf_finRange, List.idxOf_finRange, List.length_finRange, hv]
    · have hm : ∀ x, x ∈ (List.finRange 5).map π.symm := fun x ↦
        List.mem_map.2 ⟨π x, List.mem_finRange _, by simp⟩
      refine ⟨hm _, hm _, hne, ?_⟩
      change (((List.finRange 5).map π.symm).idxOf i + 1) %
          ((List.finRange 5).map π.symm).length = ((List.finRange 5).map π.symm).idxOf (i + 1) ∨
        (((List.finRange 5).map π.symm).idxOf (i + 1) + 1) %
          ((List.finRange 5).map π.symm).length = ((List.finRange 5).map π.symm).idxOf i
      rw [idx_beta, idx_beta, List.length_map, List.length_finRange, hv, hv]
      exact hi.imp (fun e ↦ by rw [e]) (fun e ↦ by rw [e])
  exact fun i ↦ ⟨fun e ↦ main i (Or.inl e), fun e ↦ main i (Or.inr e)⟩

/-- **The remark after Proposition 2.6**: the exceptional display is `P^σ` up to switching. -/
theorem modelPetersenStatement : ModelPetersenStatement := by
  intro π neg hc hadj hcase
  have hfar := far_of_noCommonAdj hadj
  rcases hcase with ⟨hA, hB, hD⟩ | ⟨hA, hB, hD⟩
  · exact isPSigma_of_far hfar (rim_pos hc hA) fun k ↦
      rim_neg hc hB (f := π.symm) (ρ := (modelStrip π neg).ρ) rfl k
        (all_breaks (T := modelStrip π neg) (by simp [Strip.len, modelStrip]) rfl hD k)
  · refine Ext.SwitchIso.trans (swap_iso π neg)
      (isPSigma_of_far hfar.symm (fun i ↦ rim_pos hc hB i) fun k ↦ ?_)
    have := rim_neg hc hA (f := id) (ρ := (modelStrip π neg).swap.ρ) rfl k
      (all_breaks (by simp [Strip.len, Strip.swap, modelStrip]) (List.map_id _).symm hD k)
    simpa [swapNeg] using this

end Pet
end SignedPermutationSnarks
end GraphPuzzles
