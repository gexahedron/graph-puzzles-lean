module

public import GraphPuzzles.RemovableCircuits.TaitColour
public import GraphPuzzles.RemovableCircuits.BridgeMain
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
# Displays with a proper three-edge-colouring

* `twoStatement`: the display with rims of length two has a removable circuit.
* `taitStatement`: a display without a removable circuit has odd rims of length at least five, and
  no two labels are consecutive on both rims.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Tait

open LoopMultigraph

variable {n : ℕ}

/-! ### Offsets -/

theorem rotate_val (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  obtain _ | m := n
  · exact i.elim0
  · have h := coe_finRotate i
    simp only [Fin.ext_iff, Fin.val_last] at h
    rw [h]
    simp only [Nat.add_right_cancel_iff]

theorem offset_eq (r i : Fin n) :
    offset r i = if r.val ≤ i.val then i.val - r.val else i.val + n - r.val := by
  have hr := r.isLt
  have hi := i.isLt
  unfold offset
  split_ifs with h
  · rw [show i.val + (n - r.val) = i.val - r.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem offset_lt (r i : Fin n) : offset r i < n := Nat.mod_lt _ (by have := r.isLt; omega)

theorem offset_rotate (r i : Fin n) :
    offset r (finRotate n i) = if offset r i + 1 = n then 0 else offset r i + 1 := by
  have hr := r.isLt
  have hi := i.isLt
  simp only [offset_eq, rotate_val]
  split_ifs <;> omega

theorem offset_eq_zero {r i : Fin n} : offset r i = 0 ↔ i = r := by
  have hr := r.isLt
  have hi := i.isLt
  rw [offset_eq, Fin.ext_iff]
  split_ifs <;> omega

/-! ### Colourings from alternating rims -/

/-- A criterion with the vertices written as the second ends of the rim edges. -/
theorem isColouring_of {π : Equiv.Perm (Fin n)} {col : PermEdge n → Fin 3}
    (h : ∀ x : Bool × Fin n,
      col (Sum.inl x) ≠ col (Sum.inl (x.1, finRotate n x.2)) ∧
      col (Sum.inl x) ≠ col (Sum.inr (lab π x)) ∧
      col (Sum.inl x) ≠ col (Sum.inr (lab π (x.1, finRotate n x.2)))) :
    IsColouring π col where
  rim x := by
    have := (h (x.1, (finRotate n).symm x.2)).1
    rwa [Equiv.apply_symm_apply] at this
  out x := (h x).2.1
  into x := by
    have := (h (x.1, (finRotate n).symm x.2)).2.2
    rwa [Equiv.apply_symm_apply] at this

/-- On even rims, alternate two colours on each rim and give the spokes the third colour. -/
theorem even_colouring (hn : n % 2 = 0) (π : Equiv.Perm (Fin n)) :
    IsColouring π (Sum.elim (fun x ↦ if x.2.val % 2 = 0 then 0 else 1) fun _ ↦ 2) := by
  refine isColouring_of fun ⟨b, i⟩ ↦ ?_
  have hi := i.isLt
  simp only [Sum.elim_inl, Sum.elim_inr, rotate_val]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | decide | omega

/-- The colour of a rim edge of offset `k` in the alternating colouring of a Hamilton circuit
that omits the rim edge of offset `n - 1`. -/
def hamColour (n k : ℕ) (f : Bool) : Fin 3 :=
  if k + 1 = n then 2 else if (k % 2 = 0) = (f = false) then 0 else 1

/-- The colour of the spokes: the two spokes `p` and `q` of the Hamilton circuit have the colours
one and zero. -/
def spokeColour (p q j : Fin n) : Fin 3 := if j = p then 1 else if j = q then 0 else 2

/-- One rim of odd length: the path from `r` around the rim to its predecessor alternates in the
colours zero and one, and the omitted edge has the colour two. -/
theorem ham_rim (hn : n % 2 = 1) (h3 : 3 ≤ n) (r i : Fin n) (f : Bool) (sc : Fin n → Fin 3)
    (h0 : sc r = if f then 0 else 1)
    (h1 : ∀ i, finRotate n i = r → sc i = if f then 1 else 0)
    (h2 : ∀ i, i ≠ r → finRotate n i ≠ r → sc i = 2) :
    hamColour n (offset r i) f ≠ hamColour n (offset r (finRotate n i)) f ∧
      hamColour n (offset r i) f ≠ sc i ∧
      hamColour n (offset r i) f ≠ sc (finRotate n i) := by
  have hlt := offset_lt r i
  have hs : ∀ i, sc i = if offset r i = 0 then (if f then 0 else 1)
      else if offset r i + 1 = n then (if f then 1 else 0) else 2 := by
    intro i
    have e1 : finRotate n i = r ↔ offset r i + 1 = n := by
      rw [← offset_eq_zero, offset_rotate]
      split_ifs <;> simp_all
    split_ifs with a b c d
    · rw [offset_eq_zero.mp a, h0, ite_eq_left b]
    · rw [offset_eq_zero.mp a, h0, ite_eq_right b]
    · rw [h1 i (e1.mpr c), ite_eq_left d]
    · rw [h1 i (e1.mpr c), ite_eq_right d]
    · exact h2 i (fun h ↦ a (offset_eq_zero.mpr h)) fun h ↦ c (e1.mp h)
  rw [hs, hs, offset_rotate]
  generalize offset r i = k at *
  unfold hamColour
  by_cases hk : k + 1 = n <;> cases f <;> simp only [hk, Bool.false_eq_true, ite_true, ite_false, eq_iff_iff, iff_true, iff_false,
    reduceCtorEq] <;>
    refine ⟨?_, ?_, ?_⟩ <;> (try split_ifs) <;> omega

/-- Two labels consecutive on both rims: on odd rims, the Hamilton circuit through the two spokes
gives a proper colouring. -/
theorem ham_colouring (hn : n % 2 = 1) (h3 : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (h : ¬ NoCommonAdjacency π) : ∃ col, IsColouring π col := by
  have hne : ∀ i : Fin n, finRotate n i ≠ i := by
    intro i hi
    have := congrArg Fin.val hi
    rw [rotate_val] at this
    have := i.isLt
    split_ifs at * <;> omega
  have hrot := (finRotate n).injective
  simp only [NoCommonAdjacency, not_forall, not_and_or, not_not] at h
  obtain ⟨i, h⟩ := h
  -- the omitted edge of the second rim ends at `r`
  obtain ⟨r, f, hr0, hr1⟩ : ∃ (r : Fin n) (f : Bool),
      π.symm r = (if f then i else finRotate n i) ∧
      ∀ k, finRotate n k = r → π.symm k = (if f then finRotate n i else i) := by
    rcases h with h | h
    · refine ⟨π (finRotate n i), false, by simp, fun k hk ↦ ?_⟩
      rw [h] at hk
      simp [hrot hk]
    · refine ⟨π i, true, by simp, fun k hk ↦ ?_⟩
      rw [← h] at hk
      simp [hrot hk]
  refine ⟨Sum.elim (fun x ↦ if x.1 then hamColour n (offset r x.2) f
    else hamColour n (offset (finRotate n i) x.2) false) (spokeColour (finRotate n i) i),
    isColouring_of ?_⟩
  rintro ⟨b, k⟩
  cases b
  · simp only [Sum.elim_inl, Sum.elim_inr, lab, Bool.false_eq_true, ite_false]
    refine ham_rim hn h3 _ k false (spokeColour (finRotate n i) i) ?_ ?_ ?_
    · simp [spokeColour]
    · intro k hk
      rw [hrot hk, spokeColour, ite_eq_right (hne i).symm]
      simp
    · intro k hk hk'
      rw [spokeColour, ite_eq_right hk, ite_eq_right fun h ↦ hk' (congrArg _ h)]
  · simp only [Sum.elim_inl, Sum.elim_inr, lab, ite_true]
    refine ham_rim hn h3 r k f (fun k ↦ spokeColour (finRotate n i) i (π.symm k)) ?_ ?_ ?_
    · rw [hr0]
      cases f
      · simp [spokeColour]
      · simp only [spokeColour, ite_true, ite_eq_right (hne i).symm]
    · intro k hk
      rw [hr1 k hk]
      cases f
      · simp only [spokeColour, Bool.false_eq_true, ite_false, ite_true, ite_eq_right (hne i).symm]
      · simp [spokeColour]
    · intro k hk hk'
      have a : π.symm k ≠ (if f then i else finRotate n i) :=
        fun h ↦ hk (π.symm.injective (h.trans hr0.symm))
      have b : π.symm k ≠ (if f then finRotate n i else i) := by
        have := hr1 ((finRotate n).symm r) (Equiv.apply_symm_apply _ _)
        rw [← this]
        intro h
        exact hk' (by rw [π.symm.injective h, Equiv.apply_symm_apply])
      cases f <;> simp_all [spokeColour]

/-- On rims of length three any two labels are consecutive. -/
theorem three_adjacency : ∀ π : Equiv.Perm (Fin 3), ¬ NoCommonAdjacency π := by
  unfold NoCommonAdjacency
  decide

/-- **Displays without a proper colouring.** A display without a removable circuit has odd rims of
length at least five, and no two labels are consecutive on both rims. -/
theorem taitStatement (hL : LayerCoverStatement) (hF : FullCoverStatement) : TaitStatement := by
  intro n π h3 hR
  have hodd : n % 2 = 1 := by
    by_contra h
    exact hR (removable_of_colouring hL hF h3 (even_colouring (by omega) π))
  have hN : NoCommonAdjacency π := by
    by_contra h
    obtain ⟨col, hc⟩ := ham_colouring hodd h3 π h
    exact hR (removable_of_colouring hL hF h3 hc)
  refine ⟨hodd, ?_, hN⟩
  by_contra h5
  obtain rfl : n = 3 := by omega
  exact three_adjacency π hN

/-! ### Rims of length two -/

/-- The two spokes and one edge of each rim. -/
def square : Finset (PermEdge 2) :=
  {Sum.inl (false, 0), Sum.inl (true, 0), Sum.inr 0, Sum.inr 1}

theorem square_adjacent : ∀ π : Equiv.Perm (Fin 2),
    (permGraph π).EdgeAdjacent (Sum.inl (false, 0)) (Sum.inr 0) ∧
    (permGraph π).EdgeAdjacent (Sum.inl (false, 0)) (Sum.inr 1) ∧
    (permGraph π).EdgeAdjacent (Sum.inr 0) (Sum.inl (true, 0)) := by
  unfold EdgeAdjacent
  decide

theorem square_degree : ∀ (π : Equiv.Perm (Fin 2)) (v : Bool × Fin 2),
    (permGraph π).degreeIn square v = 2 := by
  decide +kernel

/-- The circuit of length four through the two spokes. -/
def squareCircuit (π : Equiv.Perm (Fin 2)) : (permGraph π).OrdinaryCircuit where
  edges := square
  nonempty := ⟨Sum.inr 0, by decide⟩
  connected := by
    obtain ⟨h0, h1, h2⟩ := square_adjacent π
    have s0 : Relation.ReflTransGen (fun x y ↦ x ∈ square ∧ y ∈ square ∧
        (permGraph π).EdgeAdjacent x y) (Sum.inl (false, 0)) (Sum.inr 0) :=
      .single ⟨by decide, by decide, h0⟩
    refine ⟨Sum.inl (false, 0), by decide, fun e he ↦ ?_⟩
    simp only [square, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact .refl
    · exact s0.tail ⟨by decide, by decide, h2⟩
    · exact s0
    · exact .single ⟨by decide, by decide, h1⟩
  twoRegular v _ := square_degree π v

/-- The colouring `c` is constant along the retained edges that avoid the vertex `v`. -/
def Respects (π : Equiv.Perm (Fin 2)) (v : Option (Bool × Fin 2)) (c : Bool × Fin 2 → Bool) :
    Prop :=
  ∀ e, e ∉ square ∩ permRim 2 → some ((permGraph π).endAt e 0) ≠ v →
    some ((permGraph π).endAt e 1) ≠ v →
    c ((permGraph π).endAt e 0) = c ((permGraph π).endAt e 1)

instance (π : Equiv.Perm (Fin 2)) (v : Option (Bool × Fin 2)) (c : Bool × Fin 2 → Bool) :
    Decidable (Respects π v c) := by
  unfold Respects
  infer_instance

/-- The residual graph is again a circuit of length four: it is connected, also after the deletion
of one vertex. -/
theorem square_residual : ∀ (π : Equiv.Perm (Fin 2)) (v : Option (Bool × Fin 2))
    (c : Bool × Fin 2 → Bool), Respects π v c →
    ∀ x y, some x ≠ v → some y ≠ v → c x = c y := by
  decide +kernel

/-- **Rims of length two.** The circuit through the two spokes and one edge of each rim is
removable. -/
theorem twoStatement : TwoStatement := by
  intro π
  refine ⟨squareCircuit π, by decide, fun c hc x y ↦ ?_, fun v c hc x y hx hy ↦ ?_⟩
  · exact square_residual π none c (fun e he _ _ ↦ hc ⟨e, he⟩) x y (by simp) (by simp)
  · have hv : ∀ {z}, z ≠ v → some z ≠ some v := fun h h' ↦ h (Option.some.inj h')
    exact square_residual π (some v) c
      (fun e he h0 h1 ↦ hc ⟨e, he⟩ (fun h ↦ h0 (congrArg some h)) fun h ↦ h1 (congrArg some h))
      x y (hv hx) (hv hy)

end Tait
end RemovableCircuits
end GraphPuzzles
