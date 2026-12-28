module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Binary words on four groups: the affine system

The words counted by `Bin4Statement` are the solutions of `L t = r` for a linear map `L` between
spaces of dimension sixteen over the field with two elements. Their number is odd iff `L` is
injective.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Bin

/-- The field with two elements. -/
abbrev F : Type := ZMod 2

/-- The sixteen terminals. -/
abbrev T : Type := Fin 4 × Fin 4

theorem add_self (z : F) : z + z = 0 := by revert z; decide

theorem eq_of_add {a b : F} (h : a + b = 0) : a = b := by revert a b; decide

/-- The words with equal values on the two terminals of every pair. -/
def Inv (J : Equiv.Perm T) : Submodule F (T → F) where
  carrier := {t | ∀ x, t (J x) = t x}
  add_mem' ha hb x := by simp only [Pi.add_apply]; rw [ha x, hb x]
  zero_mem' _ := rfl
  smul_mem' c t ht x := by simp only [Pi.smul_apply]; rw [ht x]

/-- The sums over the pairs. -/
def pairSum (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) : (T → F) →ₗ[F] Inv J where
  toFun t := ⟨fun x => t x + t (J x), fun x => by
    change t (J x) + t (J (J x)) = t x + t (J x)
    rw [hJ, add_comm]⟩
  map_add' s t := by ext x; simp only [Pi.add_apply, Submodule.coe_add]; ring
  map_smul' c t := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, RingHom.id_apply]; ring

theorem pairSum_ker (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) :
    LinearMap.ker (pairSum J hJ) = Inv J := by
  ext t
  rw [LinearMap.mem_ker]
  constructor
  · intro h x
    have := congrFun (congrArg Subtype.val h) x
    exact (eq_of_add this).symm
  · intro h
    ext x
    change t x + t (J x) = 0
    rw [h x, add_self]

/-- The position of a terminal in the lexicographic order. -/
def pos (x : T) : ℕ := 4 * x.1.val + x.2.val

theorem pos_inj {x y : T} (h : pos x = pos y) : x = y := by
  unfold pos at h
  ext <;> omega

theorem pairSum_range (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hf : ∀ x, J x ≠ x) :
    LinearMap.range (pairSum J hJ) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro v
  refine ⟨fun x => if pos x < pos (J x) then v.1 x else 0, ?_⟩
  ext x
  change (if pos x < pos (J x) then v.1 x else 0) +
    (if pos (J x) < pos (J (J x)) then v.1 (J x) else 0) = v.1 x
  rw [hJ, v.2 x]
  have : pos x ≠ pos (J x) := fun h => hf x (pos_inj h).symm
  split_ifs <;> first | omega | simp

theorem finrank_inv (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hf : ∀ x, J x ≠ x) :
    Module.finrank F (Inv J) = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker (pairSum J hJ)
  rw [pairSum_range J hJ hf, pairSum_ker, finrank_top] at h
  have h16 : Module.finrank F (T → F) = 16 := by
    rw [Module.finrank_fintype_fun_eq_card]; rfl
  omega

/-- The left sides of the eight equations of `bin4`. -/
def eqs : (T → F) →ₗ[F] (Fin 3 → F) × (Fin 3 → F) × F × F where
  toFun t := (fun i => t (0, i.castSucc) + t (0, 3), fun i => t (2, i.castSucc) + t (2, 3),
    ∑ i, t (1, i), t (3, 3))
  map_add' s t := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext i; simp only [Pi.add_apply, Prod.fst_add]; ring
    · funext i; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Finset.sum_add_distrib]
  map_smul' c t := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext i; simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]; ring
    · funext i
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
        Finset.mul_sum]

/-- The linear map of the system. -/
def L (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) :
    (T → F) →ₗ[F] Inv J × ((Fin 3 → F) × (Fin 3 → F) × F × F) :=
  (pairSum J hJ).prod eqs

theorem inj_iff_surj (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hf : ∀ x, J x ≠ x) :
    Function.Injective (L J hJ) ↔ Function.Surjective (L J hJ) := by
  apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  simp only [Module.finrank_prod, finrank_inv J hJ hf, Module.finrank_fintype_fun_eq_card,
    Module.finrank_self, Fintype.card_prod, Fintype.card_fin]

/-- The number of solutions is odd iff the map is injective. -/
theorem card_odd_iff (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hf : ∀ x, J x ≠ x)
    (r : Inv J × ((Fin 3 → F) × (Fin 3 → F) × F × F)) :
    Nat.card {s : T → F // L J hJ s = r} % 2 = 1 ↔ Function.Injective (L J hJ) := by
  classical
  constructor
  · intro h
    by_contra hinj
    have : ∃ v, L J hJ v = 0 ∧ v ≠ 0 := by
      by_contra hcon
      apply hinj
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra h0
      exact hcon ⟨v, hv, h0⟩
    obtain ⟨v, hv, hv0⟩ := this
    have key : ∑ _s : {s : T → F // L J hJ s = r}, (1 : F) = 0 := by
      refine Finset.sum_involution
        (fun s _ => ⟨s.1 + v, by rw [map_add, hv, add_zero]; exact s.2⟩) ?_ ?_ ?_ ?_
      · intro s _; exact add_self 1
      · intro s _ _ hs
        exact hv0 (by simpa using congrArg Subtype.val hs)
      · intro s _; exact Finset.mem_univ _
      · intro s _
        ext x
        change s.1 x + v x + v x = s.1 x
        rw [add_assoc, add_self, add_zero]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ZMod.natCast_eq_zero_iff, ← Nat.card_eq_fintype_card] at key
    omega
  · intro hinj
    obtain ⟨s, hs⟩ := (inj_iff_surj J hJ hf).1 hinj r
    have : Nat.card {s : T → F // L J hJ s = r} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (hinj (a.2.trans b.2.symm))⟩, ⟨⟨s, hs⟩⟩⟩
    rw [this]

/-- The colour as an element of the field. -/
def enc (c : Fin 4) : F := (c.val : F)

/-- The binary colour of an element of the field. -/
def dec (z : F) : Fin 4 := if z = 0 then 0 else 1

theorem dec_enc : ∀ c : Fin 4, c.val < 2 → dec (enc c) = c := by decide
theorem enc_dec : ∀ z : F, enc (dec z) = z := by decide
theorem dec_lt : ∀ z : F, (dec z).val < 2 := by decide

/-- The right side of the system. -/
def rhs (J : Equiv.Perm T) (δ : T → ℕ) (hδ : ∀ x, δ (J x) = δ x) :
    Inv J × ((Fin 3 → F) × (Fin 3 → F) × F × F) :=
  (⟨fun x => (δ x : F), fun x => congrArg (fun n : ℕ => (n : F)) (hδ x)⟩, fun _ => 1, fun _ => 1, 1, 1)

theorem ne_iff : ∀ a b : Fin 4, a.val < 2 → b.val < 2 → (a ≠ b ↔ enc a + enc b = 1) := by decide

theorem one_iff : ∀ a : Fin 4, a.val < 2 → (a = 1 ↔ enc a = 1) := by decide

theorem pair_iff (a b : Fin 4) (d : ℕ) :
    (a.val + b.val + d) % 2 = 0 ↔ enc a + enc b = (d : F) := by
  have h : (((a.val + b.val + d : ℕ)) : F) = 0 ↔ (a.val + b.val + d) % 2 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; omega
  rw [← h]
  push_cast
  change enc a + enc b + (d : F) = 0 ↔ _
  constructor
  · exact eq_of_add
  · intro h; rw [h, add_self]

theorem sum_iff (a b c d : Fin 4) :
    (a.val + b.val + c.val + d.val) % 2 = 1 ↔ enc a + enc b + enc c + enc d = 1 := by
  revert a b c d; decide

theorem solves_iff (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (δ : T → ℕ)
    (hδ : ∀ x, δ (J x) = δ x) (t : GWord 4) (ht : ∀ x, (t x).val < 2) :
    (t ∈ bin4 ∧ ∀ x, ((t x).val + (t (J x)).val + δ x) % 2 = 0) ↔
      L J hJ (fun x => enc (t x)) = rhs J δ hδ := by
  have hA : ∀ g : Fin 4, (∀ i : Fin 4, i ≠ 3 → t (g, i) ≠ t (g, 3)) ↔
      (fun i : Fin 3 => enc (t (g, i.castSucc)) + enc (t (g, 3))) = fun _ => (1 : F) := by
    intro g
    constructor
    · intro h
      funext i
      exact (ne_iff _ _ (ht _) (ht _)).1 (h _ (by revert i; decide))
    · intro h i hi
      have hi' : i.val < 3 := by
        have : i.val ≠ 3 := fun h => hi (Fin.ext h)
        omega
      exact (ne_iff _ _ (ht _) (ht _)).2 (congrFun h ⟨i.val, hi'⟩)
  have hP : (∀ x, ((t x).val + (t (J x)).val + δ x) % 2 = 0) ↔
      pairSum J hJ (fun x => enc (t x)) = (rhs J δ hδ).1 := by
    constructor
    · intro h; ext x; exact (pair_iff _ _ _).1 (h x)
    · intro h x; exact (pair_iff _ _ _).2 (congrFun (congrArg Subtype.val h) x)
  have hS := sum_iff (t (1, 0)) (t (1, 1)) (t (1, 2)) (t (1, 3))
  rw [← Fin.sum_univ_four (fun i => enc (t (1, i)))] at hS
  have hb : t ∈ bin4 ↔ (∀ x, (t x).val < 2) ∧ (∀ i : Fin 4, i ≠ 3 → t (0, i) ≠ t (0, 3)) ∧
    (∀ i : Fin 4, i ≠ 3 → t (2, i) ≠ t (2, 3)) ∧
    ((t (1, 0)).val + (t (1, 1)).val + (t (1, 2)).val + (t (1, 3)).val) % 2 = 1 ∧
    t (3, 3) = 1 := Iff.rfl
  rw [hb, hP, hA 0, hA 2, hS, one_iff _ (ht _)]
  constructor
  · rintro ⟨⟨_, h1, h2, h3, h4⟩, h5⟩
    exact Prod.ext h5 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
  · intro h
    have h5 := congrArg Prod.fst h
    have h1 := congrArg (fun z => z.2.1) h
    have h2 := congrArg (fun z => z.2.2.1) h
    have h3 := congrArg (fun z => z.2.2.2.1) h
    have h4 := congrArg (fun z => z.2.2.2.2) h
    exact ⟨⟨ht, h1, h2, h3, h4⟩, h5⟩

theorem card_eq (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (δ : T → ℕ)
    (hδ : ∀ x, δ (J x) = δ x) :
    Nat.card {t : GWord 4 // t ∈ bin4 ∧ ∀ x, ((t x).val + (t (J x)).val + δ x) % 2 = 0} =
      Nat.card {s : T → F // L J hJ s = rhs J δ hδ} := by
  refine Nat.card_congr
    { toFun := fun t => ⟨fun x => enc (t.1 x), (solves_iff J hJ δ hδ t.1 t.2.1.1).1 t.2⟩
      invFun := fun s => ⟨fun x => dec (s.1 x),
        (solves_iff J hJ δ hδ _ fun x => dec_lt _).2 (by simp only [enc_dec]; exact s.2)⟩
      left_inv := fun t => Subtype.ext (funext fun x => dec_enc _ (t.2.1.1 x))
      right_inv := fun s => Subtype.ext (funext fun x => enc_dec _) }

end Bin
end BergeFulkersonPermutation
end GraphPuzzles
