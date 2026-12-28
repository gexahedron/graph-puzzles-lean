module

public import GraphPuzzles.FrankPermutation.RuleArcs
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree

@[expose] public section

/-!
# The path rule

Lemma 7.4 of *Graph Puzzles IV.9*: the selected edges and the spokes outside the sequence form a
matching of size `n - 1`, and the graph without it is bipartite.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Rule

open LoopMultigraph RemovableCircuits Frank
open BergeFulkersonPermutation (spokeAt sh off)
open BergeFulkersonPermutation.Cover (ind degreeIn_perm finRotate_eq_sh sh_sh sh_off sh_zero)

variable {n : ℕ}

theorem rimA_pow (i : Fin n) (k : ℕ) : (rimA n ^ k) i = sh i k := by
  induction k with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, sh_zero]
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, rimA, finRotate_eq_sh, sh_sh]

theorem rimA_trans (x y : Fin n) : ∃ k : ℕ, (rimA n ^ k) x = y :=
  ⟨off x y, by rw [rimA_pow, sh_off]⟩

theorem rimB_apply (π : Equiv.Perm (Fin n)) (i : Fin n) :
    rimB π i = π.symm (finRotate n (π i)) := rfl

theorem rimB_pow (π : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) :
    (rimB π ^ k) i = π.symm ((rimA n ^ k) (π i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, rimB_apply,
      Equiv.apply_symm_apply]
    rfl

theorem rimB_trans (π : Equiv.Perm (Fin n)) (x y : Fin n) : ∃ k : ℕ, (rimB π ^ k) x = y :=
  (rimA_trans (π x) (π y)).imp fun k hk ↦ by rw [rimB_pow, hk, Equiv.symm_apply_apply]

/-- The rim edges selected by the label sets `S` on the first and `T` on the second rim. -/
def rimEdges (π : Equiv.Perm (Fin n)) (S T : Finset (Fin n)) : Finset (Bool × Fin n) :=
  Finset.univ.filter fun e ↦ if e.1 then π.symm e.2 ∈ T else e.2 ∈ S

theorem mem_rimEdges_false {π : Equiv.Perm (Fin n)} {S T : Finset (Fin n)} {q : Fin n} :
    (false, q) ∈ rimEdges π S T ↔ q ∈ S := by simp [rimEdges]

theorem mem_rimEdges_true {π : Equiv.Perm (Fin n)} {S T : Finset (Fin n)} {q : Fin n} :
    (true, q) ∈ rimEdges π S T ↔ π.symm q ∈ T := by simp [rimEdges]

theorem card_rimEdges (π : Equiv.Perm (Fin n)) (S T : Finset (Fin n)) :
    (rimEdges π S T).card = S.card + T.card := by
  rw [rimEdges, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [Equiv.sum_comp π.symm fun q ↦ if q ∈ T then 1 else 0, Nat.add_comm]
  simp

theorem decide_ne {a b : ℤˣ} (h : b = - a) : decide (a = 1) ≠ decide (b = 1) := by
  subst h
  revert a
  decide

/-- At most one of the three edges at a vertex is in the matching. -/
theorem three_le {A B C D : Prop} {iA : Decidable A} {iB : Decidable B} {iD : Decidable D}
    (h1 : A → C) (h2 : B → C) (h3 : B → ¬ A) (h4 : D → ¬ C) :
    (if A then 1 else 0) + (if B then 1 else 0) + (if D then 1 else 0) ≤ 1 := by
  by_cases a : A <;> by_cases b : B <;> by_cases d : D <;> simp_all

/-- The path rule for a direction `α` of the first rim and a direction `β` of the second. -/
theorem directed_case {κ : Type} {π α β : Equiv.Perm (Fin n)} (hd : Directed π α β)
    {X : Finset κ} {lb : κ → Fin n} {HP VP : κ → κ → Bool} {s : κ → ℤˣ}
    (hinj : Set.InjOn lb X)
    (hH : ∀ x ∈ X, ∀ y ∈ X, HP x y = true → lb y = α (lb x))
    (hV : ∀ x ∈ X, ∀ y ∈ X, VP x y = true → lb y = β (lb x))
    (hH' : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ¬ (HP x y = true ∧ HP y z = true))
    (hV' : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ¬ (VP x y = true ∧ VP y z = true))
    (hcard : pairCount X HP + pairCount X VP + 1 = X.card)
    (hA : ArcRule α X lb HP s) (hB : ArcRule β X lb VP s) : HasMatching π := by
  classical
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨S, σ, hS, hS1, hS2, hS3⟩ := exists_rim rimA_trans hd.1 hX hinj hH hH' hA
  obtain ⟨T, τ, hT, hT1, hT2, hT3⟩ := exists_rim (rimB_trans π) hd.2 hX hinj hV hV' hB
  have hI : ∀ i, i ∈ X.image lb ↔ ∃ x ∈ X, lb x = i := fun i ↦ Finset.mem_image
  have hIc : (X.image lb).card = X.card := Finset.card_image_of_injOn hinj
  refine ⟨(rimEdges π S T).disjSum (X.image lb)ᶜ,
    fun x ↦ if x.1 then decide (- τ (π.symm x.2) = 1) else decide (σ x.2 = 1), ?_, ?_, ?_⟩
  · rintro ⟨b, q⟩
    rw [degreeIn_perm]
    simp only [ind, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_compl]
    cases b
    · obtain ⟨p, rfl⟩ := (finRotate n).surjective q
      simp only [mem_rimEdges_false, spokeAt, Equiv.symm_apply_apply]
      have h1 : finRotate n p ∈ S → finRotate n p ∈ X.image lb := fun h ↦ (hI _).mpr (hS1 _ h).1
      have h2 : p ∈ S → finRotate n p ∈ X.image lb := fun h ↦ (hI _).mpr (hS1 _ h).2.1
      have h3 : p ∈ S → finRotate n p ∉ S := fun h ↦ (hS1 _ h).2.2
      exact three_le h1 h2 h3 fun h ↦ h
    · obtain ⟨p, rfl⟩ := (π.trans (finRotate n)).surjective q
      simp only [mem_rimEdges_true, spokeAt, Equiv.trans_apply, Equiv.symm_apply_apply]
      have h1 : rimB π p ∈ T → rimB π p ∈ X.image lb := fun h ↦ (hI _).mpr (hT1 _ h).1
      have h2 : p ∈ T → rimB π p ∈ X.image lb := fun h ↦ (hI _).mpr (hT1 _ h).2.1
      have h3 : p ∈ T → rimB π p ∉ T := fun h ↦ (hT1 _ h).2.2
      exact three_le h1 h2 h3 fun h ↦ h
  · have h1 := Finset.card_le_univ (X.image lb)
    rw [Fintype.card_fin] at h1
    rw [Finset.card_disjSum, card_rimEdges, Finset.card_compl, Fintype.card_fin]
    omega
  · rintro (⟨b, q⟩ | q) he
    · rw [Finset.inl_mem_disjSum] at he
      cases b
      · rw [mem_rimEdges_false] at he
        exact decide_ne (hS3 q he)
      · rw [mem_rimEdges_true] at he
        have h := hT3 _ he
        rw [rimB_apply, Equiv.apply_symm_apply] at h
        exact decide_ne (congrArg Neg.neg h)
    · rw [Finset.inr_mem_disjSum, Finset.mem_compl, not_not, hI] at he
      obtain ⟨x, hx, rfl⟩ := he
      refine decide_ne (a := σ (lb x)) (b := - τ (π.symm (π (lb x)))) ?_
      rw [Equiv.symm_apply_apply, hS2 x hx, hT2 x hx]

/-- **Lemma 7.4.** The path rule. -/
theorem ruleStatement : RuleStatement := by
  intro κ _ n π α β _ hd X lb HP VP s hinj hH hV hH' hV' hcard hA hB
  rcases hd with hd | hd
  · exact directed_case hd hinj hH hV hH' hV' hcard hA hB
  · exact directed_case hd hinj hV hH hV' hH' (by omega) hB hA

end Rule
end FrankPermutation
end GraphPuzzles
