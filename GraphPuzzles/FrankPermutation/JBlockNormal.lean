module

public import GraphPuzzles.FrankPermutation.JBlockBasic
public import GraphPuzzles.RemovableCircuits.BridgeIso

@[expose] public section

/-!
# Rotating the rims

Both rims are rotated so that a given common interval occupies the last positions
(`BlockNormalStatement`).
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JBlock

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-- The rotation of a rim that brings the position `0` to `a`. -/
def rot (a : Fin n) : Equiv.Perm (Fin n) where
  toFun i := sh a i.val
  invFun j := ⟨off a j, off_lt a j⟩
  left_inv i := Fin.ext (Cover.off_sh a i.isLt)
  right_inv j := Cover.sh_off a j

theorem rot_apply (a i : Fin n) : rot a i = sh a i.val := rfl

theorem rot_symm_val (a j : Fin n) : ((rot a).symm j).val = off a j := rfl

theorem rot_sh (a i : Fin n) (k : ℕ) : rot a (sh i k) = sh (rot a i) k := by
  apply Fin.ext
  change (a.val + (i.val + k) % n) % n = ((a.val + i.val) % n + k) % n
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

theorem rot_next (a i : Fin n) : rot a (finRotate n i) = finRotate n (rot a i) := by
  rw [Cover.finRotate_eq_sh, Cover.finRotate_eq_sh, rot_sh]

theorem rot_symm_next (a i : Fin n) :
    (rot a).symm (finRotate n i) = finRotate n ((rot a).symm i) := by
  rw [Equiv.symm_apply_eq, rot_next, Equiv.apply_symm_apply]

theorem off_rot (a s i : Fin n) : off (rot a s) (rot a i) = off s i := by
  conv_lhs => rw [← Cover.sh_off s i, rot_sh]
  exact Cover.off_sh _ (off_lt s i)

theorem interval_rot (a : Fin n) (I : Finset (Fin n)) :
    IsInterval (I.image (rot a)) ↔ IsInterval I := by
  have hm : ∀ i, rot a i ∈ I.image (rot a) ↔ i ∈ I := by simp
  constructor
  · rintro ⟨s, l, h0, hl, h⟩
    refine ⟨(rot a).symm s, l, h0, hl, fun i ↦ ?_⟩
    rw [← hm, h, ← off_rot a ((rot a).symm s) i, Equiv.apply_symm_apply]
  · rintro ⟨s, l, h0, hl, h⟩
    refine ⟨rot a s, l, h0, hl, fun j ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (rot a).surjective j
    rw [hm, h, off_rot]

/-- The arrangement after the rotation of both rims. -/
def turned (a b : Fin n) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (rot a).trans (π.trans (rot b).symm)

theorem turned_apply (a b : Fin n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    turned a b π i = (rot b).symm (π (rot a i)) := rfl

theorem common_turned (a b : Fin n) (π : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    CommonInterval (turned a b π) I ↔ CommonInterval π (I.image (rot a)) := by
  have h : (I.image (rot a)).image π = (I.image (turned a b π)).image (rot b) := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun i _ ↦ ?_
    simp only [Function.comp_apply, turned_apply, Equiv.apply_symm_apply]
  unfold CommonInterval
  rw [h, interval_rot, interval_rot]

theorem adj_turned (a b : Fin n) {π : Equiv.Perm (Fin n)} (h : NoCommonAdjacency π) :
    NoCommonAdjacency (turned a b π) := by
  intro i
  have h1 := h (rot a i)
  simp only [turned_apply, rot_next, ← rot_symm_next, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  exact h1

theorem min_turned (a b : Fin n) {π : Equiv.Perm (Fin n)} {m : ℕ} (h : MinEven π m) :
    MinEven (turned a b π) m := by
  obtain ⟨h4, h2, h5, ⟨D, hD, hm⟩, hmin⟩ := h
  have hc : ∀ I : Finset (Fin n), (I.image (rot a)).card = I.card := fun I ↦
    Finset.card_image_of_injective I (rot a).injective
  refine ⟨h4, h2, h5, ⟨D.image (rot a).symm, ?_, ?_⟩, fun I hI h2 h4 h4' ↦ ?_⟩
  · rw [common_turned, Finset.image_image]
    simpa using hD
  · rw [Finset.card_image_of_injective _ (rot a).symm.injective, hm]
  · have := hmin _ ((common_turned a b π I).1 hI)
    rw [hc] at this
    exact this h2 h4 h4'

/-- Rotating the rims gives an isomorphic graph. -/
theorem iso_turned (a b : Fin n) (π : Equiv.Perm (Fin n)) :
    Nonempty (EndpointIso (permGraph π) (permGraph (turned a b π))) := by
  let r : Bool → Equiv.Perm (Fin n) := fun c ↦ if c then (rot b).symm else (rot a).symm
  have hr : ∀ c i, r c (finRotate n i) = finRotate n (r c i) := by
    intro c i
    cases c
    · exact rot_symm_next a i
    · exact rot_symm_next b i
  let g : Bool × Fin n → Bool × Fin n := fun x ↦ (x.1, r x.1 x.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨c, i⟩ ⟨c', i'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      change c = c' at h1
      subst h1
      exact Prod.ext rfl ((r c).injective h2)
    · rintro ⟨c, i⟩
      exact ⟨(c, (r c).symm i), Prod.ext rfl ((r c).apply_symm_apply i)⟩
  refine ⟨Bridge.isoOfJoins g hg (Sum.map g (rot a).symm)
    (hg.sumMap (rot a).symm.bijective) ?_⟩
  rintro (⟨c, i⟩ | i)
  · refine .inl ⟨rfl, ?_⟩
    change (c, finRotate n (r c i)) = (c, r c (finRotate n i))
    rw [hr]
  · refine .inl ⟨rfl, ?_⟩
    change (true, turned a b π ((rot a).symm i)) = (true, (rot b).symm (π i))
    rw [turned_apply, Equiv.apply_symm_apply]

/-- A common interval can be brought to the end of both rims. -/
theorem blockNormal : BlockNormalStatement := by
  rintro k m π hk hm ⟨D, ⟨⟨s, l, h0, hl, hs⟩, t, l', h0', hl', ht⟩, hD⟩
  have hc := card_interval hl.le hs
  have hc' := card_interval hl'.le ht
  rw [Finset.card_image_of_injective _ π.injective] at hc'
  obtain rfl : l = m := by omega
  obtain rfl : l' = l := by omega
  set a := sh s l' with ha
  set b := sh t l' with hb
  have key : ∀ i : Fin (k + l'), i.val < k → (turned a b π i).val < k := by
    intro i hi
    have h1 : rot a i ∈ Dᶜ := by
      rw [compl_mem hl hs, ← ha, rot_apply, Cover.off_sh a i.isLt]
      omega
    have h2 : π (rot a i) ∈ (D.image π)ᶜ := by
      rw [← image_compl]
      exact Finset.mem_image_of_mem _ h1
    rw [compl_mem hl' ht, ← hb] at h2
    rw [turned_apply, rot_symm_val]
    omega
  let f : Fin k → Fin k := fun i ↦ ⟨(turned a b π (Fin.castAdd l' i)).val, key _ i.isLt⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h1 := congrArg Fin.val hij
    exact Fin.castAdd_injective k l' ((turned a b π).injective (Fin.ext h1))
  exact ⟨turned a b π, Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf),
    iso_turned a b π, fun i ↦ Fin.ext rfl, adj_turned a b, min_turned a b⟩

end JBlock
end FrankPermutation
end GraphPuzzles
