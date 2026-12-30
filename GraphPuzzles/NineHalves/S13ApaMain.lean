module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.FrankPermutation.OddnessMain
public import GraphPuzzles.FrankPermutation.FMoveBasic
public import GraphPuzzles.RemovableCircuits.TaitMain

@[expose] public section

/-!
# The two closing edges lie on different circuits of `F`

The
`2`-factor `(capMatching q)ᶜ` of the even closure `C` is obtained from the `2`-factor `F` of `E` by
replacing the two closing edges by paths through the new vertices. If the closing edges lie on one
circuit of `F`, then the new vertices lie on one circuit of the new `2`-factor, so every circuit
of it contains with a vertex also the other end of its spoke, and has even length.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Apa

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

variable {q : ℕ}

theorem capPerm_castSucc (ρ : Equiv.Perm (Fin q)) (i : Fin q) :
    capPerm ρ i.castSucc = (ρ i).castSucc := by
  have h : finSumFinEquiv.symm i.castSucc = (Sum.inl i : Fin q ⊕ Fin 1) := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [capPerm, Equiv.trans_apply, h]
  rfl

theorem capPerm_last (ρ : Equiv.Perm (Fin q)) : capPerm ρ (Fin.last q) = Fin.last q := by
  have h : finSumFinEquiv.symm (Fin.last q) = (Sum.inr 0 : Fin q ⊕ Fin 1) := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [capPerm, Equiv.trans_apply, h]
  rfl

/-- The complement of the new `2`-factor: the other perfect matching of each path and the new
spoke. -/
def capMatching (q : ℕ) : Finset (PermE (q + 1)) :=
  Finset.univ.filter fun e ↦
    e.elim (fun x ↦ decide (x.2.val % 2 = 0 ∧ x.2.val < q)) (fun i ↦ decide (i.val = q)) = true

theorem inl_mem {b : Bool} {i : Fin (q + 1)} :
    (Sum.inl (b, i) : PermE (q + 1)) ∈ capMatching q ↔ i.val % 2 = 0 ∧ i.val < q := by
  simp [capMatching]

theorem inr_mem {i : Fin (q + 1)} :
    (Sum.inr i : PermE (q + 1)) ∈ capMatching q ↔ i.val = q := by
  simp [capMatching]

theorem lab_val_iff (ρ : Equiv.Perm (Fin q)) (b : Bool) (i : Fin (q + 1)) :
    (lab (capPerm ρ) (b, i)).val = q ↔ i.val = q := by
  have h : ∀ j : Fin (q + 1), j.val = q ↔ j = Fin.last q := fun j ↦ by
    rw [Fin.ext_iff, Fin.val_last]
  rw [h, h]
  cases b
  · rfl
  · change (capPerm ρ).symm i = _ ↔ _
    rw [Equiv.symm_apply_eq, capPerm_last]

theorem capMatching_perfect (ρ : Equiv.Perm (Fin q)) (he : Even q) (hq : 0 < q) :
    (permGraph (capPerm ρ)).IsPerfectMatching (capMatching q) := by
  rintro ⟨b, i⟩
  obtain ⟨j, rfl⟩ := (finRotate (q + 1)).surjective i
  rw [Path.degreeIn_perm, Equiv.symm_apply_apply]
  simp only [inl_mem, inr_mem, lab_val_iff, Tait.rotate_val]
  have := j.isLt
  have := Nat.even_iff.1 he
  split_ifs <;> omega

/-- Connections in `F` persist in the new `2`-factor. -/
theorem fconn_cap (ρ : Equiv.Perm (Fin q)) (he : Even q) {a b : Bool × Fin q}
    (h : FConn (permGraph ρ) (rimFactor q fun _ ↦ true) a b) :
    FConn (permGraph (capPerm ρ)) (capMatching q)ᶜ (a.1, a.2.castSucc) (b.1, b.2.castSucc) := by
  have hq2 := Nat.even_iff.1 he
  -- it is enough to join the two ends of every edge of `F`
  have key : ∀ e ∈ rimFactor q fun _ ↦ true,
      FConn (permGraph (capPerm ρ)) (capMatching q)ᶜ
        (((permGraph ρ).endAt e 0).1, ((permGraph ρ).endAt e 0).2.castSucc)
        (((permGraph ρ).endAt e 1).1, ((permGraph ρ).endAt e 1).2.castSucc) := by
    rintro (⟨c, i⟩ | i) hi
    · have hi' : i.val % 2 = 1 := by simpa [rimFactor] using hi
      have hlt := i.isLt
      change FConn _ _ (c, i.castSucc) (c, (finRotate q i).castSucc)
      have h1 : FConn (permGraph (capPerm ρ)) (capMatching q)ᶜ (c, i.castSucc)
          (c, finRotate (q + 1) i.castSucc) :=
        FrankPermutation.FMove.fconn_joins (e := .inl (c, i.castSucc))
          (by rw [Finset.mem_compl, inl_mem, Fin.val_castSucc]; omega) (.inl ⟨rfl, rfl⟩)
      by_cases hl : i.val + 1 = q
      · have h2 : finRotate (q + 1) i.castSucc = Fin.last q := Fin.ext (by
          rw [Tait.rotate_val, Fin.val_castSucc, Fin.val_last]; split_ifs <;> omega)
        have h3 : finRotate (q + 1) (Fin.last q) = (finRotate q i).castSucc := Fin.ext (by
          rw [Tait.rotate_val, Fin.val_castSucc, Fin.val_last, Tait.rotate_val]
          split_ifs <;> omega)
        rw [h2] at h1
        refine h1.trans ?_
        rw [← h3]
        exact FrankPermutation.FMove.fconn_joins (e := .inl (c, Fin.last q))
          (by rw [Finset.mem_compl, inl_mem, Fin.val_last]; omega) (.inl ⟨rfl, rfl⟩)
      · have h2 : finRotate (q + 1) i.castSucc = (finRotate q i).castSucc := Fin.ext (by
          rw [Tait.rotate_val, Fin.val_castSucc, Fin.val_castSucc, Tait.rotate_val]
          split_ifs <;> omega)
        rwa [h2] at h1
    · change FConn _ _ (false, i.castSucc) (true, (ρ i).castSucc)
      rw [← capPerm_castSucc]
      exact FrankPermutation.FMove.fconn_joins (e := .inr i.castSucc)
        (by rw [Finset.mem_compl, inr_mem, Fin.val_castSucc]; have := i.isLt; omega)
        (.inl ⟨rfl, rfl⟩)
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, he, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := h
    · have := key e he
      rw [h0, h1] at this
      exact ih.trans this
    · have := key e he
      rw [h0, h1] at this
      exact ih.trans (FrankPermutation.FMove.fconn_symm this)

/-- The new vertex of the rim `b` is joined to the vertex number `0`. -/
theorem fconn_last (ρ : Equiv.Perm (Fin q)) (b : Bool) :
    FConn (permGraph (capPerm ρ)) (capMatching q)ᶜ (b, Fin.last q) (b, 0) := by
  have h : finRotate (q + 1) (Fin.last q) = 0 := Fin.ext (by
    rw [Tait.rotate_val, Fin.val_last]; simp)
  rw [← h]
  exact FrankPermutation.FMove.fconn_joins (e := .inl (b, Fin.last q))
    (by rw [Finset.mem_compl, inl_mem, Fin.val_last]; omega) (.inl ⟨rfl, rfl⟩)

/-- A vertex set that contains both ends or no end of every spoke has even order. -/
theorem even_card {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Finset (Bool × Fin n))
    (h : ∀ i, (false, i) ∈ X ↔ (true, π i) ∈ X) : Even X.card := by
  have h1 : X.card = ∑ v : Bool × Fin n, if v ∈ X then 1 else 0 := by simp
  have h2 : (∑ i : Fin n, if (true, i) ∈ X then 1 else 0) =
      ∑ i : Fin n, if (false, i) ∈ X then 1 else 0 := by
    rw [← Equiv.sum_comp π]
    simp only [h]
  rw [h1, Fintype.sum_prod_type, Fintype.sum_bool, h2]
  exact ⟨_, rfl⟩

/-- **Separation of the closing edges.** -/
theorem fcApartStatement : FcApartStatement := by
  intro q ρ hq he _ hC hconn
  have hstar : FConn (permGraph (capPerm ρ)) (capMatching q)ᶜ
      (false, Fin.last q) (true, Fin.last q) :=
    ((fconn_last ρ false).trans (fconn_cap ρ he hconn)).trans
      (FrankPermutation.FMove.fconn_symm (fconn_last ρ true))
  refine hC (FrankPermutation.Oddness.colourable_of_even Path.degree_perm
    (capMatching_perfect ρ he hq) (Finset.eq_empty_of_forall_notMem fun K hK ↦ ?_))
  obtain ⟨hK, hodd⟩ := Finset.mem_filter.1 hK
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hK
  refine Nat.not_even_iff_odd.2 hodd (even_card (capPerm ρ) _ fun i ↦ ?_)
  have h : FConn (permGraph (capPerm ρ)) (capMatching q)ᶜ (false, i) (true, capPerm ρ i) := by
    by_cases hi : i.val = q
    · obtain rfl : i = Fin.last q := Fin.ext hi
      rwa [capPerm_last]
    · exact FrankPermutation.FMove.fconn_joins (e := .inr i)
        (by rwa [Finset.mem_compl, inr_mem]) (.inl ⟨rfl, rfl⟩)
  rw [FrankPermutation.FMove.mem_comp, FrankPermutation.FMove.mem_comp]
  exact ⟨fun h1 ↦ h1.trans h, fun h1 ↦ h1.trans (FrankPermutation.FMove.fconn_symm h)⟩

end S13Apa
end NineHalves
end GraphPuzzles
