module

public import GraphPuzzles.BergeFulkersonPermutation.FrameMain

@[expose] public section

/-! The cyclic sum of the forward distances to the two neighbours on the other rim. -/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n : ℕ}

private noncomputable def turn (k : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => sh i k) (Finite.injective_iff_bijective.mp (by
    intro i j h
    change sh i k = sh j k at h
    apply Frame.fin_unique
    have e : ((sh i k).val : ZMod n) = (sh j k).val := by rw [h]
    rw [Frame.cast_sh, Frame.cast_sh] at e
    exact add_right_cancel e))

/-- The order on the exterior of each four-label block is impossible on odd rims. -/
theorem cyclicSum (F : Frame n) (ho : n % 2 = 1) (hn : 3 < n)
    (ord : ∀ i : Fin n, let G := F.shift i.val
                        3 < G.m 1 ∧ G.m 1 < G.p 0 ∧ G.p 0 < G.m 3) : False := by
  have B := Frame.frameStatement n F ho (by omega)
  let P (i : Fin n) := (F.shift i.val).p 0
  let M (i : Fin n) := (F.shift i.val).m 0
  let v : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => ⟨F.p i.val, B.p_lt _⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j e
      have h := B.p_inj i.val j.val (congrArg Fin.val e)
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h
      exact Fin.ext h))
  have comp (i : Fin n) : P i + M (v i) = n := by
    have h := (B.p_m i.val (F.p i.val)).mp (Nat.mod_eq_of_lt (B.p_lt _)).symm
    rw [Nat.mod_eq_of_lt i.isLt] at h
    have hp : 3 < P i := lt_trans (ord i).1 (ord i).2.1
    change P i + (F.shift (F.p i.val)).m 0 = n
    unfold P at *
    rw [B.shift_p, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hp ⊢
    rw [B.shift_m, Nat.add_zero, Nat.mod_eq_of_lt (B.p_lt _), h]
    have hi := i.isLt
    have hj := B.p_lt i.val
    unfold rel at hp ⊢
    split_ifs at * <;> omega
  have move (i : Fin n) (k : ℕ) (hk : k < n) :
      M (turn k i) = rel n k ((F.shift i.val).m k) := by
    have e : F.shift (sh i k).val = (F.shift i.val).shift k := by
      have he := (B.lab_inj (sh i k).val (i.val + k)).2
        (Nat.mod_eq_of_lt (sh i k).isLt)
      rw [← B.shift_lab] at he
      exact congrArg (fun j => { F with i := j }) he
    change (F.shift (sh i k).val).m 0 = _
    rw [e, Frame.shift_m', Nat.add_zero, Nat.mod_eq_of_lt hk]
  have bounds (i : Fin n) : M (turn 1 i) + 2 ≤ P i ∧ P i ≤ M (turn 3 i) + 2 := by
    obtain ⟨a, b, c⟩ := ord i
    rw [move i 1 (by omega), move i 3 hn]
    unfold P rel
    split_ifs <;> omega
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bounds i).1)
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bounds i).2)
  have total : ∑ i, (P i + M (v i)) = ∑ _ : Fin n, n :=
    Finset.sum_congr rfl fun i _ => comp i
  simp only [Finset.sum_add_distrib, Equiv.sum_comp, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at lo hi total
  have odd : n * n % 2 = 1 := by rw [Nat.mul_mod, ho]
  omega

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
