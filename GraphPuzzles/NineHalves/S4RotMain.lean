module

public import GraphPuzzles.NineHalves.S4Statements
public import GraphPuzzles.NineHalves.S2NumMain
public import GraphPuzzles.NineHalves.S2BasMain
public import GraphPuzzles.NineHalves.S3UniMain

@[expose] public section

/-!
# v1 Lemma 4.6 (`ac:seven`), the second pair of roots

Let `I`, `p`, `q`, `a`, `b` be as in `Frame.SevenSet`. The two-root test is used with the root
`w = 4 + q` on `A` and the root `0` on `B`. The set `I \ {0}` is a union of circuits of
`Q_A(w) ∪ Q_B(0)`: this is `rootClosed_erase`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Rot

variable {n : ℕ} [NeZero n] {F : Frame n}

/-! ### Values in `Fin n` -/

theorem val_one (h : 1 < n) : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt h

theorem val_two (h : 2 < n) : (2 : Fin n).val = 2 := Nat.mod_eq_of_lt h

theorem val_three (h : 3 < n) : (3 : Fin n).val = 3 := Nat.mod_eq_of_lt h

/-- The value of `u + 1`. -/
theorem val_add_one (h : 1 < n) (u : Fin n) :
    (u.val + 1 < n ∧ (u + 1).val = u.val + 1) ∨ (u.val + 1 = n ∧ (u + 1).val = 0) := by
  have h1 : (u + 1).val = (u.val + 1) % n := by rw [Fin.val_add, val_one h]
  have h2 := u.isLt
  rcases Nat.lt_or_ge (u.val + 1) n with h3 | h3
  · exact .inl ⟨h3, by rw [h1, Nat.mod_eq_of_lt h3]⟩
  · have h4 : u.val + 1 = n := by omega
    exact .inr ⟨h4, by rw [h1, h4, Nat.mod_self]⟩

/-- The forward distance on `A` in a numbered frame. -/
theorem numbered_dist_cases (h : F.IsNumbered) (w u : Fin n) :
    (w.val ≤ u.val ∧ F.dist false w u + w.val = u.val) ∨
      (u.val < w.val ∧ F.dist false w u + w.val = u.val + n) := by
  have h1 : F.dist false w u = (n - w.val + u.val) % n := by
    rw [S2Num.numbered_dist h, Fin.val_sub]
  have h2 := u.isLt
  have h3 := w.isLt
  rcases Nat.lt_or_ge u.val w.val with h4 | h4
  · rw [Nat.mod_eq_of_lt (by omega)] at h1
    exact .inr ⟨h4, by omega⟩
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact .inl ⟨h4, by omega⟩

/-! ### The set `I \ {0}` -/

variable {I : Finset (Fin n)} {p q a b : ℕ}

/-- The labels of `I \ {0}` by their numbers, that is, on the rim `A`. -/
theorem mem_erase_A (hS : F.SevenSet I p q a b) (u : Fin n) :
    u ∈ I.erase 0 ↔ (u.val ≠ 0 ∧ u.val ≠ 1) ∧ (u.val ≤ 3 + q ∨ n ≤ u.val + p) := by
  have h1 : (1 : Fin n).val = 1 := val_one (by have := hS.smallA; omega)
  rw [← hS.onA u, Finset.mem_erase]
  have h2 : u = 1 ↔ u.val = 1 := by rw [Fin.ext_iff, h1]
  have h3 : u = 0 ↔ u.val = 0 := Fin.ext_iff
  have h4 : u = 1 → u ∉ I := fun h ↦ h ▸ hS.one
  rw [Ne, h3]
  tauto

/-- The labels of `I \ {0}` by their distances from `0` on the rim `B`. -/
theorem mem_erase_B (hS : F.SevenSet I p q a b) (u : Fin n) :
    u ∈ I.erase 0 ↔
      F.dist true 0 u ≠ 0 ∧ (F.dist true 0 u ≤ b ∨ n ≤ F.dist true 0 u + a) := by
  rw [Finset.mem_erase, hS.onB u, Ne, Ne, S2Dist.dist_eq_zero, eq_comm]

/-- No edge of `Q_A(w) ∪ Q_B(0)` leaves `I \ {0}`, for `w = 4 + q`. -/
theorem rootClosed_erase (hn : Odd n) (hnum : F.IsNumbered) (hS : F.SevenSet I p q a b)
    {w : Fin n} (hw : w.val = 4 + q) : F.RootClosed w 0 (I.erase 0) := by
  have hA := hS.smallA
  obtain ⟨p', hp⟩ := hS.evenP
  obtain ⟨q', hq⟩ := hS.evenQ
  obtain ⟨a', ha⟩ := hS.evenA
  obtain ⟨b', hb⟩ := hS.evenB
  obtain ⟨m, hm⟩ := hn
  refine (S3Root.forall_rootEdges F).2 ⟨fun u h ↦ ?_, fun u h ↦ ?_⟩
  · rw [S3Root.mk_mem_rootMatching] at h
    obtain ⟨d, hd⟩ := h
    dsimp only
    rw [hnum u, mem_erase_A hS, mem_erase_A hS]
    have h1 := numbered_dist_cases hnum w u
    have h2 := val_add_one (by omega) u
    have h3 := u.isLt
    omega
  · rw [S3Root.mk_mem_rootMatching] at h
    obtain ⟨d, hd⟩ := h
    dsimp only
    have h1 : F.succ true u ≠ 0 := fun h1 ↦ by
      have h2 := S2Dist.fwd_pred F true 0
      rw [← (S2Dist.succ_eq_iff F true).1 h1] at h2
      have h3 := S2Dist.dist_fwd F true 0 (i := n - 1) (by omega)
      rw [h2] at h3
      omega
    rw [mem_erase_B hS, mem_erase_B hS, S2Dist.dist_succ F true h1]
    omega

/-- The part "The second pair of roots" of the proof of v1 Lemma 4.6. -/
theorem acSevenRootStatement (hTwo : SgTworootStatement) : AcSevenRootStatement := by
  rintro n _ F hF ⟨I, p, q, a, b, hS⟩
  have hn := hF.counter.odd
  have h7 := hF.counter.seven
  have hA := hS.smallA
  let w : Fin n := ⟨4 + q, by omega⟩
  let v : Fin n := ⟨3 + q, by omega⟩
  have hw : w.val = 4 + q := rfl
  have hv : v.val = 3 + q := rfl
  have hwS : w ∉ I.erase 0 := by
    rw [mem_erase_A hS]
    omega
  have hvS : v ∈ I.erase 0 := by
    rw [mem_erase_A hS]
    omega
  obtain ⟨σ, hσ, hσv⟩ := S3Uni.sgUnionSignStatement n F hF.counter.cyc hn w 0 (I.erase 0)
    (rootClosed_erase hn hF.num hS hw) hwS (Finset.notMem_erase _ _) v hvS
  -- the label before `w` on `A` is negative
  have hvw : F.succ false v = w := by
    rw [hF.num v]
    have h1 := val_add_one (by omega) v
    exact Fin.ext (by omega)
  -- the labels `2` and `3` form a pair of `Q_A(w)`
  have h2 : (2 : Fin n).val = 2 := val_two (by omega)
  have h3 : (3 : Fin n).val = 3 := val_three (by omega)
  have h23 : F.succ false 2 = 3 := by
    rw [hF.num 2]
    have h1 := val_add_one (by omega) (2 : Fin n)
    exact Fin.ext (by omega)
  have hmem : (false, (2 : Fin n)) ∈ F.rootEdges w 0 := by
    rw [S3Root.false_mem_rootEdges, S3Root.mk_mem_rootMatching]
    have h1 := numbered_dist_cases hF.num w 2
    have h4 := hS.evenQ
    rw [Nat.even_iff] at h4
    rw [Nat.odd_iff] at hn ⊢
    omega
  have halt := hσ.alt _ hmem
  dsimp only at halt
  rw [h23] at halt
  have hB : ∃ y', F.Adj true 0 y' ∧ σ y' = -1 := by
    rcases hσ.sign 2 with h | h
    · exact ⟨3, .inr hF.three, by omega⟩
    · exact ⟨2, .inl hF.zero, h⟩
  obtain ⟨h4, h5⟩ := hTwo n F hF.counter.cyc hn h7 w 0 σ hσ ⟨v, .inr hvw, hσv⟩ hB
  exact (S2Bas.preCounterStatement n F hF.counter _ h4) h5

end S4Rot
end NineHalves
end GraphPuzzles
