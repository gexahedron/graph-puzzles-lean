module

public import GraphPuzzles.BergeFulkersonPermutation.QuadPair

@[expose] public section

/-!
# Lane Quad: the four-label trial with one circuit

The circuit is `u_1 u_2 v_2 … v_3 u_3 … u_0 v_0 … v_1`; the vertices `v_3, v_1` are joined by a
doubled edge, and the word is `2 π 0` with `π` the letters of the exterior marks of `v_0, v_2`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

open LoopMultigraph RemovableCircuits Trav

variable {n : ℕ} {F : Frame n} {p q r s : ℕ} {up1 up2 : Bool}

/-- The successor when the two blocks join to one circuit. -/
def nx1 (n p q r s : ℕ) (up2 : Bool) : Equiv.Perm (Ix n p q r s up2) :=
  (finSumFinEquiv.trans (finRotate _)).trans finSumFinEquiv.symm

/-- The place `i` of the circuit. -/
def ch (n p q r s : ℕ) (up2 : Bool) (h : 0 < L1 q r + L2 n p s up2) (i : ℕ) :
    Ix n p q r s up2 :=
  finSumFinEquiv.symm ⟨i % (L1 q r + L2 n p s up2), Nat.mod_lt _ h⟩

theorem ch_inl (h : 0 < L1 q r + L2 n p s up2) (k : Fin (L1 q r)) :
    ch n p q r s up2 h k.val = .inl k := by
  rw [ch, Equiv.symm_apply_eq, finSumFinEquiv_apply_left]
  apply Fin.ext
  have := k.isLt
  rw [Fin.val_castAdd]
  exact Nat.mod_eq_of_lt (by omega)

theorem ch_inr (h : 0 < L1 q r + L2 n p s up2) (k : Fin (L2 n p s up2)) :
    ch n p q r s up2 h (L1 q r + k.val) = .inr k := by
  rw [ch, Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
  apply Fin.ext
  have := k.isLt
  rw [Fin.val_natAdd]
  exact Nat.mod_eq_of_lt (by omega)

theorem ch_mod (h : 0 < L1 q r + L2 n p s up2) (i : ℕ) :
    ch n p q r s up2 h (i % (L1 q r + L2 n p s up2)) = ch n p q r s up2 h i := by
  simp only [ch, Nat.mod_mod]

theorem nx1_ch (h : 0 < L1 q r + L2 n p s up2) (i : ℕ) :
    nx1 n p q r s up2 (ch n p q r s up2 h i) =
      ch n p q r s up2 h ((i + 1) % (L1 q r + L2 n p s up2)) := by
  simp only [nx1, ch, Equiv.trans_apply, Equiv.apply_symm_apply]
  refine congrArg _ (Fin.ext ?_)
  rw [finRotate_val]
  simp only [Nat.mod_add_mod, Nat.mod_mod]

theorem nx1_joins (C : Conf F p q r s up1 up2 3 1) (w : Ix n p q r s up2) :
    Joins F.π (hs F p q r s up1 up2 3 1 w) (vs F p q r s up1 up2 w)
      (vs F p q r s up1 up2 (nx1 n p q r s up2 w)) := by
  have h5 := C.five
  have a1 : L1 q r = r - q + 3 := rfl
  have a2 : L2 n p s up2 = n - 1 + len2 n p s up2 := rfl
  have h0 : 0 < L1 q r + L2 n p s up2 := by omega
  rcases w with k | k
  · have hk := k.isLt
    have h := joins1 C hk
    rw [← ch_inl h0 k, nx1_ch, ch_inl h0 k, Nat.mod_eq_of_lt (by omega)]
    split_ifs at h with h1
    · rw [ch_inl h0 ⟨k.val + 1, h1⟩]; exact h
    · have h3 : 0 < L2 n p s up2 := by omega
      rw [show k.val + 1 = L1 q r + (⟨0, h3⟩ : Fin (L2 n p s up2)).val by
        change _ = L1 q r + 0; omega, ch_inr h0]
      have h4 : 0 < n - 2 := by omega
      change Joins F.π _ _ (vt2 F up2 0)
      simp only [vt2, h4, ↓reduceIte]
      exact h
  · have hk := k.isLt
    have h := joins2 C hk
    rw [← ch_inr h0 k, nx1_ch, ch_inr h0 k]
    split_ifs at h with h1
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_assoc, ch_inr h0 ⟨k.val + 1, h1⟩]; exact h
    · have h3 : 0 < L1 q r := by omega
      rw [show L1 q r + k.val + 1 = L1 q r + L2 n p s up2 by omega, Nat.mod_self]
      have e := ch_inl h0 (⟨0, h3⟩ : Fin (L1 q r))
      change ch n p q r s up2 h0 0 = _ at e
      rw [e]
      exact h

/-- The places of the marks. -/
def Fc (n q r e0 e2 : ℕ) : Fin 4 → ℕ :=
  ![2, L1 q r + (e0 - 3), L1 q r + (e2 - 3), L1 q r + (n - 2)]

/-- The word `2 0 2 0`. -/
def chainWord : Fin 4 → Fin 2 := ![1, 0, 1, 0]

/-- The four-label comparison with one circuit: if the exterior mark of `v_0` precedes the one of
`v_2`, the trial succeeds. -/
theorem chain_succeeds (hG : GenRealStatement) (C : Conf F p q r s up1 up2 3 1)
    (hb : (L1 q r + L2 n p s up2) % 2 = 0) (E : Fin 2 → ℕ)
    (hE : ∀ l, 3 < E l ∧ E l < n)
    (h0 : DJoin F.π (lm F p q r s) (P F true (F.fdn 0)) (P F false (E 0)))
    (h2 : DJoin F.π (lm F p q r s) (P F true (F.fdn 2)) (P F false (E 1)))
    (h31 : DAdj F.π (lm F p q r s) (P F true (F.fdn 3)) (P F true (F.fdn 1)))
    (h02 : E 0 < E 1) : Succeeds F.π (lm F p q r s) := by
  have h5 := C.five
  have a1 : L1 q r = r - q + 3 := rfl
  have a2 : L2 n p s up2 = n - 1 + len2 n p s up2 := rfl
  have hE0 := hE 0
  have hE1 := hE 1
  have hL : 0 < L1 q r + L2 n p s up2 := by omega
  let T := traversal C (nx1 n p q r s up2) (nx1_joins C)
  obtain ⟨S, hS, -, hd, he, hsucc⟩ := hG n F.π _ (by omega) (trialLike C) _ T
  let c : ℕ → Ix n p q r s up2 := ch n p q r s up2 hL
  have v1 : ∀ i < L1 q r, T.vert (c i) = vt1 F q r up1 i := fun i hi ↦ by
    change vs F p q r s up1 up2 (ch n p q r s up2 hL i) = _
    rw [ch_inl hL ⟨i, hi⟩]; rfl
  have v2 : ∀ i < L2 n p s up2, T.vert (c (L1 q r + i)) = vt2 F up2 i := fun i hi ↦ by
    change vs F p q r s up1 up2 (ch n p q r s up2 hL (L1 q r + i)) = _
    rw [ch_inr hL ⟨i, hi⟩]; rfl
  have n1 : ∀ i < L1 q r + L2 n p s up2, S.next (c i) = c ((i + 1) % (L1 q r + L2 n p s up2)) :=
    fun i _ ↦ by
      rw [hS]
      exact nx1_ch hL i
  have i1 : ∀ i j, i < L1 q r + L2 n p s up2 → j < L1 q r + L2 n p s up2 → c i = c j → i = j := by
    intro i j hi hj' h
    have := congrArg Fin.val (finSumFinEquiv.symm.injective h)
    simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj'] using this
  let a : Fin 2 → Ix n p q r s up2 := ![c (L1 q r + (n - 2)), c 2]
  let b : Fin 2 → Ix n p q r s up2 := fun l ↦ c (L1 q r + (E l - 3))
  obtain ⟨hpart, hab, heven⟩ := marks_even C.api h5 T S hd he a b (![0, 2] : Fin 2 → ℕ) E
    (by intro l; fin_cases l <;> decide) hE
    (by
      intro l
      fin_cases l
      · exact (v2 _ (by omega)).trans (vt2_zero C)
      · exact (v1 _ (by omega)).trans (vt1_two C))
    (fun l ↦ (v2 _ (by have := hE l; omega)).trans (vt2_ext _ (hE l)))
    (by
      intro l
      fin_cases l
      · exact h0
      · exact h2)
    (by
      intro k hk h
      have k0 : k ≠ 0 := fun e ↦ h 0 e.symm
      have k2 : k ≠ 2 := fun e ↦ h 1 e.symm
      obtain rfl | rfl : k = 1 ∨ k = 3 := by omega
      · exact ⟨3, by omega, by omega, .single (dAdj_symm h31)⟩
      · exact ⟨1, by omega, by omega, .single h31⟩)
  have m : StrictMono (Fc n q r (E 0) (E 1)) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · change 2 < L1 q r + (E 0 - 3); omega
    · change L1 q r + (E 0 - 3) < L1 q r + (E 1 - 3); omega
    · change L1 q r + (E 1 - 3) < L1 q r + (n - 2); omega
  have b1 : ∀ x, Fc n q r (E 0) (E 1) x < L1 q r + L2 n p s up2 := by
    intro x
    refine lt_of_le_of_lt (m.monotone (Fin.le_last x)) ?_
    change L1 q r + (n - 2) < _
    omega
  let mk : Fin 4 → Ix n p q r s up2 := fun x ↦ c (Fc n q r (E 0) (E 1) x)
  have letter : ∀ x, mk x = a (chainWord x) ∨ mk x = b (chainWord x) := by
    intro x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have ev : ∀ w, S.even w = true ↔ ∃ x, mk x = w := by
    intro w
    rw [heven]
    constructor
    · rintro ⟨l, rfl | rfl⟩
      · fin_cases l
        · exact ⟨3, rfl⟩
        · exact ⟨0, rfl⟩
      · fin_cases l
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, letter x⟩
  have ev1 : ∀ i < L1 q r + L2 n p s up2, S.even (c i) = true ↔
      ∃ x, Fc n q r (E 0) (E 1) x = i := by
    intro i hi
    rw [ev]
    constructor
    · rintro ⟨x, h⟩
      exact ⟨x, i1 _ _ (b1 x) hi h⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
  have H : Slots S mk (fun x ↦ x + 1) chainWord a b := {
    inj := fun x y h ↦ m.injective (i1 _ _ (b1 x) (b1 y) h)
    even := ev
    next := chart_next n1 _ m b1 ev1
    letter := letter
    part := hpart
    ainj := by
      intro l l' h
      have h' : b l = b l' := by rw [← hpart, ← hpart, h]
      have h1 := hE l
      have h2 := hE l'
      have h3 := i1 _ _ (by omega) (by omega) h'
      by_contra hne
      have : E l = E l' := by omega
      fin_cases l <;> fin_cases l' <;> first | exact hne rfl | (simp at this; omega)
    ab := hab }
  refine hsucc ⟨fun w ↦ decide ((finSumFinEquiv w).val % 2 = 1), ?_⟩
    (Or.inr (Or.inl ⟨?_, ?_, H.loopless (by decide)⟩))
  · intro w
    change decide ((finSumFinEquiv (finSumFinEquiv.symm (finRotate _ (finSumFinEquiv w)))).val % 2
      = 1) ≠ _
    rw [Equiv.apply_symm_apply]
    exact rotate_parity hb _
  · rw [H.numMarks]; rfl
  · intro w
    have h := chart_marked n1 (finSumFinEquiv w).isLt (b1 0) ((ev1 _ (b1 0)).2 ⟨0, rfl⟩)
    have e : c (finSumFinEquiv w).val = w := by
      change ch n p q r s up2 hL _ = w
      rw [ch, Equiv.symm_apply_eq]
      exact Fin.ext (Nat.mod_eq_of_lt (finSumFinEquiv w).isLt)
    rwa [e] at h

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
