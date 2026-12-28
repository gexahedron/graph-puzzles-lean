module

public import GraphPuzzles.BergeFulkersonPermutation.QuadTrav

@[expose] public section

/-!
# Lane Quad: the traversal of `H` for the four-label trial

`vcode` and `hcode` give the place of a vertex and of an edge of `H` in the reading of the first
block followed by the second one. `traversal` is the traversal of `H` with an arbitrary successor
permutation compatible with the edges.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

open LoopMultigraph RemovableCircuits Trav

variable {n : ℕ} {F : Frame n} {p q r s : ℕ} {up1 up2 : Bool} {f1 f2 : ℕ}

/-- The place of a vertex of `H`. -/
def vcode (F : Frame n) (q r : ℕ) (up1 up2 : Bool) (v : Bool × Fin n) : ℕ :=
  if v.1 = false then
    if cd F v = 0 then L1 q r + (n - 3) else if cd F v ≤ 2 then cd F v - 1
    else L1 q r + (cd F v - 3)
  else if q ≤ cd F v ∧ cd F v ≤ r then 2 + (if up1 then cd F v - q else r - cd F v)
  else L1 q r + (n - 2) + (if up2 then cd F v else if cd F v = 0 then 0 else n - cd F v)

/-- The place of an edge of `H`. -/
def hcode (F : Frame n) (p q r s : ℕ) (up1 up2 : Bool) (f1 : ℕ) : PEdge n → ℕ
  | .inr j => if F.num j = 2 then 1 else if F.num j = f1 then r - q + 2
      else if F.num j = 0 then L1 q r + (n - 3) else L1 q r + (n - 2 + len2 n p s up2)
  | .inl (false, e) =>
      if eix (dir F false) (base F false) e = 1 then 0
      else L1 q r + (eix (dir F false) (base F false) e - 3)
  | .inl (true, e) =>
      if q ≤ eix (dir F true) (base F true) e ∧ eix (dir F true) (base F true) e < r then
        2 + (if up1 then eix (dir F true) (base F true) e - q
          else r - 1 - eix (dir F true) (base F true) e)
      else L1 q r + (n - 2) + (if up2 then eix (dir F true) (base F true) e
        else n - 1 - eix (dir F true) (base F true) e)

theorem vcode_vt1 (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} (hk : k < L1 q r) :
    vcode F q r up1 up2 (vt1 F q r up1 k) = k := by
  have h5 := C.five
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  unfold L1 at hk
  unfold vt1
  by_cases h : k < 2
  · simp only [h, ↓reduceIte, vcode]
    have e : cd F (P F false (k + 1)) = k + 1 := by
      rw [cd_P false (by omega) (by omega)]; split_ifs <;> omega
    generalize cd F (P F false (k + 1)) = c at e
    simp only [P, ↓reduceIte]
    split_ifs <;> omega
  · simp only [h, ↓reduceIte, vcode]
    have hg : q ≤ g1 q r up1 (k - 2) ∧ g1 q r up1 (k - 2) ≤ r := by
      unfold g1; split_ifs <;> omega
    have e : cd F (P F true (g1 q r up1 (k - 2))) = g1 q r up1 (k - 2) := by
      rw [cd_P true (by omega) (by omega)]; split_ifs <;> omega
    rw [e]
    simp only [P, Bool.true_eq_false, hg, and_self, ↓reduceIte]
    cases up1 <;> simp only [g1, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem vcode_vt2 (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} (hk : k < L2 n p s up2) :
    vcode F q r up1 up2 (vt2 F up2 k) = L1 q r + k := by
  have h5 := C.five
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have he := ends_cases C
  unfold L2 at hk
  unfold vt2
  by_cases h : k < n - 2
  · simp only [h, ↓reduceIte, vcode]
    have e : (cd F (P F false (k + 3)) = 0 ∧ k + 3 = n) ∨
        (cd F (P F false (k + 3)) = k + 3 ∧ k + 3 < n) := by
      rw [cd_P false (by omega) (by omega)]; split_ifs <;> omega
    generalize cd F (P F false (k + 3)) = c at e
    simp only [P, ↓reduceIte]
    split_ifs <;> omega
  · simp only [h, ↓reduceIte, vcode]
    cases up2
    · simp only [len2, g2, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [cd_P true (by omega) (by omega)]
      simp only [P, Bool.true_eq_false, ↓reduceIte]
      split_ifs <;> omega
    · simp only [len2, g2, ↓reduceIte] at hk ⊢
      rw [cd_P true (by omega) (by omega)]
      simp only [P, Bool.true_eq_false, ↓reduceIte]
      split_ifs <;> omega

theorem hcode_ht1 (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} (hk : k < L1 q r) :
    hcode F p q r s up1 up2 f1 (ht1 F q r up1 f1 k) = k := by
  have h5 := C.five
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have hf := C.labs
  have hn : ∀ j, j ≤ 3 → F.num (F.lab j) = j := fun j hj ↦ by
    rw [C.api.num_lab, Nat.mod_eq_of_lt (by omega)]
  unfold L1 at hk
  unfold ht1
  split_ifs with h0 h1 h2
  · simp only [Eg, hcode]
    rw [eix_eg _ _ (show 1 < n by omega)]
    simp only [↓reduceIte, h0]
  · simp only [hcode, hn 2 (by omega), ↓reduceIte, h1]
  · have h : e1 q r up1 (k - 2) < r ∧ q ≤ e1 q r up1 (k - 2) := by
      unfold e1; split_ifs <;> omega
    simp only [Eg, hcode]
    rw [eix_eg _ _ (show e1 q r up1 (k - 2) < n by omega)]
    simp only [h, and_self, ↓reduceIte]
    cases up1 <;> simp only [e1, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have h3 : ¬ f1 = 2 := by omega
    simp only [hcode, hn f1 (by omega), h3, ↓reduceIte]
    omega

theorem hcode_ht2 (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} (hk : k < L2 n p s up2) :
    hcode F p q r s up1 up2 f1 (ht2 F p s up2 f2 k) = L1 q r + k := by
  have h5 := C.five
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have hf := C.labs
  have he := ends_cases C
  have hn : ∀ j, j ≤ 3 → F.num (F.lab j) = j := fun j hj ↦ by
    rw [C.api.num_lab, Nat.mod_eq_of_lt (by omega)]
  unfold L2 at hk
  unfold ht2
  split_ifs with h0 h1 h2
  · simp only [Eg, hcode]
    rw [eix_eg _ _ (show k + 3 < n by omega)]
    have h : ¬ k + 3 = 1 := by omega
    simp only [h, ↓reduceIte]
    omega
  · have h3 : ¬ 0 = f1 := by omega
    have h4 : ¬ (0 : ℕ) = 2 := by omega
    simp only [hcode, hn 0 (by omega), h3, h4, ↓reduceIte, h1]
  · simp only [Eg, hcode]
    cases up2
    · simp only [len2, e2, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      rw [eix_eg _ _ (by omega)]
      split_ifs <;> omega
    · simp only [len2, e2, ↓reduceIte] at h2 ⊢
      rw [eix_eg _ _ (by omega)]
      split_ifs <;> omega
  · have h3 : ¬ f2 = f1 := by omega
    have h4 : ¬ f2 = 2 := by omega
    have h5 : ¬ f2 = 0 := by omega
    simp only [hcode, hn f2 (by omega), h3, h4, h5, ↓reduceIte]
    omega

theorem P_congr (b : Bool) {j k : ℕ} (h : j = k ∨ (j = n ∧ k = 0)) : P F b j = P F b k := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · exact P_n b

/-- Every vertex of `H` is listed. -/
theorem listed (C : Conf F p q r s up1 up2 f1 f2) {v : Bool × Fin n}
    (h : IsH F.π (lm F p q r s) v) :
    (∃ k < L1 q r, vt1 F q r up1 k = v) ∨ ∃ k < L2 n p s up2, vt2 F up2 k = v := by
  have h5 := C.five
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have he := ends_cases C
  have hc := cd_lt F v
  have hv := P_cd (F := F) v
  have h' := isH_lm C h
  unfold L1 L2
  rcases h' with h' | ⟨h', h''⟩
  · rw [h'] at hv
    by_cases h1 : cd F v = 1 ∨ cd F v = 2
    · left
      refine ⟨cd F v - 1, by omega, ?_⟩
      have a : cd F v - 1 < 2 := by omega
      simp only [vt1, a, ↓reduceIte]
      exact (P_congr false (by omega)).trans hv
    · right
      by_cases h2 : cd F v = 0
      · refine ⟨n - 3, by omega, ?_⟩
        have a : n - 3 < n - 2 := by omega
        simp only [vt2, a, ↓reduceIte]
        exact (P_congr false (by omega)).trans hv
      · refine ⟨cd F v - 3, by omega, ?_⟩
        have a : cd F v - 3 < n - 2 := by omega
        simp only [vt2, a, ↓reduceIte]
        exact (P_congr false (by omega)).trans hv
  · rw [h'] at hv
    by_cases h1 : q ≤ cd F v ∧ cd F v ≤ r
    · left
      refine ⟨2 + (if up1 then cd F v - q else r - cd F v), by split_ifs <;> omega, ?_⟩
      have a : ¬ 2 + (if up1 then cd F v - q else r - cd F v) < 2 := by omega
      simp only [vt1, a, ↓reduceIte]
      refine (P_congr true ?_).trans hv
      cases up1 <;> simp only [g1, Bool.false_eq_true, ↓reduceIte] <;> omega
    · right
      refine ⟨n - 2 + (if up2 then cd F v else if cd F v = 0 then 0 else n - cd F v), ?_, ?_⟩
      · rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> simp only [len2, Bool.false_eq_true, ↓reduceIte] <;>
          (try split_ifs) <;> omega
      · have a : ¬ n - 2 + (if up2 then cd F v else if cd F v = 0 then 0 else n - cd F v) <
          n - 2 := by omega
        simp only [vt2, a, ↓reduceIte]
        refine (P_congr true ?_).trans hv
        rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> simp only [g2, Bool.false_eq_true, ↓reduceIte] <;>
          (try split_ifs) <;> omega

/-- The index type of the traversal: the two blocks. -/
abbrev Ix (n p q r s : ℕ) (up2 : Bool) : Type := Fin (L1 q r) ⊕ Fin (L2 n p s up2)

/-- The vertex of `H` listed at `w`. -/
def vs (F : Frame n) (p q r s : ℕ) (up1 up2 : Bool) : Ix n p q r s up2 → Bool × Fin n
  | .inl k => vt1 F q r up1 k
  | .inr k => vt2 F up2 k

/-- The edge of `H` leaving the vertex listed at `w`. -/
def hs (F : Frame n) (p q r s : ℕ) (up1 up2 : Bool) (f1 f2 : ℕ) : Ix n p q r s up2 → PEdge n
  | .inl k => ht1 F q r up1 f1 k
  | .inr k => ht2 F p s up2 f2 k

theorem ix_ext {w w' : Ix n p q r s up2} (g : Ix n p q r s up2 → ℕ)
    (h1 : ∀ k, g (.inl k) = k.val) (h2 : ∀ k, g (.inr k) = L1 q r + k.val) (h : g w = g w') :
    w = w' := by
  rcases w with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases w' with ⟨k', hk'⟩ | ⟨k', hk'⟩ <;>
    simp only [h1, h2] at h
  · subst h; rfl
  · omega
  · omega
  · obtain rfl : k = k' := by omega
    rfl

/-- The traversal of `H` with a given successor. -/
def traversal (C : Conf F p q r s up1 up2 f1 f2) (nx : Equiv.Perm (Ix n p q r s up2))
    (hj : ∀ w, Joins F.π (hs F p q r s up1 up2 f1 f2 w) (vs F p q r s up1 up2 w)
      (vs F p q r s up1 up2 (nx w))) :
    Traversal F.π (lm F p q r s) (Ix n p q r s up2) where
  vert := vs F p q r s up1 up2
  vert_inj w w' h := by
    refine ix_ext (fun w ↦ vcode F q r up1 up2 (vs F p q r s up1 up2 w))
      (fun k ↦ vcode_vt1 C k.isLt) (fun k ↦ vcode_vt2 C k.isLt) ?_
    exact congrArg _ h
  vert_isH w := by
    refine ⟨hs F p q r s up1 up2 f1 f2 w, ?_, ?_⟩
    · cases w
      · exact ht1_one C
      · exact ht2_one C
    · rcases hj w with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
  vert_surj v h := by
    rcases listed C h with ⟨k, hk, h'⟩ | ⟨k, hk, h'⟩
    · exact ⟨.inl ⟨k, hk⟩, h'⟩
    · exact ⟨.inr ⟨k, hk⟩, h'⟩
  next := nx
  hedge := hs F p q r s up1 up2 f1 f2
  hedge_one w := by
    cases w
    · exact ht1_one C
    · exact ht2_one C
  hedge_joins := hj
  hedge_inj w w' h := by
    refine ix_ext (fun w ↦ hcode F p q r s up1 up2 f1 (hs F p q r s up1 up2 f1 f2 w))
      (fun k ↦ hcode_ht1 C k.isLt) (fun k ↦ hcode_ht2 C k.isLt) ?_
    exact congrArg _ h

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
