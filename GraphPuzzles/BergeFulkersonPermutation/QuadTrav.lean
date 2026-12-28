module

public import GraphPuzzles.BergeFulkersonPermutation.QuadMult

@[expose] public section

/-!
# Lane Quad: the single edges of the four-label trial

`P F b k` is the vertex and `Eg F b k` the edge with local number `k` on the rim `b`. The vertices
of `H` are listed by two blocks: `vt1` reads `u_1, u_2`, then the first unselected arc of `V` from
`v_2` to `v_{f₁}`; `vt2` reads the exterior `u_3, …, u_n = u_0`, then the second unselected arc
from `v_0` to `v_{f₂}`. Each block ends with a spoke; the blocks close up to two circuits or
join to one, according to `f₁, f₂`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

open LoopMultigraph RemovableCircuits Trav

variable {n : ℕ}

/-- The vertex with local number `k` on the rim `b`. -/
def P (F : Frame n) (b : Bool) (k : ℕ) : Bool × Fin n := (b, pt (dir F b) (base F b) k)

/-- The edge with local number `k` of the rim `b`. -/
def Eg (F : Frame n) (b : Bool) (k : ℕ) : PEdge n := .inl (b, eg (dir F b) (base F b) k)

variable {F : Frame n} {p q r s : ℕ} {up1 up2 : Bool} {f1 f2 : ℕ}

theorem cd_P (b : Bool) {k : ℕ} (hk : k ≤ n) (h0 : 0 < n) :
    cd F (P F b k) = if k = n then 0 else k := by
  split_ifs with h
  · rw [h, P, pt_n, ← pt_zero (dir F b) (base F b)]
    exact co_pt _ _ h0
  · exact co_pt _ _ (by omega)

theorem P_cd (v : Bool × Fin n) : P F v.1 (cd F v) = v := Prod.ext rfl (pt_co _ _ _)

theorem P_n (b : Bool) : P F b n = P F b 0 := by simp only [P, pt_n, pt_zero]

theorem P_lab (k : ℕ) : P F false k = (false, F.lab k) := Prod.ext rfl (lab_eq F k).symm

theorem P_fd (j : Fin n) : P F true (F.fd j) = (true, F.π j) := Prod.ext rfl (pi_eq F j).symm

theorem P_num (hF : FrameApi F) (j : Fin n) : P F false (F.num j) = (false, j) := by
  rw [P_lab, hF.lab_num]

theorem lm_Eg (b : Bool) {k : ℕ} (hk : k < n) :
    lm F p q r s (Eg F b k) = rval p q r s b k := by
  simp only [Eg, lm, eix_eg _ _ hk]

theorem lm_lab (hF : FrameApi F) (h5 : 5 ≤ n) {k : ℕ} (hk : k ≤ 3) :
    lm F p q r s (.inr (F.lab k)) = 1 := by
  have h : F.num (F.lab k) ≤ 3 := by rw [hF.num_lab, Nat.mod_eq_of_lt (by omega)]; exact hk
  simp only [lm, h, ↓reduceIte]

theorem joins_Eg (b : Bool) {k : ℕ} (hk : k < n) :
    Joins F.π (Eg F b k) (P F b k) (P F b (k + 1)) := joins_rim b hk

theorem joins_symm {e : PEdge n} {v w : Bool × Fin n} (h : Joins F.π e v w) :
    Joins F.π e w v := h.symm

theorem joins_lab (k : ℕ) : Joins F.π (.inr (F.lab k)) (P F false k) (P F true (F.fdn k)) := by
  rw [P_lab, Frame.fdn, P_fd]
  exact Or.inl ⟨rfl, rfl⟩

/-! ### The standing conditions -/

theorem spoke_num (C : Conf F p q r s up1 up2 f1 f2) (v : Bool × Fin n) :
    F.num (spokeAt F.π v) ≤ 3 ↔ (v.1 = false ∧ cd F v ≤ 3) ∨ (v.1 = true ∧
      (cd F v = p ∨ cd F v = q ∨ cd F v = r ∨ cd F v = s ∨ (s = n ∧ cd F v = 0))) := by
  obtain ⟨b, x⟩ := v
  cases b
  · simp only [spokeAt, num_eq, true_and, Bool.false_eq_true, false_and, or_false]
    rfl
  · have h : F.fd (F.π.symm x) = cd F (true, x) := by
      simp only [Frame.fd, cd, dir, base, co, Equiv.apply_symm_apply]
      rfl
    simp only [spokeAt, C.act, h, true_and, Bool.true_eq_false, false_and, false_or]

theorem lm_pair (v : Bool × Fin n) :
    (lm F p q r s (.inl v) = rval p q r s v.1 (cd F v) ∧
        lm F p q r s (.inl (v.1, sh v.2 (n - 1))) =
          rval p q r s v.1 (if cd F v = 0 then n - 1 else cd F v - 1)) ∨
      (lm F p q r s (.inl (v.1, sh v.2 (n - 1))) = rval p q r s v.1 (cd F v) ∧
        lm F p q r s (.inl v) = rval p q r s v.1 (if cd F v = 0 then n - 1 else cd F v - 1)) := by
  obtain ⟨b, x⟩ := v
  simp only [lm, cd]
  rcases eix_pair (dir F b) (base F b) x with ⟨h, h'⟩ | ⟨h, h'⟩
  · left; rw [h, h']; exact ⟨rfl, rfl⟩
  · right; rw [h, h']; exact ⟨rfl, rfl⟩

theorem ends_cases (C : Conf F p q r s up1 up2 f1 f2) :
    (up2 = true ∧ s = n) ∨ (up2 = false ∧ p = 0) := by
  have h := C.ends
  cases up2 <;> simp_all

theorem trialLike (C : Conf F p q r s up1 up2 f1 f2) : TrialLike F.π (lm F p q r s) where
  le_two e := by
    rcases e with ⟨b, e⟩ | j
    · cases b
      · simp only [lm, rval, uval]; split_ifs <;> omega
      · simp only [lm, rval, vval]; split_ifs <;> omega
    · simp only [lm]; split_ifs <;> omega
  quartic v := by
    have hs := spoke_num C v
    have h5 := C.five
    have hpq := C.pq
    have hqr := C.qr
    have hrs := C.rs
    have hsn := C.sn
    have hsp := C.sp
    have ho1 := C.oddq
    have ho2 := C.odds
    have he := ends_cases C
    have hc := cd_lt F v
    have hr : rval p q r s v.1 (cd F v) +
        rval p q r s v.1 (if cd F v = 0 then n - 1 else cd F v - 1) =
          if F.num (spokeAt F.π v) ≤ 3 then 3 else 2 := by
      simp only [hs]
      obtain ⟨b, x⟩ := v
      dsimp only
      generalize cd F (b, x) = c at *
      cases b
      · simp only [rval, uval, true_and, Bool.false_eq_true, false_and, or_false]
        split_ifs <;> omega
      · simp only [rval, vval, true_and, Bool.true_eq_false, false_and, false_or]
        split_ifs <;> omega
    have hsp : lm F p q r s (.inr (spokeAt F.π v)) =
        if F.num (spokeAt F.π v) ≤ 3 then 1 else 2 := rfl
    rw [hsp]
    rcases lm_pair (F := F) (p := p) (q := q) (r := r) (s := s) v with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> split_ifs at hr ⊢ <;> omega
  spoke_pos i := by
    simp only [lm]; split_ifs <;> omega

/-- The vertices of `H`. -/
theorem isH_lm (C : Conf F p q r s up1 up2 f1 f2) {v : Bool × Fin n}
    (h : IsH F.π (lm F p q r s) v) :
    v.1 = false ∨ (v.1 = true ∧ ((q ≤ cd F v ∧ cd F v ≤ r) ∨ s ≤ cd F v ∨ cd F v ≤ p)) := by
  rw [isH_iff] at h
  have hs := spoke_num C v
  have h5 := C.five
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have hsp := C.sp
  have he := ends_cases C
  have hc := cd_lt F v
  have hsp : lm F p q r s (.inr (spokeAt F.π v)) = 1 ↔ F.num (spokeAt F.π v) ≤ 3 := by
    simp only [lm]; split_ifs with h <;> simp [h]
  rw [hsp, hs] at h
  obtain ⟨b, x⟩ := v
  cases b
  · exact Or.inl rfl
  right
  refine ⟨rfl, ?_⟩
  simp only [true_and, Bool.true_eq_false, false_and, false_or] at h
  have hv : ∀ k, vval p q r s k = 1 → ¬ (p ≤ k ∧ k < q) ∧ ¬ (r ≤ k ∧ k < s) := by
    intro k h'
    unfold vval at h'
    split_ifs at h' <;> omega
  have key : vval p q r s (cd F (true, x)) = 1 ∨
      vval p q r s (if cd F (true, x) = 0 then n - 1 else cd F (true, x) - 1) = 1 ∨
      (cd F (true, x) = p ∨ cd F (true, x) = q ∨ cd F (true, x) = r ∨ cd F (true, x) = s ∨
        (s = n ∧ cd F (true, x) = 0)) := by
    rcases lm_pair (F := F) (p := p) (q := q) (r := r) (s := s) (true, x) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h
      exact h
    · rw [h1, h2] at h
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  rcases key with h' | h' | h'
  · have := hv _ h'; omega
  · have := hv _ h'
    split_ifs at this <;> omega
  · omega

/-! ### The two blocks -/

/-- The local number of the edge from the position `g1 j` to `g1 (j + 1)`. -/
def e1 (q r : ℕ) (up1 : Bool) (j : ℕ) : ℕ := if up1 then q + j else r - j - 1

/-- The local number of the edge from the position `g2 j` to `g2 (j + 1)`. -/
def e2 (n : ℕ) (up2 : Bool) (j : ℕ) : ℕ := if up2 then j else n - j - 1

/-- The number of vertices of the first block. -/
def L1 (q r : ℕ) : ℕ := r - q + 3

/-- The number of vertices of the second block. -/
def L2 (n p s : ℕ) (up2 : Bool) : ℕ := n - 1 + len2 n p s up2

/-- The first block. -/
def vt1 (F : Frame n) (q r : ℕ) (up1 : Bool) (k : ℕ) : Bool × Fin n :=
  if k < 2 then P F false (k + 1) else P F true (g1 q r up1 (k - 2))

/-- The edges of the first block. -/
def ht1 (F : Frame n) (q r : ℕ) (up1 : Bool) (f1 k : ℕ) : PEdge n :=
  if k = 0 then Eg F false 1 else if k = 1 then .inr (F.lab 2)
  else if k < r - q + 2 then Eg F true (e1 q r up1 (k - 2)) else .inr (F.lab f1)

/-- The second block. -/
def vt2 (F : Frame n) (up2 : Bool) (k : ℕ) : Bool × Fin n :=
  if k < n - 2 then P F false (k + 3) else P F true (g2 n up2 (k - (n - 2)))

/-- The edges of the second block. -/
def ht2 (F : Frame n) (p s : ℕ) (up2 : Bool) (f2 k : ℕ) : PEdge n :=
  if k < n - 3 then Eg F false (k + 3) else if k = n - 3 then .inr (F.lab 0)
  else if k < n - 2 + len2 n p s up2 then Eg F true (e2 n up2 (k - (n - 2))) else .inr (F.lab f2)

/-- The successor in the first block; the last vertex is followed by `u_{f₁}`. -/
theorem joins1 (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} (hk : k < L1 q r) :
    Joins F.π (ht1 F q r up1 f1 k) (vt1 F q r up1 k)
      (if k + 1 < L1 q r then vt1 F q r up1 (k + 1) else P F false f1) := by
  have h5 := C.five
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have h2 := C.fd2
  have h1 := C.fd1
  unfold L1 at *
  by_cases h0 : k = 0
  · subst h0
    have h3 : 0 + 1 < r - q + 3 := by omega
    simp only [h3, ht1, vt1, ↓reduceIte, Nat.zero_add, Nat.one_lt_ofNat, Nat.ofNat_pos]
    exact joins_Eg false (by omega)
  by_cases h0' : k = 1
  · subst h0'
    have h3 : 1 + 1 < r - q + 3 := by omega
    have h := joins_lab (F := F) 2
    have e : g1 q r up1 (1 + 1 - 2) = F.fdn 2 := by
      rw [h2]; cases up1 <;> simp [g1]
    simp only [h3, ht1, vt1, ↓reduceIte, one_ne_zero, Nat.one_lt_ofNat, e]
    exact h
  have a1 : ¬ k < 2 := by omega
  by_cases h3 : k < r - q + 2
  · have a2 : k + 1 < r - q + 3 := by omega
    have a3 : ¬ k + 1 < 2 := by omega
    simp only [ht1, vt1, h0, h0', h3, a1, a2, a3, ↓reduceIte]
    cases up1
    · simp only [e1, g1, Bool.false_eq_true, ↓reduceIte]
      have h := joins_Eg (F := F) true (k := r - (k - 2) - 1) (by omega)
      rw [show r - (k - 2) - 1 + 1 = r - (k - 2) by omega] at h
      rw [show r - (k + 1 - 2) = r - (k - 2) - 1 by omega]
      exact joins_symm h
    · simp only [e1, g1, ↓reduceIte]
      have h := joins_Eg (F := F) true (k := q + (k - 2)) (by omega)
      rw [show q + (k + 1 - 2) = q + (k - 2) + 1 by omega]
      exact h
  · have a2 : ¬ k + 1 < r - q + 3 := by omega
    have e : g1 q r up1 (k - 2) = F.fdn f1 := by
      rw [h1]; cases up1 <;> simp only [g1, Bool.false_eq_true, ↓reduceIte] <;> omega
    simp only [ht1, vt1, h0, h0', h3, a1, a2, ↓reduceIte, e]
    exact joins_symm (joins_lab f1)

/-- The successor in the second block; the last vertex is followed by `u_{f₂}`. -/
theorem joins2 (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} (hk : k < L2 n p s up2) :
    Joins F.π (ht2 F p s up2 f2 k) (vt2 F up2 k)
      (if k + 1 < L2 n p s up2 then vt2 F up2 (k + 1) else P F false f2) := by
  have h5 := C.five
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have h1 := C.fd3
  have he := ends_cases C
  have h0 := C.api.fdn_zero
  unfold L2 at *
  by_cases h3 : k < n - 3
  · have a1 : k < n - 2 := by omega
    have a2 : k + 1 < n - 2 := by omega
    have a3 : k + 1 < n - 1 + len2 n p s up2 := by omega
    simp only [ht2, vt2, h3, a1, a2, a3, ↓reduceIte]
    exact joins_Eg false (by omega)
  by_cases h4 : k = n - 3
  · have a1 : k < n - 2 := by omega
    have a2 : ¬ k + 1 < n - 2 := by omega
    have a3 : k + 1 < n - 1 + len2 n p s up2 := by omega
    have e : P F true (g2 n up2 (k + 1 - (n - 2))) = P F true (F.fdn 0) := by
      rw [h0, show k + 1 - (n - 2) = 0 by omega]
      cases up2
      · simp only [g2, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, P_n]
      · simp only [g2, ↓reduceIte]
    simp only [ht2, vt2, h3, a1, a2, a3, ↓reduceIte, e]
    simp only [h4, ↓reduceIte]
    rw [show n - 3 + 3 = n by omega, P_n]
    exact joins_lab 0
  have a1 : ¬ k < n - 2 := by omega
  have a2 : ¬ k + 1 < n - 2 := by omega
  by_cases h6 : k < n - 2 + len2 n p s up2
  · have a3 : k + 1 < n - 1 + len2 n p s up2 := by omega
    simp only [ht2, vt2, h3, h4, h6, a1, a2, a3, ↓reduceIte]
    cases up2
    · simp only [len2, e2, g2, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
      have h := joins_Eg (F := F) true (k := n - (k - (n - 2)) - 1) (by omega)
      rw [show n - (k - (n - 2)) - 1 + 1 = n - (k - (n - 2)) by omega] at h
      rw [show n - (k + 1 - (n - 2)) = n - (k - (n - 2)) - 1 by omega]
      exact joins_symm h
    · simp only [len2, e2, g2, ↓reduceIte] at h6 ⊢
      have h := joins_Eg (F := F) true (k := k - (n - 2)) (by omega)
      rw [show k + 1 - (n - 2) = k - (n - 2) + 1 by omega]
      exact h
  · have a3 : ¬ k + 1 < n - 1 + len2 n p s up2 := by omega
    have e : g2 n up2 (k - (n - 2)) = F.fdn f2 := by
      rw [h1]
      cases up2 <;> simp only [g2, len2, Bool.false_eq_true, ↓reduceIte] at h6 hk ⊢ <;> omega
    simp only [ht2, vt2, h3, h4, h6, a1, a3, ↓reduceIte, e]
    exact joins_symm (joins_lab f2)

theorem ht1_one (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} :
    lm F p q r s (ht1 F q r up1 f1 k) = 1 := by
  have h5 := C.five
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have hf := C.labs
  unfold ht1
  split_ifs
  · rw [lm_Eg _ (by omega)]; rfl
  · exact lm_lab C.api h5 (by omega)
  · have h : e1 q r up1 (k - 2) < r ∧ q ≤ e1 q r up1 (k - 2) := by
      unfold e1; split_ifs <;> omega
    rw [lm_Eg _ (by omega)]
    simp only [rval, vval]
    split_ifs <;> omega
  · exact lm_lab C.api h5 (by omega)

theorem ht2_one (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ} :
    lm F p q r s (ht2 F p s up2 f2 k) = 1 := by
  have h5 := C.five
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have hf := C.labs
  have he := ends_cases C
  unfold ht2
  split_ifs with h1 h2 h3
  · rw [lm_Eg _ (by omega)]
    change (if k + 3 = 0 ∨ k + 3 = 2 then 2 else 1) = 1
    rw [ite_eq_right_iff]
    omega
  · exact lm_lab C.api h5 (by omega)
  · have h : e2 n up2 (k - (n - 2)) < n ∧ (e2 n up2 (k - (n - 2)) < p ∨
        s ≤ e2 n up2 (k - (n - 2))) := by
      unfold e2 len2 at *; split_ifs at h3 ⊢ <;> omega
    rw [lm_Eg _ h.1]
    simp only [rval, vval]
    split_ifs <;> omega
  · exact lm_lab C.api h5 (by omega)

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
