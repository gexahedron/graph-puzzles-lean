module

public import GraphPuzzles.BergeFulkersonPermutation.TravMult

@[expose] public section

/-!
# Lane Trav: the two-label trial of a frame

`dAdjStatement`: the doubled edges; `travStatement`: the standing conditions, the vertices of `H`,
the active vertices and the traversal of `H`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Trav

open LoopMultigraph RemovableCircuits

variable {n : ℕ} {F : Frame n} {ℓ : ℕ}

/-! ### Doubled edges -/

theorem dAdj_rim (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) (b : Bool)
    {k : ℕ} (hk : k < n) (h : (k < act F ℓ b ↔ act F ℓ b % 2 = 1)) (hk2 : k % 2 = 0) :
    DAdj F.π (F.mult ℓ) (b, pt (dir F b) (base F b) k) (b, pt (dir F b) (base F b) (k + 1)) := by
  refine ⟨_, ?_, joins_rim b hk⟩
  rw [mult_eg hF h2 hℓ hn b hk]
  simp only [val, h, hk2, ↓reduceIte]

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, h1, h2.symm⟩

/-- `DAdjStatement` from the calculus of frames. -/
theorem dAdjStatement (hF : FrameStatement) : DAdjStatement := by
  intro n F ℓ h2 hℓ hn
  have hA := hF n F h2 (by omega)
  have hτ := fdn_cases hA hℓ hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j h0 h1
    refine ⟨.inr j, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [mult_spoke hn]
    simp only [h0, h1, or_self, ↓reduceIte]
  · intro k hk
    have h := dAdj_rim hA h2 hℓ hn false (k := 2 * k) (by omega)
      (by simp only [act]; omega) (by omega)
    simp only [dir, base, ← lab_eq] at h
    exact h
  · intro j h0 h1 h3
    have hj := hA.fd_lt j
    have h := dAdj_rim hA h2 hℓ hn true (k := F.fd j) hj
      (by simp only [act]; omega) h3
    simp only [dir, base] at h
    rw [← pi_eq] at h
    have e : F.π (F.up j) = pt F.fwdV (F.π (F.lab 0)) (F.fd j + 1) := by
      rw [pi_eq F (F.up j), hA.fd_up]
      rcases Nat.lt_or_ge (F.fd j + 1) n with h4 | h4
      · rw [Nat.mod_eq_of_lt h4]
      · rw [show F.fd j + 1 = n by omega, Nat.mod_self, pt_zero, pt_n]
    rw [e]; exact h
  · intro j h0 h1 h3
    have hj := hA.fd_lt j
    have hdn := pi_eq F (F.dn j)
    rw [hA.fd_dn] at hdn
    apply dAdj_symm
    rcases Nat.eq_zero_or_pos (F.fd j) with h4 | h4
    · have h := dAdj_rim hA h2 hℓ hn true (k := n - 1) (by omega)
        (by simp only [act]; omega) (by omega)
      simp only [dir, base] at h
      rw [show n - 1 + 1 = n by omega, pt_n] at h
      rw [h4, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hdn
      rw [hdn, pi_eq F j, h4, pt_zero]
      exact h
    · rw [Nat.mod_eq_of_lt (show n - F.fd j < n by omega)] at h1 h3
      have h := dAdj_rim hA h2 hℓ hn true (k := F.fd j - 1) (by omega)
        (by simp only [act]; omega) (by omega)
      simp only [dir, base] at h
      rw [show F.fd j - 1 + 1 = F.fd j by omega, ← pi_eq] at h
      rw [show F.fd j + (n - 1) = (F.fd j - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hdn
      rw [hdn]; exact h

/-! ### The vertices of `H` and the active vertices -/

theorem fd_symm (q : Fin n) : F.fd (F.π.symm q) = cd F (true, q) := by
  simp only [Frame.fd, cd, dir, base, co, Equiv.apply_symm_apply]
  rfl

theorem symm_zero (q : Fin n) : F.π.symm q = F.lab 0 ↔ cd F (true, q) = 0 :=
  spokeAt_zero (F := F) (true, q)

theorem onH_iff (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) (v : Bool × Fin n) :
    F.onH ℓ v ↔ cd F v = 0 ∨ (act F ℓ v.1 % 2 = 1 ∧ act F ℓ v.1 ≤ cd F v) ∨
      (act F ℓ v.1 % 2 = 0 ∧ cd F v ≤ act F ℓ v.1) := by
  have hτ := fdn_cases hF hℓ hn
  have hlt := cd_lt F v
  obtain ⟨b, q⟩ := v
  cases b
  · have h0 : q = F.lab 0 ↔ cd F (false, q) = 0 := spokeAt_zero (F := F) (false, q)
    have h1 : F.num q = cd F (false, q) := num_eq F q
    simp only [Frame.onH, act, h0, h1]
    omega
  · simp only [Frame.onH, act, symm_zero, fd_symm]
    omega

theorem isH_onH (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n)
    (v : Bool × Fin n) : IsH F.π (F.mult ℓ) v ↔ F.onH ℓ v := by
  have hb := act_bounds hF hℓ hn v.1
  have hlt := cd_lt F v
  rw [isH_iff, onH_iff hF h2 hℓ hn, mult_spokeAt hF hℓ hn]
  have hs : (if cd F v = 0 ∨ cd F v = act F ℓ v.1 then 1 else 2) = 1 ↔
      (cd F v = 0 ∨ cd F v = act F ℓ v.1) := by split_ifs <;> simp_all
  rw [hs]
  rcases mult_pair hF h2 hℓ hn v with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rw [h1, h1', val_one, val_one] <;> split_ifs <;> omega

theorem active_iff (hn : ℓ < n) (v : Bool × Fin n) :
    Active F.π (F.mult ℓ) v ↔ ∃ k, v = F.start ℓ k := by
  have h1 : Active F.π (F.mult ℓ) v ↔ spokeAt F.π v = F.lab 0 ∨ spokeAt F.π v = F.lab ℓ := by
    unfold Active
    rw [mult_spoke hn]
    split_ifs with h <;> simp [h]
  rw [h1]
  constructor
  · obtain ⟨b, q⟩ := v
    cases b
    · rintro (h | h)
      · exact ⟨0, Prod.ext rfl h⟩
      · exact ⟨3, Prod.ext rfl h⟩
    · rintro (h | h)
      · exact ⟨1, Prod.ext rfl ((Equiv.symm_apply_eq F.π).1 h)⟩
      · exact ⟨2, Prod.ext rfl ((Equiv.symm_apply_eq F.π).1 h)⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl (F.π.symm_apply_apply _)
    · exact Or.inr (F.π.symm_apply_apply _)
    · exact Or.inr rfl

/-! ### The traversal -/

theorem hpos_u (j : Fin n) : F.hpos ℓ (false, j) =
    if cd F (false, j) = 0 then 0 else 2 + (F.D 0 ℓ).natAbs + (cd F (false, j) - ℓ) := by
  have h0 : j = F.lab 0 ↔ cd F (false, j) = 0 := spokeAt_zero (F := F) (false, j)
  have h1 : F.num j = cd F (false, j) := num_eq F j
  simp only [Frame.hpos, h0, h1]

theorem hpos_v (q : Fin n) : F.hpos ℓ (true, q) =
    if cd F (true, q) = 0 then 1
    else if 0 < F.D 0 ℓ then 1 + (n - cd F (true, q)) else 1 + cd F (true, q) := by
  simp only [Frame.hpos, symm_zero, fd_symm]

/-- The local number on `V` of the vertex of `H` listed at `k`. -/
def vnum (F : Frame n) (ℓ k : ℕ) : ℕ := if 0 < F.D 0 ℓ then n - (k - 1) else k - 1

/-- The local number on `U` of the vertex of `H` listed at `k`. -/
def unum (F : Frame n) (ℓ k : ℕ) : ℕ := ℓ + (k - 2 - (F.D 0 ℓ).natAbs)

/-- The vertex of `H` listed at `k`. -/
def vt (F : Frame n) (ℓ k : ℕ) : Bool × Fin n :=
  if k = 0 then (false, F.lab 0)
  else if k ≤ 1 + (F.D 0 ℓ).natAbs then (true, pt (dir F true) (base F true) (vnum F ℓ k))
  else (false, pt (dir F false) (base F false) (unum F ℓ k))

/-- The edge of `H` leaving the vertex listed at `k`. -/
def ht (F : Frame n) (ℓ k : ℕ) : PEdge n :=
  if k = 0 then .inr (F.lab 0)
  else if k ≤ (F.D 0 ℓ).natAbs then
    .inl (true, eg (dir F true) (base F true) (if 0 < F.D 0 ℓ then n - k else k - 1))
  else if k = 1 + (F.D 0 ℓ).natAbs then .inr (F.lab ℓ)
  else .inl (false, eg (dir F false) (base F false) (unum F ℓ k))

/-- The place in the reading of an edge of `H`. -/
def hepos (F : Frame n) (ℓ : ℕ) : PEdge n → ℕ
  | .inr j => if j = F.lab 0 then 0 else 1 + (F.D 0 ℓ).natAbs
  | .inl (true, p) =>
      if 0 < F.D 0 ℓ then n - eix (dir F true) (base F true) p
      else eix (dir F true) (base F true) p + 1
  | .inl (false, p) =>
      2 + (F.D 0 ℓ).natAbs + (eix (dir F false) (base F false) p - ℓ)

theorem cd_pt (b : Bool) {k : ℕ} (hk : k < n) : cd F (b, pt (dir F b) (base F b) k) = k :=
  co_pt _ _ hk

theorem cd_base (b : Bool) (h : 0 < n) : cd F (b, base F b) = 0 := by
  rw [← pt_zero (dir F b) (base F b), cd_pt b h]

theorem pt_vnum_one : pt (dir F true) (base F true) (vnum F ℓ 1) = base F true := by
  unfold vnum
  split_ifs
  · rw [Nat.sub_self, Nat.sub_zero, pt_n]
  · rw [Nat.sub_self, pt_zero]

theorem hpos_vt (hF : FrameApi F) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) {k : ℕ} (hk : k < F.hlen ℓ) :
    F.hpos ℓ (vt F ℓ k) = k := by
  have hτ := fdn_cases hF hℓ hn
  unfold Frame.hlen at hk
  unfold vt
  split_ifs with h0 h1
  · rw [hpos_u, show cd F (false, F.lab 0) = 0 from cd_base false (by omega)]
    simp [h0]
  · rw [hpos_v]
    by_cases h3 : k = 1
    · have e : pt (dir F true) (base F true) (vnum F ℓ k) = base F true := by
        unfold vnum
        split_ifs
        · rw [h3, Nat.sub_self, Nat.sub_zero, pt_n]
        · rw [h3, Nat.sub_self, pt_zero]
      rw [e, cd_base true (by omega)]
      simp [h3]
    · have hv : vnum F ℓ k < n := by unfold vnum; split_ifs <;> omega
      rw [cd_pt true hv]
      unfold vnum
      split_ifs <;> omega
  · have hv : unum F ℓ k < n := by unfold unum; omega
    rw [hpos_u, cd_pt false hv]
    unfold unum
    split_ifs <;> omega

theorem hpos_lt (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) {v : Bool × Fin n}
    (h : F.onH ℓ v) : F.hpos ℓ v < F.hlen ℓ := by
  have hτ := fdn_cases hF hℓ hn
  have hlt := cd_lt F v
  rw [onH_iff hF h2 hℓ hn] at h
  unfold Frame.hlen
  obtain ⟨b, q⟩ := v
  cases b
  · rw [hpos_u]; split_ifs <;> omega
  · rw [hpos_v]
    simp only [act] at h
    split_ifs <;> omega

theorem vt_hpos (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n)
    {v : Bool × Fin n} (h : F.onH ℓ v) : vt F ℓ (F.hpos ℓ v) = v := by
  have hτ := fdn_cases hF hℓ hn
  have hlt := cd_lt F v
  rw [onH_iff hF h2 hℓ hn] at h
  obtain ⟨b, q⟩ := v
  have hq : pt (dir F b) (base F b) (cd F (b, q)) = q := pt_co _ _ _
  cases b
  · rw [hpos_u]
    simp only [act] at h
    by_cases h0 : cd F (false, q) = 0
    · simp only [h0, ↓reduceIte, vt]
      rw [h0, pt_zero] at hq
      exact Prod.ext rfl hq
    · have e : unum F ℓ (2 + (F.D 0 ℓ).natAbs + (cd F (false, q) - ℓ)) = cd F (false, q) := by
        unfold unum; omega
      have h3 : ¬ 2 + (F.D 0 ℓ).natAbs + (cd F (false, q) - ℓ) = 0 := by omega
      have h4 : ¬ 2 + (F.D 0 ℓ).natAbs + (cd F (false, q) - ℓ) ≤ 1 + (F.D 0 ℓ).natAbs := by
        omega
      simp only [h0, ↓reduceIte, vt, h3, h4, e, hq]
  · rw [hpos_v]
    simp only [act] at h
    by_cases h0 : cd F (true, q) = 0
    · have e : pt (dir F true) (base F true) (vnum F ℓ 1) = q := by
        rw [h0, pt_zero] at hq
        unfold vnum
        split_ifs
        · rw [Nat.sub_self, Nat.sub_zero, pt_n]; exact hq
        · rw [Nat.sub_self, pt_zero]; exact hq
      have h3 : 1 ≤ 1 + (F.D 0 ℓ).natAbs := by omega
      simp only [h0, ↓reduceIte, vt, one_ne_zero, h3, e]
    · by_cases h5 : 0 < F.D 0 ℓ
      · have e : vnum F ℓ (1 + (n - cd F (true, q))) = cd F (true, q) := by
          simp only [vnum, h5, ↓reduceIte]; omega
        have h3 : ¬ 1 + (n - cd F (true, q)) = 0 := by omega
        have h4 : 1 + (n - cd F (true, q)) ≤ 1 + (F.D 0 ℓ).natAbs := by omega
        simp only [h0, h5, ↓reduceIte, vt, h3, h4, e, hq]
      · have e : vnum F ℓ (1 + cd F (true, q)) = cd F (true, q) := by
          simp only [vnum, h5, ↓reduceIte]; omega
        have h3 : ¬ 1 + cd F (true, q) = 0 := by omega
        have h4 : 1 + cd F (true, q) ≤ 1 + (F.D 0 ℓ).natAbs := by omega
        simp only [h0, h5, ↓reduceIte, vt, h3, h4, e, hq]

/-! ### The edges of the traversal -/

theorem ht_one (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) {k : ℕ}
    (hk : k < F.hlen ℓ) : F.mult ℓ (ht F ℓ k) = 1 := by
  have hτ := fdn_cases hF hℓ hn
  unfold Frame.hlen at hk
  unfold ht
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte, mult_spoke hn, true_or]
  by_cases h1 : k ≤ (F.D 0 ℓ).natAbs
  · simp only [h0, h1, ↓reduceIte]
    rw [mult_eg hF h2 hℓ hn true (by split_ifs <;> omega), val_one]
    simp only [act]
    split_ifs <;> omega
  by_cases h3 : k = 1 + (F.D 0 ℓ).natAbs
  · simp only [h0, h1, ↓reduceIte]
    simp only [h3, ↓reduceIte, mult_spoke hn, or_true]
  · simp only [h0, h1, h3, ↓reduceIte]
    rw [mult_eg hF h2 hℓ hn false (by unfold unum; omega), val_one]
    simp only [act, unum]
    omega

theorem ht_joins (hF : FrameApi F) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) {k : ℕ}
    (hk : k < F.hlen ℓ) :
    Joins F.π (ht F ℓ k) (vt F ℓ k) (vt F ℓ ((k + 1) % F.hlen ℓ)) := by
  have hτ := fdn_cases hF hℓ hn
  have hlen : F.hlen ℓ = 2 + (F.D 0 ℓ).natAbs + (n - ℓ) := rfl
  by_cases h0 : k = 0
  · have e : vt F ℓ ((k + 1) % F.hlen ℓ) = (true, F.π (F.lab 0)) := by
      rw [Nat.mod_eq_of_lt (by omega), h0]
      have h3 : 1 ≤ 1 + (F.D 0 ℓ).natAbs := by omega
      simp only [vt, h3, Nat.zero_add, one_ne_zero, ↓reduceIte, pt_vnum_one]
      rfl
    rw [e]
    simp only [h0, ht, vt, ↓reduceIte]
    exact Or.inl ⟨rfl, rfl⟩
  by_cases h1 : k ≤ (F.D 0 ℓ).natAbs
  · rw [Nat.mod_eq_of_lt (by omega)]
    have h3 : k ≤ 1 + (F.D 0 ℓ).natAbs := by omega
    have h4 : k + 1 ≤ 1 + (F.D 0 ℓ).natAbs := by omega
    have h5 : ¬ k + 1 = 0 := by omega
    simp only [ht, vt, h0, h1, h3, h4, h5, ↓reduceIte, vnum]
    by_cases h6 : 0 < F.D 0 ℓ
    · simp only [h6, ↓reduceIte]
      have h := joins_rim (F := F) true (k := n - k) (by omega)
      rw [show n - k + 1 = n - (k - 1) by omega] at h
      exact h.symm
    · simp only [h6, ↓reduceIte]
      have h := joins_rim (F := F) true (k := k - 1) (by omega)
      rw [show k - 1 + 1 = k + 1 - 1 by omega] at h
      exact h
  by_cases h3 : k = 1 + (F.D 0 ℓ).natAbs
  · rw [Nat.mod_eq_of_lt (by omega)]
    have e1 : vt F ℓ k = (true, F.π (F.lab ℓ)) := by
      have h4 : k ≤ 1 + (F.D 0 ℓ).natAbs := h3.le
      have h5 : vnum F ℓ k = F.fdn ℓ := by unfold vnum; split_ifs <;> omega
      simp only [vt, h0, h4, ↓reduceIte, h5]
      exact Prod.ext rfl (pi_eq F (F.lab ℓ)).symm
    have e2 : vt F ℓ (k + 1) = (false, F.lab ℓ) := by
      have h4 : ¬ k + 1 ≤ 1 + (F.D 0 ℓ).natAbs := by omega
      have h5 : ¬ k + 1 = 0 := by omega
      have h6 : unum F ℓ (k + 1) = ℓ := by unfold unum; omega
      simp only [vt, h4, h5, ↓reduceIte, h6]
      exact Prod.ext rfl (lab_eq F ℓ).symm
    rw [e1, e2]
    simp only [ht, h0, h1, ↓reduceIte]
    simp only [h3, ↓reduceIte]
    exact Or.inr ⟨rfl, rfl⟩
  · have h4 : ¬ k ≤ 1 + (F.D 0 ℓ).natAbs := by omega
    have h := joins_rim (F := F) false (k := unum F ℓ k) (by unfold unum; omega)
    have e : vt F ℓ ((k + 1) % F.hlen ℓ) =
        (false, pt (dir F false) (base F false) (unum F ℓ k + 1)) := by
      rcases Nat.lt_or_ge (k + 1) (F.hlen ℓ) with h7 | h7
      · rw [Nat.mod_eq_of_lt h7]
        have h5 : ¬ k + 1 = 0 := by omega
        have h6 : ¬ k + 1 ≤ 1 + (F.D 0 ℓ).natAbs := by omega
        have h8 : unum F ℓ (k + 1) = unum F ℓ k + 1 := by unfold unum; omega
        simp only [vt, h5, h6, ↓reduceIte, h8]
      · have h8 : unum F ℓ k + 1 = n := by unfold unum; omega
        rw [show k + 1 = F.hlen ℓ by omega, Nat.mod_self, h8, pt_n]
        simp only [vt, ↓reduceIte, base]
    rw [e]
    simp only [ht, vt, h0, h1, h3, h4, ↓reduceIte]
    exact h

theorem hepos_ht (hF : FrameApi F) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) {k : ℕ}
    (hk : k < F.hlen ℓ) : hepos F ℓ (ht F ℓ k) = k := by
  have hτ := fdn_cases hF hℓ hn
  have hlen : F.hlen ℓ = 2 + (F.D 0 ℓ).natAbs + (n - ℓ) := rfl
  unfold ht
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte, hepos]
  by_cases h1 : k ≤ (F.D 0 ℓ).natAbs
  · simp only [h0, h1, ↓reduceIte, hepos]
    rw [eix_eg _ _ (by split_ifs <;> omega)]
    split_ifs <;> omega
  by_cases h3 : k = 1 + (F.D 0 ℓ).natAbs
  · have hne : F.lab ℓ ≠ F.lab 0 := by
      intro e
      have := (hF.lab_inj ℓ 0).1 e
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hn] at this
      omega
    simp only [h0, h1, ↓reduceIte]
    simp only [h3, ↓reduceIte, hepos, hne]
  · simp only [h0, h1, h3, ↓reduceIte, hepos]
    rw [eix_eg _ _ (by unfold unum; omega)]
    unfold unum
    omega

/-- The traversal of `H` in the order of `hpos`. -/
def traversal (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) :
    Traversal F.π (F.mult ℓ) (Fin (F.hlen ℓ)) where
  vert k := vt F ℓ k.val
  vert_inj j k h := by
    apply Fin.ext
    rw [← hpos_vt hF hℓ hn j.isLt, ← hpos_vt hF hℓ hn k.isLt]
    exact congrArg _ h
  vert_isH k := by
    have h := ht_joins hF hℓ hn k.isLt
    refine ⟨_, ht_one hF h2 hℓ hn k.isLt, ?_⟩
    rcases h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  vert_surj v h := by
    have h' := (isH_onH hF h2 hℓ hn v).1 h
    exact ⟨⟨F.hpos ℓ v, hpos_lt hF h2 hℓ hn h'⟩, vt_hpos hF h2 hℓ hn h'⟩
  next := finRotate _
  hedge k := ht F ℓ k.val
  hedge_one k := ht_one hF h2 hℓ hn k.isLt
  hedge_joins k := by
    rw [finRotate_val]
    exact ht_joins hF hℓ hn k.isLt
  hedge_inj j k h := by
    apply Fin.ext
    rw [← hepos_ht hF hℓ hn j.isLt, ← hepos_ht hF hℓ hn k.isLt]
    exact congrArg _ h

/-- `TravStatement` from the calculus of frames. -/
theorem travStatement (hF : FrameStatement) : TravStatement := by
  intro n F ℓ h2 h3 hℓ hn
  have hA := hF n F h2 h3
  have hτ := fdn_cases hA hℓ hn
  refine ⟨trialLike hA h2 hℓ hn, isH_onH hA h2 hℓ hn, active_iff hn, ?_,
    traversal hA h2 hℓ hn, fun k ↦ finRotate_val k, fun k ↦ hpos_vt hA hℓ hn k.isLt⟩
  unfold Frame.hlen
  omega

end Trav
end BergeFulkersonPermutation
end GraphPuzzles
