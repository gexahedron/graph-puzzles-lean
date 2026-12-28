module

public import GraphPuzzles.BergeFulkersonPermutation.QuadMarks

@[expose] public section

/-!
# Lane Quad: the four-label trial with two circuits

The first circuit is `u_1 u_2 v_2 … v_1`, the second one `u_3 … u_0 v_0 … v_3`. The words are `2 1`
and `π 0 3`, where `π` lists the letters of the exterior marks in exterior order.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

open LoopMultigraph RemovableCircuits Trav

variable {n : ℕ} {F : Frame n} {p q r s : ℕ} {up1 up2 : Bool} {f1 f2 : ℕ}

/-! ### The listed active vertices of `V` -/

theorem vt1_two (C : Conf F p q r s up1 up2 f1 f2) :
    vt1 F q r up1 2 = P F true (F.fdn 2) := by
  have h2 := C.fd2
  cases up1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;> rw [h2] <;> simp [vt1, g1]

theorem vt1_last (C : Conf F p q r s up1 up2 f1 f2) :
    vt1 F q r up1 (r - q + 2) = P F true (F.fdn f1) := by
  have h1 := C.fd1
  have hqr := C.qr
  have h : ¬ r - q + 2 < 2 := by omega
  simp only [vt1, h, ↓reduceIte, h1]
  congr 1
  unfold g1
  split_ifs <;> omega

theorem vt2_zero (C : Conf F p q r s up1 up2 f1 f2) :
    vt2 F up2 (n - 2) = P F true (F.fdn 0) := by
  have h0 := C.api.fdn_zero
  have h : ¬ n - 2 < n - 2 := by omega
  simp only [vt2, h, ↓reduceIte, h0]
  apply P_congr
  unfold g2
  split_ifs <;> omega

theorem vt2_last (C : Conf F p q r s up1 up2 f1 f2) :
    vt2 F up2 (n - 2 + len2 n p s up2) = P F true (F.fdn f2) := by
  have h1 := C.fd3
  have hsn := C.sn
  have h : ¬ n - 2 + len2 n p s up2 < n - 2 := by omega
  simp only [vt2, h, ↓reduceIte, h1]
  congr 1
  unfold g2 len2
  split_ifs <;> omega

theorem vt2_ext (E : ℕ) (h : 3 < E ∧ E < n) : vt2 F up2 (E - 3) = P F false E := by
  have h' : E - 3 < n - 2 := by omega
  simp only [vt2, h', ↓reduceIte]
  congr 1
  omega

theorem len2_pos (C : Conf F p q r s up1 up2 f1 f2) : 0 < len2 n p s up2 := by
  have he := ends_cases C
  have hsp := C.sp
  rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> simp only [len2, Bool.false_eq_true, ↓reduceIte] <;>
    omega

/-! ### Two circuits -/

/-- The successor when each block closes up. -/
def nx2 (n p q r s : ℕ) (up2 : Bool) : Equiv.Perm (Ix n p q r s up2) :=
  Equiv.sumCongr (finRotate _) (finRotate _)

theorem nx2_joins (C : Conf F p q r s up1 up2 1 3) (w : Ix n p q r s up2) :
    Joins F.π (hs F p q r s up1 up2 1 3 w) (vs F p q r s up1 up2 w)
      (vs F p q r s up1 up2 (nx2 n p q r s up2 w)) := by
  have h5 := C.five
  rcases w with k | k
  · have h := joins1 C k.isLt
    change Joins F.π (ht1 F q r up1 1 k) (vt1 F q r up1 k) (vt1 F q r up1 (finRotate _ k).val)
    rw [finRotate_val]
    split_ifs at h with h1
    · rw [Nat.mod_eq_of_lt h1]; exact h
    · have := k.isLt
      rw [show k.val + 1 = L1 q r by omega, Nat.mod_self]
      exact h
  · have h := joins2 C k.isLt
    change Joins F.π (ht2 F p s up2 3 k) (vt2 F up2 k) (vt2 F up2 (finRotate _ k).val)
    rw [finRotate_val]
    split_ifs at h with h1
    · rw [Nat.mod_eq_of_lt h1]; exact h
    · have := k.isLt
      rw [show k.val + 1 = L2 n p s up2 by omega, Nat.mod_self]
      have h3 : 0 < n - 2 := by omega
      simp only [vt2, h3, ↓reduceIte]
      exact h

theorem rotate_parity {L : ℕ} (hL : L % 2 = 0) (k : Fin L) :
    decide ((finRotate L k).val % 2 = 1) ≠ decide (k.val % 2 = 1) := by
  have hk := k.isLt
  rw [finRotate_val, ne_eq, decide_eq_decide]
  rcases Nat.lt_or_ge (k.val + 1) L with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show k.val + 1 = L by omega, Nat.mod_self]; omega

/-- The places of the marks on the first circuit. -/
def F1 (q r : ℕ) : Fin 2 → ℕ := ![2, r - q + 2]

/-- The places of the marks on the second circuit; `e` lists the exterior marks. -/
def F2 (n l : ℕ) (e : Fin 4 → ℕ) : Fin 6 → ℕ :=
  ![e 0 - 3, e 1 - 3, e 2 - 3, e 3 - 3, n - 2, n - 2 + l]

theorem F1_mono (h : q < r) : StrictMono (F1 q r) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  simp [F1]; omega

theorem F2_mono {l : ℕ} {e : Fin 4 → ℕ} (hl : 0 < l) (he : StrictMono e)
    (h : ∀ k, 3 < e k ∧ e k < n) : StrictMono (F2 n l e) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have a0 : e 0 < e 1 := he (by decide)
  have a1 : e 1 < e 2 := he (by decide)
  have a2 : e 2 < e 3 := he (by decide)
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change e 0 - 3 < e 1 - 3; omega
  · change e 1 - 3 < e 2 - 3; omega
  · change e 2 - 3 < e 3 - 3; omega
  · change e 3 - 3 < n - 2; omega
  · change n - 2 < n - 2 + l; omega

/-- The four-label comparison with two circuits: if the exterior mark of `v_0` precedes the one of
`v_3`, the trial succeeds. -/
theorem pair_succeeds (hG : GenRealStatement) (C : Conf F p q r s up1 up2 1 3)
    (hb1 : (r - q) % 2 = 1) (hb2 : len2 n p s up2 % 2 = 0) (E : Fin 4 → ℕ)
    (hE : ∀ l, 3 < E l ∧ E l < n) (hinj : Function.Injective E)
    (hj : ∀ l : Fin 4, DJoin F.π (lm F p q r s) (P F true (F.fdn l.val)) (P F false (E l)))
    (h03 : E 0 < E 3) : Succeeds F.π (lm F p q r s) := by
  have h5 := C.five
  have hodd := C.odd
  have hqr := C.qr
  have hl2 := len2_pos C
  let T := traversal C (nx2 n p q r s up2) (nx2_joins C)
  obtain ⟨S, hS, -, hd, he, hsucc⟩ := hG n F.π _ (by omega) (trialLike C) _ T
  have e1 : L1 q r = r - q + 3 := rfl
  have e2 : L2 n p s up2 = n - 1 + len2 n p s up2 := rfl
  let c1 : ℕ → Ix n p q r s up2 := fun i ↦ .inl ⟨i % L1 q r, Nat.mod_lt _ (by omega)⟩
  let c2 : ℕ → Ix n p q r s up2 := fun i ↦ .inr ⟨i % L2 n p s up2, Nat.mod_lt _ (by omega)⟩
  have v1 : ∀ i < L1 q r, T.vert (c1 i) = vt1 F q r up1 i := fun i hi ↦ by
    change vt1 F q r up1 (i % L1 q r) = _
    rw [Nat.mod_eq_of_lt hi]
  have v2 : ∀ i < L2 n p s up2, T.vert (c2 i) = vt2 F up2 i := fun i hi ↦ by
    change vt2 F up2 (i % L2 n p s up2) = _
    rw [Nat.mod_eq_of_lt hi]
  have n1 : ∀ i < L1 q r, S.next (c1 i) = c1 ((i + 1) % L1 q r) := fun i hi ↦ by
    rw [hS]
    refine congrArg Sum.inl (Fin.ext ?_)
    rw [finRotate_val]
    simp only [Nat.mod_add_mod, Nat.mod_mod]
  have n2 : ∀ i < L2 n p s up2, S.next (c2 i) = c2 ((i + 1) % L2 n p s up2) := fun i hi ↦ by
    rw [hS]
    refine congrArg Sum.inr (Fin.ext ?_)
    rw [finRotate_val]
    simp only [Nat.mod_add_mod, Nat.mod_mod]
  let a : Fin 4 → Ix n p q r s up2 :=
    ![c2 (n - 2), c1 (r - q + 2), c1 2, c2 (n - 2 + len2 n p s up2)]
  let b : Fin 4 → Ix n p q r s up2 := fun l ↦ c2 (E l - 3)
  obtain ⟨hpart, hab, heven⟩ := marks_even C.api h5 T S hd he a b (fun l ↦ l.val) E
    (fun l ↦ by omega) hE
    (by
      intro l
      fin_cases l
      · exact (v2 _ (by omega)).trans (vt2_zero C)
      · exact (v1 _ (by omega)).trans (vt1_last C)
      · exact (v1 _ (by omega)).trans (vt1_two C)
      · exact (v2 _ (by omega)).trans (vt2_last C))
    (fun l ↦ (v2 _ (by have := hE l; omega)).trans (vt2_ext _ (hE l))) hj
    (fun k hk h ↦ absurd rfl (h ⟨k, by omega⟩))
  obtain ⟨o, ho⟩ := exists_sort E hinj
  have oinj : Function.Injective o := fun x y h ↦ ho.injective (congrArg E h)
  have osurj : Function.Surjective o := Finite.injective_iff_surjective.1 oinj
  have hEo : ∀ k, 3 < E (o k) ∧ E (o k) < n := fun k ↦ hE _
  have m1 := F1_mono hqr
  have m2 := F2_mono hl2 ho hEo
  have b1 : ∀ x, F1 q r x < L1 q r := by
    intro x
    fin_cases x
    · change 2 < L1 q r; omega
    · change r - q + 2 < L1 q r; omega
  have b2 : ∀ x, F2 n (len2 n p s up2) (fun k ↦ E (o k)) x < L2 n p s up2 := by
    intro x
    refine lt_of_le_of_lt (m2.monotone (Fin.le_last x)) ?_
    change n - 2 + len2 n p s up2 < _
    omega
  let mk : Fin 2 ⊕ Fin 6 → Ix n p q r s up2 :=
    Sum.elim (fun x ↦ c1 (F1 q r x)) (fun x ↦ c2 (F2 n (len2 n p s up2) (fun k ↦ E (o k)) x))
  have letter : ∀ x, mk x = a (twoWords o x) ∨ mk x = b (twoWords o x) := by
    rintro (x | x)
    · fin_cases x
      · exact Or.inl rfl
      · exact Or.inl rfl
    · fin_cases x
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
  have ca : ∀ l, ∃ x, mk x = a l := by
    intro l
    fin_cases l
    · exact ⟨.inr 4, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inr 5, rfl⟩
  have cb : ∀ l, ∃ x, mk x = b l := by
    intro l
    obtain ⟨k, rfl⟩ := osurj l
    fin_cases k
    · exact ⟨.inr 0, rfl⟩
    · exact ⟨.inr 1, rfl⟩
    · exact ⟨.inr 2, rfl⟩
    · exact ⟨.inr 3, rfl⟩
  have ev : ∀ w, S.even w = true ↔ ∃ x, mk x = w := by
    intro w
    rw [heven]
    constructor
    · rintro ⟨l, rfl | rfl⟩
      · exact ca l
      · exact cb l
    · rintro ⟨x, rfl⟩
      exact ⟨_, letter x⟩
  have i1 : ∀ i j, i < L1 q r → j < L1 q r → c1 i = c1 j → i = j := by
    intro i j hi hj' h
    have := congrArg Fin.val (Sum.inl.inj h)
    simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj'] using this
  have i2 : ∀ i j, i < L2 n p s up2 → j < L2 n p s up2 → c2 i = c2 j → i = j := by
    intro i j hi hj' h
    have := congrArg Fin.val (Sum.inr.inj h)
    simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj'] using this
  have ev1 : ∀ i < L1 q r, S.even (c1 i) = true ↔ ∃ x, F1 q r x = i := by
    intro i hi
    rw [ev]
    constructor
    · rintro ⟨x | x, h⟩
      · exact ⟨x, i1 _ _ (b1 x) hi h⟩
      · exact absurd h Sum.inr_ne_inl
    · rintro ⟨x, rfl⟩; exact ⟨.inl x, rfl⟩
  have ev2 : ∀ i < L2 n p s up2, S.even (c2 i) = true ↔
      ∃ x, F2 n (len2 n p s up2) (fun k ↦ E (o k)) x = i := by
    intro i hi
    rw [ev]
    constructor
    · rintro ⟨x | x, h⟩
      · exact absurd h Sum.inl_ne_inr
      · exact ⟨x, i2 _ _ (b2 x) hi h⟩
    · rintro ⟨x, rfl⟩; exact ⟨.inr x, rfl⟩
  have H : Slots S mk (rot 1 5) (twoWords o) a b := {
    inj := by
      rintro (x | x) (y | y) h
      · rw [m1.injective (i1 _ _ (b1 x) (b1 y) h)]
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · rw [m2.injective (i2 _ _ (b2 x) (b2 y) h)]
    even := ev
    next := by
      rintro (x | x)
      · exact chart_next n1 _ m1 b1 ev1 x
      · exact chart_next n2 _ m2 b2 ev2 x
    letter := letter
    part := hpart
    ainj := by
      intro l l' h
      have h' : b l = b l' := by rw [← hpart, ← hpart, h]
      have h1 := hE l
      have h2 := hE l'
      have := i2 _ _ (by omega) (by omega) h'
      exact hinj (by omega)
    ab := hab }
  have hB : ∀ i j, i < j → Before (o i) (o j) := by
    intro i j hij
    refine ⟨fun h ↦ hij.ne (oinj h), ?_⟩
    rintro ⟨h, h'⟩
    have := ho hij
    simp only [h, h'] at this
    omega
  have hw := twoWords_check (o 0) (o 1) (o 2) (o 3) (hB _ _ (by decide)) (hB _ _ (by decide))
    (hB _ _ (by decide)) (hB _ _ (by decide)) (hB _ _ (by decide)) (hB _ _ (by decide))
  have ho' : twoWords ![o 0, o 1, o 2, o 3] = twoWords o := rfl
  rw [ho'] at hw
  refine hsucc ⟨Sum.elim (fun k ↦ decide (k.val % 2 = 1)) (fun k ↦ decide (k.val % 2 = 1)), ?_⟩
    (Or.inr (Or.inr ⟨?_, ?_, H.loopless hw.1, H.oddPair hw.2⟩))
  · rintro (k | k)
    · exact rotate_parity (by omega) k
    · exact rotate_parity (by omega) k
  · rw [H.numMarks]; rfl
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · have h := chart_marked n1 hk (b1 0) ((ev1 _ (b1 0)).2 ⟨0, rfl⟩)
      have e : c1 k = .inl ⟨k, hk⟩ := congrArg Sum.inl (Fin.ext (Nat.mod_eq_of_lt hk))
      rwa [e] at h
    · have h := chart_marked n2 hk (b2 0) ((ev2 _ (b2 0)).2 ⟨0, rfl⟩)
      have e : c2 k = .inr ⟨k, hk⟩ := congrArg Sum.inr (Fin.ext (Nat.mod_eq_of_lt hk))
      rwa [e] at h

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
