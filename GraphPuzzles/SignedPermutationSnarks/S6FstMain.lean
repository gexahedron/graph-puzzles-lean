module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# The first test of Lemma 6.7

All labels are ordinary, so that each row is a single portion. A row of type N has `d = 1` and the
bit `1` at its initial tip; a row of type C has `d = 0`; all other bits are `0`. The test is
balanced and its budget is the number of rows of type N.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Fst

variable {ι : Type} [DecidableEq ι]

/-- The bits of a row of type `n`. -/
def fbit (n : Bool) (g : ℕ) : Bool := decide (g = 0) && n

/-- The currents of a row of type `n`. -/
def fcur (n : Bool) (g : ℕ) : ZMod 5 :=
  (-1) ^ (g + n.toNat) * (2 + 2 * if fbit n g then 1 else 0)

/-- A row of the first test. -/
def frow (l : List ι) (n : Bool) : S6Row ι := ⟨l, ∅, n, fcur n, fbit n⟩

/-- The first test. -/
def ftest (ι : Type) (nA nB : Bool) : S6Test ι :=
  ⟨∅, nA, nB, fcur nA, fcur nB, fbit nA, fbit nB⟩

/-! ## One row -/

theorem ord_eq (l : List ι) (n : Bool) (j : ℕ) : (frow l n).ord j = decide (j < l.length) := by
  by_cases h : j < l.length
  · simp [S6Row.ord, frow, h]
  · simp [S6Row.ord, frow, h]

theorem idx_eq (l : List ι) (n : Bool) {g : ℕ} (hg : g ≤ l.length) : (frow l n).idx g = g := by
  unfold S6Row.idx
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro j hj
  rw [Finset.mem_range] at hj
  rw [ord_eq]
  exact decide_eq_true (by omega)

theorem isInit_iff (l : List ι) (n : Bool) (g : ℕ) :
    (frow l n).isInit g = true ↔ g = 0 ∧ 0 < l.length := by
  simp only [S6Row.isInit, ord_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem isFin_iff (l : List ι) (n : Bool) (g : ℕ) :
    (frow l n).isFin g = true ↔ g = l.length ∧ 0 < l.length := by
  simp only [S6Row.isFin, ord_eq, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem isTip_iff (l : List ι) (n : Bool) (g : ℕ) :
    (frow l n).isTip g = true ↔ (g = 0 ∨ g = l.length) ∧ 0 < l.length := by
  rw [S6Row.isTip, Bool.or_eq_true, isInit_iff, isFin_iff]
  tauto

theorem fcur_ne (n : Bool) (g : ℕ) : fcur n g ≠ 0 := by
  unfold fcur
  rcases neg_one_pow_eq_or (ZMod 5) (g + n.toNat) with h | h <;> rw [h] <;>
    cases fbit n g <;> decide

theorem col_first (l : List ι) (n : Bool) : (frow l n).col 0 = !n := by
  unfold S6Row.col
  rw [idx_eq l n (Nat.zero_le _)]
  cases n <;> simp [frow]

theorem col_last (l : List ι) (n : Bool) (h : Odd l.length) :
    (frow l n).col (l.length - 1) = !n := by
  have h0 := h.pos
  unfold S6Row.col
  rw [idx_eq l n (Nat.sub_le _ _), Nat.sub_add_cancel h0]
  cases n
  · simpa [frow] using h
  · have h2 : ¬ Odd (l.length + 1) := Nat.not_odd_iff_even.mpr h.add_one
    simp [frow, h2]

theorem tipRank_first (l : List ι) (n : Bool) : (frow l n).tipRank 0 = 0 := by
  unfold S6Row.tipRank
  split_ifs <;> rfl

theorem tipRank_last (l : List ι) (n : Bool) (h : 0 < l.length) :
    (frow l n).tipRank l.length = l.length - 1 := by
  unfold S6Row.tipRank
  split_ifs with h1
  · rw [isInit_iff] at h1
    omega
  · rfl

theorem pref_first (l : List ι) (n : Bool) : (frow l n).pref 0 = true := by
  rw [S6Row.pref, S6Row.tipCol, tipRank_first, col_first]
  cases n <;> rfl

omit [DecidableEq ι] in
theorem bit_pos (l : List ι) (n : Bool) {g : ℕ} (h : 0 < g) : (frow l n).bit g = false := by
  have : g ≠ 0 := by omega
  simp [frow, fbit, this]

theorem pref_last (l : List ι) (n : Bool) (h : Odd l.length) :
    (frow l n).pref l.length = !n := by
  rw [S6Row.pref, S6Row.tipCol, tipRank_last l n h.pos, col_last l n h, bit_pos l n h.pos]
  cases n <;> rfl

theorem valid (l : List ι) (n : Bool) (s : ι) : (frow l n).Valid s where
  cur_ne := fun g _ _ ↦ fcur_ne n g
  cur_tip := by
    intro g hg _
    rw [idx_eq l n hg]
    rfl
  two := by
    rintro j ⟨_, _, h⟩
    rw [bit_pos l n (Nat.succ_pos j)] at h
    exact Bool.noConfusion h
  atS := by
    intro j _ hc
    rw [S6Row.selAt, bit_pos l n (Nat.succ_pos j), Bool.and_false, Bool.or_false]
    by_cases hj : j = 0
    · subst hj
      rw [col_first] at hc
      have hn : n = false := by simpa using hc
      subst hn
      simp [frow, fbit]
    · rw [bit_pos l n (Nat.pos_of_ne_zero hj), Bool.and_false]

theorem isPortion (l : List ι) (n : Bool) (h : 0 < l.length) :
    (frow l n).IsPortion 0 l.length := by
  refine ⟨h, le_refl _, ?_, ?_, ?_⟩
  · intro j _ hj
    rw [ord_eq]
    exact decide_eq_true hj
  · exact (isInit_iff l n 0).mpr ⟨rfl, h⟩
  · exact (isFin_iff l n _).mpr ⟨rfl, h⟩

theorem count_eq (l : List ι) (n : Bool) (h : 0 < l.length) (P : ℕ → Bool) :
    (frow l n).count P = (P 0).toNat + (P l.length).toNat := by
  have e : ((Finset.range ((frow l n).l.length + 1)).filter
      fun g ↦ ((frow l n).isTip g && P g) = true) =
      ({0, l.length} : Finset ℕ).filter fun g ↦ P g = true := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, isTip_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ⟨h1, h⟩, h2⟩
      change g < l.length + 1
      omega
  have hne : (0 : ℕ) ≠ l.length := by omega
  unfold S6Row.count
  rw [e, Finset.filter_insert, Finset.filter_singleton]
  cases h0 : P 0 <;> cases h1 : P l.length <;> simp [hne]

theorem tipCol_first (l : List ι) (n : Bool) : (frow l n).tipCol 0 = !n := by
  rw [S6Row.tipCol, tipRank_first, col_first]

theorem tipCol_last (l : List ι) (n : Bool) (h : Odd l.length) :
    (frow l n).tipCol l.length = !n := by
  rw [S6Row.tipCol, tipRank_last l n h.pos, col_last l n h]

omit [DecidableEq ι] in
theorem bit_first (l : List ι) (n : Bool) : (frow l n).bit 0 = n := by
  simp [frow, fbit]

theorem f_eq (l : List ι) (n : Bool) (h : Odd l.length) : (frow l n).f = 2 := by
  rw [S6Row.f, count_eq l n h.pos]
  rfl

theorem f1_eq (l : List ι) (n : Bool) (h : Odd l.length) :
    (frow l n).f1 = 2 * (!n).toNat := by
  rw [S6Row.f1, count_eq l n h.pos, tipCol_first, tipCol_last l n h, two_mul]

theorem q0_eq (l : List ι) (n : Bool) (h : Odd l.length) : (frow l n).q0 = n.toNat := by
  rw [S6Row.q0, count_eq l n h.pos, tipCol_first, tipCol_last l n h, bit_first,
    bit_pos l n h.pos]
  cases n <;> rfl

theorem q1_eq (l : List ι) (n : Bool) (h : Odd l.length) : (frow l n).q1 = 0 := by
  rw [S6Row.q1, count_eq l n h.pos, tipCol_first, tipCol_last l n h, bit_first,
    bit_pos l n h.pos]
  cases n <;> rfl

theorem rowCost_eq (l : List ι) (n : Bool) (ζ : ι → Bool) :
    (frow l n).rowCost ζ = (frow l n).cost ζ 0 l.length := by
  unfold S6Row.rowCost S6Row.cost
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext g
  simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
  exact Nat.lt_succ_iff

theorem fcur_first (n : Bool) : fcur n 0 = S6lo n := by
  cases n <;> decide

theorem fcur_last (n : Bool) {m : ℕ} (h : Odd m) : fcur n m = S6hi n := by
  have h0 : m ≠ 0 := by
    have := h.pos
    omega
  have hb : fbit n m = false := by simp [fbit, h0]
  unfold fcur
  rw [hb, pow_add, h.neg_one_pow]
  cases n <;> decide

/-- (Z1) at the initial tip of a row of type N. -/
theorem first_of_sel (l : List ι) (n : Bool) (ζ : ι → Bool)
    (hz : ∀ g, g ≤ l.length → (frow l n).sel g = true →
      (frow l n).valAt ζ ((frow l n).tipRank g) = (frow l n).pref g)
    (hn : n = true) (i : ι) (hi : l[0]? = some i) : ζ i = true := by
  have h0 : 0 < l.length := (List.getElem?_eq_some_iff.mp hi).1
  have hs : (frow l n).sel 0 = true := by
    rw [S6Row.sel, bit_first, hn, Bool.and_true, isTip_iff]
    exact ⟨Or.inl rfl, h0⟩
  have h := hz 0 (Nat.zero_le _) hs
  rw [pref_first, tipRank_first] at h
  have hv : (frow l n).valAt ζ 0 = ζ i := by
    change (l[0]?.map ζ).getD false = ζ i
    rw [hi]
    rfl
  rw [← hv, h]

/-! ## The test -/

theorem test_valid (T : Strip ι) (s : ι) (nA nB : Bool) (h : Odd T.len) :
    (ftest ι nA nB).Valid T s where
  s_ord := Finset.notMem_empty s
  oddM := by
    change Odd (T.labels \ ∅).card
    rwa [Finset.sdiff_empty, Strip.card_labels]
  rA := valid T.α nA s
  rB := valid T.β nB s
  T4 := fun i _ hi ↦ absurd hi (Finset.notMem_empty i)

theorem test_balanced (T : Strip ι) (nA nB : Bool) (h : Odd T.len) :
    (ftest ι nA nB).Balanced T := by
  have hB : Odd T.β.length := by rwa [Strip.length_β]
  change 2 * (((frow T.α nA).f1 + (frow T.β nB).f1 : ℕ) : ℤ) -
      (((frow T.α nA).f + (frow T.β nB).f : ℕ) : ℤ) =
    4 * (1 + (((frow T.α nA).q1 + (frow T.β nB).q1 : ℕ) : ℤ) -
      (((frow T.α nA).q0 + (frow T.β nB).q0 : ℕ) : ℤ))
  rw [f1_eq _ _ h, f1_eq _ _ hB, f_eq _ _ h, f_eq _ _ hB, q1_eq _ _ h, q1_eq _ _ hB,
    q0_eq _ _ h, q0_eq _ _ hB]
  cases nA <;> cases nB <;> decide

theorem test_K (T : Strip ι) (nA nB : Bool) (h : Odd T.len) :
    (ftest ι nA nB).K T = ((nA.toNat + nB.toNat : ℕ) : ℤ) := by
  have hB : Odd T.β.length := by rwa [Strip.length_β]
  change (((frow T.α nA).f1 + (frow T.β nB).f1 : ℕ) : ℤ) - 4 +
      3 * (((frow T.α nA).q0 + (frow T.β nB).q0 : ℕ) : ℤ) -
    (((frow T.α nA).q1 + (frow T.β nB).q1 : ℕ) : ℤ) = _
  rw [f1_eq _ _ h, f1_eq _ _ hB, q1_eq _ _ h, q1_eq _ _ hB, q0_eq _ _ h, q0_eq _ _ hB]
  cases nA <;> cases nB <;> decide

/-- **The first test of Lemma 6.7.** -/
theorem s6FirstTestStatement (hTest : S6TestStatement) (hHall : S6HallStatement)
    (hPortion : S6PortionStatement) : S6FirstTestStatement := by
  intro ι _ T s nA nB hs hodd _
  have hB : T.β.length = T.len := T.length_β
  have hBo : Odd T.β.length := by rwa [hB]
  have hv := test_valid T s nA nB hodd
  by_cases hpm : (ftest ι nA nB).HasPM T s
  · left
    have h := hTest ι T s _ hs hv hpm
    change T.Extends (fcur nA 0) (fcur nA T.len) (fcur nB 0) (fcur nB T.len) at h
    rwa [fcur_first, fcur_first, fcur_last nA hodd, fcur_last nB hodd] at h
  · right
    obtain ⟨ζA, ζB, hζ⟩ := hHall ι T s _ hs hv (test_balanced T nA nB hodd) hpm
    refine ⟨ζA, ζB, (frow T.α nA).cost ζA 0 T.len, (frow T.β nB).cost ζB 0 T.len,
      ?_, ?_, ?_, ?_, ?_⟩
    · have h := hPortion ι (frow T.α nA) ζA 0 T.α.length (isPortion _ _ hodd.pos)
      rwa [pref_first, pref_last _ _ hodd] at h
    · have h := hPortion ι (frow T.β nB) ζB 0 T.β.length (isPortion _ _ hBo.pos)
      rw [pref_first, pref_last _ _ hBo, hB] at h
      exact h
    · have h := hζ.z2
      rw [test_K T nA nB hodd, Nat.cast_le] at h
      change (frow T.α nA).rowCost ζA + (frow T.β nB).rowCost ζB + T.S6pay ∅ s ζA ζB ≤ _ at h
      rw [rowCost_eq, rowCost_eq, hB] at h
      exact h
    · exact first_of_sel T.α nA ζA hζ.z1A
    · refine first_of_sel T.β nB ζB fun g hg ↦ hζ.z1B g ?_
      rwa [← hB]

end S6Fst
end SignedPermutationSnarks
end GraphPuzzles
