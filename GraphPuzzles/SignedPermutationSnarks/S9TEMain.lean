module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Lemma 9.10: a successful test at an edge of `C_A` gives a flow

The values `h_j(c_j)` on `C_A`, `2 + 2c` on the path of `C_B` through `E` and `3 - 2c` on the path
through `F`, where `c` runs over the bits of a perfect matching, satisfy the balance system of
Lemma 9.3. Together with Lemma 9.8 this gives the statement for all tests of `(G, σ)`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9TE

variable {ι : Type} [DecidableEq ι]

/-! ## Positions in a cyclic order cut at a label -/

theorem cons_labelsAfter {l : List ι} {r : ι} (hr : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hlt := List.idxOf_lt_length_iff.mpr hr
  rw [labelsAfter, List.rotate_eq_drop_append_take hlt.le, List.drop_eq_getElem_cons hlt]
  simp

theorem length_labelsAfter {l : List ι} {r : ι} (hr : r ∈ l) :
    (labelsAfter l r).length + 1 = l.length := by
  have := congrArg List.length (cons_labelsAfter hr)
  simpa using this

theorem labelsAfter_split {P S : List ι} {r : ι} (h : r ∉ P) :
    labelsAfter (P ++ r :: S) r = S ++ P := by
  have : (P ++ r :: S).idxOf r = P.length := by
    rw [List.idxOf_append_of_notMem h, List.idxOf_cons_self, Nat.add_zero]
  rw [labelsAfter, this, List.rotate_append_length_eq]
  rfl

/-- Reversing the row reverses the sequence of the labels after `r`. -/
theorem labelsAfter_reverse {l : List ι} (hl : l.Nodup) {r : ι} (hr : r ∈ l) :
    labelsAfter l.reverse r = (labelsAfter l r).reverse := by
  obtain ⟨P, S, rfl⟩ := List.append_of_mem hr
  have hP : r ∉ P := fun h ↦ (List.nodup_append.mp hl).2.2 r h r (by simp) rfl
  have hS : r ∉ S := (List.nodup_cons.mp (List.nodup_append.mp hl).2.1).1
  have e : (P ++ r :: S).reverse = S.reverse ++ r :: P.reverse := by simp
  rw [e, labelsAfter_split hP, labelsAfter_split (by simpa using hS), List.reverse_append]

/-- The position of `i` in the cyclic order `l`, counted from `r`. -/
def pos (l : List ι) (r i : ι) : ℕ := (r :: labelsAfter l r).idxOf i

theorem pos_self (l : List ι) (r : ι) : pos l r r = 0 := by simp [pos]

theorem pos_of_ne (l : List ι) {r i : ι} (h : i ≠ r) :
    pos l r i = (labelsAfter l r).idxOf i + 1 := by
  simp [pos, List.idxOf_cons_ne _ h.symm]

theorem mem_labelsAfter {l : List ι} {r i : ι} (hr : r ∈ l) (hi : i ∈ l) (h : i ≠ r) :
    i ∈ labelsAfter l r := by
  have : i ∈ r :: labelsAfter l r := by
    rw [cons_labelsAfter hr]; exact List.mem_rotate.mpr hi
  simpa [h] using this

/-- The position of the preceding label. -/
theorem pos_cycPrev {l : List ι} (hl : l.Nodup) {r i : ι} (hr : r ∈ l) (hi : i ∈ l) :
    pos l r (cycPrev l i) = (pos l r i + (l.length - 1)) % l.length := by
  have hk := List.idxOf_lt_length_iff.mpr hr
  have hx := List.idxOf_lt_length_iff.mpr hi
  have hm : (l.idxOf i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hc : cycPrev l i = l[(l.idxOf i + l.length - 1) % l.length] := by
    rw [cycPrev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hci : l.idxOf (cycPrev l i) = (l.idxOf i + l.length - 1) % l.length := by
    rw [hc]; exact hl.idxOf_getElem _ hm
  have hcm : cycPrev l i ∈ l := by rw [hc]; exact List.getElem_mem hm
  rw [pos, pos, cons_labelsAfter hr, idxOf_rotate hl hcm hk.le, idxOf_rotate hl hi hk.le, hci,
    Nat.add_sub_assoc hk.le, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem pos_cycPrev_self {l : List ι} (hl : l.Nodup) {r : ι} (hr : r ∈ l) :
    pos l r (cycPrev l r) = l.length - 1 := by
  have h := length_labelsAfter hr
  rw [pos_cycPrev hl hr hr, pos_self, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pos_cycPrev_of_ne {l : List ι} (hl : l.Nodup) {r i : ι} (hr : r ∈ l) (hi : i ∈ l)
    (h : i ≠ r) : pos l r (cycPrev l i) = pos l r i - 1 := by
  have h1 := length_labelsAfter hr
  have h2 := List.idxOf_lt_length_iff.mpr (mem_labelsAfter hr hi h)
  rw [pos_cycPrev hl hr hi, pos_of_ne l h,
    show (labelsAfter l r).idxOf i + 1 + (l.length - 1) =
      (labelsAfter l r).idxOf i + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The first label after `r` is the next label. -/
theorem labelsAfter_eq_cons {l : List ι} {r : ι} (hr : r ∈ l) (h2 : 2 ≤ l.length) :
    labelsAfter l r = cycNext l r :: (labelsAfter l r).tail := by
  have hlen := length_labelsAfter hr
  have h1 : (r :: labelsAfter l r)[1]? = l[(1 + l.idxOf r) % l.length]? := by
    rw [cons_labelsAfter hr, List.getElem?_rotate (by omega)]
  rw [cycNext, List.getD_eq_getElem?_getD, Nat.add_comm (l.idxOf r) 1, ← h1]
  cases hL : labelsAfter l r with
  | nil => simp [hL] at hlen; omega
  | cons a L => simp

/-! ## The values -/

/-- The contribution `2 + 2c` on the side of `E`. -/
def gE (c : Bool) : ZMod 5 := if c then 4 else 2

/-- The contribution `3 - 2c` on the side of `F`. -/
def gF (c : Bool) : ZMod 5 := if c then 1 else 3

theorem gE_ne (c : Bool) : gE c ≠ 0 := by revert c; decide

theorem gF_ne (c : Bool) : gF c ≠ 0 := by revert c; decide

theorem hh_ne (j : ℕ) (c : Bool) : hh j c ≠ 0 := by
  rcases neg_one_pow_eq_or (ZMod 5) j with h | h <;> rw [hh, h] <;> revert c <;> decide

theorem hh_step_ne (j : ℕ) {c c' : Bool} (h : ¬ (c = true ∧ c' = true)) :
    hh (j + 1) c' ≠ hh j c := by
  rw [hh, hh, pow_succ]
  rcases neg_one_pow_eq_or (ZMod 5) j with e | e <;> rw [e] <;> revert c c' <;> decide

/-- The balance equation at a label of `E`. -/
theorem stepE (k : ℕ) {c c' g g' R : Bool} (h : ¬ (c = true ∧ c' = true))
    (hg : ¬ (g = true ∧ g' = true))
    (ht : ((c != c') != (g != g')) = decide (Odd (k + R.toNat + 0))) :
    gE g' + gE g = (if R then 1 else -1) * (hh (k + 1) c' - hh k c) := by
  rw [hh, hh, pow_succ]
  rcases Nat.even_or_odd k with hj | hj
  · have hd : decide (Odd (k + R.toNat + 0)) = R := by
      cases R <;> simp [hj, parity_simps]
    rw [hd] at ht
    rw [hj.neg_one_pow]
    clear hd hj
    revert c c' g g' R; decide
  · have hd : decide (Odd (k + R.toNat + 0)) = !R := by
      cases R <;> simp [hj, parity_simps]
    rw [hd] at ht
    rw [hj.neg_one_pow]
    clear hd hj
    revert c c' g g' R; decide

/-- The balance equation at a label of `F`; `F` is passed from its last to its first label. -/
theorem stepF (k : ℕ) {c c' g g' R : Bool} (h : ¬ (c = true ∧ c' = true))
    (hg : ¬ (g = true ∧ g' = true))
    (ht : ((c != c') != (g != g')) = decide (Odd (k + R.toNat + 1))) :
    gF g + gF g' = (if R then 1 else -1) * (hh (k + 1) c' - hh k c) := by
  rw [hh, hh, pow_succ]
  rcases Nat.even_or_odd k with hj | hj
  · have hd : decide (Odd (k + R.toNat + 1)) = !R := by
      cases R <;> simp [hj, parity_simps]
    rw [hd] at ht
    rw [hj.neg_one_pow]
    clear hd hj
    revert c c' g g' R; decide
  · have hd : decide (Odd (k + R.toNat + 1)) = R := by
      cases R <;> simp [Nat.not_even_iff_odd.mpr hj, parity_simps]
    rw [hd] at ht
    rw [hj.neg_one_pow]
    clear hd hj
    revert c c' g g' R; decide

/-- The values on `C_A` by position from `x`. -/
def phi (c : ℕ → Bool) : ℕ → ZMod 5
  | 0 => if c 0 then 4 else 1
  | p + 1 => hh (p + 1) (c p)

/-- The values on `C_B` by position from `x`, where `ℓ`, `m` are the lengths of `E`, `F`. -/
def psi (ℓ m : ℕ) (cE cF : ℕ → Bool) (q : ℕ) : ZMod 5 :=
  if q ≤ ℓ then gE (cE q) else gF (cF (ℓ + 1 + m - q))

theorem phi_ne (c : ℕ → Bool) (p : ℕ) : phi c p ≠ 0 := by
  cases p with
  | zero => rw [phi]; cases c 0 <;> decide
  | succ p => exact hh_ne _ _

theorem psi_ne (ℓ m : ℕ) (cE cF : ℕ → Bool) (q : ℕ) : psi ℓ m cE cF q ≠ 0 := by
  rw [psi]; split_ifs
  · exact gE_ne _
  · exact gF_ne _

theorem psi_E {ℓ q : ℕ} (m : ℕ) (cE cF : ℕ → Bool) (h : q ≤ ℓ) :
    psi ℓ m cE cF q = gE (cE q) := by simp only [psi, h, ↓reduceIte]

theorem psi_F {ℓ q s m : ℕ} (cE cF : ℕ → Bool) (h : q + s = ℓ + 1 + m) (h' : s ≤ m) :
    psi ℓ m cE cF q = gF (cF s) := by
  have h1 : ¬ q ≤ ℓ := by omega
  have h2 : ℓ + 1 + m - q = s := by omega
  simp only [psi, h1, h2, ↓reduceIte]

/-! ## Lemma 9.10 -/

/-- In one of its two directions the row of `C_B`, read from `x`, is `x, E, y, F` reversed. -/
theorem exists_dir (hArc : S9ArcStatement) (T : Strip ι) {x y : ι} (hodd : Odd T.len)
    (hx : x ∈ T.α) (hy : y ∈ T.α) (hxy : x ≠ y) (hadj : ¬ T.BAdj x y) :
    ∃ d', labelsAfter (dirRow d' T.β) x = T.arcE x y ++ y :: (T.arcF x y).reverse := by
  have hn : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  obtain ⟨-, -, h | h, -⟩ := hArc ι T x y hodd hx hy hxy hadj
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    change labelsAfter T.β.reverse x = _
    rw [labelsAfter_reverse hn (T.perm.mem_iff.mp hx), h]
    simp

/-- **Lemma 9.10.** -/
theorem s9TestEStatement (hBal : S9BalanceStatement) (hBits : S9MatchBitsStatement)
    (hGood : S9TestGoodStatement) (hArc : S9ArcStatement) : S9TestEStatement := by
  intro ι _ T x hodd h5 hx hadj ⟨hnc, f, hf⟩
  have hG := ((hGood ι T hodd h5).2 x hx hadj).1
  obtain ⟨hA, hE, hF, htE, htF, hz⟩ := hBits ι (T.testE x) f hG.toValid hnc hf
  have hlA := length_labelsAfter hx
  have hAy := labelsAfter_eq_cons hx (by change 2 ≤ T.len; omega)
  have hnA : (x :: labelsAfter T.α x).Nodup := by
    rw [cons_labelsAfter hx]; exact List.nodup_rotate.mpr T.nodup
  have hmA : ∀ i, i ∈ x :: labelsAfter T.α x ↔ i ∈ T.α := by
    intro i; rw [cons_labelsAfter hx]; exact List.mem_rotate
  have hEne := hG.E_ne
  have hFne := (hG.F_ne rfl).1
  -- names for the pieces of the test
  have eA : (T.testE x).A = (labelsAfter T.α x).tail := rfl
  have eE : (T.testE x).E = T.arcE x (cycNext T.α x) := rfl
  have eF : (T.testE x).F = T.arcF x (cycNext T.α x) := rfl
  have et : ∀ i, (T.testE x).t i = decide (Odd ((T.testE x).A.idxOf i + 1 + (T.bitR i).toNat +
    if i ∈ (T.testE x).F then 1 else 0)) := fun _ ↦ rfl
  have c0 : (T.testE x).bitE f 0 = T.bitR x := by
    simp [TestGraph.bitE, TestGraph.pathBit, Strip.testE]
  have c1 : (T.testE x).bitE f (T.testE x).E.length = T.bitR (cycNext T.α x) := by
    have := List.length_pos_iff.mpr hEne
    have h0 : (T.testE x).E.length ≠ 0 := by omega
    simp only [TestGraph.bitE, TestGraph.pathBit, h0, ↓reduceIte]
    rfl
  have g0 : (T.testE x).bitF f 0 = !T.bitR x := by
    simp [TestGraph.bitF, TestGraph.pathBit, Strip.testE]
  have g1 : (T.testE x).bitF f (T.testE x).F.length = !T.bitR (cycNext T.α x) := by
    have := List.length_pos_iff.mpr hFne
    have h0 : (T.testE x).F.length ≠ 0 := by omega
    simp only [TestGraph.bitF, TestGraph.pathBit, h0, ↓reduceIte]
    rfl
  replace hz := hz rfl
  have hnEF : ((T.testE x).E ++ (T.testE x).F).Nodup := hG.perm.nodup_iff.mpr hG.nodup
  have hmEF : ∀ i, i ∈ (T.testE x).A → i ∈ (T.testE x).E ∨ i ∈ (T.testE x).F := by
    intro i hi; exact List.mem_append.mp (hG.perm.mem_iff.mpr hi)
  have hEA : ∀ i, i ∈ (T.testE x).E → i ∈ (T.testE x).A := fun i hi ↦
    hG.perm.mem_iff.mp (List.mem_append_left _ hi)
  rw [← eA] at hAy
  generalize hy : cycNext T.α x = y at *
  have hxy : x ≠ y := by
    rintro rfl; rw [hAy] at hnA; simp at hnA
  have hyα : y ∈ T.α := (hmA y).mp (by rw [hAy]; simp)
  have hyA : y ∉ (T.testE x).A := by
    rw [hAy] at hnA; exact (List.nodup_cons.mp (List.nodup_cons.mp hnA).2).1
  obtain ⟨d', hd'⟩ := exists_dir hArc T hodd hx hyα hxy hadj
  rw [← eE, ← eF] at hd'
  generalize (T.testE x).bitA f = cA at *
  generalize (T.testE x).bitE f = cE at *
  generalize (T.testE x).bitF f = cF at *
  generalize (T.testE x).t = t at *
  generalize (T.testE x).A = A at *
  generalize (T.testE x).E = E at *
  generalize (T.testE x).F = F at *
  refine (hBal ι T true d' hodd (by omega)).mpr ?_
  change ∃ φ ψ, IsBalance T.α (dirRow d' T.β) T.bitR φ ψ
  have hBn : (dirRow d' T.β).Nodup := by
    have : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
    cases d'
    · exact List.nodup_reverse.mpr this
    · exact this
  have hBm : ∀ i, i ∈ dirRow d' T.β ↔ i ∈ T.α := by
    intro i; rw [T.perm.mem_iff]; cases d' <;> simp [dirRow]
  have hxB := (hBm x).mpr hx
  have hlB := length_labelsAfter hxB
  have hlBA : (dirRow d' T.β).length = T.α.length := by
    rw [T.perm.length_eq]; cases d' <;> simp [dirRow]
  have hn : T.α.length = T.len := rfl
  rw [hAy, List.length_cons] at hlA
  have hlEF : E.length + F.length + 2 = T.α.length := by
    rw [← hlBA, ← hlB, hd']; simp; omega
  have hAe : Even (A.length + 1) := by
    rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  refine ⟨fun i ↦ phi cA (pos T.α x i),
    fun i ↦ psi E.length F.length cE cF (pos (dirRow d' T.β) x i), fun i hi ↦
      ⟨phi_ne _ _, psi_ne _ _ _ _ _, ?_⟩⟩
  have hiB := (hBm i).mpr hi
  beta_reduce
  by_cases h : i = x
  · -- the label `x`
    subst h
    rw [pos_self, pos_self, pos_cycPrev_self T.nodup hx, pos_cycPrev_self hBn hxB,
      show T.α.length - 1 = A.length + 1 by omega, psi_E _ _ _ (Nat.zero_le _),
      psi_F (s := 0) _ _ (by omega) (Nat.zero_le _), c0, g0, phi, phi, hh, hAe.neg_one_pow]
    generalize cA 0 = a at *
    generalize cA A.length = b at *
    generalize T.bitR i = R at *
    clear * - hz
    revert a b R; decide
  · rw [pos_cycPrev_of_ne T.nodup hx hi h, pos_cycPrev_of_ne hBn hxB hiB h, pos_of_ne _ h,
      pos_of_ne _ h, Nat.add_sub_cancel, Nat.add_sub_cancel, hAy, hd']
    by_cases h' : i = y
    · -- the label `y`
      subst h'
      have hyE : i ∉ E := fun hh ↦ hyA (hEA i hh)
      rw [List.idxOf_cons_self, List.idxOf_append_of_notMem hyE, List.idxOf_cons_self,
        psi_E (ℓ := E.length) (q := E.length + 0) _ _ _ le_rfl,
        psi_F (s := F.length) _ _ (by omega) le_rfl,
        show cE (E.length + 0) = _ from c1, g1, phi, phi, hh]
      generalize cA 0 = a at *
      generalize T.bitR i = R at *
      clear * -
      revert a R; decide
    · have hiA : i ∈ A := by
        have := (hmA i).mpr hi
        rw [hAy] at this
        simpa [h, h'] using this
      have h1 := hA _ (List.idxOf_lt_length_iff.mpr hiA)
      rw [List.idxOf_cons_ne _ (Ne.symm h')]
      refine ⟨hh_step_ne _ h1, ?_⟩
      rcases hmEF i hiA with hiE | hiF
      · have hiF : i ∉ F := fun hh ↦ (List.nodup_append.mp hnEF).2.2 i hiE i hh rfl
        have hlt := List.idxOf_lt_length_iff.mpr hiE
        have ht := htE i hiE
        rw [et] at ht
        simp only [hiF, ↓reduceIte] at ht
        rw [List.idxOf_append_of_mem hiE, psi_E _ _ _ hlt, psi_E _ _ _ hlt.le]
        exact stepE _ h1 (hE _ hlt) ht
      · have hiE : i ∉ E := fun hh ↦ (List.nodup_append.mp hnEF).2.2 i hh i hiF rfl
        have hlt := List.idxOf_lt_length_iff.mpr hiF
        have ht := htF i hiF
        rw [et] at ht
        simp only [hiF, ↓reduceIte] at ht
        have hr : F.reverse.idxOf i + F.idxOf i + 1 = F.length := by
          have hFn := (List.nodup_append.mp hnEF).2.1
          have hj : F.length - 1 - F.idxOf i < F.reverse.length := by
            rw [List.length_reverse]; omega
          have e : F.reverse[F.length - 1 - F.idxOf i] = i := by
            rw [List.getElem_reverse]
            have : F.length - 1 - (F.length - 1 - F.idxOf i) = F.idxOf i := by omega
            simp only [this, List.getElem_idxOf]
          have := (List.nodup_reverse.mpr hFn).idxOf_getElem _ hj
          rw [e] at this
          omega
        rw [List.idxOf_append_of_notMem hiE, List.idxOf_cons_ne _ (Ne.symm h'),
          psi_F (s := F.idxOf i) _ _ (by omega) hlt.le,
          psi_F (s := F.idxOf i + 1) _ _ (by omega) hlt]
        exact stepF _ h1 (hF _ hlt) ht

/-! ## All tests -/

theorem aAdj_cycNext (T : Strip ι) {x : ι} (hx : x ∈ T.α) (h2 : 2 ≤ T.len) :
    T.AAdj x (cycNext T.α x) := by
  have hm : (T.α.idxOf x + 1) % T.α.length < T.α.length := Nat.mod_lt _ (by
    change 0 < T.len; omega)
  have hc : cycNext T.α x = T.α[(T.α.idxOf x + 1) % T.α.length] := by
    rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hnA : (x :: labelsAfter T.α x).Nodup := by
    rw [cons_labelsAfter hx]; exact List.nodup_rotate.mpr T.nodup
  refine ⟨hx, by rw [hc]; exact List.getElem_mem hm, ?_, Or.inl ?_⟩
  · intro e
    rw [labelsAfter_eq_cons hx h2, ← e] at hnA
    simp at hnA
  · rw [hc, T.nodup.idxOf_getElem _ hm]

/-- **Lemmas 9.8 and 9.10** for the tests of `(G, σ)`. -/
theorem s9TestFlowStatement (hBal : S9BalanceStatement) (hBits : S9MatchBitsStatement)
    (hGood : S9TestGoodStatement) (hArc : S9ArcStatement) (hR : S9TestRStatement)
    (hNo : S9NoIntervalStatement) : S9TestFlowStatement := by
  intro ι _ T Θ h1 h3 h4 hT hs
  rcases hT with ⟨d, r, ⟨hr, hb, -⟩, rfl⟩ | ⟨x, hx, hD, rfl⟩
  · exact hR ι T d r h1.odd h1.five hr hb hs
  · refine s9TestEStatement hBal hBits hGood hArc ι T x h1.odd h1.five hx (fun hB ↦ ?_) hs
    exact (hNo ι T h1 h3 h4 hD).2 x _ ⟨aAdj_cycNext T hx (by have := h1.five; omega), hB⟩

end S9TE
end SignedPermutationSnarks
end GraphPuzzles
