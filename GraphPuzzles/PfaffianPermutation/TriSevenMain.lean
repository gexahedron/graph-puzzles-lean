module

public import GraphPuzzles.PfaffianPermutation.TriSevenBasic

@[expose] public section

/-!
# The case `m = 7` of Lemma 3.1

`Ctx` collects the hypotheses of `SevenStatement`. Every label has a type `i` (`exists_typ`): it
has the neighbours of `f i` on the cycle and stands next to `f i` on both rows. Labels of
nonadjacent types are not adjacent (`typ_agree`). Two consecutive labels of one type form a common
link (`no_succ`), so there is no outside label (`all_cycle`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriSeven

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation Basic

variable {n : ℕ}

/-- The hypotheses of the case `m = 7`. -/
structure Ctx (π : Equiv.Perm (Fin n)) (f : Fin 7 → Fin n) : Prop where
  odd : n % 2 = 1
  common : NoCommonAdjacency π
  tri : ¬ HasTriangleIn π Finset.univ
  five : ¬ ∃ d : ℕ → Fin n, IsAgreeCycle π 5 d
  reads : Reads π f rowB7
  adj : ∀ i j : Fin 7, Agree π (f i) (f j) ↔ (j = i + 4 ∨ i = j + 4)

/-- The position on `A`, read from `f 0`. -/
def pA (f : Fin 7 → Fin n) (x : Fin n) : ℕ := off (f 0) x

/-- The position on `B`, read from `f 0`. -/
def pB (π : Equiv.Perm (Fin n)) (f : Fin 7 → Fin n) (x : Fin n) : ℕ := off (π (f 0)) (π x)

/-- The rank on `A`. -/
def rA (f : Fin 7 → Fin n) (x : Fin n) : ℕ := rk (fun j ↦ pA f (f j)) (pA f x)

/-- The rank on `B`. -/
def rB (π : Equiv.Perm (Fin n)) (f : Fin 7 → Fin n) (x : Fin n) : ℕ :=
  rk (fun j ↦ pB π f (f (rowB7 j))) (pB π f x)

/-- The label `x` has the type `i`. -/
def Typ (π : Equiv.Perm (Fin n)) (f : Fin 7 → Fin n) (x : Fin n) (i : Fin 7) : Prop :=
  (∀ k, Agree π x (f k) ↔ (k = i + 4 ∨ i = k + 4)) ∧ Valid i (rA f x) (rB π f x)

theorem rowB7_plB : ∀ k, rowB7 (plB k) = k := by decide

theorem plB_rowB7 : ∀ k, plB (rowB7 k) = k := by decide

theorem fin1 : ∀ k : Fin 7, k + 4 + 4 = k + 1 := by decide
theorem fin2 : ∀ k : Fin 7, k + 1 + 4 = k + 5 := by decide
theorem fin3 : ∀ i : Fin 7, ¬ (i = i + 4 ∨ i = i + 4) := by decide
theorem fin4 : ∀ i : Fin 7, ¬ (i + 5 = i + 4 ∨ i = i + 5 + 4) := by decide
theorem fin5 : ∀ i k : Fin 7, (k = i + 1 ∨ i = k + 1) → ¬ (k = i + 4 ∨ i = k + 4) := by decide

namespace Ctx

variable {π : Equiv.Perm (Fin n)} {f : Fin 7 → Fin n}

theorem symm (h : Ctx π f) {x y : Fin n} (a : Agree π x y) : Agree π y x :=
  (agree_symm π h.odd x y).1 a

theorem no_tri (h : Ctx π f) {x y z : Fin n} (a : Agree π x y) (b : Agree π y z)
    (c : Agree π x z) : False :=
  h.tri ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, z, Finset.mem_univ _, a, b, c⟩

/-- There is no closed walk of length five. -/
theorem no_five (h : Ctx π f) {a b c d e : Fin n} (h1 : Agree π a b) (h2 : Agree π b c)
    (h3 : Agree π c d) (h4 : Agree π d e) (h5 : Agree π e a) : False := by
  have n1 : a ≠ c := fun q ↦ h.no_tri h3 h4 (h.symm (q ▸ h5))
  have n2 : b ≠ d := fun q ↦ h.no_tri h4 h5 (h.symm (q ▸ h1))
  have n3 : c ≠ e := fun q ↦ h.no_tri h5 h1 (h.symm (q ▸ h2))
  have n4 : d ≠ a := fun q ↦ h.no_tri h1 h2 (h.symm (q ▸ h3))
  have n5 : e ≠ b := fun q ↦ h.no_tri h2 h3 (h.symm (q ▸ h4))
  have m1 := h1.1
  have m2 := h2.1
  have m3 := h3.1
  have m4 := h4.1
  have m5 := h5.1
  refine h.five ⟨fun i ↦ match i with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e, ?_, ?_, h5⟩
  · intro i hi j hj hij
    interval_cases i <;> interval_cases j <;> simp_all
  · intro i hi
    have : i < 4 := by omega
    interval_cases i <;> assumption

theorem monoA (h : Ctx π f) : StrictMono fun j ↦ pA f (f j) := h.reads.1

theorem monoB (h : Ctx π f) : StrictMono fun j ↦ pB π f (f (rowB7 j)) := h.reads.2

theorem zeroA : pA f (f 0) = 0 := by simp [pA, off_eq]

theorem zeroB : pB π f (f (rowB7 0)) = 0 := by simp [pB, off_eq, rowB7]

theorem injA {x y : Fin n} (h : pA f x = pA f y) : x = y := off_inj h

theorem injB {x y : Fin n} (h : pB π f x = pB π f y) : x = y := π.injective (off_inj h)

theorem rA_self (h : Ctx π f) (k : Fin 7) : rA f (f k) = 2 * k.val :=
  rk_self h.monoA zeroA k

theorem rB_self (h : Ctx π f) (k : Fin 7) : rB π f (f k) = 2 * (plB k).val := by
  have e := rk_self h.monoB zeroB (plB k)
  simp only [rowB7_plB] at e
  exact e

theorem typ_self (h : Ctx π f) (i : Fin 7) : Typ π f (f i) i :=
  ⟨h.adj i, .inl ⟨h.rA_self i, h.rB_self i⟩⟩

theorem triple_rule (h : Ctx π f) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (cyc (pA f x) (pA f y) (pA f z) ↔ cyc (pB π f x) (pB π f y) (pB π f z)) ↔
      ((if Agree π x y then 1 else 0) + (if Agree π y z then 1 else 0) +
        (if Agree π x z then 1 else 0)) % 2 = 1 :=
  triple_cyc π h.odd _ _ hxy hyz hxz

/-- Three labels that are pairwise not adjacent stand in opposite cyclic orders. -/
theorem opposite (h : Ctx π f) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (a : ¬ Agree π x y) (b : ¬ Agree π y z) (c : ¬ Agree π x z) :
    ¬ (cyc (pA f x) (pA f y) (pA f z) ↔ cyc (pB π f x) (pB π f y) (pB π f z)) := by
  rw [h.triple_rule hxy hyz hxz]
  simp [a, b, c]

/-- An outside label has odd ranks. -/
theorem outA (h : Ctx π f) {x : Fin n} (hx : ∀ k, x ≠ f k) : ∃ p : Fin 7, rA f x = 2 * p + 1 := by
  obtain ⟨p, ⟨e, _⟩ | ⟨_, e⟩⟩ := rk_spec h.monoA zeroA (pA f x)
  · exact absurd (injA e) (hx p)
  · exact ⟨p, e⟩

theorem outB (h : Ctx π f) {x : Fin n} (hx : ∀ k, x ≠ f k) :
    ∃ p : Fin 7, rB π f x = 2 * p + 1 := by
  obtain ⟨p, ⟨e, _⟩ | ⟨_, e⟩⟩ := rk_spec h.monoB zeroB (pB π f x)
  · exact absurd (injB e) (hx _)
  · exact ⟨p, e⟩

theorem cycA {x y z : Fin n} (h1 : rA f x ≠ rA f y) (h2 : rA f y ≠ rA f z)
    (h3 : rA f x ≠ rA f z) :
    cyc (pA f x) (pA f y) (pA f z) ↔ cyc (rA f x) (rA f y) (rA f z) := cyc_rk _ h1 h2 h3

theorem cycB {x y z : Fin n} (h1 : rB π f x ≠ rB π f y) (h2 : rB π f y ≠ rB π f z)
    (h3 : rB π f x ≠ rB π f z) :
    cyc (pB π f x) (pB π f y) (pB π f z) ↔ cyc (rB π f x) (rB π f y) (rB π f z) :=
  cyc_rk _ h1 h2 h3

/-- Every label has a type. -/
theorem exists_typ (h : Ctx π f) (x : Fin n) : ∃ i, Typ π f x i := by
  by_cases hx : ∃ i, x = f i
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨i, h.typ_self i⟩
  have hx : ∀ k, x ≠ f k := fun k e ↦ hx ⟨k, e⟩
  obtain ⟨p, hp⟩ := h.outA hx
  obtain ⟨q, hq⟩ := h.outB hx
  have a4 : ∀ k : Fin 7, Agree π (f k) (f (k + 4)) := fun k ↦ (h.adj _ _).2 (.inl rfl)
  have := outside (fun k ↦ decide (Agree π x (f k))) ?_ ?_ p q ?_
  · obtain ⟨i, h1, h2⟩ := this
    refine ⟨i, fun k ↦ ?_, ?_⟩
    · rw [← h1 k, decide_eq_true_eq]
    · rw [hp, hq]
      exact h2
  · intro k
    simp only [decide_eq_true_eq]
    rintro ⟨a, b⟩
    exact h.no_tri a (a4 k) b
  · intro k
    simp only [decide_eq_true_eq]
    rintro ⟨a, b⟩
    have b1 := a4 (k + 4)
    have b2 := a4 (k + 1)
    rw [show k + 4 + 4 = k + 1 from fin1 k] at b1
    rw [show k + 1 + 4 = k + 5 from fin2 k] at b2
    exact h.no_five a (a4 k) b1 b2 (h.symm b)
  · intro j k hjk
    have inj : ∀ {j k : Fin 7}, j ≠ k → (plB j).val ≠ (plB k).val := fun {j k} ↦ by
      revert j k; decide
    have hjk' : j.val < k.val := hjk
    have hj := inj hjk.ne
    have hne : f j ≠ f k := fun e ↦ by
      have e1 := h.rA_self j
      rw [e, h.rA_self k] at e1
      omega
    have t := h.triple_rule (hx j) hne (hx k)
    rw [cycA (by rw [hp, h.rA_self]; omega) (by rw [h.rA_self, h.rA_self]; omega)
      (by rw [hp, h.rA_self]; omega), cycB (by rw [hq, h.rB_self]; omega)
      (by rw [h.rB_self, h.rB_self]; omega) (by rw [hq, h.rB_self]; omega), hp, hq,
      h.rA_self, h.rA_self, h.rB_self, h.rB_self] at t
    simp only [h.adj] at t
    simp only [decide_eq_true_eq]
    exact t

/-- Adjacent labels have adjacent types. -/
theorem typ_agree (h : Ctx π f) {x y : Fin n} {i j : Fin 7} (hx : Typ π f x i) (hy : Typ π f y j)
    (a : Agree π x y) : j = i + 4 ∨ i = j + 4 := by
  have key : ∀ i j : Fin 7, (j = i + 4 ∨ i = j + 4) ∨
      (∃ k : Fin 7, (k = i + 4 ∨ i = k + 4) ∧ (k = j + 4 ∨ j = k + 4)) ∨
      ∃ k l m : Fin 7, (k = i + 4 ∨ i = k + 4) ∧ (l = k + 4 ∨ k = l + 4) ∧
        (m = l + 4 ∨ l = m + 4) ∧ (m = j + 4 ∨ j = m + 4) := by decide
  rcases key i j with h1 | ⟨k, h1, h2⟩ | ⟨k, l, m, h1, h2, h3, h4⟩
  · exact h1
  · exact (h.no_tri a ((hy.1 k).2 h2) ((hx.1 k).2 h1)).elim
  · exact (h.no_five ((hx.1 k).2 h1) ((h.adj _ _).2 h2) ((h.adj _ _).2 h3)
      (h.symm ((hy.1 m).2 h4)) (h.symm a)).elim

theorem not_agree_same (h : Ctx π f) {x y : Fin n} {i : Fin 7} (hx : Typ π f x i)
    (hy : Typ π f y i) : ¬ Agree π x y := fun a ↦
  fin3 i (h.typ_agree hx hy a)

theorem rk_lt {g : Fin 7 → ℕ} (hg : StrictMono g) (h0 : g 0 = 0) (v : ℕ) : rk g v < 14 := by
  obtain ⟨k, ⟨_, e⟩ | ⟨_, e⟩⟩ := rk_spec hg h0 v <;> omega

theorem rB_lt (h : Ctx π f) (x : Fin n) : rB π f x < 14 := rk_lt h.monoB zeroB _

theorem ltA (x : Fin n) : pA f x < n := off_lt_n _ _

theorem ltB (x : Fin n) : pB π f x < n := off_lt_n _ _

/-- Two labels of the same type are not consecutive on `A`. -/
theorem no_succ (h : Ctx π f) {z z' : Fin n} {i : Fin 7} (hz : Typ π f z i) (hz' : Typ π f z' i)
    (hne : z ≠ z') (hs : Succ n (pA f z) (pA f z')) : False := by
  have neB : ∀ {x y : Fin n}, x ≠ y → pB π f x ≠ pB π f y := fun hxy e ↦ hxy (injB e)
  -- a label that is adjacent neither to `z` nor to `z'`
  have indep : ∀ y, y ≠ z → y ≠ z' → ¬ Agree π z y → ¬ Agree π z' y →
      cyc (pB π f z') (pB π f z) (pB π f y) := by
    intro y y1 y2 a b
    have o := h.opposite hne y2.symm y1.symm (h.not_agree_same hz hz') b a
    have c : cyc (pA f z) (pA f z') (pA f y) := by
      have e1 : pA f y ≠ pA f z := fun e ↦ y1 (injA e)
      have e2 : pA f y ≠ pA f z' := fun e ↦ y2 (injA e)
      have e3 : pA f z ≠ pA f z' := fun e ↦ hne (injA e)
      have := ltA (f := f) y
      unfold Succ at hs
      unfold cyc
      omega
    have o : ¬ cyc (pB π f z) (pB π f z') (pB π f y) := fun q ↦ o ⟨fun _ ↦ q, fun _ ↦ c⟩
    have e1 := neB y1
    have e2 := neB y2
    have e3 := neB hne
    unfold cyc at o ⊢
    omega
  have all : ∀ y, y ≠ z → y ≠ z' → cyc (pB π f z') (pB π f z) (pB π f y) := by
    intro y y1 y2
    obtain ⟨j, hy⟩ := h.exists_typ y
    by_cases hj : j = i + 4 ∨ i = j + 4
    · have far := fin4 i
      have vz := hz.2.b
      have vz' := hz'.2.b
      have r1 := ref_ne i ⟨_, h.rB_lt z⟩ vz
      have r2 := ref_ne i ⟨_, h.rB_lt z'⟩ vz'
      simp only [← h.rB_self] at r1 r2
      have w1 : f (i + 5) ≠ z := fun e ↦ r1 (by rw [e])
      have w2 : f (i + 5) ≠ z' := fun e ↦ r2 (by rw [e])
      have c := indep _ w1 w2 (fun a ↦ far ((hz.1 _).1 a)) (fun a ↦ far ((hz'.1 _).1 a))
      have lt : ∀ {x y : Fin n}, rB π f x ≠ rB π f y →
          (pB π f x < pB π f y ↔ rB π f x < rB π f y) := fun {x y} q ↦
        ⟨fun q' ↦ lt_of_le_of_ne (rk_mono _ q'.le) q, lt_of_rk⟩
      have conv : ∀ w : Fin n, rB π f w ≠ rB π f z → rB π f w ≠ rB π f z' →
          (cyc (pB π f z') (pB π f z) (pB π f w) ↔
            cycb (decide (pB π f z' < pB π f z)) (rB π f z') (rB π f z) (rB π f w)) := by
        intro w q1 q2
        unfold cyc cycb
        rw [lt q1.symm, lt q2, decide_eq_true_eq]
      rw [conv _ r1 r2, h.rB_self] at c
      obtain ⟨k1, k2, k3⟩ := arc i j hj ⟨_, h.rB_lt z⟩ vz ⟨_, h.rB_lt z'⟩ vz' ⟨_, h.rB_lt y⟩ hy.2.b
        (decide (pB π f z' < pB π f z)) (fun q ↦ decide_eq_true (lt_of_rk q))
        (fun q ↦ decide_eq_false (lt_of_rk q).asymm) c
      exact (conv y (fun e ↦ k2 (Fin.ext e)) (fun e ↦ k3 (Fin.ext e))).2 k1
    · exact indep y y1 y2 (fun a ↦ hj (h.typ_agree hz hy a)) (fun a ↦ hj (h.typ_agree hz' hy a))
  have hB : Succ n (pB π f z') (pB π f z) := by
    have l1 := ltB (π := π) (f := f) z
    have l2 := ltB (π := π) (f := f) z'
    have e3 := neB hne
    obtain ⟨w, hw⟩ : ∃ w, Succ n (pB π f z') (pB π f w) := by
      by_cases q : pB π f z' + 1 = n
      · obtain ⟨w, hw⟩ := off_surj (π (f 0)) (show 0 < n by omega)
        exact ⟨π.symm w, .inr ⟨q, by simp only [pB, Equiv.apply_symm_apply, hw]⟩⟩
      · obtain ⟨w, hw⟩ := off_surj (π (f 0)) (show pB π f z' + 1 < n by omega)
        exact ⟨π.symm w, .inl (by simp only [pB, Equiv.apply_symm_apply, hw])⟩
    by_cases hwz : w = z
    · exact hwz ▸ hw
    · exfalso
      have e4 := neB hwz
      have hwz' : w ≠ z' := by
        rintro rfl
        unfold Succ at hw
        omega
      have c := all w hwz hwz'
      unfold Succ at hw
      unfold cyc at c
      omega
  have e1 := rotate_of_succ hs
  have e2 := rotate_of_succ hB
  exact (h.common z).2 (by rw [e1, e2])

/-- There is no outside label. -/
theorem all_cycle (h : Ctx π f) (x : Fin n) : ∃ k, x = f k := by
  by_contra hx
  have hx : ∀ k, x ≠ f k := fun k e ↦ hx ⟨k, e⟩
  obtain ⟨i, tx⟩ := h.exists_typ x
  have tc := h.typ_self i
  have sA := h.rA_self i
  have sB := h.rB_self i
  have lx := ltA (f := f) x
  have lc := ltA (f := f) (f i)
  have hi := i.isLt
  -- the rows cannot order `f i`, `z`, `x` in the same way
  have fin : ∀ z k, Typ π f z k → z ≠ x → z ≠ f i → (k = i + 1 ∨ i = k + 1) →
      ¬ (cyc (pA f (f i)) (pA f z) (pA f x) ↔ cyc (pB π f (f i)) (pB π f z) (pB π f x)) := by
    intro z k tz h1 h2 hk
    have hk' : ¬ (k = i + 4 ∨ i = k + 4) := fin5 i k hk
    exact h.opposite h2.symm h1 (hx i).symm (fun a ↦ hk' (h.typ_agree tc tz a))
      (fun a ↦ hk' (h.typ_agree tz tx a).symm) (h.not_agree_same tc tx)
  have odd_rank : ∀ z, z ≠ f i → rA f z ≠ 2 * i.val := by
    intro z hz q
    obtain ⟨k, ⟨q1, q2⟩ | ⟨_, q2⟩⟩ := rk_spec h.monoA zeroA (pA f z)
    · have q3 : rA f z = 2 * k.val := q2
      have : k = i := Fin.ext (by omega)
      exact hz (injA (this ▸ q1))
    · have q3 : rA f z = 2 * k.val + 1 := q2
      omega
  have neA : ∀ {y z : Fin n}, y ≠ z → pA f y ≠ pA f z := fun hyz q ↦ hyz (injA q)
  rcases tx.2 with ⟨e, _⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
  · obtain ⟨p, hp⟩ := h.outA hx
    omega
  · have l1 : pA f (f i) < pA f x := lt_of_rk (g := fun j ↦ pA f (f j)) (by
      change rA f (f i) < rA f x
      omega)
    obtain ⟨z, hz⟩ := off_surj (f 0) (show pA f (f i) + 1 < n by omega)
    have hz : pA f z = pA f (f i) + 1 := hz
    have z1 : z ≠ f i := by rintro rfl; omega
    have m1 : rA f (f i) ≤ rA f z := rk_mono _ (show pA f (f i) ≤ pA f z by omega)
    have m2 : rA f z ≤ rA f x := rk_mono _ (show pA f z ≤ pA f x by omega)
    have m3 := odd_rank z z1
    have m4 : rA f z = 2 * i.val + 1 := by omega
    obtain ⟨k, tz⟩ := h.exists_typ z
    have v := tz.2
    rw [m4] at v
    rcases next_type i k ⟨_, h.rB_lt z⟩ v with rfl | ⟨hk, r1, r2, r3⟩
    · exact h.no_succ tc tz z1.symm (.inl hz.symm)
    · simp only at r1 r2 r3
      have z2 : z ≠ x := by rintro rfl; exact r2 e'
      have := neA z2
      refine fin z k tz z2 z1 (.inl hk) ⟨fun _ ↦ ?_, fun _ ↦ .inl ⟨by omega, by omega⟩⟩
      rw [cycB (by omega) (by omega) (by omega), sB, e']
      exact r3
  · obtain ⟨z, hz, hxz⟩ : ∃ z, Succ n (pA f z) (pA f (f i)) ∧ pA f x ≤ pA f z ∧
        (pA f z < pA f (f i) ∨ i.val = 0) := by
      by_cases i0 : i.val = 0
      · have : i = 0 := Fin.ext i0
        obtain ⟨z, hz⟩ := off_surj (f 0) (show n - 1 < n by omega)
        have hz : pA f z = n - 1 := hz
        have z0 : pA f (f i) = 0 := by rw [this]; exact zeroA
        exact ⟨z, .inr ⟨by omega, z0⟩, by omega, .inr i0⟩
      · have l1 : pA f x < pA f (f i) := lt_of_rk (g := fun j ↦ pA f (f j)) (by
          change rA f x < rA f (f i)
          omega)
        obtain ⟨z, hz⟩ := off_surj (f 0) (show pA f (f i) - 1 < n by omega)
        have hz : pA f z = pA f (f i) - 1 := hz
        exact ⟨z, .inl (by omega), by omega, .inl (by omega)⟩
    have x0 := neA (hx i)
    have z1 : z ≠ f i := by
      rintro rfl
      unfold Succ at hz
      omega
    have m1 : rA f x ≤ rA f z := rk_mono _ hxz.1
    have m2 : rA f z < 14 := rk_lt h.monoA zeroA _
    have m3 := odd_rank z z1
    have m4 : rA f z = (2 * i.val + 13) % 14 := by
      rcases hxz.2 with q | q
      · have : rA f z ≤ rA f (f i) := rk_mono _ q.le
        omega
      · omega
    obtain ⟨k, tz⟩ := h.exists_typ z
    have v := tz.2
    rw [m4] at v
    rcases prev_type i k ⟨_, h.rB_lt z⟩ v with rfl | ⟨hk, r1, r2, r3⟩
    · exact h.no_succ tz tc z1 hz
    · simp only at r1 r2 r3
      have z2 : z ≠ x := by rintro rfl; exact r2 e'
      have z3 := neA z2
      have c2 : cyc (pB π f x) (pB π f z) (pB π f (f i)) := by
        rw [cycB (by omega) (by omega) (by omega), sB, e']
        exact r3
      refine fin z k tz z2 z1 (.inr hk) ⟨fun c ↦ ?_, fun c ↦ ?_⟩
      · exfalso
        unfold cyc Succ at *
        omega
      · exfalso
        unfold cyc at *
        omega

/-- Two consecutive places of the cycle on `A` are consecutive slots. -/
theorem linkA (h : Ctx π f) {i j : Fin 7} (hij : j.val = i.val + 1) : Link (f i) (f j) := by
  have l : pA f (f i) < pA f (f j) := h.monoA (show i.val < j.val by omega)
  have := ltA (f := f) (f j)
  obtain ⟨z, hz⟩ := off_surj (f 0) (show pA f (f i) + 1 < n by omega)
  have hz : pA f z = pA f (f i) + 1 := hz
  obtain ⟨k, rfl⟩ := h.all_cycle z
  have l1 : i < k := h.monoA.lt_iff_lt.1 (show pA f (f i) < pA f (f k) by omega)
  have l2 : k ≤ j := h.monoA.le_iff_le.1 (show pA f (f k) ≤ pA f (f j) by omega)
  have l1 : i.val < k.val := l1
  have l2 : k.val ≤ j.val := l2
  obtain rfl : k = j := Fin.ext (by omega)
  exact .inl (rotate_of_succ (.inl hz.symm))

/-- Two consecutive places of the cycle on `B` are consecutive slots. -/
theorem linkB (h : Ctx π f) {i j : Fin 7} (hij : j.val = i.val + 1) :
    Link (π (f (rowB7 i))) (π (f (rowB7 j))) := by
  have l : pB π f (f (rowB7 i)) < pB π f (f (rowB7 j)) :=
    h.monoB (show i.val < j.val by omega)
  have := ltB (π := π) (f := f) (f (rowB7 j))
  obtain ⟨w, hw⟩ := off_surj (π (f 0)) (show pB π f (f (rowB7 i)) + 1 < n by omega)
  obtain ⟨k, hk⟩ := h.all_cycle (π.symm w)
  have hk : w = π (f (rowB7 (plB k))) := by rw [rowB7_plB, ← hk, Equiv.apply_symm_apply]
  rw [hk] at hw
  generalize plB k = k at hw
  have hz : pB π f (f (rowB7 k)) = pB π f (f (rowB7 i)) + 1 := hw
  have l1 : i < k := h.monoB.lt_iff_lt.1
    (show pB π f (f (rowB7 i)) < pB π f (f (rowB7 k)) by omega)
  have l2 : k ≤ j := h.monoB.le_iff_le.1
    (show pB π f (f (rowB7 k)) ≤ pB π f (f (rowB7 j)) by omega)
  have l1 : i.val < k.val := l1
  have l2 : k.val ≤ j.val := l2
  obtain rfl : k = j := Fin.ext (by omega)
  exact .inl (rotate_of_succ (.inl hz.symm))

theorem link_symm {a b : Fin n} (h : Link a b) : Link b a := Or.symm h

theorem altSquare (h : Ctx π f) : AltSquare π := by
  have inj : ∀ {i j : Fin 7}, i ≠ j → f i ≠ f j := fun {i j} hij e ↦ by
    have e1 := h.rA_self i
    rw [e, h.rA_self j] at e1
    exact hij (Fin.ext (by omega))
  exact ⟨f 0, f 1, f 3, f 2, inj (by decide), inj (by decide), inj (by decide), inj (by decide),
    inj (by decide), inj (by decide), h.linkA (i := 0) (j := 1) rfl,
    link_symm (h.linkA (i := 2) (j := 3) rfl), h.linkB (i := 4) (j := 5) rfl,
    link_symm (h.linkB (i := 0) (j := 1) rfl)⟩

end Ctx

/-- **Section 3, "The case `m = 7`".** -/
theorem sevenStatement : SevenStatement := fun _ _ hn hc ht h5 _ hr ha ↦
  Ctx.altSquare ⟨hn, hc, ht, h5, hr, ha⟩

end TriSeven
end PfaffianPermutation
end GraphPuzzles
