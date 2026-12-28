module

public import GraphPuzzles.BergeFulkersonPermutation.BinSystem

@[expose] public section

/-!
# Binary words on four groups: the kernel, and `Bin4Statement`

The kernel of the homogeneous system is trivial iff `fval J`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Bin

/-- The homogeneous system. -/
def Ker (J : Equiv.Perm T) (t : T → F) : Prop :=
  (∀ x, t (J x) = t x) ∧ (∀ i, t (0, i) = t (0, 3)) ∧ (∀ i, t (2, i) = t (2, 3)) ∧
    ∑ i, t (1, i) = 0 ∧ t (3, 3) = 0

theorem ker_iff (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (t : T → F) :
    L J hJ t = 0 ↔ Ker J t := by
  have hA : ∀ g : Fin 4, (fun i : Fin 3 => t (g, i.castSucc) + t (g, 3)) = 0 ↔
      ∀ i, t (g, i) = t (g, 3) := by
    intro g
    constructor
    · intro h i
      by_cases hi : i.val < 3
      · exact eq_of_add (congrFun h ⟨i.val, hi⟩)
      · have : i = 3 := Fin.ext (by have := i.isLt; change i.val = 3; omega)
        rw [this]
    · intro h
      funext i
      change t (g, i.castSucc) + t (g, 3) = 0
      rw [h, add_self]
  have hP : pairSum J hJ t = 0 ↔ ∀ x, t (J x) = t x := by
    rw [← LinearMap.mem_ker, pairSum_ker]; rfl
  unfold Ker
  rw [← hP, ← hA 0, ← hA 2]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2.1) h,
      congrArg (fun z => z.2.2.2.1) h, congrArg (fun z => z.2.2.2.2) h⟩
  · rintro ⟨h5, h1, h2, h3, h4⟩
    exact Prod.ext h5 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))

theorem inj_iff (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) :
    Function.Injective (L J hJ) ↔ ∀ t, Ker J t → t = 0 := by
  rw [injective_iff_map_eq_zero]
  simp only [ker_iff]

/-! ### A pair inside a group -/

/-- The indicator of a pair. -/
def ind (J : Equiv.Perm T) (y : T) : T → F := fun x => if x = y ∨ x = J y then 1 else 0

theorem ind_inv (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (y x : T) :
    ind J y (J x) = ind J y x := by
  have : (J x = y ∨ J x = J y) ↔ (x = y ∨ x = J y) := by
    rw [J.injective.eq_iff, or_comm]
    refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, hJ]
    · rw [h, hJ]
  unfold ind
  simp only [this]

theorem ind_zero (J : Equiv.Perm T) (y x : T) (h1 : x.1 ≠ y.1) (h2 : x.1 ≠ (J y).1) :
    ind J y x = 0 := by
  unfold ind
  have : ¬ (x = y ∨ x = J y) := by
    rintro (h | h)
    · exact h1 (congrArg Prod.fst h)
    · exact h2 (congrArg Prod.fst h)
  simp only [this, ↓reduceIte]

theorem ind_self (J : Equiv.Perm T) (y : T) : ind J y y = 1 := by simp [ind]

/-- The sum of the indicator of a pair inside the group `g` over that group. -/
theorem ind_sum (J : Equiv.Perm T) (hf : ∀ x, J x ≠ x) (y : T) (h : (J y).1 = y.1) :
    ∑ i, ind J y (y.1, i) = 0 := by
  have hne : (J y).2 ≠ y.2 := fun h2 => hf y (Prod.ext h h2)
  have : ∀ i, ind J y (y.1, i) = (if i = y.2 then 1 else 0) + (if i = (J y).2 then (1 : F) else 0) := by
    intro i
    have h1 : ((y.1, i) = y) ↔ i = y.2 := by rw [Prod.ext_iff]; simp
    have h2 : ((y.1, i) = J y) ↔ i = (J y).2 := by rw [Prod.ext_iff]; simp [h]
    simp only [ind, h1, h2]
    by_cases a : i = y.2
    · have b : i ≠ (J y).2 := fun b => hne (b.symm.trans a)
      simp [a, hne.symm]
    · simp [a]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact add_self 1

/-- A pair inside `A` or `C` prevents surjectivity. -/
theorem not_surj_of_loop (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hf : ∀ x, J x ≠ x)
    (y : T) (h : (J y).1 = y.1) (hy : y.1 = 0 ∨ y.1 = 2) :
    ¬ Function.Surjective (L J hJ) := by
  intro hs
  have hne : (J y).2 ≠ y.2 := fun h2 => hf y (Prod.ext h h2)
  let q : Fin 4 → F := fun i => if i = y.2 then 1 else 0
  obtain ⟨t, ht⟩ := hs (0, fun i => q i.castSucc + q 3, fun i => q i.castSucc + q 3, 0, 0)
  have h5 : pairSum J hJ t = 0 := congrArg Prod.fst ht
  have hinv : t (J y) = t y := by
    rw [← LinearMap.mem_ker, pairSum_ker] at h5; exact h5 y
  have hg : ∀ i : Fin 3, t (y.1, i.castSucc) + t (y.1, 3) = q i.castSucc + q 3 := by
    intro i
    rcases hy with hy | hy
    · rw [hy]; exact congrFun (congrArg (fun z => z.2.1) ht) i
    · rw [hy]; exact congrFun (congrArg (fun z => z.2.2.1) ht) i
  have hall : ∀ i : Fin 4, t (y.1, i) + t (y.1, 3) = q i + q 3 := by
    intro i
    by_cases hi : i.val < 3
    · exact hg ⟨i.val, hi⟩
    · have : i = 3 := Fin.ext (by have := i.isLt; change i.val = 3; omega)
      rw [this, add_self, add_self]
  have h1 := hall y.2
  have h2 := hall (J y).2
  have e2 : (y.1, (J y).2) = J y := Prod.ext h.symm rfl
  rw [e2, hinv] at h2
  have e1 : t (y.1, y.2) = t y := rfl
  rw [e1, h2] at h1
  have h3 := add_right_cancel h1
  simp [q, hne] at h3

theorem not_inj_of_loop (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hf : ∀ x, J x ≠ x)
    (y : T) (h : (J y).1 = y.1) : ¬ Function.Injective (L J hJ) := by
  have hg : (y.1 = 0 ∨ y.1 = 2) ∨ y.1 = 1 ∨ y.1 = 3 := by
    generalize y.1 = g; revert g; decide
  rcases hg with hg | hg | hg
  · rw [inj_iff_surj J hJ hf]
    exact not_surj_of_loop J hJ hf y h hg
  · rw [inj_iff]
    intro hk
    have hz : ∀ g i, g ≠ 1 → ind J y (g, i) = 0 := fun g i hn =>
      ind_zero J y _ (by rw [hg]; exact hn) (by rw [h, hg]; exact hn)
    have := hk (ind J y) ⟨ind_inv J hJ y, fun i => by rw [hz _ _ (by decide), hz _ _ (by decide)],
      fun i => by rw [hz _ _ (by decide), hz _ _ (by decide)],
      by have := ind_sum J hf y h; rwa [hg] at this, hz _ _ (by decide)⟩
    have := congrFun this y
    rw [ind_self] at this
    exact one_ne_zero this
  · rw [inj_iff]
    intro hk
    have hz : ∀ g i, g ≠ 3 → ind J y (g, i) = 0 := fun g i hn =>
      ind_zero J y _ (by rw [hg]; exact hn) (by rw [h, hg]; exact hn)
    by_cases h33 : ind J y (3, 3) = 0
    · have := hk (ind J y) ⟨ind_inv J hJ y,
        fun i => by rw [hz _ _ (by decide), hz _ _ (by decide)],
        fun i => by rw [hz _ _ (by decide), hz _ _ (by decide)],
        Finset.sum_eq_zero fun i _ => hz _ _ (by decide), h33⟩
      have := congrFun this y
      rw [ind_self] at this
      exact one_ne_zero this
    · have h1 : ind J y (3, 3) = 1 := by
        generalize ind J y (3, 3) = z at h33; revert z; decide
      have := hk (fun x => 1 + ind J y x) ⟨fun x => by simp only [ind_inv J hJ y],
        fun i => by simp only [hz 0 _ (by decide)],
        fun i => by simp only [hz 2 _ (by decide)],
        by simp only [hz 1 _ (by decide)]; decide, by simp only [h1]; decide⟩
      have := congrFun this (0, 0)
      simp only [hz 0 _ (by decide)] at this
      revert this; decide

/-! ### The multiplicities -/

/-- The multiplicity as a cardinality of a finite set. -/
def m (J : Equiv.Perm T) (g h : Fin 4) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => (J (g, i)).1 = h).card

theorem gmult_eq (J : Equiv.Perm T) (g h : Fin 4) : gmult J g h = m J g h := by
  unfold gmult m
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem m_symm (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (g h : Fin 4) : m J g h = m J h g := by
  have key : ∀ g h : Fin 4, ∀ i, (J (g, i)).1 = h → J (h, (J (g, i)).2) = (g, i) := by
    intro g h i hi
    have : (h, (J (g, i)).2) = J (g, i) := Prod.ext hi.symm rfl
    rw [this, hJ]
  unfold m
  refine Finset.card_nbij' (fun i => (J (g, i)).2) (fun i => (J (h, i)).2) ?_ ?_ ?_ ?_
  · intro i hi
    have hi := (Finset.mem_filter.1 hi).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [key g h i hi]
  · intro i hi
    have hi := (Finset.mem_filter.1 hi).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [key h g i hi]
  · intro i hi
    have hi := (Finset.mem_filter.1 hi).2
    simp only [key g h i hi]
  · intro i hi
    have hi := (Finset.mem_filter.1 hi).2
    simp only [key h g i hi]

theorem m_sum (J : Equiv.Perm T) (g : Fin 4) : m J g 0 + m J g 1 + m J g 2 + m J g 3 = 4 := by
  have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 4)))
    (t := (Finset.univ : Finset (Fin 4))) (f := fun i => (J (g, i)).1)
    (fun _ _ => Finset.mem_univ _)
  rw [Fin.sum_univ_four, Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem m_self (J : Equiv.Perm T) (hl : ∀ x, (J x).1 ≠ x.1) (g : Fin 4) : m J g g = 0 := by
  unfold m
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ => hl (g, i)

theorem m_zero {J : Equiv.Perm T} {g h : Fin 4} (hm : m J g h = 0) (i : Fin 4) :
    (J (g, i)).1 ≠ h := by
  unfold m at hm
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
  exact hm (Finset.mem_univ i)

theorem m_pos {J : Equiv.Perm T} {g h : Fin 4} (hm : 0 < m J g h) : ∃ i, (J (g, i)).1 = h := by
  unfold m at hm
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hm
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

/-- The sum over the group `g` of a word whose value depends only on the group of the partner. -/
theorem sum_groups (J : Equiv.Perm T) (g : Fin 4) (c : Fin 4 → F) :
    ∑ i, c (J (g, i)).1 = m J g 0 * c 0 + m J g 1 * c 1 + m J g 2 * c 2 + m J g 3 * c 3 := by
  have h : ∀ i, c (J (g, i)).1 = ∑ h, if (J (g, i)).1 = h then c h else 0 := by
    intro i; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [h]
  rw [Finset.sum_comm, Fin.sum_univ_four]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, m]

/-! ### No pair inside a group -/

theorem cast_odd {n : ℕ} (h : n % 2 = 1) : (n : F) = 1 := by
  have := (ZMod.natCast_eq_natCast_iff' n 1 2).2 (by omega)
  simpa using this

theorem cast_even {n : ℕ} (h : n % 2 = 0) : (n : F) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]; omega

/-- The kernel is trivial when `f(J) = 1`. -/
theorem ker_trivial (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hv : fval J) (t : T → F)
    (ht : Ker J t) : t = 0 := by
  obtain ⟨hl, hv⟩ := hv
  rw [gmult_eq, gmult_eq] at hv
  obtain ⟨hinv, hA, hC, hB, hD⟩ := ht
  have s0 := m_sum J 0
  have s1 := m_sum J 1
  have s2 := m_sum J 2
  have s3 := m_sum J 3
  have l0 := m_self J hl 0
  have l1 := m_self J hl 1
  have l2 := m_self J hl 2
  have l3 := m_self J hl 3
  have e01 := m_symm J hJ 0 1
  have e02 := m_symm J hJ 0 2
  have e03 := m_symm J hJ 0 3
  have e12 := m_symm J hJ 1 2
  have e13 := m_symm J hJ 1 3
  have e23 := m_symm J hJ 2 3
  have hA' : ∀ x : T, x.1 = 0 → t x = t (0, 3) := by
    rintro ⟨g, i⟩ rfl; exact hA i
  have hC' : ∀ x : T, x.1 = 2 → t x = t (2, 3) := by
    rintro ⟨g, i⟩ rfl; exact hC i
  -- the values at `A` and at `C` agree
  have hac : t (0, 3) = t (2, 3) := by
    rcases hv with hb | ⟨hb, ha⟩
    · obtain ⟨i, hi⟩ := m_pos (J := J) (g := 0) (h := 2) (by omega)
      rw [← hA i, ← hinv, hC' _ hi]
    · have hsum : ∀ i, t (1, i) = (fun g : Fin 4 => if g = 0 then t (0, 3) else t (2, 3))
          (J (1, i)).1 := by
        intro i
        have h1 : (J (1, i)).1 ≠ 1 := hl (1, i)
        have h3 := m_zero (J := J) (g := 1) (h := 3) (by omega) i
        by_cases h0 : (J (1, i)).1 = 0
        · simp only [h0, ↓reduceIte]
          rw [← hinv, hA' _ h0]
        · simp only [h0, ↓reduceIte]
          rw [← hinv]
          refine hC' _ ?_
          revert h0 h1 h3
          generalize (J (1, i)).1 = g
          revert g; decide
      have hs := (Finset.sum_congr rfl fun i _ => hsum i).trans (sum_groups J 1
        (fun g : Fin 4 => if g = 0 then t (0, 3) else t (2, 3)))
      rw [hs, l1,
        show m J 1 3 = 0 by omega, cast_odd (n := m J 1 0) (by omega),
        cast_odd (n := m J 1 2) (by omega)] at hB
      apply eq_of_add
      simpa using hB
  -- every terminal at `B` carries the same value
  have hBval : ∀ i, t (1, i) = t (0, 3) := by
    have hoff : ∀ i, (J (1, i)).1 ≠ 3 → t (1, i) = t (0, 3) := by
      intro i h3
      have h1 : (J (1, i)).1 ≠ 1 := hl (1, i)
      rw [← hinv]
      have : (J (1, i)).1 = 0 ∨ (J (1, i)).1 = 2 := by
        revert h1 h3
        generalize (J (1, i)).1 = g
        revert g; decide
      rcases this with h | h
      · exact hA' _ h
      · rw [hC' _ h, hac]
    rcases hv with hb | ⟨hb, ha⟩
    · have h13 : m J 1 3 = 1 := by omega
      unfold m at h13
      obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h13
      have hother : ∀ i, i ≠ j → t (1, i) = t (0, 3) := by
        intro i hij
        apply hoff
        intro h
        have : i ∈ ({j} : Finset (Fin 4)) := by
          rw [← hj]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        exact hij (Finset.mem_singleton.1 this)
      intro i
      by_cases hij : i = j
      · subst hij
        have h4 : ∑ k, (t (1, k) + t (0, 3)) = 0 := by
          rw [Finset.sum_add_distrib, hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, cast_even (n := 4) (by omega), zero_mul, add_zero]
        rw [Finset.sum_eq_single i (fun k _ hk => by rw [hother k hk, add_self])
          (fun h => absurd (Finset.mem_univ i) h)] at h4
        exact eq_of_add h4
      · exact hother i hij
    · exact fun i => hoff i (m_zero (J := J) (g := 1) (h := 3) (by omega) i)
  have hoff : ∀ x : T, x.1 ≠ 3 → t x = t (0, 3) := by
    rintro ⟨g, i⟩ (hg : g ≠ 3)
    have : g = 0 ∨ g = 1 ∨ g = 2 := by revert g; decide
    rcases this with rfl | rfl | rfl
    · exact hA i
    · exact hBval i
    · rw [hC i, hac]
  have h0 : t (0, 3) = 0 := by
    rw [← hD, ← hinv (3, 3)]
    exact (hoff _ (hl (3, 3))).symm
  funext x
  by_cases hx : x.1 = 3
  · rw [← hinv, hoff _ (by rw [← hx]; exact hl x), h0]; rfl
  · rw [hoff x hx, h0]; rfl

theorem two_eqs : ∀ p q r p' q' r' : F, ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
    a * p + b * q + c * r = 0 ∧ a * p' + b * q' + c * r' = 0 := by decide +kernel

/-- Three independent words, constant at `A` and at `C`, give a kernel vector. -/
theorem exists_ker (J : Equiv.Perm T) (u v w : T → F)
    (hu : ∀ x, u (J x) = u x) (hv : ∀ x, v (J x) = v x) (hw : ∀ x, w (J x) = w x)
    (hu0 : ∀ i, u (0, i) = u (0, 3)) (hv0 : ∀ i, v (0, i) = v (0, 3))
    (hw0 : ∀ i, w (0, i) = w (0, 3))
    (hu2 : ∀ i, u (2, i) = u (2, 3)) (hv2 : ∀ i, v (2, i) = v (2, 3))
    (hw2 : ∀ i, w (2, i) = w (2, 3))
    (hind : ∀ a b c : F, (∀ x, a * u x + b * v x + c * w x = 0) → a = 0 ∧ b = 0 ∧ c = 0) :
    ∃ t, Ker J t ∧ t ≠ 0 := by
  obtain ⟨a, b, c, hne, h1, h3⟩ := two_eqs (∑ i, u (1, i)) (∑ i, v (1, i)) (∑ i, w (1, i))
    (u (3, 3)) (v (3, 3)) (w (3, 3))
  refine ⟨fun x => a * u x + b * v x + c * w x, ⟨fun x => by simp only [hu, hv, hw],
    fun i => by simp only [hu0 i, hv0 i, hw0 i], fun i => by simp only [hu2 i, hv2 i, hw2 i],
    ?_, h3⟩, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact h1
  · intro h
    obtain ⟨ha, hb, hc⟩ := hind a b c fun x => congrFun h x
    rcases hne with h | h | h
    · exact h ha
    · exact h hb
    · exact h hc

/-- The indicator of the pairs that meet the group `g`. -/
def meet (J : Equiv.Perm T) (g : Fin 4) : T → F := fun x => if x.1 = g ∨ (J x).1 = g then 1 else 0

theorem meet_inv (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (g : Fin 4) (x : T) :
    meet J g (J x) = meet J g x := by
  simp only [meet, hJ, or_comm]

theorem meet_self (J : Equiv.Perm T) (g i : Fin 4) : meet J g (g, i) = 1 := by simp [meet]

/-- At least two pairs between `B` and `D`: the kernel is not trivial. -/
theorem ker_of_two (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (h2 : 1 < m J 1 3) :
    ∃ t, Ker J t ∧ t ≠ 0 := by
  unfold m at h2
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  have hi := (Finset.mem_filter.1 hi).2
  have hj := (Finset.mem_filter.1 hj).2
  have hz : ∀ k g l, (J (1, k)).1 = 3 → g ≠ 1 → g ≠ 3 → ind J (1, k) (g, l) = 0 :=
    fun k g l hk h1 h3 => ind_zero J _ _ h1 (by rw [hk]; exact h3)
  have hcross : ∀ k l, (J (1, k)).1 = 3 → l ≠ k → ind J (1, k) (1, l) = 0 := by
    intro k l hk hl
    unfold ind
    have : ¬ ((1, l) = ((1, k) : T) ∨ (1, l) = J (1, k)) := by
      rintro (h | h)
      · exact hl (congrArg Prod.snd h)
      · rw [← h] at hk; exact absurd (show (1 : Fin 4) = 3 from hk) (by decide)
    simp only [this, ↓reduceIte]
  refine exists_ker J (fun _ => 1) (ind J (1, i)) (ind J (1, j)) (fun _ => rfl)
    (ind_inv J hJ _) (ind_inv J hJ _) (fun _ => rfl) ?_ ?_ (fun _ => rfl) ?_ ?_ ?_
  · intro l; rw [hz i 0 _ hi (by decide) (by decide), hz i 0 _ hi (by decide) (by decide)]
  · intro l; rw [hz j 0 _ hj (by decide) (by decide), hz j 0 _ hj (by decide) (by decide)]
  · intro l; rw [hz i 2 _ hi (by decide) (by decide), hz i 2 _ hi (by decide) (by decide)]
  · intro l; rw [hz j 2 _ hj (by decide) (by decide), hz j 2 _ hj (by decide) (by decide)]
  · intro a b c h
    have h0 := h (0, 0)
    have h1 := h (1, i)
    have h2 := h (1, j)
    rw [hz i 0 _ hi (by decide) (by decide), hz j 0 _ hj (by decide) (by decide)] at h0
    rw [ind_self, hcross j i hj hij] at h1
    rw [ind_self, hcross i j hi (Ne.symm hij)] at h2
    have ha : a = 0 := by simpa using h0
    subst ha
    exact ⟨rfl, by simpa using h1, by simpa using h2⟩

/-- No pair between `A` and `C` and an even number between `A` and `B`: the kernel is not
trivial. -/
theorem ker_of_even (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hl : ∀ x, (J x).1 ≠ x.1)
    (h02 : m J 0 2 = 0) (h13 : m J 1 3 = 0) (h10 : m J 1 0 % 2 = 0) (h12 : m J 1 2 % 2 = 0) :
    ∃ t, Ker J t ∧ t ≠ 0 := by
  have h20 : m J 2 0 = 0 := by rw [m_symm J hJ]; exact h02
  have h31 : m J 3 1 = 0 := by rw [m_symm J hJ]; exact h13
  have hAC : ∀ i, meet J 2 (0, i) = 0 := by
    intro i
    have : ¬ ((0 : Fin 4) = 2 ∨ (J (0, i)).1 = 2) := by
      rintro (h | h)
      · exact absurd h (by decide)
      · exact m_zero h02 i h
    simp only [meet, this, ↓reduceIte]
  have hCA : ∀ i, meet J 0 (2, i) = 0 := by
    intro i
    have : ¬ ((2 : Fin 4) = 0 ∨ (J (2, i)).1 = 0) := by
      rintro (h | h)
      · exact absurd h (by decide)
      · exact m_zero h20 i h
    simp only [meet, this, ↓reduceIte]
  have hsum : ∀ g : Fin 4, g ≠ 1 → m J 1 g % 2 = 0 → ∑ i, meet J g (1, i) = 0 := by
    intro g hg h
    have : ∀ i, meet J g (1, i) = if (J (1, i)).1 = g then 1 else 0 := by
      intro i
      simp only [meet, hg.symm, false_or]
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact cast_even h
  have h33 : (J (3, 3)).1 = 0 ∨ (J (3, 3)).1 = 2 := by
    have h1 := m_zero h31 3
    have h3 : (J (3, 3)).1 ≠ 3 := hl (3, 3)
    revert h1 h3
    generalize (J (3, 3)).1 = g
    revert g; decide
  rcases h33 with h | h
  · refine ⟨meet J 2, ⟨meet_inv J hJ 2, fun i => by rw [hAC, hAC],
      fun i => by rw [meet_self, meet_self], hsum 2 (by decide) h12, ?_⟩, ?_⟩
    · simp only [meet, h]; decide
    · intro h0
      have := congrFun h0 (2, 0)
      rw [meet_self] at this
      exact one_ne_zero this
  · refine ⟨meet J 0, ⟨meet_inv J hJ 0, fun i => by rw [meet_self, meet_self],
      fun i => by rw [hCA, hCA], hsum 0 (by decide) h10, ?_⟩, ?_⟩
    · simp only [meet, h]; decide
    · intro h0
      have := congrFun h0 (0, 0)
      rw [meet_self] at this
      exact one_ne_zero this

theorem inj_iff_fval (J : Equiv.Perm T) (hJ : ∀ x, J (J x) = x) (hf : ∀ x, J x ≠ x) :
    Function.Injective (L J hJ) ↔ fval J := by
  constructor
  · intro hinj
    have hl : ∀ x, (J x).1 ≠ x.1 := fun x hx => not_inj_of_loop J hJ hf x hx hinj
    refine ⟨hl, ?_⟩
    rw [gmult_eq, gmult_eq]
    by_contra hv
    have hno : ¬ ∃ t, Ker J t ∧ t ≠ 0 := by
      rintro ⟨t, ht, h0⟩
      exact h0 ((inj_iff J hJ).1 hinj t ht)
    have s0 := m_sum J 0
    have s1 := m_sum J 1
    have s2 := m_sum J 2
    have s3 := m_sum J 3
    have l0 := m_self J hl 0
    have l1 := m_self J hl 1
    have l2 := m_self J hl 2
    have l3 := m_self J hl 3
    have e01 := m_symm J hJ 0 1
    have e02 := m_symm J hJ 0 2
    have e03 := m_symm J hJ 0 3
    have e12 := m_symm J hJ 1 2
    have e13 := m_symm J hJ 1 3
    have e23 := m_symm J hJ 2 3
    by_cases h2 : 1 < m J 1 3
    · exact hno (ker_of_two J hJ h2)
    · exact hno (ker_of_even J hJ hl (by omega) (by omega) (by omega) (by omega))
  · intro hv
    exact (inj_iff J hJ).2 (ker_trivial J hJ hv)

/-- **Four groups, binary words.** For arbitrary prescribed differences on the pairs of `J`, the
number of binary words of `bin4` with these differences is odd iff `f(J) = 1`. -/
theorem bin4Statement : Bin4Statement := by
  intro J δ hJ hf hδ
  rw [card_eq J hJ δ hδ, card_odd_iff J hJ hf, inj_iff_fval J hJ hf]

end Bin
end BergeFulkersonPermutation
end GraphPuzzles
