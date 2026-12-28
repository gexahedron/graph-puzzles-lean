module

public import GraphPuzzles.FrankPermutation.ThreeCyc

@[expose] public section

/-!
# Sequences of three labels and the normal form

Lemmas 7.5 and 7.6 of *Graph Puzzles IV.9*.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Three

open RemovableCircuits

variable {n : ℕ}

theorem inv_app (γ : Equiv.Perm (Fin n)) (x : Fin n) : γ⁻¹ (γ x) = x := γ.symm_apply_apply x

theorem succ_ne {γ : Equiv.Perm (Fin n)} (h : IsCyc γ) (hn : 3 ≤ n) (x : Fin n) : γ x ≠ x := by
  intro e
  have h1 := (h x 1 0).1 (by simpa using e)
  have := eq_zero_of_dvd h1 (by omega) (by omega)
  omega

/-- Without a common adjacency the successors of a label on the two rims differ. -/
theorem succ_ne_succ {π α β : Equiv.Perm (Fin n)} (h : NoCommonAdjacency π) (hd : Directed π α β)
    (x : Fin n) : α x ≠ β x := by
  obtain ⟨y, rfl⟩ := (finRotate n).surjective x
  obtain ⟨rfl | rfl, rfl | rfl⟩ := hd <;> intro e
  · have := congrArg π e
    simp only [rimA, rimB, Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact (h (finRotate n y)).1 this
  · rw [Equiv.Perm.eq_inv_iff_eq] at e
    have := congrArg π e
    simp only [rimA, rimB, Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact (h (finRotate n y)).2 this
  · rw [Equiv.Perm.inv_eq_iff_eq] at e
    have := (finRotate n).injective e
    have := congrArg π this
    simp only [rimB, Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact (h y).2 this.symm
  · rw [Equiv.Perm.eq_inv_iff_eq] at e
    have := congrArg π e
    simp only [rimA, rimB, Equiv.trans_apply, Equiv.apply_symm_apply, inv_app]
      at this
    exact (h y).1 this.symm

/-- The odd distance to a label that is not the successor is at least three. -/
theorem odd_dist {γ : Equiv.Perm (Fin n)} {x y : Fin n} (h : OddDist γ x y) (hne : γ x ≠ y) :
    ∃ d, 3 ≤ d ∧ d < n ∧ d % 2 = 1 ∧ (γ ^ d) x = y := by
  obtain ⟨d, h1, h2, h3⟩ := h
  refine ⟨d, ?_, h1, h2, h3⟩
  by_contra h4
  obtain rfl : d = 1 := by omega
  exact hne (by simpa using h3)

/-- **Lemma 7.5** (`bm:lem:three`). -/
theorem threeStatement (hR : RuleStatement) : ThreeStatement := by
  intro n π α β hodd hn hN hd x hα hβ
  obtain ⟨cα, cβ⟩ := isCyc_directed (by omega) hd
  have hne := succ_ne_succ hN hd x
  obtain ⟨d, d1, d2, d3, d4⟩ := odd_dist hα hne
  obtain ⟨e, e1, e2, e3, e4⟩ := odd_dist hβ hne.symm
  have hlα : ∀ i, (![x, α x, β x] : Fin 3 → Fin n) i = (α ^ (![0, 1, d] : Fin 3 → ℕ) i) x := by
    intro i; fin_cases i <;> simp [d4]
  have hlβ : ∀ i, (![x, α x, β x] : Fin 3 → Fin n) i = (β ^ (![0, e, 1] : Fin 3 → ℕ) i) x := by
    intro i; fin_cases i <;> simp [e4]
  have hinj : Function.Injective (![x, α x, β x] : Fin 3 → Fin n) := by
    refine lb_inj cα x hlα ?_ ?_
    · intro i; fin_cases i <;> simp <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  refine hR (Fin 3) n π α β hn (.inl hd) Finset.univ ![x, α x, β x]
    (fun i j ↦ decide (i = 0 ∧ j = 1)) (fun i j ↦ decide (i = 0 ∧ j = 2)) (fun _ ↦ 1)
    hinj.injOn ?_ ?_ (by decide) (by decide) (by decide) ?_ ?_
  · intro i _ j _ h
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
    rfl
  · intro i _ j _ h
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
    rfl
  · refine arcRule_of cα x ![0, 1, d] ![1, d - 1, n - d] ![1, 2, 0] hlα hinj ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> omega
    · intro i; fin_cases i <;> simp <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
    · intro i; fin_cases i <;> simp <;> omega
  · refine arcRule_of cβ x ![0, e, 1] ![1, n - e, e - 1] ![2, 0, 1] hlβ hinj ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> omega
    · intro i; fin_cases i <;> simp <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
    · intro i; fin_cases i <;> simp <;> omega

/-! ### The normal form -/

theorem oddDist_inv {γ : Equiv.Perm (Fin n)} {x y : Fin n} : OddDist γ⁻¹ x y ↔ OddDist γ y x := by
  have h : ∀ l : ℕ, (γ⁻¹ ^ l) x = y ↔ (γ ^ l) y = x := by
    intro l
    rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, eq_comm]
  simp only [OddDist, h]

/-- On a rim of odd length exactly one of the two distances between different labels is odd. -/
theorem oddDist_dichotomy {γ : Equiv.Perm (Fin n)} (h : IsCyc γ) (hn : n % 2 = 1) {x y : Fin n}
    (hxy : x ≠ y) : OddDist γ⁻¹ x y ↔ ¬ OddDist γ x y := by
  rw [oddDist_inv]
  constructor
  · rintro ⟨k, k1, k2, k3⟩ ⟨l, l1, l2, l3⟩
    have e : (γ ^ (k + l)) x = (γ ^ 0) x := by
      rw [pow_add, Equiv.Perm.mul_apply, l3, k3]; rfl
    rw [pow_eq_iff h] at e
    obtain ⟨c, hc⟩ := e
    push_cast at hc
    have h1 : 0 < c := by
      by_contra h0
      have : 1 ≤ k := by omega
      nlinarith
    have h2 : c < 2 := by
      by_contra h0
      nlinarith
    obtain rfl : c = 1 := by omega
    omega
  · intro hno
    -- the labels `γ ^ i x`, `i < n`, are all labels
    have hinj : Function.Injective fun i : Fin n ↦ (γ ^ (i : ℕ)) x := by
      intro i j hij
      have hij' := (pow_eq_iff h x i j).1 hij
      have := eq_zero_of_dvd hij' (by omega) (by omega)
      apply Fin.ext
      omega
    obtain ⟨⟨l, hl⟩, e⟩ := (Finite.injective_iff_surjective.1 hinj) y
    change (γ ^ l) x = y at e
    have h0 : l ≠ 0 := by
      rintro rfl
      exact hxy (by simpa using e)
    have h2 : l % 2 = 0 := by
      by_contra h2
      exact hno ⟨l, hl, by omega, e⟩
    refine ⟨n - l, by omega, by omega, ?_⟩
    rw [← e, ← Equiv.Perm.mul_apply, ← pow_add]
    have := (pow_eq_iff h x (n - l + l) 0).2 ⟨1, by omega⟩
    simpa using this

/-- The two maps of the proof of Lemma 7.6 are bijections, and the product of their values is
`-1`. -/
theorem four_fail {a b a' b' na nb na' nb' : Prop} (f1 : ¬ (a ∧ b)) (f2 : ¬ (a' ∧ nb))
    (f3 : ¬ (na ∧ b')) (f4 : ¬ (na' ∧ nb')) (e1 : na ↔ ¬ a) (e2 : nb ↔ ¬ b) (e3 : na' ↔ ¬ a')
    (e4 : nb' ↔ ¬ b') : (a ↔ ¬ b) ∧ (a' ↔ ¬ a) := by
  rw [e2] at f2
  rw [e1] at f3
  rw [e3, e4] at f4
  clear e1 e2 e3 e4
  by_cases h1 : a <;> by_cases h2 : b <;> by_cases h3 : a' <;> by_cases h4 : b' <;> simp_all

/-- **Lemma 7.6** (`bm:lem:normal`). -/
theorem normalStatement : NormalStatement := by
  intro n π hodd hn hN hfail
  have hn1 : 1 ≤ n := by omega
  have cA : IsCyc (rimA n) := isCyc_rot hn1
  have cB : IsCyc (rimB π) := isCyc_rimB hn1 π
  generalize hA : rimA n = A at *
  generalize hB : rimB π = B at *
  have f1 := hfail A B ⟨.inl hA.symm, .inl hB.symm⟩
  have f2 := hfail A B⁻¹ ⟨.inl hA.symm, .inr (by rw [hB])⟩
  have f3 := hfail A⁻¹ B ⟨.inr (by rw [hA]), .inl hB.symm⟩
  have f4 := hfail A⁻¹ B⁻¹ ⟨.inr (by rw [hA]), .inr (by rw [hB])⟩
  have nA := fun x ↦ (succ_ne cA hn x).symm
  have nB := fun x ↦ (succ_ne cB hn x).symm
  have nA' := fun x ↦ (succ_ne (isCyc_inv cA) hn x).symm
  have nB' := fun x ↦ (succ_ne (isCyc_inv cB) hn x).symm
  have d1 := fun x ↦ oddDist_dichotomy cA hodd (nB x)
  have d2 := fun x ↦ oddDist_dichotomy cB hodd (nA x)
  have d3 := fun x ↦ oddDist_dichotomy cA hodd (nB' x)
  have d4 := fun x ↦ oddDist_dichotomy cB hodd (nA' x)
  have key := fun x ↦ four_fail (f1 x) (f2 x) (f3 x) (f4 x) (d1 x) (d2 x) (d3 x) (d4 x)
  -- the value for `x` is the value for the predecessor of `x` on the second rim
  have step : ∀ x, OddDist A x (B x) ↔ OddDist A (B x) (B (B x)) := by
    intro x
    have h := (key (B x)).2
    have e5 := d1 x
    rw [inv_app] at h
    rw [oddDist_inv, h] at e5
    exact (not_iff_not.1 e5).symm
  have all : ∀ x y, OddDist A x (B x) → OddDist A y (B y) := by
    intro x y hx
    have hk : ∀ k : ℕ, OddDist A ((B ^ k) x) (B ((B ^ k) x)) := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (step _).1 ih
    have hinj : Function.Injective fun i : Fin n ↦ (B ^ (i : ℕ)) x := by
      intro i j hij
      have hij' := (pow_eq_iff cB x i j).1 hij
      have := eq_zero_of_dvd hij' (by omega) (by omega)
      apply Fin.ext
      omega
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) y
    exact hk i
  by_cases h : ∃ x, OddDist A x (B x)
  · obtain ⟨x, hx⟩ := h
    refine .inr fun y ↦ ?_
    have h1 := all x y hx
    exact ⟨(d2 y).2 ((key y).1.1 h1), (d3 y).2 fun h2 ↦ (key y).2.1 h2 h1⟩
  · refine .inl fun y ↦ ?_
    have h0 : ¬ OddDist A y (B y) := fun hy ↦ h ⟨y, hy⟩
    exact ⟨not_not.1 fun h1 ↦ h0 ((key y).1.2 h1), (d1 y).2 h0⟩

end Three
end FrankPermutation
end GraphPuzzles
