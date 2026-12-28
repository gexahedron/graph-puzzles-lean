module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import GraphPuzzles.CycleCovers.CircuitExtensionCorollaries
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# The sign of a perfect matching as a product over its edges

For a listing `u₁, v₁, …, u_N, v_N` of a perfect matching, the sign of the permutation is the
product of the signs of the single edges and of the crossing signs of the pairs of edges
(`listing_sign`). In particular it depends neither on the order of the edges nor on the listing.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Sign

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

/-- The sign of an ordered pair of numbers. -/
def sg (a b : ℕ) : ℤˣ := if a < b then 1 else -1

/-- The crossing sign of two pairs, counted when the first pair starts first. -/
def cr (p q r s : ℕ) : ℤˣ :=
  if min p q < min r s ∧ min r s < max p q ∧ max p q < max r s then -1 else 1

theorem cr_swap_left (p q r s : ℕ) : cr q p r s = cr p q r s := by
  simp only [cr, min_comm q p, max_comm q p]

theorem cr_swap_right (p q r s : ℕ) : cr p q s r = cr p q r s := by
  simp only [cr, min_comm s r, max_comm s r]

theorem cr_self (p q : ℕ) : cr p q p q = 1 := by simp [cr]

theorem four {p q r s : ℕ} (h1 : p ≠ q) (h2 : r ≠ s) (h3 : p ≠ r) (h4 : p ≠ s) (h5 : q ≠ r)
    (h6 : q ≠ s) : sg p r * sg q r * (sg p s * sg q s) = cr p q r s * cr r s p q := by
  wlog hpq : p < q generalizing p q
  · rw [cr_swap_left q p, cr_swap_right r s q p, ← this h1.symm h5 h6 h3 h4 (by omega)]
    simp only [mul_comm]
  wlog hrs : r < s generalizing r s
  · rw [cr_swap_left s r, cr_swap_right p q s r, ← this h2.symm h4 h3 h6 h5 (by omega)]
    simp only [mul_comm]
  simp only [sg, cr, min_eq_left hpq.le, min_eq_left hrs.le, max_eq_right hpq.le,
    max_eq_right hrs.le]
  rcases lt_or_gt_of_ne h3 with a | a <;> rcases lt_or_gt_of_ne h4 with b | b <;>
    rcases lt_or_gt_of_ne h5 with c | c <;> rcases lt_or_gt_of_ne h6 with d | d <;>
    first
      | omega
      | simp [a, b, c, d, a.not_gt, b.not_gt, c.not_gt, d.not_gt]

/-- Grouping the positions in pairs. -/
theorem prod_pairs (g : ℕ → ℕ → ℤˣ) (N : ℕ) :
    ∏ j ∈ Finset.range (2 * N), ∏ i ∈ Finset.range j, g i j =
      ∏ l ∈ Finset.range N, (g (2 * l) (2 * l + 1) * ∏ k ∈ Finset.range l,
        (g (2 * k) (2 * l) * g (2 * k + 1) (2 * l) *
          (g (2 * k) (2 * l + 1) * g (2 * k + 1) (2 * l + 1)))) := by
  have aux : ∀ (f : ℕ → ℤˣ) (l : ℕ), ∏ i ∈ Finset.range (2 * l), f i =
      ∏ k ∈ Finset.range l, (f (2 * k) * f (2 * k + 1)) := by
    intro f l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_assoc]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ _ N, Finset.prod_range_succ _ (2 * N),
      aux, aux, mul_assoc]
    congr 1
    rw [← mul_assoc, ← Finset.prod_mul_distrib, mul_comm]

/-- From unordered to ordered pairs. -/
theorem prod_square (f : ℕ → ℕ → ℤˣ) (hf : ∀ k, f k k = 1) (N : ℕ) :
    ∏ l ∈ Finset.range N, ∏ k ∈ Finset.range l, (f k l * f l k) =
      ∏ l ∈ Finset.range N, ∏ k ∈ Finset.range N, f l k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
    simp only [Finset.prod_range_succ _ N, hf, mul_one, Finset.prod_mul_distrib, mul_assoc]

/-- The sign of a permutation of `2N` positions, computed by pairs of positions. -/
theorem sign_pairs {N : ℕ} (σ : Equiv.Perm (Fin (2 * N))) (a b : Fin N → ℕ)
    (ha : ∀ k : Fin N, (σ ⟨2 * k.val, by omega⟩).val = a k)
    (hb : ∀ k : Fin N, (σ ⟨2 * k.val + 1, by omega⟩).val = b k) :
    Equiv.Perm.sign σ = (∏ k, sg (a k) (b k)) * ∏ k, ∏ l, cr (a k) (b k) (a l) (b l) := by
  let g : ℕ → ℕ := fun k ↦ if h : k < 2 * N then (σ ⟨k, h⟩).val else 0
  have g0 : ∀ k : Fin N, g (2 * k.val) = a k := fun k ↦ by
    have : 2 * k.val < 2 * N := by omega
    simp only [g, this, ↓reduceDIte, ha]
  have g1 : ∀ k : Fin N, g (2 * k.val + 1) = b k := fun k ↦ by
    have : 2 * k.val + 1 < 2 * N := by omega
    simp only [g, this, ↓reduceDIte, hb]
  have ginj : ∀ i j, i < 2 * N → j < 2 * N → i ≠ j → g i ≠ g j := by
    intro i j hi hj hij h
    simp only [g, hi, hj, ↓reduceDIte] at h
    exact hij (by simpa using σ.injective (Fin.ext h))
  have h1 : Equiv.Perm.sign σ =
      ∏ j ∈ Finset.range (2 * N), ∏ i ∈ Finset.range j, sg (g i) (g j) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    refine Finset.prod_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i _ i' _ h
      exact Fin.ext h
    · intro i hi
      have : i < j.val := by simpa using hi
      exact ⟨⟨i, by omega⟩, by simpa [Fin.lt_def] using this, rfl⟩
    · intro i _
      simp only [sg, g, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
      rfl
  rw [h1, prod_pairs fun i j ↦ sg (g i) (g j), Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [g0, g1]
  · have h2 := prod_square (fun k l ↦ cr (g (2 * k)) (g (2 * k + 1)) (g (2 * l)) (g (2 * l + 1)))
      (fun k ↦ cr_self _ _) N
    rw [Finset.prod_range fun l ↦ ∏ k ∈ Finset.range N, cr (g (2 * l)) (g (2 * l + 1))
      (g (2 * k)) (g (2 * k + 1))] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · refine Finset.prod_congr rfl fun l hl ↦ Finset.prod_congr rfl fun k hk ↦ ?_
      have hl := Finset.mem_range.1 hl
      have hk := Finset.mem_range.1 hk
      apply four <;> apply ginj <;> omega
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [Finset.prod_range]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [g0, g1, g0, g1]

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

omit [DecidableEq E] in
/-- The half-edges of a perfect matching correspond to the vertices. -/
theorem ends_bijective {M : Finset E} (hM : G.IsPerfectMatching M) :
    Function.Bijective fun p : M × Fin 2 ↦ G.endAt p.1.1 p.2 := by
  have key : ∀ v, ∃! h : E × Fin 2, h.1 ∈ M ∧ G.endAt h.1 h.2 = v := by
    intro v
    obtain ⟨h, hh⟩ := Finset.card_eq_one.1 (hM v)
    have hh' := fun x ↦ Finset.ext_iff.1 hh x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_singleton] at hh'
    exact ⟨h, (hh' h).2 rfl, fun y hy ↦ (hh' y).1 hy⟩
  constructor
  · rintro ⟨⟨e, he⟩, i⟩ ⟨⟨e', he'⟩, i'⟩ h
    have := (key (G.endAt e i)).unique (y₁ := (e, i)) (y₂ := (e', i')) ⟨he, rfl⟩ ⟨he', h.symm⟩
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · intro v
    obtain ⟨⟨e, i⟩, ⟨he, h⟩, -⟩ := key v
    exact ⟨(⟨e, he⟩, i), h⟩

omit [DecidableEq E] in
/-- A product over the vertices is a product over the edges of a perfect matching. -/
theorem prod_ends {M : Finset E} (hM : G.IsPerfectMatching M) (φ : V → ℤˣ) :
    ∏ e ∈ M, (φ (G.endAt e 0) * φ (G.endAt e 1)) = ∏ v, φ v := by
  rw [← (ends_bijective G hM).prod_comp φ, Fintype.prod_prod_type, ← Finset.prod_coe_sort]
  simp

omit [DecidableEq E] in
theorem card_matching {M : Finset E} (hM : G.IsPerfectMatching M) :
    M.card * 2 = Fintype.card V := by
  rw [← Fintype.card_of_bijective (ends_bijective G hM)]
  simp

omit [DecidableEq E] in
/-- Every perfect matching has a listing. -/
theorem exists_listing {M : Finset E} (hM : G.IsPerfectMatching M) (o : E → Bool) {N : ℕ}
    (hN : Fintype.card V = 2 * N) : ∃ τ : Fin (2 * N) ≃ V, IsMatchingListing G o M τ := by
  have hc := card_matching G hM
  let e : Fin N ≃ M := (finCongr (by omega : N = M.card)).trans M.equivFin.symm
  let c : Fin (2 * N) → Fin 2 := fun j ↦
    if (o (e ⟨j.val / 2, by omega⟩).1 = true ↔ j.val % 2 = 0) then 1 else 0
  let f : Fin (2 * N) → V := fun j ↦ G.endAt (e ⟨j.val / 2, by omega⟩).1 (c j)
  have hf : Function.Injective f := by
    intro i j h
    have := (ends_bijective G hM).1 (a₁ := (e ⟨i.val / 2, by omega⟩, c i))
      (a₂ := (e ⟨j.val / 2, by omega⟩, c j)) h
    rw [Prod.mk.injEq, e.apply_eq_iff_eq, Fin.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    simp only [c, h1] at h2
    apply Fin.ext
    have : i.val % 2 = 0 ↔ j.val % 2 = 0 := by
      split_ifs at h2 with a b b <;> simp_all
      tauto
    omega
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩), ?_⟩
  · simp [hN]
  · intro k
    refine ⟨(e k).1, (e k).2, ?_, ?_⟩
    · have h1 : 2 * k.val / 2 = k.val := by omega
      simp [f, c, tail, h1]
    · have h1 : (2 * k.val + 1) / 2 = k.val := by omega
      have h2 : (2 * k.val + 1) % 2 = 1 := by omega
      simp only [Equiv.ofBijective_apply, f, c, head, h1, h2, Fin.eta]
      cases o (e k).1 <;> simp

/-- The sign of an edge directed by `o`. -/
def ws (o : E → Bool) (e : E) : ℤˣ := if o e then -1 else 1

/-- The sign of a perfect matching directed from the ends `0` to the ends `1`. -/
def msign (pos : V → ℕ) (M : Finset E) : ℤˣ :=
  (∏ e ∈ M, sg (pos (G.endAt e 0)) (pos (G.endAt e 1))) *
    ∏ e ∈ M, ∏ e' ∈ M, cr (pos (G.endAt e 0)) (pos (G.endAt e 1))
      (pos (G.endAt e' 0)) (pos (G.endAt e' 1))

theorem sg_swap {a b : ℕ} (h : a ≠ b) : sg b a = -1 * sg a b := by
  unfold sg
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.not_gt]

/-- **The sign of a listing.** -/
theorem listing_sign {M : Finset E} (hM : G.IsPerfectMatching M) (o : E → Bool) {N : ℕ}
    (ν : V ≃ Fin (2 * N)) (τ : Fin (2 * N) ≃ V) (hτ : IsMatchingListing G o M τ) :
    Equiv.Perm.sign (τ.trans ν) = (∏ e ∈ M, ws o e) * msign G (fun v ↦ (ν v).val) M := by
  have hc := card_matching G hM
  have hV : Fintype.card V = 2 * N := by simpa using Fintype.card_congr ν
  choose e heM h0 h1 using hτ
  have einj : Function.Injective e := by
    intro k l h
    have : τ ⟨2 * k.val, by omega⟩ = τ ⟨2 * l.val, by omega⟩ := by rw [h0, h0, h]
    have := Fin.mk.inj (τ.injective this)
    exact Fin.ext (by omega)
  have him : M = Finset.univ.image e := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      exact heM k
    · rw [Finset.card_image_of_injective _ einj]
      simp
      omega
  have hprod : ∀ f : E → ℤˣ, ∏ x ∈ M, f x = ∏ k, f (e k) := fun f ↦ by
    rw [him, Finset.prod_image fun x _ y _ h ↦ einj h]
  rw [sign_pairs (τ.trans ν) (fun k ↦ (ν (tail G o (e k))).val) (fun k ↦ (ν (head G o (e k))).val)
    (fun k ↦ by simp [h0]) (fun k ↦ by simp [h1]), msign]
  conv_rhs => rw [← mul_assoc, ← Finset.prod_mul_distrib, hprod]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hne : (ν (G.endAt (e k) 0)).val ≠ (ν (G.endAt (e k) 1)).val := by
      intro h
      have := (ends_bijective G hM).1 (a₁ := (⟨e k, heM k⟩, 0)) (a₂ := (⟨e k, heM k⟩, 1))
        (ν.injective (Fin.ext h))
      simp at this
    unfold ws tail head
    cases o (e k)
    · simp
    · simpa using sg_swap hne
  · rw [hprod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hprod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    unfold tail head
    cases o (e k) <;> cases o (e l) <;> simp [cr_swap_left, cr_swap_right]

/-- A Pfaffian orientation in terms of `msign`, for one numbering. -/
theorem pfaffian_iff (o : E → Bool) {N : ℕ} (ν : V ≃ Fin (2 * N)) :
    IsPfaffianOrientation G o ↔ ∀ M M' : Finset E, G.IsPerfectMatching M →
      G.IsPerfectMatching M' →
      (∏ e ∈ M, ws o e) * msign G (fun v ↦ (ν v).val) M =
        (∏ e ∈ M', ws o e) * msign G (fun v ↦ (ν v).val) M' := by
  have hV : Fintype.card V = 2 * N := by simpa using Fintype.card_congr ν
  constructor
  · rintro ⟨N', ν', h⟩ M M' hM hM'
    have hV' : Fintype.card V = 2 * N' := by simpa using Fintype.card_congr ν'
    obtain rfl : N' = N := by omega
    obtain ⟨τ, hτ⟩ := exists_listing G hM o hV
    obtain ⟨τ', hτ'⟩ := exists_listing G hM' o hV
    rw [← listing_sign G hM o ν τ hτ, ← listing_sign G hM' o ν τ' hτ']
    have h1 := h M M' τ τ' hM hM' hτ hτ'
    have key : ∀ t : Fin (2 * N') ≃ V, Equiv.Perm.sign (t.trans ν) =
        Equiv.Perm.sign (ν'.symm.trans ν) * Equiv.Perm.sign (t.trans ν') := by
      intro t
      have e : t.trans ν = (ν'.symm.trans ν : Equiv.Perm _) * (t.trans ν' : Equiv.Perm _) := by
        ext x
        simp
      rw [e, Equiv.Perm.sign_mul]
    rw [key τ, key τ', h1]
  · intro h
    refine ⟨N, ν, fun M M' τ τ' hM hM' hτ hτ' ↦ ?_⟩
    rw [listing_sign G hM o ν τ hτ, listing_sign G hM' o ν τ' hτ', h M M' hM hM']

end Graph

end Sign
end PfaffianPermutation
end GraphPuzzles
