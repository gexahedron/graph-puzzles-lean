module

public import GraphPuzzles.PfaffianPermutation.SignRows

@[expose] public section

/-!
# The sign of a perfect matching of the model

In the numbering "row `A` forwards, then row `B` forwards" the perfect matching with the set `S`
of spokes, directed forwards along the rims and from `A` to `B` on the spokes, has the sign
`(-1) ^ asc π S`, where `asc π S` is the number of pairs of labels of `S` that stand in the same
order on the two rows (`msign_perm`). For odd `|S|` this is `(-1) ^ (inv π S + (|S| - 1) / 2)`
(`asc_parity`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Sign

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-- The numbering: the row `A` forwards, then the row `B` forwards. -/
def numb (n : ℕ) : Bool × Fin n ≃ Fin (2 * n) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv

theorem numb_false (i : Fin n) : (numb n (false, i)).val = i.val := by
  simp [numb, finProdFinEquiv, finTwoEquiv]

theorem numb_true (i : Fin n) : (numb n (true, i)).val = i.val + n := by
  simp [numb, finProdFinEquiv, finTwoEquiv]

/-- The number of pairs of labels of `S` that stand in the same order on the two rows. -/
def asc (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ π p.1 < π p.2).card

theorem asc_add_inv (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    2 * (asc π S + inv π S) + S.card = S.card * S.card := by
  have h1 : asc π S + inv π S = ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card := by
    unfold asc inv
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
      refine and_congr_right fun _ ↦ and_iff_left_of_imp fun h ↦ ?_
      exact lt_or_gt_of_ne fun e ↦ h.ne (π.injective e)
    · rw [Finset.disjoint_filter]
      intro p _ h h'
      exact lt_asymm h.2 h'.2
  have h2 : ((S ×ˢ S).filter fun p ↦ p.1 < p.2).card =
      ((S ×ˢ S).filter fun p ↦ p.2 < p.1).card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      tauto
    · intro p _ q _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      tauto
  have h3 : ((S ×ˢ S).filter fun p ↦ p.1 = p.2).card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
      simp only [Finset.mem_filter] at hp hq h
      rw [Prod.mk.injEq]
      exact ⟨h, hp.2.symm.trans (h.trans hq.2)⟩
    · intro x hx
      exact ⟨(x, x), by simp [hx], rfl⟩
  have h4 : S ×ˢ S = ((S ×ˢ S).filter fun p ↦ p.1 < p.2) ∪
      (((S ×ˢ S).filter fun p ↦ p.2 < p.1) ∪ (S ×ˢ S).filter fun p ↦ p.1 = p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left]
    refine (and_iff_left_of_imp fun _ ↦ ?_).symm
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  have h5 := congrArg Finset.card h4
  rw [Finset.card_product, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, h3,
    ← h2, ← h1] at h5
  · omega
  · rw [Finset.disjoint_filter]
    intro p _ h h'
    exact h.ne h'.symm
  · rw [Finset.disjoint_left]
    intro p h h'
    simp only [Finset.mem_union, Finset.mem_filter] at h h'
    rcases h' with h' | h'
    · exact lt_asymm h.2 h'.2
    · exact h.2.ne h'.2

theorem asc_parity (π : Equiv.Perm (Fin n)) {S : Finset (Fin n)} (hS : S.card % 2 = 1) :
    (asc π S + inv π S) % 2 = (S.card - 1) / 2 % 2 := by
  have h := asc_add_inv π S
  obtain ⟨m, hm⟩ : ∃ m, S.card = 2 * m + 1 := ⟨S.card / 2, by omega⟩
  rw [hm] at h ⊢
  have h1 : asc π S + inv π S = 2 * (m * m) + m := by nlinarith
  omega

theorem prod_ite_neg (S : Finset (Fin n)) (p : Fin n → Fin n → Prop) [∀ x y, Decidable (p x y)] :
    ∏ x ∈ S, ∏ y ∈ S, (if p x y then (-1 : ℤˣ) else 1) =
      (-1) ^ ((S ×ˢ S).filter fun q ↦ p q.1 q.2).card := by
  rw [← Finset.prod_product' S S fun x y ↦ if p x y then (-1 : ℤˣ) else 1, Finset.prod_ite]
  simp

/-- The rim edges of an edge set. -/
def rims (M : Finset (PEdge n)) : Finset (Bool × Fin n) :=
  Finset.univ.filter fun x ↦ (Sum.inl x : PEdge n) ∈ M

theorem prod_split (M : Finset (PEdge n)) (f : PEdge n → ℤˣ) :
    ∏ e ∈ M, f e = (∏ r ∈ rims M, f (.inl r)) * ∏ x ∈ spokes M, f (.inr x) := by
  have : M = (rims M).disjSum (spokes M) := by
    ext e
    rcases e with e | e <;> simp [rims, spokes]
  conv_lhs => rw [this]
  exact Finset.prod_disjSum _ _ _

/-- The sign of an edge directed from the end `0` to the end `1`. -/
def es (π : Equiv.Perm (Fin n)) (e : PEdge n) : ℤˣ :=
  sg (numb n ((permGraph π).endAt e 0)).val (numb n ((permGraph π).endAt e 1)).val

/-- The crossing sign of two edges. -/
def ec (π : Equiv.Perm (Fin n)) (e e' : PEdge n) : ℤˣ :=
  cr (numb n ((permGraph π).endAt e 0)).val (numb n ((permGraph π).endAt e 1)).val
    (numb n ((permGraph π).endAt e' 0)).val (numb n ((permGraph π).endAt e' 1)).val

theorem es_spoke (π : Equiv.Perm (Fin n)) (x : Fin n) : es π (.inr x) = 1 := by
  have := x.isLt
  simp only [es, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, numb_false, numb_true, sg]
  split_ifs
  · rfl
  · omega

theorem ec_spokes (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    ec π (.inr x) (.inr y) = if x < y ∧ π x < π y then -1 else 1 := by
  have := x.isLt
  have := y.isLt
  simp only [ec, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, numb_false, numb_true, cr,
    Fin.lt_def]
  congr 1
  apply propext
  omega

theorem ec_rims (π : Equiv.Perm (Fin n)) (r r' : Bool × Fin n) :
    ec π (.inl r) (.inl r') = 1 := by
  obtain ⟨b, i⟩ := r
  obtain ⟨b', j⟩ := r'
  have := i.isLt
  have := j.isLt
  have h1 := rot_val i
  have h2 := rot_val j
  simp only [ec, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, cr]
  apply ite_eq_right_of_eq_false
  apply eq_false
  cases b <;> cases b' <;> simp only [numb_false, numb_true] <;> split_ifs at h1 h2 <;> omega

/-- A rim edge that does not close the row crosses nothing and is directed forwards. -/
theorem rim_inner (π : Equiv.Perm (Fin n)) (b : Bool) (i : Fin n) (h : i.val + 1 ≠ n) :
    es π (.inl (b, i)) = 1 ∧
      ∀ x, ec π (.inl (b, i)) (.inr x) * ec π (.inr x) (.inl (b, i)) = 1 := by
  have := i.isLt
  have h1 := rot_val i
  simp only [h, ↓reduceIte] at h1
  constructor
  · simp only [es, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, sg]
    cases b <;> simp only [numb_false, numb_true, h1] <;> split_ifs <;> first | rfl | omega
  · intro x
    have := x.isLt
    have := (π x).isLt
    simp only [ec, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, cr]
    cases b <;> simp only [numb_false, numb_true, h1] <;> split_ifs <;> first | rfl | omega

/-- The rim edge that closes a row is directed backwards and crosses every spoke that avoids
its ends. -/
theorem rim_wrap (π : Equiv.Perm (Fin n)) (hn : 1 < n) (b : Bool) (i : Fin n)
    (h : i.val + 1 = n) :
    es π (.inl (b, i)) = -1 ∧
      ∀ x, x ≠ spokeAt π (b, i) → x ≠ spokeAt π (b, finRotate n i) →
        ec π (.inl (b, i)) (.inr x) * ec π (.inr x) (.inl (b, i)) = -1 := by
  have := i.isLt
  have h1 := rot_val i
  simp only [h, ↓reduceIte] at h1
  constructor
  · simp only [es, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, sg]
    cases b <;> simp only [numb_false, numb_true, h1] <;> split_ifs <;> first | rfl | omega
  · intro x hx hx'
    have := x.isLt
    have := (π x).isLt
    simp only [ec, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, cr]
    cases b
    · have h2 : x.val ≠ i.val := Fin.val_ne_of_ne hx
      have h3 : x.val ≠ (finRotate n i).val := Fin.val_ne_of_ne hx'
      simp only [numb_false, numb_true, h1] at h3 ⊢
      split_ifs <;> first | rfl | omega
    · have h2 : (π x).val ≠ i.val := Fin.val_ne_of_ne fun e ↦ hx (by simp [spokeAt, ← e])
      have h3 : (π x).val ≠ (finRotate n i).val :=
        Fin.val_ne_of_ne fun e ↦ hx' (by simp only [spokeAt, ← e, Equiv.symm_apply_apply])
      simp only [numb_false, numb_true, h1] at h3 ⊢
      split_ifs <;> first | rfl | omega

/-- The spokes of a perfect matching avoid the ends of its rim edges. -/
theorem spoke_avoids {π : Equiv.Perm (Fin n)} {M : Finset (PEdge n)}
    (hM : (permGraph π).IsPerfectMatching M) {b : Bool} {i : Fin n}
    (hi : (Sum.inl (b, i) : PEdge n) ∈ M) :
    spokeAt π (b, i) ∉ spokes M ∧ spokeAt π (b, finRotate n i) ∉ spokes M := by
  have h1 := hM (b, i)
  have h2 := hM (b, finRotate n i)
  rw [Cover.degreeIn_perm] at h1 h2
  rw [Equiv.symm_apply_apply] at h2
  have h3 := Cover.ind_eq_one.2 hi
  simp only [Cover.mem_spokes, ← Cover.ind_eq_one]
  omega

theorem rim_total (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {M : Finset (PEdge n)}
    (hM : (permGraph π).IsPerfectMatching M) {r : Bool × Fin n} (hr : r ∈ rims M) :
    es π (.inl r) * ∏ x ∈ spokes M, (ec π (.inl r) (.inr x) * ec π (.inr x) (.inl r)) = 1 := by
  obtain ⟨b, i⟩ := r
  have hr' : (Sum.inl (b, i) : PEdge n) ∈ M := by simpa [rims] using hr
  have ha := spoke_avoids hM hr'
  have hi := i.isLt
  by_cases h : i.val + 1 = n
  · have h1 : 1 < n := by
      by_contra h1
      have e : finRotate n i = i := Fin.ext (by rw [rot_val]; split_ifs; omega)
      have h2 := hM (b, i)
      have h3 := Cover.ind_eq_one.2 hr'
      rw [Cover.degreeIn_perm, (Equiv.symm_apply_eq _).2 e.symm] at h2
      omega
    obtain ⟨h2, h3⟩ := rim_wrap π h1 b i h
    rw [h2, Finset.prod_congr rfl fun x hx ↦ h3 x (fun e ↦ ha.1 (e ▸ hx)) fun e ↦ ha.2 (e ▸ hx),
      Finset.prod_const, Odd.neg_one_pow (Nat.odd_iff.2 (Cover.spokes_odd hM hn))]
    rfl
  · obtain ⟨h2, h3⟩ := rim_inner π b i h
    rw [h2, Finset.prod_congr rfl fun x _ ↦ h3 x]
    simp

/-- **The sign of a perfect matching of the model.** -/
theorem msign_perm (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {M : Finset (PEdge n)}
    (hM : (permGraph π).IsPerfectMatching M) :
    msign (permGraph π) (fun v ↦ (numb n v).val) M = (-1) ^ asc π (spokes M) := by
  change (∏ e ∈ M, es π e) * ∏ e ∈ M, ∏ e' ∈ M, ec π e e' = _
  have h1 := Finset.prod_congr rfl fun r (hr : r ∈ rims M) ↦ rim_total hn hM hr
  rw [Finset.prod_mul_distrib, Finset.prod_const_one] at h1
  simp only [Finset.prod_mul_distrib] at h1
  rw [Finset.prod_comm (f := fun r x ↦ ec π (.inr x) (.inl r))] at h1
  simp only [prod_split M, Finset.prod_mul_distrib, es_spoke, ec_rims, ec_spokes,
    Finset.prod_const_one, one_mul, mul_one]
  rw [prod_ite_neg _ fun x y ↦ x < y ∧ π x < π y, ← mul_assoc, ← mul_assoc, mul_assoc _ _
    (∏ x ∈ spokes M, ∏ r ∈ rims M, ec π (.inr x) (.inl r)), h1, one_mul]
  rfl

end Sign
end PfaffianPermutation
end GraphPuzzles
