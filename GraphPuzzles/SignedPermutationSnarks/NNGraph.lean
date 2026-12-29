module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Both rims negative: the subdivided weighted graph

`gw s t wt` is the weight function of a weighted multigraph with ends `s`, `t`. The graph `H` of
the proof of Proposition 2.4 has the vertices `HV p` (the vertices of the model display and one
vertex for every positive spoke) and is given by `hs`, `ht`, `hwt`; its weighted degrees are `4`,
and every odd set of vertices has a boundary of weight at least `4`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace NN

open LoopMultigraph SignedFlowSix RemovableCircuits

section Generic

variable {W K : Type} [Fintype W] [DecidableEq W] [Fintype K] (s t : K → W) (wt : K → ℕ)

/-- The weight function of a weighted multigraph. -/
def gw (a b : W) : ℕ :=
  ∑ e, wt e * ((if s e = a ∧ t e = b then 1 else 0) + (if s e = b ∧ t e = a then 1 else 0))

omit [Fintype W] in
theorem gw_symm (a b : W) : gw s t wt a b = gw s t wt b a :=
  Finset.sum_congr rfl fun e _ ↦ by rw [add_comm]

omit [Fintype W] in
theorem gw_pos {a b : W} :
    0 < gw s t wt a b ↔ ∃ e, 0 < wt e ∧ ((s e = a ∧ t e = b) ∨ (s e = b ∧ t e = a)) := by
  unfold gw
  rw [Finset.sum_pos_iff]
  refine exists_congr fun e ↦ ?_
  by_cases h1 : s e = a ∧ t e = b <;> by_cases h2 : s e = b ∧ t e = a <;> simp [h1, h2]

omit [Fintype W] in
theorem sum_gw (X Y : Finset W) :
    ∑ a ∈ X, ∑ b ∈ Y, gw s t wt a b =
      ∑ e, wt e * ((if s e ∈ X ∧ t e ∈ Y then 1 else 0) +
        (if s e ∈ Y ∧ t e ∈ X then 1 else 0)) := by
  have key : ∀ (X Y : Finset W) (u v : W),
      ∑ a ∈ X, ∑ b ∈ Y, (if u = a ∧ v = b then 1 else 0) = if u ∈ X ∧ v ∈ Y then 1 else 0 := by
    intro X Y u v
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq]
  unfold gw
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [key X Y, Finset.sum_comm, key Y X]

theorem deg_gw (a : W) :
    ∑ b, gw s t wt a b =
      ∑ e, wt e * ((if s e = a then 1 else 0) + (if t e = a then 1 else 0)) := by
  have := sum_gw s t wt {a} Finset.univ
  simpa using this

theorem even_boundary {d : ℕ} (hd : Even d) (hdeg : ∀ a, ∑ b, gw s t wt a b = d) (X : Finset W) :
    Even (∑ a ∈ X, ∑ b ∈ Xᶜ, gw s t wt a b) := by
  have h1 : ∑ a ∈ X, ∑ b ∈ X, gw s t wt a b + ∑ a ∈ X, ∑ b ∈ Xᶜ, gw s t wt a b = X.card * d := by
    rw [← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_add_sum_compl, hdeg]
  have h2 : Even (∑ a ∈ X, ∑ b ∈ X, gw s t wt a b) := by
    rw [sum_gw]
    refine Finset.even_sum _ fun e _ ↦ Even.mul_left ?_ _
    by_cases h : s e ∈ X ∧ t e ∈ X <;> simp [h]
  have h3 : Even (X.card * d) := hd.mul_left _
  rw [← h1] at h3
  exact (Nat.even_add.1 h3).1 h2

end Generic

variable {n : ℕ}

/-- The vertices of `H`. -/
abbrev HV (p : Fin n → Bool) : Type := (Bool × Fin n) ⊕ {i : Fin n // p i = true}

/-- The edges of `H`: the rim edges and two parts of every spoke. The second part of a negative
spoke is a loop of weight `0`. -/
abbrev HE (n : ℕ) : Type := (Bool × Fin n) ⊕ (Fin n ⊕ Fin n)

/-- The second end of the first part of the spoke `i`. -/
def mid (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (i : Fin n) : HV p :=
  if h : p i = true then .inr ⟨i, h⟩ else .inl (true, π i)

/-- First ends. -/
def hs (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) : HE n → HV p
  | .inl v => .inl v
  | .inr (.inl i) => .inl (false, i)
  | .inr (.inr i) => mid π p i

/-- Second ends. -/
def ht (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) : HE n → HV p
  | .inl v => .inl (v.1, finRotate n v.2)
  | .inr (.inl i) => mid π p i
  | .inr (.inr i) => .inl (true, π i)

/-- Weights. -/
def hwt (p : Fin n → Bool) : HE n → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr i) => if p i then 2 else 0

/-- The weight function of `H`. -/
abbrev hw (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) : HV p → HV p → ℕ :=
  gw (hs π p) (ht π p) (hwt p)

theorem hw_deg (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (a : HV p) :
    ∑ b, hw π p a b = 4 := by
  have h2 : ∀ i j : Fin n, finRotate n j = i ↔ j = (finRotate n).symm i := fun i j ↦
    (Equiv.eq_symm_apply _).symm
  have h3 : ∀ i j : Fin n, π j = i ↔ j = π.symm i := fun i j ↦ (Equiv.eq_symm_apply _).symm
  rw [deg_gw, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  obtain ⟨b, i⟩ | ⟨t, ht'⟩ := a
  · have hrim : ∑ v : Bool × Fin n, hwt p (.inl v) *
        ((if hs π p (.inl v) = .inl (b, i) then 1 else 0) +
          (if ht π p (.inl v) = .inl (b, i) then 1 else 0)) = 2 := by
      rw [Fintype.sum_prod_type]
      cases b <;> simp [hs, ht, hwt, Finset.sum_add_distrib, h2, Finset.filter_eq', -finRotate_apply,
        -finRotate_symm_apply]
    rw [hrim]
    have hsp : ∀ j : Fin n, hwt p (.inr (.inl j)) *
        ((if hs π p (.inr (.inl j)) = .inl (b, i) then 1 else 0) +
          (if ht π p (.inr (.inl j)) = .inl (b, i) then 1 else 0)) +
        hwt p (.inr (.inr j)) *
        ((if hs π p (.inr (.inr j)) = .inl (b, i) then 1 else 0) +
          (if ht π p (.inr (.inr j)) = .inl (b, i) then 1 else 0)) =
        if j = (if b then π.symm i else i) then 2 else 0 := by
      intro j
      cases b <;> cases hp : p j <;> simp [hs, ht, hwt, mid, hp, h3]
    rw [Finset.sum_congr rfl fun j _ ↦ hsp j]
    simp
  · have hrim : ∑ v : Bool × Fin n, hwt p (.inl v) *
        ((if hs π p (.inl v) = .inr ⟨t, ht'⟩ then 1 else 0) +
          (if ht π p (.inl v) = .inr ⟨t, ht'⟩ then 1 else 0)) = 0 := by
      simp [hs, ht]
    rw [hrim]
    have hsp : ∀ j : Fin n, hwt p (.inr (.inl j)) *
        ((if hs π p (.inr (.inl j)) = .inr ⟨t, ht'⟩ then 1 else 0) +
          (if ht π p (.inr (.inl j)) = .inr ⟨t, ht'⟩ then 1 else 0)) +
        hwt p (.inr (.inr j)) *
        ((if hs π p (.inr (.inr j)) = .inr ⟨t, ht'⟩ then 1 else 0) +
          (if ht π p (.inr (.inr j)) = .inr ⟨t, ht'⟩ then 1 else 0)) =
        if j = t then 4 else 0 := by
      intro j
      by_cases hj : j = t
      · subst hj
        simp [hs, ht, hwt, mid, ht']
      · cases hp : p j <;> simp [hs, ht, hwt, mid, hp, hj]
    rw [Finset.sum_congr rfl fun j _ ↦ hsp j]
    simp

/-- The indicator of the edges which leave `X`. -/
def crs {W : Type} [DecidableEq W] (X : Finset W) (a b : W) : ℕ :=
  if (a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X) then 1 else 0

theorem boundary_eq (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (X : Finset (HV p)) :
    ∑ a ∈ X, ∑ b ∈ Xᶜ, hw π p a b =
      ∑ v : Bool × Fin n, crs X (.inl v) (.inl (v.1, finRotate n v.2)) +
      ∑ i : Fin n, (2 * crs X (.inl (false, i)) (mid π p i) +
        (if p i then 2 else 0) * crs X (mid π p i) (.inl (true, π i))) := by
  have h : ∀ e, hwt p e * ((if hs π p e ∈ X ∧ ht π p e ∈ Xᶜ then 1 else 0) +
      (if hs π p e ∈ Xᶜ ∧ ht π p e ∈ X then 1 else 0)) =
      hwt p e * crs X (hs π p e) (ht π p e) := by
    intro e
    unfold crs
    by_cases h1 : hs π p e ∈ X <;> by_cases h2 : ht π p e ∈ X <;> simp [h1, h2]
  rw [sum_gw, Finset.sum_congr rfl fun e _ ↦ h e, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  simp [hs, ht, hwt]

/-- Every edge of the model which leaves the set of vertices of the model in `X` gives an edge
of `H` which leaves `X`. -/
theorem cut_le_boundary (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (X : Finset (HV p)) :
    (cutEdges (permGraph π) (Finset.univ.filter fun v ↦ (.inl v : HV p) ∈ X)).card ≤
      ∑ a ∈ X, ∑ b ∈ Xᶜ, hw π p a b := by
  rw [boundary_eq, cutEdges, Finset.card_filter, Fintype.sum_sum_type]
  refine Nat.add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
  · exact Finset.sum_congr rfl fun v _ ↦ by simp [permGraph, crs]
  · by_cases h1 : (.inl (false, i) : HV p) ∈ X <;> by_cases h2 : (.inl (true, π i) : HV p) ∈ X <;>
      by_cases h3 : mid π p i ∈ X <;> cases hp : p i <;>
      simp [permGraph, crs, h1, h2, h3] <;> simp [mid, hp, h2] at h3

/-- If a subdivision vertex is separated from both ends of its spoke, the boundary has weight at
least `4`. -/
theorem four_le_of_sep (π : Equiv.Perm (Fin n)) (p : Fin n → Bool) (X : Finset (HV p))
    (i : Fin n) (hi : p i = true)
    (h1 : crs X (.inl (false, i)) (.inr ⟨i, hi⟩) = 1)
    (h2 : crs X (.inr ⟨i, hi⟩) (.inl (true, π i)) = 1) :
    4 ≤ ∑ a ∈ X, ∑ b ∈ Xᶜ, hw π p a b := by
  rw [boundary_eq]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hm : mid π p i = .inr ⟨i, hi⟩ := by simp [mid, hi]
  rw [hm, h1, h2]
  simp [hi]

theorem card_HV (p : Fin n → Bool) :
    Fintype.card (HV p) =
      2 * n + ((Finset.univ : Finset (Fin n)).filter fun i ↦ p i = true).card := by
  simp [HV, Fintype.card_subtype]

/-- Odd sets have a boundary of weight at least `4`. -/
theorem hw_boundary (hC : ModelCutStatement) (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (p : Fin n → Bool)
    (hq : Even ((Finset.univ : Finset (Fin n)).filter fun i ↦ p i = true).card)
    (X : Finset (HV p)) (hX : Odd X.card) :
    4 ≤ ∑ a ∈ X, ∑ b ∈ Xᶜ, hw π p a b := by
  by_cases h0 : (Finset.univ.filter fun v ↦ (.inl v : HV p) ∈ X).Nonempty
  · by_cases h1 : (Finset.univ.filter fun v ↦ (.inl v : HV p) ∈ X) = Finset.univ
    · have hall : ∀ v, (.inl v : HV p) ∈ X := fun v ↦ by
        have := Finset.mem_univ v
        rw [← h1] at this
        exact (Finset.mem_filter.1 this).2
      have hcard : Even (Fintype.card (HV p)) := by
        rw [card_HV]
        exact (even_two_mul n).add hq
      have hne : Xᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro h
        rw [Finset.compl_eq_empty_iff] at h
        rw [h, Finset.card_univ] at hX
        exact (Nat.not_even_iff_odd.2 hX) hcard
      obtain ⟨v | ⟨i, hi⟩, ha⟩ := hne
      · exact absurd (hall v) (Finset.mem_compl.1 ha)
      · rw [Finset.mem_compl] at ha
        exact four_le_of_sep π p X i hi (by simp [crs, hall, ha]) (by simp [crs, hall, ha])
    · have h3 := le_trans (hC n π _ hn h0 h1).1 (cut_le_boundary π p X)
      obtain ⟨k, hk⟩ := even_boundary (hs π p) (ht π p) (hwt p) (d := 4) (by decide)
        (hw_deg π p) X
      change 3 ≤ ∑ a ∈ X, ∑ b ∈ Xᶜ, gw (hs π p) (ht π p) (hwt p) a b at h3
      change 4 ≤ ∑ a ∈ X, ∑ b ∈ Xᶜ, gw (hs π p) (ht π p) (hwt p) a b
      omega
  · have hnone : ∀ v, (.inl v : HV p) ∉ X := fun v hv ↦
      h0 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
    obtain ⟨v | ⟨i, hi⟩, ha⟩ := Finset.card_pos.1 hX.pos
    · exact absurd ha (hnone v)
    · exact four_le_of_sep π p X i hi (by simp [crs, hnone, ha]) (by simp [crs, hnone, ha])

end NN
end SignedPermutationSnarks
end GraphPuzzles
