module

public import GraphPuzzles.CompatibleDecompositions.AlignedCx

@[expose] public section

/-!
# Slice forms of a cocycle on an aligned cycle (Sections 4 and 5)

Let `ψ` be a cocycle of `𝒞_C` (a linear form vanishing on `∂(𝒞_C)`) for an aligned cycle with
all functionals equal to `χ = c`.  For a placement-like set of positions with kernel vectors on
a set `R` of singletons, the *slice form* at a position `i` is `y ↦ ψ(y_i ∧ κ)`.

* `transfer_mem`: the chains `p_i ∧ p⋆_j ∧ κ` of the transfer identity lie in `𝒞_C` when the
  only consecutive selected positions are `i, j` and there is no triple.
* `slice_K`: if `j` is a neighbour of `i` outside the placement, then on `K` the slice form at
  `i` is a multiple of `Φ` (**Lemma 5.1** applied to the pair of slice forms related by the
  transfer identity (4.1)); in the normalised form `f(k) = f(w) Φ(k)` with `Φ(w) = 1`.
* small helpers for products at two and three positions (`a2`, `vz_pair`, `bd_three`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions
namespace Aligned

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
variable {n : ℕ} [NeZero n]

/-- Two-slot assignment: `x` at `i`, `y` elsewhere. -/
def a2 (i : ZMod n) (x y : Fin 3 → F) : ZMod n → Fin 3 → F := Function.update (fun _ ↦ y) i x

@[simp] theorem a2_self (i : ZMod n) (x y : Fin 3 → F) : a2 i x y i = x := by simp [a2]

theorem a2_ne {i t : ZMod n} (h : t ≠ i) (x y : Fin 3 → F) : a2 i x y t = y := by
  simp [a2, Function.update_of_ne h]

section Label

variable {e : ZMod n → α} (he : Function.Injective e)
include he

theorem vz_pair {i j : ZMod n} (hij : i ≠ j) (u : ZMod n → Fin 3 → F) :
    vz (F := F) e {i, j} u = vz e {i, j} (a2 i (u i) (u j)) := by
  apply vz_congr he
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · simp
  · rw [Finset.mem_singleton] at ht; subst ht; rw [a2_ne (Ne.symm hij)]

theorem vz_pair_swap {i j : ZMod n} (hij : i ≠ j) (x y : Fin 3 → F) :
    vz (F := F) e {i, j} (a2 i x y) = vz e {j, i} (a2 j y x) := by
  rw [Finset.pair_comm, vz_pair he (Ne.symm hij), vz_pair he (Ne.symm hij) (a2 j y x)]
  simp [a2_ne hij, a2_ne (Ne.symm hij)]

theorem vz_pair_eq {i j : ZMod n} (hij : i ≠ j) (u : ZMod n → Fin 3 → F) {x y : Fin 3 → F}
    (hx : u i = x) (hy : u j = y) : vz (F := F) e {i, j} u = vz e {i, j} (a2 i x y) := by
  rw [vz_pair he hij, hx, hy]

/-- A three-position boundary with unit coefficients. -/
theorem bd_three {χ : Fnl F α} {c : Fin 3 → F} (hχ : ∀ t, χ (e t) = c) {a b d : ZMod n}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (u : ZMod n → Fin 3 → F)
    (hu : ∀ t, ev c (u t) = 1) :
    bd χ (vz e {a, b, d} u) = vz e {b, d} u + vz e {a, d} u + vz e {a, b} u := by
  rw [bd_vz he, Finset.sum_insert (by simp [hab, had]), Finset.sum_insert (by simp [hbd]),
    Finset.sum_singleton]
  simp only [hχ, hu, one_smul]
  have e1 : ({a, b, d} : Finset (ZMod n)).erase a = {b, d} :=
    Finset.erase_insert (by simp [hab, had])
  have e2 : ({a, b, d} : Finset (ZMod n)).erase b = {a, d} := by
    rw [Finset.erase_insert_of_ne hab, Finset.erase_insert (by simp [hbd])]
  have e3 : ({a, b, d} : Finset (ZMod n)).erase d = {a, b} := by
    rw [Finset.erase_insert_of_ne had, Finset.erase_insert_of_ne hbd, Finset.erase_singleton,
      Finset.insert_empty]
  rw [e1, e2, e3, add_assoc]

omit he in
theorem vw_smul_each (I : Finset α) (s : α → F) (v : α → Fin 3 → F) :
    vw I (fun i ↦ s i • v i) = (∏ i ∈ I, s i) • vw I v := by
  funext m
  simp only [vw, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases m i <;> simp
  · simp

theorem vz_smul_each (S : Finset (ZMod n)) (s : ZMod n → F) (v : ZMod n → Fin 3 → F) :
    vz e S (fun t ↦ s t • v t) = (∏ t ∈ S, s t) • vz e S v := by
  rw [vz, vw_smul_each, Finset.prod_image (fun x _ y _ h ↦ he h)]
  simp only [invFun_e he]
  rfl

theorem vz_vv_mem {adj : α → α → Prop} {V : Finset α} (L : CycLabel adj V n) (hLe : L.e = e)
    (c : Fin 3 → F) {S : Finset (ZMod n)} {Q : ZMod n → Palette} (hQ : ZFace S Q)
    (hcard : 2 * S.card ≤ n + 1) :
    vz e S (fun t ↦ vv c (Q t)) ∈ (oddSp adj V : Submodule F (Ch F α)) := by
  simp only [vv]
  rw [vz_smul_each he S (fun t ↦ (ev c (pc (Q t)))⁻¹) (fun t ↦ pc (Q t))]
  exact smul_mem _ _ (vz_mem_oddSp he L hLe hQ hcard)

/-! ### The chains of the transfer identity -/

omit he in
/-- A face check: the only consecutive selected positions are `i` and `j`, and no position has
both neighbours selected. -/
theorem zface_dimer {S : Finset (ZMod n)} {i j : ZMod n}
    (hpairs : ∀ a ∈ S, a + 1 ∈ S → (a = i ∧ a + 1 = j) ∨ (a = j ∧ a + 1 = i))
    (hcent : ∀ b ∈ S, b - 1 ∈ S → b + 1 ∈ S → False) {Q : ZMod n → Palette}
    (hQ : Q j = (Q i).compl) : ZFace S Q := by
  refine ⟨fun a ha ha1 ↦ ?_, fun b hb _ _ h1 h2 _ _ ↦ absurd (hcent b hb h1 h2) id⟩
  rcases hpairs a ha ha1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [h, hQ]
  · rw [h, hQ, Palette.compl_compl]

/-- The positions of a transfer chain: a dimer `{i, j}` of consecutive positions and the
singletons `R`, with no further consecutive selected positions, no triple, and at most `m + 1`
positions. -/
abbrev DimerShape (R : Finset (ZMod n)) (i j : ZMod n) : Prop :=
  i ∉ R ∧ j ∉ R ∧ i ≠ j ∧
  (∀ a ∈ insert i (insert j R), a + 1 ∈ insert i (insert j R) →
      (a = i ∧ a + 1 = j) ∨ (a = j ∧ a + 1 = i)) ∧
  (∀ b ∈ insert i (insert j R), b - 1 ∈ insert i (insert j R) →
      b + 1 ∈ insert i (insert j R) → False) ∧
  2 * (insert i (insert j R)).card ≤ n + 1

theorem transfer_mem {adj : α → α → Prop} {V : Finset α} (L : CycLabel adj V n) (hLe : L.e = e)
    {R : Finset (ZMod n)} {i j : ZMod n} (hs : DimerShape R i j)
    (v : ZMod n → Fin 3 → F) (p : Palette) :
    vz e (insert i (insert j R)) (Function.update (Function.update v i (pc p)) j (pc p.compl))
      ∈ (oddSp adj V : Submodule F (Ch F α)) := by
  obtain ⟨hi, hj, hij, hpairs, hcent, hcard⟩ := hs
  apply vz_mem_of_free he _ R (by intro t ht; simp [ht])
  intro r
  set Q : ZMod n → Palette := fun t ↦ if t ∈ R then ePal (r t) else if t = j then p.compl else p
  have hQ : vz (F := F) e (insert i (insert j R)) (fun t ↦ if t ∈ R then pc (ePal (r t)) else
      Function.update (Function.update v i (pc p)) j (pc p.compl) t) =
      vz e (insert i (insert j R)) (fun t ↦ pc (Q t)) := by
    apply vz_congr he
    intro t ht
    simp only [Q]
    by_cases htR : t ∈ R
    · simp [htR]
    · simp only [htR, ite_false]
      by_cases htj : t = j
      · subst htj; simp
      · have hti : t = i := by
          rcases Finset.mem_insert.mp ht with h | h
          · exact h
          · rcases Finset.mem_insert.mp h with h' | h'
            · exact absurd h' htj
            · exact absurd h' htR
        subst hti
        simp [htj]
  rw [hQ]
  refine vz_mem_oddSp he L hLe (zface_dimer hpairs hcent ?_) hcard
  simp [Q, hi, hj, hij]

variable [CharP F 2]

/-- **Lemma 5.1** for a slice form: if `j` is a neighbour of `i` and the positions of `R` carry
kernel vectors, the slice form at `i` restricted to `K` is a multiple of `Φ|_K`; normalised by a
vector `w ∈ K` with `Φ(w) = 1`. -/
theorem slice_K {adj : α → α → Prop} {V : Finset α} (L : CycLabel adj V n) (hLe : L.e = e)
    {χ : Fnl F α} {c : Fin 3 → F} (hc : Full c) (hχ : ∀ t, χ (e t) = c)
    (ψ : Ch F α →ₗ[F] F) (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0)
    {R : Finset (ZMod n)} {i j : ZMod n} (hs : DimerShape R i j)
    (v : ZMod n → Fin 3 → F) (hv : ∀ t ∈ R, ev c (v t) = 0)
    {w k : Fin 3 → F} (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) (hk : ev c k = 0) :
    ψ (vz e (insert i R) (Function.update v i k)) =
      ψ (vz e (insert i R) (Function.update v i w)) * ev (phi c) k := by
  have htr := fun p ↦ transfer he hχ ψ hψ hs.1 hs.2.1 hs.2.2.1 v hv p
    (transfer_mem he L hLe hs v p)
  exact slice_line hc (ψ ∘ₗ vzLin he (Finset.mem_insert_self i R) v)
    (ψ ∘ₗ vzLin he (Finset.mem_insert_self j R) v) htr hw hw1 hk

/-- Lemma 5.1 for a pair of slice forms: when `j` is a neighbour of `i` and the positions of `R`
carry kernel vectors, the slice forms at `i` and at `j` take the same value at `w`. -/
theorem slice_K_same {adj : α → α → Prop} {V : Finset α} (L : CycLabel adj V n) (hLe : L.e = e)
    {χ : Fnl F α} {c : Fin 3 → F} (hc : Full c) (hχ : ∀ t, χ (e t) = c)
    (ψ : Ch F α →ₗ[F] F) (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0)
    {R : Finset (ZMod n)} {i j : ZMod n} (hs : DimerShape R i j)
    (v : ZMod n → Fin 3 → F) (hv : ∀ t ∈ R, ev c (v t) = 0)
    {w : Fin 3 → F} (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) :
    ψ (vz e (insert i R) (Function.update v i w)) =
      ψ (vz e (insert j R) (Function.update v j w)) := by
  have htr := fun p ↦ transfer he hχ ψ hψ hs.1 hs.2.1 hs.2.2.1 v hv p
    (transfer_mem he L hLe hs v p)
  exact slice_same hc (ψ ∘ₗ vzLin he (Finset.mem_insert_self i R) v)
    (ψ ∘ₗ vzLin he (Finset.mem_insert_self j R) v) htr hw hw1

/-- Products over equal sets with assignments agreeing on the set are equal. -/
theorem vz_eq_of {S S' : Finset (ZMod n)} (hS : S = S') {u u' : ZMod n → Fin 3 → F}
    (hu : ∀ t ∈ S', u t = u' t) : vz (F := F) e S u = vz e S' u' := by
  subst hS; exact vz_congr he hu

/-- The unit-coefficient boundary. -/
theorem bd_unit {χ : Fnl F α} {c : Fin 3 → F} (hχ : ∀ t, χ (e t) = c) (S : Finset (ZMod n))
    (u : ZMod n → Fin 3 → F) (hu : ∀ t ∈ S, ev c (u t) = 1) :
    bd χ (vz e S u) = ∑ t ∈ S, vz e (S.erase t) u := by
  rw [bd_vz he]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [hχ, hu t ht, one_smul]

end Label

end Aligned
end CompatibleDecompositions
end GraphPuzzles
