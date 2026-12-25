module

public import GraphPuzzles.CompatibleDecompositions.OddFull

@[expose] public section

/-!
# The space `V_*` and Proposition 4.1 (`prop:odd-local`)

Assume (A): `H_m(X') ≠ 0` with `6m < W_C`; then all positions are full (Lemma 4.3).  For a
function `ρ` on the six palettes, `C.InV χ ψ a ρ` says `[ρ] ∈ V_a`: up to a constant, `ρ` is
`f_a / χ_a` for a slice form `f_a(x) = ψ(x ∧ κ)` with `κ` a cycle of degree `m-1` of the path
`C - {a-1, a, a+1}` (multiplied out, since `χ_a` does not vanish on palettes).

* `inV_step`: `[ρ] ∈ V_a ⇒ [ρ⋆] ∈ V_{a-1}` (the transfer identity (4.1) for the move
  `a → a-1`, after the Claim has moved `κ` onto kernel products on `plcR (a-2)`);
* `inV_all`: hence `[ρ] ∈ V_a` for every `a`, since `n` is odd;
* `inV_start`: a nonconstant `ρ` with `[ρ] ∈ V_1` (from the kernel product of Lemma 4.2);
* `prop_odd_local`: **Proposition 4.1**, with `aligned_of_ratio` for the last step.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α] [CharP F 2]
  (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} {m : ℕ}

namespace OddCyc

variable (C : OddCyc adj V m)

/-- `[ρ] ∈ V_a`. -/
def InV (ψ : Ch F α →ₗ[F] F) (a : ZMod (2 * m + 1)) (ρ : Palette → F) : Prop :=
  ∃ κ ∈ (cfgSp adj (C.Pset a) : Submodule F (Ch F α)), IsHom (m - 1) κ ∧ bd χ κ = 0 ∧
    ∃ t : F, ∀ p : Palette,
      ρ p * ev (χ (C.e a)) (pc p) = ev (sl ψ (C.e a) κ) (pc p) + t * ev (χ (C.e a)) (pc p)

/-- `[ρ] ∈ V_a` implies `[ρ⋆] ∈ V_{a-1}`. -/
theorem inV_step (hm : 2 ≤ m) {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ)
    (hfull : ∀ u ∈ V, IsFull (χ u)) {a : ZMod (2 * m + 1)} {ρ : Palette → F}
    (h : C.InV χ ψ a ρ) : C.InV χ ψ (a - 1) (fun p ↦ ρ p.compl) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨κ, hκ, hκh, hκc, t, ht⟩ := h
  have h2 : ∀ u ∈ C.Pset a, 2 ≤ twt (χ u) := fun u hu ↦ by
    rw [twt_of_isFull (hfull u (C.Pset_subset a hu))]; omega
  obtain ⟨κ', hκ', s, hsl⟩ := C.claim_transport χ hm hψ a h2 hκ hκh hκc
  have f1 : C.pt (a - 2) 1 = C.e (a - 1) := C.pt_eq_e _ _ (by push_cast; ring)
  have f2 : C.pt (a - 2) 2 = C.e a := C.pt_eq_e _ _ (by push_cast; ring)
  have Fr := C.mvFrame hm1 (a - 2)
  rw [f1, f2] at Fr
  have hT := transfer hψ Fr hκ'
  obtain ⟨hZ, hh, hc⟩ := C.ker_mem_path hm1 χ (C.plcR_sub_Pset_one (a - 2)) hκ'
  rw [show a - 2 + 1 = a - 1 by ring] at hZ
  refine ⟨κ', hZ, hh, hc, s + t, fun p ↦ ?_⟩
  show ρ p.compl * ev (χ (C.e (a - 1))) (pc p) = _
  have hA := hfull _ (C.mem a) p.compl
  have h1 := ht p.compl
  rw [hsl, oddEv_add_left, oddEv_smul_left] at h1
  have h3 := hT p.compl
  rw [Palette.compl_compl] at h3
  apply mul_left_cancel₀ hA
  linear_combination (ev (χ (C.e (a - 1))) (pc p)) * h1 + h3

theorem inV_two (hm : 2 ≤ m) {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ)
    (hfull : ∀ u ∈ V, IsFull (χ u)) {a : ZMod (2 * m + 1)} {ρ : Palette → F}
    (h : C.InV χ ψ a ρ) : C.InV χ ψ (a - 2) ρ := by
  have := C.inV_step χ hm hψ hfull (C.inV_step χ hm hψ hfull h)
  rw [show a - 1 - 1 = a - 2 by ring] at this
  simpa only [Palette.compl_compl] using this

/-- All the spaces `V_a` contain `[ρ]` once one of them does (`n` is odd). -/
theorem inV_all (hm : 2 ≤ m) {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ)
    (hfull : ∀ u ∈ V, IsFull (χ u)) {a : ZMod (2 * m + 1)} {ρ : Palette → F}
    (h : C.InV χ ψ a ρ) (b : ZMod (2 * m + 1)) : C.InV χ ψ b ρ := by
  obtain ⟨k, hk⟩ := OddCyc.exists_two_mul b a
  have hall : ∀ k : ℕ, C.InV χ ψ (a - ((2 * k : ℕ) : ZMod (2 * m + 1))) ρ := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have := C.inV_two χ hm hψ hfull ih
      rw [show a - ((2 * k : ℕ) : ZMod (2 * m + 1)) - 2 =
        a - ((2 * (k + 1) : ℕ) : ZMod (2 * m + 1)) by push_cast; ring] at this
      exact this
  have := hall k
  rwa [show a - ((2 * k : ℕ) : ZMod (2 * m + 1)) = b by rw [hk]; ring] at this

/-- A nonconstant `ρ` with `[ρ] ∈ V_1`, from a kernel product on `{1, 3, …, 2m-1}` on which `ψ`
is nonzero. -/
theorem inV_start (hm : 2 ≤ m) {ψ : Ch F α →ₗ[F] F} (hfull : ∀ u ∈ V, IsFull (χ u))
    (hnz : NZ χ ψ (C.plc (-1))) : ∃ ρ : Palette → F, C.InV χ ψ 1 ρ ∧ ∃ p q, ρ p ≠ ρ q := by
  have hm1 : 1 ≤ m := by omega
  rw [C.plc_eq_insert hm1] at hnz
  obtain ⟨v, hv, hne⟩ := hnz
  have e2 : C.pt (-1) 2 = C.e 1 := C.pt_eq_e _ _ (by push_cast; ring)
  have hκ : vwedge (C.plcR (-1)) v ∈ kerSp χ (C.plcR (-1)) :=
    vwedge_mem_kerSp fun t ht ↦ hv t (mem_insert_of_mem ht)
  obtain ⟨hZ, hh, hc⟩ := C.ker_mem_path hm1 χ (C.plcR_sub_Pset_two (-1)) hκ
  rw [show (-1 : ZMod (2 * m + 1)) + 2 = 1 by ring] at hZ
  have hχ := hfull _ (C.mem 1)
  refine ⟨fun p ↦ ev (sl ψ (C.e 1) (vwedge (C.plcR (-1)) v)) (pc p) / ev (χ (C.e 1)) (pc p),
    ⟨_, hZ, hh, hc, 0, fun p ↦ ?_⟩, ?_⟩
  · rw [div_mul_cancel₀ _ (hχ p), zero_mul, add_zero]
  · by_contra H
    push Not at H
    apply hne
    rw [psi_vwedge_insert ψ (C.pt2_notMem_plcR (-1)), e2]
    have hsl : sl ψ (C.e 1) (vwedge (C.plcR (-1)) v) =
        (sl ψ (C.e 1) (vwedge (C.plcR (-1)) v) 0 / χ (C.e 1) 0) • χ (C.e 1) := by
      funext k
      have := H (ePal k) (ePal 0)
      rw [div_eq_iff (hχ _)] at this
      simp only [ev_ePal] at this
      simpa only [Pi.smul_apply, smul_eq_mul] using this
    rw [hsl, oddEv_smul_left, ← e2, hv _ (mem_insert_self _ _), mul_zero]

end OddCyc

/-- **Proposition 4.1** (`prop:odd-local`).  Let `C` be an odd cycle of length `n = 2m+1 ≥ 5`.
If `H_j(𝒞_C) ≠ 0` for some `j < W_C/6`, then `j = m`, every position is full, and the
functionals `χ_i` are proportional. -/
theorem prop_odd_local (hC : IsCyc adj V) (hV : V.card = 2 * m + 1) (hm : 2 ≤ m) (j : ℕ)
    (hj : 6 * j < ∑ i ∈ V, twt (χ i)) :
    ExactRel χ (oddSp adj V m) ⊥ j ∨
      (j = m ∧ (∀ i ∈ V, IsFull (χ i)) ∧ ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c) := by
  have hle := sum_twt_le χ V
  by_cases hE : ExactRel χ (cfg3Sp adj V) ⊥ j
  · exact Or.inl (exactRel_oddSp_of (by omega) hE)
  right
  have hfull := lem_all_full χ hC hV hm hj hE
  obtain ⟨s, hs⟩ : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨a0, b0, M0, -, hnd0, hV0, hadj0⟩ := hC s hs
  obtain ⟨C0, -, -⟩ := IsCyc.exists_oddCyc (m := m) hnd0 hV0 hV hadj0
  obtain ⟨hjm, -⟩ := lem_odd_rep_deg χ C0 hC hm hj hE
  rw [hjm] at hj hE
  refine ⟨hjm, hfull, ?_⟩
  obtain ⟨s0, hs0, hmin⟩ := V.exists_min_image (fun i ↦ twt (χ i)) ⟨s, hs⟩
  obtain ⟨ψ, hψ, C, -, hnz⟩ := odd_setup χ hC hV hm hj hE hs0 hmin
  obtain ⟨ρ, hρ, hnc⟩ := C.inV_start χ hm hfull hnz
  refine aligned_of_ratio ⟨s, hs⟩ χ hfull ρ (fun i hi ↦ ?_) hnc
  obtain ⟨b, rfl⟩ := C.surj i hi
  obtain ⟨κ, -, -, -, t, ht⟩ := C.inV_all χ hm hψ hfull hρ b
  exact ⟨sl ψ (C.e b) κ + t • χ (C.e b), fun p ↦ by rw [ht p, oddEv_add_left, oddEv_smul_left]⟩

/-- **Proposition 4.1**, as a bound: either `𝒞_C` is exact below `W_C/6`, or all positions are
full, the `χ_i` are proportional, and `𝒞_C` is exact below `m`. -/
theorem prop_odd_local_bound (hC : IsCyc adj V) (hV : V.card = 2 * m + 1) (hm : 2 ≤ m) :
    Bound χ (oddSp adj V m) ⊥ (∑ i ∈ V, twt (χ i)) ∨
      ((∀ i ∈ V, IsFull (χ i)) ∧ (∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c) ∧
        Bound χ (oddSp adj V m) ⊥ (6 * m)) := by
  by_cases hfa : (∀ i ∈ V, IsFull (χ i)) ∧ ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c
  · right
    refine ⟨hfa.1, hfa.2, fun j hj ↦ ?_⟩
    have hW : ∑ i ∈ V, twt (χ i) = 3 * V.card := by
      rw [sum_congr rfl fun i hi ↦ twt_of_isFull (hfa.1 i hi), sum_const, smul_eq_mul, mul_comm]
    rcases prop_odd_local χ hC hV hm j (by omega) with h | h
    · exact h
    · omega
  · left
    intro j hj
    rcases prop_odd_local χ hC hV hm j hj with h | h
    · exact h
    · exact absurd ⟨h.2.1, h.2.2⟩ hfa

end CompatibleDecompositions
end GraphPuzzles
