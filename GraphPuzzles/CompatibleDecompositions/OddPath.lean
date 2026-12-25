module

public import GraphPuzzles.CompatibleDecompositions.OddMoves

@[expose] public section

/-!
# Slice forms from cycles of the path `C - {a-1, a, a+1}` (Section 4)

For a position `a` of the odd cycle, `C.fwd a` is the path `a+2, a+3, …, a+2m-1` of the
positions not adjacent to `a`, and `C.Pset a` its set of positions.  A slice form at `a` is
`x ↦ ψ(x ∧ κ)` for a cycle `κ` of degree `m-1` of the path complex.  By the Claim of
Lemma 4.2 (`claim_paths`) every such cycle is homologous to a combination of kernel products on
the placement `{a+2, a+4, …, a+2m-2} = plcR (a-2)`, and the homology changes the slice form by a
multiple of `χ_a` (`claim_transport`).  This replaces the paper's property (ii) of moves and its
argument that `V_i(I)` does not depend on `I`: both say that the slice forms at `i` restricted
to `K_i` do not depend on the placement.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

namespace OddCyc

variable {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m)

theorem pt_eq_e (g : ZMod (2 * m + 1)) (c : ℕ) {k : ZMod (2 * m + 1)}
    (h : g + (c : ZMod (2 * m + 1)) = k) : C.pt g c = C.e k := by
  rw [pt, h]

/-- The path `a+2, a+3, …, a+2m-1`. -/
def fwd (a : ZMod (2 * m + 1)) : List α := arcL (fun k ↦ C.pt a (k + 2)) (2 * m - 2)

/-- The positions of `C - {a-1, a, a+1}`. -/
def Pset (a : ZMod (2 * m + 1)) : Finset α := (range (2 * m - 2)).image fun k ↦ C.pt a (k + 2)

theorem mem_Pset {a : ZMod (2 * m + 1)} {u : α} :
    u ∈ C.Pset a ↔ ∃ k, k < 2 * m - 2 ∧ C.pt a (k + 2) = u := by
  simp [Pset]

theorem fwd_toFinset (a : ZMod (2 * m + 1)) : (C.fwd a).toFinset = C.Pset a := by
  ext u
  simp only [List.mem_toFinset, fwd, mem_arcL, mem_Pset]

theorem fwd_nodup (hm : 1 ≤ m) (a : ZMod (2 * m + 1)) : (C.fwd a).Nodup :=
  nodup_arcL fun i hi j hj e ↦ by
    have := (C.pt_eq_iff a (by omega) (by omega)).mp e
    omega

theorem fwd_length (a : ZMod (2 * m + 1)) : (C.fwd a).length = 2 * (m - 1) := by
  rw [fwd, length_arcL]; omega

theorem adj_iff_fwd (hm : 1 ≤ m) (a : ZMod (2 * m + 1)) {u v : α} (hu : u ∈ C.Pset a)
    (hv : v ∈ C.Pset a) : adj u v ↔ adjL (C.fwd a) u v := by
  obtain ⟨k, hk, rfl⟩ := C.mem_Pset.mp hu
  obtain ⟨l, hl, rfl⟩ := C.mem_Pset.mp hv
  rw [C.adj_pt a (by omega) (by omega), fwd, adjL_arcL]
  constructor
  · rintro (h | h | h | h)
    · refine ⟨k, by omega, Or.inl ⟨rfl, ?_⟩⟩
      show C.pt a (l + 2) = C.pt a (k + 1 + 2)
      congr 1
    · refine ⟨l, by omega, Or.inr ⟨?_, rfl⟩⟩
      show C.pt a (k + 2) = C.pt a (l + 1 + 2)
      congr 1
    · omega
    · omega
  · rintro ⟨i, hi, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · have h1 := (C.pt_eq_iff a (by omega) (by omega)).mp e1
      have h2 := (C.pt_eq_iff a (by omega) (by omega)).mp e2
      omega
    · have h1 := (C.pt_eq_iff a (by omega) (by omega)).mp e1
      have h2 := (C.pt_eq_iff a (by omega) (by omega)).mp e2
      omega

theorem evens_fwd (hm : 1 ≤ m) (a : ZMod (2 * m + 1)) : evens (C.fwd a) = C.plcR (a - 2) := by
  rw [fwd, show 2 * m - 2 = 2 * (m - 1) by omega, evens_arcL]
  ext u
  simp only [mem_image, mem_range, plcR]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    simp only [pt]; congr 1; push_cast; ring
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    simp only [pt]; congr 1; push_cast; ring

theorem Pset_subset (a : ZMod (2 * m + 1)) : C.Pset a ⊆ V := fun u hu ↦ by
  obtain ⟨k, -, rfl⟩ := C.mem_Pset.mp hu
  exact C.pt_mem _ _

theorem e_notMem_Pset (a : ZMod (2 * m + 1)) : C.e a ∉ C.Pset a := by
  rw [mem_Pset]
  rintro ⟨k, hk, e⟩
  rw [← C.pt_zero a] at e
  have := (C.pt_eq_iff a (by omega) (by omega)).mp e
  omega

theorem e_prev_notMem_Pset (a : ZMod (2 * m + 1)) : C.e (a - 1) ∉ C.Pset a := by
  rw [mem_Pset]
  rintro ⟨k, hk, e⟩
  rw [← C.pt_eq_e a (2 * m) (k := a - 1) (by
    have h0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0 ⊢; linear_combination h0)] at e
  have := (C.pt_eq_iff a (by omega) (by omega)).mp e
  omega

theorem e_far_Pset (hm : 1 ≤ m) (a : ZMod (2 * m + 1)) :
    ∀ v ∈ C.Pset a, ¬ adj (C.e a) v ∧ ¬ adj v (C.e a) := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := C.mem_Pset.mp hv
  rw [← C.pt_zero a, C.adj_pt a (by omega) (by omega), C.adj_pt a (by omega) (by omega)]
  omega

theorem plcR_sub_Pset_one (g : ZMod (2 * m + 1)) : C.plcR g ⊆ C.Pset (g + 1) := by
  intro u hu
  obtain ⟨k, hk, rfl⟩ := C.mem_plcR.mp hu
  rw [mem_Pset]
  refine ⟨2 * k + 1, by omega, ?_⟩
  simp only [pt]; congr 1; push_cast; ring

theorem plcR_sub_Pset_two (g : ZMod (2 * m + 1)) : C.plcR g ⊆ C.Pset (g + 2) := by
  intro u hu
  obtain ⟨k, hk, rfl⟩ := C.mem_plcR.mp hu
  rw [mem_Pset]
  refine ⟨2 * k, by omega, ?_⟩
  simp only [pt]; congr 1; push_cast; ring

/-- A kernel product on `plcR g` is a cycle of degree `m-1` of every path containing it. -/
theorem ker_mem_path (hm : 1 ≤ m) (χ : Fnl F α) {g a : ZMod (2 * m + 1)}
    (hsub : C.plcR g ⊆ C.Pset a) {κ : Ch F α} (hκ : κ ∈ kerSp χ (C.plcR g)) :
    κ ∈ (cfgSp adj (C.Pset a) : Submodule F (Ch F α)) ∧ IsHom (m - 1) κ ∧ bd χ κ = 0 := by
  refine ⟨kerSp_le_cfgSp χ hsub (C.mvFrame hm g).ind hκ, ?_, bd_kerSp hκ⟩
  have := (kerSp_le_dsp χ _ hκ : IsDsp (C.plcR g) κ).isHom
  rwa [C.plcR_card hm g] at this

/-- **The Claim of Lemma 4.2 on the path `C - {a-1, a, a+1}`**, read on slice forms at `a`: a
slice form from a cycle of the path agrees, up to a multiple of `χ_a`, with a slice form from a
combination of kernel products on `plcR (a-2) = {a+2, a+4, …, a+2m-2}`. -/
theorem claim_transport [CharP F 2] (χ : Fnl F α) (hm : 2 ≤ m) {ψ : Ch F α →ₗ[F] F}
    (hψ : IsCoc χ adj V ψ) (a : ZMod (2 * m + 1)) (h2 : ∀ u ∈ C.Pset a, 2 ≤ twt (χ u))
    {κ : Ch F α} (hκ : κ ∈ (cfgSp adj (C.Pset a) : Submodule F (Ch F α)))
    (hκh : IsHom (m - 1) κ) (hκc : bd χ κ = 0) :
    ∃ κ' ∈ kerSp χ (C.plcR (a - 2)), ∃ s : F,
      sl ψ (C.e a) κ = sl ψ (C.e a) κ' + s • χ (C.e a) := by
  have hm1 : 1 ≤ m := by omega
  have hL := C.fwd_nodup hm1 a
  have hadj : ∀ u ∈ C.Pset a, ∀ v ∈ C.Pset a, adj u v ↔ adjL (C.fwd a) u v :=
    fun u hu v hv ↦ C.adj_iff_fwd hm1 a hu hv
  have hκ' : κ ∈ (pathCx (C.fwd a) : Submodule F (Ch F α)) := by
    rw [pathCx_eq_cfgSp _ hL, C.fwd_toFinset, ← cfgSp_congr hadj]; exact hκ
  obtain ⟨y, hy, hκy⟩ := claim_paths χ (m - 1) (C.fwd a) (C.fwd_length a) hL
    (fun x hx ↦ h2 x (by rw [← C.fwd_toFinset]; exact List.mem_toFinset.mpr hx)) κ hκ' hκh hκc
  rw [C.evens_fwd hm1] at hκy
  have hy' : y ∈ (cfg3Sp adj (C.Pset a) : Submodule F (Ch F α)) := by
    refine cfg3Sp_le_of_restrict (fun u hu ↦ by rwa [C.fwd_toFinset] at hu)
      (fun u hu v hv h ↦ ?_) hy
    rw [C.fwd_toFinset] at hu hv
    exact (hadj u hu v hv).mp h
  refine ⟨κ - bd χ y, hκy, -(ψ y), ?_⟩
  rw [sl_sub, sl_bd hψ (C.mem a) (C.e_notMem_Pset a) (C.Pset_subset a)
    (C.irrefl hm1 (C.mem a)) (C.e_far_Pset hm1 a) hy', sub_add_cancel]

end OddCyc

end CompatibleDecompositions
end GraphPuzzles
