module

public import GraphPuzzles.CompatibleDecompositions.AlignedLen5
public import GraphPuzzles.CompatibleDecompositions.AlignedLen7
public import GraphPuzzles.CompatibleDecompositions.OddCycle

@[expose] public section

/-!
# Section 5: Propositions 5.2 and 5.3 in the language of Section 4

The final statements use the objects of Section 4 (`OddWeights.lean`, `OddCycle.lean`):
`cfg3Sp adj V` (`X'`), `oddSp adj V m` (`𝒞_C = X'_{≤ m+1}`), `kerSp χ I` (kernel products),
`IsFull`.  An *aligned* odd cycle has all positions full and all functionals proportional to one
`c`.  The hypothesis `hrep` is the conclusion of Lemma 4.2 (`lem:odd-rep`): every cycle of degree
`m` of `X'` is homologous in `X'` to a combination of kernel products on a placement.

* `resc`, `bd_resc`: rescaling the positions, `∂_χ ∘ R_μ = R_μ ∘ ∂_{μχ}`; this reduces
  `χ_i = λ_i c` to `χ_i = c`.
* `exists_cocycle`: a degree-`m` class of `𝒞_C` gives a cocycle of `X'` that is nonzero on a
  kernel product on a placement.
* `prop_len5` (**Proposition 5.2**), `prop_len5_bound` (its "hence `μ(𝒞_C) ≥ 3`"),
  `prop_len7` (**Proposition 5.3**).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions
namespace Aligned

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Rescaling the positions -/

/-- `(R_μ T)(m) = (∏_{i ∈ sel m} μ_i) T(m)`. -/
def resc (μ : α → F) : Ch F α →ₗ[F] Ch F α where
  toFun T m := (∏ i ∈ sel m, μ i) * T m
  map_add' T S := by funext m; simp only [Pi.add_apply, mul_add]
  map_smul' t T := by
    funext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem resc_apply (μ : α → F) (T : Ch F α) (m : Idx α) :
    resc μ T m = (∏ i ∈ sel m, μ i) * T m := rfl

/-- `∂_χ ∘ R_μ = R_μ ∘ ∂_{μχ}`. -/
theorem bd_resc (χ : Fnl F α) (μ : α → F) (T : Ch F α) :
    bd χ (resc μ T) = resc μ (bd (fun i a ↦ μ i * χ i a) T) := by
  funext m
  rw [bd_apply, resc_apply, bd_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [resc_apply, sel_update_some, Finset.prod_insert (notMem_sel.mpr h)]
    ring
  · simp

theorem resc_vwedge (μ : α → F) (I : Finset α) (v : α → Fin 3 → F) :
    resc μ (vwedge I v) = (∏ i ∈ I, μ i) • vwedge I v := by
  funext m
  simp only [resc_apply, vwedge, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

theorem resc_mem_oddSp {adj : α → α → Prop} {V : Finset α} {m : ℕ} (μ : α → F) {T : Ch F α}
    (hT : T ∈ (CompatibleDecompositions.oddSp adj V m : Submodule F (Ch F α))) :
    resc μ T ∈ (CompatibleDecompositions.oddSp adj V m : Submodule F (Ch F α)) := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, p, hI, hc, rfl⟩ := hx
    rw [wedge_eq_vwedge, resc_vwedge, ← wedge_eq_vwedge]
    exact smul_mem _ _ (subset_span ⟨I, p, hI, hc, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul t x _ hx => rw [map_smul]; exact smul_mem _ t hx

/-! ### The complexes of this directory and of Section 4 -/

/-- The faces used in this directory are faces of `𝒞_C` of Section 4. -/
theorem oddSp_le {adj : α → α → Prop} {V : Finset α} {m : ℕ} (hV : V.card = 2 * m + 1)
    (hsymm : ∀ u ∈ V, ∀ v ∈ V, adj u v → adj v u) :
    (Aligned.oddSp adj V : Submodule F (Ch F α)) ≤ CompatibleDecompositions.oddSp adj V m := by
  rw [Aligned.oddSp, span_le]
  rintro _ ⟨I, p, h, hcard, rfl⟩
  refine subset_span ⟨I, p, ⟨h.sub, h.compl, fun b b' hb hb' ↦ ?_⟩, by omega, rfl⟩
  have cen : ∀ {x}, IsMid adj I x → x ∈ I ∧ IsCentre adj I x := by
    rintro x ⟨hx, a, ha, d, hd, had, h1, h2⟩
    exact ⟨hx, a, ha, d, hd, had, hsymm _ (h.sub ha) _ (h.sub hx) h1, h2⟩
  obtain ⟨hb1, hb2⟩ := cen hb
  obtain ⟨hb1', hb2'⟩ := cen hb'
  exact h.centre b hb1 b' hb1' hb2 hb2'

/-- An enumeration of Section 4 is a cyclic labelling. -/
def OddCyc.toLabel {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m) :
    CycLabel adj V (2 * m + 1) where
  e := C.e
  inj := C.inj
  image_univ := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ C.mem k, C.surj v⟩
  adj_iff := C.adj_iff

theorem CycLabel.symm {adj : α → α → Prop} {V : Finset α} {n : ℕ} [NeZero n]
    (L : CycLabel adj V n) : ∀ u ∈ V, ∀ v ∈ V, adj u v → adj v u := by
  intro u hu v hv h
  rw [← L.image_univ] at hu hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
  rw [L.adj_iff] at h ⊢
  exact h.symm

theorem CycLabel.mem {adj : α → α → Prop} {V : Finset α} {n : ℕ} [NeZero n]
    (L : CycLabel adj V n) (t : ZMod n) : L.e t ∈ V := by
  have := Finset.mem_image_of_mem L.e (Finset.mem_univ t)
  rwa [L.image_univ] at this

/-- An independent set of a labelled cycle is the image of an independent set of `ZMod n`. -/
theorem CycLabel.preimage {adj : α → α → Prop} {V : Finset α} {n : ℕ} [NeZero n]
    (L : CycLabel adj V n) {I : Finset α} (hI : I ⊆ V) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) :
    ∃ S : Finset (ZMod n), I = S.image L.e ∧ S.card = I.card ∧
      ∀ a ∈ S, ∀ b ∈ S, ¬ (b = a + 1 ∨ a = b + 1) := by
  refine ⟨Finset.univ.filter fun t ↦ L.e t ∈ I, ?_, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      have := hI hu
      rw [← L.image_univ] at this
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp this
      exact ⟨t, hu, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ht
  · have : I = (Finset.univ.filter fun t ↦ L.e t ∈ I).image L.e := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hu
        have := hI hu
        rw [← L.image_univ] at this
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp this
        exact ⟨t, hu, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    conv_rhs => rw [this]
    rw [Finset.card_image_of_injective _ L.inj]
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hind _ ha _ hb ((L.adj_iff a b).mpr h)

theorem vwedge_image {n : ℕ} [NeZero n] {e : ZMod n → α} (he : Function.Injective e)
    (S : Finset (ZMod n)) (v : α → Fin 3 → F) :
    vwedge (S.image e) v = vz e S (fun t ↦ v (e t)) := by
  show vw (S.image e) v = vw (S.image e) (fun x ↦ v (e (Function.invFun e x)))
  apply vw_congr
  intro x hx
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
  rw [invFun_e he]

/-! ### Placements of the cycles of lengths `5` and `7` -/

theorem z5_placement : ∀ S : Finset (ZMod 5), S.card = 2 →
    (∀ a ∈ S, ∀ b ∈ S, ¬ (b = a + 1 ∨ a = b + 1)) → ∃ i, S = {i, i + 2} := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem z7_placement : ∀ S : Finset (ZMod 7), S.card = 3 →
    (∀ a ∈ S, ∀ b ∈ S, ¬ (b = a + 1 ∨ a = b + 1)) → ∃ i, S = {i, i + 2, i + 4} := by
  decide +kernel

/-! ### Cocycles -/

/-- A nonzero class of degree `m` of `𝒞_C`, together with the conclusion of Lemma 4.2, gives a
linear form that vanishes on the boundaries of `X'` and is nonzero on a kernel product on a
placement. -/
theorem exists_cocycle {χ : Fnl F α} {adj : α → α → Prop} {V : Finset α} {m : ℕ}
    (hrep : ∀ z ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
      ∃ I ⊆ V, I.card = m ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        ∃ y ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ I)
    (hne : ¬ ExactRel χ (CompatibleDecompositions.oddSp adj V m) ⊥ m) :
    ∃ ψ : Ch F α →ₗ[F] F, (∀ y ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) ∧
      ∃ I ⊆ V, I.card = m ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        ∃ v : α → Fin 3 → F, (∀ t ∈ I, ev (χ t) (v t) = 0) ∧ ψ (vwedge I v) ≠ 0 := by
  simp only [ExactRel, not_forall, exists_prop] at hne
  obtain ⟨z, hzY, hzh, hzb, hz⟩ := hne
  have hzn : z ∉ (CompatibleDecompositions.oddSp adj V m : Submodule F (Ch F α)).map (bd χ) := by
    rintro ⟨y, hy, rfl⟩
    exact hz ⟨y, hy, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨f, hfz, hle⟩ := Submodule.exists_le_ker_of_notMem hzn
  set ψ := f ∘ₗ hp m with hψdef
  have hψ : ∀ y ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0 := by
    intro y hy
    simp only [hψdef, LinearMap.coe_comp, Function.comp_apply]
    rw [← bd_hp]
    exact hle (Submodule.mem_map_of_mem (hp_mem_oddSp le_rfl hy))
  rw [mem_bot] at hzb
  obtain ⟨I, hIV, hIc, hind, y, hy, hzy⟩ := hrep z (CompatibleDecompositions.oddSp_le_cfg3Sp m hzY) hzh hzb
  refine ⟨ψ, hψ, I, hIV, hIc, hind, ?_⟩
  by_contra hall
  simp only [not_exists, not_and, ne_eq, not_not] at hall
  have hker : kerSp χ I ≤ LinearMap.ker ψ := by
    rw [kerSp, span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact hall v hv
  have h0 := hker hzy
  rw [LinearMap.mem_ker, map_sub, hψ y hy, sub_zero] at h0
  apply hfz
  rw [← h0]
  simp only [hψdef, LinearMap.coe_comp, Function.comp_apply, hzh.hp_eq]

/-- Data of an aligned cycle: a full `c`, and `χ_i = λ_i c` with `λ_i ≠ 0` on `V`. -/
theorem aligned_data [CharP F 2] {χ : Fnl F α} {V : Finset α} (hne : V.Nonempty)
    (hfull : ∀ i ∈ V, IsFull (χ i)) (hal : ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c) :
    ∃ c : Fin 3 → F, Full c ∧ ∃ lam : α → F, (∀ i ∈ V, lam i ≠ 0) ∧ ∀ i ∈ V, χ i = lam i • c := by
  obtain ⟨c, hc⟩ := hal
  choose! lam hlam using hc
  have hl : ∀ i ∈ V, lam i ≠ 0 := by
    intro i hi h0
    have := hfull i hi (ePal 0)
    rw [hlam i hi, h0, zero_smul] at this
    exact this (by simp [ev])
  obtain ⟨i0, hi0⟩ := hne
  refine ⟨c, fun p hp ↦ ?_, lam, hl, hlam⟩
  have := hfull i0 hi0 p
  rw [hlam i0 hi0, ev_smul_left, hp, mul_zero] at this
  exact this rfl

/-- Rescaling a cocycle of `X'` for `χ = λ c` to a cocycle of `𝒞_C` for the constant `c`. -/
theorem rescale_cocycle {χ : Fnl F α} {adj : α → α → Prop} {V : Finset α} {m : ℕ}
    (hV : V.card = 2 * m + 1) (hsymm : ∀ u ∈ V, ∀ v ∈ V, adj u v → adj v u)
    {c : Fin 3 → F} {lam : α → F} (hl : ∀ i ∈ V, lam i ≠ 0) (hlam : ∀ i ∈ V, χ i = lam i • c)
    (ψ : Ch F α →ₗ[F] F) (hψ : ∀ y ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) :
    let μ : α → F := fun i ↦ if i ∈ V then (lam i)⁻¹ else 1
    (∀ i ∈ V, (fun i a ↦ μ i * χ i a) i = c) ∧ (∀ i, μ i ≠ 0) ∧
      ∀ y ∈ (Aligned.oddSp adj V : Submodule F (Ch F α)),
        (ψ ∘ₗ resc μ) (bd (fun i a ↦ μ i * χ i a) y) = 0 := by
  intro μ
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · funext a
    simp only [μ, ite_eq_left hi, hlam i hi, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (hl i hi), one_mul]
  · simp only [μ]
    split_ifs with h
    · exact inv_ne_zero (hl i h)
    · exact one_ne_zero
  · rw [LinearMap.comp_apply, ← bd_resc]
    exact hψ _ (CompatibleDecompositions.oddSp_le_cfg3Sp m (resc_mem_oddSp μ (oddSp_le hV hsymm hy)))

theorem ker_of_aligned {χ : Fnl F α} {V : Finset α} {c : Fin 3 → F} {lam : α → F}
    (hl : ∀ i ∈ V, lam i ≠ 0) (hlam : ∀ i ∈ V, χ i = lam i • c) {i : α} (hi : i ∈ V)
    {k : Fin 3 → F} (hk : ev (χ i) k = 0) : ev c k = 0 := by
  rw [hlam i hi, ev_smul_left] at hk
  exact (mul_eq_zero.mp hk).resolve_left (hl i hi)

theorem resc_ne {μ : α → F} (hμ : ∀ i, μ i ≠ 0) (ψ : Ch F α →ₗ[F] F) {I : Finset α}
    {v : α → Fin 3 → F} (h : ψ (vwedge I v) ≠ 0) : (ψ ∘ₗ resc μ) (vwedge I v) ≠ 0 := by
  rw [LinearMap.comp_apply, resc_vwedge, map_smul, smul_eq_mul]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hμ i) h

/-! ### Propositions 5.2 and 5.3 -/

/-- **Proposition 5.2** (`prop:len5`).  For an aligned `5`-cycle, `H_2(𝒞_C) = 0`, also when
`χ(u) = 0`.  Here `hrep` is the conclusion of Lemma 4.2 (`lem:odd-rep`) in degree `m = 2`. -/
theorem prop_len5 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α}
    (hC : IsCyc adj V) (hV : V.card = 5) (hfull : ∀ i ∈ V, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c)
    (hrep : ∀ z ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), IsHom 2 z →
      bd χ z = 0 → ∃ I ⊆ V, I.card = 2 ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        ∃ y ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)),
          z - bd χ y ∈ kerSp χ I) :
    ExactRel χ (CompatibleDecompositions.oddSp adj V 2) ⊥ 2 := by
  by_contra hne
  obtain ⟨ψ, hψ, I, hIV, hIc, hind, v, hv, hψv⟩ := exists_cocycle hrep hne
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hc, lam, hl, hlam⟩ := aligned_data hVne hfull hal
  obtain ⟨s, hs⟩ := hVne
  obtain ⟨a, b, M, -, hnd, hVl, hadj⟩ := hC s hs
  obtain ⟨C, -, -⟩ := IsCyc.exists_oddCyc (m := 2) hnd hVl hV hadj
  let L : CycLabel adj V 5 := OddCyc.toLabel C
  obtain ⟨hχc, hμ, hψ'⟩ := rescale_cocycle (m := 2) hV L.symm hl hlam ψ hψ
  obtain ⟨S, rfl, hSc, hSind⟩ := L.preimage hIV hind
  obtain ⟨i, rfl⟩ := z5_placement S (hSc.trans hIc) hSind
  have hk := ker_of_aligned hl hlam (L.mem i) (hv _ (Finset.mem_image_of_mem _ (by simp)))
  have hk' := ker_of_aligned hl hlam (L.mem (i + 2))
    (hv _ (Finset.mem_image_of_mem _ (by simp)))
  have h0 := len5_core L hc (fun t ↦ hχc _ (L.mem t)) _ hψ' i hk hk'
  apply resc_ne hμ ψ hψv
  rw [vwedge_image L.inj, vz_pair L.inj (by simp +decide)]
  exact h0

/-- Proposition 5.2, "hence `μ(𝒞_C) ≥ 3`": with `H_0(𝒞_C) = H_1(𝒞_C) = 0` (Proposition 4.1),
`6 μ(𝒞_C) ≥ 18`. -/
theorem prop_len5_bound [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α}
    (hC : IsCyc adj V) (hV : V.card = 5) (hfull : ∀ i ∈ V, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c)
    (hrep : ∀ z ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), IsHom 2 z →
      bd χ z = 0 → ∃ I ⊆ V, I.card = 2 ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        ∃ y ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)),
          z - bd χ y ∈ kerSp χ I)
    (hlow : ∀ j < 2, ExactRel χ (CompatibleDecompositions.oddSp adj V 2) ⊥ j) :
    Bound χ (CompatibleDecompositions.oddSp adj V 2) ⊥ 18 := by
  intro j hj
  rcases Nat.lt_or_ge j 2 with h | h
  · exact hlow j h
  · obtain rfl : j = 2 := by omega
    exact prop_len5 χ hC hV hfull hal hrep

/-- **Proposition 5.3** (`prop:len7`).  For an aligned `7`-cycle, if `H_3(𝒞_C) ≠ 0`, then
`χ(u) = 0`, that is, `χ_i(u) = Σ_a χ_i(e_a) = 0` at every position.  Here `hrep` is the
conclusion of Lemma 4.2 (`lem:odd-rep`) in degree `m = 3`. -/
theorem prop_len7 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α}
    (hC : IsCyc adj V) (hV : V.card = 7) (hfull : ∀ i ∈ V, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ V, ∃ t : F, χ i = t • c)
    (hrep : ∀ z ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)), IsHom 3 z →
      bd χ z = 0 → ∃ I ⊆ V, I.card = 3 ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ adj u v) ∧
        ∃ y ∈ (CompatibleDecompositions.cfg3Sp adj V : Submodule F (Ch F α)),
          z - bd χ y ∈ kerSp χ I) :
    ¬ ExactRel χ (CompatibleDecompositions.oddSp adj V 3) ⊥ 3 → ∀ i ∈ V, ∑ a, χ i a = 0 := by
  intro hne i0 hi0
  by_contra hσ0
  obtain ⟨ψ, hψ, I, hIV, hIc, hind, v, hv, hψv⟩ := exists_cocycle hrep hne
  have hVne : V.Nonempty := ⟨i0, hi0⟩
  obtain ⟨c, hc, lam, hl, hlam⟩ := aligned_data hVne hfull hal
  have hσ : sig c ≠ 0 := by
    intro h
    apply hσ0
    simp only [hlam i0 hi0, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show ∑ a, c a = sig c from rfl, h, mul_zero]
  obtain ⟨a, b, M, -, hnd, hVl, hadj⟩ := hC i0 hi0
  obtain ⟨C, -, -⟩ := IsCyc.exists_oddCyc (m := 3) hnd hVl hV hadj
  let L : CycLabel adj V 7 := OddCyc.toLabel C
  obtain ⟨hχc, hμ, hψ'⟩ := rescale_cocycle (m := 3) hV L.symm hl hlam ψ hψ
  obtain ⟨S, rfl, hSc, hSind⟩ := L.preimage hIV hind
  obtain ⟨i, rfl⟩ := z7_placement S (hSc.trans hIc) hSind
  have hk := ker_of_aligned hl hlam (L.mem i) (hv _ (Finset.mem_image_of_mem _ (by simp)))
  have hk' := ker_of_aligned hl hlam (L.mem (i + 2))
    (hv _ (Finset.mem_image_of_mem _ (by simp)))
  have hk'' := ker_of_aligned hl hlam (L.mem (i + 4))
    (hv _ (Finset.mem_image_of_mem _ (by simp)))
  have h0 := len7_core L hc hσ (fun t ↦ hχc _ (L.mem t)) _ hψ' i hk hk' hk''
  apply resc_ne hμ ψ hψv
  rw [vwedge_image L.inj]
  refine Eq.trans ?_ h0
  simp only [P3]
  congr 1
  apply vz_congr L.inj
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> simp +decide

end Aligned
end CompatibleDecompositions
end GraphPuzzles
