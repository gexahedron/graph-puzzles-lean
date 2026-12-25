module

public import GraphPuzzles.CompatibleDecompositions.OddRep
public import GraphPuzzles.CompatibleDecompositions.OddAlg

@[expose] public section

/-!
# Cocycles, moves, slice forms and the transfer identity (Section 4)

* `IsCoc χ adj V ψ`: `ψ` is a cocycle of `X' = cfg3Sp adj V` (it vanishes on `∂ X'`);
  `exists_coc` produces one that is nonzero on a given class.
* `MvFrame adj V i j S`: the data of a move `i → j` that keeps the positions `S`
  (`i, j` far from `S`, `S` independent).  `OddCyc.mvFrame`: the move `g+2 → g+1` from the
  placement `plc g` to `plc (g+2)`, with `S = plcR g`.
* `sl ψ i κ`: the slice form `x ↦ ψ(x ∧ κ)` at `i` (`ev_sl`).
* `transfer`: the **transfer identity (4.1)**.
* `move_lift`, `nz_move`: a kernel product on `I` is homologous to one on the placement after a
  move whose target is strong (property (i)).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Faces far apart -/

section Faces

variable {adj : α → α → Prop} {V : Finset α}

/-- The data of a move `i → j` with fixed positions `S`. -/
structure MvFrame (adj : α → α → Prop) (V : Finset α) (i j : α) (S : Finset α) : Prop where
  hi : i ∈ V
  hj : j ∈ V
  hij : i ≠ j
  iS : i ∉ S
  jS : j ∉ S
  SV : S ⊆ V
  ind : ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v
  nai : ∀ v ∈ S, ¬ adj i v ∧ ¬ adj v i
  naj : ∀ v ∈ S, ¬ adj j v ∧ ¬ adj v j
  irri : ¬ adj i i
  irrj : ¬ adj j j

theorem MvFrame.symm {i j : α} {S : Finset α} (h : MvFrame adj V i j S) : MvFrame adj V j i S :=
  ⟨h.hj, h.hi, h.hij.symm, h.jS, h.iS, h.SV, h.ind, h.naj, h.nai, h.irrj, h.irri⟩

theorem MvFrame.disj {i j : α} {S : Finset α} (h : MvFrame adj V i j S) :
    Disjoint ({i, j} : Finset α) S := by
  rw [disjoint_left]
  intro u hu huS
  rcases mem_insert.mp hu with rfl | hu
  · exact h.iS huS
  · rw [mem_singleton.mp hu] at huS; exact h.jS huS

theorem not_isMid_of_indep {S : Finset α} (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v) (b : α) :
    ¬ IsMid adj S b := by
  rintro ⟨hb, a, ha, c, hc, -, hab, -⟩
  exact hind a ha b hb hab

theorem cfg3OK_of_indep {S : Finset α} (hSV : S ⊆ V) (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v)
    (q : α → Palette) : Cfg3OK adj V S q :=
  ⟨hSV, fun u hu v hv h ↦ absurd h (hind u hu v hv),
    fun b _ hb ↦ absurd hb (not_isMid_of_indep hind b)⟩

theorem cfgOK_of_indep {S W : Finset α} (hSW : S ⊆ W) (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v)
    (q : α → Palette) : CfgOK adj W S q :=
  ⟨hSW, fun u hu v hv h ↦ absurd h (hind u hu v hv),
    fun a ha b hb _ _ hab _ ↦ absurd hab (hind a ha b hb)⟩

theorem dsp_le_cfg3Sp_of_indep {S : Finset α} (hSV : S ⊆ V)
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v) :
    (dsp S : Submodule F (Ch F α)) ≤ cfg3Sp adj V := by
  refine (dsp_le_span_wedge S).trans ?_
  rw [span_le]
  rintro _ ⟨p, rfl⟩
  exact wedge_mem_cfg3Sp (cfg3OK_of_indep hSV hind p)

theorem kerSp_le_cfgSp (χ : Fnl F α) {S W : Finset α} (hSW : S ⊆ W)
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v) :
    kerSp χ S ≤ (cfgSp adj W : Submodule F (Ch F α)) := by
  refine (kerSp_le_dsp χ S).trans ((dsp_le_span_wedge S).trans ?_)
  rw [span_le]
  rintro _ ⟨p, rfl⟩
  exact wedge_mem_cfgSp (cfgOK_of_indep hSW hind p)

/-- The faces of `X'` with selected set `B`. -/
def faceSp (adj : α → α → Prop) (V B : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ p, Cfg3OK adj V B p ∧ T = wedge B p}

/-- A face on `B` times a face on `W`, when `B` and `W` are far apart and `B` has no middle. -/
theorem map₂_faceSp_le {B W : Finset α} (hd : Disjoint B W) (hWV : W ⊆ V)
    (hna : ∀ a ∈ B, ∀ c ∈ W, ¬ adj a c ∧ ¬ adj c a) (hmid : ∀ b, ¬ IsMid adj B b) :
    map₂ (mulB B) (faceSp adj V B) (cfg3Sp adj W) ≤
      (cfg3Sp adj V : Submodule F (Ch F α)) := by
  rw [faceSp, cfg3Sp, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨J, q, hJ, rfl⟩, rfl⟩
  have hJW : J ⊆ W := hJ.sub
  show mulB B (wedge B p) (wedge J q) ∈ _
  rw [mulB_wedge (hd.mono_right hJW)]
  exact wedge_mem_cfg3Sp (hp.union (hJ.mono' hWV fun _ _ _ _ h ↦ h) (hd.mono_right hJW)
    (fun a ha c hc ↦ hna a ha c (hJW hc)) (Or.inl hmid))

theorem vecAt_mem_faceSp {x : α} (hx : x ∈ V) (hirr : ¬ adj x x) (w : Fin 3 → F) :
    vecAt x w ∈ (faceSp adj V {x} : Submodule F (Ch F α)) := by
  have h : vecAt x w ∈ (dsp {x} : Submodule F (Ch F α)) := vecAt_isDsp x w
  rw [dsp_eq_span_wedge] at h
  refine span_mono ?_ h
  rintro _ ⟨p, rfl⟩
  exact ⟨p, cfg3OK_single hirr hx p, rfl⟩

theorem not_isMid_pair {i j : α} (hii : ¬ adj i i) (hjj : ¬ adj j j) (b : α) :
    ¬ IsMid adj {i, j} b := by
  rintro ⟨hb, a, ha, c, hc, hac, hab, hbc⟩
  simp only [mem_insert, mem_singleton] at hb ha hc
  rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first | exact hac rfl | exact hii hab | exact hjj hab | exact hii hbc | exact hjj hbc

theorem dgen_eq_wedge' {i j : α} (hij : i ≠ j) (p : Palette) :
    (dgen i j p : Ch F α) =
      wedge {i, j} (fun t ↦ if t ∈ ({i} : Finset α) then p else p.compl) := by
  have e1 : (palAt i p : Ch F α) = wedge {i} (fun _ ↦ p) := by
    rw [wedge_eq_vwedge, vwedge_singleton]; rfl
  have e2 : (palAt j p.compl : Ch F α) = wedge {j} (fun _ ↦ p.compl) := by
    rw [wedge_eq_vwedge, vwedge_singleton]; rfl
  rw [dgen, e1, e2, mulB_wedge (disjoint_singleton.mpr hij), ← insert_eq]

theorem cfg3OK_dimer {i j : α} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) (hii : ¬ adj i i)
    (hjj : ¬ adj j j) (p : Palette) :
    Cfg3OK adj V {i, j} (fun t ↦ if t ∈ ({i} : Finset α) then p else p.compl) := by
  refine ⟨insert_subset hi (singleton_subset_iff.mpr hj), fun u hu v hv h ↦ ?_,
    fun b _ hb ↦ absurd hb (not_isMid_pair hii hjj b)⟩
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd h hii
  · simp [hij.symm]
  · simp [hij.symm]
  · exact absurd h hjj

theorem dimerSp_le_faceSp {i j : α} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) (hii : ¬ adj i i)
    (hjj : ¬ adj j j) : (dimerSp i j : Submodule F (Ch F α)) ≤ faceSp adj V {i, j} := by
  rw [dimerSp_eq, span_le]
  rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, dgen_eq_wedge' hij]
  exact subset_span ⟨_, cfg3OK_dimer hi hj hij hii hjj p, rfl⟩

/-- `x ∧ κ ∈ X'` for `κ` a face far from `x`. -/
theorem mulB_single_mem {x : α} {W : Finset α} (hx : x ∈ V) (hxW : x ∉ W) (hWV : W ⊆ V)
    (hirr : ¬ adj x x) (hna : ∀ v ∈ W, ¬ adj x v ∧ ¬ adj v x) (w : Fin 3 → F) {κ : Ch F α}
    (hκ : κ ∈ (cfg3Sp adj W : Submodule F (Ch F α))) :
    mulB {x} (vecAt x w) κ ∈ (cfg3Sp adj V : Submodule F (Ch F α)) :=
  map₂_faceSp_le (disjoint_singleton_left.mpr hxW) hWV
    (fun a ha c hc ↦ by rw [mem_singleton.mp ha]; exact hna c hc) (fun _ ↦ not_isMid_single)
    (apply_mem_map₂ _ (vecAt_mem_faceSp hx hirr w) hκ)

theorem MvFrame.single_mem {i j : α} {S : Finset α} (h : MvFrame adj V i j S) (w : Fin 3 → F)
    {κ : Ch F α} (hκ : κ ∈ (dsp S : Submodule F (Ch F α))) :
    mulB {i} (vecAt i w) κ ∈ (cfg3Sp adj V : Submodule F (Ch F α)) :=
  mulB_single_mem h.hi h.iS h.SV h.irri h.nai w (dsp_le_cfg3Sp_of_indep subset_rfl h.ind hκ)

theorem MvFrame.dimer_mem {i j : α} {S : Finset α} (h : MvFrame adj V i j S) {z κ : Ch F α}
    (hz : z ∈ (dimerSp i j : Submodule F (Ch F α))) (hκ : κ ∈ (dsp S : Submodule F (Ch F α))) :
    mulB {i, j} z κ ∈ (cfg3Sp adj V : Submodule F (Ch F α)) := by
  refine map₂_faceSp_le h.disj h.SV (fun a ha c hc ↦ ?_) (not_isMid_pair h.irri h.irrj)
    (apply_mem_map₂ _ (dimerSp_le_faceSp h.hi h.hj h.hij h.irri h.irrj hz)
      (dsp_le_cfg3Sp_of_indep subset_rfl h.ind hκ))
  rcases mem_insert.mp ha with rfl | ha
  · exact h.nai c hc
  · rw [mem_singleton.mp ha]; exact h.naj c hc

end Faces

/-! ### Moves on an odd cycle -/

namespace OddCyc

variable {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m)

theorem irrefl (C : OddCyc adj V m) (hm : 1 ≤ m) {u : α} (hu : u ∈ V) : ¬ adj u u := by
  obtain ⟨c, hc, rfl⟩ := C.exists_pt 0 hu
  rw [C.adj_pt 0 hc hc]; omega

/-- The move `g+2 → g+1`, from `plc g = insert (g+2) S` to `plc (g+2) = insert (g+1) S`. -/
theorem mvFrame (hm : 1 ≤ m) (g : ZMod (2 * m + 1)) :
    MvFrame adj V (C.pt g 2) (C.pt g 1) (C.plcR g) := by
  have hmem : ∀ {u}, u ∈ C.plcR g → u ∈ insert (C.pt g 1) (insert (C.pt g 2) (C.plcR g)) :=
    fun hu ↦ mem_insert_of_mem (mem_insert_of_mem hu)
  have h1 : C.pt g 1 ∈ insert (C.pt g 1) (insert (C.pt g 2) (C.plcR g)) := mem_insert_self _ _
  have h2 : C.pt g 2 ∈ insert (C.pt g 1) (insert (C.pt g 2) (C.plcR g)) :=
    mem_insert_of_mem (mem_insert_self _ _)
  have n1 := C.pt1_notMem_plcR g
  have n2 := C.pt2_notMem_plcR g
  have h21 : C.pt g 2 ≠ C.pt g 1 := C.pt_ne g (by omega) (by omega) (by omega)
  refine ⟨C.pt_mem g 2, C.pt_mem g 1, h21, n2, n1, C.plcR_subset g, ?_, ?_, ?_,
    C.irrefl hm (C.pt_mem g 2), C.irrefl hm (C.pt_mem g 1)⟩
  · intro u hu v hv huv
    rcases C.moveSet_adj hm (hmem hu) (hmem hv) huv with ⟨e, -⟩ | ⟨e, -⟩
    · exact n1 (e ▸ hu)
    · exact n2 (e ▸ hu)
  · intro v hv
    constructor
    · intro huv
      rcases C.moveSet_adj hm h2 (hmem hv) huv with ⟨e, -⟩ | ⟨-, e⟩
      · exact h21 e
      · exact n1 (e ▸ hv)
    · intro huv
      rcases C.moveSet_adj hm (hmem hv) h2 huv with ⟨e, -⟩ | ⟨e, -⟩
      · exact n1 (e ▸ hv)
      · exact n2 (e ▸ hv)
  · intro v hv
    constructor
    · intro huv
      rcases C.moveSet_adj hm h1 (hmem hv) huv with ⟨-, e⟩ | ⟨e, -⟩
      · exact n2 (e ▸ hv)
      · exact h21 e.symm
    · intro huv
      rcases C.moveSet_adj hm (hmem hv) h1 huv with ⟨e, -⟩ | ⟨e, -⟩
      · exact n1 (e ▸ hv)
      · exact n2 (e ▸ hv)

theorem plcR_card (hm : 1 ≤ m) (g : ZMod (2 * m + 1)) : (C.plcR g).card = m - 1 := by
  rw [plcR, card_image_of_injOn, card_range]
  intro k hk l hl h
  simp only [coe_range, Set.mem_Iio] at hk hl
  have := (C.pt_eq_iff g (by omega) (by omega)).mp h
  omega

end OddCyc

/-! ### Cocycles and slice forms -/

section Cocycle

variable [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α}

/-- `ψ` is a cocycle of `X'`. -/
def IsCoc (χ : Fnl F α) (adj : α → α → Prop) (V : Finset α) (ψ : Ch F α →ₗ[F] F) : Prop :=
  ∀ y ∈ (cfg3Sp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0

/-- A class of `H_m(X')` that is not zero is detected by a cocycle. -/
theorem exists_coc {m : ℕ} (h : ¬ ExactRel χ (cfg3Sp adj V) ⊥ m) :
    ∃ ψ : Ch F α →ₗ[F] F, IsCoc χ adj V ψ ∧ ∃ z ∈ (cfg3Sp adj V : Submodule F (Ch F α)),
      IsHom m z ∧ bd χ z = 0 ∧ ψ z ≠ 0 := by
  simp only [ExactRel, not_forall, exists_prop] at h
  obtain ⟨z, hzY, hzh, hzb, hz⟩ := h
  have hzn : z ∉ (cfg3Sp adj V : Submodule F (Ch F α)).map (bd χ) := by
    rintro ⟨y, hy, rfl⟩
    exact hz ⟨y, hy, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨f, hfz, hle⟩ := Submodule.exists_le_ker_of_notMem hzn
  exact ⟨f, fun y hy ↦ LinearMap.mem_ker.mp (hle (mem_map_of_mem hy)), z, hzY, hzh,
    by rwa [mem_bot] at hzb, hfz⟩

/-- The slice form `x ↦ ψ(x ∧ κ)` at the position `i`, as a coefficient vector. -/
def sl (ψ : Ch F α →ₗ[F] F) (i : α) (κ : Ch F α) : Fin 3 → F :=
  fun k ↦ ψ (mulB {i} (vecAt i (Pi.single k 1)) κ)

theorem ev_sl (ψ : Ch F α →ₗ[F] F) (i : α) (κ : Ch F α) (v : Fin 3 → F) :
    ψ (mulB {i} (vecAt i v) κ) = ev (sl ψ i κ) v := by
  have hv : vecAt i v = ∑ k, v k • vecAt i (Pi.single k (1 : F)) := by
    conv_lhs => rw [show v = ∑ k, v k • Pi.single k 1 by
      funext a; simp [Finset.sum_apply, Pi.single_apply]]
    rw [vecAt_sum]
    exact sum_congr rfl fun k _ ↦ vecAt_smul i _ _
  rw [hv, map_sum, LinearMap.coe_sum, Finset.sum_apply, map_sum, ev]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, sl, mul_comm]

theorem sl_add (ψ : Ch F α →ₗ[F] F) (i : α) (κ κ' : Ch F α) :
    sl ψ i (κ + κ') = sl ψ i κ + sl ψ i κ' := by
  funext k; simp [sl, map_add]

theorem sl_sub (ψ : Ch F α →ₗ[F] F) (i : α) (κ κ' : Ch F α) :
    sl ψ i (κ - κ') = sl ψ i κ - sl ψ i κ' := by
  funext k; simp [sl, map_sub]

/-- The kernel products span a space on which `ψ` vanishes unless `ψ` is nonzero on one of
them. -/
def NZ (χ : Fnl F α) (ψ : Ch F α →ₗ[F] F) (I : Finset α) : Prop :=
  ∃ v : α → Fin 3 → F, (∀ t ∈ I, ev (χ t) (v t) = 0) ∧ ψ (vwedge I v) ≠ 0

theorem nz_of_mem {ψ : Ch F α →ₗ[F] F} {I : Finset α} {T : Ch F α} (hT : T ∈ kerSp χ I)
    (hne : ψ T ≠ 0) : NZ χ ψ I := by
  by_contra H
  apply hne
  have : kerSp χ I ≤ LinearMap.ker ψ := by
    rw [kerSp, span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_contra h'
    exact H ⟨v, hv, h'⟩
  exact LinearMap.mem_ker.mp (this hT)

theorem psi_vwedge_insert (ψ : Ch F α →ₗ[F] F) {j : α} {S : Finset α} (hjS : j ∉ S)
    (w : α → Fin 3 → F) : ψ (vwedge (insert j S) w) = ev (sl ψ j (vwedge S w)) (w j) := by
  rw [vwedge_insert hjS, ev_sl]

variable {χ}

/-- **The transfer identity (4.1)**: `χ_j(p⋆) f_i(p) = χ_i(p) f_j(p⋆)` for the slice forms at a
move `i → j`, for every chain `κ` of kernel vectors on the fixed positions. -/
theorem transfer {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ) {i j : α} {S : Finset α}
    (h : MvFrame adj V i j S) {κ : Ch F α} (hκ : κ ∈ kerSp χ S) (p : Palette) :
    ev (χ j) (pc p.compl) * ev (sl ψ i κ) (pc p) =
      ev (χ i) (pc p) * ev (sl ψ j κ) (pc p.compl) := by
  have hκd : κ ∈ (dsp S : Submodule F (Ch F α)) := kerSp_le_dsp χ S hκ
  have hoff : SuppOff {i, j} κ := hκd.suppIn.suppOff h.disj
  have hw : mulB {i, j} (dgen i j p) κ ∈ (cfg3Sp adj V : Submodule F (Ch F α)) :=
    h.dimer_mem (subset_span ⟨p, rfl⟩) hκd
  have hb := hψ _ hw
  have hsi : SuppIn {i} (palAt (F := F) i p) := (palAt_isDsp i p).suppIn
  have hsj : SuppIn {j} (palAt (F := F) j p.compl) := (palAt_isDsp j _).suppIn
  rw [bd_mulB χ (dgen_isDsp h.hij p).suppIn hoff, bd_kerSp hκ, map_zero, add_zero,
    bd_dgen χ h.hij, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, mulB_congr (subset_insert i {j}) hsj hoff,
    mulB_congr (by simp) hsi hoff, map_add, map_smul, map_smul, palAt, palAt, ev_sl, ev_sl,
    smul_eq_mul, smul_eq_mul] at hb
  rw [add_comm] at hb
  exact char2_eq_of_add_eq_zero hb

/-- A kernel vector at `i` moves to a kernel vector at `j` when `j` is strong. -/
theorem move_lift {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ) {i j : α} {S : Finset α}
    (h : MvFrame adj V i j S) (hj : IsStrong (χ j)) {x : Fin 3 → F} (hx : ev (χ i) x = 0) :
    ∃ y : Fin 3 → F, ev (χ j) y = 0 ∧
      ∀ κ ∈ kerSp χ S, ψ (mulB {i} (vecAt i x) κ) = ψ (mulB {j} (vecAt j y) κ) := by
  have hmem : vecAt i x ∈ (dimerSp i j : Submodule F (Ch F α)).map (ctr χ {i, j} {i}) := by
    rw [dimerSp_map_ctr_left χ h.hij hj]; exact vecAt_isDsp i x
  obtain ⟨z, hz, hzx⟩ := hmem
  have hzd : IsDsp {i, j} z := dimerSp_le h.hij hz
  have hY : IsDsp {j} (ctr χ {i, j} {j} z) := ctr_pair_mem χ hzd
  set y := coeffAt j (ctr χ {i, j} {j} z)
  have hYy : ctr χ {i, j} {j} z = vecAt j y := eq_vecAt_of_isDsp hY
  have hbz : bd χ z = vecAt i x + vecAt j y := by rw [bd_pair_eq χ h.hij hzd, hzx, hYy]
  have hy : ev (χ j) y = 0 := by
    have := bd_bd χ z
    rw [hbz, map_add, bd_vecAt, bd_vecAt, hx, zero_smul, zero_add] at this
    exact (smul_eq_zero.mp this).resolve_right one_ne_zero'
  refine ⟨y, hy, fun κ hκ ↦ ?_⟩
  have hκd : κ ∈ (dsp S : Submodule F (Ch F α)) := kerSp_le_dsp χ S hκ
  have hoff : SuppOff {i, j} κ := hκd.suppIn.suppOff h.disj
  have hb := hψ _ (h.dimer_mem hz hκd)
  rw [bd_mulB χ hzd.suppIn hoff, bd_kerSp hκ, map_zero, add_zero, hbz, map_add,
    LinearMap.add_apply, mulB_congr (by simp) (vecAt_isDsp i x).suppIn hoff,
    mulB_congr (subset_insert i {j}) (vecAt_isDsp j y).suppIn hoff, map_add] at hb
  exact char2_eq_of_add_eq_zero hb

/-- **Property (i)**: a move whose target is strong carries a kernel product on which `ψ` is
nonzero to another one. -/
theorem nz_move {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ) {i j : α} {S : Finset α}
    (h : MvFrame adj V i j S) (hj : IsStrong (χ j)) (hI : NZ χ ψ (insert i S)) :
    NZ χ ψ (insert j S) := by
  obtain ⟨v, hv, hne⟩ := hI
  obtain ⟨y, hy, hmv⟩ := move_lift hψ h hj (hv i (mem_insert_self i S))
  have hS : vwedge S v ∈ kerSp χ S := vwedge_mem_kerSp fun t ht ↦ hv t (mem_insert_of_mem ht)
  refine ⟨Function.update v j y, fun t ht ↦ ?_, ?_⟩
  · rcases mem_insert.mp ht with rfl | ht
    · rw [Function.update_self]; exact hy
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ht h.jS)]
      exact hv t (mem_insert_of_mem ht)
  · rw [vwedge_insert h.jS, Function.update_self,
      vwedge_congr (I := S) fun t ht ↦ Function.update_of_ne (ne_of_mem_of_not_mem ht h.jS) y v,
      ← hmv _ hS, ← vwedge_insert h.iS]
    exact hne

/-- `x ∧ ∂y` is a multiple of `χ_x` under `ψ`, when `y` is a chain of `X'` far from `x`. -/
theorem sl_bd {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ) {x : α} {W : Finset α} (hx : x ∈ V)
    (hxW : x ∉ W) (hWV : W ⊆ V) (hirr : ¬ adj x x) (hna : ∀ v ∈ W, ¬ adj x v ∧ ¬ adj v x)
    {y : Ch F α} (hy : y ∈ (cfg3Sp adj W : Submodule F (Ch F α))) :
    sl ψ x (bd χ y) = (-(ψ y)) • χ x := by
  have hoff : SuppOff {x} y :=
    SuppIn.suppOff (disjoint_singleton_left.mpr hxW) (cfg3Sp_le_inSp hy)
  funext k
  have hb := hψ _ (mulB_single_mem hx hxW hWV hirr hna (Pi.single k 1) hy)
  rw [bd_mulB_single χ (vecAt_isDsp x _) hoff, coeffAt_vecAt, map_add, map_smul,
    smul_eq_mul, oddAlg_ev_single] at hb
  simp only [sl, Pi.smul_apply, smul_eq_mul]
  linear_combination hb

end Cocycle

/-! ### Kernel products on all placements -/

namespace OddCyc

variable [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} {m : ℕ}
  (C : OddCyc adj V m)

theorem nz_up (hm : 1 ≤ m) {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ) (g : ZMod (2 * m + 1))
    (hs : IsStrong (χ (C.pt g 1))) (h : NZ χ ψ (C.plc g)) :
    NZ χ ψ (C.plc (g + ((2 : ℕ) : ZMod (2 * m + 1)))) := by
  rw [C.plc_eq_insert hm] at h
  rw [C.plc_add_two hm]
  exact nz_move hψ (C.mvFrame hm g) hs h

theorem nz_down (hm : 1 ≤ m) {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ) (g : ZMod (2 * m + 1))
    (hs : IsStrong (χ (C.pt g 2))) (h : NZ χ ψ (C.plc (g + ((2 : ℕ) : ZMod (2 * m + 1))))) :
    NZ χ ψ (C.plc g) := by
  rw [C.plc_add_two hm] at h
  rw [C.plc_eq_insert hm]
  exact nz_move hψ (C.mvFrame hm g).symm hs h

/-- If all positions are strong, `ψ` is nonzero on some kernel product on every placement. -/
theorem nz_all (hm : 1 ≤ m) {ψ : Ch F α →ₗ[F] F} (hψ : IsCoc χ adj V ψ)
    (hs : ∀ u ∈ V, IsStrong (χ u)) {g0 : ZMod (2 * m + 1)} (h0 : NZ χ ψ (C.plc g0))
    (g : ZMod (2 * m + 1)) : NZ χ ψ (C.plc g) := by
  obtain ⟨k, rfl⟩ := OddCyc.exists_two_mul g0 g
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have e : g0 + ((2 * (k + 1) : ℕ) : ZMod (2 * m + 1)) =
        g0 + ((2 * k : ℕ) : ZMod (2 * m + 1)) + ((2 : ℕ) : ZMod (2 * m + 1)) := by
      push_cast; ring
    rw [e]
    exact C.nz_up χ hm hψ _ (hs _ (C.pt_mem _ _)) ih

end OddCyc

end CompatibleDecompositions
end GraphPuzzles
