module

public import GraphPuzzles.SixFlow.Tutte
public import GraphPuzzles.UniversalFlow.Values
public import GraphPuzzles.Circuits.OrdinaryCircuit
public import GraphPuzzles.Matching.FourCover

@[expose] public section

/-!
# Covers by even subgraphs and the sets of `12`, `40` and `240` vectors (Introduction)

If even subgraphs `D₁, …, D_k` of a graph cover each edge exactly `m` times and `dᵢ` is a
circulation of `Dᵢ`, then `(d₁, …, d_k) / √m` is a flow whose values are unit vectors with `m`
coordinates `±1/√m` and all others `0` (`exists_flow_of_cover`). The Introduction of the paper
applies this to

* three even subgraphs covering each edge twice, which a graph with a nowhere-zero `4`-flow has
  (`exists_threeCover_of_fourFlow`): a flow in the set `P12 ⊂ S²` of `12` vectors;
* the five-cycle double cover conjecture (five even subgraphs covering each edge twice): a flow
  in the set `P40 ⊂ S⁴ ∩ ℚ(√2)⁵` of `40` vectors, so that the least `k` for which `S^k` contains
  a finite universal set is at most `4` if the conjecture holds (`universal_S4_of_fiveCDC`);
* six even subgraphs covering each edge four times, which a bridgeless cubic graph has if it has
  six perfect matchings covering each edge twice (the Berge–Fulkerson conjecture,
  `exists_sixCover_of_perfectMatchings`): a flow in the set `P240 ⊂ S⁵ ∩ ℚ⁶` of `240` vectors.

Vectors with coordinates `cᵢ / s`, `c ∈ ℤⁿ`, are written `cvec s c`.
-/

namespace GraphPuzzles.UniversalFlow

open scoped BigOperators RealInnerProductSpace
open GraphPuzzles.LoopMultigraph GraphPuzzles.SixFlow

set_option linter.unusedSectionVars false

/-! ### Vectors with coordinates `cᵢ / s` -/

/-- The vector of `ℝⁿ` with coordinates `cᵢ / s`. -/
noncomputable def cvec {n : ℕ} (s : ℝ) (c : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (c i : ℝ) / s

@[simp] theorem cvec_apply {n : ℕ} (s : ℝ) (c : Fin n → ℤ) (i : Fin n) :
    cvec s c i = (c i : ℝ) / s := rfl

/-- The integer dot product. -/
def dot {n : ℕ} (c d : Fin n → ℤ) : ℤ := ∑ i, c i * d i

theorem inner_cvec {n : ℕ} (s : ℝ) (c d : Fin n → ℤ) :
    ⟪cvec s c, cvec s d⟫ = (dot c d : ℝ) / s ^ 2 := by
  rw [PiLp.inner_apply, dot, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [cvec_apply, RCLike.inner_apply, conj_trivial, Int.cast_mul]
  ring

theorem norm_sq_cvec {n : ℕ} (s : ℝ) (c : Fin n → ℤ) :
    ‖cvec s c‖ ^ 2 = (dot c c : ℝ) / s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_cvec]

theorem norm_cvec_eq_one {n : ℕ} {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : s ^ 2 = N) {c : Fin n → ℤ}
    (hc : dot c c = N) : ‖cvec s c‖ = 1 := by
  have h := norm_sq_cvec s c
  rw [hc, hN, Int.cast_natCast, div_self (by
    have : (0 : ℝ) < N := by rw [← hN]; positivity
    exact this.ne')] at h
  have h0 : 0 ≤ ‖cvec s c‖ := norm_nonneg _
  nlinarith

theorem cvec_injective {n : ℕ} {s : ℝ} (hs : s ≠ 0) :
    Function.Injective (cvec (n := n) s) := by
  intro c d h
  funext i
  have := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
  simp only [cvec_apply] at this
  exact_mod_cast (div_left_inj₀ hs).mp this

/-- `cvec s` as an additive map. -/
noncomputable def cvecHom (n : ℕ) (s : ℝ) : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun := cvec s
  map_zero' := by ext i; simp
  map_add' c d := by ext i; simp [add_div]

@[simp] theorem cvecHom_apply (n : ℕ) (s : ℝ) (c : Fin n → ℤ) : cvecHom n s c = cvec s c := rfl

/-! ### Flows from covers -/

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A family of integer flows is a flow with values in `ℤᵏ`. -/
theorem isFlow_pi {G : LoopMultigraph V E} {k : ℕ} {d : Fin k → E → ℤ}
    (hd : ∀ i, IsFlow G (d i)) : IsFlow G (fun e i ↦ d i e) := by
  intro v
  funext i
  have h := div_map (G := G) (Pi.evalAddMonoidHom (fun _ : Fin k ↦ ℤ) i) (fun e i ↦ d i e) v
  simp only [Pi.evalAddMonoidHom_apply] at h
  rw [Pi.zero_apply, ← h]
  exact hd i v

/-- The number of members of a family of edge sets that contain `e`. -/
def coverCount {k : ℕ} (D : Fin k → Finset E) (e : E) : ℕ :=
  (Finset.univ.filter fun i ↦ e ∈ D i).card

/-- **Even-subgraph covers give unit-vector flows.** If even subgraphs `D₁, …, D_k` cover each edge
exactly `m` times, then their circulations `dᵢ` give the flow `e ↦ (d₁ e, …, d_k e) / s` with
`s² = m`; its value at `e` has the coordinate `±1/s` exactly where `e ∈ Dᵢ` and `0` elsewhere. -/
theorem exists_flow_of_cover (G : LoopMultigraph V E) {k : ℕ} (D : Fin k → Finset E)
    (hD : ∀ i, G.IsEvenEdgeSet (D i)) (s : ℝ) :
    ∃ c : E → Fin k → ℤ, IsFlow G (fun e ↦ cvec s (c e)) ∧
      ∀ e i, (e ∈ D i → c e i = 1 ∨ c e i = -1) ∧ (e ∉ D i → c e i = 0) := by
  have h := fun i ↦ exists_circulation (G := G) (hD i)
  choose d hd hd1 hd0 using h
  refine ⟨fun e i ↦ d i e, ?_, fun e i ↦ ⟨hd1 i e, hd0 i e⟩⟩
  exact (isFlow_pi hd).map (cvecHom k s)

/-- The integer vectors with entries in `{-1, 0, 1}` and exactly `m` non-zero entries. -/
def suppCodes (k m : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ ↦ trit).filter fun c ↦ dot c c = m

theorem code_mem_suppCodes {k : ℕ} {D : Fin k → Finset E} {m : ℕ} {e : E} {c : Fin k → ℤ}
    (hc : ∀ i, (e ∈ D i → c i = 1 ∨ c i = -1) ∧ (e ∉ D i → c i = 0))
    (hm : coverCount D e = m) : c ∈ suppCodes k m := by
  have hsq : ∀ i, c i * c i = if e ∈ D i then 1 else 0 := by
    intro i
    by_cases h : e ∈ D i
    · rcases (hc i).1 h with h' | h' <;> simp [h, h']
    · simp [h, (hc i).2 h]
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
  · rw [mem_trit]
    by_cases h : e ∈ D i
    · rcases (hc i).1 h with h' | h' <;> omega
    · rw [(hc i).2 h]; omega
  · rw [dot, Finset.sum_congr rfl fun i _ ↦ hsq i, ← hm, coverCount, Finset.card_filter]
    push_cast
    rfl

/-- The flow of `exists_flow_of_cover` takes its values in `cvec s '' suppCodes k m`. -/
theorem exists_suppCodes_flow_of_cover (G : LoopMultigraph V E) {k m : ℕ} (D : Fin k → Finset E)
    (hD : ∀ i, G.IsEvenEdgeSet (D i)) (hm : ∀ e, coverCount D e = m) (s : ℝ) :
    ∃ F : E → EuclideanSpace ℝ (Fin k), IsFlow G F ∧ ∀ e, F e ∈ (suppCodes k m).image (cvec s) := by
  obtain ⟨c, hc, hce⟩ := exists_flow_of_cover G D hD s
  exact ⟨_, hc, fun e ↦ Finset.mem_image.mpr ⟨c e, code_mem_suppCodes (hce e) (hm e), rfl⟩⟩

/-! ### The sets of `12`, `40` and `240` vectors -/

/-- The `12` vectors of `ℝ³` with two coordinates `±1/√2` and one coordinate `0`. -/
noncomputable def P12 : Finset (EuclideanSpace ℝ (Fin 3)) := (suppCodes 3 2).image (cvec √2)

/-- The `40` vectors of `ℝ⁵` with two coordinates `±1/√2` and three coordinates `0`. -/
noncomputable def P40 : Finset (EuclideanSpace ℝ (Fin 5)) := (suppCodes 5 2).image (cvec √2)

/-- The `240` vectors of `ℝ⁶` with four coordinates `±1/2` and two coordinates `0`. -/
noncomputable def P240 : Finset (EuclideanSpace ℝ (Fin 6)) := (suppCodes 6 4).image (cvec 2)

theorem card_suppCodes_3_2 : (suppCodes 3 2).card = 12 := by decide +kernel
theorem card_suppCodes_5_2 : (suppCodes 5 2).card = 40 := by decide +kernel
theorem card_suppCodes_6_4 : (suppCodes 6 4).card = 240 := by decide +kernel

theorem sqrt2_ne_zero : (√2 : ℝ) ≠ 0 := by positivity

theorem card_P12 : P12.card = 12 := by
  rw [P12, Finset.card_image_of_injective _ (cvec_injective sqrt2_ne_zero), card_suppCodes_3_2]

theorem card_P40 : P40.card = 40 := by
  rw [P40, Finset.card_image_of_injective _ (cvec_injective sqrt2_ne_zero), card_suppCodes_5_2]

theorem card_P240 : P240.card = 240 := by
  rw [P240, Finset.card_image_of_injective _ (cvec_injective two_ne_zero), card_suppCodes_6_4]

theorem norm_of_mem_suppCodes_image {k m : ℕ} {s : ℝ} (hs : 0 < s) (hm : s ^ 2 = m)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ (suppCodes k m).image (cvec s)) : ‖x‖ = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  exact norm_cvec_eq_one hs hm (Finset.mem_filter.mp hc).2

theorem sqrt2_sq : (√2 : ℝ) ^ 2 = ((2 : ℕ) : ℝ) := by
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- `P12 ⊂ S²`. -/
theorem norm_of_mem_P12 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ P12) : ‖x‖ = 1 :=
  norm_of_mem_suppCodes_image (by positivity) sqrt2_sq hx

/-- `P40 ⊂ S⁴`. -/
theorem norm_of_mem_P40 {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ P40) : ‖x‖ = 1 :=
  norm_of_mem_suppCodes_image (by positivity) sqrt2_sq hx

/-- `P240 ⊂ S⁵`. -/
theorem norm_of_mem_P240 {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P240) : ‖x‖ = 1 :=
  norm_of_mem_suppCodes_image (by norm_num) (by norm_num) hx

/-- The coordinates of the vectors of `P40` lie in `ℚ(√2)`. -/
theorem coord_of_mem_P40 {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ P40) (i : Fin 5) :
    ∃ q r : ℚ, x i = q + r * √2 := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨0, (c i : ℚ) / 2, ?_⟩
  rw [cvec_apply]
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  push_cast
  linear_combination -(c i : ℝ) / 2 * h2

/-- The coordinates of the vectors of `P240` are rational. -/
theorem coord_of_mem_P240 {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P240) (i : Fin 6) :
    ∃ q : ℚ, x i = q := by
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(c i : ℚ) / 2, by rw [cvec_apply]; push_cast; ring⟩

/-! ### Nowhere-zero `4`-flows and three even subgraphs -/

theorem coverCount_three {D : Fin 3 → Finset E} (e : E) :
    coverCount D e = (if e ∈ D 0 then 1 else 0) + (if e ∈ D 1 then 1 else 0) +
      (if e ∈ D 2 then 1 else 0) := by
  rw [coverCount, Finset.card_filter, Fin.sum_univ_three]

/-- A graph with a nowhere-zero `4`-flow has three even subgraphs covering each edge exactly
twice: the odd support `D₁` of the flow `φ`, the odd support `D₂` of `(φ - d) / 2` for a
`{0, ±1}`-flow `d ≡ φ (mod 2)`, and `D₁ △ D₂`. -/
theorem exists_threeCover_of_fourFlow (G : LoopMultigraph V E) (φ : E → ℤ) (hφ : IsFlow G φ)
    (hb : ∀ e, 0 < |φ e| ∧ |φ e| < 4) :
    ∃ D : Fin 3 → Finset E, (∀ i, G.IsEvenEdgeSet (D i)) ∧ ∀ e, coverCount D e = 2 := by
  obtain ⟨d, hd, hdmod⟩ := exists_parity_flow (G := G) φ (fun v ↦ by rw [hφ v]; exact dvd_zero 2)
  have hpar : ∀ e, 2 ∣ φ e - d e := fun e ↦ Int.ModEq.dvd (hdmod e).1
  let g : E → ℤ := fun e ↦ (φ e - d e) / 2
  have hg2 : ∀ e, 2 * g e = φ e - d e := fun e ↦ Int.mul_ediv_cancel' (hpar e)
  have hgflow : IsFlow G g := by
    intro v
    have h2 : (2 : ℤ) • g = φ - d := funext fun e ↦ by simp [hg2 e]
    have := (hφ.sub hd) v
    rw [← h2, div_zsmul, smul_eq_mul] at this
    omega
  refine ⟨![oddSupport φ, oddSupport g, oddSupport (φ + g)], fun i ↦ ?_, fun e ↦ ?_⟩
  · have hev : ∀ f : E → ℤ, IsFlow G f → G.IsEvenEdgeSet (oddSupport f) :=
      fun f hf ↦ oddSupport_even fun v ↦ by rw [hf v]; exact dvd_zero 2
    fin_cases i
    · exact hev _ hφ
    · exact hev _ hgflow
    · exact hev _ (hφ.add hgflow)
  · rw [coverCount_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, oddSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    have h1 := hb e
    have h2 := (hdmod e).2
    have h3 := (hdmod e).1
    have h4 := hg2 e
    rw [abs_lt] at h2
    rw [abs_lt, lt_abs] at h1
    unfold Int.ModEq at h3
    split_ifs <;> omega

/-- **Introduction, the set of `12` vectors.** A graph with a nowhere-zero `4`-flow has a flow with
values in `P12 ⊂ S²`. -/
theorem exists_P12_flow_of_fourFlow (G : LoopMultigraph V E) (φ : E → ℤ) (hφ : IsFlow G φ)
    (hb : ∀ e, 0 < |φ e| ∧ |φ e| < 4) :
    ∃ F : E → EuclideanSpace ℝ (Fin 3), IsFlow G F ∧ ∀ e, F e ∈ P12 := by
  obtain ⟨D, hD, hc⟩ := exists_threeCover_of_fourFlow G φ hφ hb
  exact exists_suppCodes_flow_of_cover G D hD hc √2

/-! ### The five-cycle double cover conjecture and the set of `40` vectors -/

/-- The **five-cycle double cover conjecture** of Celmins and Preissmann (Conjecture 4.1.4 of
Zhang's monograph): every bridgeless graph has five even subgraphs covering each edge exactly
twice. -/
def FiveCycleDoubleCoverConjecture.{u, v} : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), G.IsBridgeless →
      ∃ D : Fin 5 → Finset E, (∀ i, G.IsEvenEdgeSet (D i)) ∧ ∀ e, coverCount D e = 2

/-- Five even subgraphs covering each edge twice give a flow with values in `P40`. -/
theorem exists_P40_flow_of_cover (G : LoopMultigraph V E) (D : Fin 5 → Finset E)
    (hD : ∀ i, G.IsEvenEdgeSet (D i)) (hc : ∀ e, coverCount D e = 2) :
    ∃ F : E → EuclideanSpace ℝ (Fin 5), IsFlow G F ∧ ∀ e, F e ∈ P40 :=
  exists_suppCodes_flow_of_cover G D hD hc √2

/-- **Introduction.** If the five-cycle double cover conjecture holds, then every bridgeless
graph has a flow with values in the set `P40` of `40` unit vectors of `ℝ⁵`. -/
theorem exists_P40_flow_of_fiveCDC.{u, v} (h : FiveCycleDoubleCoverConjecture.{u, v})
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (hG : G.IsBridgeless) :
    ∃ F : E → EuclideanSpace ℝ (Fin 5), IsFlow G F ∧ ∀ e, F e ∈ P40 := by
  obtain ⟨D, hD, hc⟩ := h V E G hG
  exact exists_P40_flow_of_cover G D hD hc

/-- **Introduction: the least `k` is at most `4` if the five-cycle double cover conjecture
holds.** There is then a finite set of unit vectors of `ℝ⁵` such that every bridgeless graph has
a flow with values in it. -/
theorem universal_S4_of_fiveCDC.{u, v} (h : FiveCycleDoubleCoverConjecture.{u, v}) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 5)), (∀ x ∈ P, ‖x‖ = 1) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LoopMultigraph V E), G.IsBridgeless →
          ∃ F : E → EuclideanSpace ℝ (Fin 5), IsFlow G F ∧ ∀ e, F e ∈ P :=
  ⟨P40, fun _ hx ↦ norm_of_mem_P40 hx, fun _ _ _ _ _ _ G hG ↦ exists_P40_flow_of_fiveCDC h G hG⟩

/-! ### Six perfect matchings and the set of `240` vectors -/

/-- Six even subgraphs covering each edge four times give a flow with values in `P240`. -/
theorem exists_P240_flow_of_cover (G : LoopMultigraph V E) (D : Fin 6 → Finset E)
    (hD : ∀ i, G.IsEvenEdgeSet (D i)) (hc : ∀ e, coverCount D e = 4) :
    ∃ F : E → EuclideanSpace ℝ (Fin 6), IsFlow G F ∧ ∀ e, F e ∈ P240 :=
  exists_suppCodes_flow_of_cover G D hD hc 2

/-- In a cubic graph, the complements of six perfect matchings covering each edge exactly twice
are six even subgraphs covering each edge exactly four times. -/
theorem exists_sixCover_of_perfectMatchings (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) (M : Fin 6 → Finset E) (hM : ∀ i v, G.degreeIn (M i) v = 1)
    (hc : ∀ e, coverCount M e = 2) :
    ∃ D : Fin 6 → Finset E, (∀ i, G.IsEvenEdgeSet (D i)) ∧ ∀ e, coverCount D e = 4 := by
  refine ⟨fun i ↦ Finset.univ \ M i, fun i ↦ ?_, fun e ↦ ?_⟩
  · rw [isEvenEdgeSet_iff_even_degree]
    intro v
    show Even (G.degreeIn (Finset.univ \ M i) v)
    have := degreeIn_add_compl (H := G) (M i) v
    rw [hM i v, hcubic v] at this
    exact ⟨1, by omega⟩
  · have h := hc e
    rw [coverCount] at h ⊢
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 6))) (fun i ↦ e ∈ M i)
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have : (Finset.univ.filter fun i ↦ e ∈ Finset.univ \ M i) =
        Finset.univ.filter fun i ↦ ¬ e ∈ M i := by
      ext i; simp
    rw [this]
    omega

end GraphPuzzles.UniversalFlow
