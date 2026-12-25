module

public import GraphPuzzles.ComplexFlow.CycleRemarks
public import GraphPuzzles.ComplexFlow.Expansion

@[expose] public section

/-!
# The optimal flow on the torus, and Gáborik's tessellation property

End of §5 of the paper.

**Flow triangles** (MMRT23, Proposition 14 and p. 6; Gáborik, Definition 7).  For a dart flow
`F` and a vertex `v`, the three values `F u v` on the darts pointing to `v` sum to zero; chained
head to tail in the anticlockwise order (`chainOrd`, `chainVal`) they bound the flow triangle
`flowTri F v`, placed with centroid `0`.  Its corners are `triPt F v j = (φ_{j-1} - φ_j) / 3`,
and the side `side F v u` from `triPt F v j` to `triPt F v (j + 1)`, where `φ_j = F u v`, is the
side corresponding to the dart `u → v`.

**Definition 8** (`IsTTri`): a `T`-triangulation of a walk `W = v₀ ⋯ v_k` is a family of sets
`T₀, …, T_k`, each `Tᵢ` a translate of `flowTri F vᵢ`, such that `Tᵢ ∩ Tᵢ₊₁` is the side
corresponding to the edge `vᵢvᵢ₊₁`, that is, the translate of `side F vᵢ vᵢ₊₁` in `Tᵢ` and the
translate of `side F vᵢ₊₁ vᵢ` in `Tᵢ₊₁` (the two sides representing the edge coincide).

**Definition 10** (`AdmitsTessellation`): for every walk with `v₀ ≠ v_k` and every
`T`-triangulation of it, `T₀` and `T_k` have disjoint interiors; for every closed walk, they have
disjoint interiors or coincide.

**Results** for the optimal flow `fopt` (as the dart flow `dartOf fopt`):

* `isFlowTriangulation`: the flow triangles form a `2D (1+R)`-flow triangulation (Definition 7):
  the chains are anticlockwise, the side for `u → v` is the segment `[p, p + F u v]`, its length
  lies in `[1, R]`, and the two sides of an edge are attachable (translates of each other, with
  the translated triangles having disjoint interiors).
* `admits_tessellation`: the flow triangulation admits a tessellation (Definition 10).  As in
  the paper, the triangles glued along their sides by translations lie in a doubly periodic
  arrangement of tiles:
  the translates `flowTri F v + c_v + m g₁ + n g₂` (`c_v = ez (cZ v)`, `g₁ = ez (21, 42)`,
  `g₂ = ez (42, 21)`) have pairwise disjoint interiors (`tiles_disjoint`), and the triangles of
  any `T`-triangulation of a walk are such tiles, up to a common translation (`walk_shift`).
* `torus_embedding`: the positive turns give at each vertex a cyclic order of its neighbours; the
  faces of the resulting embedding are the nine-cycle, the three pentagons and the hexagon of
  Lemma 2.1 (lengths `9, 5, 5, 5, 6`), each dart lying on exactly one face, and
  `|V| - |E| + |F| = 10 - 15 + 5 = 0`; by the classification of surfaces (not formalized here),
  an orientable closed surface of Euler characteristic `0` is the torus.

All coordinates are in the lattice `ez (ℤ × ℤ)`, `ez (a, b) = (R/21)(a + bω)`, and all
geometric checks reduce to the integer cross product `crossZ`.
-/

namespace GraphPuzzles.ComplexFlow

open Set Real

/-! ### Flow triangles and Definitions 8 and 10 -/

section Defs

variable (F : Fin 10 → Fin 10 → ℂ)

/-- The value on the dart from the `j`-th neighbour into `v`. -/
def incV (v : Fin 10) (j : Fin 3) : ℂ := F (nb v j) v

/-- The anticlockwise chain order of the incoming values at `v`. -/
noncomputable def chainOrd (v : Fin 10) : Fin 3 → Fin 3 :=
  if 0 < cross (incV F v 0) (incV F v 1) then ![0, 1, 2] else ![0, 2, 1]

/-- The incoming values in chain order. -/
noncomputable def chainVal (v : Fin 10) (j : Fin 3) : ℂ := incV F v (chainOrd F v j)

/-- The corners of the flow triangle (centroid `0`). -/
noncomputable def triPt (v : Fin 10) (j : Fin 3) : ℂ := (chainVal F v (j - 1) - chainVal F v j) / 3

/-- **The flow triangle** of `v`. -/
noncomputable def flowTri (v : Fin 10) : Set ℂ := convexHull ℝ (range (triPt F v))

/-- The position in the chain of the dart from `u`. -/
noncomputable def sideIdx (v u : Fin 10) : Fin 3 :=
  if nb v (chainOrd F v 0) = u then 0 else if nb v (chainOrd F v 1) = u then 1 else 2

/-- The side of the flow triangle of `v` corresponding to the dart `u → v`. -/
noncomputable def side (v u : Fin 10) : Set ℂ :=
  segment ℝ (triPt F v (sideIdx F v u)) (triPt F v (sideIdx F v u + 1))

/-- The translate of a set. -/
def tr (t : ℂ) (S : Set ℂ) : Set ℂ := (t + ·) '' S

/-- **Gáborik, Definition 8.** `T` is a `T`-triangulation of the walk `W = v₀ ⋯ v_k`. -/
def IsTTri {k : ℕ} (W : Fin (k + 1) → Fin 10) (T : Fin (k + 1) → Set ℂ) : Prop :=
  (∀ i : Fin k, adjB (W i.castSucc) (W i.succ) = true) ∧
  (∃ τ : Fin (k + 1) → ℂ, ∀ i, T i = tr (τ i) (flowTri F (W i)) ∧
    ∀ i : Fin k, T i.castSucc ∩ T i.succ = tr (τ i.castSucc) (side F (W i.castSucc) (W i.succ)) ∧
      T i.castSucc ∩ T i.succ = tr (τ i.succ) (side F (W i.succ) (W i.castSucc)))

/-- **Gáborik, Definition 10.** The flow triangulation admits a tessellation. -/
def AdmitsTessellation : Prop :=
  ∀ (k : ℕ) (W : Fin (k + 1) → Fin 10) (T : Fin (k + 1) → Set ℂ), IsTTri F W T →
    (W 0 ≠ W (Fin.last k) → Disjoint (interior (T 0)) (interior (T (Fin.last k)))) ∧
    (W 0 = W (Fin.last k) →
      Disjoint (interior (T 0)) (interior (T (Fin.last k))) ∨ T 0 = T (Fin.last k))

end Defs

/-! ### Planar geometry -/

theorem cross_add_right (d u v : ℂ) : cross d (u + v) = cross d u + cross d v := by
  unfold cross; simp only [Complex.add_re, Complex.add_im]; ring

theorem convex_cross_le (d : ℂ) (c : ℝ) : Convex ℝ {z : ℂ | cross d z ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  have : cross d (a • x + b • y) = a * cross d x + b * cross d y := by
    simp only [cross, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  rw [this]; nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem convex_cross_ge (d : ℂ) (c : ℝ) : Convex ℝ {z : ℂ | c ≤ cross d z} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  have : cross d (a • x + b • y) = a * cross d x + b * cross d y := by
    simp only [cross, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  rw [this]; nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem cross_le_hull {d t : ℂ} {p : Fin 3 → ℂ} {M : ℝ} (h : ∀ j, cross d (p j) ≤ M) :
    ∀ z ∈ tr t (convexHull ℝ (range p)), cross d z ≤ cross d t + M := by
  rintro _ ⟨w, hw, rfl⟩
  have hs : convexHull ℝ (range p) ⊆ {z | cross d z ≤ M} :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact h j) (convex_cross_le d M)
  have := hs hw
  simp only [Set.mem_ofPred_eq] at this
  rw [cross_add_right]; linarith

theorem cross_ge_hull {d t : ℂ} {p : Fin 3 → ℂ} {M : ℝ} (h : ∀ j, M ≤ cross d (p j)) :
    ∀ z ∈ tr t (convexHull ℝ (range p)), cross d t + M ≤ cross d z := by
  rintro _ ⟨w, hw, rfl⟩
  have hs : convexHull ℝ (range p) ⊆ {z | M ≤ cross d z} :=
    convexHull_min (by rintro _ ⟨j, rfl⟩; exact h j) (convex_cross_ge d M)
  have := hs hw
  simp only [Set.mem_ofPred_eq] at this
  rw [cross_add_right]; linarith

/-- Two sets on the two sides of a line have disjoint interiors. -/
theorem disjoint_interior_of_sep {d : ℂ} (hd : d ≠ 0) {A B : Set ℂ} {c : ℝ}
    (hA : ∀ z ∈ A, cross d z ≤ c) (hB : ∀ z ∈ B, c ≤ cross d z) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  have hn : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
  have key : ∀ ε : ℝ, cross d (z + (ε : ℂ) * (Complex.I * d)) =
      cross d z + ε * Complex.normSq d := by
    intro ε; simp only [cross, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzA
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp isOpen_interior z hzB
  have hdn : 0 < ‖d‖ + 1 := by positivity
  set ε : ℝ := min r r' / (2 * (‖d‖ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεd : ε * ‖d‖ < min r r' := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [lt_min hr hr', norm_nonneg d]
  have hnorm : ∀ s : ℝ, |s| = ε → ‖(s : ℂ) * (Complex.I * d)‖ = ε * ‖d‖ := by
    intro s hs
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hs]
  have h1 : z + (ε : ℂ) * (Complex.I * d) ∈ A := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm ε (abs_of_pos hε0)]
    exact lt_of_lt_of_le hεd (min_le_left _ _)
  have h2 : z + ((-ε : ℝ) : ℂ) * (Complex.I * d) ∈ B := by
    apply interior_subset
    apply hball'
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      hnorm (-ε) (by rw [abs_neg, abs_of_pos hε0])]
    exact lt_of_lt_of_le hεd (min_le_right _ _)
  have e1 := hA _ h1
  have e2 := hB _ h2
  rw [key] at e1 e2
  nlinarith

/-- Equal segments have the same endpoints, possibly exchanged. -/
theorem segment_endpoints {x y x' y' : ℂ} (h : segment ℝ x y = segment ℝ x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  by_cases hxy : x = y
  · subst hxy
    rw [segment_same] at h
    have h1 : x' ∈ ({x} : Set ℂ) := h ▸ left_mem_segment ℝ x' y'
    have h2 : y' ∈ ({x} : Set ℂ) := h ▸ right_mem_segment ℝ x' y'
    rw [mem_singleton_iff] at h1 h2
    exact Or.inl ⟨h1.symm, h2.symm⟩
  have hx' : x' ∈ segment ℝ x y := h ▸ left_mem_segment ℝ x' y'
  have hy' : y' ∈ segment ℝ x y := h ▸ right_mem_segment ℝ x' y'
  rw [segment_eq_image'] at hx' hy'
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hx'
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy'
  have hx : x ∈ segment ℝ (x + s • (y - x)) (x + t • (y - x)) := h ▸ left_mem_segment ℝ x y
  have hy : y ∈ segment ℝ (x + s • (y - x)) (x + t • (y - x)) := h ▸ right_mem_segment ℝ x y
  rw [segment_eq_image'] at hx hy
  obtain ⟨p, ⟨hp0, hp1⟩, hp⟩ := hx
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := hy
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have ep : (s + p * (t - s)) • (y - x) = 0 := by
    simp only at hp; linear_combination (norm := module) hp
  have eq : (s + q * (t - s) - 1) • (y - x) = 0 := by
    simp only at hq; linear_combination (norm := module) hq
  have ep' : s + p * (t - s) = 0 := (smul_eq_zero.mp ep).resolve_right hyx
  have eq' : s + q * (t - s) - 1 = 0 := (smul_eq_zero.mp eq).resolve_right hyx
  have e1 : (1 - p) * s = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) hs0, mul_nonneg hp0 ht0]
  have e2 : p * t = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hp1) hs0, mul_nonneg hp0 ht0]
  have e3 : (1 - q) * (1 - s) = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hs1), mul_nonneg hq0 (sub_nonneg.2 ht1)]
  have e4 : q * (1 - t) = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hs1), mul_nonneg hq0 (sub_nonneg.2 ht1)]
  have hst : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    rcases mul_eq_zero.1 e1 with h1 | h1
    · have hp : p = 1 := by linarith
      rw [hp, one_mul] at e2
      rw [e2] at e4
      have hq : q = 0 := by linarith
      rw [hq] at e3
      right; constructor <;> linarith
    · rw [h1] at e3
      have hq : q = 1 := by linarith
      rw [hq] at e4
      left; constructor <;> linarith
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; constructor <;> simp
  · right; constructor <;> simp

/-! ### Eisenstein coordinates -/

/-- The point `(R/21)(a + bω)`. -/
noncomputable def ez (p : ℤ × ℤ) : ℂ := ((RR / 21 : ℝ) : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * om)

/-- The integer cross product: `cross (ez p) (ez q) = κ · crossZ p q`. -/
def crossZ (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- The positive constant `κ = (R/21)² √3 / 2`. -/
noncomputable def kap : ℝ := (RR / 21) ^ 2 * (√3 / 2)

theorem kap_pos : 0 < kap := by unfold kap; have := RR_pos; positivity

theorem ez_re (p : ℤ × ℤ) : (ez p).re = RR / 21 * (p.1 - p.2 / 2) := by
  simp only [ez, om, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
  ring

theorem ez_im (p : ℤ × ℤ) : (ez p).im = RR / 21 * (p.2 * (√3 / 2)) := by
  simp only [ez, om, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
  ring

theorem cross_ez (p q : ℤ × ℤ) : cross (ez p) (ez q) = kap * crossZ p q := by
  rw [cross, ez_re, ez_re, ez_im, ez_im, kap, crossZ]; push_cast; ring

theorem ez_add (p q : ℤ × ℤ) : ez (p + q) = ez p + ez q := by
  simp only [ez, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem ez_sub (p q : ℤ × ℤ) : ez (p - q) = ez p - ez q := by
  simp only [ez, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem ez_zsmul (m : ℤ) (p : ℤ × ℤ) : ez (m • p) = (m : ℂ) * ez p := by
  simp only [ez, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring

theorem ez_zero : ez 0 = 0 := by simp [ez]

theorem ez_neg (p : ℤ × ℤ) : ez (-p) = -ez p := by
  simp only [ez, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem ez_injective : Function.Injective ez := by
  intro p q h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  rw [ez_im, ez_im] at h1
  rw [ez_re, ez_re] at h2
  have hR := RR_pos
  have hs : (0 : ℝ) < √3 := by positivity
  have e2 : (p.2 : ℝ) = q.2 := by
    have : RR / 21 * (√3 / 2) * (p.2 - q.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exfalso; have : 0 < RR / 21 * (√3 / 2) := by positivity
      linarith
    · linarith
  have e1 : (p.1 : ℝ) = q.1 := by
    have : RR / 21 * ((p.1 - q.1) - (p.2 - q.2) / 2) = 0 := by linarith
    rw [e2, sub_self, zero_div, sub_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exfalso; have : 0 < RR / 21 := by positivity
      linarith
    · linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem ez_ne_zero {p : ℤ × ℤ} (h : p ≠ 0) : ez p ≠ 0 := fun h' ↦ h (ez_injective (h'.trans ez_zero.symm))

/-! ### The optimal flow in Eisenstein coordinates -/

/-- `dartOf fopt u v = ez (dZ u v)`. -/
def dZ (u v : Fin 10) : ℤ × ℤ := (3 * sA u v, 3 * sB u v)

theorem dartOf_fopt_ez (u v : Fin 10) : dartOf fopt u v = ez (dZ u v) := by
  rw [dartOf_fopt, dartOf_f7, ez, dZ]; push_cast; ring

/-- The optimal dart flow. -/
noncomputable abbrev Fo : Fin 10 → Fin 10 → ℂ := dartOf fopt

theorem Fo_ez (u v : Fin 10) : Fo u v = ez (dZ u v) := dartOf_fopt_ez u v

def incZ (v : Fin 10) (j : Fin 3) : ℤ × ℤ := dZ (nb v j) v

def chainOrdZ (v : Fin 10) : Fin 3 → Fin 3 :=
  if 0 < crossZ (incZ v 0) (incZ v 1) then ![0, 1, 2] else ![0, 2, 1]

def chainZ (v : Fin 10) (j : Fin 3) : ℤ × ℤ := incZ v (chainOrdZ v j)

def ptZ (v : Fin 10) (j : Fin 3) : ℤ × ℤ :=
  (((chainZ v (j - 1)).1 - (chainZ v j).1) / 3, ((chainZ v (j - 1)).2 - (chainZ v j).2) / 3)

def sideIdxZ (v u : Fin 10) : Fin 3 :=
  if nb v (chainOrdZ v 0) = u then 0 else if nb v (chainOrdZ v 1) = u then 1 else 2

theorem ptZ_exact : ∀ v : Fin 10, ∀ j : Fin 3, (3 : ℤ) • ptZ v j = chainZ v (j - 1) - chainZ v j := by
  decide +kernel

theorem chainOrd_fopt (v : Fin 10) : chainOrd Fo v = chainOrdZ v := by
  unfold chainOrd chainOrdZ incV
  rw [Fo_ez, Fo_ez, cross_ez]
  have hk := kap_pos
  by_cases h : 0 < crossZ (incZ v 0) (incZ v 1)
  · rw [ite_eq_left h, ite_eq_left]
    have : (0 : ℝ) < crossZ (incZ v 0) (incZ v 1) := by exact_mod_cast h
    exact mul_pos hk this
  · rw [ite_eq_right h, ite_eq_right]
    have : ((crossZ (incZ v 0) (incZ v 1) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le this)

theorem chainVal_fopt (v : Fin 10) (j : Fin 3) : chainVal Fo v j = ez (chainZ v j) := by
  rw [chainVal, chainOrd_fopt, incV, Fo_ez]; rfl

theorem triPt_fopt (v : Fin 10) (j : Fin 3) : triPt Fo v j = ez (ptZ v j) := by
  rw [triPt, chainVal_fopt, chainVal_fopt, ← ez_sub, ← ptZ_exact, ez_zsmul]
  push_cast; ring

theorem sideIdx_fopt (v u : Fin 10) : sideIdx Fo v u = sideIdxZ v u := by
  rw [sideIdx, sideIdxZ, chainOrd_fopt]

theorem flowTri_fopt (v : Fin 10) : flowTri Fo v = convexHull ℝ (range (ez ∘ ptZ v)) := by
  rw [flowTri]
  congr 2
  funext j
  exact triPt_fopt v j

/-- The side endpoints in integer coordinates. -/
def sStart (v u : Fin 10) : ℤ × ℤ := ptZ v (sideIdxZ v u)
/-- The side endpoints in integer coordinates. -/
def sEnd (v u : Fin 10) : ℤ × ℤ := ptZ v (sideIdxZ v u + 1)

theorem side_fopt (v u : Fin 10) : side Fo v u = segment ℝ (ez (sStart v u)) (ez (sEnd v u)) := by
  rw [side, sideIdx_fopt, triPt_fopt, triPt_fopt]; rfl

/-! ### The periodic tiling -/

/-- The positions `c_v` of the tiles in one fundamental domain. -/
def cZ : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (-1, 9), (9, 17), (-6, -16), (-9, -10), (10, 1), (-10, 6), (16, 10), (8, -9),
    (-17, -8)]

/-- The periods `g₁ = (21, 42)` and `g₂ = (42, 21)`. -/
def g1 : ℤ × ℤ := (21, 42)
def g2 : ℤ × ℤ := (42, 21)

/-- The corners of the tile of `v` in the fundamental domain. -/
def tileZ (v : Fin 10) (j : Fin 3) : ℤ × ℤ := ptZ v j + cZ v

/-- The forced translation from the tile of `u` to that of `v` across the edge `uv`. -/
def deltaZ (u v : Fin 10) : ℤ × ℤ := sStart u v - sEnd v u

/-- The lattice coordinates of `deltaZ u v - (c_v - c_u)`. -/
def latZ (u v : Fin 10) : ℤ × ℤ :=
  let l := deltaZ u v - (cZ v - cZ u)
  ((2 * l.2 - l.1) / 63, (2 * l.1 - l.2) / 63)

theorem delta_lat : ∀ u v : Fin 10, adjB u v = true →
    deltaZ u v = cZ v - cZ u + (latZ u v).1 • g1 + (latZ u v).2 • g2 := by
  decide +kernel

/-- The two sides of an edge are opposite vectors, and nonzero. -/
theorem side_vectors : ∀ u v : Fin 10, adjB u v = true →
    sEnd u v - sStart u v = -(sEnd v u - sStart v u) ∧ sEnd u v - sStart u v ≠ 0 := by
  decide +kernel

/-- The candidate separating directions: the values of the flow. -/
def dirs : List (ℤ × ℤ) := (List.finRange 10).flatMap fun u ↦ (List.finRange 3).map fun j ↦ dZ u (nb u j)

theorem dirs_ne : ∀ d ∈ dirs, d ≠ 0 := by decide +kernel

/-- The integer separation check between the tile of `u` and the tile of `v` shifted by
`m g₁ + n g₂`. -/
def sepOK (d : ℤ × ℤ) (u v : Fin 10) (m n : ℤ) : Bool :=
  ((List.finRange 3).all fun i ↦ (List.finRange 3).all fun j ↦
    decide (crossZ d (tileZ u i) ≤ crossZ d (tileZ v j + m • g1 + n • g2))) ||
  ((List.finRange 3).all fun i ↦ (List.finRange 3).all fun j ↦
    decide (crossZ d (tileZ v j + m • g1 + n • g2) ≤ crossZ d (tileZ u i)))

/-- The finite check for the shifts with `|m|, |n| ≤ 1`. -/
def boxB : Bool :=
  (List.finRange 10).all fun u ↦ (List.finRange 10).all fun v ↦
    ([-1, 0, 1] : List ℤ).all fun m ↦ ([-1, 0, 1] : List ℤ).all fun n ↦
      decide (u = v ∧ m = 0 ∧ n = 0) || dirs.any fun d ↦ sepOK d u v m n

theorem boxB_eq : boxB = true := by decide +kernel

theorem tile_bounds : ∀ v : Fin 10, ∀ j : Fin 3,
    -882 ≤ crossZ g2 (tileZ v j) ∧ crossZ g2 (tileZ v j) ≤ 882 ∧
      -882 ≤ crossZ g1 (tileZ v j) ∧ crossZ g1 (tileZ v j) ≤ 882 := by
  decide +kernel

theorem crossZ_shift (d p : ℤ × ℤ) (m n : ℤ) :
    crossZ d (p + m • g1 + n • g2) = crossZ d p + m * crossZ d g1 + n * crossZ d g2 := by
  simp only [crossZ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The tile of `v` in the fundamental domain. -/
noncomputable def hullZ (v : Fin 10) : Set ℂ := convexHull ℝ (range (ez ∘ ptZ v))

/-- Separation of two tiles from an integer certificate. -/
theorem tiles_sep {d : ℤ × ℤ} (hd : d ≠ 0) {u v : Fin 10} {m n : ℤ} (t : ℂ)
    (h : ∀ i j, crossZ d (tileZ u i) ≤ crossZ d (tileZ v j + m • g1 + n • g2)) :
    Disjoint (interior (tr t (hullZ u)))
      (interior (tr (t + ez (cZ v - cZ u + m • g1 + n • g2)) (hullZ v))) := by
  have hk := kap_pos
  set M : ℤ := max (max (crossZ d (ptZ u 0)) (crossZ d (ptZ u 1))) (crossZ d (ptZ u 2)) with hM
  have hMi : ∀ i, crossZ d (ptZ u i) ≤ M := by
    intro i; fin_cases i <;> simp [hM]
  obtain ⟨i0, hi0⟩ : ∃ i0, crossZ d (ptZ u i0) = M := by
    rcases le_total (max (crossZ d (ptZ u 0)) (crossZ d (ptZ u 1))) (crossZ d (ptZ u 2)) with h2 | h2
    · exact ⟨2, by rw [hM, max_eq_right h2]⟩
    · rcases le_total (crossZ d (ptZ u 0)) (crossZ d (ptZ u 1)) with h1 | h1
      · exact ⟨1, by rw [hM, max_eq_left h2, max_eq_right h1]⟩
      · exact ⟨0, by rw [hM, max_eq_left h2, max_eq_left h1]⟩
  apply disjoint_interior_of_sep (ez_ne_zero hd) (c := cross (ez d) t + kap * M)
  · apply cross_le_hull
    intro j
    simp only [Function.comp, cross_ez]
    have : ((crossZ d (ptZ u j) : ℤ) : ℝ) ≤ M := by exact_mod_cast hMi j
    nlinarith
  · intro z hz
    have key := cross_ge_hull (d := ez d) (t := t + ez (cZ v - cZ u + m • g1 + n • g2))
      (p := ez ∘ ptZ v) (M := kap * (M - crossZ d (cZ v - cZ u + m • g1 + n • g2) : ℤ))
      (fun j ↦ by
        simp only [Function.comp, cross_ez]
        have h' := h i0 j
        simp only [tileZ] at h'
        have e1 : crossZ d (ptZ u i0 + cZ u) = crossZ d (ptZ u i0) + crossZ d (cZ u) := by
          simp only [crossZ, Prod.fst_add, Prod.snd_add]; ring
        have e2 : crossZ d (ptZ v j + cZ v + m • g1 + n • g2) = crossZ d (ptZ v j) +
            crossZ d (cZ v - cZ u + m • g1 + n • g2) + crossZ d (cZ u) := by
          simp only [crossZ, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [e1, e2, hi0] at h'
        have : ((M - crossZ d (cZ v - cZ u + m • g1 + n • g2) : ℤ) : ℝ) ≤ crossZ d (ptZ v j) := by
          exact_mod_cast (by linarith : M - crossZ d (cZ v - cZ u + m • g1 + n • g2) ≤
            crossZ d (ptZ v j))
        nlinarith) z hz
    rw [cross_add_right, cross_ez] at key
    push_cast at key
    linarith

/-- **The tiling.** Two tiles `flowTri F u + c_u` and `flowTri F v + c_v + m g₁ + n g₂` (both
translated by `t`) have disjoint interiors unless they are the same tile. -/
theorem tiles_disjoint (u v : Fin 10) (m n : ℤ) (t : ℂ) (hne : ¬ (u = v ∧ m = 0 ∧ n = 0)) :
    Disjoint (interior (tr t (hullZ u)))
      (interior (tr (t + ez (cZ v - cZ u + m • g1 + n • g2)) (hullZ v))) := by
  -- the reversed separation: swap the roles of the two tiles
  have rev : ∀ {d : ℤ × ℤ}, d ≠ 0 →
      (∀ i j, crossZ d (tileZ v j + m • g1 + n • g2) ≤ crossZ d (tileZ u i)) →
      Disjoint (interior (tr t (hullZ u)))
        (interior (tr (t + ez (cZ v - cZ u + m • g1 + n • g2)) (hullZ v))) := by
    intro d hd h
    have h' : ∀ j i, crossZ d (tileZ v j) ≤ crossZ d (tileZ u i + (-m) • g1 + (-n) • g2) := by
      intro j i
      have := h i j
      rw [crossZ_shift] at this ⊢
      linarith
    have hs := tiles_sep hd (t + ez (cZ v - cZ u + m • g1 + n • g2)) h'
    have he : t + ez (cZ v - cZ u + m • g1 + n • g2) + ez (cZ u - cZ v + (-m) • g1 + (-n) • g2) = t := by
      rw [add_assoc, ← ez_add]
      have : cZ v - cZ u + m • g1 + n • g2 + (cZ u - cZ v + (-m) • g1 + (-n) • g2) = 0 := by
        simp only [neg_smul]; abel
      rw [this, ez_zero, add_zero]
    rw [he] at hs
    exact hs.symm
  by_cases hm : |m| ≤ 1
  · by_cases hn : |n| ≤ 1
    · have hb := boxB_eq
      simp only [boxB, List.all_eq_true, List.mem_finRange, true_implies] at hb
      have hm' : m ∈ ([-1, 0, 1] : List ℤ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; rw [abs_le] at hm; omega
      have hn' : n ∈ ([-1, 0, 1] : List ℤ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; rw [abs_le] at hn; omega
      have hc := hb u v m hm' n hn'
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
      rcases hc with hc | ⟨d, hd, hsep⟩
      · exact absurd hc hne
      · simp only [sepOK, Bool.or_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
          decide_eq_true_eq] at hsep
        rcases hsep with hsep | hsep
        · exact tiles_sep (dirs_ne d hd) t hsep
        · exact rev (dirs_ne d hd) (fun i j ↦ hsep i j)
    · -- far in the direction of `g₂`: separate by `cross g₁`
      have hg12 : crossZ g1 g1 = 0 ∧ crossZ g1 g2 = -1323 := by decide
      rw [abs_le, not_and_or] at hn
      push Not at hn
      rcases hn with hn | hn
      · apply tiles_sep (d := g1) (by decide) t
        intro i j
        rw [crossZ_shift, hg12.1, hg12.2]
        have := tile_bounds u i; have := tile_bounds v j
        nlinarith
      · apply rev (d := g1) (by decide)
        intro i j
        rw [crossZ_shift, hg12.1, hg12.2]
        have := tile_bounds u i; have := tile_bounds v j
        nlinarith
  · have hg22 : crossZ g2 g1 = 1323 ∧ crossZ g2 g2 = 0 := by decide
    rw [abs_le, not_and_or] at hm
    push Not at hm
    rcases hm with hm | hm
    · apply rev (d := g2) (by decide)
      intro i j
      rw [crossZ_shift, hg22.1, hg22.2]
      have := tile_bounds u i; have := tile_bounds v j
      nlinarith
    · apply tiles_sep (d := g2) (by decide) t
      intro i j
      rw [crossZ_shift, hg22.1, hg22.2]
      have := tile_bounds u i; have := tile_bounds v j
      nlinarith

/-! ### Triangulations of walks are made of tiles -/

theorem tr_segment (t a b : ℂ) : tr t (segment ℝ a b) = segment ℝ (t + a) (t + b) :=
  segment_translate_image ℝ t a b

theorem tr_zero (S : Set ℂ) : tr 0 S = S := by simp [tr]

/-- The translation between consecutive triangles of a `T`-triangulation is forced. -/
theorem step_forced {u v : Fin 10} (huv : adjB u v = true) {τu τv : ℂ}
    (h : tr τu (side Fo u v) = tr τv (side Fo v u)) : τv = τu + ez (deltaZ u v) := by
  rw [side_fopt, side_fopt, tr_segment, tr_segment] at h
  obtain ⟨hv1, hv2⟩ := side_vectors u v huv
  rcases segment_endpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    have h3 : ez (sEnd u v - sStart u v) = ez (sEnd v u - sStart v u) := by
      rw [ez_sub, ez_sub]; linear_combination h2 - h1
    have h4 := ez_injective h3
    rw [hv1] at h4
    apply hv2
    rw [hv1]
    have a1 := congrArg Prod.fst h4
    have a2 := congrArg Prod.snd h4
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] at a1 a2
    ext <;> simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero] <;> omega
  · unfold deltaZ
    rw [ez_sub]
    linear_combination -h1

/-- Along a `T`-triangulation of a walk, every triangle is a tile of the periodic tiling,
translated by the common vector `τ₀ - c_{v₀}`. -/
theorem walk_shift {k : ℕ} {W : Fin (k + 1) → Fin 10} {τ : Fin (k + 1) → ℂ}
    (hw : ∀ i : Fin k, adjB (W i.castSucc) (W i.succ) = true)
    (hstep : ∀ i : Fin k, τ i.succ = τ i.castSucc + ez (deltaZ (W i.castSucc) (W i.succ))) :
    ∀ i : Fin (k + 1), ∃ m n : ℤ, τ i = τ 0 + ez (cZ (W i) - cZ (W 0) + m • g1 + n • g2) := by
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨0, 0, by simp [ez_zero]⟩
  | succ i ih =>
    obtain ⟨m, n, h⟩ := ih
    refine ⟨m + (latZ (W i.castSucc) (W i.succ)).1, n + (latZ (W i.castSucc) (W i.succ)).2, ?_⟩
    rw [hstep i, h, delta_lat _ _ (hw i), add_assoc, ← ez_add]
    congr 2
    simp only [add_smul]; abel

/-- **The optimal flow triangulation admits a tessellation** (Gáborik, Definition 10). -/
theorem admits_tessellation : AdmitsTessellation Fo := by
  intro k W T ⟨hw, τ, hτ⟩
  have hT : ∀ i, T i = tr (τ i) (hullZ (W i)) := fun i ↦ by rw [(hτ i).1, flowTri_fopt]; rfl
  have hstep : ∀ i : Fin k, τ i.succ = τ i.castSucc + ez (deltaZ (W i.castSucc) (W i.succ)) := by
    intro i
    exact step_forced (hw i) (((hτ i.castSucc).2 i).1.symm.trans ((hτ i.castSucc).2 i).2)
  obtain ⟨m, n, hk⟩ := walk_shift hw hstep (Fin.last k)
  have hTk : T (Fin.last k) =
      tr (τ 0 + ez (cZ (W (Fin.last k)) - cZ (W 0) + m • g1 + n • g2)) (hullZ (W (Fin.last k))) := by
    rw [hT, hk]
  refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
  · rw [hT 0, hTk]
    exact tiles_disjoint _ _ m n _ (fun h ↦ hne h.1)
  · by_cases hmn : m = 0 ∧ n = 0
    · right
      rw [hT 0, hTk, hmn.1, hmn.2, ← heq]
      simp [ez_zero]
    · left
      rw [hT 0, hTk]
      exact tiles_disjoint _ _ m n _ (fun h ↦ hmn h.2)

/-! ### The flow triangles form a flow triangulation (Definition 7) -/

theorem chain_anticlockwise_Z : ∀ v : Fin 10, 0 < crossZ (chainZ v 0) (chainZ v 1) := by
  decide +kernel

theorem side_dart_Z : ∀ u v : Fin 10, adjB u v = true →
    nb v (chainOrdZ v (sideIdxZ v u)) = u ∧ sEnd v u - sStart v u = dZ u v := by
  decide +kernel

/-- **Definition 7 for the optimal flow.** The chain at every vertex is anticlockwise; the side of
the flow triangle of `v` for the dart `u → v` runs from a corner `p` to `p + F u v`, and has
length in `[1, R]`; the two sides representing an edge `uv` are attachable: a translation maps
the side of `T_u` onto the side of `T_v` and the translated `T_u` and `T_v` have disjoint
interiors. -/
theorem isFlowTriangulation :
    (∀ v, 0 < cross (chainVal Fo v 0) (chainVal Fo v 1)) ∧
    (∀ u v, adjB u v = true → ∃ p : ℂ, side Fo v u = segment ℝ p (p + Fo u v) ∧
      InR ‖Fo u v‖) ∧
    (∀ u v, adjB u v = true → ∃ δ : ℂ, tr δ (side Fo u v) = side Fo v u ∧
      Disjoint (interior (tr δ (flowTri Fo u))) (interior (flowTri Fo v))) := by
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [chainVal_fopt, chainVal_fopt, cross_ez]
    have := chain_anticlockwise_Z v
    have hk := kap_pos
    have : (0 : ℝ) < crossZ (chainZ v 0) (chainZ v 1) := by exact_mod_cast this
    positivity
  · refine ⟨ez (sStart v u), ?_, ?_⟩
    · rw [side_fopt, Fo_ez, ← (side_dart_Z u v huv).2, ez_sub]
      unfold sStart sEnd; ring_nf
    · rw [norm_dartOf]; exact fopt_InR _
  · obtain ⟨hv1, -⟩ := side_vectors u v huv
    refine ⟨-ez (deltaZ u v), ?_, ?_⟩
    · have e1 : -ez (deltaZ u v) + ez (sStart u v) = ez (sEnd v u) := by
        rw [deltaZ, ez_sub]; ring
      have e2 : -ez (deltaZ u v) + ez (sEnd u v) = ez (sStart v u) := by
        have : sEnd u v = sStart u v + (sEnd u v - sStart u v) := by abel
        rw [this, hv1, ez_add, ez_neg, ez_sub, deltaZ, ez_sub]; ring
      rw [side_fopt, side_fopt, tr_segment, e1, e2, segment_symm]
    · have hne : ¬ (u = v ∧ (latZ u v).1 = 0 ∧ (latZ u v).2 = 0) := by
        rintro ⟨rfl, -⟩
        revert huv; revert u; decide
      have hd := tiles_disjoint u v (latZ u v).1 (latZ u v).2 (-ez (deltaZ u v)) hne
      rw [← delta_lat u v huv, neg_add_cancel, tr_zero] at hd
      rw [flowTri_fopt, flowTri_fopt]
      exact hd

/-! ### The positive-turn embedding on the torus -/

theorem dartFlow_Fo : DartFlow Fo := dartFlow_of isVFlow_fopt

theorem normed_Fo : Normed Fo := normed_of fopt_InR

theorem stdTriples_crossZ : ∀ c : Fin 10, ∀ i j : Fin 3, i ≠ j →
    (crossZ (dZ c (nb c i)) (dZ c (nb c j)) < 0 ↔ (nb c i, c, nb c j) ∈ stdTriples) := by
  decide +kernel

/-- For the optimal flow itself the positive turns are exactly the turns along the nine-cycle,
the three pentagons and the hexagon of Lemma 2.1. -/
theorem positive_turns_fopt (x c y : Fin 10) (hx : adjB c x = true) (hy : adjB c y = true)
    (hxy : x ≠ y) : 0 < turn Fo x c y ↔ (x, c, y) ∈ stdTriples := by
  obtain ⟨i, rfl⟩ := (adjB_iff c x).1 hx
  obtain ⟨j, rfl⟩ := (adjB_iff c y).1 hy
  have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
  rw [turn_pos_iff dartFlow_Fo normed_Fo c hij, Fo_ez, Fo_ez, cross_ez,
    ← stdTriples_crossZ c i j hij]
  have hk := kap_pos
  constructor
  · intro h
    by_contra h'
    have : (0 : ℝ) ≤ crossZ (dZ c (nb c i)) (dZ c (nb c j)) := by exact_mod_cast not_lt.mp h'
    nlinarith
  · intro h
    have : ((crossZ (dZ c (nb c i)) (dZ c (nb c j)) : ℤ) : ℝ) < 0 := by exact_mod_cast h
    nlinarith

/-- The rotation at `c`: the successor of `x` is the neighbour `y` with a positive turn
`x → c → y`. -/
def rot (c x : Fin 10) : Fin 10 :=
  (((List.finRange 3).map (nb c)).find? fun y ↦ decide ((x, c, y) ∈ stdTriples)).getD 0

/-- The face permutation of the rotation system on darts. -/
def faceNext (d : Fin 10 × Fin 10) : Fin 10 × Fin 10 := (d.2, rot d.2 d.1)

/-- The darts of a closed walk. -/
def dartsOf {n : ℕ} [NeZero n] (cyc : Fin n → Fin 10) : List (Fin 10 × Fin 10) :=
  (List.finRange n).map fun k ↦ (cyc k, cyc (k + 1))

/-- The closed walk is an orbit of the face permutation. -/
def isFaceB {n : ℕ} [NeZero n] (cyc : Fin n → Fin 10) : Bool :=
  (List.finRange n).all fun k ↦ faceNext (cyc k, cyc (k + 1)) == (cyc (k + 1), cyc (k + 1 + 1))

/-- The darts of the five faces. -/
def faceDarts : List (Fin 10 × Fin 10) :=
  dartsOf nineC ++ dartsOf pentA ++ dartsOf pentB ++ dartsOf pentC ++ dartsOf hexC

theorem rot_spec : ∀ c x : Fin 10, adjB c x = true →
    adjB c (rot c x) = true ∧ rot c x ≠ x ∧ rot c (rot c (rot c x)) = x ∧
      (x, c, rot c x) ∈ stdTriples := by
  decide +kernel

theorem faces_spec : isFaceB nineC = true ∧ isFaceB pentA = true ∧ isFaceB pentB = true ∧
    isFaceB pentC = true ∧ isFaceB hexC = true := by
  decide +kernel

theorem faceDarts_spec : faceDarts.Nodup ∧ ∀ x c : Fin 10, (x, c) ∈ faceDarts ↔ adjB x c = true := by
  decide +kernel

/-- **The torus embedding** (end of §5). At each vertex `c`, `rot c` cyclically permutes the
three neighbours, sending `x` to the neighbour `y` with `0 < turn Fo x c y`. The orbits of the
face permutation `faceNext` are the nine-cycle, the three pentagons and the hexagon of
Lemma 2.1 (face lengths `9, 5, 5, 5, 6`); every dart lies on exactly one of these five faces,
and `|V| - |E| + |F| = 0`. -/
theorem torus_embedding :
    (∀ c x : Fin 10, adjB c x = true →
      adjB c (rot c x) = true ∧ rot c x ≠ x ∧ rot c (rot c (rot c x)) = x ∧
        0 < turn Fo x c (rot c x)) ∧
    (∀ k, faceNext (nineC k, nineC (k + 1)) = (nineC (k + 1), nineC (k + 1 + 1))) ∧
    (∀ k, faceNext (pentA k, pentA (k + 1)) = (pentA (k + 1), pentA (k + 1 + 1))) ∧
    (∀ k, faceNext (pentB k, pentB (k + 1)) = (pentB (k + 1), pentB (k + 1 + 1))) ∧
    (∀ k, faceNext (pentC k, pentC (k + 1)) = (pentC (k + 1), pentC (k + 1 + 1))) ∧
    (∀ k, faceNext (hexC k, hexC (k + 1)) = (hexC (k + 1), hexC (k + 1 + 1))) ∧
    faceDarts.Nodup ∧ (∀ x c : Fin 10, (x, c) ∈ faceDarts ↔ adjB x c = true) ∧
    (Fintype.card (Fin 10) : ℤ) - Fintype.card (Fin 15) + 5 = 0 := by
  have hf := faces_spec
  simp only [isFaceB, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at hf
  refine ⟨fun c x hx ↦ ?_, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, faceDarts_spec.1,
    faceDarts_spec.2, by simp⟩
  obtain ⟨h1, h2, h3, h4⟩ := rot_spec c x hx
  exact ⟨h1, h2, h3, (positive_turns_fopt x c (rot c x) hx h1 h2.symm).2 h4⟩

end GraphPuzzles.ComplexFlow
