module

public import GraphPuzzles.SixFlow.Thomassen
public import GraphPuzzles.UniversalFlow.Values

@[expose] public section

/-!
# From a nowhere-zero 6-flow to a `𝒫`-flow (Sections 2–4 of the paper)

Let `φ` be a nowhere-zero integer 6-flow on a graph `G` (loops and multiple edges allowed).

* Section 2. By Tutte's lifting theorem (`n = 3`) the reduction of `φ` modulo `3` lifts to an
  integer flow `φ₃` with values in `{0, ±1, ±2}`, nonzero exactly on `H = {e : 3 ∤ φ e}`.
  Thomassen's Proposition 1 (integer form, `exists_sixthRoot_pair`) gives integer flows `a, b`
  with `(a e, b e) ∈ {±(1,0), ±(0,1), ±(1,-1)}` on `H` and `a = b = 0` off `H` (eq. (eq:pairs)).
* Section 3. For `i, j ∈ {0,1}` the even subgraph `D_{ij} = C △ iA △ jB` (with `C` the odd
  support of `φ`, `A, B` the supports of `a, b`) is the odd support of the integer flow
  `φ + i a + j b`, and Tutte's lifting theorem with `n = 2` gives its circulation `d_{ij}`
  (a flow with values `±1` on `D_{ij}` and `0` elsewhere).
* Section 4. The flow `F = (a U + b V, ½ (d₀₀, d₁₀, d₀₁, d₁₁))` of `(eq:flow)` takes its values in
  `𝒫`; the membership is the finite check `code_mem_Pcodes`, which encodes `(eq:bits)`.

We also prove the converse direction of Theorem 1.1 (a graph with a bridge has no flow with
nonzero values, in particular no `𝒫`-flow) and the remark that `λ ∘ F` is a nowhere-zero 6-flow.
-/

namespace GraphPuzzles.UniversalFlow

open scoped BigOperators RealInnerProductSpace
open GraphPuzzles.SixFlow GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A nowhere-zero `6`-flow: an integer flow with values in `{±1, …, ±5}`. -/
def IsNowhereZeroSixFlow (G : LoopMultigraph V E) (φ : E → ℤ) : Prop :=
  IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 6

/-- A `𝒫`-flow: a flow with values in `𝒫` for the reference orientation `endAt 0 → endAt 1`. -/
def IsPFlow (G : LoopMultigraph V E) (F : E → EuclideanSpace ℝ (Fin 6)) : Prop :=
  IsFlow G F ∧ ∀ e, F e ∈ P

/-! ### The finite check behind `(eq:bits)` -/

/-- The two values `{0, 1}` of a bit. -/
def bits : Finset ℤ := {0, 1}

theorem code_check : ∀ z ∈ bits, ∀ a ∈ trit, ∀ b ∈ trit, ∀ w ∈ Fintype.piFinset fun _ : Fin 4 ↦ trit,
    ((a = 0 ∧ b = 0 ∧ z = 1) ∨ IsPair a b) →
    (∀ k : Fin 4, w k % 2 = (z + (k.val % 2 : ℤ) * a + (k.val / 2 : ℤ) * b) % 2) →
    ((a, b, w) : Code) ∈ Pcodes := by
  decide +kernel

/-- The code of the value of `F` at an edge lies in `𝒫`: the support of the last four
coordinates is `{ij : z + i x + j y = 1}`, as in `(eq:bits)`. -/
theorem code_mem_Pcodes (z a b : ℤ) (w : Fin 4 → ℤ) (hz : z = 0 ∨ z = 1)
    (ha : |a| < 2) (hb : |b| < 2) (hw : ∀ k, |w k| < 2)
    (hab : (a = 0 ∧ b = 0 ∧ z = 1) ∨ IsPair a b)
    (hpar : ∀ k : Fin 4, w k % 2 = (z + (k.val % 2 : ℤ) * a + (k.val / 2 : ℤ) * b) % 2) :
    ((a, b, w) : Code) ∈ Pcodes := by
  have htrit : ∀ x : ℤ, |x| < 2 → x ∈ trit := fun x hx ↦ by
    rw [mem_trit]; rw [abs_lt] at hx; omega
  refine code_check z (by simp only [bits, Finset.mem_insert, Finset.mem_singleton]; omega)
    a (htrit a ha) b (htrit b hb) w ?_ hab hpar
  rw [Fintype.mem_piFinset]
  exact fun k ↦ htrit _ (hw k)

/-! ### Linear algebra of `vec` -/

/-- The basis codes. -/
def codeA : Code := (1, 0, 0)
def codeB : Code := (0, 1, 0)
def codeW (k : Fin 4) : Code := (0, 0, Pi.single k 1)

theorem code_decomp (a b : ℤ) (w : Fin 4 → ℤ) :
    ((a, b, w) : Code) = a • codeA + b • codeB + ∑ k, w k • codeW k := by
  ext
  · simp [codeA, codeB, codeW, Prod.fst_sum]
  · simp [codeA, codeB, codeW, Prod.fst_sum, Prod.snd_sum]
  · rename_i i
    simp [codeA, codeB, codeW, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem vec_sum (s : Finset (Fin 4)) (f : Fin 4 → Code) :
    vec (∑ k ∈ s, f k) = ∑ k ∈ s, vec (f k) := by
  induction s using Finset.induction_on with
  | empty =>
    have : vec 0 = 0 := by
      have h := vec_zsmul 0 codeA
      simpa using h
    simpa using this
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, vec_add, ih]

theorem vec_decomp (a b : ℤ) (w : Fin 4 → ℤ) :
    vec ((a, b, w) : Code) =
      (a : ℝ) • vec codeA + (b : ℝ) • vec codeB + ∑ k, (w k : ℝ) • vec (codeW k) := by
  rw [code_decomp, vec_add, vec_add, vec_sum, vec_zsmul, vec_zsmul]
  simp_rw [vec_zsmul]

omit [DecidableEq E] in
/-- The divergence of `e ↦ (f e : ℝ) • X` is `(div f : ℝ) • X`. -/
theorem div_intSmul (G : LoopMultigraph V E) (f : E → ℤ) (X : EuclideanSpace ℝ (Fin 6))
    (v : V) : div G (fun e ↦ (f e : ℝ) • X) v = ((div G f v : ℤ) : ℝ) • X := by
  have h := div_map (G := G) (zmultiplesHom (EuclideanSpace ℝ (Fin 6)) X) f v
  simpa [zmultiplesHom, Int.cast_smul_eq_zsmul] using h

omit [DecidableEq E] in
theorem isFlow_intSmul {G : LoopMultigraph V E} {f : E → ℤ} (hf : IsFlow G f)
    (X : EuclideanSpace ℝ (Fin 6)) : IsFlow G (fun e ↦ (f e : ℝ) • X) := fun v ↦ by
  rw [div_intSmul, hf v]
  simp

omit [DecidableEq E] in
/-- An edge function assembled from integer flows through `vec` is a flow. -/
theorem isFlow_vec {G : LoopMultigraph V E} {a b : E → ℤ} {w : Fin 4 → E → ℤ}
    (ha : IsFlow G a) (hb : IsFlow G b) (hw : ∀ k, IsFlow G (w k)) :
    IsFlow G (fun e ↦ vec ((a e, b e, fun k ↦ w k e) : Code)) := by
  have heq : (fun e ↦ vec ((a e, b e, fun k ↦ w k e) : Code)) =
      (fun e ↦ (a e : ℝ) • vec codeA) + (fun e ↦ (b e : ℝ) • vec codeB) +
        ∑ k, (fun e ↦ (w k e : ℝ) • vec (codeW k)) := by
    funext e
    rw [vec_decomp]
    simp [Finset.sum_apply]
  rw [heq]
  refine ((isFlow_intSmul ha _).add (isFlow_intSmul hb _)).add ?_
  have : ∀ s : Finset (Fin 4), IsFlow G (∑ k ∈ s, (fun e ↦ (w k e : ℝ) • vec (codeW k))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (isFlow_zero (G := G) (A := EuclideanSpace ℝ (Fin 6)))
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact (isFlow_intSmul (hw k) _).add ih
  exact this _

/-! ### The construction -/

/-- **Sections 2–4.** A graph with a nowhere-zero 6-flow has a `𝒫`-flow; explicitly
`F = (a U + b V, ½ (d₀₀, d₁₀, d₀₁, d₁₁))` as in `(eq:flow)`. -/
theorem exists_PFlow_of_sixFlow (G : LoopMultigraph V E) (φ : E → ℤ)
    (hφ : IsNowhereZeroSixFlow G φ) : ∃ F, IsPFlow G F := by
  obtain ⟨hflow, hval⟩ := hφ
  -- Section 2: the integer 3-flow on `H` and the pair `(a, b)`.
  obtain ⟨φ₃, hφ₃, hmod₃⟩ := tutte_lift (G := G) 3 (by norm_num) φ
    (fun v ↦ by rw [hflow v]; exact dvd_zero _)
  obtain ⟨a, b, ha, hb, hab, hab0, habH⟩ :=
    exists_sixthRoot_pair φ₃ hφ₃ (fun e ↦ by exact_mod_cast (hmod₃ e).2)
  -- Section 3: circulations of the four even subgraphs `D_{ij}`.
  let ψ : Fin 4 → E → ℤ := fun k e ↦ φ e + (k.val % 2 : ℤ) * a e + (k.val / 2 : ℤ) * b e
  have hψ : ∀ k, IsFlow G (ψ k) := by
    intro k
    have : ψ k = φ + (k.val % 2 : ℤ) • a + (k.val / 2 : ℤ) • b := by
      funext e; simp [ψ]
    rw [this]
    exact (hflow.add (ha.zsmul _)).add (hb.zsmul _)
  have hd : ∀ k, ∃ d : E → ℤ, IsFlow G d ∧ ∀ e, d e ≡ ψ k e [ZMOD 2] ∧ |d e| < 2 :=
    fun k ↦ exists_parity_flow (ψ k) (fun v ↦ by rw [hψ k v]; exact dvd_zero 2)
  choose d hdflow hdmod using hd
  -- Section 4: the flow `F`.
  refine ⟨fun e ↦ vec ((a e, b e, fun k ↦ d k e) : Code), isFlow_vec ha hb hdflow, fun e ↦ ?_⟩
  refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
  have hφe := hval e
  have h3 := (hmod₃ e)
  have hz : φ e % 2 = 0 ∨ φ e % 2 = 1 := Int.emod_two_eq_zero_or_one _
  have hpair : (a e = 0 ∧ b e = 0 ∧ φ e % 2 = 1) ∨ IsPair (a e) (b e) := by
    by_cases h0 : φ₃ e = 0
    · left
      obtain ⟨h1, h2⟩ := hab0 e h0
      refine ⟨h1, h2, ?_⟩
      have := h3.1
      unfold Int.ModEq at this
      rw [h0] at this
      rw [abs_lt] at hφe
      have hφ0 : φ e ≠ 0 := fun h ↦ by rw [h] at hφe; simp at hφe
      have habs := hφe.1
      rw [lt_abs] at habs
      omega
    · right
      have := habH e h0
      unfold IsSixthRootPair at this
      exact this
  have hab_bound : |a e| < 2 ∧ |b e| < 2 := by
    rcases hpair with ⟨h1, h2, _⟩ | h
    · rw [h1, h2]; norm_num
    · unfold IsPair at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2] <;> norm_num
  apply code_mem_Pcodes (φ e % 2) (a e) (b e) (fun k ↦ d k e) hz hab_bound.1 hab_bound.2
    (fun k ↦ (hdmod k e).2) hpair
  intro k
  have := (hdmod k e).1
  unfold Int.ModEq at this
  simp only [ψ] at this
  rw [this]
  omega

/-! ### The converse: graphs with a bridge -/

omit [DecidableEq E] in
/-- Every flow vanishes on a bridge: summing the divergence over one side of the bridge leaves
only the value on the bridge. -/
theorem flow_eq_zero_of_bridge {A : Type*} [AddCommGroup A] (G : LoopMultigraph V E)
    {F : E → A} (hF : IsFlow G F) (e : E) (c : V → Bool)
    (hc : ∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1))
    (he : c (G.endAt e 0) ≠ c (G.endAt e 1)) : F e = 0 := by
  let Y : Finset V := Finset.univ.filter fun v ↦ c v = true
  have hsum : ∑ v ∈ Y, div G F v = 0 := Finset.sum_eq_zero fun v _ ↦ hF v
  rw [sum_div_eq_cross] at hsum
  have hcross : ∀ f, f ≠ e → ¬ ((G.endAt f 0 ∈ Y ∧ G.endAt f 1 ∉ Y) ∨
      (G.endAt f 0 ∉ Y ∧ G.endAt f 1 ∈ Y)) := by
    intro f hf
    have := hc f hf
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, this]
    tauto
  rw [Finset.sum_eq_single e (fun f _ hf ↦ by rw [ite_eq_right (fun h ↦ hcross f hf (Or.inl h))])
    (by simp), Finset.sum_eq_single e (fun f _ hf ↦ by
      rw [ite_eq_right (fun h ↦ hcross f hf (Or.inr h))]) (by simp)] at hsum
  simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hsum
  cases h0 : c (G.endAt e 0) <;> cases h1 : c (G.endAt e 1) <;> simp_all

omit [DecidableEq E] in
/-- **Theorem 1.1, converse direction.** A graph with a `𝒫`-flow is bridgeless. -/
theorem isBridgeless_of_PFlow (G : LoopMultigraph V E) {F : E → EuclideanSpace ℝ (Fin 6)}
    (hF : IsPFlow G F) : G.IsBridgeless := by
  intro e c hc
  by_contra he
  have h0 := flow_eq_zero_of_bridge G hF.1 e c hc he
  have h1 := norm_of_mem_P (hF.2 e)
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-! ### The linear form `λ` -/

/-- The linear form `λ` with `λ(s U + t V, w) = s + 2 t + 6 w₀₀`. Explicitly
`λ(x) = x₀ + x₁ + √3 (x₀ - x₁) + 6 x₂`. -/
noncomputable def lam : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + √3 * (x 0 - x 1) + 6 * x 2
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

/-- The defining property of `λ` in the paper. -/
theorem lam_join (s t : ℝ) (w : Fin 4 → ℝ) :
    lam (join (s • U + t • UniversalFlow.V) w) = s + 2 * t + 6 * w 0 := by
  simp [lam, join, U, UniversalFlow.V]
  have h3 := sqrt3_sq
  ring_nf
  rw [h3]
  ring

theorem lam_vec (c : Code) : lam (vec c) = c.1 + 2 * c.2.1 + 3 * c.2.2 0 := by
  rw [vec, lam_join]
  ring

theorem Pcodes_lam : ∀ c ∈ Pcodes, 0 < |c.1 + 2 * c.2.1 + 3 * c.2.2 0| ∧
    |c.1 + 2 * c.2.1 + 3 * c.2.2 0| < 6 := by
  decide +kernel

omit [DecidableEq E] in
/-- **Remark after Theorem 1.1.** For every `𝒫`-flow `F`, the function `λ ∘ F` is a nowhere-zero
6-flow: it is integer-valued with values in `{±1, …, ±5}`. -/
theorem lam_comp_PFlow (G : LoopMultigraph V E) {F : E → EuclideanSpace ℝ (Fin 6)}
    (hF : IsPFlow G F) :
    ∃ φ : E → ℤ, IsNowhereZeroSixFlow G φ ∧ ∀ e, (φ e : ℝ) = lam (F e) := by
  have hc : ∀ e, ∃ c ∈ Pcodes, vec c = F e := fun e ↦ Finset.mem_image.mp (hF.2 e)
  choose c hcP hcF using hc
  refine ⟨fun e ↦ (c e).1 + 2 * (c e).2.1 + 3 * (c e).2.2 0, ⟨?_, fun e ↦ Pcodes_lam _ (hcP e)⟩,
    fun e ↦ ?_⟩
  · intro v
    have hval : ∀ e, (((c e).1 + 2 * (c e).2.1 + 3 * (c e).2.2 0 : ℤ) : ℝ) = lam (F e) := by
      intro e
      rw [← hcF e, lam_vec]
      push_cast
      ring
    have h := div_map (G := G) lam.toAddMonoidHom F v
    simp only [LinearMap.toAddMonoidHom_coe] at h
    rw [hF.1 v, map_zero] at h
    have h' := div_map (G := G) (Int.castAddHom ℝ)
      (fun e ↦ (c e).1 + 2 * (c e).2.1 + 3 * (c e).2.2 0) v
    simp only [Int.coe_castAddHom] at h'
    simp_rw [hval] at h'
    rw [h] at h'
    exact_mod_cast h'.symm
  · rw [← hcF e, lam_vec]
    push_cast
    ring

end GraphPuzzles.UniversalFlow
