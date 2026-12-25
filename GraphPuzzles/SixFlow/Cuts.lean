module

public import GraphPuzzles.SixFlow.Closure

@[expose] public section

/-!
# Cuts, connectivity through an edge set, and flows between two vertices

Helper notions for the proof of Seymour's lemma:

* `Crosses G Y f`: the edge `f` has exactly one end in `Y`;
* `IsThreeEdgeConnected G`: every cut `δ(X)` with `∅ ≠ X ≠ V` has at least three edges;
* `ConnectedVia G T W`: no vertex set splits `W` without being crossed by an edge of `T`;
* `exists_value_flow`: if every cut separating `x` from `y` contains at least `k` edges of `F`,
  then there is a `{0, ±1}`-valued function supported on `F` with divergence `k` at `x` and `-k`
  at `y` (Menger's theorem for edge-disjoint paths, in flow form; a consequence of Hoffman's
  theorem). With `k = 1` its support contains a path from `x` to `y`; with `k = 2` the support is
  an even subgraph in which `x` and `y` are connected.
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E)

/-- The edge `f` has exactly one end in `Y`. -/
def Crosses (Y : Finset V) (f : E) : Prop :=
  (G.endAt f 0 ∈ Y ∧ G.endAt f 1 ∉ Y) ∨ (G.endAt f 0 ∉ Y ∧ G.endAt f 1 ∈ Y)

instance (Y : Finset V) : DecidablePred (Crosses G Y) := fun f ↦ by
  unfold Crosses; infer_instance

/-- The number of edges of the cut `δ(Y)`. -/
def cutCard (Y : Finset V) : ℕ := (Finset.univ.filter (Crosses G Y)).card

/-- `G` is 3-edge-connected: every cut `δ(X)` with `∅ ≠ X ≠ V` has at least three edges. -/
def IsThreeEdgeConnected : Prop :=
  ∀ X : Finset V, X.Nonempty → (∃ v, v ∉ X) → 3 ≤ cutCard G X

/-- `W` is connected through the edge set `T`: every vertex set that splits `W` is crossed by an
edge of `T`. -/
def ConnectedVia (T : Finset E) (W : Finset V) : Prop :=
  ∀ Y : Finset V, (∃ w ∈ W, w ∈ Y) → (∃ w ∈ W, w ∉ Y) → ∃ f ∈ T, Crosses G Y f

variable {G}

omit [DecidableEq E] in
theorem crosses_iff_ne (Y : Finset V) (f : E) :
    Crosses G Y f ↔ (G.endAt f 0 ∈ Y ↔ G.endAt f 1 ∉ Y) := by
  unfold Crosses; tauto

/-- **Menger's theorem in flow form**, from Hoffman's theorem. -/
theorem exists_value_flow (F : Finset E) (x y : V) (k : ℕ)
    (hsep : ∀ Y : Finset V, x ∈ Y → y ∉ Y →
      k ≤ (Finset.univ.filter fun f ↦ f ∈ F ∧ Crosses G Y f).card) :
    ∃ ψ : E → ℤ, (∀ f, |ψ f| ≤ 1) ∧ (∀ f ∉ F, ψ f = 0) ∧
      ∀ v, div G ψ v = k * ((if v = x then 1 else 0) - (if v = y then 1 else 0)) := by
  let l : E → ℤ := fun f ↦ if f ∈ F then -1 else 0
  let u : E → ℤ := fun f ↦ if f ∈ F then 1 else 0
  let d : V → ℤ := fun v ↦ k * ((if v = x then 1 else 0) - (if v = y then 1 else 0))
  have hlu : ∀ f, l f ≤ u f := fun f ↦ by simp only [l, u]; split_ifs <;> norm_num
  have hsumY : ∀ Y : Finset V, ∑ v ∈ Y, d v =
      k * ((if x ∈ Y then 1 else 0) - (if y ∈ Y then 1 else 0)) := by
    intro Y
    simp only [d]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hsum : ∑ v, d v = 0 := by
    rw [hsumY]; simp
  have hcapTerm : ∀ (Y : Finset V) f,
      capTerm G l u Y f = if f ∈ F ∧ Crosses G Y f then 1 else 0 := by
    intro Y f
    unfold capTerm Crosses
    simp only [l, u]
    by_cases hf : f ∈ F <;> by_cases h0 : G.endAt f 0 ∈ Y <;> by_cases h1 : G.endAt f 1 ∈ Y <;>
      simp [hf, h0, h1]
  have hcap : ∀ Y, cap G l u Y =
      ((Finset.univ.filter fun f ↦ f ∈ F ∧ Crosses G Y f).card : ℤ) := by
    intro Y
    rw [cap, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun f _ ↦ hcapTerm Y f
  have hcut : CutCondition G l u d := by
    intro Y
    rw [hsumY, hcap]
    by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y
    · simp [hx, hy]
    · have := hsep Y hx hy
      simp only [hx, hy, ite_true, ite_false]
      push_cast
      linarith
    · simp only [hx, hy, ite_true, ite_false]
      have : (0 : ℤ) ≤ (k : ℤ) := by positivity
      have : (0 : ℤ) ≤ ((Finset.univ.filter fun f ↦ f ∈ F ∧ Crosses G Y f).card : ℤ) := by
        positivity
      nlinarith
    · simp [hx, hy]
  obtain ⟨ψ, hψ, hdiv⟩ := hoffman (G := G) l u hlu d hsum hcut
  refine ⟨ψ, fun f ↦ ?_, fun f hf ↦ ?_, hdiv⟩
  · have := hψ f
    simp only [l, u] at this
    rw [abs_le]
    split_ifs at this <;> constructor <;> linarith [this.1, this.2]
  · have := hψ f
    simp only [l, u, hf, ite_false] at this
    exact le_antisymm this.2 this.1

/-- A `ConnectedVia` set supports unit flows between any two of its vertices. -/
theorem ConnectedVia.exists_path_flow {T : Finset E} {W : Finset V} (h : ConnectedVia G T W)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    ∃ ψ : E → ℤ, (∀ f, |ψ f| ≤ 1) ∧ (∀ f ∉ T, ψ f = 0) ∧
      ∀ v, div G ψ v = (if v = x then 1 else 0) - (if v = y then 1 else 0) := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_value_flow (G := G) T x y 1 (by
    intro Y hxY hyY
    obtain ⟨f, hfT, hf⟩ := h Y ⟨x, hx, hxY⟩ ⟨y, hy, hyY⟩
    exact Finset.card_pos.mpr ⟨f, by simp [hfT, hf]⟩)
  exact ⟨ψ, h1, h2, fun v ↦ by rw [h3 v]; push_cast; ring⟩

/-! ### Binary boundaries -/

omit [DecidableEq E] in
/-- The binary boundary of the odd support of an integer function is its divergence mod 2. -/
theorem boundary_oddSupport (ψ : E → ℤ) (v : V) :
    G.boundary (oddSupport ψ) v = ((div G ψ v : ℤ) : ZMod 2) :=
  (div_cast_two_eq ψ v).symm

/-- Binary boundaries add under symmetric difference. -/
theorem boundary_symmDiff (A B : Finset E) (v : V) :
    G.boundary (symmDiff A B) v = G.boundary A v + G.boundary B v := by
  unfold LoopMultigraph.boundary
  rw [← Finset.sum_filter_add_sum_filter_not A (· ∈ B),
    ← Finset.sum_filter_add_sum_filter_not B (· ∈ A)]
  have hAB : symmDiff A B = A.filter (· ∉ B) ∪ B.filter (· ∉ A) := by
    ext e
    simp [Finset.mem_symmDiff]
  have hdisj : Disjoint (A.filter (· ∉ B)) (B.filter (· ∉ A)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2 h2.1
  have hint : A.filter (· ∈ B) = B.filter (· ∈ A) := by
    ext e; simp [and_comm]
  rw [hAB, Finset.sum_union hdisj, hint]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  set s := ∑ e ∈ B.filter (· ∈ A), G.edgeIncidence v e
  set a := ∑ e ∈ A.filter (· ∉ B), G.edgeIncidence v e
  set b := ∑ e ∈ B.filter (· ∉ A), G.edgeIncidence v e
  calc a + b = a + b + (s + s) := by rw [h2, add_zero]
    _ = s + a + (s + b) := by ring

omit [DecidableEq E] in
theorem edgeIncidence_eq_ite (v : V) (e : E) :
    G.edgeIncidence v e =
      (if G.endAt e 0 = v then 1 else 0) + (if G.endAt e 1 = v then 1 else 0) := rfl

omit [DecidableEq E] in
theorem boundary_singleton' (e : E) (v : V) : G.boundary {e} v = G.edgeIncidence v e := by
  simp [LoopMultigraph.boundary]

/-- The odd support of a `{0,±1}`-valued function vanishing off `F` lies in `F`. -/
theorem oddSupport_subset {ψ : E → ℤ} {F : Finset E} (h : ∀ f ∉ F, ψ f = 0) :
    oddSupport ψ ⊆ F := by
  intro f hf
  by_contra hF
  simp [oddSupport, h f hF] at hf

omit [DecidableEq E] in
/-- For a `{0,±1}`-valued function, an edge outside the odd support has value zero. -/
theorem eq_zero_of_not_mem_oddSupport {ψ : E → ℤ} (hψ : ∀ f, |ψ f| ≤ 1) {f : E}
    (hf : f ∉ oddSupport ψ) : ψ f = 0 := by
  simp only [oddSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hf
  have := hψ f
  rw [abs_le] at this
  omega

/-! ### Reachability -/

/-- Along a chain from a vertex in `P` to a vertex outside `P` some step leaves `P`. -/
theorem exists_step_out {α : Type*} {r : α → α → Prop} {P : α → Prop} {x z : α}
    (h : Relation.ReflTransGen r x z) (hx : P x) (hz : ¬ P z) :
    ∃ u w, Relation.ReflTransGen r x u ∧ r u w ∧ P u ∧ ¬ P w := by
  induction h with
  | refl => exact absurd hx hz
  | @tail y w hxy hyw ih =>
    by_cases hy : P y
    · exact ⟨y, w, hxy, hyw, hy, hz⟩
    · exact ih hy

end GraphPuzzles.SixFlow
