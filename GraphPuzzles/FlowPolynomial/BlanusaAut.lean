module

public import GraphPuzzles.FlowPolynomial.BlanusaPoly
public import GraphPuzzles.FlowPolynomial.PaperTheta
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# The automorphism group of `blanusa`

`blanusa` (`Blanusa.lean`) is the Blanuša snark of order `18` whose automorphism group has order
`8` (GP V.4, proof of Corollary 336).  This file proves the identifying properties: `blanusa` is a
simple snark (connected, bridgeless, cubic, no proper `3`-edge-colouring) whose automorphism group
`vertexAut blanusa` has exactly `8` elements.

`vertexAut G` is the group of vertex permutations `σ` with `σ u ~ σ v ↔ u ~ v`, where `u ~ v`
(`Adjacent G u v`) means that some edge has ends `u` and `v`.  For a simple graph this is the usual
automorphism group: an adjacency-preserving vertex permutation induces a unique edge permutation.

**The count.**  An automorphism `σ` is determined by the images of the vertices in a
breadth-first order `0 = o₀, o₁, …, o₁₇` (`plan`), where every `oₖ` with `k ≥ 1` has an earlier
neighbour `oⱼ`; then `σ oₖ` is a neighbour of `σ oⱼ` and its adjacencies to the earlier images are
those of `oₖ` to the earlier vertices.  The Bool search `search` enumerates all lists of images
with these properties, extending one vertex at a time over the three neighbours of the parent's
image (`2880` candidate checks); a kernel computation (`search_eq`) shows that exactly `8`
complete lists survive (`images`).  The completeness lemma `mem_search` shows that the image list
of every automorphism survives, so every automorphism is one of the eight explicit permutations
`aut0, …, aut7` whose image lists these are; conversely each of them preserves adjacency
(`auts_mem`).  All finite checks are `decide +kernel`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

section Aut

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Two vertices are adjacent if some edge has them as its two ends, in either order. -/
def Adjacent (G : LoopMultigraph V E) (u v : V) : Prop :=
  ∃ e, (G.endAt e 0 = u ∧ G.endAt e 1 = v) ∨ (G.endAt e 0 = v ∧ G.endAt e 1 = u)

/-- The automorphism group of `G`: the permutations `σ` of the vertices with
`Adjacent G (σ u) (σ v) ↔ Adjacent G u v` for all vertices `u, v`. -/
def vertexAut (G : LoopMultigraph V E) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ u v, Adjacent G (σ u) (σ v) ↔ Adjacent G u v}
  mul_mem' {a b} ha hb u v := (ha (b u) (b v)).trans (hb u v)
  one_mem' _ _ := Iff.rfl
  inv_mem' {a} ha u v := by
    have h := ha (a⁻¹ u) (a⁻¹ v)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact h.symm

theorem mem_vertexAut {G : LoopMultigraph V E} {σ : Equiv.Perm V} :
    σ ∈ vertexAut G ↔ ∀ u v, Adjacent G (σ u) (σ v) ↔ Adjacent G u v :=
  Iff.rfl

end Aut

/-! ### Edge-preserving automorphisms

An `EndpointIso G G` (the project's notion of isomorphism: a vertex bijection, an edge bijection
and, for every edge, a bijection of its two ends, compatible with `endAt`) has an
adjacency-preserving vertex part; for a simple graph, sending it to its vertex part is a bijection
onto `vertexAut G`. -/

section Endpoint

variable {V E : Type*} [Fintype V] [Fintype E] {G : LoopMultigraph V E}

theorem fin2_perm_one (π : Fin 2 ≃ Fin 2) : π 1 = Fin.rev (π 0) := by
  have hne : π 0 ≠ π 1 := fun h ↦ absurd (π.injective h) (by decide)
  generalize π 0 = a at hne
  generalize π 1 = b at hne
  revert a b; decide

theorem adjacent_map (f : EndpointIso G G) {u v : V} (h : Adjacent G u v) :
    Adjacent G (f.vertexEquiv u) (f.vertexEquiv v) := by
  obtain ⟨e, he⟩ := h
  refine ⟨f.edgeEquiv e, ?_⟩
  have h0 := f.map_endAt e 0
  have h1 := f.map_endAt e 1
  rw [fin2_perm_one] at h1
  generalize f.endEquiv e 0 = a at h0 h1
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases a <;> simp_all

/-- The vertex part of an edge-preserving automorphism. -/
def toVertexAut (f : EndpointIso G G) : vertexAut G :=
  ⟨f.vertexEquiv, fun u v ↦
    ⟨fun h ↦ by simpa [EndpointIso.symm] using adjacent_map f.symm h, adjacent_map f⟩⟩

theorem toVertexAut_injective (hs : Planarity.IsSimple G) :
    Function.Injective (toVertexAut (G := G)) := by
  intro f g hfg
  have hv : f.vertexEquiv = g.vertexEquiv := congrArg Subtype.val hfg
  have hedge : ∀ e, f.edgeEquiv e = g.edgeEquiv e := by
    intro e
    have hf0 := f.map_endAt e 0
    have hf1 := f.map_endAt e 1
    have hg0 := g.map_endAt e 0
    have hg1 := g.map_endAt e 1
    rw [fin2_perm_one] at hf1 hg1
    rw [hv] at hf0 hf1
    exact hs.2 _ _ _ _ (hf0.symm.trans hg0) (hf1.symm.trans hg1)
  have hend : ∀ e i, f.endEquiv e i = g.endEquiv e i := by
    intro e i
    have hf := f.map_endAt e i
    have hg := g.map_endAt e i
    rw [hv, hedge e, hg] at hf
    have hl := hs.1 (g.edgeEquiv e)
    generalize f.endEquiv e i = a at hf
    generalize g.endEquiv e i = b at hf
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  rcases f with ⟨fv, fe, fn, fm⟩
  rcases g with ⟨gv, ge, gn, gm⟩
  simp only at hv hedge hend
  subst hv
  have : fe = ge := Equiv.ext hedge
  subst this
  have : fn = gn := funext fun e ↦ Equiv.ext (hend e)
  subst this
  rfl

theorem toVertexAut_surjective [DecidableEq V] (hs : Planarity.IsSimple G) :
    Function.Surjective (toVertexAut (G := G)) := by
  rintro ⟨σ, hσ⟩
  have hadj : ∀ e, Adjacent G (σ (G.endAt e 0)) (σ (G.endAt e 1)) :=
    fun e ↦ (hσ _ _).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  choose φ hφ using hadj
  have hinj : Function.Injective φ := by
    intro e₁ e₂ h
    have h₁ := hφ e₁
    have h₂ := hφ e₂
    rw [h] at h₁
    rcases h₁ with ⟨a₀, a₁⟩ | ⟨a₀, a₁⟩ <;> rcases h₂ with ⟨b₀, b₁⟩ | ⟨b₀, b₁⟩
    · exact hs.2 e₁ e₂ 0 0 (σ.injective (a₀.symm.trans b₀)) (σ.injective (a₁.symm.trans b₁))
    · exact hs.2 e₁ e₂ 0 1 (σ.injective (a₀.symm.trans b₀)) (σ.injective (a₁.symm.trans b₁))
    · exact hs.2 e₁ e₂ 1 0 (σ.injective (a₀.symm.trans b₀)) (σ.injective (a₁.symm.trans b₁))
    · exact hs.2 e₁ e₂ 0 0 (σ.injective (a₁.symm.trans b₁)) (σ.injective (a₀.symm.trans b₀))
  let ψ : E ≃ E := Equiv.ofBijective φ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let ε : E → Fin 2 ≃ Fin 2 := fun e ↦
    if G.endAt (φ e) 0 = σ (G.endAt e 0) then Equiv.refl _ else Equiv.swap 0 1
  refine ⟨⟨σ, ψ, ε, fun e i ↦ ?_⟩, rfl⟩
  have hl := hs.1 e
  have hne : σ (G.endAt e 0) ≠ σ (G.endAt e 1) := fun h ↦ hl (σ.injective h)
  simp only [ψ, ε]
  rcases hφ e with ⟨a₀, a₁⟩ | ⟨a₀, a₁⟩
  · rw [ite_eq_left a₀]
    fin_cases i
    · exact a₀.symm
    · exact a₁.symm
  · rw [ite_eq_right (by rw [a₀]; exact hne.symm)]
    fin_cases i
    · exact a₁.symm
    · exact a₀.symm

/-- For a simple graph the edge-preserving automorphisms correspond to `vertexAut G`. -/
noncomputable def endpointIsoEquiv [DecidableEq V] (hs : Planarity.IsSimple G) : EndpointIso G G ≃ vertexAut G :=
  Equiv.ofBijective toVertexAut ⟨toVertexAut_injective hs, toVertexAut_surjective hs⟩

end Endpoint

namespace BlanusaAut

/-! ### A generic Bool search for adjacency-preserving maps -/

/-- Placing `w ↦ x` after the placements `pre ↦ P` (position by position) keeps adjacency and
injectivity. -/
def consistent (adj : ℕ → ℕ → Bool) (w x : ℕ) : List ℕ → List ℕ → Bool
  | v :: pre, y :: P => (adj v w == adj y x && y != x) && consistent adj w x pre P
  | _, _ => true

/-- Extend every list in `L` (the images of `pre`) by an image of `w`: a neighbour (in `nb`) of
the image of the vertex at position `j` of `pre`, consistent with the earlier images. -/
def step (adj : ℕ → ℕ → Bool) (nb : ℕ → List ℕ) (pre : List ℕ) (w j : ℕ)
    (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap fun P => ((nb (P.getD j 0)).filter fun x => consistent adj w x pre P).map
    fun x => P ++ [x]

/-- Run the steps of a plan (vertex, position of an earlier neighbour). -/
def search (adj : ℕ → ℕ → Bool) (nb : ℕ → List ℕ) :
    List ℕ → List (ℕ × ℕ) → List (List ℕ) → List (List ℕ)
  | _, [], L => L
  | pre, (w, j) :: rest, L => search adj nb (pre ++ [w]) rest (step adj nb pre w j L)

/-- A plan is valid: every vertex is new and below `n`, and its parent position points to an
earlier neighbour. -/
def planOK (adj : ℕ → ℕ → Bool) (n : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | pre, (w, j) :: rest =>
    (decide (w < n) && decide (j < pre.length) && adj (pre.getD j 0) w && !pre.contains w) &&
      planOK adj n (pre ++ [w]) rest

theorem consistent_map (adj : ℕ → ℕ → Bool) (f : ℕ → ℕ) (w : ℕ) (pre : List ℕ)
    (h : ∀ v ∈ pre, adj (f v) (f w) = adj v w ∧ f v ≠ f w) :
    consistent adj w (f w) pre (pre.map f) = true := by
  induction pre with
  | nil => rfl
  | cons v pre ih =>
    have hv := h v (by simp)
    simp only [List.map_cons, consistent, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    exact ⟨⟨hv.1.symm, hv.2⟩, ih fun u hu ↦ h u (by simp [hu])⟩

section Complete

variable (adj : ℕ → ℕ → Bool) (nb : ℕ → List ℕ) (n : ℕ) (f : ℕ → ℕ)
  (hf : ∀ u < n, f u < n)
  (hadj : ∀ u < n, ∀ v < n, adj (f u) (f v) = adj u v)
  (hinj : ∀ u < n, ∀ v < n, f u = f v → u = v)
  (hnb : ∀ y < n, ∀ x < n, adj y x = true → x ∈ nb y)
include hf hadj hinj hnb

theorem mem_step {pre : List ℕ} {w j : ℕ} {L : List (List ℕ)} (hw : w < n)
    (hj : j < pre.length) (ha : adj (pre.getD j 0) w = true) (hc : w ∉ pre)
    (hpre : ∀ v ∈ pre, v < n) (hL : pre.map f ∈ L) :
    (pre ++ [w]).map f ∈ step adj nb pre w j L := by
  simp only [step, List.mem_flatMap, List.mem_map, List.mem_filter]
  refine ⟨pre.map f, hL, f w, ⟨?_, ?_⟩, by simp⟩
  · have hj' : j < (pre.map f).length := by simpa using hj
    have hget : (pre.map f).getD j 0 = f (pre.getD j 0) := by
      rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj, List.getElem_map]
    have hpj : pre.getD j 0 < n :=
      hpre _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
    rw [hget]
    exact hnb _ (hf _ hpj) _ (hf _ hw) (by rw [hadj _ hpj _ hw]; exact ha)
  · refine consistent_map adj f w pre fun v hv ↦ ⟨hadj _ (hpre v hv) _ hw, fun h ↦ ?_⟩
    have := hinj _ (hpre v hv) _ hw h
    subst this
    exact hc hv

/-- **Completeness of the search**: if `f` preserves adjacency and is injective below `n`, then
the list of images of every valid plan survives the search. -/
theorem mem_search : ∀ (plan : List (ℕ × ℕ)) (pre : List ℕ) (L : List (List ℕ)),
    planOK adj n pre plan = true → (∀ v ∈ pre, v < n) → pre.map f ∈ L →
      (pre ++ plan.map Prod.fst).map f ∈ search adj nb pre plan L := by
  intro plan
  induction plan with
  | nil => intro pre L _ _ h; simpa [search] using h
  | cons p rest ih =>
    obtain ⟨w, j⟩ := p
    intro pre L hok hpre hL
    simp only [planOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hw, hj⟩, ha⟩, hc⟩, hrest⟩ := hok
    have hc : w ∉ pre := fun h ↦ by simp at hc; exact hc h
    have key := mem_step adj nb n f hf hadj hinj hnb hw hj ha hc hpre hL
    have hpre' : ∀ v ∈ pre ++ [w], v < n := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hpre v hv
      · rw [List.mem_singleton.mp hv]; exact hw
    have := ih (pre ++ [w]) _ hrest hpre' key
    simpa [search, List.append_assoc] using this

end Complete

/-! ### The data of `blanusa` -/

/-- Adjacency bitmasks: bit `w` of the entry at `v` is set iff `v` and `w` are adjacent in
`blanusa`. -/
def masks : List ℕ :=
  [4368, 81984, 656, 416, 37, 16408, 1154, 76, 521, 2308, 133184, 9728, 40961, 71680, 32802,
   151552, 139266, 99328]

/-- The neighbours of each vertex of `blanusa`. -/
def nbrs : List (List ℕ) :=
  [[4, 8, 12], [6, 14, 16], [4, 7, 9], [5, 7, 8], [0, 2, 5], [3, 4, 14], [1, 7, 10], [2, 3, 6],
   [0, 3, 9], [2, 8, 11], [6, 11, 17], [9, 10, 13], [0, 13, 15], [11, 12, 16], [1, 5, 15],
   [12, 14, 17], [1, 13, 17], [10, 15, 16]]

/-- The search plan: the vertices after `0` in breadth-first order, each with the position
(in the order) of an earlier neighbour. -/
def plan : List (ℕ × ℕ) :=
  [(4, 0), (8, 0), (12, 0), (2, 1), (5, 1), (3, 2), (9, 2), (13, 3), (15, 3), (7, 4), (14, 5),
   (11, 7), (16, 8), (17, 9), (6, 10), (1, 11), (10, 12)]

/-- The eight surviving assignments: the images of the vertices `0 :: plan.map Prod.fst`. -/
def images : List (List ℕ) :=
  [[0, 4, 8, 12, 2, 5, 3, 9, 13, 15, 7, 14, 11, 16, 17, 6, 1, 10],
   [0, 8, 4, 12, 3, 9, 2, 5, 15, 13, 7, 11, 14, 17, 16, 6, 10, 1],
   [5, 3, 4, 14, 8, 7, 2, 0, 15, 1, 9, 6, 12, 17, 16, 11, 10, 13],
   [5, 4, 3, 14, 2, 0, 8, 7, 1, 15, 9, 12, 6, 16, 17, 11, 13, 10],
   [7, 2, 3, 6, 4, 9, 8, 5, 1, 10, 0, 11, 14, 16, 17, 12, 13, 15],
   [7, 3, 2, 6, 8, 5, 4, 9, 10, 1, 0, 14, 11, 17, 16, 12, 15, 13],
   [9, 2, 8, 11, 4, 7, 3, 0, 13, 10, 5, 6, 12, 16, 17, 14, 1, 15],
   [9, 8, 2, 11, 3, 0, 4, 7, 10, 13, 5, 12, 6, 17, 16, 14, 15, 1]]

/-- Adjacency in `blanusa`, read from `masks`. -/
def adjB (u v : ℕ) : Bool := Nat.testBit (masks.getD u 0) v

/-- The neighbours of `y`, read from `nbrs`. -/
def nb (y : ℕ) : List ℕ := nbrs.getD y []

/-- The search starts from every image of the vertex `0`. -/
def start : List (List ℕ) := (List.range 18).map fun x ↦ [x]

/-- The order of the search: `0` followed by the vertices of `plan`. -/
def order : List ℕ := 0 :: plan.map Prod.fst

theorem order_mem (v : Fin 18) : v.val ∈ order := by
  revert v; decide

theorem planOK_plan : planOK adjB 18 [0] plan = true := by decide +kernel

theorem nb_spec : ∀ y < 18, ∀ x < 18, adjB y x = true → x ∈ nb y := by decide +kernel

/-- The kernel-checked search: exactly eight assignments survive. -/
theorem search_eq : search adjB nb [0] plan start = images := by decide +kernel

/-- `adjB` is the adjacency of `blanusa`. -/
theorem edges_adjB : ∀ e : Fin 27, adjB (blanusa.endAt e 0) (blanusa.endAt e 1) = true ∧
    adjB (blanusa.endAt e 1) (blanusa.endAt e 0) = true := by decide +kernel

theorem adjB_edges : ∀ u v : Fin 18, adjB u v = true → ∃ e : Fin 27,
    (blanusa.endAt e 0 = u ∧ blanusa.endAt e 1 = v) ∨
      (blanusa.endAt e 0 = v ∧ blanusa.endAt e 1 = u) := by decide +kernel

theorem adjacent_iff (u v : Fin 18) : Adjacent blanusa u v ↔ adjB u v = true := by
  constructor
  · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (edges_adjB e).1
    · exact (edges_adjB e).2
  · exact adjB_edges u v

/-! ### The eight automorphisms -/

/-- A permutation of `Fin 18` from a function and its inverse. -/
def permOf (a b : Fin 18 → Fin 18) (h₁ : ∀ x, b (a x) = x) (h₂ : ∀ x, a (b x) = x) :
    Equiv.Perm (Fin 18) :=
  ⟨a, b, h₁, h₂⟩

/-- Automorphism 0. -/
def aut0 : Equiv.Perm (Fin 18) :=
  permOf ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] (by decide) (by decide)

/-- Automorphism 1. -/
def aut1 : Equiv.Perm (Fin 18) :=
  permOf ![0, 10, 3, 2, 8, 9, 6, 7, 4, 5, 1, 14, 12, 15, 11, 13, 17, 16]
    ![0, 10, 3, 2, 8, 9, 6, 7, 4, 5, 1, 14, 12, 15, 11, 13, 17, 16] (by decide) (by decide)

/-- Automorphism 2. -/
def aut2 : Equiv.Perm (Fin 18) :=
  permOf ![5, 10, 8, 2, 3, 7, 11, 9, 4, 0, 13, 12, 14, 15, 6, 1, 17, 16]
    ![9, 15, 3, 4, 8, 0, 14, 5, 2, 7, 1, 6, 11, 10, 12, 13, 17, 16] (by decide) (by decide)

/-- Automorphism 3. -/
def aut3 : Equiv.Perm (Fin 18) :=
  permOf ![5, 13, 2, 8, 4, 0, 11, 9, 3, 7, 10, 6, 14, 1, 12, 15, 16, 17]
    ![5, 13, 2, 8, 4, 0, 11, 9, 3, 7, 10, 6, 14, 1, 12, 15, 16, 17] (by decide) (by decide)

/-- Automorphism 4. -/
def aut4 : Equiv.Perm (Fin 18) :=
  permOf ![7, 13, 4, 8, 2, 9, 12, 0, 3, 5, 15, 14, 6, 1, 11, 10, 16, 17]
    ![7, 13, 4, 8, 2, 9, 12, 0, 3, 5, 15, 14, 6, 1, 11, 10, 16, 17] (by decide) (by decide)

/-- Automorphism 5. -/
def aut5 : Equiv.Perm (Fin 18) :=
  permOf ![7, 15, 8, 4, 3, 5, 12, 0, 2, 9, 13, 11, 6, 10, 14, 1, 17, 16]
    ![7, 15, 8, 4, 3, 5, 12, 0, 2, 9, 13, 11, 6, 10, 14, 1, 17, 16] (by decide) (by decide)

/-- Automorphism 6. -/
def aut6 : Equiv.Perm (Fin 18) :=
  permOf ![9, 1, 4, 3, 2, 7, 14, 5, 8, 0, 15, 12, 11, 13, 6, 10, 16, 17]
    ![9, 1, 4, 3, 2, 7, 14, 5, 8, 0, 15, 12, 11, 13, 6, 10, 16, 17] (by decide) (by decide)

/-- Automorphism 7. -/
def aut7 : Equiv.Perm (Fin 18) :=
  permOf ![9, 15, 3, 4, 8, 0, 14, 5, 2, 7, 1, 6, 11, 10, 12, 13, 17, 16]
    ![5, 10, 8, 2, 3, 7, 11, 9, 4, 0, 13, 12, 14, 15, 6, 1, 17, 16] (by decide) (by decide)

/-- The eight automorphisms. -/
def auts : List (Equiv.Perm (Fin 18)) := [aut0, aut1, aut2, aut3, aut4, aut5, aut6, aut7]

/-- A permutation of `Fin 18` as a function on `ℕ` (the identity from `18` on). -/
def toNat (σ : Equiv.Perm (Fin 18)) (m : ℕ) : ℕ :=
  if h : m < 18 then (σ ⟨m, h⟩).val else m

theorem images_eq : images = auts.map fun τ ↦ order.map (toNat τ) := by decide +kernel

/-- `τ` preserves `adjB`. -/
def isAutB (τ : Equiv.Perm (Fin 18)) : Bool :=
  (List.finRange 18).all fun u ↦ (List.finRange 18).all fun v ↦ adjB (τ u) (τ v) == adjB u v

theorem auts_isAutB : auts.all isAutB = true := by decide +kernel

theorem auts_adjB (τ : Equiv.Perm (Fin 18)) (hτ : τ ∈ auts) (u v : Fin 18) :
    adjB (τ u) (τ v) = adjB u v := by
  have h := List.all_eq_true.mp auts_isAutB τ hτ
  simp only [isAutB, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const] at h
  exact h u v

theorem images_nodup : images.Nodup := by decide +kernel

theorem auts_nodup : auts.Nodup := by
  have h := images_nodup
  rw [images_eq] at h
  exact h.of_map _

theorem auts_mem (τ : Equiv.Perm (Fin 18)) (hτ : τ ∈ auts) : τ ∈ vertexAut blanusa := by
  intro u v
  rw [adjacent_iff, adjacent_iff, auts_adjB τ hτ u v]

theorem toNat_lt (σ : Equiv.Perm (Fin 18)) (m : ℕ) (hm : m < 18) : toNat σ m < 18 := by
  simp [toNat, hm]

theorem toNat_of_lt (σ : Equiv.Perm (Fin 18)) (m : ℕ) (hm : m < 18) :
    toNat σ m = (σ ⟨m, hm⟩).val := by
  simp [toNat, hm]

/-- Every automorphism of `blanusa` is one of the eight. -/
theorem mem_auts (σ : Equiv.Perm (Fin 18)) (hσ : σ ∈ vertexAut blanusa) : σ ∈ auts := by
  have hadj : ∀ u < 18, ∀ v < 18, adjB (toNat σ u) (toNat σ v) = adjB u v := by
    intro u hu v hv
    rw [toNat_of_lt σ u hu, toNat_of_lt σ v hv]
    have h := hσ ⟨u, hu⟩ ⟨v, hv⟩
    rw [adjacent_iff, adjacent_iff] at h
    exact Bool.eq_iff_iff.mpr h
  have hinj : ∀ u < 18, ∀ v < 18, toNat σ u = toNat σ v → u = v := by
    intro u hu v hv h
    rw [toNat_of_lt σ u hu, toNat_of_lt σ v hv] at h
    have := σ.injective (Fin.ext h)
    exact congrArg Fin.val this
  have hmem := mem_search adjB nb 18 (toNat σ) (toNat_lt σ) hadj hinj nb_spec plan [0] start
    planOK_plan (by simp) (by simp [start, toNat_lt σ 0 (by norm_num)])
  rw [search_eq, images_eq, List.mem_map] at hmem
  obtain ⟨τ, hτ, h⟩ := hmem
  have hστ : τ = σ := by
    ext v
    have := (List.map_inj_left.mp h) v.val (by simpa [order] using order_mem v)
    rwa [toNat_of_lt τ v.val v.isLt, toNat_of_lt σ v.val v.isLt] at this
  exact hστ ▸ hτ

theorem card_vertexAut : Nat.card (vertexAut blanusa) = 8 := by
  have h : ∀ σ, σ ∈ vertexAut blanusa ↔ σ ∈ auts.toFinset := fun σ ↦ by
    rw [List.mem_toFinset]; exact ⟨mem_auts σ, auts_mem σ⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup auts_nodup]
  rfl

end BlanusaAut

/-! ### Simplicity and the snark properties -/

theorem blanusa_simple : Planarity.IsSimple blanusa := by
  refine ⟨by decide +kernel, ?_⟩
  unfold blanusa
  decide +kernel

theorem blanusa_bridgeless : blanusa.IsBridgeless := by
  by_contra h
  have h0 := flowPoly_blanusa_evals.1
  rw [flowPoly_eq_zero_of_not_bridgeless h] at h0
  simp at h0

theorem blanusa_isSnark : IsSnarkMultigraph blanusa :=
  ⟨blanusa_connected, blanusa_bridgeless, blanusa_cubic, blanusa_not_colourable⟩

/-- `blanusa` has exactly `8` automorphisms. -/
theorem card_vertexAut_blanusa : Nat.card (vertexAut blanusa) = 8 :=
  BlanusaAut.card_vertexAut

/-- `blanusa` has exactly `8` edge-preserving automorphisms. -/
theorem card_endpointIso_blanusa : Nat.card (EndpointIso blanusa blanusa) = 8 := by
  rw [Nat.card_congr (endpointIsoEquiv blanusa_simple), card_vertexAut_blanusa]

end GraphPuzzles.FlowPolynomial
