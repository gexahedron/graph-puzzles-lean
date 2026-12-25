module

public import GraphPuzzles.Core.Color
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Signed multigraphs and even-cycle decompositions

A signed multigraph over a type `α` of vertex labels is presented by the multiset of its
signed edges; an edge is an unordered pair of labels together with a sign in `F₂`
(paper, §2: a *signed graph* `(H, σ)`). A cycle is given by a cyclic list of *steps*
`(v, s)`: the vertex `v` and the sign `s` of the edge from `v` to the next vertex of the
list. The vertices of a cycle are distinct and there are at least two of them; a cycle of
length two is a digon (two parallel edges). An even-cycle decomposition of a signed graph is
a list of cycles of parity `0` whose edge multisets add up to the edge multiset of the graph.

This presentation identifies parallel edges of the same sign. That is harmless for the
existence of a decomposition, and the bridge to labelled edges is made in
`GraphPuzzles.EvenCycles.Bridge`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α β : Type*}

theorem F₂_two : (2 : F₂) = 0 := rfl

/-- Normalisation for `linear_combination` over `F₂`: `ring_nf` followed by `2 = 0`. -/
macro "f2norm" : tactic =>
  `(tactic| (ring_nf; try simp only [F₂_two, zero_mul, mul_zero, add_zero, zero_add]; try ring_nf; try simp [F₂_two]))

/-- Close an equation between multisets built from `::ₘ`, list coercions and `+`. -/
macro "mabel" : tactic =>
  `(tactic| ((try simp only [← Multiset.coe_add, ← Multiset.singleton_add, ← Multiset.cons_coe, Multiset.coe_nil, add_zero, zero_add]); (first | done | abel)))

/-- A signed edge: an unordered pair of vertex labels and a sign. -/
abbrev SEdge (α : Type*) := Sym2 α × F₂

/-- A signed multigraph, presented by the multiset of its signed edges. -/
abbrev SGraph (α : Type*) := Multiset (SEdge α)

/-- The parity `σ(H)` of a signed multigraph: the sum of its signs. -/
def sgn (H : SGraph α) : F₂ := (H.map Prod.snd).sum

@[simp] theorem sgn_zero : sgn (0 : SGraph α) = 0 := by simp [sgn]

@[simp] theorem sgn_add (H K : SGraph α) : sgn (H + K) = sgn H + sgn K := by
  simp [sgn]

@[simp] theorem sgn_cons (x : SEdge α) (H : SGraph α) : sgn (x ::ₘ H) = x.2 + sgn H := by
  simp [sgn]

/-! ### Walks given by steps -/

/-- The vertex of the first step of `l`, or `z` if `l` is empty. -/
def firstOr : List (α × F₂) → α → α
  | [], z => z
  | p :: _, _ => p.1

@[simp] theorem firstOr_nil (z : α) : firstOr ([] : List (α × F₂)) z = z := rfl
@[simp] theorem firstOr_cons (p : α × F₂) (l : List (α × F₂)) (z : α) :
    firstOr (p :: l) z = p.1 := rfl

theorem firstOr_append (l₁ l₂ : List (α × F₂)) (z : α) :
    firstOr (l₁ ++ l₂) z = firstOr l₁ (firstOr l₂ z) := by
  cases l₁ <;> rfl

/-- The edges traversed by the steps `l` of a walk that ends at the vertex `z`. -/
def pathEdges : List (α × F₂) → α → List (SEdge α)
  | [], _ => []
  | p :: rest, z => (s(p.1, firstOr rest z), p.2) :: pathEdges rest z

@[simp] theorem pathEdges_nil (z : α) : pathEdges ([] : List (α × F₂)) z = [] := rfl
@[simp] theorem pathEdges_cons (p : α × F₂) (l : List (α × F₂)) (z : α) :
    pathEdges (p :: l) z = (s(p.1, firstOr l z), p.2) :: pathEdges l z := rfl

theorem pathEdges_append (l₁ l₂ : List (α × F₂)) (z : α) :
    pathEdges (l₁ ++ l₂) z = pathEdges l₁ (firstOr l₂ z) ++ pathEdges l₂ z := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, pathEdges_cons, ih, firstOr_append]

@[simp] theorem length_pathEdges (l : List (α × F₂)) (z : α) :
    (pathEdges l z).length = l.length := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [ih]

theorem map_snd_pathEdges (l : List (α × F₂)) (z : α) :
    (pathEdges l z).map Prod.snd = l.map Prod.snd := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [ih]

theorem mem_pathEdges {l : List (α × F₂)} {z : α} {x : SEdge α} :
    x ∈ pathEdges l z ↔
      ∃ l₁ p l₂, l = l₁ ++ p :: l₂ ∧ x = (s(p.1, firstOr l₂ z), p.2) := by
  induction l with
  | nil => simp
  | cons q rest ih =>
    simp only [pathEdges_cons, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨l₁, p, l₂, rfl, rfl⟩)
      · exact ⟨[], q, rest, rfl, h⟩
      · exact ⟨q :: l₁, p, l₂, rfl, rfl⟩
    · rintro ⟨l₁, p, l₂, hl, rfl⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact Or.inl rfl
      | cons r l₁ =>
        simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact Or.inr ⟨l₁, p, l₂, rfl, rfl⟩

/-- Every vertex of an edge of a walk is a vertex of the walk or its last vertex. -/
theorem mem_of_mem_pathEdges {l : List (α × F₂)} {z : α} {x : SEdge α}
    (hx : x ∈ pathEdges l z) {v : α} (hv : v ∈ x.1) : v ∈ l.map Prod.fst ∨ v = z := by
  obtain ⟨l₁, p, l₂, rfl, rfl⟩ := mem_pathEdges.mp hx
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · left; simp
  · cases l₂ with
    | nil => right; rfl
    | cons q l₂ => left; simp

/-- The edges of the closed walk with steps `l` (back to its first vertex). -/
def cycEdges (l : List (α × F₂)) : List (SEdge α) :=
  match l with
  | [] => []
  | p :: _ => pathEdges l p.1

theorem cycEdges_eq (l : List (α × F₂)) (z : α) : cycEdges l = pathEdges l (firstOr l z) := by
  cases l <;> rfl

theorem cycEdges_append_perm (l₁ l₂ : List (α × F₂)) :
    (cycEdges (l₁ ++ l₂)).Perm (cycEdges (l₂ ++ l₁)) := by
  cases l₁ with
  | nil => simp
  | cons p r =>
    cases l₂ with
    | nil => simp
    | cons q r' =>
      rw [cycEdges_eq _ p.1, cycEdges_eq _ p.1, pathEdges_append, pathEdges_append]
      simp only [firstOr_cons, List.cons_append]
      exact List.perm_append_comm


/-! ### Cycles -/

/-- A cycle: a cyclic list of steps `(v, s)`, where `s` is the sign of the edge from `v` to
the next vertex (the last step returns to the first vertex). The vertices are distinct and
there are at least two of them. -/
structure SCycle (α : Type*) where
  steps : List (α × F₂)
  two_le : 2 ≤ steps.length
  nodup : (steps.map Prod.fst).Nodup

namespace SCycle

/-- The vertices of a cycle, in cyclic order. -/
def verts (c : SCycle α) : List α := c.steps.map Prod.fst

/-- The multiset of signed edges of a cycle. -/
def edges (c : SCycle α) : SGraph α := (cycEdges c.steps : Multiset (SEdge α))

/-- The parity of a cycle. -/
def parity (c : SCycle α) : F₂ := (c.steps.map Prod.snd).sum

theorem sgn_edges (c : SCycle α) : sgn c.edges = c.parity := by
  obtain ⟨l, h2, _⟩ := c
  cases l with
  | nil => simp at h2
  | cons p r =>
    simp only [edges, parity, sgn, cycEdges, Multiset.map_coe, Multiset.sum_coe]
    rw [map_snd_pathEdges]

/-- Cut the step list of a cycle into `l₁ ++ l₂` and rotate to `l₂ ++ l₁`. -/
def rot (c : SCycle α) (l₁ l₂ : List (α × F₂)) (h : c.steps = l₁ ++ l₂) : SCycle α where
  steps := l₂ ++ l₁
  two_le := by have := c.two_le; rw [h] at this; simp at this ⊢; omega
  nodup := by
    have := c.nodup
    rw [h, List.map_append] at this
    rw [List.map_append]
    exact List.nodup_append_comm.mp this

theorem rot_edges (c : SCycle α) (l₁ l₂ : List (α × F₂)) (h : c.steps = l₁ ++ l₂) :
    (c.rot l₁ l₂ h).edges = c.edges := by
  simp only [edges, rot, h]
  exact Multiset.coe_eq_coe.mpr (cycEdges_append_perm l₂ l₁)

theorem rot_parity (c : SCycle α) (l₁ l₂ : List (α × F₂)) (h : c.steps = l₁ ++ l₂) :
    (c.rot l₁ l₂ h).parity = c.parity := by
  simp only [parity, rot, h, List.map_append, List.sum_append]
  exact add_comm _ _

theorem rot_verts (c : SCycle α) (l₁ l₂ : List (α × F₂)) (h : c.steps = l₁ ++ l₂) :
    (c.rot l₁ l₂ h).verts.Perm c.verts := by
  simp only [verts, rot, h, List.map_append]
  exact List.perm_append_comm

/-- The relation "same cycle up to rotation": same edges, parity and vertex set. -/
structure Equiv' (c c' : SCycle α) : Prop where
  edges : c'.edges = c.edges
  parity : c'.parity = c.parity
  verts : c'.verts.Perm c.verts

theorem Equiv'.refl (c : SCycle α) : Equiv' c c := ⟨rfl, rfl, List.Perm.refl _⟩

theorem Equiv'.rot (c : SCycle α) (l₁ l₂ : List (α × F₂)) (h : c.steps = l₁ ++ l₂) :
    Equiv' c (c.rot l₁ l₂ h) :=
  ⟨rot_edges c l₁ l₂ h, rot_parity c l₁ l₂ h, rot_verts c l₁ l₂ h⟩

theorem mem_edges_iff (c : SCycle α) (x : SEdge α) :
    x ∈ c.edges ↔ x ∈ cycEdges c.steps := Multiset.mem_coe

/-- Every edge of a cycle is the first edge of a rotation of the cycle. -/
theorem exists_rot_first (c : SCycle α) {x : SEdge α} (hx : x ∈ c.edges) :
    ∃ c' : SCycle α, Equiv' c c' ∧ ∃ p q rest, c'.steps = p :: q :: rest ∧
      x = (s(p.1, q.1), p.2) := by
  have h2 := c.two_le
  obtain ⟨l, hl2, hnd⟩ := c
  cases l with
  | nil => simp at hl2
  | cons p₀ r₀ =>
    rw [mem_edges_iff] at hx
    change x ∈ pathEdges (p₀ :: r₀) p₀.1 at hx
    obtain ⟨l₁, p, l₂, hl, rfl⟩ := mem_pathEdges.mp hx
    let c : SCycle α := ⟨p₀ :: r₀, hl2, hnd⟩
    refine ⟨c.rot l₁ (p :: l₂) hl, Equiv'.rot c _ _ hl, ?_⟩
    have hne : l₂ ++ l₁ ≠ [] := by
      intro h
      simp only [List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      simp at hl2
    obtain ⟨q, rest, hqr⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨p, q, rest, ?_, ?_⟩
    · simp [rot, hqr]
    · have hq : firstOr (l₂ ++ l₁) p₀.1 = q.1 := by rw [hqr]; rfl
      rw [firstOr_append] at hq
      have hz : firstOr l₁ p.1 = p₀.1 := by
        cases l₁ with
        | nil => simp only [List.nil_append, List.cons.injEq] at hl; rw [← hl.1]; rfl
        | cons r l₁ => simp only [List.cons_append, List.cons.injEq] at hl; rw [hl.1]; rfl
      have hq' : firstOr (l₂ ++ l₁) p.1 = q.1 := by rw [hqr]; rfl
      rw [firstOr_append, hz] at hq'
      rw [hq']

theorem verts_mem_of_mem_edges (c : SCycle α) {x : SEdge α} (hx : x ∈ c.edges) {v : α}
    (hv : v ∈ x.1) : v ∈ c.verts := by
  have h2 := c.two_le
  obtain ⟨l, hl2, hnd⟩ := c
  cases l with
  | nil => simp at hl2
  | cons p₀ r₀ =>
    rw [mem_edges_iff] at hx
    change x ∈ pathEdges (p₀ :: r₀) p₀.1 at hx
    rcases mem_of_mem_pathEdges hx hv with h | rfl
    · exact h
    · simp [verts]

theorem exists_edge_of_mem_verts (c : SCycle α) {v : α} (hv : v ∈ c.verts) :
    ∃ x ∈ c.edges, v ∈ x.1 := by
  have h2 := c.two_le
  obtain ⟨l, hl2, hnd⟩ := c
  cases l with
  | nil => simp at hl2
  | cons p₀ r₀ =>
    simp only [verts, List.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hp
    refine ⟨(s(p.1, firstOr l₂ p₀.1), p.2), ?_, Sym2.mem_mk_left _ _⟩
    rw [mem_edges_iff]
    change _ ∈ pathEdges (p₀ :: r₀) p₀.1
    rw [hl, pathEdges_append]
    simp

end SCycle

/-! ### Decompositions -/

/-- `cs` is a decomposition of `H` into cycles. -/
def IsDecomp (H : SGraph α) (cs : List (SCycle α)) : Prop := (cs.map SCycle.edges).sum = H

/-- `cs` is an even-cycle decomposition of `H`: a decomposition into cycles of parity `0`. -/
def IsECD (H : SGraph α) (cs : List (SCycle α)) : Prop :=
  IsDecomp H cs ∧ ∀ c ∈ cs, c.parity = 0

/-- The signed multigraph `H` admits an even-cycle decomposition. -/
def HasECD (H : SGraph α) : Prop := ∃ cs, IsECD H cs

theorem hasECD_zero : HasECD (0 : SGraph α) := ⟨[], by simp [IsECD, IsDecomp]⟩

theorem HasECD.add {H K : SGraph α} (hH : HasECD H) (hK : HasECD K) : HasECD (H + K) := by
  obtain ⟨cs, hcs, hcs0⟩ := hH
  obtain ⟨ds, hds, hds0⟩ := hK
  refine ⟨cs ++ ds, ?_, ?_⟩
  · simp only [IsDecomp, List.map_append, List.sum_append] at hcs hds ⊢
    rw [hcs, hds]
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hcs0 c h
    · exact hds0 c h

theorem hasECD_cycle (c : SCycle α) (hc : c.parity = 0) : HasECD c.edges :=
  ⟨[c], by simp [IsECD, IsDecomp, hc]⟩

theorem HasECD.congr {H K : SGraph α} (h : HasECD H) (e : H = K) : HasECD K := e ▸ h

theorem sgn_sum_edges (cs : List (SCycle α)) :
    sgn (cs.map SCycle.edges).sum = (cs.map SCycle.parity).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, SCycle.sgn_edges]

theorem IsDecomp.sgn {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs) :
    sgn H = (cs.map SCycle.parity).sum := by
  rw [← h, sgn_sum_edges]

theorem HasECD.sgn_eq_zero {H : SGraph α} (h : HasECD H) : sgn H = 0 := by
  obtain ⟨cs, hcs, hcs0⟩ := h
  rw [hcs.sgn]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact hcs0 c hc

theorem mem_list_sum {L : List (SGraph α)} {x : SEdge α} : x ∈ L.sum ↔ ∃ m ∈ L, x ∈ m := by
  induction L with
  | nil => simp
  | cons m L ih => simp [Multiset.mem_add, ih]

/-- Pick out one cycle of a decomposition. -/
theorem IsDecomp.pick {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs) {c : SCycle α}
    (hc : c ∈ cs) : ∃ rest : List (SCycle α), cs.Perm (c :: rest) ∧
      H = c.edges + (rest.map SCycle.edges).sum := by
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hc
  refine ⟨l₁ ++ l₂, List.perm_middle, ?_⟩
  unfold IsDecomp at h
  rw [← h, (List.perm_middle.map SCycle.edges).sum_eq]
  simp

theorem IsDecomp.le {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs) {c : SCycle α}
    (hc : c ∈ cs) : c.edges ≤ H := by
  obtain ⟨rest, -, hH⟩ := h.pick hc
  rw [hH]
  exact Multiset.le_add_right _ _

theorem IsDecomp.exists_mem {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs)
    {x : SEdge α} (hx : x ∈ H) : ∃ c ∈ cs, x ∈ c.edges := by
  rw [← h] at hx
  obtain ⟨m, hm, hxm⟩ := mem_list_sum.mp hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  exact ⟨c, hc, hxm⟩

/-- Replace one cycle `c` of an even-cycle decomposition of `R + c.edges`... general form:
if `c` is a cycle of an even-cycle decomposition of `H`, then replacing its edges by those of
an even cycle `c'` gives an even-cycle decomposition. -/
theorem IsECD.replace {H : SGraph α} {cs : List (SCycle α)} (h : IsECD H cs) {c : SCycle α}
    (hc : c ∈ cs) {R K : SGraph α} (hcR : c.edges = R) (hH : H = R + K) (c' : SCycle α)
    (hc' : c'.parity = 0) : HasECD (c'.edges + K) := by
  obtain ⟨rest, hperm, hH'⟩ := h.1.pick hc
  refine ⟨c' :: rest, ?_, ?_⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons]
    congr 1
    rw [hH, ← hcR] at hH'
    exact (add_left_cancel hH').symm
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc'
    · exact h.2 d (hperm.symm.subset (List.mem_cons_of_mem _ hd))

/-- A vertex label occurs in a signed multigraph. -/
def VMem (v : α) (H : SGraph α) : Prop := ∃ x ∈ H, v ∈ x.1

theorem not_vmem_cycle {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs)
    {c : SCycle α} (hc : c ∈ cs) {v : α} (hv : ¬ VMem v H) : v ∉ c.verts := by
  intro hvc
  obtain ⟨x, hx, hvx⟩ := c.exists_edge_of_mem_verts hvc
  exact hv ⟨x, Multiset.mem_of_le (h.le hc) hx, hvx⟩

end GraphPuzzles.EvenCycles
