module

public import GraphPuzzles.EvenCycles.Surgery

@[expose] public section

/-!
# Transferring even-cycle decompositions

Graph-level consequences of the cycle surgery of `GraphPuzzles.EvenCycles.Surgery`:

* `HasECD.subdivide`: restoring a suppressed vertex of degree two (LWCY21, Lemma 3.1 and
  Operation I read backwards; paper §2 and the proof of Lemma 2.4);
* `IsECD.map`: renaming vertices injectively on every cycle (identification of vertices
  that lie on distinct cycles);
* `star` and the local analysis of a decomposition at a vertex;
* `SCycle.parity_of_two_parallel`: a cycle with two parallel edges is a digon.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α β : Type*}

/-! ### Modifying cycles of a decomposition -/

/-- Replace one cycle of an even-cycle decomposition by another even cycle. -/
theorem IsECD.modify {H H' : SGraph α} {cs : List (SCycle α)} (h : IsECD H cs) {c : SCycle α}
    (hc : c ∈ cs) (c' : SCycle α) (hc' : c'.parity = 0) {X Y : SGraph α}
    (hXY : X + c'.edges = Y + c.edges) (hH' : X + H' = Y + H) : HasECD H' := by
  obtain ⟨rest, hperm, hH⟩ := h.1.pick hc
  refine ⟨c' :: rest, ?_, ?_⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons]
    apply add_left_cancel (a := X)
    rw [hH', hH, ← add_assoc, hXY, add_assoc]
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc'
    · exact h.2 d (hperm.symm.subset (List.mem_cons_of_mem _ hd))

/-- Two distinct entries of a list. -/
theorem IsDecomp.pick₂ {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs)
    {c₁ : SCycle α} {rest : List (SCycle α)} (hperm : cs.Perm (c₁ :: rest)) {c₂ : SCycle α}
    (hc₂ : c₂ ∈ rest) : ∃ rest' : List (SCycle α), cs.Perm (c₁ :: c₂ :: rest') ∧
      H = c₁.edges + c₂.edges + (rest'.map SCycle.edges).sum := by
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hc₂
  refine ⟨l₁ ++ l₂, hperm.trans (List.Perm.cons _ List.perm_middle), ?_⟩
  unfold IsDecomp at h
  rw [← h, ((hperm.trans (List.Perm.cons _ List.perm_middle)).map SCycle.edges).sum_eq]
  simp [add_assoc]

/-! ### Subdividing an edge -/

/-- **Restoring a vertex of degree two.** If the graph obtained by suppressing a vertex `p`
of degree two (the new edge `ab` receiving the sum of the signs) has an even-cycle
decomposition, so does the original graph. -/
theorem HasECD.subdivide {H : SGraph α} {a b p : α} {t₁ t₂ : F₂}
    (h : HasECD ((s(a, b), t₁ + t₂) ::ₘ H)) (hp : ¬ VMem p H) (hpa : p ≠ a) (hpb : p ≠ b) :
    HasECD ((s(a, p), t₁) ::ₘ (s(p, b), t₂) ::ₘ H) := by
  obtain ⟨cs, hcs⟩ := h
  obtain ⟨c, hc, hxc⟩ := hcs.1.exists_mem (Multiset.mem_cons_self _ _)
  have hpc : p ∉ c.verts := by
    intro hpv
    obtain ⟨y, hy, hpy⟩ := c.exists_edge_of_mem_verts hpv
    rcases Multiset.mem_cons.mp (Multiset.mem_of_le (hcs.1.le hc) hy) with rfl | hyH
    · rcases Sym2.mem_iff.mp hpy with h | h
      · exact hpa h
      · exact hpb h
    · exact hp ⟨y, hyH, hpy⟩
  obtain ⟨c', he, hpar, -⟩ := c.replaceEdge hxc [(a, t₁), (p, t₂)] (by simp) rfl (by simp)
    (by simpa using hpc)
  refine hcs.modify hc c' ?_ (X := (s(a, b), t₁ + t₂) ::ₘ 0)
    (Y := (s(a, p), t₁) ::ₘ (s(p, b), t₂) ::ₘ 0) ?_ ?_
  · have h0 := hcs.2 c hc
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h0] at hpar
    have := congrArg (· + (t₁ + t₂)) hpar
    simpa [add_assoc] using this
  · simp only [Multiset.cons_add, zero_add]
    rw [he]; rfl
  · simp only [Multiset.cons_add, zero_add]
    rw [Multiset.cons_swap _ (s(a, p), t₁)]
    congr 1
    exact Multiset.cons_swap _ _ _

/-! ### Renaming -/

theorem map_list_sum (f : SEdge α → SEdge β) (L : List (SGraph α)) :
    (L.map (Multiset.map f)).sum = L.sum.map f := by
  induction L with
  | nil => simp
  | cons m L ih => simp [ih]

/-- **Renaming vertices** by a map that is injective on the vertices of every cycle of an
even-cycle decomposition. -/
theorem IsECD.map {H : SGraph α} {cs : List (SCycle α)} (h : IsECD H cs) (f : α → β)
    (hf : ∀ c ∈ cs, Set.InjOn f {v | v ∈ c.verts}) : HasECD (H.map (emap f)) := by
  refine ⟨cs.attach.map fun c ↦ c.1.map f (hf c.1 c.2), ?_, ?_⟩
  · unfold IsDecomp
    rw [← h.1]
    rw [← map_list_sum, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val cs, List.map_map]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    exact SCycle.map_edges f c.1 _
  · intro d hd
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
    rw [SCycle.map_parity]
    exact h.2 c.1 c.2

/-! ### Local structure at a vertex -/

variable [DecidableEq α]

/-- The edges of a signed multigraph at a vertex. -/
def star (H : SGraph α) (x : α) : SGraph α := H.filter fun e ↦ x ∈ e.1

@[simp] theorem star_add (H K : SGraph α) (x : α) : star (H + K) x = star H x + star K x :=
  Multiset.filter_add _ _ _

@[simp] theorem star_zero (x : α) : star (0 : SGraph α) x = 0 := Multiset.filter_zero _

theorem star_cons_of_mem {e : SEdge α} {x : α} (H : SGraph α) (h : x ∈ e.1) :
    star (e ::ₘ H) x = e ::ₘ star H x := Multiset.filter_cons_of_pos _ h

theorem star_cons_of_not_mem {e : SEdge α} {x : α} (H : SGraph α) (h : x ∉ e.1) :
    star (e ::ₘ H) x = star H x := Multiset.filter_cons_of_neg _ h

theorem star_le (H : SGraph α) (x : α) : star H x ≤ H := Multiset.filter_le _ _

theorem star_eq_zero_of_forall {R : SGraph α} {x : α} (h : ∀ e ∈ R, x ∉ e.1) :
    star R x = 0 := Multiset.filter_eq_nil.mpr h

theorem SCycle.star_edges_of_not_mem (c : SCycle α) {x : α} (hx : x ∉ c.verts) :
    star c.edges x = 0 :=
  star_eq_zero_of_forall fun _ he hxe ↦ hx (c.verts_mem_of_mem_edges he hxe)

theorem SCycle.star_edges (c : SCycle α) {x : α} (hx : x ∈ c.verts) :
    ∃ (y z : α) (s s' : F₂) (R : SGraph α), c.edges = (s(y, x), s) ::ₘ (s(x, z), s') ::ₘ R ∧
      star c.edges x = {(s(y, x), s), (s(x, z), s')} ∧ (∀ e ∈ R, x ∉ e.1) ∧
      y ≠ x ∧ z ≠ x ∧ (y = z ↔ c.verts.length = 2) ∧ (y = z → R = 0) := by
  obtain ⟨y, z, s, s', R, he, hR, hy, hz, -, -, hyz, hyzR⟩ := c.nbhd hx
  refine ⟨y, z, s, s', R, he, ?_, hR, hy, hz, hyz, hyzR⟩
  rw [he, star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
    star_eq_zero_of_forall hR]
  rfl

theorem SCycle.card_star_edges (c : SCycle α) (x : α) :
    Multiset.card (star c.edges x) = if x ∈ c.verts then 2 else 0 := by
  split_ifs with hx
  · obtain ⟨y, z, s, s', R, -, hst, -⟩ := c.star_edges hx
    rw [hst]; rfl
  · rw [c.star_edges_of_not_mem hx]; rfl

theorem star_sum_edges (cs : List (SCycle α)) (x : α) :
    star (cs.map SCycle.edges).sum x = (cs.map fun c ↦ star c.edges x).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

theorem IsDecomp.star {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs) (x : α) :
    EvenCycles.star H x = (cs.map fun c ↦ EvenCycles.star c.edges x).sum := by
  unfold IsDecomp at h
  rw [← h, star_sum_edges]

/-- If an edge at `x` lies in a cycle `c`, then `x` is a vertex of `c` and the star of `c` at
`x` is a sub-multiset of the star of the graph. -/
theorem IsDecomp.star_le {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs)
    {c : SCycle α} (hc : c ∈ cs) (x : α) : EvenCycles.star c.edges x ≤ EvenCycles.star H x :=
  Multiset.monotone_filter_left _ (h.le hc)

/-- **A vertex of degree two.** If exactly two edges `e₁, e₂` of `H` meet `x`, then the cycle
containing `e₁` also contains `e₂`. -/
theorem IsDecomp.deg_two {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs) {x : α}
    {e₁ e₂ : SEdge α} (hst : EvenCycles.star H x = {e₁, e₂}) {c : SCycle α} (hc : c ∈ cs)
    (he₁ : e₁ ∈ c.edges) : e₂ ∈ c.edges ∧ x ∈ c.verts ∧
      EvenCycles.star c.edges x = {e₁, e₂} := by
  have hx₁ : x ∈ e₁.1 := by
    have : e₁ ∈ EvenCycles.star H x := by rw [hst]; simp
    exact (Multiset.mem_filter.mp this).2
  have hxc : x ∈ c.verts := c.verts_mem_of_mem_edges he₁ hx₁
  have hle := h.star_le hc x
  rw [hst] at hle
  have hcard := c.card_star_edges x
  rw [ite_eq_left hxc] at hcard
  have heq : EvenCycles.star c.edges x = {e₁, e₂} :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcard]; rfl)
  refine ⟨?_, hxc, heq⟩
  have : e₂ ∈ EvenCycles.star c.edges x := by rw [heq]; simp
  exact Multiset.mem_of_le (EvenCycles.star_le _ _) this

/-- **A cycle with two parallel edges is a digon.** -/
theorem SCycle.eq_digon_of_two_parallel (c : SCycle α) {a b : α} {t t' : F₂}
    (h : (s(a, b), t) ::ₘ (s(a, b), t') ::ₘ 0 ≤ c.edges) :
    c.edges = (s(a, b), t) ::ₘ (s(a, b), t') ::ₘ 0 ∧ c.parity = t + t' := by
  have hac : a ∈ c.verts :=
    c.verts_mem_of_mem_edges (Multiset.mem_of_le h (Multiset.mem_cons_self _ _))
      (Sym2.mem_mk_left _ _)
  obtain ⟨y, z, s, s', R, he, hst, hR, hy, hz, hyz, hyzR⟩ := c.star_edges hac
  have hle : star ((s(a, b), t) ::ₘ (s(a, b), t') ::ₘ 0) a ≤ star c.edges a :=
    Multiset.monotone_filter_left _ h
  rw [star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
    star_zero, hst] at hle
  have heq : (s(a, b), t) ::ₘ (s(a, b), t') ::ₘ 0 = {(s(y, a), s), (s(a, z), s')} :=
    Multiset.eq_of_le_of_card_le hle (by simp)
  have hmem1 : (s(y, a), s) ∈ (s(a, b), t) ::ₘ (s(a, b), t') ::ₘ (0 : SGraph α) := by
    rw [heq]; simp
  have hmem2 : (s(a, z), s') ∈ (s(a, b), t) ::ₘ (s(a, b), t') ::ₘ (0 : SGraph α) := by
    rw [heq]; simp
  have hyb : y = b := by
    simp only [Multiset.mem_cons, Prod.mk.injEq, Multiset.notMem_zero, or_false] at hmem1
    rcases hmem1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    · rcases Sym2.eq_iff.mp h1 with ⟨h, -⟩ | ⟨h, h'⟩
      · exact absurd h hy
      · exact h
  have hzb : z = b := by
    simp only [Multiset.mem_cons, Prod.mk.injEq, Multiset.notMem_zero, or_false] at hmem2
    rcases hmem2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    · rcases Sym2.eq_iff.mp h1 with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h
      · exact absurd h' hz
  have hR0 : R = 0 := hyzR (hyb.trans hzb.symm)
  have hce : c.edges = (s(a, b), t) ::ₘ (s(a, b), t') ::ₘ 0 := by
    rw [he, hR0, heq]; rfl
  refine ⟨hce, ?_⟩
  rw [← c.sgn_edges, hce]
  simp [sgn]

end GraphPuzzles.EvenCycles
