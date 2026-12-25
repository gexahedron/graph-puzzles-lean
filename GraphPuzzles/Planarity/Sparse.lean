module

public import GraphPuzzles.Planarity.Kuratowski

@[expose] public section

/-!
# Sparse supports of minor models

A minor model `M` of `K` in `G` is *supported* by an edge set `D` if `D` contains the model edges
and connects every branch set inside itself.  Every branch set with `n` vertices is connected by
`n − 1` of its edges (a spanning tree, grown one vertex at a time), so every model has a support
with at most `|F(K)| + Σ (|B_w| − 1) ≤ |F(K)| + |V(G)| − |V(K)|` edges.  An edge outside a
support can be deleted without losing the model.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
  {G : LoopMultigraph V E} {K : LoopMultigraph W F}

/-- Adjacency inside `S` along an edge of `D`. -/
def AdjInD (G : LoopMultigraph V E) (S : V → Prop) (D : Finset E) (x y : V) : Prop :=
  S x ∧ S y ∧ ∃ e ∈ D, G.endAt e 0 = x ∧ G.endAt e 1 = y

theorem AdjInD.mono {S : V → Prop} {D D' : Finset E} (hD : D ⊆ D') {x y : V}
    (h : AdjInD G S D x y) : AdjInD G S D' x y := by
  obtain ⟨hx, hy, e, he, h0, h1⟩ := h
  exact ⟨hx, hy, e, hD he, h0, h1⟩

/-- `D` supports the minor model `M`. -/
structure MinorModel.Supported (M : MinorModel K G) (D : Finset E) : Prop where
  edge_mem : ∀ f, M.edge f ∈ D
  connected : ∀ w a b, M.branch a = some w → M.branch b = some w →
    EqvGen (AdjInD G (fun x ↦ M.branch x = some w) D) a b

/-- A model supported away from `g` is a model in `G − g`. -/
def MinorModel.deleteOfSupported (M : MinorModel K G) {D : Finset E} (hD : M.Supported D)
    {g : E} (hg : g ∉ D) : MinorModel K (deleteEdge G g) where
  branch := M.branch
  nonempty := M.nonempty
  connected w a b ha hb := eqvGen_mono (fun x y h ↦ by
      obtain ⟨hx, hy, e, he, h0, h1⟩ := h
      exact ⟨hx, hy, ⟨e, fun h' ↦ hg (h' ▸ he)⟩, h0, h1⟩) (hD.connected w a b ha hb)
  edge f := ⟨M.edge f, fun h ↦ hg (h ▸ hD.edge_mem f)⟩
  edge_injective _ _ h := M.edge_injective (congrArg Subtype.val h)
  endMap := M.endMap
  edge_ends := M.edge_ends

theorem spanning_aux (S : V → Prop) [DecidablePred S]
    (hS : ∀ a b, S a → S b → EqvGen (AdjIn G S) a b) :
    ∀ n (A : Finset V) (T : Finset E), (∀ a ∈ A, S a) → A.Nonempty → T.card + 1 = A.card →
      (∀ e ∈ T, G.endAt e 0 ∈ A ∧ G.endAt e 1 ∈ A) →
      (∀ a ∈ A, ∀ b ∈ A, EqvGen (AdjInD G S T) a b) →
      (Finset.univ.filter S).card = A.card + n →
      ∃ T' : Finset E, T'.card + 1 = (Finset.univ.filter S).card ∧
        ∀ a b, S a → S b → EqvGen (AdjInD G S T') a b := by
  intro n
  induction n with
  | zero =>
    intro A T hAS _ hcard _ hconn hn
    have hsub : A ⊆ Finset.univ.filter S := fun a ha ↦ by simp [hAS a ha]
    have heq : A = Finset.univ.filter S := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨T, by rw [← heq]; exact hcard, fun a b ha hb ↦ hconn a ?_ b ?_⟩
    · rw [heq]; simp [ha]
    · rw [heq]; simp [hb]
  | succ n ih =>
    intro A T hAS hne hcard hTA hconn hn
    obtain ⟨b, hb, hbA⟩ : ∃ b ∈ Finset.univ.filter S, b ∉ A := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (fun x hx ↦ h x hx)
      omega
    obtain ⟨a, ha⟩ := hne
    have hbS : S b := (Finset.mem_filter.mp hb).2
    -- a step leaving `A`
    obtain ⟨f, k, hfk, hfk', hS0, hS1⟩ : ∃ f k, G.endAt f k ∈ A ∧ G.endAt f (Fin.rev k) ∉ A ∧
        S (G.endAt f 0) ∧ S (G.endAt f 1) := by
      by_contra hno
      push Not at hno
      have := (eqvGen_closed_iff (· ∈ A) (fun x y hxy ↦ ?_) (hS a b (hAS a ha) hbS)).mp ha
      · exact hbA this
      · obtain ⟨hx, hy, f, rfl, rfl⟩ := hxy
        constructor
        · intro h; by_contra h'; exact hno f 0 h h' hx hy
        · intro h
          by_contra h'
          exact hno f 1 h (by simpa using h') hx hy
    have hfT : f ∉ T := fun h ↦ by
      have := hTA f h
      fin_cases k
      · exact hfk' this.2
      · exact hfk' this.1
    set z := G.endAt f (Fin.rev k)
    have hzS : S z := by
      fin_cases k
      · exact hS1
      · exact hS0
    have hstep : EqvGen (AdjInD G S (insert f T)) (G.endAt f k) z := by
      have hr := EqvGen.rel _ _ (show AdjInD G S (insert f T) (G.endAt f 0) (G.endAt f 1) from
        ⟨hS0, hS1, f, Finset.mem_insert_self _ _, rfl, rfl⟩)
      fin_cases k
      · exact hr
      · exact EqvGen.symm _ _ hr
    have hmono : ∀ x y, EqvGen (AdjInD G S T) x y → EqvGen (AdjInD G S (insert f T)) x y :=
      fun x y h ↦ eqvGen_mono (fun _ _ ↦ AdjInD.mono (Finset.subset_insert _ _)) h
    have hreach : ∀ x ∈ insert z A, EqvGen (AdjInD G S (insert f T)) x (G.endAt f k) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact EqvGen.symm _ _ hstep
      · exact hmono _ _ (hconn x hx _ hfk)
    refine ih (insert z A) (insert f T) (fun x hx ↦ ?_) ⟨z, Finset.mem_insert_self _ _⟩ ?_
      (fun g hg ↦ ?_) (fun x hx y hy ↦ (hreach x hx).trans _ _ _ (EqvGen.symm _ _ (hreach y hy)))
      ?_
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hzS
      · exact hAS x hx
    · rw [Finset.card_insert_of_notMem hfT, Finset.card_insert_of_notMem hfk']; omega
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · fin_cases k
        · exact ⟨Finset.mem_insert_of_mem hfk, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hfk⟩
      · exact ⟨Finset.mem_insert_of_mem (hTA g hg).1, Finset.mem_insert_of_mem (hTA g hg).2⟩
    · rw [Finset.card_insert_of_notMem hfk']; omega

/-- **Spanning trees.** A connected vertex set with `n` vertices is connected by `n − 1` of its
edges. -/
theorem exists_spanning (S : V → Prop) [DecidablePred S]
    (hS : ∀ a b, S a → S b → EqvGen (AdjIn G S) a b) {a₀ : V} (ha₀ : S a₀) :
    ∃ T : Finset E, T.card + 1 = (Finset.univ.filter S).card ∧
      ∀ a b, S a → S b → EqvGen (AdjInD G S T) a b := by
  have hpos : 1 ≤ (Finset.univ.filter S).card :=
    Finset.card_pos.mpr ⟨a₀, by simp [ha₀]⟩
  refine spanning_aux S hS ((Finset.univ.filter S).card - 1) {a₀} ∅ (fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact ha₀)
    ⟨a₀, Finset.mem_singleton_self _⟩ (by simp) (by simp) (fun a ha b hb ↦ ?_) ?_
  · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact EqvGen.refl _
  · rw [Finset.card_singleton]; omega

/-- The branch sets have at most `|V|` vertices in total. -/
theorem MinorModel.sum_card_le (M : MinorModel K G) :
    ∑ w, (Finset.univ.filter fun x ↦ M.branch x = some w).card ≤ Fintype.card V := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro w _ w' _ hww'
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    exact hww' (Option.some.inj (hx.symm.trans hx'))

/-- **Sparse support.** Every minor model has a support `D` with
`|D| + |V(K)| ≤ |F(K)| + |V(G)|`. -/
theorem MinorModel.exists_sparse_support (M : MinorModel K G) :
    ∃ D : Finset E, M.Supported D ∧ D.card + Fintype.card W ≤ Fintype.card F + Fintype.card V := by
  classical
  have hT : ∀ w, ∃ T : Finset E,
      T.card + 1 = (Finset.univ.filter fun x ↦ M.branch x = some w).card ∧
      ∀ a b, M.branch a = some w → M.branch b = some w →
        EqvGen (AdjInD G (fun x ↦ M.branch x = some w) T) a b := by
    intro w
    obtain ⟨a₀, ha₀⟩ := M.nonempty w
    exact exists_spanning _ (M.connected w) ha₀
  choose T hTcard hTconn using hT
  refine ⟨Finset.univ.image M.edge ∪ Finset.univ.biUnion T, ⟨fun f ↦ ?_, fun w a b ha hb ↦ ?_⟩, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · exact eqvGen_mono (fun _ _ ↦ AdjInD.mono (fun g hg ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hg⟩))) (hTconn w a b ha hb)
  · have h1 := Finset.card_union_le (Finset.univ.image M.edge) (Finset.univ.biUnion T)
    have h2 : (Finset.univ.image M.edge).card ≤ Fintype.card F := by
      rw [← Finset.card_univ]; exact Finset.card_image_le
    have h3 := Finset.card_biUnion_le (s := Finset.univ) (t := T)
    have h4 := M.sum_card_le
    have h5 : ∑ w, ((T w).card + 1) =
        ∑ w, (Finset.univ.filter fun x ↦ M.branch x = some w).card :=
      Finset.sum_congr rfl fun w _ ↦ hTcard w
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h5
    omega

/-- **Handshake** for cubic multigraphs: `2|E| = 3|V|`. -/
theorem two_mul_card_edges (hcub : ∀ v, G.degree v = 3) :
    2 * Fintype.card E = 3 * Fintype.card V := by
  have h1 : Fintype.card (HalfEdge E) = Fintype.card E * 2 := by
    simp [HalfEdge, Fintype.card_prod]
  have h2 : Fintype.card (HalfEdge E) = ∑ v, G.degree v := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv G.vertex).symm, Fintype.card_sigma]
    rfl
  rw [h2] at h1
  simp only [hcub, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  omega

/-- A branch set with one vertex `p` carries all edges of its vertex of `K`. -/
theorem MinorModel.degree_le (M : MinorModel K G) {w : W} {p : V}
    (hp : ∀ v, M.branch v = some w → v = p) : K.degree w ≤ G.degree p := by
  refine Fintype.card_le_of_injective (fun d ↦ ⟨(M.edge d.1.1, M.endMap d.1.1 d.1.2), ?_⟩) ?_
  · apply hp
    change M.branch (G.endAt (M.edge d.1.1) (M.endMap d.1.1 d.1.2)) = some w
    rw [M.edge_ends]
    exact congrArg some d.2
  · rintro ⟨⟨f, i⟩, hd⟩ ⟨⟨f', i'⟩, hd'⟩ h
    have h1 : M.edge f = M.edge f' := congrArg (fun x ↦ x.1.1) h
    have hf : f = f' := M.edge_injective h1
    subst hf
    have h2 : M.endMap f i = M.endMap f i' := congrArg (fun x ↦ x.1.2) h
    have hi : i = i' := (M.endMap f).injective h2
    subst hi
    rfl

end GraphPuzzles.Planarity
