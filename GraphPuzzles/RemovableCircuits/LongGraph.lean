module

public import GraphPuzzles.RemovableCircuits.LongRot
public import GraphPuzzles.RemovableCircuits.BridgeTwoConnected
public import GraphPuzzles.RemovableCircuits.WeightedBasic

@[expose] public section

/-!
# Long chains: circuits of length eight, even sets, and a criterion for removability
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Long

open LoopMultigraph
open scoped BigOperators

universe u v

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The edge `e` joins `x` and `y`. -/
def Joins (G : LoopMultigraph V E) (e : E) (x y : V) : Prop :=
  (G.endAt e 0 = x ∧ G.endAt e 1 = y) ∨ (G.endAt e 0 = y ∧ G.endAt e 1 = x)

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.colour {α : Type*} {e : E} {x y : V} (h : Joins G e x y) {c : V → α}
    (hc : c (G.endAt e 0) = c (G.endAt e 1)) : c x = c y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [← h0, ← h1, hc]
  · rw [← h0, ← h1, hc]

variable {v : Fin 8 → V} {e : Fin 8 → E}

omit [DecidableEq V] [DecidableEq E] in
theorem seq_injective (hv : Function.Injective v) (h : ∀ i, Joins G (e i) (v i) (v (i + 1))) :
    Function.Injective e := by
  intro i j hij
  have h1 := h i
  rw [hij] at h1
  have key : ∀ i j : Fin 8, (i = j ∧ i + 1 = j + 1) ∨ (i = j + 1 ∧ i + 1 = j) → i = j := by
    decide
  apply key
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h j with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact .inl ⟨hv (a.symm.trans a'), hv (b.symm.trans b')⟩
  · exact .inr ⟨hv (a.symm.trans a'), hv (b.symm.trans b')⟩
  · exact .inr ⟨hv (b.symm.trans b'), hv (a.symm.trans a')⟩
  · exact .inl ⟨hv (b.symm.trans b'), hv (a.symm.trans a')⟩

/-- A closed sequence of eight different vertices is a circuit. -/
def octagon (hv : Function.Injective v) (h : ∀ i, Joins G (e i) (v i) (v (i + 1))) :
    G.OrdinaryCircuit where
  edges := Finset.univ.image e
  nonempty := ⟨e 0, by simp⟩
  connected := by
    refine ⟨e 0, by simp, ?_⟩
    have hadj : ∀ i, G.EdgeAdjacent (e i) (e (i + 1)) := by
      intro i
      rcases h i with ⟨-, b⟩ | ⟨b, -⟩ <;> rcases h (i + 1) with ⟨a', -⟩ | ⟨-, a'⟩ <;>
        exact ⟨_, _, b.trans a'.symm⟩
    have key : ∀ m : ℕ, ∀ hm : m < 8, Relation.ReflTransGen
        (fun x y : E ↦ x ∈ Finset.univ.image e ∧ y ∈ Finset.univ.image e ∧ G.EdgeAdjacent x y)
        (e 0) (e ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => exact fun _ ↦ .refl
      | succ m ih =>
        intro hm
        refine (ih (by omega)).tail ⟨by simp, by simp, ?_⟩
        have h1 := hadj ⟨m, by omega⟩
        rwa [show (⟨m, by omega⟩ : Fin 8) + 1 = ⟨m + 1, hm⟩ from
          Fin.ext (by simp [Fin.val_add]; omega)] at h1
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact key i.1 i.2
  twoRegular := by
    intro w hw
    obtain ⟨x, hx, i, hi⟩ := G.mem_edgeSupport_iff.1 hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, rfl⟩ : ∃ k, v k = w := by
      rcases h j with ⟨a, b⟩ | ⟨a, b⟩ <;> fin_cases i
      · exact ⟨_, a.symm.trans hi⟩
      · exact ⟨_, b.symm.trans hi⟩
      · exact ⟨_, a.symm.trans hi⟩
      · exact ⟨_, b.symm.trans hi⟩
    have h1 : ∀ j, (∑ i : Fin 2, if G.endAt (e j) i = v k then 1 else 0) =
        (if j = k then 1 else 0) + (if j + 1 = k then 1 else 0) := by
      intro j
      rw [Fin.sum_univ_two]
      rcases h j with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b, hv.eq_iff]
      rw [add_comm]
    simp only [degreeIn, Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_image fun a _ b _ hab ↦ seq_injective hv h hab, Finset.sum_congr rfl fun j _ ↦ h1 j]
    have h2 : ∀ k : Fin 8, (∑ j : Fin 8, ((if j = k then 1 else 0) +
        (if j + 1 = k then 1 else 0))) = 2 := by decide
    exact h2 k

theorem mem_octagon {hv : Function.Injective v} {h : ∀ i, Joins G (e i) (v i) (v (i + 1))}
    {x : E} : x ∈ (octagon hv h).edges ↔ ∃ i, e i = x := by
  simp [octagon]

theorem even_symmDiff {F D : Finset E} (hF : G.IsEvenEdgeSet F)
    (hD : G.IsEvenEdgeSet D) : G.IsEvenEdgeSet ((F \ D) ∪ (D \ F)) := by
  intro w
  rw [Finset.sum_union (Finset.disjoint_left.2 fun x h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1)]
  have a := Finset.sum_inter_add_sum_sdiff F D (G.edgeIncidence w)
  have b := Finset.sum_inter_add_sum_sdiff D F (G.edgeIncidence w)
  rw [hF w] at a
  rw [hD w, Finset.inter_comm] at b
  have c := congrArg₂ (· + ·) a b
  simp only [add_zero] at c
  rw [← c]
  have := F₂_add_self (∑ x ∈ F ∩ D, G.edgeIncidence w x)
  rw [add_add_add_comm, this, zero_add]

end General

/-! ### The model display -/

variable {n : ℕ} (π : Equiv.Perm (Fin n))

theorem rim_even : (permGraph π).IsEvenEdgeSet (permRim n) := by
  intro w
  have hr : permRim n = Finset.univ.image (Sum.inl : Bool × Fin n → _) := by
    ext x
    rcases x with x | x <;> simp [permRim]
  rw [hr, Finset.sum_image fun a _ b _ h ↦ Sum.inl_injective h]
  have h1 : ∀ x : Bool × Fin n, (permGraph π).edgeIncidence w (Sum.inl x) =
      (if x = w then 1 else 0) + (if x = (w.1, (finRotate n).symm w.2) then 1 else 0) := by
    rintro ⟨b, i⟩
    obtain ⟨b', i'⟩ := w
    simp only [edgeIncidence, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq,
      Equiv.eq_symm_apply]
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_add_distrib]
  simp [F₂_add_self]

theorem degree_deleteEdges_le (X : Finset (PermEdge n)) (w : Bool × Fin n) :
    (deleteEdges (permGraph π) X).degree w ≤ 3 := by
  unfold LoopMultigraph.degree
  let g : {e // e ∉ X} × Fin 2 → Fin 3 := fun h ↦
    match h.1.1 with
    | .inl _ => if h.2 = 0 then 0 else 1
    | .inr _ => 2
  have hg : ∀ h h' : {e // e ∉ X} × Fin 2, g h = g h' →
      (deleteEdges (permGraph π) X).vertex h = (deleteEdges (permGraph π) X).vertex h' →
      h = h' := by
    rintro ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩ hxy h2
    rcases x with ⟨b, x⟩ | x <;> rcases y with ⟨b', y⟩ | y <;> fin_cases i <;> fin_cases j <;>
      simp [g, deleteEdges, permGraph, vertex] at hxy h2 ⊢ <;> simp_all
  let f : (deleteEdges (permGraph π) X).halfEdgesAt w → Fin 3 := fun h ↦ g h.1
  have hf : Function.Injective f := fun h h' hh ↦ Subtype.ext (hg _ _ hh (h.2.trans h'.2.symm))
  simpa using Fintype.card_le_of_injective f hf

/-- A circuit is removable if every two-colouring with at most one broken retained edge is
constant. -/
theorem removable_of_few (hn : 2 ≤ n) (C : (permGraph π).OrdinaryCircuit)
    (h : ∀ c : Bool × Fin n → Bool, ∀ e₀ : PermEdge n, e₀ ∉ C.edges ∩ permRim n →
      (∀ e ∉ C.edges ∩ permRim n, e ≠ e₀ →
        c ((permGraph π).endAt e 0) = c ((permGraph π).endAt e 1)) → ∀ x y, c x = c y) :
    PermRemovable π := by
  refine ⟨C, Bridge.isTwoConnected_of_isBridgeless ?_ (degree_deleteEdges_le π _) ?_ ?_ ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  · rintro ⟨⟨b, i⟩ | i, hx⟩
    · change (b, i) ≠ (b, finRotate n i)
      intro hh
      have h1 : rot n 0 i = rot n 1 i := by simpa [rot] using (Prod.mk.inj hh).2
      have := rot_inj h1 (by omega) (by omega)
      omega
    · change (false, i) ≠ (true, π i)
      simp
  · intro c hc
    have hi : (Sum.inr ⟨0, by omega⟩ : PermEdge n) ∉ C.edges ∩ permRim n := by simp [permRim]
    exact h c _ hi fun e he _ ↦ hc ⟨e, he⟩
  · intro e c hc
    exact h c e.1 e.2 (fun f hf hne ↦ hc ⟨f, hf⟩ fun hh ↦ hne (congrArg Subtype.val hh)) _ _

/-- The symmetric difference of the rims and a circuit `C` consists of retained edges and has even
degrees, so a two-colouring with at most one broken retained edge is constant along all its
edges. -/
theorem unbroken (C : (permGraph π).OrdinaryCircuit) {c : Bool × Fin n → Bool} {e₀ : PermEdge n}
    (hc : ∀ e ∉ C.edges ∩ permRim n, e ≠ e₀ →
        c ((permGraph π).endAt e 0) = c ((permGraph π).endAt e 1))
    {e : PermEdge n} (he : (e ∈ permRim n ∧ e ∉ C.edges) ∨ (e ∈ C.edges ∧ e ∉ permRim n)) :
    c ((permGraph π).endAt e 0) = c ((permGraph π).endAt e 1) := by
  have hH := even_symmDiff (rim_even π) C.even
  have hmem : ∀ f, f ∈ (permRim n \ C.edges) ∪ (C.edges \ permRim n) →
      f ∉ C.edges ∩ permRim n := by
    intro f hf
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hf ⊢
    tauto
  have he' : e ∈ (permRim n \ C.edges) ∪ (C.edges \ permRim n) := by
    simpa only [Finset.mem_union, Finset.mem_sdiff] using he
  by_cases h0 : e = e₀
  · exact Weighted.even_no_single hH he' c fun f hf hne ↦ hc f (hmem f hf) (h0 ▸ hne)
  · exact hc e (hmem e he') h0

end Long
end RemovableCircuits
end GraphPuzzles
