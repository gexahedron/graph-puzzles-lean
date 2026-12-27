module

public import GraphPuzzles.RemovableCircuits.InsertRim
public import GraphPuzzles.RemovableCircuits.WeightedBasic
public import GraphPuzzles.RemovableCircuits.BridgeMain

@[expose] public section

/-!
# Even edge sets of the model display given by vertex predicates

`eset A` consists of the rim edges of colour `c` whose ends satisfy `A c` and of the spokes, other
than `s`, at which exactly one of the two colours is taken.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Insert

open LoopMultigraph
open scoped BigOperators

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n)

/-- An end of the rim edge `inl x` that is not a root. -/
def nr (x : Bool × Fin n) : Bool × Fin n := if IsRoot π s x then nxt x else x

open Classical in
/-- The edge set of a vertex predicate. -/
noncomputable def eset (A : Bool → Bool × Fin n → Prop) : Finset (PermEdge n) :=
  Finset.univ.filter fun e ↦ Sum.elim (fun x ↦ A (phase π s x) (nr π s x))
    (fun j ↦ j ≠ s ∧ ¬ (A false (false, j) ↔ A true (false, j))) e

variable {π s} {A : Bool → Bool × Fin n → Prop}

theorem mem_eset_rim (x : Bool × Fin n) :
    Sum.inl x ∈ eset π s A ↔ A (phase π s x) (nr π s x) := by simp [eset]

theorem mem_eset_spoke (j : Fin n) :
    Sum.inr j ∈ eset π s A ↔ j ≠ s ∧ ¬ (A false (false, j) ↔ A true (false, j)) := by
  simp [eset]

/-- The rim edge of colour `c` at a vertex belongs to the set when the vertex satisfies `A c`. -/
theorem re_mem (hA : ∀ c z, ¬ IsRoot π s z → (A c (rimS π s c z) ↔ A c z)) (c : Bool)
    {z : Bool × Fin n} (hz : ¬ IsRoot π s z) :
    Sum.inl (re π s c z) ∈ eset π s A ↔ A c z := by
  rw [mem_eset_rim, phase_re π s c hz]
  unfold re nr
  split
  · rfl
  · rename_i h
    split
    · rw [nxt_prv]
    · rename_i hr
      rw [← hA c z hz, rimS_neg π s h, ite_eq_right hr]

theorem sum_inc (F : Finset (PermEdge n)) (v : Bool × Fin n) :
    ∑ e ∈ F, (permGraph π).edgeIncidence v e =
      (if Sum.inl v ∈ F then 1 else 0) + (if Sum.inl (prv v) ∈ F then 1 else 0) +
        (if Sum.inr (lab π v) ∈ F then (1 : F₂) else 0) := by
  have key : ∀ e : PermEdge n, (permGraph π).edgeIncidence v e =
      (if e = Sum.inl v then 1 else 0) + (if e = Sum.inl (prv v) then 1 else 0) +
      (if e = Sum.inr (lab π v) then 1 else 0) := by
    obtain ⟨b, i⟩ := v
    rintro (⟨b', j⟩ | j)
    · change (if (b', j) = (b, i) then (1 : F₂) else 0) +
        (if (b', finRotate n j) = (b, i) then 1 else 0) = _
      simp only [prv, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, ite_false, Equiv.eq_symm_apply,
        add_zero]
    · change (if (false, j) = (b, i) then (1 : F₂) else 0) +
        (if (true, π j) = (b, i) then 1 else 0) = _
      cases b <;> simp [lab, Equiv.eq_symm_apply]
  rw [Finset.sum_congr rfl fun e _ ↦ key e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq']

theorem even_eset (hodd : n % 2 = 1) (hn : 5 ≤ n)
    (hA : ∀ c z, ¬ IsRoot π s z → (A c (rimS π s c z) ↔ A c z))
    (hB : ∀ z, ¬ IsRoot π s z →
      ((A false (across π z) ↔ A true (across π z)) ↔ (A false z ↔ A true z))) :
    (permGraph π).IsEvenEdgeSet (eset π s A) := by
  intro v
  rw [sum_inc]
  by_cases hv : IsRoot π s v
  · have h1 : lab π v = s := (isRoot_iff π s v).1 hv
    have h2 : Sum.inr (lab π v) ∉ eset π s A := by simp [mem_eset_spoke, h1]
    have h3 := prv_root π s hn hv
    have h4 : phase π s (prv v) = false := phase_of_nxt_root π s hodd (by rwa [nxt_prv])
    have h5 : Sum.inl v ∈ eset π s A ↔ Sum.inl (prv v) ∈ eset π s A := by
      rw [mem_eset_rim, mem_eset_rim, h4, phase_root π s hv, nr, nr, ite_eq_left hv,
        ite_eq_right h3, ← hA false _ h3, rimS_pos π s h4, nxt_prv, ite_eq_left hv]
    by_cases h : Sum.inl v ∈ eset π s A
    · have h' := h5.1 h
      rw [ite_eq_left h, ite_eq_left h', ite_eq_right h2]; decide
    · have h' := fun h0 ↦ h (h5.2 h0)
      rw [ite_eq_right h, ite_eq_right h', ite_eq_right h2]; decide
  · have h1 : lab π v ≠ s := fun h ↦ hv ((isRoot_iff π s v).2 h)
    have h2 : Sum.inr (lab π v) ∈ eset π s A ↔ ¬ (A false v ↔ A true v) := by
      rw [mem_eset_spoke]
      simp only [ne_eq, h1, not_false_eq_true, true_and]
      rcases v with ⟨b, j⟩
      cases b
      · rfl
      · exact not_congr (hB _ hv)
    have h3 := re_mem hA false hv
    have h4 := re_mem hA true hv
    unfold re at h3 h4
    have h5 : Sum.inr (lab π v) ∈ eset π s A ↔
        ¬ (Sum.inl v ∈ eset π s A ↔ Sum.inl (prv v) ∈ eset π s A) := by
      cases hp : phase π s v
      · rw [hp] at h3 h4
        rw [ite_eq_left rfl] at h3
        rw [ite_eq_right (by decide)] at h4
        rw [h2, h3, h4]
      · rw [hp] at h3 h4
        rw [ite_eq_right (by decide)] at h3
        rw [ite_eq_left rfl] at h4
        rw [h2, h3, h4, iff_comm (a := A false v)]
    by_cases a : Sum.inl v ∈ eset π s A <;> by_cases b : Sum.inl (prv v) ∈ eset π s A
    · rw [ite_eq_left a, ite_eq_left b, ite_eq_right (by tauto)]; decide
    · rw [ite_eq_left a, ite_eq_right b, ite_eq_left (by tauto)]; decide
    · rw [ite_eq_right a, ite_eq_left b, ite_eq_left (by tauto)]; decide
    · rw [ite_eq_right a, ite_eq_right b, ite_eq_right (by tauto)]; decide

/-! ## The residual -/

/-- The number of an edge end among the three at its vertex. -/
def code (h : PermEdge n × Fin 2) : Fin 3 :=
  Sum.elim (fun _ ↦ Fin.castSucc h.2) (fun _ ↦ 2) h.1

theorem code_inj (e1 e2 : PermEdge n) (i1 i2 : Fin 2) (h : code (e1, i1) = code (e2, i2))
    (hv : (permGraph π).endAt e1 i1 = (permGraph π).endAt e2 i2) : e1 = e2 ∧ i1 = i2 := by
  rcases e1 with ⟨b1, x1⟩ | x1 <;> rcases e2 with ⟨b2, x2⟩ | x2 <;> fin_cases i1 <;>
    fin_cases i2 <;> simp_all [permGraph, code, Fin.ext_iff]

/-- An even set of edges containing an edge gives a removable circuit if every colouring constant
along all but one of the edges that are spokes or do not belong to the set is constant. -/
theorem removable_of_even (hn : 5 ≤ n) {F : Finset (PermEdge n)}
    (hF : (permGraph π).IsEvenEdgeSet F) (hne : F.Nonempty)
    (h : ∀ (f : Bool × Fin n → Bool) (e₀ : PermEdge n),
      (∀ x, Sum.inl x ≠ e₀ → Sum.inl x ∉ F → f x = f (nxt x)) →
      (∀ j, Sum.inr j ≠ e₀ → f (false, j) = f (true, π j)) → ∀ x y, f x = f y) :
    PermRemovable π := by
  obtain ⟨L, hL⟩ := (permGraph π).decompose_even_edge_set_ordinary F hF
  obtain ⟨e, he⟩ := hne
  obtain ⟨C, hC⟩ : ∃ C, C ∈ L.filter fun C ↦ e ∈ C.edges :=
    List.exists_mem_of_length_pos (by rw [hL e, ite_eq_left he]; exact Nat.one_pos)
  have hCL := (List.mem_filter.1 hC).1
  have hCF : ∀ e' ∈ C.edges, e' ∈ F := by
    intro e' he'
    by_contra hf
    have h1 := hL e'
    rw [ite_eq_right hf, List.length_eq_zero_iff] at h1
    have : C ∈ L.filter fun C ↦ e' ∈ C.edges := List.mem_filter.2 ⟨hCL, by simpa using he'⟩
    rw [h1] at this
    exact absurd this (by simp)
  have key : ∀ (f : Bool × Fin n → Bool) (e₀ : PermEdge n),
      (∀ e' : {e' // e' ∉ C.edges ∩ permRim n}, e'.1 ≠ e₀ →
        f ((deleteEdges (permGraph π) (C.edges ∩ permRim n)).endAt e' 0) =
          f ((deleteEdges (permGraph π) (C.edges ∩ permRim n)).endAt e' 1)) →
      ∀ x y, f x = f y := by
    intro f e₀ hf
    refine h f e₀ (fun x hx hxF ↦ ?_) fun j hj ↦ ?_
    · exact hf ⟨Sum.inl x, fun h ↦ hxF (hCF _ (Finset.mem_inter.1 h).1)⟩ hx
    · exact hf ⟨Sum.inr j, fun h ↦ by simpa [permRim] using (Finset.mem_inter.1 h).2⟩ hj
  refine ⟨C, (Bridge.isTwoConnected_iff _ ?_ (fun v ↦ ?_) ?_ ?_).2 ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  · unfold LoopMultigraph.degree
    rw [← Fintype.card_fin 3]
    refine Fintype.card_le_of_injective (fun h ↦ code (h.1.1.1, h.1.2)) ?_
    rintro ⟨⟨⟨e1, p1⟩, i1⟩, h1⟩ ⟨⟨⟨e2, p2⟩, i2⟩, h2⟩ h12
    obtain ⟨rfl, rfl⟩ := code_inj e1 e2 i1 i2 h12 (h1.trans h2.symm)
    rfl
  · rintro ⟨x | j, _⟩
    · exact fun h ↦ nxt_ne hn x h.symm
    · exact fun h ↦ absurd (congrArg Prod.fst h) (by simp [deleteEdges, permGraph])
  · intro f hf x y
    exact key f (Sum.inr ⟨0, by omega⟩) (fun e' _ ↦ hf e') x y
  · intro e' f hf
    exact key f e'.1 (fun e'' h'' ↦ hf e'' fun h ↦ h'' (congrArg _ h)) _ _

end Insert
end RemovableCircuits
end GraphPuzzles
