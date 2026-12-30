module

public import GraphPuzzles.NineHalves.S2DistBasic
public import GraphPuzzles.FrankNonStrong.PreCensus
public import GraphPuzzles.RemovableCircuits.PathCover
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: renumbering and the model graph, single facts

* Along an isomorphism `f`: cuts, cycles, cyclic cuts, balanced signings, displays (`mapDisplay`).
* `relabelIso F ρ : EndpointIso (F.relabel ρ).graph F.graph`, and the behaviour of `succ`, `pred`,
  `fwd`, `dist`, `Adj`, `IsInterval`, `exits`, `bdry`, `exitCount`, `IsCounter` under `relabel`.
* `rotation F z`: the numbering of the labels in the forward order of the rim `A` from `z`.
* `permIso F : EndpointIso F.graph (permGraph F.perm)`, the model graph of a frame.
* `rimCircuit`, `permDisplay`, `display F`: the rims as circuits; `graph_isSimple`, `degree_graph`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S2Num

open LoopMultigraph SixFlow FiveFlowOddness RemovableCircuits
open FrankNonStrong.Pre (pull pull_compl)

set_option linter.unusedSectionVars false

/-! ### Along an isomorphism -/

section Iso

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

theorem pull_map (f : EndpointIso G H) (X : Finset V) :
    pull f (X.map f.vertexEquiv.toEmbedding) = X := by
  ext v
  simp [pull]

theorem map_compl (f : EndpointIso G H) (X : Finset V) :
    (X.map f.vertexEquiv.toEmbedding)ᶜ = Xᶜ.map f.vertexEquiv.toEmbedding := by
  ext v
  simp [Finset.mem_map_equiv]

theorem hasCycle_map (f : EndpointIso G H) (X : Finset V) :
    HasCycle H (X.map f.vertexEquiv.toEmbedding) ↔ HasCycle G X := by
  constructor
  · intro h
    have := FrankNonStrong.Pre.hasCycle_map f h
    rwa [pull_map] at this
  · intro h
    have := FrankNonStrong.Pre.hasCycle_map f.symm h
    convert this using 1
    ext v
    rw [Finset.mem_map_equiv, pull, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, And.right⟩

theorem isCyclicCut_map (f : EndpointIso G H) (X : Finset V) :
    IsCyclicCut H (X.map f.vertexEquiv.toEmbedding) ↔ IsCyclicCut G X := by
  unfold IsCyclicCut
  rw [map_compl, hasCycle_map, hasCycle_map]

theorem noCyclicCutBelow_of_iso (f : EndpointIso G H) {d : ℕ} (h : NoCyclicCutBelow G d) :
    NoCyclicCutBelow H d := by
  intro X hX
  rw [FrankNonStrong.Pre.cutCard_map f]
  refine h _ ⟨FrankNonStrong.Pre.hasCycle_map f hX.1, ?_⟩
  rw [← pull_compl]
  exact FrankNonStrong.Pre.hasCycle_map f hX.2

theorem hasBalancedSigning_of_iso (f : EndpointIso G H) {a c : ℤ}
    (h : HasBalancedSigning G a c) : HasBalancedSigning H a c := by
  obtain ⟨s, hs, hb⟩ := h
  refine ⟨fun v ↦ s (f.vertexEquiv.symm v), fun v ↦ hs _, fun X ↦ ?_⟩
  have h := hb (pull f X)
  rw [← FrankNonStrong.Pre.cutCard_map f] at h
  have hsum : ∑ v ∈ pull f X, s v = ∑ v ∈ X, s (f.vertexEquiv.symm v) :=
    Finset.sum_equiv f.vertexEquiv (fun v ↦ by simp [pull]) (fun v _ ↦ by simp)
  rwa [hsum] at h

/-- A display carried along an isomorphism. -/
def mapDisplay (f : EndpointIso G H) (D : Display G) : Display H where
  A := f.ordinaryCircuit D.A
  B := f.ordinaryCircuit D.B
  disjoint v' := by
    obtain ⟨v, rfl⟩ := f.vertexEquiv.surjective v'
    simpa only [EndpointIso.ordinaryCircuit, f.mem_edgeSupport_mapEdges] using D.disjoint v
  cover v' := by
    obtain ⟨v, rfl⟩ := f.vertexEquiv.surjective v'
    simpa only [EndpointIso.ordinaryCircuit, f.mem_edgeSupport_mapEdges] using D.cover v
  inducedA e' h := by
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    refine (f.mem_mapEdges _ _).2 (D.inducedA e fun i ↦ ?_)
    rw [← f.mem_edgeSupport_mapEdges, f.map_endAt]
    exact h _
  inducedB e' h := by
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    refine (f.mem_mapEdges _ _).2 (D.inducedB e fun i ↦ ?_)
    rw [← f.mem_edgeSupport_mapEdges, f.map_endAt]
    exact h _

end Iso

variable {n : ℕ}

/-! ### The rims of the model graph as circuits -/

section Model

variable (π : Equiv.Perm (Fin n))

/-- The rim `b` of the model graph as a circuit. -/
def rimCircuit (hn : 0 < n) (b : Bool) : (permGraph π).OrdinaryCircuit where
  edges := Finset.univ.image fun j : Fin n ↦ Sum.inl (b, j)
  nonempty := ⟨.inl (b, ⟨0, hn⟩), by simp⟩
  connected := by
    refine ⟨.inl (b, ⟨0, hn⟩), by simp, fun e he ↦ ?_⟩
    obtain ⟨⟨k, hk⟩, -, rfl⟩ := Finset.mem_image.1 he
    clear he
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine (ih (by omega)).tail ⟨by simp, by simp, 1, 0, ?_⟩
      have h : finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
        Fin.ext (by rw [Path.rot_val]; split_ifs with h <;> simp at h ⊢; omega)
      exact congrArg (Prod.mk b) h
  twoRegular := by
    rintro ⟨c, i⟩ h
    rw [Path.mem_support_perm] at h
    rw [Path.degreeIn_perm]
    simp at h
    simp [h]

@[simp] theorem mem_rimCircuit (hn : 0 < n) (b : Bool) (e : (Bool × Fin n) ⊕ Fin n) :
    e ∈ (rimCircuit π hn b).edges ↔ ∃ j, e = .inl (b, j) := by
  simp [rimCircuit, eq_comm]

theorem mem_support_rimCircuit (hn : 0 < n) (b : Bool) (v : Bool × Fin n) :
    v ∈ (permGraph π).edgeSupport (rimCircuit π hn b).edges ↔ v.1 = b := by
  obtain ⟨c, i⟩ := v
  rw [Path.mem_support_perm]
  simp

theorem rimCircuit_induced (hn : 0 < n) (b : Bool) (e : (Bool × Fin n) ⊕ Fin n)
    (h : ∀ i, (permGraph π).endAt e i ∈ (permGraph π).edgeSupport (rimCircuit π hn b).edges) :
    e ∈ (rimCircuit π hn b).edges := by
  simp only [mem_support_rimCircuit] at h
  have h0 := h 0
  have h1 := h 1
  rcases e with ⟨c, j⟩ | j
  · rw [mem_rimCircuit]
    exact ⟨j, by rw [← h0]; rfl⟩
  · rw [← h0] at h1
    exact absurd h1 (by simp [permGraph])

/-- The display of the model graph: its rims are the two rims. -/
def permDisplay (hn : 0 < n) : Display (permGraph π) where
  A := rimCircuit π hn false
  B := rimCircuit π hn true
  disjoint v h := by
    rw [mem_support_rimCircuit] at h ⊢
    simp [h]
  cover v := by
    rw [mem_support_rimCircuit, mem_support_rimCircuit]
    cases v.1 <;> simp
  inducedA := rimCircuit_induced π hn false
  inducedB := rimCircuit_induced π hn true

end Model

variable [NeZero n] (F : Frame n)

/-! ### The model graph of a frame -/

/-- The relative order of the rims: the position on `A` goes to the position on `B`. -/
abbrev perm : Equiv.Perm (Fin n) := (F.pos false).symm.trans (F.pos true)

/-- The graph of a frame is the model graph: labels go to positions. -/
def permIso : EndpointIso F.graph (permGraph (perm F)) where
  vertexEquiv := Equiv.prodShear (Equiv.refl Bool) F.pos
  edgeEquiv := Equiv.sumCongr (Equiv.prodShear (Equiv.refl Bool) F.pos) (F.pos false)
  endEquiv _ := Equiv.refl _
  map_endAt e i := by
    rcases e with ⟨c, u⟩ | u <;> fin_cases i
    · rfl
    · simp [permGraph, Frame.graph, S2Dist.pos_succ]
    · rfl
    · simp [permGraph, Frame.graph]

@[simp] theorem permIso_vertex (c : Bool) (u : Fin n) :
    (permIso F).vertexEquiv (c, u) = (c, F.pos c u) := rfl

@[simp] theorem permIso_vertex_symm (c : Bool) (i : Fin n) :
    (permIso F).vertexEquiv.symm (c, i) = (c, (F.pos c).symm i) := rfl

@[simp] theorem permIso_rim (c : Bool) (u : Fin n) :
    (permIso F).edgeEquiv (.inl (c, u)) = .inl (c, F.pos c u) := rfl

@[simp] theorem permIso_spoke (u : Fin n) :
    (permIso F).edgeEquiv (.inr u) = .inr (F.pos false u) := rfl

@[simp] theorem permIso_end (e : Frame.Edge n) : (permIso F).endEquiv e = Equiv.refl _ := rfl

/-- The graph of a frame is cubic. -/
theorem degree_graph (v : Frame.Vertex n) : F.graph.degree v = 3 := by
  rw [← FrankNonStrong.Pre.degree_map (permIso F) v]
  exact Path.degree_perm _

/-- The graph of a frame with at least three labels is simple. -/
theorem graph_isSimple (hn : 3 ≤ n) : F.graph.IsSimple := by
  constructor
  · rintro (⟨c, u⟩ | u) h
    · exact S2Dist.succ_ne F c (by omega) u (congrArg Prod.snd h).symm
    · exact absurd (congrArg Prod.fst h) (by simp [Frame.graph])
  · rintro (⟨c, u⟩ | u) (⟨d, w⟩ | w) h
    all_goals
      unfold LoopMultigraph.Joins at h
      simp only [Frame.graph, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h
    · rcases h with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, h1⟩, -, h2⟩
      · rfl
      · refine absurd ?_ (S2Dist.succ_ne_pred F d hn w)
        exact h2.trans ((S2Dist.succ_eq_iff F d).1 h1.symm)
    · rcases h with ⟨⟨h1, -⟩, h2, -⟩ | ⟨⟨h1, -⟩, h2, -⟩ <;> simp [← h1] at h2
    · rcases h with ⟨⟨h1, -⟩, h2, -⟩ | ⟨⟨h1, -⟩, h2, -⟩ <;> simp [h1] at h2
    · rcases h with ⟨⟨-, rfl⟩, -⟩ | ⟨⟨h1, -⟩, -⟩
      · rfl
      · simp at h1

/-- The display of the graph of a frame. -/
def display : Display F.graph := mapDisplay (permIso F).symm (permDisplay (perm F) (NeZero.pos n))

/-! ### Renaming the labels -/

variable (ρ : Equiv.Perm (Fin n))

@[simp] theorem relabel_pos (c : Bool) (u : Fin n) : (F.relabel ρ).pos c u = F.pos c (ρ u) := rfl

@[simp] theorem relabel_pos_symm (c : Bool) (i : Fin n) :
    ((F.relabel ρ).pos c).symm i = ρ.symm ((F.pos c).symm i) := rfl

@[simp] theorem relV_apply (c : Bool) (u : Fin n) : Frame.relV ρ (c, u) = (c, ρ u) := rfl

theorem relabel_succ (c : Bool) (u : Fin n) : ρ ((F.relabel ρ).succ c u) = F.succ c (ρ u) := by
  simp [Frame.succ]

/-- Renaming the labels gives an isomorphic graph. -/
def relabelIso : EndpointIso (F.relabel ρ).graph F.graph where
  vertexEquiv := Frame.relV ρ
  edgeEquiv := Equiv.sumCongr (Frame.relV ρ) ρ
  endEquiv _ := Equiv.refl _
  map_endAt e i := by
    rcases e with ⟨c, u⟩ | u <;> fin_cases i
    · rfl
    · simp [Frame.graph, relabel_succ]
    · rfl
    · rfl

@[simp] theorem relabelIso_vertexEquiv : (relabelIso F ρ).vertexEquiv = Frame.relV ρ := rfl

@[simp] theorem relabelIso_rim (c : Bool) (u : Fin n) :
    (relabelIso F ρ).edgeEquiv (.inl (c, u)) = .inl (c, ρ u) := rfl

@[simp] theorem relabelIso_spoke (u : Fin n) :
    (relabelIso F ρ).edgeEquiv (.inr u) = .inr (ρ u) := rfl

@[simp] theorem relabelIso_end (e : Frame.Edge n) :
    (relabelIso F ρ).endEquiv e = Equiv.refl _ := rfl

theorem relabel_isCounter : (F.relabel ρ).IsCounter ↔ F.IsCounter :=
  ⟨fun h ↦ ⟨h.odd, h.seven, noCyclicCutBelow_of_iso (relabelIso F ρ) h.cyc,
    fun hb ↦ h.none (hasBalancedSigning_of_iso (relabelIso F ρ).symm hb)⟩,
  fun h ↦ ⟨h.odd, h.seven, noCyclicCutBelow_of_iso (relabelIso F ρ).symm h.cyc,
    fun hb ↦ h.none (hasBalancedSigning_of_iso (relabelIso F ρ) hb)⟩⟩

/-! ### Numbered frames -/

/-- The numbering of the labels in the forward order of the rim `A`, beginning with `z`. -/
def rotation (z : Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.addLeft (F.pos false z)).trans (F.pos false).symm

theorem rotation_apply (z i : Fin n) :
    rotation F z i = (F.pos false).symm (F.pos false z + i) := rfl

@[simp] theorem rotation_zero (z : Fin n) : rotation F z 0 = z := by
  simp [rotation_apply]

theorem rotation_isNumbered (z : Fin n) : (F.relabel (rotation F z)).IsNumbered := by
  intro i
  apply (rotation F z).injective
  rw [relabel_succ]
  simp [rotation_apply, Frame.succ, add_assoc]

variable {F}

/-- In a numbered frame the positions on `A` are the labels up to a rotation. -/
theorem numbered_pos (h : F.IsNumbered) (i : Fin n) : F.pos false i = F.pos false 0 + i := by
  have key : ∀ k : ℕ, F.pos false (Fin.ofNat n k) = F.pos false 0 + Fin.ofNat n k := by
    intro k
    induction k with
    | zero => rw [S2Dist.ofNat_zero, add_zero]
    | succ k ih =>
      rw [S2Dist.ofNat_add, S2Dist.ofNat_one, ← add_assoc, ← ih, ← S2Dist.pos_succ, h]
  simpa only [S2Dist.ofNat_val] using key i.val

theorem numbered_dist (h : F.IsNumbered) (i j : Fin n) : F.dist false i j = (j - i).val := by
  rw [Frame.dist, numbered_pos h i, numbered_pos h j, add_sub_add_left_eq_sub]

end S2Num
end NineHalves
end GraphPuzzles
