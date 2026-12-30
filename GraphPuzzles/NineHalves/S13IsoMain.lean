module

public import GraphPuzzles.NineHalves.S13IsoBasic
public import GraphPuzzles.SignedPermutationSnarks.CycMain
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-! # Transfer between frames, displays and the permutation model -/

namespace GraphPuzzles
namespace NineHalves
namespace S13Iso

open LoopMultigraph SixFlow RemovableCircuits RemovableCircuits.Path Frank FiveFlowOddness

universe u v u' v'

theorem fcIsoStatement : FcIsoStatement.{u, v, u', v'} := by
  intro V E _ _ _ _ V' E' _ _ _ _ G H f
  refine ⟨?_, ?_, ?_, FrankPermutation.FBridge.colourIsoStatement V E V' E' G H f, ?_⟩
  · rintro a c ⟨s, hs, hb⟩
    refine ⟨fun v ↦ s (f.vertexEquiv.symm v), fun v ↦ hs _, fun X ↦ ?_⟩
    have h := hb (pull f X)
    rw [cutCard_pull] at h
    simpa [pull, Finset.sum_map] using h
  · rintro r ⟨φ, hφ, hv⟩
    refine ⟨mapFlow f φ, isFlow_mapFlow f hφ, fun e' ↦ ?_⟩
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    rcases mapFlow_cases f φ e with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    · exact hv e
    · rw [abs_neg]
      exact hv e
  · intro d h X hX
    rw [← cutCard_pull f X]
    refine h _ ⟨hasCycle_pull f hX.1, ?_⟩
    rw [← pull_compl]
    exact hasCycle_pull f hX.2
  · rintro ⟨g⟩
    exact ⟨Bridge.isoTrans f.symm g⟩

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

theorem rot_ne (hn : 3 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [rot_val] at this
  split_ifs at this <;> omega

theorem rot_rot_ne (hn : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [rot_val, rot_val] at this
  have := i.isLt
  split_ifs at * <;> omega

theorem isSimple_perm (hn : 3 ≤ n) : (permGraph π).IsSimple := by
  constructor
  · rintro (⟨b, i⟩ | i) h
    · exact rot_ne hn i (congrArg Prod.snd h).symm
    · exact absurd (congrArg Prod.fst h) (by simp [permGraph])
  · rintro (⟨b, i⟩ | i) (⟨c, j⟩ | j) h
    · unfold LoopMultigraph.Joins at h
      simp only [permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, h1⟩, -, h2⟩
      · rfl
      · exact absurd (by rw [h2, h1]) (rot_rot_ne hn j)
    · unfold LoopMultigraph.Joins at h
      simp only [permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h
      rcases h with ⟨⟨h1, -⟩, h2, -⟩ | ⟨⟨h1, -⟩, h2, -⟩ <;> simp [← h1] at h2
    · unfold LoopMultigraph.Joins at h
      simp only [permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h
      rcases h with ⟨⟨h1, -⟩, h2, -⟩ | ⟨⟨h1, -⟩, h2, -⟩ <;> simp [h1] at h2
    · unfold LoopMultigraph.Joins at h
      simp only [permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq] at h
      rcases h with ⟨⟨-, rfl⟩, -⟩ | ⟨⟨h1, -⟩, -⟩
      · rfl
      · simp at h1

/-- The rim `b` is a circuit: it consists of all edges of the rim. -/
theorem exists_rimCircuit (π : Equiv.Perm (Fin n)) (hn : 0 < n) (b : Bool) :
    ∃ C : (permGraph π).OrdinaryCircuit,
      ∀ e, e ∈ C.edges ↔ ∃ j, e = Sum.inl (b, j) := by
  obtain ⟨C, hC⟩ := SignedPermutationSnarks.Cyc.rim_circuit (π := π) hn b
  have hspoke : ∀ j, (Sum.inr j : PermEdge n) ∉ C.edges := by
    intro j hj
    have h0 := hC _ hj 0
    have h1 := hC _ hj 1
    simp only [permGraph, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [← h0] at h1
    exact absurd h1 (by simp)
  have hside : ∀ c j, (Sum.inl (c, j) : PermEdge n) ∈ C.edges → c = b := fun c j hj ↦ hC _ hj 0
  have hstep : ∀ j, ((Sum.inl (b, finRotate n j) : PermEdge n) ∈ C.edges) =
      ((Sum.inl (b, j) : PermEdge n) ∈ C.edges) := by
    intro j
    have h2 := C.twoRegular (b, finRotate n j)
    rw [mem_support_perm, degreeIn_perm, Equiv.symm_apply_apply] at h2
    simp only [hspoke, ↓reduceIte] at h2
    generalize finRotate n j = k at h2 ⊢
    refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hno
      simp [h, hno] at h2
    · by_contra hno
      simp [h, hno] at h2
  obtain ⟨e, he⟩ := C.nonempty
  refine ⟨C, fun e' ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · rcases e' with ⟨c, j⟩ | j
    · obtain rfl := hside c j h
      exact ⟨j, rfl⟩
    · exact absurd h (hspoke j)
  · rintro ⟨j, rfl⟩
    rcases e with ⟨c, i⟩ | i
    · obtain rfl := hside c i he
      exact (rot_const (fun j ↦ (Sum.inl (c, j) : PermEdge n) ∈ C.edges) hstep i j).mp he
    · exact absurd he (hspoke i)

theorem mem_support_rim {C : (permGraph π).OrdinaryCircuit} {b : Bool}
    (hC : ∀ e, e ∈ C.edges ↔ ∃ j, e = Sum.inl (b, j)) (v : Bool × Fin n) :
    v ∈ (permGraph π).edgeSupport C.edges ↔ v.1 = b := by
  obtain ⟨c, i⟩ := v
  rw [mem_support_perm]
  simp [hC]

theorem nonempty_display (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    Nonempty (Display (permGraph π)) := by
  obtain ⟨A, hA⟩ := exists_rimCircuit π hn false
  obtain ⟨B, hB⟩ := exists_rimCircuit π hn true
  have ind : ∀ {C : (permGraph π).OrdinaryCircuit} {b : Bool},
      (∀ e, e ∈ C.edges ↔ ∃ j, e = Sum.inl (b, j)) →
      ∀ e, (∀ i, (permGraph π).endAt e i ∈ (permGraph π).edgeSupport C.edges) → e ∈ C.edges := by
    intro C b hC e h
    have h0 := (mem_support_rim hC _).mp (h 0)
    have h1 := (mem_support_rim hC _).mp (h 1)
    rcases e with ⟨c, j⟩ | j
    · exact (hC _).mpr ⟨j, by rw [← h0]; rfl⟩
    · rw [← h0] at h1
      exact absurd h1 (by simp [permGraph])
  exact ⟨{
    A := A
    B := B
    disjoint := fun v h ↦ by
      rw [mem_support_rim hA] at h
      rw [mem_support_rim hB, h]
      simp
    cover := fun v ↦ by
      rw [mem_support_rim hA, mem_support_rim hB]
      cases v.1 <;> simp
    inducedA := ind hA
    inducedB := ind hB }⟩

theorem fcModelStatement : FcModelStatement := fun _ π hn ↦
  ⟨isSimple_perm hn, degree_perm, nonempty_display π (by omega)⟩

/-- The label of a position: the positions of the first rim are the labels. -/
def label (π : Equiv.Perm (Fin n)) (b : Bool) : Equiv.Perm (Fin n) :=
  if b then π.symm else Equiv.refl _

/-- The model display is the graph of the frame `Frame.ofPerm π`: the vertex at the position `i`
of the rim `b` goes to the vertex over its label. -/
def frameIso [NeZero n] (π : Equiv.Perm (Fin n)) :
    EndpointIso (permGraph π) (Frame.ofPerm π).graph where
  vertexEquiv := Equiv.prodShear (Equiv.refl Bool) (label π)
  edgeEquiv := Equiv.sumCongr (Equiv.prodShear (Equiv.refl Bool) (label π)) (Equiv.refl _)
  endEquiv _ := Equiv.refl _
  map_endAt e i := by
    rcases e with ⟨b, j⟩ | j <;> fin_cases i
    · rfl
    · cases b <;>
        simp [permGraph, Frame.graph, Frame.succ, Frame.ofPerm, label]
    · rfl
    · simp [permGraph, Frame.graph, label]

theorem fcFrameStatement : FcFrameStatement := fun _ _ π ↦ ⟨frameIso π⟩

end S13Iso
end NineHalves
end GraphPuzzles
