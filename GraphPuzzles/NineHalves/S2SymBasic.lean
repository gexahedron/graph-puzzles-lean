module

public import GraphPuzzles.NineHalves.S2DistBasic
public import GraphPuzzles.FrankNonStrong.PreCensus
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Frames: reversing a rim and exchanging the names of the rims

`reverseIso F c : EndpointIso (F.reverse c).graph F.graph` is the identity on the vertices and
sends the rim edge from `u` to its new successor to the old edge from the old predecessor of `u`.
`swapIso F : EndpointIso F.graph F.swap.graph` is `Frame.swapV n` on the vertices. The single
invariance lemmas `…_reverse` and `…_swap` follow.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S2Sym

open LoopMultigraph SixFlow FiveFlowOddness
open FrankNonStrong.Pre (pull)

/-! ### Transfer along an isomorphism -/

section Iso

set_option linter.unusedSectionVars false

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

theorem pull_map (f : EndpointIso G H) (X : Finset V) :
    pull f (X.map f.vertexEquiv.toEmbedding) = X := by
  ext v
  simp [pull]

theorem map_pull (f : EndpointIso G H) (X : Finset V') :
    (pull f X).map f.vertexEquiv.toEmbedding = X := by
  ext v
  simp [pull, Finset.mem_map_equiv]

theorem hasCycle_pull (f : EndpointIso G H) (X : Finset V') :
    HasCycle G (pull f X) ↔ HasCycle H X := by
  refine ⟨fun h ↦ ?_, FrankNonStrong.Pre.hasCycle_map f⟩
  have h1 := FrankNonStrong.Pre.hasCycle_map f.symm h
  have h2 : pull f.symm (pull f X) = X := by
    ext v
    simp [pull, EndpointIso.symm]
  rwa [h2] at h1

theorem isCyclicCut_pull (f : EndpointIso G H) (X : Finset V') :
    IsCyclicCut G (pull f X) ↔ IsCyclicCut H X := by
  unfold IsCyclicCut
  rw [← FrankNonStrong.Pre.pull_compl, hasCycle_pull, hasCycle_pull]

theorem noCyclicCutBelow_iff (f : EndpointIso G H) (d : ℕ) :
    NoCyclicCutBelow G d ↔ NoCyclicCutBelow H d := by
  constructor
  · intro h X hX
    rw [FrankNonStrong.Pre.cutCard_map f]
    exact h _ ((isCyclicCut_pull f X).2 hX)
  · intro h X hX
    rw [← pull_map f X] at hX ⊢
    rw [← FrankNonStrong.Pre.cutCard_map f]
    exact h _ ((isCyclicCut_pull f _).1 hX)

/-- A signing of `H` is balanced if and only if the corresponding signing of `G` is. -/
theorem isBalanced_comp (f : EndpointIso G H) (a c : ℤ) (s : V' → ℤ) :
    IsBalanced G a c (s ∘ f.vertexEquiv) ↔ IsBalanced H a c s := by
  have key : ∀ X : Finset V, ∑ v ∈ X, (s ∘ f.vertexEquiv) v =
      ∑ v ∈ X.map f.vertexEquiv.toEmbedding, s v := fun X ↦ by
    rw [Finset.sum_map]
    rfl
  constructor
  · intro h X
    have := h (pull f X)
    rwa [key, map_pull, ← FrankNonStrong.Pre.cutCard_map f] at this
  · intro h X
    have := h (X.map f.vertexEquiv.toEmbedding)
    rwa [← key, FrankNonStrong.Pre.cutCard_map f, pull_map] at this

theorem hasBalancedSigning_iff (f : EndpointIso G H) (a c : ℤ) :
    HasBalancedSigning G a c ↔ HasBalancedSigning H a c := by
  constructor
  · rintro ⟨s, hs, hb⟩
    refine ⟨s ∘ f.vertexEquiv.symm, fun v ↦ hs _, (isBalanced_comp f a c _).1 ?_⟩
    have h : (s ∘ f.vertexEquiv.symm) ∘ f.vertexEquiv = s := by
      funext v
      simp
    rwa [h]
  · rintro ⟨s, hs, hb⟩
    exact ⟨s ∘ f.vertexEquiv, fun v ↦ hs _, (isBalanced_comp f a c s).2 hb⟩

end Iso

variable {n : ℕ} [NeZero n] (F : Frame n)

theorem isCounter_of_iso {F F' : Frame n} (f : EndpointIso F.graph F'.graph) :
    F.IsCounter ↔ F'.IsCounter :=
  ⟨fun h ↦ ⟨h.odd, h.seven, (noCyclicCutBelow_iff f 5).1 h.cyc,
    fun k ↦ h.none ((hasBalancedSigning_iff f 9 5).2 k)⟩,
   fun h ↦ ⟨h.odd, h.seven, (noCyclicCutBelow_iff f 5).2 h.cyc,
    fun k ↦ h.none ((hasBalancedSigning_iff f 9 5).1 k)⟩⟩

/-! ### Reversing a rim: successors and distances -/

omit [NeZero n] in
theorem reverse_pos (c : Bool) (u : Fin n) : (F.reverse c).pos c u = -F.pos c u := by
  simp [Frame.reverse]

omit [NeZero n] in
theorem reverse_pos_of_ne {c d : Bool} (h : d ≠ c) : (F.reverse c).pos d = F.pos d := by
  simp [Frame.reverse, h]

theorem reverse_succ (c : Bool) (u : Fin n) : (F.reverse c).succ c u = F.pred c u :=
  ((F.reverse c).pos c).injective (by
    rw [S2Dist.pos_succ, reverse_pos, reverse_pos, S2Dist.pos_pred]
    abel)

theorem reverse_pred (c : Bool) (u : Fin n) : (F.reverse c).pred c u = F.succ c u :=
  ((F.reverse c).pos c).injective (by
    rw [S2Dist.pos_pred, reverse_pos, reverse_pos, S2Dist.pos_succ]
    abel)

theorem reverse_succ_of_ne {c d : Bool} (h : d ≠ c) (u : Fin n) :
    (F.reverse c).succ d u = F.succ d u := by
  rw [Frame.succ, reverse_pos_of_ne F h, Frame.succ]

theorem reverse_pred_of_ne {c d : Bool} (h : d ≠ c) (u : Fin n) :
    (F.reverse c).pred d u = F.pred d u := by
  rw [Frame.pred, reverse_pos_of_ne F h, Frame.pred]

theorem reverse_dist (c : Bool) (u v : Fin n) : (F.reverse c).dist c u v = F.dist c v u := by
  rw [Frame.dist, reverse_pos, reverse_pos, neg_sub_neg, Frame.dist]

omit [NeZero n] in
theorem reverse_dist_of_ne {c d : Bool} (h : d ≠ c) (u v : Fin n) :
    (F.reverse c).dist d u v = F.dist d u v := by
  rw [Frame.dist, reverse_pos_of_ne F h, Frame.dist]

theorem reverse_adj (c d : Bool) (u v : Fin n) : (F.reverse c).Adj d u v ↔ F.Adj d u v := by
  unfold Frame.Adj
  by_cases h : d = c
  · subst h
    rw [reverse_succ, reverse_succ, S2Dist.succ_eq_iff, S2Dist.succ_eq_iff, or_comm,
      eq_comm (a := u), eq_comm (a := v)]
  · rw [reverse_succ_of_ne F h, reverse_succ_of_ne F h]

/-! ### Reversing a rim: the isomorphism -/

/-- The edge of the rim `d` that starts at `u` in `F.reverse c` starts at `revL F c d u` in `F`. -/
def revL (c d : Bool) : Equiv.Perm (Fin n) :=
  if d = c then ⟨F.pred d, F.succ d, S2Dist.succ_pred F d, S2Dist.pred_succ F d⟩
  else Equiv.refl _

theorem revL_self (c : Bool) (u : Fin n) : revL F c c u = F.pred c u := by
  simp [revL]

theorem revL_of_ne {c d : Bool} (h : d ≠ c) (u : Fin n) : revL F c d u = u := by
  simp [revL, h]

/-- The rim edges of `F.reverse c` as rim edges of `F`. -/
def revE (c : Bool) : Bool × Fin n ≃ Bool × Fin n :=
  ⟨fun e ↦ (e.1, revL F c e.1 e.2), fun e ↦ (e.1, (revL F c e.1).symm e.2),
    fun e ↦ by simp, fun e ↦ by simp⟩

/-- The graph of a frame does not change if a rim is reversed. -/
def reverseIso (c : Bool) : EndpointIso (F.reverse c).graph F.graph where
  vertexEquiv := Equiv.refl _
  edgeEquiv := (revE F c).sumCongr (Equiv.refl _)
  endEquiv e := match e with
    | .inl (d, _) => if d = c then Equiv.swap 0 1 else Equiv.refl _
    | .inr _ => Equiv.refl _
  map_endAt e i := by
    rcases e with ⟨d, u⟩ | u
    · by_cases h : d = c
      · subst h
        fin_cases i <;>
          simp [Frame.graph, revE, revL_self, reverse_succ, S2Dist.succ_pred]
      · fin_cases i <;>
          simp [Frame.graph, revE, h, revL_of_ne, reverse_succ_of_ne]
    · rfl

theorem pull_reverseIso (c : Bool) (X : Finset (Frame.Vertex n)) :
    pull (reverseIso F c) X = X := by
  ext v
  rw [pull, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-! ### Reversing a rim: cuts of vertex sets -/

theorem cutCard_reverse (c : Bool) (X : Finset (Frame.Vertex n)) :
    cutCard (F.reverse c).graph X = cutCard F.graph X := by
  rw [FrankNonStrong.Pre.cutCard_map (reverseIso F c), pull_reverseIso]

theorem isCyclicCut_reverse (c : Bool) (X : Finset (Frame.Vertex n)) :
    IsCyclicCut (F.reverse c).graph X ↔ IsCyclicCut F.graph X := by
  rw [← isCyclicCut_pull (reverseIso F c), pull_reverseIso]

theorem isCounter_reverse (c : Bool) : (F.reverse c).IsCounter ↔ F.IsCounter :=
  isCounter_of_iso (reverseIso F c)

/-! ### Exchanging the names of the rims -/

omit [NeZero n] in
theorem swap_swap : F.swap.swap = F :=
  congrArg Frame.mk (funext fun c ↦ by simp [Frame.swap])

theorem swap_succ (c : Bool) (u : Fin n) : F.swap.succ c u = F.succ (!c) u := rfl

omit [NeZero n] in
theorem swapV_apply (c : Bool) (u : Fin n) : Frame.swapV n (c, u) = (!c, u) := rfl

omit [NeZero n] in
theorem mem_map_swapV (X : Finset (Frame.Vertex n)) (c : Bool) (u : Fin n) :
    (c, u) ∈ X.map (Frame.swapV n).toEmbedding ↔ (!c, u) ∈ X := by
  rw [Finset.mem_map_equiv]
  rfl

/-- Exchanging the names of the rims gives an isomorphic graph. -/
def swapIso : EndpointIso F.graph F.swap.graph where
  vertexEquiv := Frame.swapV n
  edgeEquiv := (Frame.swapV n).sumCongr (Equiv.refl _)
  endEquiv e := match e with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.swap 0 1
  map_endAt e i := by
    rcases e with ⟨d, u⟩ | u
    · fin_cases i <;> simp [Frame.graph, swapV_apply, swap_succ]
    · fin_cases i <;> simp [Frame.graph, swapV_apply]

theorem pull_swapIso (X : Finset (Frame.Vertex n)) :
    pull (swapIso F) (X.map (Frame.swapV n).toEmbedding) = X :=
  pull_map (swapIso F) X

theorem cutCard_swap (X : Finset (Frame.Vertex n)) :
    cutCard F.swap.graph (X.map (Frame.swapV n).toEmbedding) = cutCard F.graph X := by
  rw [FrankNonStrong.Pre.cutCard_map (swapIso F), pull_swapIso]

theorem isCyclicCut_swap (X : Finset (Frame.Vertex n)) :
    IsCyclicCut F.swap.graph (X.map (Frame.swapV n).toEmbedding) ↔ IsCyclicCut F.graph X := by
  rw [← isCyclicCut_pull (swapIso F), pull_swapIso]

theorem isCounter_swap : F.swap.IsCounter ↔ F.IsCounter := (isCounter_of_iso (swapIso F)).symm

end S2Sym
end NineHalves
end GraphPuzzles
