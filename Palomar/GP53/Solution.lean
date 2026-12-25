module

public import GraphPuzzles.GroupColourings.Main
public import GraphPuzzles.GroupColourings.Transfer

/-! The construction in `Main` gives the colouring. The finite configuration analysis
in `Subconfigs` and the transfer criterion in `Transfer` supply the second theorem
and its corollary. -/

@[expose] public section

namespace GraphPuzzles.Palomar.GP53

open GraphPuzzles.GroupColourings

-- Use the same additive group instances as the configuration definitions and the
-- challenge, including for prime moduli where the proof imports a field instance.
attribute [-instance] ZMod.instField

/-- The five lines `B₁, …, B₅` of Theorem 1.2 in the numbering of `blk`. -/
def A5 : Finset (Finset Pt) := {blk 2, blk 0, blk 1, blk 5, blk 7}

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem theorem_1_1 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∃ c : E → ZMod 3 × ZMod 3, IsProperColouring G c :=
  exists_properColouring_Z3Z3 G hcubic hb

theorem properColouring_iff_mobiusKantor (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) (c : E → ZMod 3 × ZMod 3) :
    IsProperColouring G c ↔ IsConfigColouring G C33 c :=
  isProperColouring_iff_isConfigColouring_C33 G hcubic c

theorem theorem_1_2_i {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (hne : S.Nonempty) : IsClassOne S ↔ HasParallelPair (C33 \ S) :=
  subconfigs_i hS hne

theorem theorem_1_2_ii {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (h2 : IsClassTwo S) : Xor (HasCommonPoint (C33 \ S)) (HasTriangle (C33 \ S)) :=
  subconfigs_ii hS h2

theorem theorem_1_2_iii {S : Finset (Finset (ZMod 3 × ZMod 3))} {x : ZMod 3 × ZMod 3}
    (hx0 : x ≠ 0) (hx : ∀ b ∈ C33 \ S, x ∈ b) :
    Mx x ⊆ S ∧ ∀ (A : Type) [AddCommGroup A], (∀ a : A, addOrderOf a ≠ 3) →
      ¬ ∃ φ : ZMod 3 × ZMod 3 → A, IsHomToC A S φ :=
  ⟨subconfigs_iii_subset hx, fun _ _ hA ↦ subconfigs_iii hx0 hx hA⟩

theorem theorem_1_2_iii_groups {S : Finset (Finset (ZMod 3 × ZMod 3))} {x : ZMod 3 × ZMod 3}
    (hx0 : x ≠ 0) (hx : ∀ b ∈ C33 \ S, x ∈ b) :
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 11, IsHomToC (ZMod 11) S φ) :=
  subconfigs_iii_groups hx0 hx

theorem theorem_1_2_iv {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (h2 : IsClassTwo S) (htri : HasTriangle (C33 \ S)) :
    ((S.card = 5 ∧ IsIso S A5) ∨ (S.card = 4 ∧ IsIso S F4)) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 11, IsHomToC (ZMod 11) S φ) :=
  subconfigs_iv hS h2 htri

theorem theorem_1_2_counts :
    (C33.powerset.erase C33).card = 255 ∧
    ((C33.powerset.erase C33).filter HasParallelPair).card = 174 ∧
    ((C33.powerset.erase C33).filter fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O).card = 41 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 0).card = 1 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 1).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 2).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 3).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O).card = 40 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 3 ∧ HasTriangle O).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 4 ∧ HasTriangle O).card = 16 :=
  subconfigs_counts

theorem corollary_4_3 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hn : ¬ IsThreeEdgeColourable G) {c : E → ZMod 3 × ZMod 3} (hc : IsProperColouring G c) :
    ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 10, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 11, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) :=
  transfer G hcubic hn hc

end GraphPuzzles.Palomar.GP53
