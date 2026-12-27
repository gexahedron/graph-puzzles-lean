module

public import GraphPuzzles.RemovableCircuits.NormalForm
public import GraphPuzzles.RemovableCircuits.NormalSecond

@[expose] public section

/-!
# Normal forms, symmetries and explicit successes: the contract theorems
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

theorem toMarkedPairValidStatement : ToMarkedPairValidStatement := toMarkedPairValid

theorem normalFormStatement : NormalFormStatement := normalForm

theorem isoTransferStatement : IsoTransferStatement := isoTransfer

theorem swapStatement : SwapStatement := swapS

theorem symStatement : SymStatement := sym

theorem configStatement : ConfigStatement := config

/-- Having no success and not being reducible pass to all normal forms obtained by the
symmetries. -/
theorem bad_of_sym {N : ℕ} {g g' : Geo N} (h : g.Sym g')
    (hg : ¬ g.toMarkedPair.Success ∧ ¬ Reducible g.toMarkedPair) :
    ¬ g'.toMarkedPair.Success ∧ ¬ Reducible g'.toMarkedPair := by
  induction h with
  | refl => exact hg
  | @transpose g₁ _ ih =>
    obtain ⟨e⟩ := (symStatement N g₁).2
    have h1 := isoTransferStatement _ _ _ _ ⟨e⟩
    have h2 := swapStatement _ g₁.toMarkedPair.swap
    exact ⟨fun h ↦ ih.1 (h2.2.1 (h1.2.1 h)), fun h ↦ ih.2 (h2.2.2 (h1.2.2 h))⟩
  | @revQ g₁ _ ih => rwa [(symStatement N g₁).1]

/-- **The rooted reduction theorem**, from the constraints on a minimum counterexample and their
geometric consequence. -/
theorem rootedStatement (hMin : MinimalStatement) (hGeo : GeometryStatement) :
    RootedStatement := by
  have key : ∀ N, RootedBelow N := by
    intro N
    induction N with
    | zero =>
      intro S _ _ M hS
      have := Fintype.card_pos_iff.2 ⟨M.root⟩
      omega
    | succ N ih =>
      intro S _ _ M hS hv hM
      by_cases hlt : Fintype.card S ≤ N
      · exact ih S M hlt hv hM
      have hcard : Fintype.card S = N + 1 := by omega
      by_contra hred
      have hN : 0 < N := by
        rcases Nat.eq_zero_or_pos N with rfl | h
        · exact absurd (Reducible.single M hcard) hred
        · exact h
      obtain ⟨g, -, ⟨e⟩⟩ := normalFormStatement S M N hv hcard
      have ht := isoTransferStatement _ _ _ _ ⟨isoSymm e⟩
      have hg : ¬ g.toMarkedPair.Success ∧ ¬ Reducible g.toMarkedPair :=
        ⟨fun h ↦ hM (ht.2.1 h), fun h ↦ hred (ht.2.2 h)⟩
      obtain ⟨g', hs, hc⟩ := hGeo N g hN fun g' hs ↦
        hMin N g' hN ih (bad_of_sym hs hg).1 (bad_of_sym hs hg).2
      exact (bad_of_sym hs hg).1 (configStatement N g' hc)
  exact fun S _ _ M hv hM ↦ key _ S M le_rfl hv hM

end Normal
end RemovableCircuits
end GraphPuzzles
