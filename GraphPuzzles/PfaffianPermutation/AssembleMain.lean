module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.BergeFulkersonPermutation.DisplayOdd
public import GraphPuzzles.RemovableCircuits.TaitMain
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: the proof of the theorem

The final proof of *Graph Puzzles IV.8*: `arrangementStatement`, `modelStatement` and
`mainStatement` combine the statements of `Statements.lean`, which enter as hypotheses.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Assemble

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

universe u v

variable {n : ℕ}

/-! ### Supports containing a triangle -/

theorem altRow_univ : AltRow (Finset.univ : Finset (Fin n)) := by
  intro x _ y _ hxy
  have h : (Finset.univ.filter fun z : Fin n ↦ x < z ∧ z < y) = Finset.Ioo x y := by
    ext z
    simp
  rw [h, Fin.card_Ioo]
  have := Fin.lt_def.1 hxy
  omega

/-- For `n` odd the set of all labels is a support. -/
theorem isSupport_univ (hn : n % 2 = 1) (π : Equiv.Perm (Fin n)) :
    IsSupport π Finset.univ := by
  refine ⟨by simpa using hn, altRow_univ, ?_⟩
  rw [Finset.image_univ_of_surjective π.surjective]
  exact altRow_univ

/-- Below a set with the property `P` there is one that is minimal by inclusion. -/
theorem exists_min (P : Finset (Fin n) → Prop) (S : Finset (Fin n)) (hS : P S) :
    ∃ T, P T ∧ ∀ U, U ⊂ T → ¬ P U := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ U, U ⊂ S ∧ P U
    · obtain ⟨U, hU, hP⟩ := h
      exact ih U hU hP
    · exact ⟨S, hS, fun U hU hP ↦ h ⟨U, hU, hP⟩⟩

/-- A triangle of the agreement graph gives a support whose restriction is equivalent to one of
the three arrangements of Proposition 4.1. -/
theorem exists_small (hSmall : SmallStatement) (hRes : RestrictStatement) (hn : n % 2 = 1)
    (π : Equiv.Perm (Fin n)) (hs : SignRule π) (ht : HasTriangleIn π Finset.univ) :
    ∃ S, IsSupport π S ∧ (EquivTo π S rowB9a ∨ EquivTo π S rowB9b ∨ EquivTo π S rowB13) := by
  obtain ⟨S, ⟨hS, hST⟩, hmin⟩ := exists_min (fun S ↦ IsSupport π S ∧ HasTriangleIn π S)
    Finset.univ ⟨isSupport_univ hn π, ht⟩
  obtain ⟨m, ρ, e, hm, he, heS, hsup, hinv, hag, -, heq⟩ := hRes n π hn S hS
  refine ⟨S, hS, ?_⟩
  have h := hSmall m ρ hm ?_ ?_ ?_
  · exact h.imp (heq _ _) (Or.imp (heq _ _) (heq _ _))
  · intro T hT
    rw [hinv, hs _ ((hsup T).1 hT), Finset.card_image_of_injective _ he.injective]
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩ := hST
    rw [← heS, Finset.mem_image] at hx hy hz
    obtain ⟨x, -, rfl⟩ := hx
    obtain ⟨y, -, rfl⟩ := hy
    obtain ⟨z, -, rfl⟩ := hz
    exact ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, z, Finset.mem_univ _,
      (hag _ _).2 hxy, (hag _ _).2 hyz, (hag _ _).2 hxz⟩
  · rintro T hT hne ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩
    refine hmin (T.image e) ?_ ⟨(hsup T).1 hT, e x, Finset.mem_image_of_mem e hx, e y,
      Finset.mem_image_of_mem e hy, e z, Finset.mem_image_of_mem e hz,
      (hag _ _).1 hxy, (hag _ _).1 hyz, (hag _ _).1 hxz⟩
    rw [← heS]
    exact (Finset.image_ssubset_image he.injective).2
      (Finset.ssubset_univ_iff.2 hne)

/-! ### A copy of `H_{9b}` without outside labels -/

/-- A strictly increasing sequence of nine numbers below nine is `0, 1, …, 8`. -/
theorem strictMono_nine {g : Fin 9 → ℕ} (hg : StrictMono g) (hb : ∀ j, g j < 9) (j : Fin 9) :
    g j = j.val := by
  have h0 := hg (show (0 : Fin 9) < 1 by decide)
  have h1 := hg (show (1 : Fin 9) < 2 by decide)
  have h2 := hg (show (2 : Fin 9) < 3 by decide)
  have h3 := hg (show (3 : Fin 9) < 4 by decide)
  have h4 := hg (show (4 : Fin 9) < 5 by decide)
  have h5 := hg (show (5 : Fin 9) < 6 by decide)
  have h6 := hg (show (6 : Fin 9) < 7 by decide)
  have h7 := hg (show (7 : Fin 9) < 8 by decide)
  have h8 := hb 8
  fin_cases j <;> simp <;> omega

theorem link_of_off {a x y : Fin n} (h : off a y = off a x + 1) : Link x y := by
  left
  rw [← Cover.sh_off a x, ← Cover.sh_off a y, h, Cover.finRotate_eq_sh, Cover.sh_sh]

/-- If a copy of `H_{9b}` contains all labels, the anchors `1, 2, 5, 6` form an alternating
square: the gaps `A2`, `A6`, `B2`, `B7` are empty. -/
theorem altSquare_of_surjective (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n)
    (hf : Reads π f rowB9b) (hs : ∀ x, x ∈ Set.range f) : AltSquare π := by
  obtain ⟨hA, hB⟩ := hf
  have hinj : Function.Injective f := fun i j h ↦ hA.injective (by simp only [h])
  have h9 : 9 = n := by
    simpa using Fintype.card_of_bijective (⟨hinj, hs⟩ : Function.Bijective f)
  subst h9
  have a := strictMono_nine hA fun j ↦ Nat.mod_lt _ (by decide)
  have b := strictMono_nine hB fun j ↦ Nat.mod_lt _ (by decide)
  refine ⟨f 1, f 2, f 5, f 6, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    link_of_off ((a 2).trans (congrArg (· + 1) (a 1).symm)),
    link_of_off ((a 6).trans (congrArg (· + 1) (a 5).symm)), ?_, ?_⟩
  · exact (link_of_off ((b 7).trans (congrArg (· + 1) (b 6).symm))).symm
  · exact link_of_off ((b 2).trans (congrArg (· + 1) (b 1).symm))

/-! ### The theorem -/

/-- Theorem 1.1 for arrangements. -/
theorem arrangementStatement (hSq : SquareStatement) (hTri : TriangleStatement)
    (hSmall : SmallStatement) (hEasy : EasyStatement) (hRed : ReductionStatement)
    (hRes : RestrictStatement) (hVar : VariantStatement) (hCuts : CutsStatement)
    (hFif : FifteenStatement) : ArrangementStatement := by
  intro n π hn h3 hs
  by_contra hc
  have hN : NoCommonAdjacency π := by
    by_contra h
    exact hc (hSq n π hn h3 hs (Or.inl h))
  have hQ : ¬ AltSquare π := fun h ↦ hc (hSq n π hn h3 hs (Or.inr h))
  have h5 : 5 ≤ n := by
    by_contra h
    obtain rfl : n = 3 := by omega
    exact Tait.three_adjacency π hN
  obtain ⟨S, hS, hE⟩ := exists_small hSmall hRes hn π hs (hTri n π hn h5 hN hQ)
  have h9b : EquivTo π S rowB9b := by
    rcases hE with h | h | h
    · exact absurd (hEasy n π hn hs hN hQ S hS (Or.inl h)) hc
    · exact h
    · exact absurd (hEasy n π hn hs hN hQ S hS (Or.inr h)) hc
  obtain ⟨π', σ, hv, f, hf, hfs, h⟩ := hRed n π hn hs hN hQ hc ⟨S, hS, h9b⟩
  obtain ⟨vs, -, vq, vc⟩ := hVar n π π' σ hn h3 hv
  have cuts := fun h ↦ hc (vc (hCuts n π' hn f hf hfs h))
  rcases h with h | h | h | h
  · exact cuts (Or.inl h)
  · exact cuts (Or.inr (Or.inl h))
  · exact cuts (Or.inr (Or.inr h))
  · exact hQ (vq (altSquare_of_surjective π' f hf (hFif n π' hn (vs hs) f hf hfs h)))

/-- Theorem 1.1 for the model. -/
theorem modelStatement (hArr : ArrangementStatement) (hSign : SignStatement)
    (hRev : RevColourStatement) : ModelStatement := by
  intro n π h2 hP
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · exact ⟨_, Tait.even_colouring hn π⟩
  · have h3 : 3 ≤ n := by omega
    rcases hSign n π hn h3 hP with h | h | h | h
    · exact hArr n _ hn h3 h
    · exact (hRev n π h3).1 (hArr n _ hn h3 h)
    · exact (hRev n π h3).2 (hArr n _ hn h3 h)
    · exact (hRev n π h3).2 ((hRev n _ h3).1 (hArr n _ hn h3 h))

/-- **Theorem 1.1.** -/
theorem mainStatement (hModel : ModelStatement) (hIso : PfaffianIsoStatement.{u, v, 0, 0})
    (hTait : TaitIsoStatement.{u, v, 0, 0}) (hCol : TaitOfColourableStatement) :
    MainStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hl hP
  obtain ⟨n, π, f, h2, -⟩ := DisplayOdd.exists_iso D h3 hl
  exact hTait G _ f (hCol n π h2 (hModel n π h2 (hIso G _ f hP)))

end Assemble
end PfaffianPermutation
end GraphPuzzles
