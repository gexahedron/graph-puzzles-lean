module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: the test at a doubly odd interval

Lemma 8.4 (`lem:blk:test`) of *Graph Puzzles V.8* and the existence of a first partition.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Tst

variable {ι : Type} [DecidableEq ι]

/-- `multBits lam` has multiplier `lam`. -/
theorem hasMult_multBits (T : Strip ι) (lam : ℤˣ) : T.HasMult (T.multBits lam) lam := by
  intro i _
  simp only [Strip.multBits, decide_eq_true_eq]

/-- The first half of the proof of Lemma 8.4: a perfect matching gives a flow. -/
theorem s8TestFlowStatement (hEnc : EncodeStatement) (hEasy : EasyCStatement)
    (hCon : S8ConcatStatement) (hAd : S8AdaptedStatement) : S8TestFlowStatement := by
  intro ι _ T R hn hR hA hPM
  obtain ⟨hev, _, hRT, hlen, hodd, h3, _, h1, _⟩ := (hAd ι T R hn hR).2 hA
  have hlt : R.card < T.len := by omega
  have hEx := hEasy ι (T.restrict R) (by rwa [Strip.len_restrict_of_subset T hRT]) (by
    rw [Strip.ratioClass_restrict]
    convert h1 using 2
    ext i
    simp only [Finset.mem_inter, Strip.mem_ratioClass, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨(Strip.mem_labels T).mp (hRT h.1), h.2⟩, h.1⟩⟩)
  have hm := hasMult_multBits (T.erase R) 1
  have close : ∀ a : ZMod 5, T.Extends a a 1 4 → T.Closed 1 (-1) := by
    rintro a ⟨x, y, hcs, hx0, hx1, hy0, hy1⟩
    refine ⟨x, y, hcs, ?_, ?_⟩
    · rw [hx0, hx1, sg_one, one_mul]
    · rw [hy0, hy1, sg_neg_one]; decide
  rcases hPM with h | h
  · have h' := hEnc ι (T.erase R) _ (-1) 1 _ _ _ _ (by omega) (by decide) hm h
    rw [hh_zero_true, hh_odd_false hodd, hh_odd_true hodd, sg_one] at h'
    exact close 2 (hCon ι T R 2 1 2 1 1 4 hA.1 hlt hEx.1 h')
  · have h' := hEnc ι (T.erase R) _ (-1) 1 _ _ _ _ (by omega) (by decide) hm h
    rw [hh_zero_true, hh_zero_false, hh_odd_true hodd, sg_one] at h'
    exact close 4 (hCon ι T R 4 3 4 1 1 4 hA.1 hlt hEx.2 h')

/-- **Lemma 8.4** (`lem:blk:test`). -/
theorem s8TestStatement (hEnc : EncodeStatement) (hEasy : EasyCStatement)
    (hCon : S8ConcatStatement) (hAd : S8AdaptedStatement) (hQ : S8QuotCStatement) :
    S8TestStatement := by
  intro ι _ T R 𝓔 hn hR hA hE hE2 hC hcl
  have hF := s8TestFlowStatement hEnc hEasy hCon hAd ι T R hn hR hA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht⟩ := (hAd ι T R hn hR).2 hA
  obtain ⟨𝓛, h𝓛⟩ := hQ ι (T.erase R) _ 𝓔 hE hE2 hC ht (fun h ↦ hcl (hF (.inl h)))
    (fun h ↦ hcl (hF (.inr h)))
  have hcomp : ∀ L ∈ 𝓛, S8Compound 𝓔 L → Strip.tOdd ((T.erase R).multBits 1) L ∧
      Odd ((T.erase R).posA 𝓛 L) ∧ Odd ((T.erase R).posB 𝓛 L) := by
    intro L hL hc
    obtain ⟨h1, h2, h3⟩ := h𝓛.compound L hL hc
    simp only [Bool.toNat_true, Nat.even_iff] at h2 h3
    exact ⟨h1, Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega)⟩
  refine ⟨𝓛, ⟨h𝓛.part, h𝓛.endA.mpr rfl, fun L hL ↦ ?_⟩, fun L hL ↦ ?_⟩
  · rcases h𝓛.parts L hL with h | h
    · rw [h𝓛.single L hL h]
      simp only [Bool.toNat_true, Nat.odd_iff]
      omega
    · obtain ⟨h1, h2, h3⟩ := hcomp L hL h
      refine iff_of_true h1 ?_
      rw [Nat.odd_iff] at h2 h3 ⊢
      omega
  · exact (h𝓛.parts L hL).imp id fun h ↦ ⟨h, hcomp L hL h⟩

/-- The existence of a first partition (the remark before Lemma 8.5). -/
theorem s8FirstExistsStatement (hEnc : EncodeStatement) (hEasy : EasyCStatement)
    (hCon : S8ConcatStatement) (hAd : S8AdaptedStatement) (hQ : S8QuotCStatement)
    (hS : S8SinglesStatement) : S8FirstExistsStatement := by
  intro ι _ T R hn hR hA hcl
  obtain ⟨_, _, _, _, _, h3, _⟩ := (hAd ι T R hn hR).2 hA
  obtain ⟨hp, hc, _⟩ := hS ι (T.erase R)
  have hone : ∀ L ∈ (T.erase R).labels.image (fun i ↦ ({i} : Finset ι)), L.card = 1 := by
    intro L hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
    exact Finset.card_singleton i
  obtain ⟨𝓛, hreg, h⟩ := s8TestStatement hEnc hEasy hCon hAd hQ ι T R _ hn hR hA hp
    (by omega) (fun L hL h2 ↦ by have := hone L hL; omega) hcl
  refine ⟨𝓛, hreg, fun L hL h2 ↦ ?_⟩
  rcases h L hL with h | h
  · have := hone L h
    omega
  · exact h.2

end S8Tst
end SignedPermutationSnarks
end GraphPuzzles
