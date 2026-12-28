module

public import GraphPuzzles.FrankNonStrong.FourSeparate
public import GraphPuzzles.FrankNonStrong.FourSign
public import GraphPuzzles.FrankNonStrong.FourFavMain
public import GraphPuzzles.FrankNonStrong.FourCut

@[expose] public section

/-!
# Critical snarks with a cyclic 4-edge cut: the theorems of Section 6

The statements are those of `StatementsFour`; the hypotheses are statements of Section 2 and
statements of Section 6 that are proved above.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-- **Lemma 6.2** (`fc:lem:shore`). -/
theorem fourShoreStatement (hcuts : CutsStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v}) :
    FourShoreStatement.{u, v} := fun _ _ _ _ _ _ _ hG _ _ hS ↦
  ⟨distinct hcuts hbasic hG hS, fun _ hT hne ↦ two_le_between hcuts hbasic hG hS hT hne⟩

/-- **Lemma 6.3** (`fc:lem:patterns`). -/
theorem patternsStatement (hres : ColourRestrictStatement.{u, v}) (hpar : ParityStatement.{u, v})
    (hk : KempeStatement.{u, v}) : PatternsStatement.{u, v} :=
  fun _ _ _ _ _ _ _ hG hcrit _ _ hS hj ↦
  ⟨fun _ hc ↦ pattern_unique hpar hG hS.2 hj hc, two_patterns hres hpar hk hG hcrit hS hj,
    pattern_disjoint hG hj⟩

/-- **Lemma 6.4** (`fc:lem:separate`). -/
theorem separateStatement (hcuts : CutsStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hres : ColourRestrictStatement.{u, v}) (hpar : ParityStatement.{u, v})
    (hS : FourShoreStatement.{u, v}) (hP : PatternsStatement.{u, v}) :
    SeparateStatement.{u, v} := fun V E _ _ _ _ G B _ hB _ h0 h1 h2 h3 ↦
  separate hcuts hbasic hres hpar (hS V E G hB.snark hB.critical B hB.shore).1 hP hB h0 h1 h2 h3

/-- **Lemma 6.5** (`fc:lem:sign`). -/
theorem signStatement (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v})
    (hS : FourShoreStatement.{u, v}) (hP : PatternsStatement.{u, v}) : SignStatement.{u, v} :=
  fun V E _ _ _ _ G hG hcrit C _ hC hj hiso h1 _ _ _ hXY hXZ hYZ _ hy ↦
  sign hk hkd hP hG hcrit hC (hS V E G hG hcrit C hC).1 hj hiso h1 hXY hXZ hYZ hy

/-- **"Joining the shores"**, with "Two assignments on each shore". -/
theorem joinStatement (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v})
    (hS : FourShoreStatement.{u, v}) (hP : PatternsStatement.{u, v}) : JoinStatement.{u, v} := by
  intro V E _ _ _ _ G B j hB X Y Z hXY hXZ hYZ
  have hj := hB.numbering
  refine ⟨join_colouring hP hB X, fun cA hcA hX ↦
    ⟨fun x₀ x₂ h0 h2 ↦ join_FA hP hk hkd hB hXZ hcA hX h0 h2,
      fun i y hy ↦ join_UA hkd hB.snark hYZ hcA (innerEnd_mem (num_port (num_compl hj) i)) hy,
      fun cB _ FA UA FB UB hFA hUA hFB hUB ↦ ⟨join_nonzero hXY hXZ hYZ hFA hUA hFB hUB,
        join_value hj hXY hXZ hX hUA, fun x hx ↦ join_div_zero hj hFA hUA hFB hUB hx,
        join_div_port hB.snark.simple.loopless
          (hS V E G hB.snark hB.critical B hB.shore).1 hj hFB hUB⟩⟩⟩

/-- **Lemma 6.6** (`fc:lem:favourable`). -/
theorem favourableStatement (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hweight : WeightStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v}) (hP : PatternsStatement.{u, v})
    (hsep : SeparateStatement.{u, v}) (hJ : JoinStatement.{u, v}) : FavourableStatement.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ hB _ _ _ _ _ _ hconf ⟨_, _, _, ha, hb, hca, hcb, hne⟩ ↦
  favourable hcuts hstrong hweight hbasic hk hkd hP hsep hJ hB hconf ha hb hca hcb hne

/-- **Theorem 6.1** (`thm:fourcut`). -/
theorem fourCutStatement (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hweight : WeightStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v}) (hP : PatternsStatement.{u, v})
    (hsep : SeparateStatement.{u, v}) (hsign : SignStatement.{u, v}) (hJ : JoinStatement.{u, v})
    (hF : FavourableStatement.{u, v}) : FourCutStatement.{u, v} :=
  fun _ _ _ _ _ _ _ hG hcrit _ hX h4 ↦
  fourCut hcuts hstrong hweight hbasic hk hkd hP hsep hsign hJ hF hG hcrit ⟨hX, h4⟩

end Four
end FrankNonStrong
end GraphPuzzles
