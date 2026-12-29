module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Signed permutation snarks: currents on `T|K` close the display

Lemma 8.10 (`lem:blk:close`) and Case 1 of the proof of Lemma 8.6 (`lem:config`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Clo

variable {ι : Type} [DecidableEq ι]

/-- Strips with the same rows and the same ratios on the labels extend the same quadruples. -/
theorem extends_of_agree {T U : Strip ι} (h : T.Agree U) {a a' b b' : ZMod 5}
    (hT : T.Extends a a' b b') : U.Extends a a' b b' := by
  obtain ⟨hα, hβ, hρ⟩ := h
  have hlen : U.len = T.len := by simp only [Strip.len, hα]
  have hA : ∀ i, U.rkA i = T.rkA i := fun i ↦ by simp only [Strip.rkA, hα]
  have hB : ∀ i, U.rkB i = T.rkB i := fun i ↦ by simp only [Strip.rkB, hβ]
  obtain ⟨x, y, c, h1, h2, h3, h4⟩ := hT
  refine ⟨x, y, ⟨?_, ?_, ?_, ?_⟩, h1, ?_, h3, ?_⟩
  · intro j hj
    exact c.x_ne j (hlen ▸ hj)
  · intro j hj
    exact c.y_ne j (hlen ▸ hj)
  · intro i hi
    rw [hα] at hi
    rw [hA, hB, hρ i hi]
    exact c.ratio i hi
  · intro i hi
    rw [hα] at hi
    rw [hA]
    exact c.step i hi
  · rw [hlen, h2]
  · rw [hlen, h4]

/-- **Lemma 8.10** (`lem:blk:close`). -/
theorem s8CloseStatement (hSame : S7SameStatement) (hAda : S8AdaptedStatement)
    (hCut : S8CutStatement) (hBits : S8BitsStatement) (hThr : S8ThroughStatement)
    (hJmp : S8JumpsStatement) (hCon : S8ConcatStatement) : S8CloseStatement := by
  intro ι _ T E R K 𝓛 p q hodd hE hcfg hK hext
  obtain ⟨-, -, hlt, -, hrot⟩ := hBits ι T E R K 𝓛 p q hodd hE hcfg hK
  obtain ⟨hsd, hfront, hagree, -⟩ :=
    hCut ι T R K p q hodd hcfg.dodd hcfg.adapted hK hlt
  have hlenR := ((hAda ι T R hodd hcfg.dodd).2 hcfg.adapted).2.2.2.1
  obtain ⟨-, -, hlen, -, hclosed, -⟩ := hSame ι T _ hsd
  have hKlt : K.card < (T.cutOff R p q).len := by rw [hlen]; omega
  refine hclosed.mp ?_
  -- a current system on `T|K` and one on `S` give one on `T^K`
  have glue : ∀ a a' a'' b b' b'' : ZMod 5, (T.restrict K).Extends a a' b b' →
      ((T.cutOff R p q).erase K).Extends a' a'' b' b'' → a = a'' → b = -b'' →
      (T.cutOff R p q).Closed 1 (-1) := by
    intro a a' a'' b b' b'' h1 h2 ha hb
    obtain ⟨x, y, c, hx0, hx1, hy0, hy1⟩ :=
      hCon ι _ K a a' a'' b b' b'' hfront hKlt (extends_of_agree hagree h1) h2
    refine ⟨x, y, c, ?_, ?_⟩
    · rw [hx0, hx1, ha, sg_one, one_mul]
    · rw [hy0, hy1, hb, sg_neg_one, neg_one_mul]
  have five : ∀ z : ZMod 5, 3 * z = -(2 * z) ∧ 4 * z = -z := by decide
  rcases hext with ⟨x, y, hx, hy, h⟩ | h | h
  · exact glue _ _ _ _ _ _ h (hThr ι _ _ _ _ hrot x y hx hy) rfl rfl
  · exact glue _ _ _ _ _ _ h (hJmp ι _ _ _ _ hrot).1 rfl (five _).1
  · exact glue _ _ _ _ _ _ h (hJmp ι _ _ _ _ hrot).2 rfl (five _).2

/-- Case 1 of the proof of Lemma 8.6 (`lem:config`). -/
theorem s8CaseOneStatement (hSame : S7SameStatement) (hAda : S8AdaptedStatement)
    (hCut : S8CutStatement) (hBits : S8BitsStatement) (hThr : S8ThroughStatement)
    (hJmp : S8JumpsStatement) (hCon : S8ConcatStatement) : S8CaseOneStatement := by
  intro ι _ T E R K 𝓛 h1 h2 hE hcfg hbr hex
  obtain ⟨p, q, hK⟩ := hcfg.regular.part.block K hcfg.mem
  obtain ⟨-, h3, hlt, -⟩ := hBits ι T E R K 𝓛 p q h1.odd hE hcfg hK
  obtain ⟨-, -, -, hlenR, -, -, -, -, -, -, hblk, -⟩ :=
    (hAda ι T R h1.odd hcfg.dodd).2 hcfg.adapted
  have hlen : (T.restrict K).len = K.card := (hblk K p q hK).len_restrict
  -- (H2) for the display of `T|K`
  have hpn : (T.restrict K).PNAt :=
    h2 _ (hlen ▸ hcfg.K3.1) (by omega) (by omega) hbr
  obtain ⟨x, y, c, hx, hy⟩ := hpn.resolve_right hex
  rw [sg_one, one_mul] at hx
  rw [sg_neg_one, neg_one_mul] at hy
  exact s8CloseStatement hSame hAda hCut hBits hThr hJmp hCon ι T E R K 𝓛 p q h1.odd hE hcfg hK
    (.inl ⟨x (T.restrict K).len, y (T.restrict K).len, c.x_ne _ le_rfl, c.y_ne _ le_rfl,
      x, y, c, hx, rfl, hy, rfl⟩)

end S8Clo
end SignedPermutationSnarks
end GraphPuzzles
