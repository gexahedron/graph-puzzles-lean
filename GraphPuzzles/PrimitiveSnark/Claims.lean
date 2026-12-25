module

public import GraphPuzzles.PrimitiveSnark.AssemblyDecomp
public import GraphPuzzles.PrimitiveSnark.StNumMain
public import GraphPuzzles.PrimitiveSnark.CutMain
public import GraphPuzzles.PrimitiveSnark.CompletionMain
public import GraphPuzzles.PrimitiveSnark.AssemblySmallOrder
public import GraphPuzzles.Factorization.Bicritical.FactorGirth

@[expose] public section

/-!
# Primitive snarks: the results of the paper

*Graph Puzzles IV.5-preview: The Petersen graph is the only 2-connected primitive snark*.
Statements are in `Defs.lean`; the final theorems are in the namespace
`GraphPuzzles.PrimitiveSnark.Claims` at the end of this file.

* Theorem 1.1 — `Claims.theorem_1_1 : MainStatement`;
* Corollary 1.2 — `Claims.corollary_1_2 : CorollaryStatement`;
* Proposition 1.3 — `Claims.proposition_1_3 : BridgesStatement`;
* the remark after Proposition 1.3 — `Claims.remark_loopless_factors : NoDumbbellStatement`;
* the intermediate results: Lemma 2.1 (Parity Lemma), the equivalence of irreducibility and
  bicriticality, Lemma 2.3, Lemma 3.1, Proposition 3.2, Proposition 4.1, Lemma 4.2.

Theorem 1.1, Corollary 1.2 and the remark take the census of small snarks
(`SmallSnarkCensus`, cited in the paper) as a hypothesis; everything else is unconditional.
-/

namespace GraphPuzzles
namespace PrimitiveSnark

open Finset FinGraph

section
variable {G : FinGraph}

/-- **Lemma 2.3** for a `2`-connected irreducible snark, together with `6 ≤ |V(G)|`. -/
theorem facts_of_twoConnected_irreducible (hG : IsSnark G) (h2 : TwoConnected G)
    (hirr : Irreducible G) :
    G.IsBicritical ∧ 6 ≤ G.Vs.card ∧ G.Girth5 ∧ IsSimple G ∧
      (∀ X ⊆ G.Vs, 2 ≤ (G.Vs \ X).card → (G.pole X).Colourable) ∧
      ∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card := by
  obtain ⟨⟨hcl, hcub⟩, hnc⟩ := hG
  have hb : G.IsBicritical := (irreducible_iff_bicritical ⟨⟨hcl, hcub⟩, hnc⟩).mp hirr
  have h6 : 6 ≤ G.Vs.card := IsBicritical.six_le_card hcl hcub hnc hb (by have := h2.2.1; omega)
  have hg : G.Girth5 := IsBicritical.girth5 hcl hcub hnc hb h6
  exact ⟨hb, h6, hg, isSimple_of_girth5 hcl hg, fun X hX h2X ↦ hb.pole_colourable hX h2X,
    fun S hS h2S h2Y ↦ IsBicritical.four_le_card_bd hcl hcub hnc hb hS h2S h2Y⟩

theorem mainStatement_proof (hC : SmallSnarkCensus) : MainStatement := by
  intro G hG h2 hirr hnP
  obtain ⟨hb, h6, hg, hs, -, hcut⟩ := facts_of_twoConnected_irreducible hG h2 hirr
  obtain ⟨⟨hcl, hcub⟩, hnc⟩ := hG
  have hGs : IsSnark G := ⟨⟨hcl, hcub⟩, hnc⟩
  have heven := card_Vs_even ⟨hcl, hcub⟩
  by_cases hbig : 20 ≤ G.Vs.card
  · obtain ⟨s, hs2⟩ : ∃ s, G.Vs.card = 2 * s := ⟨G.Vs.card / 2, by omega⟩
    have hbal := lemma_4_2 ⟨hcl, hcub⟩ h2 hs2
    obtain ⟨X, hX, hX10, hY10, hcX, hcyX, ⟨z, hz⟩, hcY, hcyY, ⟨z', hz'⟩⟩ :=
      prop_4_1_of_balanced hGs h2 hb hg hs hcut hs2 (by omega) hbal
    have hP := petersen_isSnark.2
    obtain ⟨M', σ₁, hM', hcM', hcardM', hs₁, hsimp₁, h2₁⟩ :=
      prop_3_2 hP hGs h2 hb hg hs hcut hX (by omega) hcX hz
    obtain ⟨N', σ₂, hN', hcN', hcardN', hs₂, hsimp₂, h2₂⟩ :=
      prop_3_2 hP hGs h2 hb hg hs hcut Finset.sdiff_subset (by omega) hcY hz'
    rw [bd_compl hcl] at hN' hcardN'
    have hYX : (G.Vs \ X).card = G.Vs.card - X.card := Finset.card_sdiff_of_subset hX
    have h9M : M'.Vs.card ≤ 9 := by rw [hcardM']; split_ifs <;> omega
    have h9N : N'.Vs.card ≤ 9 := by rw [hcardN']; split_ifs <;> omega
    have hXle : X.card ≤ G.Vs.card := Finset.card_le_card hX
    obtain ⟨D, hDX, hDp, -, hDM', hDN', ⟨i₁⟩, ⟨i₂⟩⟩ := exists_decomposition_of_data ⟨hcl, hcub⟩
      hX (hb.pole_colourable hX (by omega))
      (hb.pole_colourable Finset.sdiff_subset (by rw [Finset.sdiff_sdiff_eq_self hX]; omega))
      σ₁ σ₂ hM' hN' hcM' hcN' hs₁ hs₂ (by omega) (by omega)
    refine ⟨X, hX, hcX, hcyX, hcY, hcyY, D, hDX, hDp, (Iso.isSimple_iff_of_isClosed hs₁.1.1 i₁).mp hsimp₁,
      (Iso.twoConnected_iff i₁).mp h2₁, (Iso.isSimple_iff_of_isClosed hs₂.1.1 i₂).mp hsimp₂,
      (Iso.twoConnected_iff i₂).mp h2₂, ?_, ?_⟩
    · rw [hDM']; exact h9M
    · rw [hDN']; exact h9N
  · rcases hC.upTo18 G ⟨hcl, hcub⟩ h2.connected hg hcut (by omega) hnc with hf | hf | hf
    · obtain ⟨f⟩ := hf; exact (hnP.false f).elim
    · obtain ⟨f⟩ := hf; exact conclusion_of_iso_blanusa (Or.inl rfl) f
    · obtain ⟨f⟩ := hf; exact conclusion_of_iso_blanusa (Or.inr rfl) f

theorem petersen_primitive (hC : SmallSnarkCensus) : Primitive petersen := by
  refine ⟨(irreducible_iff_bicritical petersen_isSnark).mpr petersen_isBicritical,
    fun D ⟨hp, hadm⟩ ↦ ?_⟩
  rcases hadm with ⟨hb₁, -⟩ | hn
  · have hcard : D.factor₁.Vs.card < 10 := petersen_card_Vs ▸ hp.1
    exact D.snark₁.2 (hC.below10 _ D.snark₁.1 hb₁ hcard)
  · exact hn petersen_twoConnected

theorem corollaryStatement_proof (hC : SmallSnarkCensus) : CorollaryStatement := by
  refine ⟨fun G hG h2 ↦ ⟨fun hprim ↦ ?_, fun ⟨f⟩ ↦ (Iso.primitive_iff f).mpr (petersen_primitive hC)⟩,
    fun G hG h2 ↦ ⟨fun hprim ↦ ?_, fun ⟨f⟩ ↦ (Iso.primitive_iff f).mpr dumbbell_primitive⟩⟩
  · by_contra hne
    obtain ⟨X, -, -, -, -, -, D, -, hDp, -, h2₁, -, h2₂, -, -⟩ :=
      mainStatement_proof hC G hG h2 hprim.1 (not_nonempty_iff.mp hne)
    exact hprim.2 D ⟨hDp, Or.inl ⟨h2₁.bridgeless D.snark₁.1.1, h2₂.bridgeless D.snark₂.1.1⟩⟩
  · exact iso_dumbbell_of_bicritical hG ((irreducible_iff_bicritical hG).mp hprim.1) h2

theorem noDumbbellStatement_proof (hC : SmallSnarkCensus) : NoDumbbellStatement := by
  intro G hG h2 hirr
  by_cases hP : Nonempty (Iso G petersen)
  · obtain ⟨f⟩ := hP
    obtain ⟨X, hX, -, D, hDX, -, hDp, ⟨q₁⟩, ⟨q₂⟩⟩ := bridgesStatement_proof
    obtain ⟨D', -, -, -, ⟨l₁⟩, ⟨l₂⟩⟩ :=
      Decomposition.transportAt petersen_isSnark.1 f.symm D hX hDX
    have e₁ : Iso D'.factor₁ graphQ := l₁.trans q₁
    have e₂ : Iso D'.factor₂ graphQ := l₂.trans q₂
    have hGP := Iso.card_Vs f
    refine ⟨D', ⟨?_, ?_⟩, Iso.loopless e₁ D'.snark₁.1.1 graphQ_loopless,
      Iso.loopless e₂ D'.snark₂.1.1 graphQ_loopless, ⟨fun g ↦ ?_⟩, ⟨fun g ↦ ?_⟩⟩
    · rw [Iso.card_Vs l₁, hGP]; exact hDp.1
    · rw [Iso.card_Vs l₂, hGP]; exact hDp.2
    · have := (Iso.card_Vs g).symm.trans (Iso.card_Vs e₁)
      rw [dumbbell_card_Vs, graphQ_card_Vs] at this; omega
    · have := (Iso.card_Vs g).symm.trans (Iso.card_Vs e₂)
      rw [dumbbell_card_Vs, graphQ_card_Vs] at this; omega
  · obtain ⟨X, -, -, -, -, -, D, -, hDp, hs₁, h2₁, hs₂, h2₂, -, -⟩ :=
      mainStatement_proof hC G hG h2 hirr (not_nonempty_iff.mp hP)
    exact ⟨D, hDp, hs₁.1, hs₂.1,
      ⟨fun g ↦ dumbbell_not_twoConnected ((Iso.twoConnected_iff g).mp h2₁)⟩,
      ⟨fun g ↦ dumbbell_not_twoConnected ((Iso.twoConnected_iff g).mp h2₂)⟩⟩

end

/-! ## The claims -/

namespace Claims

/-- **Theorem 1.1**, given the census of small snarks. -/
theorem theorem_1_1 (hC : SmallSnarkCensus) : MainStatement := mainStatement_proof hC

/-- **Corollary 1.2**, given the census of small snarks. -/
theorem corollary_1_2 (hC : SmallSnarkCensus) : CorollaryStatement :=
  corollaryStatement_proof hC

/-- **Proposition 1.3.** -/
theorem proposition_1_3 : BridgesStatement := bridgesStatement_proof

/-- **Remark after Proposition 1.3**, given the census of small snarks. -/
theorem remark_loopless_factors (hC : SmallSnarkCensus) : NoDumbbellStatement :=
  noDumbbellStatement_proof hC

/-- **Lemma 2.1 (Parity Lemma, Nedela–Škoviera).** In a colouring of a `k`-pole, the number of
free ends of each colour is congruent to `k` modulo `2`. -/
theorem lemma_2_1 {M : FinGraph} {k : ℕ} (hM : IsKPole M k) {c : ℕ → Color}
    (hc : M.IsColouring c) {κ : Color} (hκ : κ ≠ 0) :
    ((freeEnds M).filter fun h ↦ c h.1 = κ).card % 2 = k % 2 :=
  parity_lemma hM hc hκ

/-- **Irreducible snarks are bicritical, and conversely** (with the definitions of
Karabáš–Máčajová–Nedela; Nedela–Škoviera, Theorem 4.4(c) and Corollary 4.6). -/
theorem irreducible_iff_isBicritical {G : FinGraph} (hG : IsSnark G) :
    Irreducible G ↔ G.IsBicritical :=
  irreducible_iff_bicritical hG

/-- **Lemma 2.3.** Let `G` be a `2`-connected irreducible snark and `{X, Y}` a partition of
`V(G)`. (i) `G` is simple and has girth at least five; (ii) if `|Y| ≥ 2`, then `M_X` is
colourable; (iii) if `|X| ≥ 2` and `|Y| ≥ 2`, then `|δ(X)| ≥ 4`. -/
theorem lemma_2_3 {G : FinGraph} (hG : IsSnark G) (h2 : TwoConnected G) (hirr : Irreducible G) :
    (IsSimple G ∧ G.Girth5) ∧
      (∀ X ⊆ G.Vs, 2 ≤ (G.Vs \ X).card → (G.pole X).Colourable) ∧
      ∀ X ⊆ G.Vs, 2 ≤ X.card → 2 ≤ (G.Vs \ X).card → 4 ≤ (G.bd X).card := by
  obtain ⟨-, -, hg, hs, hcol, hcut⟩ := facts_of_twoConnected_irreducible hG h2 hirr
  exact ⟨⟨hs, hg⟩, hcol, hcut⟩

/-- **Lemma 3.1 (Nedela–Škoviera).** The `4`-pole `F = P - {p, q}` (`p = u₀`, `q = u₁`) is
colourable, and every colouring gives the two dangling edges at `q` the same colour. -/
theorem lemma_3_1 :
    (petersen.pole (petersen.Vs \ {0, 1})).Colourable ∧
      ∀ c, (petersen.pole (petersen.Vs \ {0, 1})).IsColouring c → c 1 = c 6 :=
  PrimitiveSnark.lemma_3_1 petersen_isSnark.2

/-- **Proposition 3.2.** Let `G` be a `2`-connected irreducible snark and `X` a set of at least
three vertices such that `G[X]` is connected and has a leaf; put `k = |δ(X)|`. Then there are a
colourable `k`-pole `M'` with eight vertices if `k` is even and nine if `k` is odd, and a
junction `M_X * M'` that is a simple `2`-connected snark. -/
theorem proposition_3_2 {G : FinGraph} (hG : IsSnark G) (h2 : TwoConnected G)
    (hirr : Irreducible G) {X : Finset ℕ} (hX : X ⊆ G.Vs) (h3 : 3 ≤ X.card)
    (hconn : InducedConnected G X) {z : ℕ} (hz : IsLeafIn G X z) :
    ∃ (M' : FinGraph) (σ : freeEnds (G.pole X) ≃ freeEnds M'),
      IsKPole M' (G.bd X).card ∧ M'.Colourable ∧
      M'.Vs.card = (if (G.bd X).card % 2 = 0 then 8 else 9) ∧
      IsSnark (junction (G.pole X) M' σ) ∧ IsSimple (junction (G.pole X) M' σ) ∧
      TwoConnected (junction (G.pole X) M' σ) := by
  obtain ⟨hb, -, hg, hs, -, hcut⟩ := facts_of_twoConnected_irreducible hG h2 hirr
  obtain ⟨M', σ, hM', hcM', hcard, hsn, hsi, h2'⟩ :=
    prop_3_2 petersen_isSnark.2 hG h2 hb hg hs hcut hX h3 hconn hz
  obtain ⟨i⟩ := attachPole_iso (pole_isKPole hG.1 hX) (pole_isPoleLike hG.1.1 hX) hM' σ
  exact ⟨M', σ, hM', hcM', hcard, (Iso.isSnark_iff i).mp hsn,
    (Iso.isSimple_iff_of_isClosed hsn.1.1 i).mp hsi, (Iso.twoConnected_iff i).mp h2'⟩

/-- **Lemma 4.2.** A `2`-connected cubic graph with `2s` vertices has a balanced partition: two
sets of `s` vertices, each inducing a connected subgraph. -/
theorem lemma_4_2 {G : FinGraph} (hG : IsCubicGraph G) (h2 : TwoConnected G) {s : ℕ}
    (hs : G.Vs.card = 2 * s) :
    ∃ X ⊆ G.Vs, X.card = s ∧ InducedConnected G X ∧ InducedConnected G (G.Vs \ X) :=
  PrimitiveSnark.lemma_4_2 hG h2 hs

/-- **Proposition 4.1.** A `2`-connected irreducible snark with at least `20` vertices has a
partition `{X, Y}` of its vertices with `|X|, |Y| ≥ 10` such that each of `G[X]` and `G[Y]` is
connected, contains a cycle and has a leaf. -/
theorem proposition_4_1 {G : FinGraph} (hG : IsSnark G) (h2 : TwoConnected G)
    (hirr : Irreducible G) (h20 : 20 ≤ G.Vs.card) :
    ∃ X ⊆ G.Vs, 10 ≤ X.card ∧ 10 ≤ (G.Vs \ X).card ∧
      InducedConnected G X ∧ G.HasCycle X ∧ (∃ z, IsLeafIn G X z) ∧
      InducedConnected G (G.Vs \ X) ∧ G.HasCycle (G.Vs \ X) ∧
      ∃ z, IsLeafIn G (G.Vs \ X) z := by
  obtain ⟨hb, -, hg, hs, -, hcut⟩ := facts_of_twoConnected_irreducible hG h2 hirr
  have heven := card_Vs_even hG.1
  obtain ⟨s, hs2⟩ : ∃ s, G.Vs.card = 2 * s := ⟨G.Vs.card / 2, by omega⟩
  exact prop_4_1_of_balanced hG h2 hb hg hs hcut hs2 (by omega)
    (PrimitiveSnark.lemma_4_2 hG.1 h2 hs2)

/-- **The Blanuša snarks are dot products of two copies of the Petersen graph** (Ghebleh,
Section 2) — here by definition — and are `2`-connected bicritical snarks. -/
theorem blanusa_facts :
    IsSnark blanusa₁ ∧ IsSnark blanusa₂ ∧ blanusa₁.IsBicritical ∧ blanusa₂.IsBicritical ∧
      TwoConnected blanusa₁ ∧ TwoConnected blanusa₂ :=
  ⟨blanusa₁_isSnark, blanusa₂_isSnark, blanusa₁_isBicritical, blanusa₂_isBicritical,
    blanusa₁_twoConnected, blanusa₂_twoConnected⟩

/-- **The Petersen graph and the dumbbell graph are irreducible snarks** (Nedela–Škoviera
pp. 276 and 256); `P` is `2`-connected and `Db` is not. -/
theorem petersen_dumbbell_facts :
    IsSnark petersen ∧ Irreducible petersen ∧ TwoConnected petersen ∧
      IsSnark dumbbell ∧ Irreducible dumbbell ∧ ¬ TwoConnected dumbbell :=
  ⟨petersen_isSnark, (irreducible_iff_bicritical petersen_isSnark).mpr petersen_isBicritical,
    petersen_twoConnected, dumbbell_isSnark,
    dumbbell_primitive.1, dumbbell_not_twoConnected⟩

end Claims

end PrimitiveSnark
end GraphPuzzles
