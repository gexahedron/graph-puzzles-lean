module

public import GraphPuzzles.PrimitiveSnark.CompletionGlueProps
public import GraphPuzzles.PrimitiveSnark.CompletionHp
public import GraphPuzzles.PrimitiveSnark.CompletionClosure

@[expose] public section

/-!
# Section 3 of the paper: Lemma 3.1 and Proposition 3.2

* `lemma_3_1`: the `4`-pole `F = P − {p, q}` is colourable, and if `P` is not colourable, every
  colouring of `F` gives the two dangling edges at `q` the same colour.
* `prop_3_2`: for a leaf `z` of a connected induced subgraph `G[X]` with `|X| ≥ 3` of a simple
  snark `G` with no nontrivial cut of fewer than four edges, there is a colourable `k`-pole `M'`
  on `8` or `9` vertices (`k = |∂X|`) whose junction with `G[X]` is a simple `2`-connected snark.

The proof of Proposition 3.2 follows the paper: the graph `H'` (`Hp`, with the extra vertex `t`
if `k` is odd), the bridgeless closure `J` (Lemma 3.4, `exists_bridgeless_closure`), the
removal of digons away from `z` (Lemma 3.5, `exists_digon_closure`), and the replacement of the
two added edges at `z` by `F` (`CompletionGlueDefs`, `CompletionGlueProps`).
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph GlueData

/-- The gluing step of the proof of Proposition 3.2. -/
theorem glue (hP : ¬ petersen.Colourable) {D : GlueData} (h : GlueHyp D) :
    ∃ (M' : FinGraph) (σ : freeEnds (D.G.pole D.X) ≃ freeEnds M'),
      IsKPole M' (D.G.bd D.X).card ∧ M'.Colourable ∧
      M'.Vs.card = 8 + (if D.t ∈ D.J.Vs then 1 else 0) ∧
      IsSnark (attachPole (D.G.pole D.X) M' σ) ∧ IsSimple (attachPole (D.G.pole D.X) M' σ) ∧
      TwoConnected (attachPole (D.G.pole D.X) M' σ) := by
  obtain ⟨σ, hσ⟩ := exists_sigma h
  have hS := sameOn_attach hσ
  refine ⟨D.M', σ, ⟨M'_cubic h, ?_⟩, M'_colourable h, M'_card,
    hS.isSnark ⟨⟨Jp_closed h, Jp_cubic h⟩, Jp_not_colourable h hP⟩,
    hS.isSimple (Jp_simple h), hS.twoConnected (Jp_twoConnected h)⟩
  have := Fintype.card_congr σ
  rw [Fintype.card_coe, Fintype.card_coe] at this
  rw [← this, card_freeEnds_pole]

/-- `H'`, its closure `J` with digons only at `z` (Lemmas 3.3–3.5), and the two added edges
`g₁ = zw₁`, `g₂ = zw₂` at `z`. -/
theorem exists_closure_data {G : FinGraph} (hG : IsSnark G) (hs : IsSimple G)
    (hcut : ∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card)
    {X : Finset ℕ} (hX : X ⊆ G.Vs) (h3 : 3 ≤ X.card) (hconn : InducedConnected G X) {z : ℕ}
    (hz : IsLeafIn G X z) :
    ∃ (J : FinGraph) (g₁ g₂ w₁ w₂ : ℕ),
      GlueHyp ⟨G, J, X, z, above X, g₁, g₂, w₁, w₂, above G.Es, above G.Es + 1⟩ ∧
      (above X ∈ J.Vs ↔ (G.bd X).card % 2 = 1) := by
  have hcl : G.IsClosed := hG.1.1
  have hcub : G.IsCubic := hG.1.2
  have hbr : Bridgeless G := bridgeless_of_cuts hcl hcub hs.1 hcut
  have hk : 5 ≤ (G.bd X).card := five_le_card_bd hcl hcub hX h3 hz hcut
  -- the deficient vertices `x₁, x₂` joined to `t` when `k` is odd
  obtain ⟨x₁, x₂, od, hx, hod⟩ : ∃ (x₁ x₂ : ℕ) (od : Bool),
      XHyp G X z x₁ x₂ od ∧ (od = true ↔ (G.bd X).card % 2 = 1) := by
    by_cases hodd : (G.bd X).card % 2 = 1
    · obtain ⟨x₁, x₂, h1, h2, h3', h4, h5, h6, h7⟩ :=
        exists_two_deficient hcub hX h3 hconn hz hk
      exact ⟨x₁, x₂, true, fun _ ↦ ⟨h1, h2, h3', h4, h5, h6, h7⟩, ⟨fun _ ↦ hodd, fun _ ↦ rfl⟩⟩
    · exact ⟨z, z, false, fun h ↦ absurd h (by decide),
        ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hodd⟩⟩
  have hH : CloseHyp (Hp G X x₁ x₂ od) z := closeHyp_Hp hcub hs hbr hX h3 hconn hz hx hk hod
  -- Lemma 3.4: a bridgeless closure
  have hlab : ∀ i, above (Hp G X x₁ x₂ od).Es + i ∉ (Hp G X x₁ x₂ od).Es :=
    fun i h ↦ by have := lt_above h; omega
  obtain ⟨en₀, hc₀, hb₀⟩ := exists_bridgeless_closure hH
    (lab := fun i ↦ above (Hp G X x₁ x₂ od).Es + i) (unlab := fun a ↦ a - above (Hp G X x₁ x₂ od).Es)
    (fun i ↦ by simp) hlab
  obtain ⟨A, hA⟩ : ∃ A, A = (range ((∑ v ∈ (Hp G X x₁ x₂ od).Vs, dfc (Hp G X x₁ x₂ od) v) / 2)).image
      (fun i ↦ above (Hp G X x₁ x₂ od).Es + i) := ⟨_, rfl⟩
  rw [← hA] at hc₀ hb₀
  have hdisj : Disjoint (Hp G X x₁ x₂ od).Es A := by
    rw [hA, Finset.disjoint_left]
    intro e he he'
    obtain ⟨i, -, rfl⟩ := mem_image.mp he'
    exact hlab i he
  -- Lemma 3.5: every digon contains `z`
  obtain ⟨en, hJ, hJbr, hJdig⟩ := exists_digon_closure hH hdisj ⟨en₀, hc₀, hb₀⟩
  -- the two added edges at `z`
  have hzH : z ∈ (Hp G X x₁ x₂ od).Vs := hH.hz
  have hcard : ((clos (Hp G X x₁ x₂ od) A en).halfEdgesIn A z).card = 2 := by
    have := clos_Adeg hdisj hJ hzH
    rw [hH.deg_z] at this
    omega
  obtain ⟨p₁, p₂, hp12, hS⟩ := Finset.card_eq_two.mp hcard
  have hp₁ : p₁ ∈ (clos (Hp G X x₁ x₂ od) A en).halfEdgesIn A z := by rw [hS]; simp
  have hp₂ : p₂ ∈ (clos (Hp G X x₁ x₂ od) A en).halfEdgesIn A z := by rw [hS]; simp
  rw [mem_halfEdgesIn] at hp₁ hp₂
  have hloop := clos_noloop hH hdisj hJ
  have hJcl := clos_ends_mem hH hdisj hJ
  have hg12 : p₁.1 ≠ p₂.1 := by
    intro heq
    have hi : p₂.2 ≠ p₁.2 := fun hi ↦ hp12 (Prod.ext heq.symm hi).symm
    have hrev := fin2_eq_rev_of_ne' hi
    have e₂ := hp₂.2
    rw [← heq, hrev] at e₂
    exact ends_rev_ne (hloop p₁.1 (mem_union_right _ hp₁.1)) p₁.2 (e₂.trans hp₁.2.symm)
  have hXJ : X ⊆ (Hp G X x₁ x₂ od).Vs := fun x hx ↦ mem_Hp_Vs.mpr (Or.inl hx)
  have hEH : G.edgesIn X ⊆ (Hp G X x₁ x₂ od).Es := fun e he ↦ mem_Hp_Es.mpr (Or.inl he)
  have hAH : ∀ {e}, e ∈ A → e ∉ G.edgesIn X := fun he he' ↦
    Finset.disjoint_left.mp hdisj (hEH he') he
  have hne : ∀ {e}, e ∈ (Hp G X x₁ x₂ od).Es → ∀ {a}, a ∈ A → e ≠ a := fun he _ ha h ↦
    Finset.disjoint_left.mp hdisj he (h ▸ ha)
  have hzX : above X ≠ z := fun h ↦ above_not_mem X (h ▸ hz.1)
  have hodt : above X ∈ (Hp G X x₁ x₂ od).Vs → od = true := by
    intro ht
    rcases mem_Hp_Vs.mp ht with ht | ⟨hod', -⟩
    · exact absurd ht (above_not_mem X)
    · exact hod'
  refine ⟨clos (Hp G X x₁ x₂ od) A en, p₁.1, p₂.1,
    (clos (Hp G X x₁ x₂ od) A en).ends p₁.1 (Fin.rev p₁.2),
    (clos (Hp G X x₁ x₂ od) A en).ends p₂.1 (Fin.rev p₂.2), ?_, ?_⟩
  · exact {
      Gcub := hcub
      hX := hX
      tX := above_not_mem X
      XJ := hXJ
      JV := fun v hv ↦ (mem_Hp_Vs (G := G) (X := X) (x₁ := x₁) (x₂ := x₂) (od := od).mp hv).imp_right
        (fun h ↦ h.2)
      JE := fun e he ↦ mem_union_left _ (hEH he)
      Jends := fun e he i ↦ by
        show (clos (Hp G X x₁ x₂ od) A en).ends e i = G.ends e i
        rw [clos_ends_H hdisj (hEH he), Hp_ends_G (edgesIn_subset X he)]
      Jcl := hJcl
      Jcub := hJ.cubic
      Jloop := hloop
      Jbr := hJbr
      Jbd := fun W hW hne hWV ↦ clos_bd_nonempty hH hdisj hW hne hWV
      Jdig := hJdig
      hz := hz.1
      hzdeg := hz.2
      g12 := hg12
      g1E := mem_union_right _ hp₁.1
      g2E := mem_union_right _ hp₂.1
      g1H := hAH hp₁.1
      g2H := hAH hp₂.1
      jg1 := joins_of_idx hp₁.2 rfl
      jg2 := joins_of_idx hp₂.2 rfl
      atz := by
        intro e he heH hez
        show e = p₁.1 ∨ e = p₂.1
        obtain ⟨i, hi⟩ := hez
        rcases mem_union.mp he with he | he
        · exfalso
          rcases mem_Hp_Es.mp he with he' | ⟨hod', he'⟩
          · exact heH he'
          · obtain ⟨-, -, -, hx₁z, hx₂z, -⟩ := hx hod'
            have hi' : (Hp G X x₁ x₂ od).ends e i = z := by
              rw [← clos_ends_H hdisj he]; exact hi
            rcases he' with rfl | rfl
            · rw [Hp_ends_ε₁] at hi'
              split_ifs at hi'
              · exact hzX hi'
              · exact hx₁z hi'
            · rw [Hp_ends_ε₂] at hi'
              split_ifs at hi'
              · exact hzX hi'
              · exact hx₂z hi'
        · have hm : (e, i) ∈ (clos (Hp G X x₁ x₂ od) A en).halfEdgesIn A z :=
            mem_halfEdgesIn.mpr ⟨he, hi⟩
          rw [hS, mem_insert, mem_singleton] at hm
          rcases hm with hm | hm
          · exact Or.inl (congrArg Prod.fst hm)
          · exact Or.inr (congrArg Prod.fst hm)
      heps := by
        intro ht
        have hod' := hodt ht
        have h1 : above G.Es ∈ (Hp G X x₁ x₂ od).Es :=
          mem_Hp_Es.mpr (Or.inr ⟨hod', Or.inl rfl⟩)
        have h2 : above G.Es + 1 ∈ (Hp G X x₁ x₂ od).Es :=
          mem_Hp_Es.mpr (Or.inr ⟨hod', Or.inr rfl⟩)
        have hnE : ∀ {e}, e ∈ G.edgesIn X → e < above G.Es := fun he ↦
          lt_above (edgesIn_subset X he)
        have hq1 : above G.Es ∉ G.edgesIn X := fun h' ↦ by have := hnE h'; omega
        have hq2 : above G.Es + 1 ∉ G.edgesIn X := fun h' ↦ by have := hnE h'; omega
        refine ⟨mem_qEs.mpr ⟨mem_union_left _ h1, hq1, hne h1 hp₁.1, hne h1 hp₂.1⟩,
          mem_qEs.mpr ⟨mem_union_left _ h2, hq2, hne h2 hp₁.1, hne h2 hp₂.1⟩,
          (by show above G.Es ≠ above G.Es + 1; omega), ?_, ?_⟩
        · show (clos (Hp G X x₁ x₂ od) A en).ends (above G.Es) 0 = above X
          rw [clos_ends_H hdisj h1, Hp_ends_ε₁, ite_eq_left rfl]
        · show (clos (Hp G X x₁ x₂ od) A en).ends (above G.Es + 1) 0 = above X
          rw [clos_ends_H hdisj h2, Hp_ends_ε₂, ite_eq_left rfl] }
  · show above X ∈ (Hp G X x₁ x₂ od).Vs ↔ _
    rw [← hod]
    exact ⟨hodt, fun h' ↦ mem_Hp_Vs.mpr (Or.inr ⟨h', rfl⟩)⟩

end CompletionAux

open CompletionAux

/-- **Lemma 3.1** (Nedela–Škoviera), with `p = u₀ = 0`, `q = u₁ = 1`: the dangling edges of `F`
at `q` are the Petersen edges `1 = u₁u₂` and `6 = u₁v₁`. -/
theorem lemma_3_1 (hP : ¬ petersen.Colourable) :
    (petersen.pole (petersen.Vs \ {0, 1})).Colourable ∧
      ∀ c, (petersen.pole (petersen.Vs \ {0, 1})).IsColouring c → c 1 = c 6 :=
  ⟨poleF_colourable, fun _ hc ↦ poleF_colour_eq hP hc⟩

set_option linter.unusedVariables false in
/-- **Proposition 3.2.**  The hypotheses `h2`, `hb`, `hg` of the contract are not needed. -/
theorem prop_3_2 (hP : ¬ petersen.Colourable) {G : FinGraph} (hG : IsSnark G) (h2 : TwoConnected G)
    (hb : G.IsBicritical) (hg : G.Girth5) (hs : IsSimple G)
    (hcut : ∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card)
    {X : Finset ℕ} (hX : X ⊆ G.Vs) (h3 : 3 ≤ X.card) (hconn : InducedConnected G X) {z : ℕ}
    (hz : IsLeafIn G X z) :
    ∃ (M' : FinGraph) (σ : freeEnds (G.pole X) ≃ freeEnds M'),
      IsKPole M' (G.bd X).card ∧ M'.Colourable ∧
      M'.Vs.card = (if (G.bd X).card % 2 = 0 then 8 else 9) ∧
      IsSnark (attachPole (G.pole X) M' σ) ∧ IsSimple (attachPole (G.pole X) M' σ) ∧
      TwoConnected (attachPole (G.pole X) M' σ) := by
  obtain ⟨J, g₁, g₂, w₁, w₂, h, ht⟩ := exists_closure_data hG hs hcut hX h3 hconn hz
  obtain ⟨M', σ, hK, hC, hV, hSn, hSi, hT⟩ := glue hP h
  refine ⟨M', σ, hK, hC, ?_, hSn, hSi, hT⟩
  rw [hV]
  show 8 + (if above X ∈ J.Vs then 1 else 0) = _
  by_cases hk : (G.bd X).card % 2 = 0
  · rw [ite_eq_right (fun h' ↦ by have := ht.mp h'; omega), ite_eq_left hk]
  · rw [ite_eq_left (ht.mpr (by omega)), ite_eq_right hk]

end PrimitiveSnark
end GraphPuzzles
