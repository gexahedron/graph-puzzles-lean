module

public import GraphPuzzles.PrimitiveSnark.CompletionClosure
public import GraphPuzzles.PrimitiveSnark.CompletionBasic

@[expose] public section

/-!
# The graph `H'` (proof of Proposition 3.2, first part)

`H = G[X]` with a leaf `z`; `k = |δ(X)|`.  We prove `k ≥ 5`, choose `x₁ ≠ x₂` of positive
deficiency other than `z` when `k` is odd, and define `H'` (`Hp`): `H` itself if `k` is even,
and `H` plus a new vertex `t = above X` joined to `x₁` and `x₂` by the new edges
`above G.Es` and `above G.Es + 1` if `k` is odd.  `closeHyp_Hp` collects the facts used in
Lemmas 3.3–3.5: `H'` is closed, simple, connected, of degrees `1, 2, 3`, `z` is a leaf, the
total deficiency is `k` or `k - 1`, and (Lemma 3.3, in cut form) every set left by exactly one
edge of `H'` contains a vertex of positive deficiency.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

/-- A label larger than every element of `S`. -/
def above (S : Finset ℕ) : ℕ := S.sup id + 1

theorem lt_above {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x < above S := by
  have : x ≤ S.sup id := Finset.le_sup (f := id) hx
  unfold above; omega

theorem above_not_mem (S : Finset ℕ) : above S ∉ S := fun h ↦ lt_irrefl _ (lt_above h)

/-! ## Facts on `H = G[X]` -/

section HFacts

variable {G : FinGraph} {X : Finset ℕ}

theorem one_le_degIn_of_conn (hconn : InducedConnected G X) (h2 : 2 ≤ X.card) {v : ℕ}
    (hv : v ∈ X) : 1 ≤ G.degIn (G.edgesIn X) v := by
  have hne : ({v} : Finset ℕ) ≠ X := by
    intro h; rw [← h, Finset.card_singleton] at h2; omega
  obtain ⟨e, he, hcr⟩ := hconn.2 {v} (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v) hne
  rw [Finset.mem_singleton, Finset.mem_singleton] at hcr
  by_cases h0 : G.ends e 0 = v
  · have := degIn_pos_of (Γ := G) (i := 0) he; rw [h0] at this; omega
  · have h1 : G.ends e 1 = v := by tauto
    have := degIn_pos_of (Γ := G) (i := 1) he; rw [h1] at this; omega

theorem sum_degIn_bd (X : Finset ℕ) : ∑ v ∈ X, G.degIn (G.bd X) v = (G.bd X).card := by
  rw [sum_degIn_eq, Finset.sum_congr rfl (fun e he ↦ endsIn_of_mem_bd he)]
  simp

theorem degIn_bd_eq (hcub : G.IsCubic) (hX : X ⊆ G.Vs) {v : ℕ} (hv : v ∈ X) :
    G.degIn (G.bd X) v = 3 - G.degIn (G.edgesIn X) v := by
  have := degIn_edgesIn_add_bd (Γ := G) hv
  rw [hcub v (hX hv)] at this
  omega

/-- `k ≥ 5`: the set `X \ {z}` is left by `k - 1 ≥ 4` edges. -/
theorem five_le_card_bd (hcl : G.IsClosed) (hcub : G.IsCubic) (hX : X ⊆ G.Vs) (h3 : 3 ≤ X.card) {z : ℕ}
    (hz : IsLeafIn G X z)
    (hcut : ∀ S ⊆ G.Vs, 2 ≤ S.card → 2 ≤ (G.Vs \ S).card → 4 ≤ (G.bd S).card) :
    5 ≤ (G.bd X).card := by
  set S := X.erase z with hS
  have hSX : S ⊆ X := Finset.erase_subset z X
  have hSV : S ⊆ G.Vs := hSX.trans hX
  have hcS : S.card + 1 = X.card := Finset.card_erase_add_one hz.1
  -- a neighbour of `z` outside `X`
  have hbz : 0 < G.degIn (G.bd X) z := by
    rw [degIn_bd_eq hcub hX hz.1, hz.2]; omega
  obtain ⟨⟨e, i⟩, hei⟩ := Finset.card_pos.mp hbz
  obtain ⟨heb, hez⟩ := mem_halfEdgesIn.mp hei
  simp only at heb hez
  have hu : G.ends e (Fin.rev i) ∉ X := by
    have hb := (mem_bd.mp heb).2
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · rw [hez] at hb; intro h; exact hb ⟨fun _ ↦ h, fun _ ↦ hz.1⟩
    · rw [hez] at hb; intro h; exact hb ⟨fun _ ↦ hz.1, fun _ ↦ h⟩
  have hC : 2 ≤ (G.Vs \ S).card := by
    have hsub : ({z, G.ends e (Fin.rev i)} : Finset ℕ) ⊆ G.Vs \ S := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hX hz.1, by simp [hS]⟩
      · exact Finset.mem_sdiff.mpr ⟨hcl e (bd_subset X heb) _, fun h ↦ hu (hSX h)⟩
    have hne : z ≠ G.ends e (Fin.rev i) := fun h ↦ hu (h ▸ hz.1)
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  have h4 := hcut S hSV (by omega) hC
  -- `|E(X)| = |E(S)| + 1`
  have hdz : (G.halfEdgesIn (G.edgesIn X) z).card = 1 := hz.2
  obtain ⟨⟨e₀, i₀⟩, he₀⟩ := Finset.card_eq_one.mp hdz
  have he₀m : (e₀, i₀) ∈ G.halfEdgesIn (G.edgesIn X) z := by rw [he₀]; simp
  obtain ⟨he₀X, he₀z⟩ := mem_halfEdgesIn.mp he₀m
  simp only at he₀X he₀z
  have hEX : G.edgesIn X = insert e₀ (G.edgesIn S) := by
    ext f
    rw [Finset.mem_insert]
    constructor
    · intro hf
      by_cases hfz : ∃ j, G.ends f j = z
      · obtain ⟨j, hj⟩ := hfz
        have : (f, j) ∈ G.halfEdgesIn (G.edgesIn X) z := mem_halfEdgesIn.mpr ⟨hf, hj⟩
        rw [he₀, Finset.mem_singleton] at this
        exact Or.inl (congrArg Prod.fst this)
      · push Not at hfz
        refine Or.inr (mem_edgesIn.mpr ⟨(mem_edgesIn.mp hf).1, fun j ↦ ?_⟩)
        exact Finset.mem_erase.mpr ⟨hfz j, (mem_edgesIn.mp hf).2 j⟩
    · rintro (rfl | hf)
      · exact he₀X
      · exact edgesIn_mono hSX hf
  have he₀S : e₀ ∉ G.edgesIn S := by
    intro h
    have := (mem_edgesIn.mp h).2 i₀
    rw [he₀z] at this
    simp [hS] at this
  have hcE : (G.edgesIn X).card = (G.edgesIn S).card + 1 := by
    rw [hEX, Finset.card_insert_of_notMem he₀S]
  have hhX := three_mul_card_eq hcub hX
  have hhS := three_mul_card_eq hcub hSV
  omega

/-- Two vertices of positive deficiency other than `z`. -/
theorem exists_two_deficient (hcub : G.IsCubic) (hX : X ⊆ G.Vs) (h3 : 3 ≤ X.card)
    (hconn : InducedConnected G X) {z : ℕ} (hz : IsLeafIn G X z) (hk : 5 ≤ (G.bd X).card) :
    ∃ x₁ x₂, x₁ ∈ X ∧ x₂ ∈ X ∧ x₁ ≠ x₂ ∧ x₁ ≠ z ∧ x₂ ≠ z ∧
      G.degIn (G.edgesIn X) x₁ < 3 ∧ G.degIn (G.edgesIn X) x₂ < 3 := by
  set D := (X.erase z).filter fun v ↦ 0 < G.degIn (G.bd X) v with hD
  have hle2 : ∀ v ∈ X, G.degIn (G.bd X) v ≤ 2 := by
    intro v hv
    rw [degIn_bd_eq hcub hX hv]
    have := one_le_degIn_of_conn hconn (by omega) hv
    omega
  have hsumX := sum_degIn_bd (G := G) X
  have hz2 : G.degIn (G.bd X) z = 2 := by rw [degIn_bd_eq hcub hX hz.1, hz.2]
  have hsplit := Finset.add_sum_erase X (fun v ↦ G.degIn (G.bd X) v) hz.1
  have hsumD : ∑ v ∈ X.erase z, G.degIn (G.bd X) v = ∑ v ∈ D, G.degIn (G.bd X) v := by
    rw [hD, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs with h
    · rfl
    · omega
  have hDle : ∑ v ∈ D, G.degIn (G.bd X) v ≤ 2 * D.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro v hv
    exact hle2 v (Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1)
  have hD2 : 1 < D.card := by omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hD2
  have m₁ := Finset.mem_filter.mp hx₁
  have m₂ := Finset.mem_filter.mp hx₂
  have hx₁X := Finset.mem_of_mem_erase m₁.1
  have hx₂X := Finset.mem_of_mem_erase m₂.1
  refine ⟨x₁, x₂, hx₁X, hx₂X, hne, Finset.ne_of_mem_erase m₁.1, Finset.ne_of_mem_erase m₂.1,
    ?_, ?_⟩
  · have := m₁.2; rw [degIn_bd_eq hcub hX hx₁X] at this; omega
  · have := m₂.2; rw [degIn_bd_eq hcub hX hx₂X] at this; omega

end HFacts

/-! ## The graph `H'` -/

section Hp

variable (G : FinGraph) (X : Finset ℕ) (x₁ x₂ : ℕ) (od : Bool)

/-- The graph `H'`: `H = G[X]`, plus (if `od`) a vertex `above X` joined to `x₁` and `x₂` by
the edges `above G.Es` and `above G.Es + 1`. -/
def Hp : FinGraph where
  Vs := X ∪ (if od then {above X} else ∅)
  Es := G.edgesIn X ∪ (if od then {above G.Es, above G.Es + 1} else ∅)
  ends e i :=
    if e = above G.Es then (if i = 0 then above X else x₁)
    else if e = above G.Es + 1 then (if i = 0 then above X else x₂) else G.ends e i

theorem Hp_Vs : (Hp G X x₁ x₂ od).Vs = X ∪ (if od then {above X} else ∅) := rfl

theorem Hp_Es :
    (Hp G X x₁ x₂ od).Es = G.edgesIn X ∪ (if od then {above G.Es, above G.Es + 1} else ∅) := rfl

variable {G X x₁ x₂ od}

theorem Hp_ends_G {e : ℕ} (he : e ∈ G.Es) (i : Fin 2) :
    (Hp G X x₁ x₂ od).ends e i = G.ends e i := by
  have h1 := lt_above he
  show (if e = above G.Es then _ else if e = above G.Es + 1 then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Hp_ends_ε₁ (i : Fin 2) :
    (Hp G X x₁ x₂ od).ends (above G.Es) i = if i = 0 then above X else x₁ := by
  show (if above G.Es = above G.Es then _ else _) = _
  rw [ite_eq_left rfl]

theorem Hp_ends_ε₂ (i : Fin 2) :
    (Hp G X x₁ x₂ od).ends (above G.Es + 1) i = if i = 0 then above X else x₂ := by
  show (if above G.Es + 1 = above G.Es then _ else if above G.Es + 1 = above G.Es + 1 then _
    else _) = _
  rw [ite_eq_right (by omega), ite_eq_left rfl]

theorem mem_Hp_Vs {v : ℕ} : v ∈ (Hp G X x₁ x₂ od).Vs ↔ v ∈ X ∨ (od = true ∧ v = above X) := by
  rw [Hp_Vs]
  cases od
  · simp
  · simp; tauto

theorem mem_Hp_Es {e : ℕ} : e ∈ (Hp G X x₁ x₂ od).Es ↔
    e ∈ G.edgesIn X ∨ (od = true ∧ (e = above G.Es ∨ e = above G.Es + 1)) := by
  rw [Hp_Es]
  cases od
  · simp
  · simp; tauto

theorem disjoint_edgesIn_new :
    Disjoint (G.edgesIn X) ({above G.Es, above G.Es + 1} : Finset ℕ) := by
  rw [Finset.disjoint_left]
  intro e he he'
  have := lt_above (edgesIn_subset X he)
  rw [Finset.mem_insert, Finset.mem_singleton] at he'
  omega

theorem Hp_degIn_H (v : ℕ) :
    (Hp G X x₁ x₂ od).degIn (G.edgesIn X) v = G.degIn (G.edgesIn X) v :=
  degIn_congr (fun _ he i ↦ Hp_ends_G (edgesIn_subset X he) i) v

theorem Hp_deg (v : ℕ) : (Hp G X x₁ x₂ od).deg v = G.degIn (G.edgesIn X) v +
    (if od then ((if above X = v then 1 else 0) + (if x₁ = v then 1 else 0)) +
      ((if above X = v then 1 else 0) + (if x₂ = v then 1 else 0)) else 0) := by
  unfold deg
  rw [Hp_Es]
  cases od
  · simp only [Bool.false_eq_true, ite_false, Finset.union_empty, add_zero]
    exact Hp_degIn_H v
  · simp only [ite_true]
    rw [degIn_union_of_disjoint disjoint_edgesIn_new, Hp_degIn_H,
      degIn_pair _ (by omega : above G.Es ≠ above G.Es + 1), Hp_ends_ε₁, Hp_ends_ε₁, Hp_ends_ε₂,
      Hp_ends_ε₂]
    simp

theorem Hp_deg_X {v : ℕ} (hv : v ∈ X) : (Hp G X x₁ x₂ od).deg v = G.degIn (G.edgesIn X) v +
    (if od then (if x₁ = v then 1 else 0) + (if x₂ = v then 1 else 0) else 0) := by
  rw [Hp_deg]
  have ht : above X ≠ v := fun h ↦ above_not_mem X (h ▸ hv)
  cases od <;> simp [ht]

theorem Hp_deg_t (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    (Hp G X x₁ x₂ true).deg (above X) = 2 := by
  rw [Hp_deg]
  have h1 : x₁ ≠ above X := fun h ↦ above_not_mem X (h ▸ hx₁)
  have h2 : x₂ ≠ above X := fun h ↦ above_not_mem X (h ▸ hx₂)
  have h0 : G.degIn (G.edgesIn X) (above X) = 0 := by
    rw [degIn_eq_zero_iff]
    intro e he i h
    exact above_not_mem X (h ▸ (mem_edgesIn.mp he).2 i)
  simp [h0, h1, h2]

/-- The hypotheses on `x₁` and `x₂`. -/
def XHyp (G : FinGraph) (X : Finset ℕ) (z x₁ x₂ : ℕ) (od : Bool) : Prop :=
  od = true → x₁ ∈ X ∧ x₂ ∈ X ∧ x₁ ≠ x₂ ∧ x₁ ≠ z ∧ x₂ ≠ z ∧
    G.degIn (G.edgesIn X) x₁ < 3 ∧ G.degIn (G.edgesIn X) x₂ < 3

theorem Hp_closed {z : ℕ} (hx : XHyp G X z x₁ x₂ od) : (Hp G X x₁ x₂ od).IsClosed := by
  intro e he i
  rcases mem_Hp_Es.mp he with he | ⟨hod, he⟩
  · rw [Hp_ends_G (edgesIn_subset X he)]
    exact mem_Hp_Vs.mpr (Or.inl ((mem_edgesIn.mp he).2 i))
  · obtain ⟨h1, h2, -⟩ := hx hod
    have ht : above X ∈ (Hp G X x₁ x₂ od).Vs := mem_Hp_Vs.mpr (Or.inr ⟨hod, rfl⟩)
    rcases he with rfl | rfl
    · rw [Hp_ends_ε₁]; split_ifs
      · exact ht
      · exact mem_Hp_Vs.mpr (Or.inl h1)
    · rw [Hp_ends_ε₂]; split_ifs
      · exact ht
      · exact mem_Hp_Vs.mpr (Or.inl h2)

theorem Hp_simple {z : ℕ} (hs : IsSimple G) (hx : XHyp G X z x₁ x₂ od) :
    IsSimple (Hp G X x₁ x₂ od) := by
  have hnew : ∀ e ∈ (Hp G X x₁ x₂ od).Es, e ∉ G.edgesIn X →
      od = true ∧ (Hp G X x₁ x₂ od).ends e 0 = above X ∧
        (Hp G X x₁ x₂ od).ends e 1 ∈ X ∧ (e = above G.Es ∨ e = above G.Es + 1) := by
    intro e he heX
    rcases mem_Hp_Es.mp he with he | ⟨hod, he⟩
    · exact absurd he heX
    · obtain ⟨h1, h2, -⟩ := hx hod
      refine ⟨hod, ?_, ?_, he⟩ <;> rcases he with rfl | rfl
      · rw [Hp_ends_ε₁]; rfl
      · rw [Hp_ends_ε₂]; rfl
      · rw [Hp_ends_ε₁]; exact h1
      · rw [Hp_ends_ε₂]; exact h2
  have hold : ∀ e ∈ G.edgesIn X, ∀ i, (Hp G X x₁ x₂ od).ends e i ∈ X := by
    intro e he i
    rw [Hp_ends_G (edgesIn_subset X he)]
    exact (mem_edgesIn.mp he).2 i
  refine ⟨fun e he ↦ ?_, fun e he f hf hef ↦ ?_⟩
  · by_cases heX : e ∈ G.edgesIn X
    · rw [Hp_ends_G (edgesIn_subset X heX), Hp_ends_G (edgesIn_subset X heX)]
      exact hs.1 e (edgesIn_subset X heX)
    · obtain ⟨-, h0, h1, -⟩ := hnew e he heX
      rw [h0]
      exact fun h ↦ above_not_mem X (h ▸ h1)
  · by_cases heX : e ∈ G.edgesIn X <;> by_cases hfX : f ∈ G.edgesIn X
    · rw [Hp_ends_G (edgesIn_subset X heX), Hp_ends_G (edgesIn_subset X heX),
        Hp_ends_G (edgesIn_subset X hfX), Hp_ends_G (edgesIn_subset X hfX)]
      exact hs.2 e (edgesIn_subset X heX) f (edgesIn_subset X hfX) hef
    · obtain ⟨-, h0, -, -⟩ := hnew f hf hfX
      have a0 := hold e heX 0
      have a1 := hold e heX 1
      rw [h0]
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact above_not_mem X (h ▸ a0)
      · exact above_not_mem X (h ▸ a1)
    · obtain ⟨-, h0, -, -⟩ := hnew e he heX
      have a0 := hold f hfX 0
      have a1 := hold f hfX 1
      rw [h0]
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact above_not_mem X (h ▸ a0)
      · exact above_not_mem X (h ▸ a1)
    · obtain ⟨hod, -, -, he'⟩ := hnew e he heX
      obtain ⟨-, -, -, hf'⟩ := hnew f hf hfX
      obtain ⟨h1, h2, h12, -⟩ := hx hod
      have ht1 : x₁ ≠ above X := fun h ↦ above_not_mem X (h ▸ h1)
      have ht2 : x₂ ≠ above X := fun h ↦ above_not_mem X (h ▸ h2)
      rcases he' with rfl | rfl <;> rcases hf' with rfl | rfl
      · exact absurd rfl hef
      · rw [Hp_ends_ε₁, Hp_ends_ε₁, Hp_ends_ε₂, Hp_ends_ε₂]
        simp [h12, ht1, Ne.symm ht2]
      · rw [Hp_ends_ε₁, Hp_ends_ε₁, Hp_ends_ε₂, Hp_ends_ε₂]
        simp [Ne.symm h12, ht2, Ne.symm ht1]
      · exact absurd rfl hef

theorem Hp_conn {z : ℕ} (hx : XHyp G X z x₁ x₂ od) (hconn : InducedConnected G X) :
    InducedConnected (Hp G X x₁ x₂ od) (Hp G X x₁ x₂ od).Vs := by
  refine ⟨?_, fun Y hY hne hYV ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hconn.1
    exact ⟨v, mem_Hp_Vs.mpr (Or.inl hv)⟩
  · rw [edgesIn_Vs_of_closed (Hp_closed hx)]
    by_cases h1 : (Y ∩ X).Nonempty ∧ Y ∩ X ≠ X
    · obtain ⟨e, he, hcr⟩ := hconn.2 (Y ∩ X) Finset.inter_subset_right h1.1 h1.2
      have he' := edgesIn_subset X he
      refine ⟨e, mem_Hp_Es.mpr (Or.inl he), ?_⟩
      rw [Hp_ends_G he', Hp_ends_G he']
      have a0 := (mem_edgesIn.mp he).2 0
      have a1 := (mem_edgesIn.mp he).2 1
      simp only [Finset.mem_inter, a0, a1, and_true] at hcr
      exact hcr
    · -- `Y` misses `X` or contains it: then `t` is in exactly one of `Y` and its complement
      have hodY : od = true ∧ (above X ∈ Y ↔ ¬ (X ⊆ Y)) ∧ (X ⊆ Y ∨ Disjoint Y X) := by
        by_cases hne' : (Y ∩ X).Nonempty
        · have hYX : Y ∩ X = X := by tauto
          have hXY : X ⊆ Y := fun v hv ↦ (Finset.mem_inter.mp (hYX.symm ▸ hv)).1
          cases od
          · exfalso
            apply hYV
            apply Finset.Subset.antisymm hY
            intro v hv
            rcases mem_Hp_Vs.mp hv with hv | ⟨h, -⟩
            · exact hXY hv
            · exact absurd h (by decide)
          · refine ⟨rfl, ?_, Or.inl hXY⟩
            simp only [hXY, not_true_eq_false, iff_false]
            intro ht
            apply hYV
            apply Finset.Subset.antisymm hY
            intro v hv
            rcases mem_Hp_Vs.mp hv with hv | ⟨-, rfl⟩
            · exact hXY hv
            · exact ht
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'
          have hdisj : Disjoint Y X := Finset.disjoint_iff_inter_eq_empty.mpr hne'
          obtain ⟨y, hy⟩ := hne
          rcases mem_Hp_Vs.mp (hY hy) with hyX | ⟨hod, rfl⟩
          · exact absurd hyX (Finset.disjoint_left.mp hdisj hy)
          · refine ⟨hod, ⟨fun _ hXY ↦ ?_, fun _ ↦ hy⟩, Or.inr hdisj⟩
            obtain ⟨v, hv⟩ := hconn.1
            exact Finset.disjoint_left.mp hdisj (hXY hv) hv
      obtain ⟨hod, ht, hcases⟩ := hodY
      obtain ⟨h1, -⟩ := hx hod
      refine ⟨above G.Es, mem_Hp_Es.mpr (Or.inr ⟨hod, Or.inl rfl⟩), ?_⟩
      rw [Hp_ends_ε₁, Hp_ends_ε₁]
      simp only [ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
      rcases hcases with hXY | hdisj
      · rw [ht]; simp [hXY, hXY h1]
      · have : x₁ ∉ Y := fun h ↦ Finset.disjoint_left.mp hdisj h h1
        have ht' : above X ∈ Y := ht.mpr (fun hXY ↦ this (hXY h1))
        simp [this, ht']

/-- **Lemma 3.3** (cut form). -/
theorem Hp_bridge_def {z : ℕ} (hcub : G.IsCubic) (hbr : Bridgeless G) (hX : X ⊆ G.Vs)
    (hx : XHyp G X z x₁ x₂ od) (hle : ∀ v ∈ (Hp G X x₁ x₂ od).Vs, (Hp G X x₁ x₂ od).deg v ≤ 3)
    (Y : Finset ℕ) (hY : Y ⊆ (Hp G X x₁ x₂ od).Vs) (h1 : ((Hp G X x₁ x₂ od).bd Y).card = 1) :
    ∃ v ∈ Y, (Hp G X x₁ x₂ od).deg v < 3 := by
  by_contra hall
  push Not at hall
  have hYX : Y ⊆ X := by
    intro v hv
    rcases mem_Hp_Vs.mp (hY hv) with hv' | ⟨hod, rfl⟩
    · exact hv'
    · obtain ⟨hx1, hx2, -⟩ := hx hod
      have := hall _ hv
      subst hod
      rw [Hp_deg_t hx1 hx2] at this
      omega
  have hYV : Y ⊆ G.Vs := hYX.trans hX
  have hE : G.edgesIn Y = (Hp G X x₁ x₂ od).edgesIn Y := by
    ext e
    rw [mem_edgesIn, mem_edgesIn]
    constructor
    · rintro ⟨he, hY'⟩
      have heX : e ∈ G.edgesIn X := mem_edgesIn.mpr ⟨he, fun i ↦ hYX (hY' i)⟩
      refine ⟨mem_Hp_Es.mpr (Or.inl heX), fun i ↦ ?_⟩
      rw [Hp_ends_G he]; exact hY' i
    · rintro ⟨he, hY'⟩
      rcases mem_Hp_Es.mp he with heX | ⟨-, he'⟩
      · have he'' := edgesIn_subset X heX
        refine ⟨he'', fun i ↦ ?_⟩
        rw [← Hp_ends_G (X := X) (x₁ := x₁) (x₂ := x₂) (od := od) he'']
        exact hY' i
      · exfalso
        have := hY' 0
        rcases he' with rfl | rfl
        · rw [Hp_ends_ε₁] at this; exact above_not_mem X (hYX this)
        · rw [Hp_ends_ε₂] at this; exact above_not_mem X (hYX this)
  have hG := three_mul_card_eq hcub hYV
  have hH := sum_deg_eq (Γ := Hp G X x₁ x₂ od) Y
  have hsum : ∑ v ∈ Y, (Hp G X x₁ x₂ od).deg v = 3 * Y.card := by
    rw [Finset.sum_congr rfl (fun v hv ↦ le_antisymm (hle v (hY hv)) (hall v hv)),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hE] at hH
  exact hbr Y hYV (by omega)

theorem Hp_sum_dfc {z : ℕ} (hcub : G.IsCubic) (hX : X ⊆ G.Vs) (hx : XHyp G X z x₁ x₂ od)
    (hle : ∀ v ∈ (Hp G X x₁ x₂ od).Vs, (Hp G X x₁ x₂ od).deg v ≤ 3) :
    ∑ v ∈ (Hp G X x₁ x₂ od).Vs, dfc (Hp G X x₁ x₂ od) v + (if od then 1 else 0) =
      (G.bd X).card := by
  have hcl := Hp_closed hx
  have hadd : ∑ v ∈ (Hp G X x₁ x₂ od).Vs, dfc (Hp G X x₁ x₂ od) v +
      ∑ v ∈ (Hp G X x₁ x₂ od).Vs, (Hp G X x₁ x₂ od).deg v = 3 * (Hp G X x₁ x₂ od).Vs.card := by
    rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    unfold dfc
    have := hle v hv
    omega
  have hH := sum_deg_eq (Γ := Hp G X x₁ x₂ od) (Hp G X x₁ x₂ od).Vs
  rw [edgesIn_Vs_of_closed hcl] at hH
  have hbd : (Hp G X x₁ x₂ od).bd (Hp G X x₁ x₂ od).Vs = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_bd] at he
    exact he.2 ⟨fun _ ↦ hcl e he.1 1, fun _ ↦ hcl e he.1 0⟩
  rw [hbd, Finset.card_empty, add_zero] at hH
  have hG := three_mul_card_eq hcub hX
  cases od
  · have hV : (Hp G X x₁ x₂ false).Vs = X := by rw [Hp_Vs]; simp
    have hEs : (Hp G X x₁ x₂ false).Es = G.edgesIn X := by rw [Hp_Es]; simp
    rw [hV] at hadd hH ⊢
    rw [hEs] at hH
    simp only [Bool.false_eq_true, ite_false, add_zero]
    omega
  · obtain ⟨h1, -⟩ := hx rfl
    have hV : (Hp G X x₁ x₂ true).Vs.card = X.card + 1 := by
      rw [Hp_Vs]; simp only [ite_true]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (above_not_mem X)),
        Finset.card_singleton]
    have hEs : (Hp G X x₁ x₂ true).Es.card = (G.edgesIn X).card + 2 := by
      rw [Hp_Es]; simp only [ite_true]
      rw [Finset.card_union_of_disjoint disjoint_edgesIn_new, Finset.card_pair (by omega)]
    rw [hV] at hadd
    rw [hEs] at hH
    simp only [ite_true]
    omega

/-- The hypotheses of Lemmas 3.3–3.5 for `H'`. -/
theorem closeHyp_Hp {z : ℕ} (hcub : G.IsCubic) (hs : IsSimple G)
    (hbr : Bridgeless G) (hX : X ⊆ G.Vs) (h3 : 3 ≤ X.card) (hconn : InducedConnected G X)
    (hz : IsLeafIn G X z) (hx : XHyp G X z x₁ x₂ od) (hk : 5 ≤ (G.bd X).card)
    (hod : od = true ↔ (G.bd X).card % 2 = 1) : CloseHyp (Hp G X x₁ x₂ od) z := by
  have hleX : ∀ v ∈ X, (Hp G X x₁ x₂ od).deg v ≤ 3 := by
    intro v hv
    rw [Hp_deg_X hv]
    have hG : G.degIn (G.edgesIn X) v ≤ 3 := by
      have := degIn_le_deg (Γ := G) (G.edgesIn X) (edgesIn_subset X) v
      rw [show G.deg v = 3 from hcub v (hX hv)] at this
      exact this
    cases od
    · simp only [Bool.false_eq_true, ite_false, add_zero]; exact hG
    · obtain ⟨-, -, h12, -, -, d1, d2⟩ := hx rfl
      simp only [ite_true]
      by_cases e1 : x₁ = v <;> by_cases e2 : x₂ = v
      · exact absurd (e1.trans e2.symm) h12
      · subst e1; simp only [ite_true, ite_eq_right e2]; omega
      · subst e2; simp only [ite_true, ite_eq_right e1]; omega
      · simp only [ite_eq_right e1, ite_eq_right e2]; omega
  have hle : ∀ v ∈ (Hp G X x₁ x₂ od).Vs, (Hp G X x₁ x₂ od).deg v ≤ 3 := by
    intro v hv
    rcases mem_Hp_Vs.mp hv with hv | ⟨hod', rfl⟩
    · exact hleX v hv
    · obtain ⟨h1, h2, -⟩ := hx hod'
      subst hod'
      rw [Hp_deg_t h1 h2]; omega
  have hsum := Hp_sum_dfc hcub hX hx hle
  refine ⟨Hp_closed hx, Hp_simple hs hx, Hp_conn hx hconn, hle, ?_, mem_Hp_Vs.mpr (Or.inl hz.1),
    ?_, Hp_bridge_def hcub hbr hX hx hle, ?_, ?_⟩
  · intro v hv
    rcases mem_Hp_Vs.mp hv with hv | ⟨hod', rfl⟩
    · rw [Hp_deg_X hv]
      have := one_le_degIn_of_conn hconn (by omega) hv
      omega
    · obtain ⟨h1, h2, -⟩ := hx hod'
      subst hod'
      rw [Hp_deg_t h1 h2]; omega
  · rw [Hp_deg_X hz.1, hz.2]
    cases od
    · rfl
    · obtain ⟨-, -, -, hz1, hz2, -⟩ := hx rfl
      simp [hz1, hz2]
  · cases od
    · simp only [Bool.false_eq_true, ite_false, add_zero] at hsum
      have : ¬ (G.bd X).card % 2 = 1 := fun h ↦ absurd (hod.mpr h) (by decide)
      rw [hsum]
      exact Nat.even_iff.mpr (by omega)
    · simp only [ite_true] at hsum
      have := hod.mp rfl
      exact Nat.even_iff.mpr (by omega)
  · cases od <;> simp at hsum <;> omega

end Hp

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
