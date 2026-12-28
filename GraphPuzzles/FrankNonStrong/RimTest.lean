module

public import GraphPuzzles.FrankNonStrong.RimPath
public import GraphPuzzles.FrankPermutation.FFlowMain

@[expose] public section

/-!
# The Hamilton path test: the two assignments

Lemma 5.2 of *Graph Puzzles IV.10*.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- Reverse a circulation on a component, so that one edge has a prescribed value at its end. -/
theorem orient (hs : G.IsSimple) {S : Finset E} {F : E → ℤ} (hF : IsSigns S F)
    (hd : ∀ v, divergence G F v = 0) {K : Finset V} (hK : ∀ e ∈ S, ¬ Crosses G K e) {e : E}
    (he : e ∈ S) {a : V} (ha : a ∈ K) (hea : AtVertex G e a) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    ∃ F', IsSigns S F' ∧ (∀ v, divergence G F' v = 0) ∧ valueAt G F' e a = t ∧
      ∀ f v, v ∉ K → valueAt G F' f v = valueAt G F f v := by
  have h1 : valueAt G F e a = 1 ∨ valueAt G F e a = -1 := by
    rcases value_abs (G := G) hea F with h | h <;> rcases hF.2 e he with h' | h' <;> omega
  by_cases h2 : valueAt G F e a = t
  · exact ⟨F, hF, hd, h2, fun _ _ _ ↦ rfl⟩
  · refine ⟨flipOn G K F, flip_signs hF, div_flip hs hF hK hd, ?_, fun f v hv ↦ ?_⟩
    · rw [value_flip hF hK, ite_eq_left ha]
      omega
    · rw [value_flip hF hK, ite_eq_right hv]

/-- Two unit divergences at `a` and `b`, summed over a set. -/
theorem sum_two (S : Finset V) (a b : V) (k : ℤ) :
    ∑ v ∈ S, k * ((if v = a then 1 else 0) - if v = b then 1 else 0) =
      k * ((if a ∈ S then 1 else 0) - if b ∈ S then 1 else 0) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

theorem sign_cases {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a = b ∨ a = -b := by
  omega

/-- **Lemma 5.2, Hamilton path test.** -/
theorem hamPath_core (hB : SnarkBasicStatement.{u, v}) (hSt : StrongStatement.{u, v})
    (hUn : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v}) : HamPathStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 q hq
  rintro ⟨i, hi1, hiN, eA, hAj⟩ ⟨j, hj1, hjN, eB, hBj⟩
  have hs := hG.simple
  have hcub := hG.cubic
  obtain ⟨p, c⟩ := exists_HP hB hG hq
  obtain ⟨J, hJ, hJd, hJc, K₁, K₂, hKK, hodd, hK₁, hK₂⟩ := hamPathFactor_core hB V E G hG q hq
  obtain ⟨m, hm⟩ := c.even
  have h6 := c.six
  set N := Fintype.card V with hN
  set a := q 0 with ha
  set b := q (N - 1) with hb
  have hab : a ≠ b := fun h ↦ by have := c.inj _ (by omega) _ (by omega) h; omega
  have hJp : ∀ k, k + 1 < N → (p k ∈ J ↔ Even k) := by
    intro k hk
    rw [hJ]
    constructor
    · rintro ⟨l, hl, h⟩
      have := c.eq_p hs hl h
      rw [c.p_inj hk hl this]
      exact ⟨l, by omega⟩
    · rintro ⟨l, rfl⟩
      exact ⟨l, by omega, by rw [two_mul]; exact c.joins _ hk⟩
  have hJq : ∀ e ∈ J, ∃ k, k + 1 < N ∧ Even k ∧ e = p k := by
    intro e he
    obtain ⟨l, hl, h⟩ := (hJ e).1 he
    exact ⟨2 * l, hl, ⟨l, by omega⟩, c.eq_p hs hl h⟩
  -- the components
  have hcl : ∀ K ∈ oddComponents G Jᶜ, ∀ e ∈ Jᶜ, ¬ Crosses G K e := by
    intro K hK e he
    obtain ⟨x, rfl⟩ := Fact.mem_comps.1 (Finset.mem_filter.1 hK).1
    exact Iso.not_crosses_comp x he
  have hKo₁ : K₁ ∈ oddComponents G Jᶜ := by rw [hodd]; simp
  have hKo₂ : K₂ ∈ oddComponents G Jᶜ := by rw [hodd]; simp
  have hbK : b ∉ K₁ := fun h ↦ hKK (by
    rw [← (Fact.comp_eq_iff (Finset.mem_filter.1 hKo₁).1 b).2 h,
      (Fact.comp_eq_iff (Finset.mem_filter.1 hKo₂).1 b).2 hK₂])
  have haK : a ∉ K₂ := fun h ↦ hKK (by
    rw [← (Fact.comp_eq_iff (Finset.mem_filter.1 hKo₁).1 a).2 hK₁,
      (Fact.comp_eq_iff (Finset.mem_filter.1 hKo₂).1 a).2 h])
  -- the edges at the ends of the path
  have hAp : ∀ k, k + 1 < N → eA ≠ p k := by
    rintro k hk rfl
    have h1 := (c.at_path hk (by omega : 0 < N)).1 (at_iff.2 ⟨_, hAj⟩)
    have h2 := (c.at_path hk hiN).1 (at_iff.2 ⟨_, joins_symm hAj⟩)
    omega
  have hBp : ∀ k, k + 1 < N → eB ≠ p k := by
    rintro k hk rfl
    have h1 := (c.at_path hk (by omega : N - 1 < N)).1 (at_iff.2 ⟨_, hBj⟩)
    have h2 := (c.at_path hk (by omega : N - 1 - (2 * j + 1) < N)).1
      (at_iff.2 ⟨_, joins_symm hBj⟩)
    omega
  have hAJ : eA ∈ Jᶜ := Finset.mem_compl.2 fun h ↦ by
    obtain ⟨k, hk, -, h⟩ := hJq _ h
    exact hAp k hk h
  have hBJ : eB ∈ Jᶜ := Finset.mem_compl.2 fun h ↦ by
    obtain ⟨k, hk, -, h⟩ := hJq _ h
    exact hBp k hk h
  have hAa : AtVertex G eA a := at_iff.2 ⟨_, hAj⟩
  have hBb : AtVertex G eB b := at_iff.2 ⟨_, hBj⟩
  -- the assignment `F`
  obtain ⟨F₀, hF₀, -, hF₀d⟩ := FColour.directionStatement V E G Jᶜ
  have hF₀d' : ∀ v, divergence G F₀ v = 0 := fun v ↦ hF₀d v (by rw [hJc v])
  obtain ⟨F₁, hF₁, hF₁d, hF₁A, -⟩ :=
    orient hs hF₀ hF₀d' (hcl K₁ hKo₁) hAJ hK₁ hAa (t := -1) (.inr rfl)
  obtain ⟨F, hF, hFd, hFB, hFo⟩ :=
    orient hs hF₁ hF₁d (hcl K₂ hKo₂) hBJ hK₂ hBb (t := 1) (.inl rfl)
  have hFA : valueAt G F eA a = -1 := by rw [hFo _ _ haK, hF₁A]
  set U := pathU G q p N with hU
  have hUd : ∀ v, divergence G U v = (if v = a then 1 else 0) - if v = b then 1 else 0 :=
    c.div_pathU hs
  have hFJ : ∀ e, e ∈ J → F e = 0 := fun e he ↦ hF.1 e (by simpa using he)
  have hFJ' : ∀ e, e ∉ J → F e = 1 ∨ F e = -1 := fun e he ↦ hF.2 e (by simpa using he)
  have hUJ : ∀ e, e ∈ J → U e = 1 ∨ U e = -1 := fun e he ↦ by
    obtain ⟨k, hk, -, rfl⟩ := hJq e he
    exact c.pathU_on hs hk
  have hUall : ∀ e, U e = 0 ∨ U e = 1 ∨ U e = -1 := fun e ↦ by
    by_cases h : ∃ k, k + 1 < N ∧ e = p k
    · obtain ⟨k, hk, rfl⟩ := h
      exact .inr (c.pathU_on hs hk)
    · push Not at h
      exact .inl (HP.pathU_off h)
  have hf0 : ∀ e, fOf F U e ≠ 0 := fun e ↦ by
    unfold fOf
    by_cases h : e ∈ J
    · have := hFJ e h; have := hUJ e h; omega
    · have := hFJ' e h; have := hUall e; omega
  have hg0 : ∀ e, gOf F U e ≠ 0 := fun e ↦ by
    unfold gOf
    by_cases h : e ∈ J
    · have := hFJ e h; have := hUJ e h; omega
    · have := hFJ' e h; have := hUall e; omega
  have hfd : ∀ v, divergence G (fOf F U) v =
      2 * ((if v = a then 1 else 0) - if v = b then 1 else 0) := fun v ↦ by
    rw [div_f hs, hFd, hUd, zero_add]
  have hgd : ∀ v, divergence G (gOf F U) v =
      (-1) * ((if v = a then 1 else 0) - if v = b then 1 else 0) := fun v ↦ by
    rw [div_g hs, hFd, hUd]; ring
  have hfS : ∀ S : Finset V, |∑ v ∈ S, divergence G (fOf F U) v| ≤ 2 := fun S ↦ by
    simp only [hfd]
    rw [sum_two]
    split_ifs <;> simp
  have hgS : ∀ S : Finset V, |∑ v ∈ S, divergence G (gOf F U) v| ≤ 1 := fun S ↦ by
    simp only [hgd]
    rw [sum_two]
    split_ifs <;> simp
  have hfs := (hSt V E G (fOf F U)).2.2 hG hf0 hfS
  have hgs := (hSt V E G (gOf F U)).2.2 hG hg0 fun S ↦ (hgS S).trans (by norm_num)
  have hfz : ∀ v, v ≠ a → v ≠ b → divergence G (fOf F U) v = 0 := fun v h1 h2 ↦ by
    rw [hfd]; simp [h1, h2]
  have hgz : ∀ v, v ≠ a → v ≠ b → divergence G (gOf F U) v = 0 := fun v h1 h2 ↦ by
    rw [hgd]; simp [h1, h2]
  -- deletability from the local test
  have hdf : ∀ e, |fOf F U e| = 1 → PassesLocal G (orientationOf (fOf F U)) e →
      IsDeletable G (orientationOf (fOf F U)) e := fun e h1 h2 ↦
    hUn V E G 5 hG (by norm_num) h5 _ hf0 hfs e h2 fun S _ _ ↦ by
      have := (abs_le.1 (hfS S)).1
      rw [h1]
      push_cast
      omega
  have hdg : ∀ e, |gOf F U e| ≤ 2 → PassesLocal G (orientationOf (gOf F U)) e →
      IsDeletable G (orientationOf (gOf F U)) e := fun e h1 h2 ↦
    hUn V E G 5 hG (by norm_num) h5 _ hg0 hgs e h2 fun S _ _ ↦ by
      have := (abs_le.1 (hgS S)).1
      push_cast
      omega
  -- values at the ends of the path
  have hp0 : AtVertex G (p 0) a := (c.at_path (by omega) (by omega)).2 (.inl rfl)
  have hpN : AtVertex G (p (N - 2)) b := (c.at_path (by omega) (by omega)).2 (.inr (by omega))
  have hp0J : p 0 ∈ J := (hJp 0 (by omega)).2 (by simp)
  have hpNJ : p (N - 2) ∈ J := (hJp (N - 2) (by omega)).2 ⟨m - 1, by omega⟩
  have hUp0 : valueAt G U (p 0) a = 1 := by
    rw [hU, c.value_pathU hs (by omega)]
    have : q 0 ≠ q 1 := joins_ne hs (c.joins 0 (by omega))
    simp [this, ha]
  have hUpN : valueAt G U (p (N - 2)) b = -1 := by
    rw [hU, c.value_pathU hs (by omega), show N - 2 + 1 = N - 1 by omega]
    have h1 := joins_ne hs (c.joins (N - 2) (by omega))
    rw [show N - 2 + 1 = N - 1 by omega] at h1
    simp [h1.symm, hb]
  have hz : ∀ {h : E → ℤ} {e : E} (v : V), h e = 0 → valueAt G h e v = 0 := fun v h0 ↦ by
    unfold valueAt; simp [h0]
  have hUA : U eA = 0 := HP.pathU_off hAp
  have hUB : U eB = 0 := HP.pathU_off hBp
  -- the end of an edge of `J` with odd index
  have hJend : ∀ k, k < N → Even k → ∃ e ∈ J, valueAt G U e (q k) = 1 := by
    intro k hk hke
    have hk1 : k + 1 < N := by obtain ⟨l, hl⟩ := hke; omega
    refine ⟨p k, (hJp k hk1).2 hke, ?_⟩
    rw [hU, c.value_pathU hs hk1]
    have := joins_ne hs (c.joins k hk1)
    simp [this]
  have hJend' : ∀ k, k < N → Odd k → ∃ e ∈ J, valueAt G U e (q k) = -1 := by
    intro k hk hko
    obtain ⟨l, rfl⟩ := hko
    refine ⟨p (2 * l), (hJp (2 * l) hk).2 ⟨l, by omega⟩, ?_⟩
    rw [hU, c.value_pathU hs hk]
    have := joins_ne hs (c.joins (2 * l) hk)
    simp [this.symm]
  refine ⟨_, _, hfs, hgs, fun e ↦ ?_⟩
  by_cases heJ : e ∈ J
  · -- the edges of `J`
    right
    have h1 : |gOf F U e| = 1 := by
      unfold gOf
      rw [hFJ e heJ]
      rcases hUJ e heJ with h | h <;> simp [h]
    refine hdg e (h1.le.trans (by norm_num)) (passes_of hZ hs hcub hg0 fun x hx ↦ ?_)
    have hJu : ∀ {f : E} {y : V}, f ∈ J → AtVertex G f y → AtVertex G e y → e = f := by
      intro f y hf hfy hey
      have h2 := hJd y
      rw [degIn_eq hs] at h2
      exact Finset.card_le_one.1 h2.le e (by simp [heJ, hey]) f (by simp [hf, hfy])
    by_cases hxa : x = a
    · subst hxa
      refine .inr ⟨eA, fun h ↦ Finset.mem_compl.1 hAJ (h ▸ heJ), ?_⟩
      rw [hJu hp0J hp0 hx, value_g, value_g, hUp0, hFA, hz _ (hFJ _ hp0J), hz _ hUA]
      norm_num
    · by_cases hxb : x = b
      · subst hxb
        refine .inr ⟨eB, fun h ↦ Finset.mem_compl.1 hBJ (h ▸ heJ), ?_⟩
        rw [hJu hpNJ hpN hx, value_g, value_g, hUpN, hFB, hz _ (hFJ _ hpNJ), hz _ hUB]
        norm_num
      · exact .inl ⟨h1, hgz x hxa hxb⟩
  · by_cases heT : ∃ k, k + 1 < N ∧ e = p k
    · -- the edges of `T`
      obtain ⟨k, hk, rfl⟩ := heT
      have hko : Odd k := by
        rw [← Nat.not_even_iff_odd]
        exact fun h ↦ heJ ((hJp k hk).2 h)
      have hends : ∀ x, AtVertex G (p k) x → x ≠ a ∧ x ≠ b := by
        intro x hx
        obtain ⟨l, hl⟩ := hko
        constructor
        · rintro rfl
          have := (c.at_path hk (by omega : 0 < N)).1 hx
          omega
        · rintro rfl
          have := (c.at_path hk (by omega : N - 1 < N)).1 hx
          omega
      rcases sign_cases (hFJ' _ heJ) (c.pathU_on hs hk) with h | h
      · right
        have h1 : |gOf F U (p k)| = 1 := by
          unfold gOf
          rw [h, ← hU]
          rcases c.pathU_on hs hk with h | h <;> rw [← hU] at h <;> simp [h]
        exact hdg _ (h1.le.trans (by norm_num)) (passes_of hZ hs hcub hg0 fun x hx ↦
          .inl ⟨h1, hgz x (hends x hx).1 (hends x hx).2⟩)
      · left
        have h1 : |fOf F U (p k)| = 1 := by
          unfold fOf
          rw [h, ← hU]
          rcases c.pathU_on hs hk with h | h <;> rw [← hU] at h <;> simp [h]
        exact hdf _ h1 (passes_of hZ hs hcub hf0 fun x hx ↦
          .inl ⟨h1, hfz x (hends x hx).1 (hends x hx).2⟩)
    · have heT' : ∀ k, k + 1 < N → e ≠ p k := fun k hk h ↦ heT ⟨k, hk, h⟩
      have hUe : U e = 0 := HP.pathU_off heT'
      by_cases heA : e = eA
      · -- the edge `a'a`
        subst heA
        right
        refine hdg e ?_ (passes_of hZ hs hcub hg0 fun x hx ↦ .inr ?_)
        · unfold gOf
          rw [hUe]
          rcases hFJ' e heJ with h | h <;> simp [h]
        · rcases (at_joins hAj).1 hx with rfl | rfl
          · refine ⟨p 0, fun h ↦ heJ (h ▸ hp0J), ?_⟩
            rw [value_g, value_g, hUp0, hFA, hz _ (hFJ _ hp0J), hz _ hUe]
            norm_num
          · obtain ⟨f, hf, hfv⟩ := hJend' (2 * i + 1) hiN ⟨i, rfl⟩
            refine ⟨f, fun h ↦ heJ (h ▸ hf), ?_⟩
            rw [value_g, value_g, hfv, value_joins hs hAj, hFA, hz _ (hFJ _ hf), hz _ hUe]
            norm_num
      · by_cases heB : e = eB
        · -- the edge `bb'`
          subst heB
          right
          refine hdg e ?_ (passes_of hZ hs hcub hg0 fun x hx ↦ .inr ?_)
          · unfold gOf
            rw [hUe]
            rcases hFJ' e heJ with h | h <;> simp [h]
          · rcases (at_joins hBj).1 hx with rfl | rfl
            · refine ⟨p (N - 2), fun h ↦ heJ (h ▸ hpNJ), ?_⟩
              rw [value_g, value_g, hUpN, hFB, hz _ (hFJ _ hpNJ), hz _ hUe]
              norm_num
            · obtain ⟨f, hf, hfv⟩ := hJend (N - 1 - (2 * j + 1)) (by omega) ⟨m - 1 - j, by omega⟩
              refine ⟨f, fun h ↦ heJ (h ▸ hf), ?_⟩
              rw [value_g, value_g, hfv, value_joins hs hBj, hFB, hz _ (hFJ _ hf), hz _ hUe]
              norm_num
        · -- the other edges
          left
          have h1 : |fOf F U e| = 1 := by
            unfold fOf
            rw [hUe]
            rcases hFJ' e heJ with h | h <;> simp [h]
          refine hdf e h1 (passes_of hZ hs hcub hf0 fun x hx ↦ ?_)
          by_cases hxa : x = a
          · subst hxa
            refine .inr ⟨p 0, fun h ↦ heJ (h ▸ hp0J), ?_⟩
            have h2 := div_three hs hcub hp0 hAa hx (hAp 0 (by omega)).symm
              (heT' 0 (by omega)).symm (Ne.symm heA) F
            rw [hFd, hFA, hz _ (hFJ _ hp0J)] at h2
            rw [value_f, value_f, hUp0, hz _ (hFJ _ hp0J), hz _ hUe]
            omega
          · by_cases hxb : x = b
            · subst hxb
              refine .inr ⟨p (N - 2), fun h ↦ heJ (h ▸ hpNJ), ?_⟩
              have h2 := div_three hs hcub hpN hBb hx (hBp (N - 2) (by omega)).symm
                (heT' (N - 2) (by omega)).symm (Ne.symm heB) F
              rw [hFd, hFB, hz _ (hFJ _ hpNJ)] at h2
              rw [value_f, value_f, hUpN, hz _ (hFJ _ hpNJ), hz _ hUe]
              omega
            · exact .inl ⟨h1, hfz x hxa hxb⟩

end Rim
end FrankNonStrong
end GraphPuzzles
