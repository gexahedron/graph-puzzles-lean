module

public import GraphPuzzles.FrankPermutation.FMarksBasic

@[expose] public section

/-!
# Two marks: the three edges at a vertex, and the direction of the circuits of `K`

`Star π v e₀ e₁ e₂` lists the three edges at a vertex of the model. A direction `F` of a
2-regular set `K` with zero divergences gives the list `ej, ei, eo` at every vertex: the edge
outside `K`, the edge of `K` entering `v` and the edge of `K` leaving `v`. The direction can be
chosen freely on two different circuits.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMarks

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow BergeFulkersonPermutation

universe u v

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
/-- A value of a direction at an end of an edge is `1` or `-1`. -/
theorem ov_sign (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {S : Finset E} {F : E → ℤ}
    (hF : IsSigns S F) {e : E} (he : e ∈ S) {v : V} (hv : G.endAt e 0 = v ∨ G.endAt e 1 = v) :
    ov G F e v = 1 ∨ ov G F e v = -1 := by
  have h' := hl e
  have h := hF.2 e he
  unfold ov
  rcases hv with h0 | h1
  · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ h' (h0.trans h1.symm)
    simp only [h0, h1, ↓reduceIte]; omega
  · have h0 : G.endAt e 0 ≠ v := fun h0 ↦ h' (h0.trans h1.symm)
    simp only [h0, h1, ↓reduceIte]; omega

omit [DecidableEq E] in
theorem ov_zero {w : E → ℤ} {e : E} (h : w e = 0) (v : V) : ov G w e v = 0 := by
  simp [ov, h]

/-- A cyclic direction of an even edge set with prescribed directions of two edges on different
components. -/
theorem exists_direction (hd : DirectionStatement.{u, v})
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {S : Finset E} (hS : ∀ v, G.degreeIn S v = 2)
    {a b : V} (hab : ¬ FConn G S a b) {e₁ e₂ : E} (h₁ : e₁ ∈ S) (h₂ : e₂ ∈ S)
    (ha : G.endAt e₁ 0 = a ∨ G.endAt e₁ 1 = a) (hb : G.endAt e₂ 0 = b ∨ G.endAt e₂ 1 = b) :
    ∃ F : E → ℤ, IsSigns S F ∧ (∀ v, divergence G F v = 0) ∧ ov G F e₁ a = -1 ∧
      ov G F e₂ b = 1 := by
  classical
  obtain ⟨F₀, hs, -, hdiv⟩ := hd V E G S
  have hdiv0 : ∀ v, divergence G F₀ v = 0 := fun v ↦ hdiv v (by rw [hS v])
  have hsa := ov_sign hl hs h₁ ha
  have hsb := ov_sign hl hs h₂ hb
  let σ : V → ℤ := fun v ↦ if v ∈ comp G S a then - ov G F₀ e₁ a
    else if v ∈ comp G S b then ov G F₀ e₂ b else 1
  have hσ : ∀ v, σ v = 1 ∨ σ v = -1 := by
    intro v; simp only [σ]; split_ifs <;> omega
  have hσe : ∀ e ∈ S, σ (G.endAt e 0) = σ (G.endAt e 1) := by
    intro e he
    have h1 := (crosses_iff_ne (G := G) (comp G S a) e).not.1 (Iso.not_crosses_comp a he)
    have h2 := (crosses_iff_ne (G := G) (comp G S b) e).not.1 (Iso.not_crosses_comp b he)
    have h1' : G.endAt e 0 ∈ comp G S a ↔ G.endAt e 1 ∈ comp G S a := by tauto
    have h2' : G.endAt e 0 ∈ comp G S b ↔ G.endAt e 1 ∈ comp G S b := by tauto
    simp only [σ, h1', h2']
  let F : E → ℤ := fun e ↦ σ (G.endAt e 0) * F₀ e
  have hov : ∀ e v, ov G F e v = σ v * ov G F₀ e v := by
    intro e v
    by_cases he : e ∈ S
    · have := hσe e he
      unfold ov
      by_cases h0 : G.endAt e 0 = v
      · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ hl e (h0.trans h1.symm)
        simp [h0, h1, F]
      · by_cases h1 : G.endAt e 1 = v
        · have h3 : σ (G.endAt e 0) = σ v := by rw [this, h1]
          simp [h0, h1, F, h3]
        · simp [h0, h1]
    · have h0 := hs.1 e he
      rw [ov_zero h0, ov_zero (by simp [F, h0]), mul_zero]
  refine ⟨F, ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩, fun v ↦ ?_, ?_, ?_⟩
  · simp [F, hs.1 e he]
  · rcases hσ (G.endAt e 0) with h | h <;> rcases hs.2 e he with h' | h' <;> simp [F, h, h']
  · have h := hdiv0 v
    rw [div_eq] at h ⊢
    simp only [hov]
    rw [← Finset.mul_sum, h, mul_zero]
  · have : σ a = - ov G F₀ e₁ a := by
      have : a ∈ comp G S a := Iso.mem_comp.2 .refl
      simp [σ, this]
    rw [hov, this]
    rcases hsa with h | h <;> rw [h] <;> norm_num
  · have : σ b = ov G F₀ e₂ b := by
      have h1 : b ∈ comp G S b := Iso.mem_comp.2 .refl
      have h2 : b ∉ comp G S a := fun h ↦ hab (Iso.mem_comp.1 h)
      simp [σ, h1, h2]
    rw [hov, this]
    rcases hsb with h | h <;> rw [h] <;> norm_num

end General

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

theorem rot_ne (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  rw [Cover.finRotate_eq_sh]
  intro h
  have := (Cover.sh_inj i (a := 1) (b := 0) (by omega) (by omega)).1 (by rw [h, Cover.sh_zero])
  omega

theorem no_loop (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) (e : PEdge n) :
    (permGraph π).endAt e 0 ≠ (permGraph π).endAt e 1 := by
  rcases e with ⟨b, i⟩ | i
  · intro h
    exact rot_ne hn i (congrArg Prod.snd h).symm
  · intro h
    exact Bool.noConfusion (congrArg Prod.fst h)

/-- The edges at `v` are `e₀, e₁, e₂`. -/
structure Star (π : Equiv.Perm (Fin n)) (v : Bool × Fin n) (e₀ e₁ e₂ : PEdge n) : Prop where
  ne₀₁ : e₀ ≠ e₁
  ne₀₂ : e₀ ≠ e₂
  ne₁₂ : e₁ ≠ e₂
  inc₀ : (permGraph π).endAt e₀ 0 = v ∨ (permGraph π).endAt e₀ 1 = v
  inc₁ : (permGraph π).endAt e₁ 0 = v ∨ (permGraph π).endAt e₁ 1 = v
  inc₂ : (permGraph π).endAt e₂ 0 = v ∨ (permGraph π).endAt e₂ 1 = v
  only : ∀ e, ((permGraph π).endAt e 0 = v ∨ (permGraph π).endAt e 1 = v) →
    e = e₀ ∨ e = e₁ ∨ e = e₂
  deg : ∀ M, (permGraph π).degreeIn M v = Cover.ind M e₀ + Cover.ind M e₁ + Cover.ind M e₂

theorem Star.swap₀₁ {v : Bool × Fin n} {e₀ e₁ e₂ : PEdge n} (h : Star π v e₀ e₁ e₂) :
    Star π v e₁ e₀ e₂ :=
  ⟨h.ne₀₁.symm, h.ne₁₂, h.ne₀₂, h.inc₁, h.inc₀, h.inc₂, fun e he ↦ by have := h.only e he; tauto,
    fun M ↦ by rw [h.deg M]; ring⟩

theorem Star.swap₁₂ {v : Bool × Fin n} {e₀ e₁ e₂ : PEdge n} (h : Star π v e₀ e₁ e₂) :
    Star π v e₀ e₂ e₁ :=
  ⟨h.ne₀₂, h.ne₀₁, h.ne₁₂.symm, h.inc₀, h.inc₂, h.inc₁, fun e he ↦ by have := h.only e he; tauto,
    fun M ↦ by rw [h.deg M]; ring⟩

theorem Star.div {v : Bool × Fin n} {e₀ e₁ e₂ : PEdge n} (h : Star π v e₀ e₁ e₂)
    (w : PEdge n → ℤ) : divergence (permGraph π) w v =
      ov (permGraph π) w e₀ v + ov (permGraph π) w e₁ v + ov (permGraph π) w e₂ v := by
  have h0 : e₀ ∉ ({e₁, e₂} : Finset (PEdge n)) := by simp [h.ne₀₁, h.ne₀₂]
  have h1 : e₁ ∉ ({e₂} : Finset (PEdge n)) := by simp [h.ne₁₂]
  rw [div_eq, ← Finset.sum_subset (Finset.subset_univ {e₀, e₁, e₂}), Finset.sum_insert h0,
    Finset.sum_insert h1, Finset.sum_singleton]
  · ring
  · intro e _ he
    have hn : ¬ ((permGraph π).endAt e 0 = v ∨ (permGraph π).endAt e 1 = v) := fun h' ↦
      he (by simpa using h.only e h')
    unfold ov
    simp only [not_or] at hn
    simp only [hn.1, hn.2, ↓reduceIte, sub_zero]

theorem Star.of_ov {v : Bool × Fin n} {e₀ e₁ e₂ : PEdge n} (h : Star π v e₀ e₁ e₂)
    {w : PEdge n → ℤ} {e : PEdge n} (he : ov (permGraph π) w e v ≠ 0) :
    e = e₀ ∨ e = e₁ ∨ e = e₂ := by
  refine h.only e ?_
  by_contra hn
  simp only [not_or] at hn
  exact he (by unfold ov; simp only [hn.1, hn.2, ↓reduceIte, sub_zero])

theorem exists_star (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) (v : Bool × Fin n) :
    ∃ e₀ e₁ e₂, Star π v e₀ e₁ e₂ := by
  obtain ⟨b, q⟩ := v
  refine ⟨.inl (b, q), .inl (b, (finRotate n).symm q), .inr (spokeAt π (b, q)), ?_, by simp,
    by simp, .inl rfl, .inr ?_, ?_, ?_, fun M ↦ Cover.degreeIn_perm π M b q⟩
  · intro h
    have h' : q = (finRotate n).symm q := congrArg Prod.snd (Sum.inl.inj h)
    exact rot_ne hn q ((Equiv.eq_symm_apply _).1 h')
  · change (b, finRotate n ((finRotate n).symm q)) = (b, q)
    rw [Equiv.apply_symm_apply]
  · cases b
    · exact .inl rfl
    · right
      change (true, π (π.symm q)) = (true, q)
      rw [Equiv.apply_symm_apply]
  · rintro (⟨c, i⟩ | i) h
    · rcases h with h | h
      · exact .inl (congrArg Sum.inl h)
      · have h1 : c = b := congrArg Prod.fst h
        have h2 : finRotate n i = q := congrArg Prod.snd h
        right; left
        rw [h1, ← h2, Equiv.symm_apply_apply]
    · right; right
      rcases h with h | h
      · have h1 : false = b := congrArg Prod.fst h
        have h2 : i = q := congrArg Prod.snd h
        subst h1 h2; rfl
      · have h1 : true = b := congrArg Prod.fst h
        have h2 : π i = q := congrArg Prod.snd h
        subst h1 h2
        change (Sum.inr i : PEdge n) = .inr (π.symm (π i))
        rw [Equiv.symm_apply_apply]

/-- The list of the edges at `v` given by the direction `F` of `K`. -/
theorem exists_frame (hn : 2 ≤ n) {K : Finset (PEdge n)} {F : PEdge n → ℤ} (hF : IsSigns K F)
    (hdiv : ∀ v, divergence (permGraph π) F v = 0) (v : Bool × Fin n)
    (hK : (permGraph π).degreeIn K v = 2) :
    ∃ ej ei eo, Star π v ej ei eo ∧ ej ∉ K ∧ ei ∈ K ∧ eo ∈ K ∧
      ov (permGraph π) F ei v = -1 ∧ ov (permGraph π) F eo v = 1 := by
  have key : ∀ e₀ e₁ e₂, Star π v e₀ e₁ e₂ → e₀ ∉ K → ∃ ej ei eo, Star π v ej ei eo ∧ ej ∉ K ∧
      ei ∈ K ∧ eo ∈ K ∧ ov (permGraph π) F ei v = -1 ∧ ov (permGraph π) F eo v = 1 := by
    intro e₀ e₁ e₂ hs h0
    have hd := hs.deg K
    have h01 : Cover.ind K e₀ = 0 := by simp [Cover.ind, h0]
    have i1 := Cover.ind_le K e₁
    have i2 := Cover.ind_le K e₂
    have h1 : e₁ ∈ K := Cover.ind_eq_one.1 (by omega)
    have h2 : e₂ ∈ K := Cover.ind_eq_one.1 (by omega)
    have o1 := ov_sign (no_loop hn π) hF h1 hs.inc₁
    have o2 := ov_sign (no_loop hn π) hF h2 hs.inc₂
    have hv := hs.div F
    rw [hdiv, ov_zero (hF.1 e₀ h0)] at hv
    rcases o1 with o1 | o1
    · exact ⟨e₀, e₂, e₁, hs.swap₁₂, h0, h2, h1, by omega, o1⟩
    · exact ⟨e₀, e₁, e₂, hs, h0, h1, h2, o1, by omega⟩
  obtain ⟨e₀, e₁, e₂, hs⟩ := exists_star hn π v
  by_cases h0 : e₀ ∈ K
  · by_cases h1 : e₁ ∈ K
    · have h2 : e₂ ∉ K := fun h2 ↦ by
        have hd := hs.deg K
        rw [Cover.ind_eq_one.2 h0, Cover.ind_eq_one.2 h1, Cover.ind_eq_one.2 h2] at hd
        omega
      exact key _ _ _ hs.swap₁₂.swap₀₁ h2
    · exact key _ _ _ hs.swap₀₁ h1
  · exact key _ _ _ hs h0

end FMarks
end FrankPermutation
end GraphPuzzles
