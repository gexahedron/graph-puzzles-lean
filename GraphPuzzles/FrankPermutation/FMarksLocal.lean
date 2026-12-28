module

public import GraphPuzzles.FrankPermutation.FMarksStar

@[expose] public section

/-!
# Two marks: the tables of weights and the local test

`Ctx` collects the data of the proof of Lemma 3.2: the marked matching `T` with the direction `U`
of `J ∪ T`, the direction `F` of `K` with `y → a` (the edge `e₁`) and `b → z` (the edge `e₂`), both
edges in `Q`. The unit arcs of `g = 2F - U` and the arcs of `e₁, e₂` pass the local test in `g`;
the unit arcs of `f = F + 2U` other than `e₁, e₂` pass it in `f`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMarks

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow BergeFulkersonPermutation

variable {n : ℕ}

/-- The data of the proof of Lemma 3.2. -/
structure Ctx (π : Equiv.Perm (Fin n)) (r : Fin n) (T : Finset (PEdge n)) (a b : Bool × Fin n)
    (U F : PEdge n → ℤ) (e₁ e₂ : PEdge n) (y z : Bool × Fin n) : Prop where
  hn : 5 ≤ n
  mark : IsMarked π r T a b U
  KJ : KSet π r = (JSet π r)ᶜ
  degK : ∀ v, (permGraph π).degreeIn (KSet π r) v = 2
  degQ : ∀ v, (permGraph π).degreeIn (QSet π r) v = if lab π v = r then 2 else 1
  hF : IsSigns (KSet π r) F
  hFd : ∀ v, divergence (permGraph π) F v = 0
  h₁ : e₁ ∈ QSet π r
  h₂ : e₂ ∈ QSet π r
  o₁ : ov (permGraph π) F e₁ a = -1
  o₂ : ov (permGraph π) F e₂ b = 1
  j₁ : Bridge.Joins (permGraph π) e₁ y a
  j₂ : Bridge.Joins (permGraph π) e₂ b z
  ty : ∃ t ∈ T, 0 < ov (permGraph π) U t y
  tz : ∃ t ∈ T, ov (permGraph π) U t z < 0

variable {π : Equiv.Perm (Fin n)} {r : Fin n} {T : Finset (PEdge n)} {a b : Bool × Fin n}
  {U F : PEdge n → ℤ} {e₁ e₂ : PEdge n} {y z : Bool × Fin n}

namespace Ctx

theorem nl (C : Ctx π r T a b U F e₁ e₂ y z) (e : PEdge n) :
    (permGraph π).endAt e 0 ≠ (permGraph π).endAt e 1 := no_loop (by have := C.hn; omega) π e

theorem mem_J (C : Ctx π r T a b U F e₁ e₂ y z) {e : PEdge n} (h : e ∉ KSet π r) :
    e ∈ JSet π r := by
  rw [C.KJ] at h; simpa using h

theorem not_J (C : Ctx π r T a b U F e₁ e₂ y z) {e : PEdge n} (h : e ∈ KSet π r) :
    e ∉ JSet π r := by
  rw [C.KJ] at h; simpa using h

/-- The three types of edges. -/
theorem types (C : Ctx π r T a b U F e₁ e₂ y z) (e : PEdge n) :
    (e ∈ JSet π r ∧ F e = 0 ∧ (U e = 1 ∨ U e = -1)) ∨
      (e ∈ T ∧ (F e = 1 ∨ F e = -1) ∧ (U e = 1 ∨ U e = -1)) ∨
      (e ∈ KSet π r ∧ e ∉ T ∧ (F e = 1 ∨ F e = -1) ∧ U e = 0) := by
  by_cases hK : e ∈ KSet π r
  · by_cases hT : e ∈ T
    · exact .inr (.inl ⟨hT, C.hF.2 e hK, C.mark.signs.2 e (Finset.mem_union_right _ hT)⟩)
    · refine .inr (.inr ⟨hK, hT, C.hF.2 e hK, C.mark.signs.1 e ?_⟩)
      rw [Finset.mem_union]
      exact fun h ↦ h.elim (C.not_J hK) hT
  · have hJ := C.mem_J hK
    exact .inl ⟨hJ, C.hF.1 e hK, C.mark.signs.2 e (Finset.mem_union_left _ hJ)⟩

theorem f_ne (C : Ctx π r T a b U F e₁ e₂ y z) (e : PEdge n) : fOf F U e ≠ 0 := by
  have := C.types e
  unfold fOf; omega

theorem g_ne (C : Ctx π r T a b U F e₁ e₂ y z) (e : PEdge n) : gOf F U e ≠ 0 := by
  have := C.types e
  unfold gOf; omega

/-- The three edges at a vertex with their values in `F` and `U`. -/
theorem frame (C : Ctx π r T a b U F e₁ e₂ y z) (v : Bool × Fin n) :
    ∃ ej ei eo, Star π v ej ei eo ∧ ej ∉ KSet π r ∧ ei ∈ KSet π r ∧ eo ∈ KSet π r ∧
      ov (permGraph π) F ej v = 0 ∧ ov (permGraph π) F ei v = -1 ∧ ov (permGraph π) F eo v = 1 ∧
      ((v ≠ a ∧ v ≠ b ∧ (ov (permGraph π) U ej v = 1 ∨ ov (permGraph π) U ej v = -1) ∧
          ((ei ∈ T ∧ eo ∉ T ∧ ov (permGraph π) U ei v = - ov (permGraph π) U ej v ∧
              ov (permGraph π) U eo v = 0) ∨
            (ei ∉ T ∧ eo ∈ T ∧ ov (permGraph π) U eo v = - ov (permGraph π) U ej v ∧
              ov (permGraph π) U ei v = 0))) ∨
        (v = a ∧ ov (permGraph π) U ej v = 1 ∧ ov (permGraph π) U ei v = 0 ∧
          ov (permGraph π) U eo v = 0 ∧ ei ∉ T ∧ eo ∉ T ∧ ei = e₁) ∨
        (v = b ∧ ov (permGraph π) U ej v = -1 ∧ ov (permGraph π) U ei v = 0 ∧
          ov (permGraph π) U eo v = 0 ∧ ei ∉ T ∧ eo ∉ T ∧ eo = e₂)) := by
  obtain ⟨ej, ei, eo, hs, hj, hi, ho, oi, oo⟩ :=
    exists_frame (by have := C.hn; omega) C.hF C.hFd v (C.degK v)
  have oj : ov (permGraph π) F ej v = 0 := ov_zero (C.hF.1 ej hj) v
  refine ⟨ej, ei, eo, hs, hj, hi, ho, oj, oi, oo, ?_⟩
  have hjT : ej ∉ T := fun h ↦ hj (C.mark.sub h)
  have hdT := hs.deg T
  have hj0 : Cover.ind T ej = 0 := by simp [Cover.ind, hjT]
  rw [C.mark.cover v, hj0] at hdT
  have hdU := hs.div U
  rw [C.mark.div v] at hdU
  have uz : ∀ e, e ∈ KSet π r → e ∉ T → ov (permGraph π) U e v = 0 := by
    intro e hK hT
    refine ov_zero (C.mark.signs.1 e ?_) v
    rw [Finset.mem_union]
    exact fun h ↦ h.elim (C.not_J hK) hT
  have uj := ov_sign C.nl C.mark.signs (Finset.mem_union_left _ (C.mem_J hj)) hs.inc₀
  by_cases hva : v = a
  · right; left
    have hi' : ei ∉ T := fun h ↦ by
      rw [Cover.ind_eq_one.2 h] at hdT; simp [hva] at hdT; omega
    have ho' : eo ∉ T := fun h ↦ by
      rw [Cover.ind_eq_one.2 h] at hdT; simp [hva] at hdT
    rw [uz ei hi hi', uz eo ho ho'] at hdU
    simp only [hva, ↓reduceIte] at hdU
    refine ⟨hva, by rw [hva]; omega, uz ei hi hi', uz eo ho ho', hi', ho', ?_⟩
    have o₁ := C.o₁
    rw [← hva] at o₁
    rcases hs.of_ov (w := F) (e := e₁) (by omega) with h | h | h
    · rw [h] at o₁; omega
    · exact h.symm
    · rw [h] at o₁; omega
  · by_cases hvb : v = b
    · right; right
      have hi' : ei ∉ T := fun h ↦ by
        rw [Cover.ind_eq_one.2 h] at hdT; simp [hvb] at hdT; omega
      have ho' : eo ∉ T := fun h ↦ by
        rw [Cover.ind_eq_one.2 h] at hdT; simp [hvb] at hdT
      rw [uz ei hi hi', uz eo ho ho'] at hdU
      simp only [hvb, C.mark.ne.symm, ↓reduceIte] at hdU
      refine ⟨hvb, by rw [hvb]; omega, uz ei hi hi', uz eo ho ho', hi', ho', ?_⟩
      have o₂ := C.o₂
      rw [← hvb] at o₂
      rcases hs.of_ov (w := F) (e := e₂) (by omega) with h | h | h
      · rw [h] at o₂; omega
      · rw [h] at o₂; omega
      · exact h.symm
    · left
      refine ⟨hva, hvb, uj, ?_⟩
      simp only [hva, hvb, or_self, ↓reduceIte] at hdT hdU
      by_cases hi' : ei ∈ T
      · have ho' : eo ∉ T := fun h ↦ by
          rw [Cover.ind_eq_one.2 h, Cover.ind_eq_one.2 hi'] at hdT; omega
        have := uz eo ho ho'
        exact .inl ⟨hi', ho', by omega, this⟩
      · have hi0 : Cover.ind T ei = 0 := by simp [Cover.ind, hi']
        have ho' : eo ∈ T := Cover.ind_eq_one.1 (by omega)
        have := uz ei hi hi'
        exact .inr ⟨hi', ho', by omega, this⟩

theorem not_mem₁ (C : Ctx π r T a b U F e₁ e₂ y z) : e₁ ∉ T := by
  obtain ⟨ej, ei, eo, -, -, -, -, -, -, -, h⟩ := C.frame a
  rcases h with h | h | h
  · exact absurd rfl h.1
  · exact h.2.2.2.2.2.2 ▸ h.2.2.2.2.1
  · exact absurd h.1 C.mark.ne

theorem not_mem₂ (C : Ctx π r T a b U F e₁ e₂ y z) : e₂ ∉ T := by
  obtain ⟨ej, ei, eo, -, -, -, -, -, -, -, h⟩ := C.frame b
  rcases h with h | h | h
  · exact absurd rfl h.2.1
  · exact absurd h.1.symm C.mark.ne
  · exact h.2.2.2.2.2.2 ▸ h.2.2.2.2.2.1

/-- The unit arcs of `f` other than `e₁, e₂` pass the local test. -/
theorem passes_f (C : Ctx π r T a b U F e₁ e₂ y z) {e : PEdge n} (he : |fOf F U e| = 1)
    (h1 : e ≠ e₁) (h2 : e ≠ e₂) :
    PassesLocal (permGraph π) (orientationOf (fOf F U)) e := by
  refine passes_of C.nl C.f_ne (fun v hv ↦ ?_) fun v hv ↦ ?_
  · have ha := abs_ov C.nl (fOf F U) (e := e) (v := v) (by omega)
    rw [he, abs_of_pos hv] at ha
    obtain ⟨ej, ei, eo, hs, -, -, -, oj, oi, oo, h⟩ := C.frame v
    have ej' := ov_fOf (G := permGraph π) F U ej v
    have ei' := ov_fOf (G := permGraph π) F U ei v
    have eo' := ov_fOf (G := permGraph π) F U eo v
    rcases hs.of_ov (w := fOf F U) (e := e) (by omega) with rfl | rfl | rfl
    · omega
    · refine ⟨eo, hs.ne₁₂.symm, ?_⟩
      rcases h with ⟨-, -, hu, h | h⟩ | h | h
      · omega
      · omega
      · omega
      · omega
    · rcases h with ⟨-, -, hu | hu, h⟩ | h | h
      · exact ⟨ej, hs.ne₀₂, by omega⟩
      · exact ⟨ei, hs.ne₁₂, by omega⟩
      · exact ⟨ej, hs.ne₀₂, by omega⟩
      · exact absurd h.2.2.2.2.2.2 h2
  · have ha := abs_ov C.nl (fOf F U) (e := e) (v := v) (by omega)
    rw [he, abs_of_neg hv] at ha
    obtain ⟨ej, ei, eo, hs, -, -, -, oj, oi, oo, h⟩ := C.frame v
    have ej' := ov_fOf (G := permGraph π) F U ej v
    have ei' := ov_fOf (G := permGraph π) F U ei v
    have eo' := ov_fOf (G := permGraph π) F U eo v
    rcases hs.of_ov (w := fOf F U) (e := e) (by omega) with rfl | rfl | rfl
    · omega
    · rcases h with ⟨-, -, hu | hu, h⟩ | h | h
      · exact ⟨eo, hs.ne₁₂.symm, by omega⟩
      · exact ⟨ej, hs.ne₀₁, by omega⟩
      · exact absurd h.2.2.2.2.2.2 h1
      · exact ⟨ej, hs.ne₀₁, by omega⟩
    · refine ⟨ei, hs.ne₁₂, ?_⟩
      rcases h with ⟨-, -, hu, h | h⟩ | h | h <;> omega

/-- All unit arcs of `g` pass the local test. -/
theorem passes_g (C : Ctx π r T a b U F e₁ e₂ y z) {e : PEdge n} (he : |gOf F U e| = 1) :
    PassesLocal (permGraph π) (orientationOf (gOf F U)) e := by
  refine passes_of C.nl C.g_ne (fun v hv ↦ ?_) fun v hv ↦ ?_
  · have ha := abs_ov C.nl (gOf F U) (e := e) (v := v) (by omega)
    rw [he, abs_of_pos hv] at ha
    obtain ⟨ej, ei, eo, hs, -, -, -, oj, oi, oo, h⟩ := C.frame v
    have ej' := ov_gOf (G := permGraph π) F U ej v
    have ei' := ov_gOf (G := permGraph π) F U ei v
    have eo' := ov_gOf (G := permGraph π) F U eo v
    rcases hs.of_ov (w := gOf F U) (e := e) (by omega) with rfl | rfl | rfl
    · refine ⟨eo, hs.ne₀₂.symm, ?_⟩
      rcases h with ⟨-, -, hu, h | h⟩ | h | h <;> omega
    · rcases h with ⟨-, -, hu, h | h⟩ | h | h <;> omega
    · refine ⟨ej, hs.ne₀₂, ?_⟩
      rcases h with ⟨-, -, hu, h | h⟩ | h | h <;> omega
  · have ha := abs_ov C.nl (gOf F U) (e := e) (v := v) (by omega)
    rw [he, abs_of_neg hv] at ha
    obtain ⟨ej, ei, eo, hs, -, -, -, oj, oi, oo, h⟩ := C.frame v
    have ej' := ov_gOf (G := permGraph π) F U ej v
    have ei' := ov_gOf (G := permGraph π) F U ei v
    have eo' := ov_gOf (G := permGraph π) F U eo v
    rcases hs.of_ov (w := gOf F U) (e := e) (by omega) with rfl | rfl | rfl
    · refine ⟨ei, hs.ne₀₁.symm, ?_⟩
      rcases h with ⟨-, -, hu, h | h⟩ | h | h <;> omega
    · refine ⟨ej, hs.ne₀₁, ?_⟩
      rcases h with ⟨-, -, hu, h | h⟩ | h | h <;> omega
    · rcases h with ⟨-, -, hu, h | h⟩ | h | h <;> omega

theorem ends_of_ov {e : PEdge n} {x x' v : Bool × Fin n} (hj : Bridge.Joins (permGraph π) e x x')
    {w : PEdge n → ℤ} (h : ov (permGraph π) w e v ≠ 0) : v = x ∨ v = x' := by
  by_contra hn
  simp only [not_or] at hn
  refine h ?_
  unfold ov
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp only [h0, h1, Ne.symm hn.1, Ne.symm hn.2, ↓reduceIte, sub_zero]

/-- The arc `y → a` passes the local test in `g`. -/
theorem passes_g₁ (C : Ctx π r T a b U F e₁ e₂ y z) :
    PassesLocal (permGraph π) (orientationOf (gOf F U)) e₁ := by
  have hoa := C.o₁
  have hoy : ov (permGraph π) F e₁ y = 1 := by rw [ov_joins C.nl F C.j₁, hoa]; norm_num
  have hU : U e₁ = 0 := by
    refine C.mark.signs.1 _ ?_
    rw [Finset.mem_union]
    exact fun h ↦ h.elim (C.not_J (Finset.mem_union_left _ C.h₁)) C.not_mem₁
  have hg : ∀ v, ov (permGraph π) (gOf F U) e₁ v = 2 * ov (permGraph π) F e₁ v := fun v ↦ by
    rw [ov_gOf, ov_zero hU, sub_zero]
  refine passes_of C.nl C.g_ne (fun v hv ↦ ?_) fun v hv ↦ ?_
  · rw [hg] at hv
    rcases ends_of_ov C.j₁ (w := F) (v := v) (by omega) with rfl | rfl
    · obtain ⟨t, ht, hty⟩ := C.ty
      obtain ⟨ej, ei, eo, hs, hj, -, -, oj, oi, oo, h⟩ := C.frame v
      have hjT : ej ∉ T := fun h ↦ hj (C.mark.sub h)
      have e1 : e₁ = eo := by
        rcases hs.of_ov (w := F) (e := e₁) (by omega) with h | h | h
        · rw [h] at hoy; omega
        · rw [h] at hoy; omega
        · exact h
      have ho : eo ∉ T := e1 ▸ C.not_mem₁
      have ht' : t = ei := by
        rcases hs.of_ov (w := U) (e := t) (by omega) with h | h | h
        · exact absurd (h ▸ ht) hjT
        · exact h
        · exact absurd (h ▸ ht) ho
      subst ht'
      refine ⟨ej, e1 ▸ hs.ne₀₂, ?_⟩
      rw [ov_gOf]
      rcases h with ⟨-, -, hu, h | h⟩ | h | h
      · omega
      · exact absurd ht h.1
      · omega
      · omega
    · omega
  · rw [hg] at hv
    rcases ends_of_ov C.j₁ (w := F) (v := v) (by omega) with rfl | rfl
    · omega
    · obtain ⟨ej, ei, eo, hs, -, -, -, oj, oi, oo, h⟩ := C.frame v
      rcases h with h | h | h
      · exact absurd rfl h.1
      · refine ⟨ej, h.2.2.2.2.2.2 ▸ hs.ne₀₁, ?_⟩
        rw [ov_gOf]; omega
      · exact absurd h.1 C.mark.ne

/-- The arc `b → z` passes the local test in `g`. -/
theorem passes_g₂ (C : Ctx π r T a b U F e₁ e₂ y z) :
    PassesLocal (permGraph π) (orientationOf (gOf F U)) e₂ := by
  have hob := C.o₂
  have hoz : ov (permGraph π) F e₂ z = -1 := by
    have := ov_joins C.nl F C.j₂
    omega
  have hU : U e₂ = 0 := by
    refine C.mark.signs.1 _ ?_
    rw [Finset.mem_union]
    exact fun h ↦ h.elim (C.not_J (Finset.mem_union_left _ C.h₂)) C.not_mem₂
  have hg : ∀ v, ov (permGraph π) (gOf F U) e₂ v = 2 * ov (permGraph π) F e₂ v := fun v ↦ by
    rw [ov_gOf, ov_zero hU, sub_zero]
  refine passes_of C.nl C.g_ne (fun v hv ↦ ?_) fun v hv ↦ ?_
  · rw [hg] at hv
    rcases ends_of_ov C.j₂ (w := F) (v := v) (by omega) with rfl | rfl
    · obtain ⟨ej, ei, eo, hs, -, -, -, oj, oi, oo, h⟩ := C.frame v
      rcases h with h | h | h
      · exact absurd rfl h.2.1
      · exact absurd h.1.symm C.mark.ne
      · refine ⟨ej, h.2.2.2.2.2.2 ▸ hs.ne₀₂, ?_⟩
        rw [ov_gOf]; omega
    · omega
  · rw [hg] at hv
    rcases ends_of_ov C.j₂ (w := F) (v := v) (by omega) with rfl | rfl
    · omega
    · obtain ⟨t, ht, htz⟩ := C.tz
      obtain ⟨ej, ei, eo, hs, hj, -, -, oj, oi, oo, h⟩ := C.frame v
      have hjT : ej ∉ T := fun h ↦ hj (C.mark.sub h)
      have e1 : e₂ = ei := by
        rcases hs.of_ov (w := F) (e := e₂) (by omega) with h | h | h
        · rw [h] at hoz; omega
        · exact h
        · rw [h] at hoz; omega
      have hi : ei ∉ T := e1 ▸ C.not_mem₂
      have ht' : t = eo := by
        rcases hs.of_ov (w := U) (e := t) (by omega) with h | h | h
        · exact absurd (h ▸ ht) hjT
        · exact absurd (h ▸ ht) hi
        · exact h
      subst ht'
      refine ⟨ej, e1 ▸ hs.ne₀₁, ?_⟩
      rw [ov_gOf]
      rcases h with ⟨-, -, hu, h | h⟩ | h | h
      · exact absurd ht h.2.1
      · omega
      · omega
      · omega

end Ctx

end FMarks
end FrankPermutation
end GraphPuzzles
