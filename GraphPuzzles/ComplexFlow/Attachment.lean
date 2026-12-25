module

public import GraphPuzzles.ComplexFlow.Flower

@[expose] public section

/-!
# Every attachment gives the same `φ_c(P_S)`

The paper attaches the three edges at an expanded vertex to the three vertices of its triangle in
an unspecified way.  `PSG S π` attaches the edge towards `nb x j` at `(x, π x j)`; `PS S` is the
case `π = 1`.  Every `PSG S π` is endpoint-isomorphic to `PS S` (a permutation of a triangle
either preserves or reverses its cyclic order), so Theorem 6.1 holds for every attachment.
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph

variable (S : Finset (Fin 10)) (π : Fin 10 → Equiv.Perm (Fin 3))

/-- The end `i` of the old edge `e` in `PSG S π`. -/
def attachG (e : Fin 15) (i : Fin 2) : VS S :=
  if h : pE e i ∈ S then ⟨(pE e i, π (pE e i) (slot (pE e i) (pE e (1 - i)))), Or.inl h⟩
  else ⟨(pE e i, 0), Or.inr rfl⟩

/-- **`P_S` with an arbitrary attachment `π`.** -/
def PSG : LoopMultigraph (VS S) (ES S) :=
  ⟨fun e i => Sum.elim (fun e => attachG S π e i) (fun q => triEnd S q i) e⟩

/-- Whether a permutation of `Fin 3` preserves the cyclic order. -/
def isRot (σ : Equiv.Perm (Fin 3)) : Bool := σ 1 == σ 0 + 1

theorem perm3_cases : ∀ σ : Equiv.Perm (Fin 3),
    (isRot σ = true → ∀ j, σ (j + 1) = σ j + 1) ∧ (isRot σ = false → ∀ j, σ (j + 1) + 1 = σ j) := by
  decide

/-- The vertex map `PSG S π → PS S`. -/
def attV (p : VS S) : VS S :=
  if h : p.1.1 ∈ S then ⟨(p.1.1, (π p.1.1).symm p.1.2), Or.inl h⟩ else p

theorem attV_inj : Function.Injective (attV S π) := by
  rintro ⟨⟨x, j⟩, hp⟩ ⟨⟨y, k⟩, hq⟩ h
  unfold attV at h
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, dite_eq_left, dite_eq_right,
    not_false_eq_true, Subtype.mk.injEq, Prod.mk.injEq] at h
  · obtain ⟨rfl, h⟩ := h
    simp only [Equiv.apply_eq_iff_eq] at h
    subst h; rfl
  · exact absurd (h.1 ▸ hx) hy
  · exact absurd (h.1 ▸ hy) hx
  · obtain ⟨rfl, rfl⟩ := h; rfl

/-- The map on triangle edges. -/
def attT (q : TS S) : TS S :=
  if isRot ((π q.1.1).symm) then ⟨(q.1.1, (π q.1.1).symm q.1.2), q.2⟩
  else ⟨(q.1.1, (π q.1.1).symm (q.1.2 + 1)), q.2⟩

theorem attT_inj : Function.Injective (attT S π) := by
  rintro ⟨⟨x, j⟩, hp⟩ ⟨⟨y, k⟩, hq⟩ h
  unfold attT at h
  have hxy : x = y := by
    have := congrArg (fun q : TS S => q.1.1) h
    simp only at this; split_ifs at this <;> exact this
  subst hxy
  simp only at h
  split_ifs at h <;> simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and,
    Equiv.apply_eq_iff_eq, add_left_inj] at h <;> subst h <;> rfl

/-- The edge map. -/
noncomputable def attE : ES S ≃ ES S :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective _ (attT_inj S π).bijective_of_finite)

/-- The end bijections. -/
def attEnd : ES S → Fin 2 ≃ Fin 2 :=
  Sum.elim (fun _ => Equiv.refl _)
    (fun q => if isRot ((π q.1.1).symm) then Equiv.refl _ else Equiv.swap 0 1)

theorem att_map (e : ES S) (i : Fin 2) :
    attV S π ((PSG S π).endAt e i) = (PS S).endAt (attE S π e) (attEnd S π e i) := by
  rcases e with e | ⟨⟨x, j⟩, hx⟩
  · simp only [PSG, PS, Sum.elim_inl, attE, Equiv.sumCongr_apply, Equiv.refl_apply, attEnd]
    unfold attachG attach attV
    by_cases h : pE e i ∈ S
    · simp [h]
    · simp [h]
  · simp only [PSG, PS, Sum.elim_inr, attE, Equiv.sumCongr_apply, attEnd]
    have hc := perm3_cases ((π x).symm)
    cases hr : isRot ((π x).symm)
    · have h := hc.2 hr j
      simp only [Bool.false_eq_true, ite_false]
      fin_cases i
      · simp [triEnd, attV, hx, attT, hr, h]
      · simp [triEnd, attV, hx, attT, hr]
    · have h := hc.1 hr j
      simp only [ite_true, Equiv.refl_apply]
      fin_cases i
      · simp [triEnd, attV, hx, attT, hr]
      · simp [triEnd, attV, hx, attT, hr, h]

/-- `PSG S π ≅ PS S`. -/
noncomputable def attIso : EndpointIso (PSG S π) (PS S) where
  vertexEquiv := Equiv.ofBijective _ (attV_inj S π).bijective_of_finite
  edgeEquiv := attE S π
  endEquiv := attEnd S π
  map_endAt := att_map S π

/-- **Theorem 6.1 for every attachment.** -/
theorem expansion_attach : phiC petersen ≤ phiC (PSG S π) ∧
    (phiC (PSG S π) = phiC petersen ↔ FourIndep S) := by
  rw [phiC_congr (attIso S π)]
  exact expansion S

end GraphPuzzles.ComplexFlow
