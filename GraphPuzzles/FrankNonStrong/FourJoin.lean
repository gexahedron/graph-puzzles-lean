module

public import GraphPuzzles.FrankNonStrong.FourDirect

@[expose] public section

/-!
# Cyclic 4-edge cuts: joining the shores

* `join_colouring`, `join_FA`, `join_UA`: the choices on the isochromatic shore `Bᶜ`;
* `join_nonzero`, `join_value`, `join_div_zero`, `join_div_port`: the assignments `f` and `g`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B : Finset V} {j : Fin 4 → E} {X Y Z : Fin 3}

/-! ### The values of `F` and `U` -/

/-- On every edge that meets `S` at least one of `F`, `U` is not zero. -/
theorem fu_cases (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {c : E → Fin 3} {F U : E → ℤ}
    (hF : Directs G S c X Z F) (hU : Directs G S c Y Z U) {e : E} (he : Meets G S e) :
    (c e = X ∧ (F e = 1 ∨ F e = -1) ∧ U e = 0) ∨ (c e = Y ∧ F e = 0 ∧ (U e = 1 ∨ U e = -1)) ∨
      (c e = Z ∧ (F e = 1 ∨ F e = -1) ∧ (U e = 1 ∨ U e = -1)) := by
  rcases colour_cases hXY hXZ hYZ (c e) with h | h | h
  · exact .inl ⟨h, directs_val hF he (.inl h),
      directs_zero hU (by rw [h]; exact hXY) (by rw [h]; exact hXZ)⟩
  · exact .inr (.inl ⟨h, directs_zero hF (by rw [h]; exact hXY.symm) (by rw [h]; exact hYZ),
      directs_val hU he (.inl h)⟩)
  · exact .inr (.inr ⟨h, directs_val hF he (.inr h), directs_val hU he (.inr h)⟩)

theorem div_f (F U : E → ℤ) (v : V) :
    divergence G (fun e ↦ F e + 2 * U e) v = divergence G F v + 2 * divergence G U v := by
  have := divergence_lin (G := G) F U 1 2 v
  simpa only [one_mul] using this

theorem div_gA (F U : E → ℤ) (v : V) :
    divergence G (fun e ↦ 2 * F e - U e) v = 2 * divergence G F v - divergence G U v := by
  have := divergence_lin (G := G) F U 2 (-1) v
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

theorem div_gB (F U : E → ℤ) (v : V) :
    divergence G (fun e ↦ -2 * F e + U e) v = -2 * divergence G F v + divergence G U v := by
  have := divergence_lin (G := G) F U (-2) 1 v
  simpa only [one_mul] using this

theorem val_f (F U : E → ℤ) (e : E) (v : V) :
    valueAt G (fun e ↦ F e + 2 * U e) e v = valueAt G F e v + 2 * valueAt G U e v := by
  unfold valueAt; split_ifs <;> ring

theorem val_gA (F U : E → ℤ) (e : E) (v : V) :
    valueAt G (fun e ↦ 2 * F e - U e) e v = 2 * valueAt G F e v - valueAt G U e v := by
  unfold valueAt; split_ifs <;> ring

theorem val_gB (F U : E → ℤ) (e : E) (v : V) :
    valueAt G (fun e ↦ -2 * F e + U e) e v = -2 * valueAt G F e v + valueAt G U e v := by
  unfold valueAt; split_ifs <;> ring

/-! ### The isochromatic shore -/

theorem join_colouring (hP : PatternsStatement.{u, v}) (hB : IsFourSetting G B j) (X : Fin 3) :
    ∃ c, IsShoreColouring G Bᶜ c ∧ ∀ i, c (j i) = X :=
  recolour (num_compl hB.numbering) (setting_patterns hP hB).2 (κ := fun _ ↦ X) (fun _ ↦ rfl)

/-- The `XZ`-paths join the terminals of a pair. -/
theorem join_paths (hP : PatternsStatement.{u, v}) (hk : KempeStatement.{u, v})
    (hB : IsFourSetting G B j) (hXZ : X ≠ Z) {c : E → Fin 3} (hc : IsShoreColouring G Bᶜ c)
    (hX : ∀ i, c (j i) = X) :
    SameKempe G Bᶜ c X Z (j 0) (j 1) ∧ SameKempe G Bᶜ c X Z (j 2) (j 3) ∧
      ¬ SameKempe G Bᶜ c X Z (j 0) (j 2) ∧ ¬ SameKempe G Bᶜ c X Z (j 2) (j 0) := by
  have hj := num_compl hB.numbering
  have hiso : ∀ {c}, IsShoreColouring G Bᶜ c → c (j 0) = c (j 1) ∧ c (j 2) = c (j 3) := fun hc ↦
    iso_eq hP hB.snark hB.critical (shore_compl hB.shore) hj (setting_patterns hP hB).2 hB.pairs hc
  have key : ∀ i i', i ≠ i' →
      (∀ {c}, IsShoreColouring G Bᶜ c → c (j i) = c (j i')) →
      SameKempe G Bᶜ c X Z (j i) (j i') ∧
        ∀ k, SameKempe G Bᶜ c X Z (j i) (j k) → k = i ∨ k = i' := by
    intro i i' hii' h
    obtain ⟨f, -, -, -, h1, -, huniq, c', hc', c1, -, c3, -⟩ :=
      kempe_end hk hB.snark hc hXZ (num_port hj i) (.inl (hX i))
    have hf : f = j i' := by
      by_contra hne
      have h2 := h hc'
      rw [c1, c3 _ (num_port hj i') (fun h' ↦ hii' (hj.1 h').symm) (Ne.symm hne), hX, hX,
        Equiv.swap_apply_left] at h2
      exact hXZ h2.symm
    subst hf
    exact ⟨h1, fun k hk ↦ (huniq _ (num_port hj k) hk).imp (fun h ↦ hj.1 h) fun h ↦ hj.1 h⟩
  have k0 := key 0 1 (by decide) fun hc ↦ (hiso hc).1
  have k2 := key 2 3 (by decide) fun hc ↦ (hiso hc).2
  exact ⟨k0.1, k2.1, fun h ↦ absurd (k0.2 2 h) (by decide), fun h ↦ absurd (k2.2 0 h) (by decide)⟩

theorem join_FA (hP : PatternsStatement.{u, v}) (hk : KempeStatement.{u, v})
    (hkd : KempeDirectStatement.{u, v}) (hB : IsFourSetting G B j) (hXZ : X ≠ Z) {c : E → Fin 3}
    (hc : IsShoreColouring G Bᶜ c) (hX : ∀ i, c (j i) = X) {x₀ x₂ : ℤ} (h0 : x₀ = 1 ∨ x₀ = -1)
    (h2 : x₂ = 1 ∨ x₂ = -1) :
    ∃ FA, Directs G Bᶜ c X Z FA ∧
      valueAt G FA (j 0) (innerEnd G Bᶜ (j 0)) = x₀ ∧
      valueAt G FA (j 1) (innerEnd G Bᶜ (j 1)) = -x₀ ∧
      valueAt G FA (j 2) (innerEnd G Bᶜ (j 2)) = x₂ ∧
      valueAt G FA (j 3) (innerEnd G Bᶜ (j 3)) = -x₂ := by
  have hj := num_compl hB.numbering
  obtain ⟨p1, p2, p3, p4⟩ := join_paths hP hk hB hXZ hc hX
  obtain ⟨U, hU, u0, u2⟩ := direct_two hkd hB.snark hc hXZ (innerEnd_at (S := Bᶜ) (j 0))
    (innerEnd_at (S := Bᶜ) (j 2)) (meets_of_port (num_port hj 0)) (meets_of_port (num_port hj 2))
    (.inl (hX 0)) (.inl (hX 2)) p3 p4 h0 h2
  refine ⟨U, hU, u0, ?_, u2, ?_⟩
  · rw [direct_opp hkd hB.snark hc hXZ hU (num_port hj 0) (num_port hj 1)
      (fun h ↦ absurd (hj.1 h) (by decide)) (.inl (hX 0)) p1, u0]
  · rw [direct_opp hkd hB.snark hc hXZ hU (num_port hj 2) (num_port hj 3)
      (fun h ↦ absurd (hj.1 h) (by decide)) (.inl (hX 2)) p2, u2]

theorem join_UA (hkd : KempeDirectStatement.{u, v}) (hG : IsSnark G) (hYZ : Y ≠ Z)
    {c : E → Fin 3} (hc : IsShoreColouring G S c) {w : V} (hw : w ∈ S) {y : ℤ}
    (hy : y = 1 ∨ y = -1) :
    ∃ U, Directs G S c Y Z U ∧ ∃ e, AtVertex G e w ∧ c e = Y ∧ valueAt G U e w = y := by
  obtain ⟨s, hs, -, -⟩ := star hG.simple.loopless hG.cubic hc hw
  obtain ⟨U, hU, h⟩ := direct_one hkd hG hc hYZ (hs Y).1 (meets_of_at hw (hs Y).1) (.inl (hs Y).2) hy
  exact ⟨U, hU, _, (hs Y).1, (hs Y).2, h⟩

/-! ### The assignments `f` and `g` -/

theorem meets_compl {e : E} (h : ¬ Inside G B e) : Meets G Bᶜ e := by
  unfold Inside at h
  unfold Meets
  simp only [Finset.mem_compl]
  tauto

theorem join_nonzero (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {cA cB : E → Fin 3}
    {FA UA FB UB : E → ℤ} (hFA : Directs G Bᶜ cA X Z FA) (hUA : Directs G Bᶜ cA Y Z UA)
    (hFB : Directs G B cB X Z FB) (hUB : Directs G B cB Y Z UB) (e : E) :
    joinF G B FA UA FB UB e ≠ 0 ∧ joinG G B FA UA FB UB e ≠ 0 := by
  unfold joinF joinG
  split_ifs with h
  · rcases fu_cases hXY hXZ hYZ hFB hUB (.inl h.1) with h | h | h <;> omega
  · rcases fu_cases hXY hXZ hYZ hFA hUA (meets_compl h) with h | h | h <;> omega

theorem join_value (hj : IsNumbering G B j) (hXY : X ≠ Y) (hXZ : X ≠ Z) {cA : E → Fin 3}
    {FA UA FB UB : E → ℤ} (hX : ∀ i, cA (j i) = X) (hUA : Directs G Bᶜ cA Y Z UA) (i : Fin 4) :
    valueAt G (joinF G B FA UA FB UB) (j i) (innerEnd G B (j i)) =
        -valueAt G FA (j i) (innerEnd G Bᶜ (j i)) ∧
      valueAt G (joinG G B FA UA FB UB) (j i) (innerEnd G B (j i)) =
        -2 * valueAt G FA (j i) (innerEnd G Bᶜ (j i)) := by
  have hp := num_port hj i
  have hni : ¬ Inside G B (j i) := fun h ↦ inside_not_port h hp
  have hU : UA (j i) = 0 := directs_zero hUA (by rw [hX]; exact hXY) (by rw [hX]; exact hXZ)
  have h1 : joinF G B FA UA FB UB (j i) = FA (j i) := by simp [joinF, hni, hU]
  have h2 : joinG G B FA UA FB UB (j i) = 2 * FA (j i) := by simp [joinG, hni, hU]
  rw [valueAt_compl hp, valueAt_congr h1]
  refine ⟨by ring, ?_⟩
  unfold valueAt
  rw [h2]
  split_ifs <;> ring

/-- An edge at a vertex of `B` has both ends in `B` or is the terminal there. -/
theorem inside_or_port {x : V} (hx : x ∈ B) {e : E} (he : AtVertex G e x) :
    Inside G B e ∨ (e ∈ ports G B ∧ x = innerEnd G B e) := by
  rcases port_or_inside (meets_of_at hx he) with h | h
  · exact .inr ⟨h, eq_innerEnd h hx he⟩
  · exact .inl h

/-- `f` and `g` near a vertex outside `B`. -/
theorem join_outside {x : V} (hx : x ∉ B) {e : E} (he : AtVertex G e x) : ¬ Inside G B e := by
  intro h
  rcases at_iff.1 he with h' | h'
  · exact hx (h' ▸ h.1)
  · exact hx (h' ▸ h.2)

theorem join_div_zero (hj : IsNumbering G B j) {cA cB : E → Fin 3} {FA UA FB UB : E → ℤ}
    (hFA : Directs G Bᶜ cA X Z FA) (hUA : Directs G Bᶜ cA Y Z UA)
    (hFB : Directs G B cB X Z FB) (hUB : Directs G B cB Y Z UB) {x : V}
    (hx : ∀ i, x ≠ innerEnd G B (j i)) :
    divergence G (joinF G B FA UA FB UB) x = 0 ∧ divergence G (joinG G B FA UA FB UB) x = 0 := by
  by_cases hxB : x ∈ B
  · have hin : ∀ e, AtVertex G e x → Inside G B e := fun e he ↦
      (inside_or_port hxB he).resolve_right fun h ↦ by
        obtain ⟨i, rfl⟩ := num_exists hj h.1
        exact hx i h.2
    constructor
    · rw [divergence_congr (U' := fun e ↦ FB e + 2 * UB e) fun e he ↦ by simp [joinF, hin e he],
        div_f, hFB.2 x hxB, hUB.2 x hxB]
      rfl
    · rw [divergence_congr (U' := fun e ↦ -2 * FB e + UB e) fun e he ↦ by simp [joinG, hin e he],
        div_gB, hFB.2 x hxB, hUB.2 x hxB]
      rfl
  · have hx' : x ∈ Bᶜ := Finset.mem_compl.2 hxB
    constructor
    · rw [divergence_congr (U' := fun e ↦ FA e + 2 * UA e) fun e he ↦ by
        simp [joinF, join_outside hxB he], div_f, hFA.2 x hx', hUA.2 x hx']
      rfl
    · rw [divergence_congr (U' := fun e ↦ 2 * FA e - UA e) fun e he ↦ by
        simp [joinG, join_outside hxB he], div_gA, hFA.2 x hx', hUA.2 x hx']
      rfl

/-- If `h` agrees with `k` on the edges inside `B` and `k` has divergence zero at `B_i`, then the
divergence of `h` there is the difference of the values of the joining edge. -/
theorem div_port (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hd : DistinctPorts G B) {p : E}
    (hp : p ∈ ports G B) {h k : E → ℤ} (hin : ∀ e, Inside G B e → h e = k e)
    (hk : divergence G k (innerEnd G B p) = 0) :
    divergence G h (innerEnd G B p) =
      valueAt G h p (innerEnd G B p) - valueAt G k p (innerEnd G B p) := by
  rw [← sub_zero (divergence G h _), ← hk, divergence_eq_sum hl, divergence_eq_sum hl,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single p (fun e _ hne ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h
  by_cases he : AtVertex G e (innerEnd G B p)
  · rcases inside_or_port (innerEnd_mem hp) he with h' | h'
    · rw [valueAt_congr (hin e h'), sub_self]
    · exact absurd h'.2.symm (hd e h'.1 p hp hne)
  · rw [valueAt_of_not he, valueAt_of_not he, sub_self]

theorem join_div_port (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hd : DistinctPorts G B)
    (hj : IsNumbering G B j) {cB : E → Fin 3} {FA UA FB UB : E → ℤ}
    (hFB : Directs G B cB X Z FB) (hUB : Directs G B cB Y Z UB) (i : Fin 4) :
    divergence G (joinF G B FA UA FB UB) (innerEnd G B (j i)) =
        valueAt G (joinF G B FA UA FB UB) (j i) (innerEnd G B (j i)) -
          valueAt G (fun e ↦ FB e + 2 * UB e) (j i) (innerEnd G B (j i)) ∧
      divergence G (joinG G B FA UA FB UB) (innerEnd G B (j i)) =
        valueAt G (joinG G B FA UA FB UB) (j i) (innerEnd G B (j i)) -
          valueAt G (fun e ↦ -2 * FB e + UB e) (j i) (innerEnd G B (j i)) := by
  have hp := num_port hj i
  have hb := innerEnd_mem hp
  constructor
  · refine div_port hl hd hp (fun e he ↦ by simp [joinF, he]) ?_
    rw [div_f, hFB.2 _ hb, hUB.2 _ hb]
    rfl
  · refine div_port hl hd hp (fun e he ↦ by simp [joinG, he]) ?_
    rw [div_gB, hFB.2 _ hb, hUB.2 _ hb]
    rfl

end Four
end FrankNonStrong
end GraphPuzzles
