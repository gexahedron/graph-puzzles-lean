module

public import GraphPuzzles.FrankPermutation.FStepBLocal

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Lane `fstepb`: the other edges

A unit arc of `g'` other than `zw` that passes the local test and is deletable in `g` is deletable
in `g'`, if the root `d = Br` is blocked: otherwise a cut without spokes would consist of four
aligned edges of `P`, and no edge of `P ∪ S` for the root `d` would cross it.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FStepB

open LoopMultigraph Frank RemovableCircuits BergeFulkersonPermutation SixFlow FiveFlowOddness
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n} {U : PEdge n → ℤ} {E κ : ℕ}

theorem sh_add_n (i : Fin n) (j : ℕ) : sh i (n + j) = sh i j := by
  apply Fin.ext
  simp only [sh]
  rw [show i.val + (n + j) = i.val + j + n by omega, Nat.add_mod_right]

/-- A vertex set without crossing edges of `F` is a union of components. -/
theorem conn_closed {F : Finset (PEdge n)} {X : Finset (Bool × Fin n)}
    (h : ∀ e ∈ F, ¬ Crosses (permGraph π) X e) {a b : Bool × Fin n}
    (hab : FConn (permGraph π) F a b) (ha : a ∈ X) : b ∈ X := by
  induction hab with
  | refl => exact ha
  | tail _ hs ih =>
    obtain ⟨e, he, h1⟩ := hs
    have hc := h e he
    rw [crosses_iff_ne] at hc
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hc <;> tauto

/-- Three positions of crossing edges on a rim with exactly two crossing edges. -/
theorem two_cross {X : Finset (Bool × Fin n)} {b : Bool} (h : rimCross π X b = 2)
    {i₁ i₂ i₃ : Fin n} (h1 : Crosses (permGraph π) X (.inl (b, i₁)))
    (h2 : Crosses (permGraph π) X (.inl (b, i₂))) (h3 : Crosses (permGraph π) X (.inl (b, i₃)))
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) : i₂ = i₃ := by
  by_contra h23
  have hsub : ({i₁, i₂, i₃} : Finset (Fin n)) ⊆
      Finset.univ.filter fun i : Fin n ↦ Crosses (permGraph π) X (.inl (b, i)) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  rw [Finset.card_eq_three.2 ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩] at hc
  unfold rimCross at h
  omega

namespace Data

variable (D : Data π r U E κ)
include D

/-- The last contradiction: a cut with two edges on the first rim, without spokes, all of whose
edges are in `P`, with `r, d` on one side and `k` on the other. -/
theorem no_cut {X : Finset (Bool × Fin n)}
    (hbl : FConn (permGraph π) (PSet π (up π r) ∪ SSet (up π r)) (true, π r) (true, sh (π r) 2))
    (h2 : rimCross π X false = 2) (hsp : ∀ i, ¬ Crosses (permGraph π) X (.inr i))
    (hP : ∀ v, Crosses (permGraph π) X (.inl v) → rank π r v % 2 = 1)
    (ha : (false, r) ∈ X) (hb : (true, π r) ∈ X) (hz : (true, sh (π r) 1) ∈ X)
    (hw : (true, sh (π r) 2) ∉ X) : False := by
  have ho := D.odd
  have hEe := D.E_even
  have hEl := D.E_lt
  have hκ := D.κ_lt
  -- the vertices of the first rim over `d` and `k`
  have hd : (false, sh r E) ∈ X := by
    have h := hsp (up π r)
    rw [crosses_iff_ne, end_spoke_zero, end_spoke_one, pi_d, D.d_eq] at h
    tauto
  have hk : (false, sh r κ) ∉ X := by
    have h := hsp (up π (up π r))
    rw [crosses_iff_ne, end_spoke_zero, end_spoke_one, pi_k, D.k_eq] at h
    tauto
  obtain ⟨m₁, -, hm₁, hp₁, hq₁⟩ := exists_change (p := fun m ↦ (false, sh r m) ∈ X)
    (Nat.zero_le κ) (by rwa [sh_zero]) hk
  obtain ⟨m₂, hm₂, hm₂', hp₂, hq₂⟩ := exists_change (p := fun m ↦ (false, sh r m) ∉ X)
    hκ.le hk (by simpa using hd)
  have hc₁ : Crosses (permGraph π) X (.inl (false, sh r m₁)) := by
    rw [crosses_iff_ne, end_rim_zero, end_rim_one, sh_sh]; tauto
  have hc₂ : Crosses (permGraph π) X (.inl (false, sh r m₂)) := by
    rw [crosses_iff_ne, end_rim_zero, end_rim_one, sh_sh]; tauto
  -- no edge of `P` for the root `d` crosses the cut
  have hno : ∀ e ∈ PSet π (up π r) ∪ SSet (up π r), ¬ Crosses (permGraph π) X e := by
    rintro (⟨b, q⟩ | i) he hc
    · have hr := hP _ hc
      have hrd : rank π (up π r) (b, q) % 2 = 1 := by
        rcases Finset.mem_union.1 he with h | h
        · exact (mem_P _).1 h
        · exact absurd h (inl_not_mem_S _)
      cases b
      · obtain ⟨j, rfl, hj⟩ : ∃ j, sh r j = q ∧ j < n := ⟨_, sh_off r q, off_lt _ _⟩
        rw [rank_A hj] at hr
        have hjE : j < E := by
          by_contra hjE
          have h12 : sh r m₁ ≠ sh r m₂ := by
            rw [ne_eq, sh_inj r (by omega) (by omega)]; omega
          have h13 : sh r m₁ ≠ sh r j := by
            rw [ne_eq, sh_inj r (by omega) (by omega)]; omega
          have := (sh_inj r (by omega) hj).1 (two_cross h2 hc₁ hc₂ hc h12 h13)
          omega
        have hq : sh r j = sh (up π r) (n - E + j) := by
          rw [D.d_eq, sh_sh, show E + (n - E + j) = n + j by omega, sh_add_n]
        rw [hq, rank_A (by omega)] at hrd
        omega
      · obtain ⟨j, rfl, hj⟩ : ∃ j, sh (π r) j = q ∧ j < n := ⟨_, sh_off (π r) q, off_lt _ _⟩
        rw [rank_B hj] at hr
        have hq : sh (π r) j = sh (π (up π r)) (j - 1) := by
          rw [pi_d, sh_sh, show 1 + (j - 1) = j by omega]
        rw [hq, rank_B (by omega)] at hrd
        omega
    · exact hsp i hc
  exact hw (conn_closed hno hbl hb)

/-- The part "The other edges" of the proof. -/
theorem other (hE : StrongExitStatement.{0, 0}) (hC : CyclicExitStatement.{0, 0})
    (hM : ModelCutsStatement) (hO : OutWeightStatement.{0, 0})
    (hbl : FConn (permGraph π) (PSet π (up π r) ∪ SSet (up π r)) (true, π r) (true, sh (π r) 2))
    (hs : IsStrong (permGraph π) (orientationOf (stepR π r U))) {e : PEdge n}
    (hne : e ≠ zw π r) (h1 : |stepR π r U e| = 1)
    (hl : PassesLocal (permGraph π) (orientationOf (stepR π r U)) e)
    (hg : IsDeletable (permGraph π) (orientationOf (stepG r U)) e) :
    IsDeletable (permGraph π) (orientationOf (stepR π r U)) e := by
  by_contra hcon
  obtain ⟨X, ho⟩ := exists_onlyExit hE _ _ hs _ hcon
  have hcyc := hC _ _ _ _ hs _ X hl ho
  -- the other exit in `g` is `zw`
  obtain ⟨e', hne', hx⟩ := ((hE _ _ _ _).2 e).1 hg X ⟨_, ho.1.1⟩
    (fun h ↦ ho.1.2 (h ▸ Finset.mem_univ _))
  have hzw : e' = zw π r := by
    by_contra h
    exact hne' (ho.2 e' ((D.exit_iff h X).2 hx))
  subst hzw
  rw [exit_pos (by rw [D.G_zw]; omega)] at hx
  rw [zw, end_rim_zero, end_rim_one, sh_sh] at hx
  obtain ⟨hz, hw⟩ := hx
  have hin := ((hO _ _ (permGraph π) (stepR π r U) X).2.2.2 D.R_ne _ ho).2
  rw [h1, D.sum_R] at hin
  simp only [hz, hw, ↓reduceIte] at hin
  have h45 := (hM n π (by have := D.five; omega)).2.2 D.five X hcyc
  have hbzne : (.inl (true, π r) : PEdge n) ≠ zw π r := by
    simp only [zw, ne_eq, Sum.inl.injEq, Prod.mk.injEq, true_and]
    exact fun h ↦ sh_ne (by have := D.five; omega) _ h.symm
  have hbzv : stepR π r U (.inl (true, π r)) = 2 := by
    have h0 := rank_B (π := π) (r := r) (j := 0) (by have := D.five; omega)
    rw [sh_zero] at h0
    rw [R_rim hbzne, U_rim_even D.signs (by rw [h0])]
    rfl
  have hbz : .inl (true, π r) ≠ e := by
    rintro rfl
    rw [hbzv] at h1
    exact absurd h1 (by decide)
  -- `b` lies in `X`
  have hb : (true, π r) ∈ X := by
    by_contra hb
    have hc : Crosses (permGraph π) X (.inl (true, π r)) := by
      rw [crosses_iff_ne, end_rim_zero, end_rim_one]; tauto
    have hle := cutCard_add_le D.R_ne ho hc hbz
    rw [hbzv, abs_of_pos (by omega)] at hle
    by_cases ha : (false, r) ∈ X
    · have h5 := D.five_le hM hcyc (i := r)
        (by rw [crosses_iff_ne, end_spoke_zero, end_spoke_one]; tauto)
      simp only [ha, hb, ↓reduceIte] at hin
      omega
    · simp only [ha, hb, ↓reduceIte] at hin
      omega
  have ha : (false, r) ∈ X := by
    by_contra ha
    have h5 := D.five_le hM hcyc (i := r)
      (by rw [crosses_iff_ne, end_spoke_zero, end_spoke_one]; tauto)
    have hle := cutCard_le D.R_ne ho
    simp only [ha, hb, ↓reduceIte] at hin
    omega
  simp only [ha, hb, ↓reduceIte] at hin
  have hle := cutCard_le D.R_ne ho
  obtain ⟨hr, -, hsp, -⟩ := h45.2 (by omega)
  rw [spokeCross, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hsp
  refine D.no_cut hbl hr (fun i ↦ hsp (Finset.mem_univ i)) (fun v hc ↦ ?_) ha hb hz hw
  -- all edges of the cut have weight one
  have hv : |stepR π r U (.inl v)| ≤ 1 := by
    by_cases hve : .inl v = e
    · rw [hve, h1]
    · have := cutCard_add_le D.R_ne ho hc hve
      omega
  by_cases hvz : (.inl v : PEdge n) = zw π r
  · rw [Sum.inl.inj hvz, rank_B (by have := D.five; omega)]
  · rw [abs_of_pos (D.R_rim_pos hvz), R_rim hvz] at hv
    by_contra hodd
    rw [U_rim_even D.signs (by omega)] at hv
    omega

end Data

end FStepB
end FrankPermutation
end GraphPuzzles
