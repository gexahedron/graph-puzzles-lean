module

public import GraphPuzzles.NineHalves.S3Statements
public import GraphPuzzles.NineHalves.S2GenMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: the basic inequality for alternating pairs

v1 Lemma 3.3 (`sg:ineq`). For an alternating pair `(M, s)` the edge function `altFun G M s` is zero on
`M` and has the value `s v` on an edge `vw` outside `M`, read from `v` to `w`. Its divergence is
`2 s v` at a vertex covered by `M` and `3 s v` at an exposed vertex.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Ineq

open LoopMultigraph SixFlow FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {M : Finset E} {s : V → ℤ}

/-- The edge function `J` of an alternating pair: `J(v, w) = s v` for `vw ∉ M`, and `0` on `M`. -/
def altFun (G : LoopMultigraph V E) (M : Finset E) (s : V → ℤ) (e : E) : ℤ :=
  if e ∈ M then 0 else s (G.endAt e 0)

omit [DecidableEq E] in
theorem degreeIn_eq_sum (G : LoopMultigraph V E) (F : Finset E) (w : V) :
    G.degreeIn F w = ∑ e ∈ F, ((if G.endAt e 0 = w then 1 else 0) +
      (if G.endAt e 1 = w then 1 else 0)) := by
  unfold LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

omit [DecidableEq E] in
theorem degree_eq_sum (G : LoopMultigraph V E) (w : V) :
    G.degree w = ∑ e, ((if G.endAt e 0 = w then 1 else 0) +
      (if G.endAt e 1 = w then 1 else 0)) := by
  rw [← degreeIn_eq_sum]
  exact Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = w)

/-- The divergence of `J` at `v` is `s v` times the number of edges outside `M` at `v`. -/
theorem div_altFun (hdeg : ∀ v, G.degree v = 3) {holes : ℕ} (h : AlternatingWith G M s holes) (v : V) :
    div G (altFun G M s) v = (3 - (G.degreeIn M v : ℤ)) * s v := by
  have h3 : (3 : ℤ) = ∑ e, (((if G.endAt e 0 = v then 1 else 0) +
      (if G.endAt e 1 = v then 1 else 0) : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, ← degree_eq_sum, hdeg v]
    rfl
  have hM : (G.degreeIn M v : ℤ) = ∑ e, if e ∈ M then (((if G.endAt e 0 = v then 1 else 0) +
      (if G.endAt e 1 = v then 1 else 0) : ℕ) : ℤ) else 0 := by
    rw [degreeIn_eq_sum, Nat.cast_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h3, hM, ← Finset.sum_sub_distrib, Finset.sum_mul]
  unfold div
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold altFun
  by_cases he : e ∈ M
  · simp [he]
  · have ha := h.alt e he
    by_cases h0 : G.endAt e 0 = v <;> by_cases h1 : G.endAt e 1 = v
    · rw [h0, h1] at ha
      have hv : s v = 0 := by omega
      simp [he, h0, h1, hv]
    · simp [he, h0, h1]
    · rw [h1] at ha
      simp [he, h0, h1, ha]
    · simp [he, h0, h1]

/-- The identity (`eq:sg-identity`): `2 s(U) + h(U) = J(U)`. -/
theorem two_sum_add_exposedSum (hdeg : ∀ v, G.degree v = 3) {holes : ℕ} (h : AlternatingWith G M s holes)
    (U : Finset V) :
    2 * ∑ v ∈ U, s v + exposedSum G M s U = outSum G (altFun G M s) U := by
  rw [(S2Gen.preExcessStatement V E G (altFun G M s) U).1, exposedSum, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [div_altFun hdeg h]
  have hv := h.matching v
  have hm : v ∈ Frank.missed G M ↔ G.degreeIn M v = 0 := by simp [Frank.missed]
  by_cases h0 : G.degreeIn M v = 0
  · simp only [hm, h0, ↓reduceIte]
    push_cast
    ring
  · have h1 : G.degreeIn M v = 1 := by omega
    simp only [hm, h1, one_ne_zero, ↓reduceIte]
    push_cast
    ring

/-- `|J(U)|` is at most the number of edges of `δ(U)` outside `M`. -/
theorem abs_outSum_altFun_le {holes : ℕ} (h : AlternatingWith G M s holes) (U : Finset V) :
    |outSum G (altFun G M s) U| ≤ (cutCard G U : ℤ) - (crossCard G M U : ℤ) := by
  have hc : (cutCard G U : ℤ) - (crossCard G M U : ℤ) =
      ∑ e ∈ Finset.univ.filter (Crosses G U), if e ∈ M then (0 : ℤ) else 1 := by
    have h1 : crossCard G M U = ∑ e ∈ Finset.univ.filter (Crosses G U), if e ∈ M then 1 else 0 := by
      rw [← Finset.card_filter]
      unfold crossCard
      congr 1
      ext e
      simp [and_comm]
    rw [h1, cutCard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  rw [hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  have ha : |outOf G (altFun G M s) U e| = |altFun G M s e| := by
    unfold outOf
    split_ifs
    · rfl
    · exact abs_neg _
  rw [ha]
  unfold altFun
  split_ifs
  · simp
  · rcases h.sign (G.endAt e 0) with h | h <;> simp [h]

/-- v1 Lemma 3.3 (i). -/
theorem basic_ineq (hdeg : ∀ v, G.degree v = 3) {holes : ℕ} (h : AlternatingWith G M s holes) (U : Finset V) :
    |2 * ∑ v ∈ U, s v + exposedSum G M s U| ≤ (cutCard G U : ℤ) - (crossCard G M U : ℤ) := by
  rw [two_sum_add_exposedSum hdeg h]
  exact abs_outSum_altFun_le h U

omit [DecidableEq E] in
theorem cutCard_univ (G : LoopMultigraph V E) : cutCard G Finset.univ = 0 := by
  simp [cutCard, Crosses]

omit [DecidableEq E] in
theorem exposedSum_pair {p q : V} (hpq : p ≠ q) (hm : Frank.missed G M = {p, q}) (U : Finset V) :
    exposedSum G M s U = (if p ∈ U then s p else 0) + if q ∈ U then s q else 0 := by
  have h1 : U.filter (fun v ↦ v ∈ Frank.missed G M) =
      ({p, q} : Finset V).filter fun v ↦ v ∈ U := by
    ext v
    simp [hm, and_comm]
  rw [exposedSum, h1, Finset.sum_filter, Finset.sum_pair hpq]

/-- v1 Lemma 3.3 (ii). -/
theorem exposed_signs (hdeg : ∀ v, G.degree v = 3) (h : IsAlternating G M s) :
    (∃ p q, p ≠ q ∧ Frank.missed G M = {p, q} ∧ s p = 1 ∧ s q = -1) ∧ ∑ v, s v = 0 := by
  obtain ⟨p, q, hpq, hm⟩ := Finset.card_eq_two.1 h.two
  have h0 := basic_ineq hdeg h Finset.univ
  have he := ((S2Gen.preParityStatement V E G hdeg).2 Finset.univ).2 s h.sign
  rw [cutCard_univ] at h0 he
  obtain ⟨k, hk⟩ := he.2 Even.zero
  rw [exposedSum_pair hpq hm] at h0
  simp only [Finset.mem_univ, ↓reduceIte] at h0
  have h1 := abs_le.1 h0
  rcases h.sign p with hp | hp <;> rcases h.sign q with hq | hq
  · omega
  · exact ⟨⟨p, q, hpq, hm, hp, hq⟩, by omega⟩
  · exact ⟨⟨q, p, hpq.symm, by rw [hm, Finset.pair_comm], hq, hp⟩, by omega⟩
  · omega

/-- `|h(U)| ≤ 1`. -/
theorem abs_exposedSum_le (hdeg : ∀ v, G.degree v = 3) (h : IsAlternating G M s) (U : Finset V) :
    |exposedSum G M s U| ≤ 1 := by
  obtain ⟨⟨p, q, hpq, hm, hp, hq⟩, -⟩ := exposed_signs hdeg h
  rw [exposedSum_pair hpq hm, hp, hq]
  split_ifs <;> simp

/-- v1 Lemma 3.3 (iii). -/
theorem two_abs_sum_le (hdeg : ∀ v, G.degree v = 3) (h : IsAlternating G M s) (U : Finset V) :
    2 * |∑ v ∈ U, s v| ≤ (cutCard G U : ℤ) + 1 := by
  have h1 := abs_le.1 (basic_ineq hdeg h U)
  have h2 := abs_le.1 (abs_exposedSum_le hdeg h U)
  rcases abs_cases (∑ v ∈ U, s v) with h3 | h3 <;> omega

/-- **v1 Lemma 3.3** (`sg:ineq`). -/
theorem sgIneqStatement (hArith : SgArithStatement.{u, v}) : SgIneqStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg M s h
  obtain ⟨⟨p, q, -, hm, hp, hq⟩, h0⟩ := exposed_signs hdeg h
  exact ⟨basic_ineq hdeg h, ⟨⟨p, q, hm, hp, hq⟩, h0⟩, two_abs_sum_le hdeg h,
    fun hcyc U hU ↦ hArith V E G hdeg hcyc s U h.sign (two_abs_sum_le hdeg h U) hU⟩

end S3Ineq
end NineHalves
end GraphPuzzles
