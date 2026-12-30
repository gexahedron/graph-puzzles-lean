module

public import GraphPuzzles.NineHalves.S3Statements
public import GraphPuzzles.NineHalves.S2GenMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: violating sets of alternating pairs

v1 Lemma 3.4 (`sg:violating`). The set `U` with `s(U) > 0` violates `(9, 5)`, so `|δ(U)| = 5` and
`s(U) = 3`. The basic inequality then leaves no room: `h(U) = -1`, no edge of `M` is in the cut, and
`J(U) = 5` is a sum of five terms at most `1`. A shore that induces a forest would have three
vertices of the same sign and two inner edges, both in the matching `M`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Viol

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
theorem div_altFun (hdeg : ∀ v, G.degree v = 3) (h : IsAlternating G M s) (v : V) :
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
theorem two_sum_add_exposedSum (hdeg : ∀ v, G.degree v = 3) (h : IsAlternating G M s)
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

theorem outOf_altFun_le (h : IsAlternating G M s) (U : Finset V) (e : E) :
    outOf G (altFun G M s) U e ≤ 1 := by
  unfold outOf altFun
  rcases h.sign (G.endAt e 0) with h | h <;> split_ifs <;> omega

/-- If `J(U) = |δ(U)|`, then every edge of the cut carries the value `1` out of `U`. -/
theorem outOf_eq_one (h : IsAlternating G M s) {U : Finset V}
    (hJ : outSum G (altFun G M s) U = (cutCard G U : ℤ)) {e : E} (he : Crosses G U e) :
    outOf G (altFun G M s) U e = 1 := by
  have h0 : ∑ e ∈ Finset.univ.filter (Crosses G U), (1 - outOf G (altFun G M s) U e) = 0 := by
    rw [Finset.sum_sub_distrib]
    unfold outSum cutCard at hJ
    rw [hJ]
    simp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ ↦ sub_nonneg.2 (outOf_altFun_le h U e))).1 h0 e
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
  omega

/-- The signs at the ends of a cut edge that carries the value `1` out of `U`. -/
theorem cut_signs (h : IsAlternating G M s) {U : Finset V} {e : E} (he : Crosses G U e)
    (h1 : outOf G (altFun G M s) U e = 1) :
    e ∉ M ∧ ∀ i, (G.endAt e i ∈ U → s (G.endAt e i) = 1) ∧
      (G.endAt e i ∉ U → s (G.endAt e i) = -1) := by
  unfold outOf altFun at h1
  have hM : e ∉ M := fun hM ↦ by simp [hM] at h1
  have ha := h.alt e hM
  simp only [hM, ↓reduceIte] at h1
  refine ⟨hM, Fin.forall_fin_two.2 ?_⟩
  rcases he with ⟨k0, k1⟩ | ⟨k0, k1⟩
  · simp only [k0, ↓reduceIte] at h1
    exact ⟨⟨fun _ ↦ h1, fun k ↦ absurd k0 k⟩, ⟨fun k ↦ absurd k k1, fun _ ↦ by omega⟩⟩
  · simp only [k0, ↓reduceIte] at h1
    exact ⟨⟨fun k ↦ absurd k k0, fun _ ↦ by omega⟩, ⟨fun _ ↦ by omega, fun k ↦ absurd k1 k⟩⟩

omit [DecidableEq E] in
/-- A matching has at most `|X| / 2` edges with both ends in `X`. -/
theorem two_mul_insideCard_le (hM : Frank.IsMatching G M) (X : Finset V) :
    2 * insideCard G M X ≤ X.card := by
  have h1 : ∑ v ∈ X, G.degreeIn M v ≤ X.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v _ ↦ hM v
  refine le_trans ?_ h1
  simp only [degreeIn_eq_sum]
  rw [Finset.sum_comm, insideCard, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  unfold Inside
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1]

/-- A shore with five cut edges and sum `3` or `-3` contains a circuit. -/
theorem hasCycle_of_sum (hdeg : ∀ v, G.degree v = 3) (h : IsAlternating G M s) {X : Finset V}
    (hc : cutCard G X = 5) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hs : ∑ v ∈ X, s v = 3 * ε) :
    HasCycle G X := by
  by_contra hX
  have hf := S2Gen.preForestStatement V E G hdeg X hX
  have hle : ∀ v ∈ X, 0 ≤ 1 - ε * s v := fun v _ ↦ by
    rcases hε with rfl | rfl <;> rcases h.sign v with h | h <;> rw [h] <;> norm_num
  have hsum : ∑ v ∈ X, (1 - ε * s v) = (X.card : ℤ) - 3 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    rcases hε with rfl | rfl <;> simp
  have h3 : 3 ≤ X.card := by
    have := Finset.sum_nonneg hle
    omega
  have hr : 0 < (FrankPermutation.compsIn G X).card := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
    exact Finset.card_pos.2 ⟨_, FrankPermutation.FCuts.mem_compsIn.2 ⟨v, hv, rfl⟩⟩
  have hcard : X.card = 3 := by omega
  rw [hcard] at hsum
  have hone : ∀ v ∈ X, s v = ε := fun v hv ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg hle).1 (by simpa using hsum) v hv
    rcases hε with rfl | rfl <;> omega
  have hin : insideCard G Finset.univ X ≤ insideCard G M X := by
    refine Finset.card_le_card fun e he ↦ ?_
    have hi := (Finset.mem_filter.1 he).2
    refine Finset.mem_filter.2 ⟨?_, hi⟩
    by_contra hM
    have ha := h.alt e hM
    rw [hone _ hi.1, hone _ hi.2] at ha
    omega
  have hcount := Forest.cutCountStatement V E G hdeg X
  have hmat := two_mul_insideCard_le h.matching X
  omega

/-- **v1 Lemma 3.4** (`sg:violating`). -/
theorem sgViolatingStatement (hIneq : SgIneqStatement.{u, v}) : SgViolatingStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg hcyc M s h U hpos hU
  obtain ⟨hbasic, ⟨⟨p, q, hm, hp, hq⟩, h0⟩, -, hviol⟩ := hIneq V E G hdeg M s h
  obtain ⟨hc, hs⟩ := hviol hcyc U hU
  rw [abs_of_pos hpos] at hs
  have hpq : p ≠ q := fun e ↦ by rw [e, hq] at hp; omega
  have hex : exposedSum G M s U = (if p ∈ U then 1 else 0) + if q ∈ U then -1 else 0 := by
    have h1 : U.filter (fun v ↦ v ∈ Frank.missed G M) =
        ({p, q} : Finset V).filter fun v ↦ v ∈ U := by
      ext v
      simp [hm, and_comm]
    rw [exposedSum, h1, Finset.sum_filter, Finset.sum_pair hpq, hp, hq]
  have hb := (abs_le.1 (hbasic U)).2
  rw [hs, hc] at hb
  have hpU : p ∉ U := fun k ↦ by
    simp only [k, ↓reduceIte] at hex
    split_ifs at hex <;> omega
  have hqU : q ∈ U := by
    by_contra k
    simp only [k, hpU, ↓reduceIte] at hex
    omega
  simp only [hpU, hqU, ↓reduceIte] at hex
  have hJ : outSum G (altFun G M s) U = (cutCard G U : ℤ) := by
    rw [← two_sum_add_exposedSum hdeg h, hs, hex, hc]
    norm_num
  have h2 : ∀ v ∈ Frank.missed G M, (s v = -1 → v ∈ U) ∧ (s v = 1 → v ∉ U) := by
    intro v hv
    rw [hm, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨fun k ↦ by omega, fun _ ↦ hpU⟩
    · exact ⟨fun _ ↦ hqU, fun k ↦ by omega⟩
  have h3 := fun e (he : Crosses G U e) ↦ cut_signs h he (outOf_eq_one h hJ he)
  refine ⟨⟨hc, hs⟩, h2, h3, ?_, ?_, ?_⟩
  · intro v hv e he i hi
    have k := (h3 e he).2 i
    rw [hi] at k
    by_cases hvU : v ∈ U
    · exact (h2 v hv).2 (k.1 hvU) hvU
    · exact hvU ((h2 v hv).1 (k.2 hvU))
  · exact hasCycle_of_sum hdeg h hc (Or.inl rfl) (by rw [hs]; rfl)
  · refine hasCycle_of_sum hdeg h
      ((S2Gen.preSubmodStatement V E G U U).2.2.1.trans hc) (Or.inr rfl) ?_
    have := Finset.sum_add_sum_compl U s
    omega

end S3Viol
end NineHalves
end GraphPuzzles
