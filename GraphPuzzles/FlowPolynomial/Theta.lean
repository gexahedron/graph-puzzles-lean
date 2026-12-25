module

public import GraphPuzzles.FlowPolynomial.EdgeSets

@[expose] public section

/-!
# Lemma theta: the lollipop argument

Let `G` be a loopless cubic multigraph without a Hamiltonian cycle (hypothesis `hham`: no
connected spanning subgraph has all degrees `2`), and fix distinct vertices `u, v`.  The paper's Lemma theta says that the
number of spanning theta subgraphs with branch vertices `u, v` is even; the argument is
Thomason's lollipop method.

We follow the paper's double counting of pairs `(K, e)`: `K` a lollipop at `u` whose cycle passes
through `v`, and `e` an edge outside `K` at the tip.  Each lollipop gives two pairs; grouping
the pairs by `J = K + e`, the paper's case analysis (barbell / theta graph, `x = v` or not)
becomes a parity computation with the four `F₂`-flows of `J`:
a lollipop is a connected spanning subgraph with the prescribed degrees whose cycle passes through
`v` (some `F₂`-flow of `K` is `1` at an edge at `v`); `J - e` is connected iff `e` lies in the
support of a flow of `J`; and the number of `e` at the second branch vertex `x` for which `J - e`
is such a lollipop is congruent mod `2` to the number `B` of flows of `J` through `v`, which is
odd exactly for theta graphs with branch vertices `u, v`.

Theta graphs are encoded as connected spanning subgraphs `J` with degree `3` at `u, v`, degree
`2` elsewhere, in which every edge at `v` lies in a cycle (`IsTheta'`); `all_NB_of_theta'` shows
that then every edge of `J` lies in a cycle.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph
open scoped BigOperators
open Classical

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Defs

variable (G : LoopMultigraph V E)

/-- The flow `w` passes through `v`. -/
def Tch (v : V) (w : E → F₂) : Prop := ∃ e ∈ inc G v, w e = 1

/-- The vertex `v` lies on a cycle of `K`. -/
def OnCyc (K : Finset E) (v : V) : Prop := ∃ w ∈ Fl G K, Tch G v w

/-- A lollipop at `u` whose cycle passes through `v`. -/
def Lol (u v : V) (K : Finset E) : Prop :=
  Conn G K ∧ dg G K u = 3 ∧ (∃ t, dg G K t = 1 ∧ ∀ y, y ≠ u → y ≠ t → dg G K y = 2) ∧
    OnCyc G K v

/-- The edges outside `K` at a vertex of degree `1` in `K`. -/
noncomputable def tipE (K : Finset E) : Finset E :=
  Finset.univ.filter fun e ↦ e ∉ K ∧ (dg G K (G.endAt e 0) = 1 ∨ dg G K (G.endAt e 1) = 1)

/-- The pairs `(K, e)` of the lollipop argument. -/
noncomputable def lolPairs (u v : V) : Finset (Σ _ : Finset E, E) :=
  (Finset.univ.filter (Lol G u v)).sigma (tipE G)

/-- The edges `e` of `J` such that `(J - e, e)` is a pair. -/
noncomputable def fib (u v : V) (J : Finset E) : Finset E :=
  J.filter fun e ↦ Lol G u v (J.erase e) ∧ e ∈ tipE G (J.erase e)

/-- `J` is connected, `u` and `x` have degree `3` and all other vertices degree `2`. -/
def Bi (u x : V) (J : Finset E) : Prop :=
  Conn G J ∧ dg G J u = 3 ∧ x ≠ u ∧ dg G J x = 3 ∧ ∀ y, y ≠ u → y ≠ x → dg G J y = 2

/-- A spanning theta subgraph with branch vertices `u, v`, in the form used by the lollipop
argument. -/
def IsTheta' (u v : V) (J : Finset E) : Prop :=
  Conn G J ∧ dg G J u = 3 ∧ dg G J v = 3 ∧ (∀ y, y ≠ u → y ≠ v → dg G J y = 2) ∧
    ∀ e ∈ J ∩ inc G v, NB G J e

end Defs

section Lollipop

variable (G : LoopMultigraph V E) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
  (hc : ∀ v, G.degree v = 3) (hham : ∀ J : Finset E, Conn G J → (∀ y, dg G J y = 2) → False)

include hl hc in
theorem card_inc_three (y : V) : (inc G y).card = 3 := by rw [card_inc G hl, hc]

include hl hc in
/-- Each lollipop gives two pairs. -/
theorem card_tipE {u v : V} {K : Finset E} (hK : Lol G u v K) : (tipE G K).card = 2 := by
  obtain ⟨-, hu, ⟨t, ht, ht2⟩, -⟩ := hK
  have hdeg1 : ∀ a, dg G K a = 1 ↔ a = t := fun a ↦ by
    constructor
    · intro ha
      by_contra hat
      by_cases hau : a = u
      · rw [hau, hu] at ha; exact absurd ha (by decide)
      · rw [ht2 a hau hat] at ha; exact absurd ha (by decide)
    · rintro rfl; exact ht
  have : tipE G K = inc G t \ K := by
    ext e
    simp only [tipE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hdeg1,
      mem_inc]
    tauto
  rw [this]
  have h := Finset.card_sdiff_add_card_inter (inc G t) K
  rw [Finset.inter_comm] at h
  have h3 := card_inc_three G hl hc t
  unfold dg at ht
  omega

include hl hc in
theorem card_lolPairs (u v : V) :
    (lolPairs G u v).card = 2 * (Finset.univ.filter (Lol G u v)).card := by
  unfold lolPairs
  rw [Finset.card_sigma, Finset.sum_congr rfl fun K hK ↦ card_tipE G hl hc
    (Finset.mem_filter.mp hK).2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Regrouping the pairs by `J = K + e`. -/
theorem card_lolPairs_eq_sum (u v : V) :
    (lolPairs G u v).card = ∑ J : Finset E, (fib G u v J).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨K, e⟩ hp
    simp only [lolPairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have heK : e ∉ K := (Finset.mem_filter.mp hp.2).2.1
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fib, Finset.mem_filter,
      Finset.mem_insert_self, Finset.erase_insert heK]
    exact hp
  · rintro ⟨J, e⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fib, Finset.mem_filter] at hp
    simp only [lolPairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2
  · rintro ⟨K, e⟩ hp
    simp only [lolPairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have heK : e ∉ K := (Finset.mem_filter.mp hp.2).2.1
    simp [Finset.erase_insert heK]
  · rintro ⟨J, e⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fib, Finset.mem_filter] at hp
    simp [Finset.insert_erase hp.1]

/-! ### The structure of `J` -/

include hl in
theorem card_of_bi {u x : V} {J : Finset E} (hB : Bi G u x J) : J.card = Fintype.card V + 1 := by
  obtain ⟨-, hu, hxu, hx, h2⟩ := hB
  have hd : ∀ y, dg G J y = 2 + (if y = u then 1 else 0) + (if y = x then 1 else 0) := by
    intro y
    by_cases hyu : y = u
    · subst hyu; simp [hu, Ne.symm hxu]
    · by_cases hyx : y = x
      · subst hyx; simp [hx, hxu]
      · simp [h2 y hyu hyx, hyu, hyx]
  have hs := sum_dg G hl J
  simp_rw [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  omega

include hl in
theorem card_Fl_of_bi {u x : V} {J : Finset E} (hB : Bi G u x J) : (Fl G J).card = 4 := by
  have : Nonempty V := ⟨u⟩
  have h := (conn_iff_card G J).mp hB.1
  rw [card_of_bi G hl hB, pow_add, pow_add] at h
  have : (Fl G J).card * 2 ^ Fintype.card V = 4 * 2 ^ Fintype.card V := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) this

include hl in
theorem card_Fl_erase_of_NB {u x : V} {J : Finset E} (hB : Bi G u x J) {e : E} (hNB : NB G J e) :
    (Fl G (J.erase e)).card = 2 := by
  obtain ⟨w₀, hw₀, h1⟩ := hNB
  have := card_filter_one_eq G J e hw₀ h1
  have := card_filter_zero_add_one G J e
  have := card_Fl_of_bi G hl hB
  rw [Fl_erase]
  omega

include hl in
/-- `J - e` is connected iff `e` lies on a cycle of `J`. -/
theorem conn_erase_iff {u x : V} {J : Finset E} (hB : Bi G u x J) {e : E} (he : e ∈ J) :
    Conn G (J.erase e) ↔ NB G J e := by
  have : Nonempty V := ⟨u⟩
  rw [conn_iff_card, Finset.card_erase_of_mem he, card_of_bi G hl hB, Nat.add_sub_cancel]
  constructor
  · intro h
    by_contra hn
    rw [Fl_erase, card_filter_zero_of_not_NB G J hn, card_Fl_of_bi G hl hB, pow_succ] at h
    have : 4 * 2 ^ Fintype.card V = 2 * 2 ^ Fintype.card V := by rw [h]; ring
    have := Nat.eq_of_mul_eq_mul_right (by positivity) this
    omega
  · intro h
    rw [card_Fl_erase_of_NB G hl hB h, pow_succ, mul_comm]

/-- The ends of an edge meeting two distinct vertices `u, x` are `u` and `x`. -/
theorem eq_of_inc_of_inc {u x y : V} (hux : u ≠ x) {e : E} (hu : e ∈ inc G u)
    (hx : e ∈ inc G x) (hy : e ∈ inc G y) : y = u ∨ y = x := by
  rw [mem_inc] at hu hx hy
  rcases hu with hu | hu <;> rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    first
      | exact absurd (hu.symm.trans hx) hux
      | exact Or.inl (hy.symm.trans hu)
      | exact Or.inr (hy.symm.trans hx)

include hl in
/-- The other end of an edge at `x`. -/
theorem exists_other_end {x : V} {e : E} (hx : e ∈ inc G x) :
    ∃ a, a ≠ x ∧ e ∈ inc G a ∧ ∀ y, e ∈ inc G y → y = x ∨ y = a := by
  rw [mem_inc] at hx
  rcases hx with hx | hx
  · refine ⟨G.endAt e 1, fun h ↦ hl e (hx.trans h.symm), mem_inc.mpr (Or.inr rfl), fun y hy ↦ ?_⟩
    rcases mem_inc.mp hy with hy | hy
    · exact Or.inl (hy.symm.trans hx)
    · exact Or.inr hy.symm
  · refine ⟨G.endAt e 0, fun h ↦ hl e (h.trans hx.symm), mem_inc.mpr (Or.inl rfl), fun y hy ↦ ?_⟩
    rcases mem_inc.mp hy with hy | hy
    · exact Or.inr hy.symm
    · exact Or.inl (hy.symm.trans hx)

include hl hc hham in
/-- The fibre over `J`: the edges `e` at the second branch vertex that lie on a cycle of `J` and
for which `v` lies on the cycle of the lollipop `J - e`. -/
theorem fib_eq {u v x : V} {J : Finset E} (hB : Bi G u x J) :
    fib G u v J = (J ∩ inc G x).filter fun e ↦ NB G J e ∧ OnCyc G (J.erase e) v := by
  obtain ⟨hconn, hu, hxu, hx, h2⟩ := hB
  have hB : Bi G u x J := ⟨hconn, hu, hxu, hx, h2⟩
  ext e
  simp only [fib, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨heJ, ⟨hKc, hKu, ⟨t, ht, ht2⟩, hcyc⟩, -⟩
    have heu : e ∉ inc G u := by
      intro h
      have := dg_erase G heJ u
      rw [ite_eq_left h] at this
      omega
    have hex : e ∈ inc G x := by
      by_contra hex
      have hend : ∀ i, G.endAt e i = t := by
        intro i
        have hi : e ∈ inc G (G.endAt e i) := by
          rw [mem_inc]; fin_cases i
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hiu : G.endAt e i ≠ u := fun h ↦ heu (h ▸ hi)
        have hix : G.endAt e i ≠ x := fun h ↦ hex (h ▸ hi)
        have hd := dg_erase G heJ (G.endAt e i)
        rw [ite_eq_left hi, h2 _ hiu hix] at hd
        by_contra hit
        rw [ht2 _ hiu hit] at hd
        omega
      exact hl e ((hend 0).trans (hend 1).symm)
    exact ⟨⟨heJ, hex⟩, (conn_erase_iff G hl hB heJ).mp hKc, hcyc⟩
  · rintro ⟨⟨heJ, hex⟩, hNB, hcyc⟩
    have hKc := (conn_erase_iff G hl hB heJ).mpr hNB
    have heu : e ∉ inc G u := by
      intro heu
      refine hham _ hKc fun y ↦ ?_
      have hd := dg_erase G heJ y
      by_cases hyu : y = u
      · subst hyu; rw [ite_eq_left heu] at hd; omega
      · by_cases hyx : y = x
        · subst hyx; rw [ite_eq_left hex] at hd; omega
        · have : e ∉ inc G y := fun h ↦ by
            rcases eq_of_inc_of_inc G hxu.symm heu hex h with h | h
            · exact hyu h
            · exact hyx h
          rw [ite_eq_right this, h2 y hyu hyx] at hd; omega
    obtain ⟨a, hax, hea, hends⟩ := exists_other_end G hl hex
    have hau : a ≠ u := fun h ↦ heu (h ▸ hea)
    have hda : dg G (J.erase e) a = 1 := by
      have hd := dg_erase G heJ a
      rw [ite_eq_left hea, h2 a hau hax] at hd; omega
    refine ⟨heJ, ⟨hKc, ?_, ⟨a, hda, fun y hyu hya ↦ ?_⟩, hcyc⟩, ?_⟩
    · have hd := dg_erase G heJ u
      rw [ite_eq_right heu] at hd; omega
    · have hd := dg_erase G heJ y
      by_cases hyx : y = x
      · subst hyx; rw [ite_eq_left hex] at hd; omega
      · have : e ∉ inc G y := fun h ↦ by
          rcases hends y h with h | h
          · exact hyx h
          · exact hya h
        rw [ite_eq_right this, h2 y hyu hyx] at hd; omega
    · simp only [tipE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_erase,
        not_false_eq_true]
      rcases mem_inc.mp hea with h | h
      · left; rw [h]; exact hda
      · right; rw [h]; exact hda

include hl hc in
theorem fib_eq_empty {u v : V} {J : Finset E} (hB : ¬ ∃ x, Bi G u x J) : fib G u v J = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [fib, Finset.mem_filter] at he
  obtain ⟨heJ, ⟨hKc, hKu, ⟨t, ht, ht2⟩, -⟩, hetip⟩ := he
  apply hB
  have heu : e ∉ inc G u := by
    intro h
    have hd := dg_erase G heJ u
    rw [ite_eq_left h] at hd
    have := dg_le G J u
    rw [card_inc_three G hl hc] at this
    omega
  -- `e` has an end `a` of degree `1` in `K`, which is the tip; the other end is `x`.
  simp only [tipE, Finset.mem_filter, Finset.mem_univ, true_and] at hetip
  have hJdeg : ∀ y, dg G J y = dg G (J.erase e) y + if e ∈ inc G y then 1 else 0 :=
    dg_erase G heJ
  have hle : ∀ y, dg G J y ≤ 3 := fun y ↦ (dg_le G J y).trans (card_inc_three G hl hc y).le
  obtain ⟨a, ha⟩ : ∃ a, e ∈ inc G a ∧ dg G (J.erase e) a = 1 := by
    rcases hetip.2 with h | h
    · exact ⟨_, mem_inc.mpr (Or.inl rfl), h⟩
    · exact ⟨_, mem_inc.mpr (Or.inr rfl), h⟩
  have hat : a = t := by
    by_contra hat
    have hau : a ≠ u := fun h ↦ heu (h ▸ ha.1)
    rw [ht2 a hau hat] at ha; exact absurd ha.2 (by decide)
  obtain ⟨x, hxa, hex, hends⟩ := exists_other_end G hl ha.1
  have hxu : x ≠ u := fun h ↦ heu (h ▸ hex)
  have hxt : x ≠ t := hat ▸ hxa
  refine ⟨x, ?_, ?_, hxu, ?_, fun y hyu hyx ↦ ?_⟩
  · intro c hcK a' b'
    apply hKc c
    · intro e'
      exact hcK ⟨e'.1, Finset.mem_of_mem_erase e'.2⟩
  · rw [hJdeg, ite_eq_right heu]; exact hKu
  · rw [hJdeg, ite_eq_left hex, ht2 x hxu hxt]
  · rw [hJdeg]
    by_cases hyt : y = t
    · rw [hyt, ht, ite_eq_left (hat ▸ ha.1)]
    · have : e ∉ inc G y := fun h ↦ by
        rcases hends y h with h | h
        · exact hyt (h.trans hat)
        · exact hyx h
      rw [ite_eq_right this, ht2 y hyu hyt]

/-! ### The parity computation -/

/-- `[w e = 0] = 1 + w e` in `F₂`. -/
theorem F₂_ite_eq_zero (a : F₂) : (if a = 0 then (1 : F₂) else 0) = 1 + a := by
  revert a; decide

include hl in
/-- Summing over the three edges at `x` the number of flows through `v` vanishing at the edge
gives the number of flows through `v`, mod `2`. -/
theorem sum_A {x v : V} {J : Finset E} (hx3 : (J ∩ inc G x).card = 3) :
    (∑ e ∈ J ∩ inc G x, ((((Fl G J).filter fun w ↦ w e = 0 ∧ Tch G v w).card : ℕ) : F₂)) =
      (((Fl G J).filter (Tch G v)).card : F₂) := by
  simp_rw [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  by_cases ht : Tch G v w
  · simp only [ht, and_true, ite_true, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [F₂_ite_eq_zero]
    rw [Finset.sum_add_distrib, flow_sum_inc_zero G hl hw x, Finset.sum_const, hx3]
    decide
  · simp [ht]

include hl in
/-- The summand at an edge `e` at `x`. -/
theorem A_eq {u x v : V} {J : Finset E} (hB : Bi G u x J) (e : E) :
    ((((Fl G J).filter fun w ↦ w e = 0 ∧ Tch G v w).card : ℕ) : F₂) =
      (if NB G J e ∧ OnCyc G (J.erase e) v then 1 else 0) +
        (if NB G J e then 0 else (((Fl G J).filter (Tch G v)).card : F₂)) := by
  by_cases hNB : NB G J e
  · simp only [hNB, true_and, ite_true, add_zero]
    have hfil : ((Fl G J).filter fun w ↦ w e = 0 ∧ Tch G v w) =
        (Fl G (J.erase e)).filter (Tch G v) := by
      rw [Fl_erase, Finset.filter_filter]
    rw [hfil]
    have h2 := card_Fl_erase_of_NB G hl hB hNB
    have hsub : (Fl G (J.erase e)).filter (Tch G v) ⊆ (Fl G (J.erase e)).erase 0 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      refine Finset.mem_erase.mpr ⟨?_, hw.1⟩
      rintro rfl
      obtain ⟨e', -, h1⟩ := hw.2
      exact zero_ne_one h1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (zero_mem_Fl G _), h2] at hle
    by_cases hc : OnCyc G (J.erase e) v
    · rw [ite_eq_left hc]
      obtain ⟨w, hw, hwt⟩ := hc
      have : 0 < ((Fl G (J.erase e)).filter (Tch G v)).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hwt⟩⟩
      have h1 : ((Fl G (J.erase e)).filter (Tch G v)).card = 1 := by omega
      rw [h1]; rfl
    · rw [ite_eq_right hc]
      have : (Fl G (J.erase e)).filter (Tch G v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun w hw ht ↦ hc ⟨w, hw, ht⟩
      rw [this]; rfl
  · simp only [hNB, false_and, ite_false, zero_add]
    congr 2
    rw [← Finset.filter_filter, card_filter_zero_of_not_NB G J hNB]

include hl in
/-- If at most two edges at `v` lie on cycles of `J`, the number of flows through `v` is even. -/
theorem B_even {v : V} {J : Finset E} (h4 : (Fl G J).card = 4)
    (hR : ((J ∩ inc G v).filter (NB G J)).card ≤ 2) :
    Even ((Fl G J).filter (Tch G v)).card := by
  by_cases hne : ((J ∩ inc G v).filter (NB G J)).Nonempty
  · obtain ⟨f, hf⟩ := hne
    rw [Finset.mem_filter, Finset.mem_inter] at hf
    have hiff : ∀ w ∈ Fl G J, Tch G v w ↔ w f = 1 := by
      intro w hw
      constructor
      · rintro ⟨e, hev, h1⟩
        have heJ : e ∈ J := by
          by_contra h; rw [(mem_Fl.mp hw).2 e h] at h1; exact zero_ne_one h1
        by_cases hef : e = f
        · rw [← hef]; exact h1
        obtain ⟨e', he', he'e, h1'⟩ :=
          exists_other_one G hl hw (Finset.mem_inter.mpr ⟨heJ, hev⟩) h1
        by_contra hf1
        have hf' : w f ≠ 1 := hf1
        have hfe' : f ≠ e' := fun h ↦ hf' (h ▸ h1')
        have hsub : ({e, e', f} : Finset E) ⊆ (J ∩ inc G v).filter (NB G J) := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨heJ, hev⟩, w, hw, h1⟩
          · exact Finset.mem_filter.mpr ⟨he', w, hw, h1'⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr hf.1, hf.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm he'e, hef]),
          Finset.card_pair (Ne.symm hfe')] at this
        omega
      · intro h1
        exact ⟨f, hf.1.2, h1⟩
    rw [Finset.filter_congr hiff]
    rcases card_filter_one_even G J f h4 with h | h <;> rw [h] <;> decide
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : (Fl G J).filter (Tch G v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro w hw ⟨e, hev, h1⟩
      have heJ : e ∈ J := by
        by_contra h; rw [(mem_Fl.mp hw).2 e h] at h1; exact zero_ne_one h1
      have : e ∈ (J ∩ inc G v).filter (NB G J) :=
        Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨heJ, hev⟩, w, hw, h1⟩
      rw [hne] at this
      exact Finset.notMem_empty _ this
    rw [this, Finset.card_empty]; exact ⟨0, rfl⟩

theorem F₂_three_count (a b c : F₂) (h : a + b + c = 0) :
    (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0) =
      2 * (if a = 1 ∨ b = 1 ∨ c = 1 then (1 : ℕ) else 0) := by
  revert a b c; decide

include hl in
/-- If all three edges at `v` lie on cycles of `J`, exactly three flows pass through `v`. -/
theorem B_eq_three {v : V} {J : Finset E} (h4 : (Fl G J).card = 4)
    (hv3 : (J ∩ inc G v).card = 3) (hNB : ∀ e ∈ J ∩ inc G v, NB G J e) :
    ((Fl G J).filter (Tch G v)).card = 3 := by
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hs⟩ := Finset.card_eq_three.mp hv3
  have hmem : ∀ e ∈ ({e₁, e₂, e₃} : Finset E), e ∈ J ∩ inc G v := fun e he ↦ hs ▸ he
  have hc : ∀ e ∈ ({e₁, e₂, e₃} : Finset E), ((Fl G J).filter fun w ↦ w e = 1).card = 2 := by
    intro e he
    obtain ⟨w₀, hw₀, h1⟩ := hNB e (hmem e he)
    have := card_filter_one_eq G J e hw₀ h1
    have := card_filter_zero_add_one G J e
    omega
  have hiff : ∀ w ∈ Fl G J, Tch G v w ↔ w e₁ = 1 ∨ w e₂ = 1 ∨ w e₃ = 1 := by
    intro w hw
    constructor
    · rintro ⟨e, hev, h1⟩
      have heJ : e ∈ J := by
        by_contra h; rw [(mem_Fl.mp hw).2 e h] at h1; exact zero_ne_one h1
      have : e ∈ ({e₁, e₂, e₃} : Finset E) := hs ▸ Finset.mem_inter.mpr ⟨heJ, hev⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> simp [h1]
    · rintro (h | h | h)
      · exact ⟨e₁, (Finset.mem_inter.mp (hmem e₁ (by simp))).2, h⟩
      · exact ⟨e₂, (Finset.mem_inter.mp (hmem e₂ (by simp))).2, h⟩
      · exact ⟨e₃, (Finset.mem_inter.mp (hmem e₃ (by simp))).2, h⟩
  have hsum : ∀ w ∈ Fl G J, w e₁ + w e₂ + w e₃ = 0 := by
    intro w hw
    have := flow_sum_inc_zero G hl hw v
    rw [hs, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at this
    rw [← this, add_assoc]
  have key : ((Fl G J).filter fun w ↦ w e₁ = 1).card + ((Fl G J).filter fun w ↦ w e₂ = 1).card +
      ((Fl G J).filter fun w ↦ w e₃ = 1).card = 2 * ((Fl G J).filter (Tch G v)).card := by
    simp_rw [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [F₂_three_count _ _ _ (hsum w hw)]
    congr 2
    exact propext (hiff w hw).symm
  rw [hc e₁ (by simp), hc e₂ (by simp), hc e₃ (by simp)] at key
  omega

include hl hc hham in
/-- **The fibre parity.** For `J` with branch vertices `u, x`, the fibre is odd exactly when
`x = v` and all edges at `v` lie on cycles of `J`. -/
theorem fib_card_F₂ {u v x : V} {J : Finset E} (hB : Bi G u x J) (huv : u ≠ v) :
    ((fib G u v J).card : F₂) = if x = v ∧ ∀ e ∈ J ∩ inc G v, NB G J e then 1 else 0 := by
  have h4 := card_Fl_of_bi G hl hB
  have hx3 : (J ∩ inc G x).card = 3 := hB.2.2.2.1
  -- the paper's case analysis, as a parity identity
  have hsumA := sum_A G hl (v := v) hx3
  rw [Finset.sum_congr rfl fun e he ↦ A_eq G hl hB e,
    Finset.sum_add_distrib] at hsumA
  have hfib : ((fib G u v J).card : F₂) = ∑ e ∈ J ∩ inc G x,
      (if NB G J e ∧ OnCyc G (J.erase e) v then (1 : F₂) else 0) := by
    rw [fib_eq G hl hc hham hB, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> rfl
  by_cases hT : x = v ∧ ∀ e ∈ J ∩ inc G v, NB G J e
  · rw [ite_eq_left hT]
    obtain ⟨rfl, hNB⟩ := hT
    have hB3 := B_eq_three G hl h4 hx3 hNB
    have hz : ∑ e ∈ J ∩ inc G x,
        (if NB G J e then (0 : F₂) else (((Fl G J).filter (Tch G x)).card : F₂)) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by rw [ite_eq_left (hNB e he)]
    rw [hz, add_zero, hB3] at hsumA
    rw [hfib, hsumA]; decide
  · rw [ite_eq_right hT]
    have hBe : Even ((Fl G J).filter (Tch G v)).card := by
      apply B_even G hl h4
      by_cases hxv : x = v
      · subst hxv
        push Not at hT
        obtain ⟨e₁, he₁, hn₁⟩ := hT rfl
        have hsub : (J ∩ inc G x).filter (NB G J) ⊆ (J ∩ inc G x).erase e₁ := by
          intro e he
          rw [Finset.mem_filter] at he
          exact Finset.mem_erase.mpr ⟨fun h ↦ hn₁ (h ▸ he.2), he.1⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem he₁, hx3] at this
        exact this
      · have hv2 : (J ∩ inc G v).card = 2 := hB.2.2.2.2 v (Ne.symm huv) (Ne.symm hxv)
        exact (Finset.card_filter_le _ _).trans hv2.le
    obtain ⟨k, hk⟩ := hBe
    have hB0 : (((Fl G J).filter (Tch G v)).card : F₂) = 0 := by
      rw [hk, Nat.cast_add, F₂_add_self]
    have hz : ∑ e ∈ J ∩ inc G x,
        (if NB G J e then (0 : F₂) else (((Fl G J).filter (Tch G v)).card : F₂)) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by rw [hB0]; split_ifs <;> rfl
    rw [hz, add_zero, hB0] at hsumA
    rw [hfib, hsumA]

include hl hc hham in
/-- **Lemma theta** (in the form used for Lemma mod16). -/
theorem theta'_even {u v : V} (huv : u ≠ v) :
    Even (Finset.univ.filter (IsTheta' G u v)).card := by
  have hP1 := card_lolPairs G hl hc u v
  have hP2 := card_lolPairs_eq_sum G u v
  have hpar : ∀ J : Finset E, ((fib G u v J).card : F₂) = if IsTheta' G u v J then 1 else 0 := by
    intro J
    by_cases hB : ∃ x, Bi G u x J
    · obtain ⟨x, hB⟩ := hB
      rw [fib_card_F₂ G hl hc hham hB huv]
      congr 1
      apply propext
      constructor
      · rintro ⟨rfl, hNB⟩
        exact ⟨hB.1, hB.2.1, hB.2.2.2.1, hB.2.2.2.2, hNB⟩
      · rintro ⟨-, -, hv3, -, hNB⟩
        refine ⟨?_, hNB⟩
        by_contra hxv
        rw [hB.2.2.2.2 v (Ne.symm huv) (Ne.symm hxv)] at hv3
        exact absurd hv3 (by decide)
    · rw [fib_eq_empty G hl hc hB, Finset.card_empty, Nat.cast_zero, ite_eq_right]
      rintro ⟨hc', hu, hv, h2, -⟩
      exact hB ⟨v, hc', hu, Ne.symm huv, hv, h2⟩
  have hsum : (((Finset.univ.filter (IsTheta' G u v)).card : ℕ) : F₂) = 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    have : ∀ J : Finset E, (((if IsTheta' G u v J then 1 else 0 : ℕ)) : F₂) =
        ((fib G u v J).card : F₂) := fun J ↦ by rw [hpar J]; split_ifs <;> rfl
    simp_rw [this]
    rw [← Nat.cast_sum, ← hP2, hP1, Nat.cast_mul]
    exact mul_eq_zero_of_left (by decide) _
  rw [← ZMod.natCast_eq_zero_iff_even]
  exact hsum

/-! ### Every edge of a theta subgraph lies on a cycle -/

include hl in
theorem all_NB_of_theta' {u v : V} (huv : u ≠ v) {J : Finset E} (hT : IsTheta' G u v J) :
    ∀ e ∈ J, NB G J e := by
  obtain ⟨hconn, hu, hv, h2, hNB⟩ := hT
  set S := J.filter (NB G J)
  have hSy : ∀ y, S ∩ inc G y = (J ∩ inc G y).filter (NB G J) := fun y ↦ by
    ext e; simp [S, Finset.mem_filter, Finset.mem_inter]; tauto
  have hle : ∀ y, dg G S y ≤ dg G J y := fun y ↦ by
    unfold dg; rw [hSy]; exact Finset.card_filter_le _ _
  have hne1 : ∀ y, dg G S y ≠ 1 := by
    intro y h1
    unfold dg at h1
    rw [hSy] at h1
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hemem : e ∈ (J ∩ inc G y).filter (NB G J) := by rw [he]; exact Finset.mem_singleton_self e
    rw [Finset.mem_filter] at hemem
    obtain ⟨w, hw, h1w⟩ := hemem.2
    obtain ⟨e', he', he'e, h1'⟩ := exists_other_one G hl hw hemem.1 h1w
    have : e' ∈ (J ∩ inc G y).filter (NB G J) := Finset.mem_filter.mpr ⟨he', w, hw, h1'⟩
    rw [he, Finset.mem_singleton] at this
    exact he'e this
  have hSv : dg G S v = 3 := by
    unfold dg; rw [hSy, Finset.filter_true_of_mem hNB]; exact hv
  have hSu : dg G S u = 3 := by
    have hs := sum_dg G hl S
    have hsplit : ∑ y, dg G S y = dg G S u + dg G S v +
        ∑ y ∈ (Finset.univ.erase u).erase v, dg G S y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
        add_assoc]
    have heven : Even (∑ y ∈ (Finset.univ.erase u).erase v, dg G S y) := by
      apply Finset.even_sum
      intro y hy
      simp only [Finset.mem_erase] at hy
      have h2y := h2 y hy.2.1 hy.1
      have hb := hle y
      have h1 := hne1 y
      rcases (by omega : dg G S y = 0 ∨ dg G S y = 2) with h | h <;> rw [h] <;> decide
    have hle3 : dg G S u ≤ 3 := (hle u).trans hu.le
    have hne := hne1 u
    obtain ⟨k, hk⟩ := heven
    rw [hsplit, hSv, hk] at hs
    omega
  have hall : ∀ y, dg G S y ≠ 0 → ∀ e ∈ J ∩ inc G y, NB G J e := by
    intro y hy
    have heq : dg G S y = dg G J y := by
      by_cases hyu : y = u
      · rw [hyu, hSu, hu]
      by_cases hyv : y = v
      · rw [hyv, hSv, hv]
      have h1 := hle y; have h3 := hne1 y; have h4 := h2 y hyu hyv; omega
    unfold dg at heq
    rw [hSy] at heq
    have := Finset.filter_card_eq heq
    exact this
  let c : V → Bool := fun y ↦ decide (dg G S y ≠ 0)
  have hcE : ∀ e : {e // e ∈ J}, c ((restrictTo G J).endAt e 0) = c ((restrictTo G J).endAt e 1) := by
    intro ⟨e, heJ⟩
    change decide (dg G S (G.endAt e 0) ≠ 0) = decide (dg G S (G.endAt e 1) ≠ 0)
    have hinc : ∀ i, e ∈ J ∩ inc G (G.endAt e i) := fun i ↦ by
      refine Finset.mem_inter.mpr ⟨heJ, mem_inc.mpr ?_⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases hNBe : NB G J e
    · have hpos : ∀ i, dg G S (G.endAt e i) ≠ 0 := fun i ↦ by
        unfold dg; rw [hSy]
        exact (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hinc i, hNBe⟩⟩).ne'
      simp [hpos 0, hpos 1]
    · have hz : ∀ i, dg G S (G.endAt e i) = 0 := fun i ↦ by
        by_contra h
        exact hNBe (hall _ h e (hinc i))
      simp [hz 0, hz 1]
  intro e heJ
  have hcv : c v = true := by simp [c, hSv]
  have hce := hconn c hcE (G.endAt e 0) v
  rw [hcv] at hce
  have hd : dg G S (G.endAt e 0) ≠ 0 := by simpa [c] using hce
  exact hall _ hd e (Finset.mem_inter.mpr ⟨heJ, mem_inc.mpr (Or.inl rfl)⟩)

end Lollipop

end GraphPuzzles.FlowPolynomial
