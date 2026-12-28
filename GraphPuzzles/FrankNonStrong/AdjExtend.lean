module

public import GraphPuzzles.FrankNonStrong.AdjBasic

@[expose] public section

/-!
# Lemma 3.1: circulations on `G - e` and only exits

`h` is a circulation on `G - e` without zeros, extended to `e = xy` by one unit from `x` to `y`.
The orientation is strong, `e` is deletable, and an only exit of a set gives a cut with at most
three edges.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Adj

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation FrankPermutation.FMarks

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The sign for which `e` is directed out of `x`. -/
def sg (G : LoopMultigraph V E) (e : E) (x : V) : ℤ := if G.endAt e 0 = x then 1 else -1

theorem sg_cases (e : E) (x : V) : sg G e x = 1 ∨ sg G e x = -1 := by
  unfold sg; split_ifs <;> simp

theorem ov_sg (hs : G.IsSimple) {w : E → ℤ} {e : E} {x : V} (h : AtVertex G e x) (k : ℤ)
    (hw : w e = k * sg G e x) : ov G w e x = k := by
  have h' := hs.loopless e
  unfold ov
  rw [hw]
  unfold sg
  rcases at_iff.1 h with h | h
  · simp [h, show G.endAt e 1 ≠ x from fun h1 ↦ h' (h.trans h1.symm)]
  · simp [h, show G.endAt e 0 ≠ x from fun h1 ↦ h' (h1.trans h.symm)]

/-- A positive value at `p ∈ S` on an edge that leads out of `S` is an exit. -/
theorem exit_of_ov (hs : G.IsSimple) {w : E → ℤ} {e : E} {p z : V} (h : G.Joins e p z)
    (h0 : 0 < ov G w e p) {S : Finset V} (hp : p ∈ S) (hz : z ∉ S) :
    IsExit G (orientationOf w) S e := by
  have hw : w e ≠ 0 := fun h' ↦ by rw [ov_zero h'] at h0; exact lt_irrefl _ h0
  have h1 := (tail_iff hs.loopless hw p).2 h0
  have h2 := (head_iff hs.loopless hw z).2 (by have := ov_opp hs w h; omega)
  exact ⟨by rw [h1]; exact hp, by rw [h2]; exact hz⟩

/-- `h` is a circulation on `G - e` without zeros. -/
structure IsCirc (G : LoopMultigraph V E) (e : E) (h : E → ℤ) : Prop where
  div : ∀ v, divergence G h v = 0
  zero : h e = 0
  ne : ∀ f, f ≠ e → h f ≠ 0

/-- The extension of `h` by one unit along `e` out of `x`. -/
def ext (G : LoopMultigraph V E) (h : E → ℤ) (e : E) (x : V) : E → ℤ :=
  Function.update h e (sg G e x)

theorem ext_of_ne {h : E → ℤ} {e : E} {x : V} {f : E} (hf : f ≠ e) : ext G h e x f = h f := by
  simp [ext, hf]

theorem ext_ne {h : E → ℤ} {e : E} (hh : IsCirc G e h) (x : V) (f : E) : ext G h e x f ≠ 0 := by
  by_cases hf : f = e
  · subst hf
    rcases sg_cases (G := G) f x with h | h <;> simp [ext, h]
  · rw [ext_of_ne hf]; exact hh.ne f hf

theorem del_ext (hC : CutsStatement.{u, v}) (hS : StrongStatement.{u, v}) (hG : IsSnark G)
    {e : E} {h : E → ℤ} (hh : IsCirc G e h) (x : V) :
    IsDeletable G (orientationOf (ext G h e x)) e := by
  intro a b
  have h1 := (hS V E G h).2.1 (fun c hc ↦ (hC V E G hG).2.2 e c fun f hf ↦ hc f (hh.ne f hf)) hh.div
    a b
  refine Relation.ReflTransGen.mono ?_ _ _ h1
  rintro p q ⟨f, hf, h2, h3⟩
  have hfe : f ≠ e := fun h' ↦ hf (by rw [h']; exact hh.zero)
  have ho : orientationOf (ext G h e x) f = orientationOf h f := by
    simp [orientationOf, ext_of_ne hfe]
  refine ⟨f, by simpa using hfe, ?_, ?_⟩
  · rw [← h2]; simp [tail, ho]
  · rw [← h3]; simp [head, ho]

theorem strong_ext (hC : CutsStatement.{u, v}) (hS : StrongStatement.{u, v}) (hG : IsSnark G)
    {e : E} {h : E → ℤ} (hh : IsCirc G e h) (x : V) :
    IsStrong G (orientationOf (ext G h e x)) := fun a b ↦ by
  refine Relation.ReflTransGen.mono ?_ _ _ (del_ext hC hS hG hh x a b)
  rintro p q ⟨f, -, h2⟩
  exact ⟨f, by simp, h2⟩

theorem div_ext (hs : G.IsSimple) {e : E} {x y : V} (hxy : G.Joins e x y) {h : E → ℤ}
    (hh : IsCirc G e h) (S : Finset V) :
    ∑ v ∈ S, divergence G (ext G h e x) v =
      (if x ∈ S then 1 else 0) - (if y ∈ S then 1 else 0) := by
  have h1 : ∀ v, divergence G (ext G h e x) v = (if v = x then 1 else 0) - (if v = y then 1 else 0) := by
    intro v
    have h2 : divergence G (ext G h e x) v = divergence G h v + ov G (ext G h e x) e v := by
      rw [div_eq, div_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ e),
        ← Finset.add_sum_erase (a := e) Finset.univ (fun f ↦ ov G h f v) (Finset.mem_univ e),
        ov_zero hh.zero, zero_add, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun f hf ↦ ov_congr (ext_of_ne (Finset.ne_of_mem_erase hf)) v
    have hx : ov G (ext G h e x) e x = 1 := ov_sg hs (at_left hxy) 1 (by simp [ext])
    have hy := ov_opp hs (ext G h e x) hxy
    have hne := joins_ne hs hxy
    rw [h2, hh.div, zero_add]
    by_cases hvx : v = x
    · subst hvx; simp [hx, hne]
    · by_cases hvy : v = y
      · subst hvy; simp [hne.symm]; omega
      · have : ¬ AtVertex G e v := fun h' ↦ by have := (at_joins hxy).1 h'; tauto
        rw [at_iff, not_or] at this
        simp [ov, this.1, this.2, hvx, hvy]
  rw [Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_sub_distrib]
  simp

/-- The cut of a set with an only exit other than `e`. -/
theorem onlyExit_ext (hW : WeightStatement.{u, v}) (hs : G.IsSimple) {e : E} {x y : V}
    (hxy : G.Joins e x y) {h : E → ℤ} (hh : IsCirc G e h) {a : E} (ha : a ≠ e) {S : Finset V}
    (hS : IsOnlyExit G (orientationOf (ext G h e x)) S a) :
    (x ∉ S ∧ y ∈ S ∧ (cutCard G S : ℤ) ≤ 2 + |h a|) ∨
      ((x ∈ S ↔ y ∈ S) ∧ (cutCard G S : ℤ) ≤ 1 + |h a|) := by
  have h1 := (hW V E G _ (ext_ne hh x) a S hS).2.2
  rw [div_ext hs hxy hh, ext_of_ne ha] at h1
  have h2 : ¬ (x ∈ S ∧ y ∉ S) := fun h' ↦ ha (hS.2 e (exit_of_ov hs hxy (by
    rw [ov_sg hs (at_left hxy) 1 (by simp [ext])]; exact one_pos) h'.1 h'.2)).symm
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ↓reduceIte] at h1 h2 ⊢
  · right; refine ⟨trivial, by omega⟩
  · simp at h2
  · left; refine ⟨not_false, trivial, by omega⟩
  · right; refine ⟨trivial, by omega⟩

/-- A cut with at most three edges is the cut of a vertex. -/
theorem vertex_cut (hC : CutsStatement.{u, v}) (hG : IsSnark G) {S : Finset V} {p q : V}
    (hp : p ∈ S) (hq : q ∉ S) (h : (cutCard G S : ℤ) ≤ 3) :
    cutCard G S = 3 ∧ ((∀ z, z ∈ S ↔ z = p) ∨ ∀ z, z ∉ S ↔ z = q) := by
  obtain ⟨h1, h2⟩ := (hC V E G hG).1 S ⟨p, hp⟩ fun h' ↦ hq (h' ▸ Finset.mem_univ q)
  have h3 : cutCard G S = 3 := by omega
  refine ⟨h3, (h2 h3).imp (fun h4 z ↦ ?_) fun h4 z ↦ ?_⟩
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 h4
    simp only [Finset.mem_singleton] at hp ⊢
    rw [hp]
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h4
    have h5 : ∀ z, z ∉ S ↔ z = t := fun z ↦ by rw [← Finset.mem_compl, ht, Finset.mem_singleton]
    rw [h5, (h5 q).1 hq]

section Deletable

variable (hC : CutsStatement.{u, v}) (hS : StrongStatement.{u, v}) (hW : WeightStatement.{u, v})
include hC hS hW

/-- A unit edge is deletable, unless it enters `x` or leaves `y`. -/
theorem del_unit (hG : IsSnark G) {e : E} {x y : V} (hxy : G.Joins e x y) {h : E → ℤ}
    (hh : IsCirc G e h) {a : E} (ha : a ≠ e) (h1 : |h a| = 1) (hx : AtVertex G a x → 0 < ov G h a x)
    (hy : AtVertex G a y → ov G h a y < 0) : IsDeletable G (orientationOf (ext G h e x)) a := by
  have hs := hG.simple
  by_contra hcon
  obtain ⟨S, hS'⟩ := exists_onlyExit FOrient.strongExitStatement (strong_ext hC hS hG hh x) hcon
  obtain ⟨p, q, hpq, hp0⟩ : ∃ p q, G.Joins a p q ∧ 0 < ov G (ext G h e x) a p := by
    obtain ⟨q, hq⟩ := joins_of_at (G := G) (e := a)
      (a := tail G (orientationOf (ext G h e x)) a) ⟨_, rfl⟩
    exact ⟨_, q, hq, (tail_iff hs.loopless (ext_ne hh x a) _).1 rfl⟩
  have hq0 := ov_opp hs (ext G h e x) hpq
  have htp := (tail_iff hs.loopless (ext_ne hh x a) p).2 hp0
  have hhq := (head_iff hs.loopless (ext_ne hh x a) q).2 (by omega)
  have hpS : p ∈ S := htp ▸ hS'.1.1
  have hqS : q ∉ S := hhq ▸ hS'.1.2
  rw [ov_congr (ext_of_ne ha)] at hp0
  rw [ov_congr (ext_of_ne ha), ov_congr (ext_of_ne ha)] at hq0
  rcases onlyExit_ext hW hs hxy hh ha hS' with ⟨hxS, hyS, hcut⟩ | ⟨-, hcut⟩
  · obtain ⟨-, h2 | h2⟩ := vertex_cut hC hG hpS hqS (by omega)
    · have := (h2 y).1 hyS; subst this
      have := hy (at_left hpq); omega
    · have := (h2 x).1 hxS; subst this
      have := hx (at_right hpq); omega
  · have := (vertex_cut hC hG hpS hqS (by omega)).1; omega

/-- An edge of weight two that leads from `p` to `y` is deletable, if another edge leaves `p`. -/
theorem del_two (hG : IsSnark G) {e : E} {x y : V} (hxy : G.Joins e x y) {h : E → ℤ}
    (hh : IsCirc G e h) {a : E} (ha : a ≠ e) (h1 : |h a| = 2) {p : V} (hp : G.Joins a p y)
    (hp0 : 0 < ov G h a p) {b : E} (hba : b ≠ a) (hbe : b ≠ e) (hb0 : 0 < ov G h b p) :
    IsDeletable G (orientationOf (ext G h e x)) a := by
  have hs := hG.simple
  by_contra hcon
  obtain ⟨S, hS'⟩ := exists_onlyExit FOrient.strongExitStatement (strong_ext hC hS hG hh x) hcon
  rw [← ov_congr (ext_of_ne ha (G := G) (x := x))] at hp0
  have hq0 := ov_opp hs (ext G h e x) hp
  have hpS : p ∈ S := (tail_iff hs.loopless (ext_ne hh x a) p).2 hp0 ▸ hS'.1.1
  have hqS : y ∉ S := (head_iff hs.loopless (ext_ne hh x a) y).2 (by omega) ▸ hS'.1.2
  rcases onlyExit_ext hW hs hxy hh ha hS' with ⟨hxS, hyS, hcut⟩ | ⟨hx, hcut⟩
  · exact hqS hyS
  · obtain ⟨-, h2 | h2⟩ := vertex_cut hC hG hpS hqS (by omega)
    · have hbat : AtVertex G b p := by
        by_contra h'
        rw [at_iff, not_or] at h'
        simp [ov, h'.1, h'.2] at hb0
      obtain ⟨z, hz⟩ := joins_of_at hbat
      refine hba (hS'.2 b (exit_of_ov hs hz ?_ hpS fun h' ↦ joins_ne hs hz ((h2 z).1 h').symm))
      rwa [ov_congr (ext_of_ne hbe)]
    · exact joins_ne hs hxy ((h2 x).1 fun h' ↦ hqS (hx.1 h'))

/-- An edge of weight two that leads from `x` to `r` is deletable, if another edge enters `r`. -/
theorem del_two' (hG : IsSnark G) {e : E} {x y : V} (hxy : G.Joins e x y) {h : E → ℤ}
    (hh : IsCirc G e h) {a : E} (ha : a ≠ e) (h1 : |h a| = 2) {r : V} (hr : G.Joins a x r)
    (hr0 : 0 < ov G h a x) {b : E} (hba : b ≠ a) (hbe : b ≠ e) (hb0 : ov G h b r < 0) :
    IsDeletable G (orientationOf (ext G h e x)) a := by
  have hs := hG.simple
  by_contra hcon
  obtain ⟨S, hS'⟩ := exists_onlyExit FOrient.strongExitStatement (strong_ext hC hS hG hh x) hcon
  rw [← ov_congr (ext_of_ne ha (G := G) (x := x))] at hr0
  have hq0 := ov_opp hs (ext G h e x) hr
  have hpS : x ∈ S := (tail_iff hs.loopless (ext_ne hh x a) x).2 hr0 ▸ hS'.1.1
  have hqS : r ∉ S := (head_iff hs.loopless (ext_ne hh x a) r).2 (by omega) ▸ hS'.1.2
  rcases onlyExit_ext hW hs hxy hh ha hS' with ⟨hxS, hyS, hcut⟩ | ⟨hx, hcut⟩
  · exact hxS hpS
  · obtain ⟨-, h2 | h2⟩ := vertex_cut hC hG hpS hqS (by omega)
    · exact joins_ne hs hxy ((h2 y).1 (hx.1 hpS)).symm
    · have hbat : AtVertex G b r := by
        by_contra h'
        rw [at_iff, not_or] at h'
        simp [ov, h'.1, h'.2] at hb0
      obtain ⟨z, hz⟩ := joins_of_at hbat
      refine hba (hS'.2 b (exit_of_ov hs (joins_symm hz) ?_ ?_ hqS))
      · rw [ov_congr (ext_of_ne hbe), ov_opp hs h (joins_symm hz)]; omega
      · by_contra h'
        exact joins_ne hs hz ((h2 z).1 h').symm

end Deletable

end Adj
end FrankNonStrong
end GraphPuzzles
