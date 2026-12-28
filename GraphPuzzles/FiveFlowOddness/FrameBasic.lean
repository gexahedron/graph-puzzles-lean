module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.SixFlow.Tutte
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

/-!
# Directing the circuits of an even subgraph

An edge set `F` with all degrees zero or two is directed by `exists_circulation`. The result is a
tail `t e` and a head `h e` for every edge and a permutation `s` of the vertices with
`s (t e) = h e` for `e ∈ F`.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Frame

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
/-- The degree in an edge set as a sum over the edges. -/
theorem degreeIn_eq_sum (N : Finset E) (w : V) :
    G.degreeIn N w =
      ∑ e ∈ N, ((if G.endAt e 0 = w then 1 else 0) + if G.endAt e 1 = w then 1 else 0) := by
  unfold degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

omit [DecidableEq E] in
/-- The degree in an edge set is the sum of the incidences modulo two. -/
theorem degreeIn_cast (N : Finset E) (w : V) :
    ((G.degreeIn N w : ℕ) : ZMod 2) = ∑ e ∈ N, G.edgeIncidence w e := by
  rw [degreeIn_eq_sum]
  push_cast
  rfl

omit [DecidableEq E] in
/-- An edge set is even if and only if all its degrees are even. -/
theorem even_iff (N : Finset E) : G.IsEvenEdgeSet N ↔ ∀ w, Even (G.degreeIn N w) := by
  refine forall_congr' fun w ↦ ?_
  rw [← degreeIn_cast]
  exact ZMod.natCast_eq_zero_iff_even

/-- A direction of the edges and a permutation of the vertices following it on `F`. -/
structure Dir (G : LoopMultigraph V E) (F : Finset E) (t h : E → V) (s : Equiv.Perm V) :
    Prop where
  ends : ∀ e, (G.endAt e 0 = t e ∧ G.endAt e 1 = h e) ∨ (G.endAt e 0 = h e ∧ G.endAt e 1 = t e)
  succ : ∀ e ∈ F, s (t e) = h e
  tinj : ∀ e ∈ F, ∀ e' ∈ F, t e = t e' → e = e'
  tex : ∀ w, G.degreeIn F w = 2 → ∃ e ∈ F, t e = w
  fix : ∀ w, G.degreeIn F w = 0 → s w = w

omit [DecidableEq E] in
/-- The degree is the number of tails plus the number of heads. -/
theorem degreeIn_eq_tail_head {t h : E → V}
    (he : ∀ e, (G.endAt e 0 = t e ∧ G.endAt e 1 = h e) ∨
      (G.endAt e 0 = h e ∧ G.endAt e 1 = t e)) (N : Finset E) (w : V) :
    G.degreeIn N w = (N.filter fun e ↦ t e = w).card + (N.filter fun e ↦ h e = w).card := by
  rw [degreeIn_eq_sum, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases he e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exact add_comm _ _

/-- An edge set with all degrees zero or two has a direction. -/
theorem exists_dir (F : Finset E) (hF : ∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2) :
    ∃ t h s, Dir G F t h s := by
  classical
  have hev : G.IsEvenEdgeSet F := (even_iff F).2 fun w ↦ by
    rcases hF w with h | h <;> rw [h] <;> decide
  obtain ⟨d, hd, hd1, hd0⟩ := exists_circulation hev
  let t : E → V := fun e ↦ if d e = 1 then G.endAt e 0 else G.endAt e 1
  let h : E → V := fun e ↦ if d e = 1 then G.endAt e 1 else G.endAt e 0
  have ends : ∀ e, (G.endAt e 0 = t e ∧ G.endAt e 1 = h e) ∨
      (G.endAt e 0 = h e ∧ G.endAt e 1 = t e) := by
    intro e
    by_cases h1 : d e = 1 <;> simp [t, h, h1]
  have hbal : ∀ w, (F.filter fun e ↦ t e = w).card = (F.filter fun e ↦ h e = w).card := by
    intro w
    have hdiv := hd w
    rw [div_eq_sum, ← Finset.sum_subset (Finset.subset_univ F)
      (fun e _ he ↦ by simp [hd0 e he])] at hdiv
    have hsum : ∑ e ∈ F, ((if t e = w then (1 : ℤ) else 0) - if h e = w then (1 : ℤ) else 0)
        = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun e he ↦ ?_) hdiv
      rcases hd1 e he with h1 | h1
      · simp [t, h, h1]
      · simp only [t, h, h1]
        by_cases a0 : G.endAt e 0 = w <;> by_cases a1 : G.endAt e 1 = w <;> simp [a0, a1]
    rw [Finset.sum_sub_distrib] at hsum
    rw [Finset.card_filter, Finset.card_filter]
    have := sub_eq_zero.1 hsum
    exact_mod_cast this
  have hcard : ∀ w, G.degreeIn F w = 2 →
      (F.filter fun e ↦ t e = w).card = 1 ∧ (F.filter fun e ↦ h e = w).card = 1 := by
    intro w hw
    have h1 := degreeIn_eq_tail_head (G := G) ends F w
    have h2 := hbal w
    omega
  have hzero : ∀ w, G.degreeIn F w = 0 → ∀ e ∈ F, t e ≠ w ∧ h e ≠ w := by
    intro w hw e he
    have h1 := degreeIn_eq_tail_head (G := G) ends F w
    have h2 : (F.filter fun e ↦ t e = w).card = 0 := by omega
    have h3 : (F.filter fun e ↦ h e = w).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2 h3
    exact ⟨h2 he, h3 he⟩
  have tinj : ∀ e ∈ F, ∀ e' ∈ F, t e = t e' → e = e' := by
    intro e he e' he' hee
    have h2 := (hF (t e)).resolve_left fun h0 ↦ (hzero _ h0 e he).1 rfl
    exact Finset.card_le_one.1 (hcard _ h2).1.le e (by simp [he]) e' (by simp [he', hee])
  have hinj : ∀ e ∈ F, ∀ e' ∈ F, h e = h e' → e = e' := by
    intro e he e' he' hee
    have h2 := (hF (h e)).resolve_left fun h0 ↦ (hzero _ h0 e he).2 rfl
    exact Finset.card_le_one.1 (hcard _ h2).2.le e (by simp [he]) e' (by simp [he', hee])
  have tex : ∀ w, G.degreeIn F w = 2 → ∃ e ∈ F, t e = w := by
    intro w hw
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by rw [(hcard w hw).1]; exact Nat.one_pos)
    exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  have hs : ∀ w, ∃ w', (∀ e ∈ F, t e = w → w' = h e) ∧ (G.degreeIn F w = 0 → w' = w) := by
    intro w
    rcases hF w with h0 | h2
    · exact ⟨w, fun e he hew ↦ ((hzero w h0 e he).1 hew).elim, fun _ ↦ rfl⟩
    · obtain ⟨e, he, hew⟩ := tex w h2
      exact ⟨h e, fun e' he' hew' ↦ by rw [tinj e he e' he' (hew.trans hew'.symm)],
        fun h0 ↦ by omega⟩
  choose s hs1 hs0 using hs
  have hsinj : Function.Injective s := by
    intro a b hab
    rcases hF a with ha | ha <;> rcases hF b with hb | hb
    · rwa [hs0 a ha, hs0 b hb] at hab
    · obtain ⟨e, he, hew⟩ := tex b hb
      rw [hs0 a ha, hs1 b e he hew] at hab
      exact ((hzero a ha e he).2 hab.symm).elim
    · obtain ⟨e, he, hew⟩ := tex a ha
      rw [hs0 b hb, hs1 a e he hew] at hab
      exact ((hzero b hb e he).2 hab).elim
    · obtain ⟨e, he, hew⟩ := tex a ha
      obtain ⟨e', he', hew'⟩ := tex b hb
      rw [hs1 a e he hew, hs1 b e' he' hew'] at hab
      rw [← hew, ← hew', hinj e he e' he' hab]
  exact ⟨t, h, Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsinj), ends,
    fun e he ↦ hs1 _ e he rfl, tinj, tex, hs0⟩

namespace Dir

variable {F : Finset E} {t h : E → V} {s : Equiv.Perm V}

omit [DecidableEq E] in
/-- An edge of `F` joins a vertex to its successor. -/
theorem fadj (D : Dir G F t h s) {a b : V} (hab : FAdj G F a b) : b = s a ∨ a = s b := by
  obtain ⟨e, he, hh⟩ := hab
  have h1 := D.succ e he
  rcases D.ends e with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2] at hh <;>
    rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1]

omit [DecidableEq E] in
/-- Vertices of one component of `F` lie in one orbit. -/
theorem sameCycle (D : Dir G F t h s) {a b : V} (hab : FConn G F a b) : s.SameCycle a b := by
  induction hab with
  | refl => exact .refl _ _
  | tail _ hbc ih =>
    refine ih.trans ?_
    rcases D.fadj hbc with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

omit [DecidableEq E] in
/-- The successor of a vertex of degree two has degree two. -/
theorem deg_succ (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2) {w : V}
    (hw : G.degreeIn F w = 2) : G.degreeIn F (s w) = 2 := by
  refine (hF _).resolve_left fun h0 ↦ ?_
  have := s.injective (D.fix _ h0)
  rw [this] at h0
  omega

omit [DecidableEq E] in
theorem deg_pow (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2) {w : V}
    (hw : G.degreeIn F w = 2) (n : ℕ) : G.degreeIn F ((s ^ n) w) = 2 := by
  induction n with
  | zero => exact hw
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact D.deg_succ hF ih

omit [DecidableEq V] [DecidableEq E] in
/-- The incidence of an edge in terms of its tail and head. -/
theorem incidence [DecidableEq V] (D : Dir G F t h s) (w : V) (e : E) :
    G.edgeIncidence w e = (if t e = w then 1 else 0) + if h e = w then 1 else 0 := by
  unfold edgeIncidence
  rcases D.ends e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exact add_comm _ _

end Dir

end Frame
end FiveFlowOddness
end GraphPuzzles
