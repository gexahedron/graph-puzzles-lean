module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.FiveFlowOddness.FrameTerminal
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Degrees and divergences edge by edge

Elementary computations with `degreeIn` and `divergence` in an arbitrary graph: the contribution
of one edge, the change of the value of one edge, the reversal of a direction on a union of
components, and the direction of a 2-coloured edge set from one colour to the other.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMove

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The number of ends of `e` at `x`. -/
def inc (G : LoopMultigraph V E) (e : E) (x : V) : ℕ :=
  (if G.endAt e 0 = x then 1 else 0) + if G.endAt e 1 = x then 1 else 0

/-- The contribution of the edge `e` with the value `c` to the divergence at `x`. -/
def con (G : LoopMultigraph V E) (e : E) (c : ℤ) (x : V) : ℤ :=
  (if G.endAt e 0 = x then c else 0) - if G.endAt e 1 = x then c else 0

omit [DecidableEq E] in
theorem degreeIn_sum (N : Finset E) (x : V) : G.degreeIn N x = ∑ e ∈ N, inc G e x :=
  Frame.degreeIn_eq_sum N x

omit [DecidableEq E] in
theorem div_sum (U : E → ℤ) (x : V) : divergence G U x = ∑ e, con G e (U e) x := rfl

theorem degreeIn_union {M N : Finset E} (h : Disjoint M N) (x : V) :
    G.degreeIn (M ∪ N) x = G.degreeIn M x + G.degreeIn N x := by
  simp only [degreeIn_sum, Finset.sum_union h]

omit [DecidableEq E] in
theorem inc_le {N : Finset E} {e : E} (he : e ∈ N) (x : V) : inc G e x ≤ G.degreeIn N x := by
  rw [degreeIn_sum]
  exact Finset.single_le_sum (f := fun e ↦ inc G e x) (fun _ _ ↦ Nat.zero_le _) he

theorem degreeIn_exchange {N : Finset E} {e t : E} (ht : t ∈ N) (he : e ∉ N) (x : V) :
    G.degreeIn (insert e (N.erase t)) x + inc G t x = G.degreeIn N x + inc G e x := by
  have h1 : e ∉ N.erase t := fun h ↦ he (Finset.mem_of_mem_erase h)
  have h2 := Finset.sum_erase_add N (fun e ↦ inc G e x) ht
  rw [degreeIn_sum, degreeIn_sum, Finset.sum_insert h1]
  omega

omit [DecidableEq E] in
theorem exists_edge {N : Finset E} {x : V} (h : 0 < G.degreeIn N x) :
    ∃ e ∈ N, G.endAt e 0 = x ∨ G.endAt e 1 = x := by
  by_contra hc
  push Not at hc
  rw [degreeIn_sum] at h
  refine h.ne' (Finset.sum_eq_zero fun e he ↦ ?_)
  simp [inc, hc e he]

/-- Two different edges of `N` at `x` give the degree at least two. -/
theorem eq_of_degree {N : Finset E} {x : V} (h : G.degreeIn N x ≤ 1) {e e' : E} (he : e ∈ N)
    (he' : e' ∈ N) (h1 : 0 < inc G e x) (h2 : 0 < inc G e' x) : e = e' := by
  by_contra hne
  rw [degreeIn_sum] at h
  have h3 : ∑ d ∈ ({e, e'} : Finset E), inc G d x ≤ ∑ d ∈ N, inc G d x :=
    Finset.sum_le_sum_of_subset (by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact he
      · rw [Finset.mem_singleton.1 hd]; exact he')
  rw [Finset.sum_pair hne] at h3
  omega

omit [DecidableEq E] in
theorem inc_joins {e : E} {x y : V} (h : Bridge.Joins G e x y) (z : V) :
    inc G e z = (if z = x then 1 else 0) + if z = y then 1 else 0 := by
  unfold inc
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · simp only [eq_comm]
  · simp only [eq_comm]; omega

omit [DecidableEq E] in
theorem inc_end {e : E} (i : Fin 2) : 0 < inc G e (G.endAt e i) := by
  unfold inc
  fin_cases i <;> simp

omit [DecidableEq E] in
theorem inc_pos {e : E} {x : V} (h : G.endAt e 0 = x ∨ G.endAt e 1 = x) : 0 < inc G e x := by
  rcases h with rfl | rfl
  exacts [inc_end 0, inc_end 1]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem joins_symm [Fintype V] [Fintype E] {G : LoopMultigraph V E} {e : E} {x y : V}
    (h : Bridge.Joins G e x y) : Bridge.Joins G e y x := h.symm

omit [DecidableEq E] in
theorem con_zero (e : E) (x : V) : con G e 0 x = 0 := by simp [con]

/-- The change of the value of one edge. -/
theorem div_update (U : E → ℤ) (e : E) (c : ℤ) (x : V) :
    divergence G (Function.update U e c) x =
      divergence G U x - con G e (U e) x + con G e c x := by
  rw [div_sum, div_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ e),
    ← Finset.sum_erase_add _ (fun d ↦ con G d (U d) x) (Finset.mem_univ e),
    Function.update_self]
  have h : ∑ d ∈ Finset.univ.erase e, con G d (Function.update U e c d) x =
      ∑ d ∈ Finset.univ.erase e, con G d (U d) x :=
    Finset.sum_congr rfl fun d hd ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
  rw [h]
  ring

omit [DecidableEq E] in
theorem div_neg (U : E → ℤ) (x : V) :
    divergence G (fun e ↦ -U e) x = -divergence G U x := by
  rw [div_sum, div_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold con
  split_ifs <;> ring

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem signs_neg {S : Finset E} {U : E → ℤ} (h : IsSigns S U) : IsSigns S fun e ↦ -U e := by
  refine ⟨fun e he ↦ by simp [h.1 e he], fun e he ↦ ?_⟩
  rcases h.2 e he with h | h <;> simp [h]

omit [DecidableEq V] [DecidableEq E] in
theorem leaves_neg {U : E → ℤ} {e : E} {x : V} :
    Leaves G (fun e ↦ -U e) e x ↔ Enters G U e x := by
  simp only [Leaves, Enters, Left.neg_pos_iff, Left.neg_neg_iff]
  exact or_comm

omit [DecidableEq V] [DecidableEq E] in
theorem enters_neg {U : E → ℤ} {e : E} {x : V} :
    Enters G (fun e ↦ -U e) e x ↔ Leaves G U e x := by
  rw [← leaves_neg]
  simp

omit [DecidableEq V] [DecidableEq E] in
/-- An edge of a directed set at `x` leaves or enters `x`. -/
theorem leaves_or_enters {S : Finset E} {U : E → ℤ} (h : IsSigns S U) {e : E} (he : e ∈ S)
    {x : V} (hx : G.endAt e 0 = x ∨ G.endAt e 1 = x) : Leaves G U e x ∨ Enters G U e x := by
  unfold Leaves Enters
  rcases h.2 e he with h | h <;> rw [h] <;> simp [hx, hx.symm]

omit [DecidableEq E] in
/-- The other end of an edge that leaves `y`. -/
theorem leaves_joins {U : E → ℤ} {t : E} {y : V} (hU : U t = 1 ∨ U t = -1)
    (h : Leaves G U t y) : ∃ w, Bridge.Joins G t y w ∧
      ∀ x, con G t (U t) x = (if x = y then 1 else 0) - if x = w then 1 else 0 := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hc : U t = 1 := by omega
    refine ⟨G.endAt t 1, .inl ⟨h0, rfl⟩, fun x ↦ ?_⟩
    simp only [con, hc, h0, eq_comm]
  · have hc : U t = -1 := by omega
    refine ⟨G.endAt t 0, .inr ⟨rfl, h0⟩, fun x ↦ ?_⟩
    simp only [con, hc, h0, @eq_comm _ x]
    split_ifs <;> simp

omit [DecidableEq E] in
/-- The value that directs an edge from `y` to `a`. -/
theorem exists_dir {e : E} {y a : V} (h : Bridge.Joins G e y a) : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
    ((G.endAt e 0 = y ∧ 0 < c) ∨ (G.endAt e 1 = y ∧ c < 0)) ∧
      ∀ x, con G e c x = (if x = y then 1 else 0) - if x = a then 1 else 0 := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨1, .inl rfl, .inl ⟨h0, by omega⟩, fun x ↦ ?_⟩
    simp only [con, h0, h1, eq_comm]
  · refine ⟨-1, .inr rfl, .inr ⟨h1, by omega⟩, fun x ↦ ?_⟩
    simp only [con, h0, h1, @eq_comm _ x]
    split_ifs <;> simp

/-! ### Closed vertex sets -/

omit [DecidableEq V] [DecidableEq E] in
theorem fconn_symm {F : Finset E} {a b : V} (h : FConn G F a b) : FConn G F b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (Frame.fadj_symm h) ih

omit [DecidableEq V] [DecidableEq E] in
theorem fconn_joins {F : Finset E} {e : E} (he : e ∈ F) {a b : V} (h : Bridge.Joins G e a b) :
    FConn G F a b := .single ⟨e, he, h⟩

omit [DecidableEq V] [DecidableEq E] in
theorem mem_comp {F : Finset E} {a b : V} : b ∈ comp G F a ↔ FConn G F a b := by
  simp [comp]

omit [DecidableEq V] [DecidableEq E] in
/-- No edge of `F` leaves a component of `F`. -/
theorem comp_closed (F : Finset E) (a : V) :
    ∀ e ∈ F, G.endAt e 0 ∈ comp G F a ↔ G.endAt e 1 ∈ comp G F a := by
  intro e he
  have h : Bridge.Joins G e (G.endAt e 0) (G.endAt e 1) := .inl ⟨rfl, rfl⟩
  rw [mem_comp, mem_comp]
  exact ⟨fun h1 ↦ h1.trans (fconn_joins he h),
    fun h1 ↦ h1.trans (fconn_joins he (joins_symm h))⟩

omit [DecidableEq V] [DecidableEq E] in
theorem comp_eq {F : Finset E} {a b : V} (h : FConn G F a b) : comp G F a = comp G F b := by
  ext x
  rw [mem_comp, mem_comp]
  exact ⟨fun h1 ↦ (fconn_symm h).trans h1, fun h1 ↦ h.trans h1⟩

/-- The direction `U` reversed on the edges in `W`. -/
def flip (G : LoopMultigraph V E) (W : Finset V) (U : E → ℤ) (e : E) : ℤ :=
  if G.endAt e 0 ∈ W then -U e else U e

omit [DecidableEq E] in
theorem flip_signs {S : Finset E} {U : E → ℤ} (h : IsSigns S U) (W : Finset V) :
    IsSigns S (flip G W U) := by
  refine ⟨fun e he ↦ by simp [flip, h.1 e he], fun e he ↦ ?_⟩
  unfold flip
  rcases h.2 e he with h | h <;> rw [h] <;> split_ifs <;> simp

omit [DecidableEq E] in
theorem flip_div {S : Finset E} {U : E → ℤ} (h : IsSigns S U) {W : Finset V}
    (hW : ∀ e ∈ S, G.endAt e 0 ∈ W ↔ G.endAt e 1 ∈ W) (hU : ∀ x, divergence G U x = 0) (x : V) :
    divergence G (flip G W U) x = 0 := by
  have key : divergence G (flip G W U) x =
      if x ∈ W then -divergence G U x else divergence G U x := by
    have h1 : ∀ e, con G e (flip G W U e) x =
        if x ∈ W then -con G e (U e) x else con G e (U e) x := by
      intro e
      by_cases he : e ∈ S
      · have h2 := hW e he
        unfold con flip
        by_cases h0 : G.endAt e 0 = x
        · by_cases h3 : G.endAt e 1 = x
          · simp [h0, h3]
          · by_cases hx : x ∈ W <;> simp [h0, h3, hx]
        · by_cases h3 : G.endAt e 1 = x
          · rw [h3] at h2
            by_cases hx : x ∈ W <;> simp [h0, h3, hx, h2]
          · simp [h0, h3]
      · simp [flip, h.1 e he, con_zero]
    rw [div_sum, div_sum, Finset.sum_congr rfl fun e _ ↦ h1 e]
    split_ifs
    · rw [Finset.sum_neg_distrib]
    · rfl
  rw [key, hU]
  simp

omit [DecidableEq E] in
/-- Reversal at the vertices of `W`. -/
theorem flip_leaves {S : Finset E} {U : E → ℤ} {W : Finset V}
    (hW : ∀ e ∈ S, G.endAt e 0 ∈ W ↔ G.endAt e 1 ∈ W) {e : E} (he : e ∈ S) (x : V) :
    (x ∈ W → (Leaves G (flip G W U) e x ↔ Enters G U e x) ∧
      (Enters G (flip G W U) e x ↔ Leaves G U e x)) ∧
    (x ∉ W → (Leaves G (flip G W U) e x ↔ Leaves G U e x) ∧
      (Enters G (flip G W U) e x ↔ Enters G U e x)) := by
  have h2 := hW e he
  by_cases h0 : G.endAt e 0 ∈ W
  · have hf : flip G W U e = -U e := by simp [flip, h0]
    have h1 := h2.1 h0
    refine ⟨fun _ ↦ ?_, fun hx ↦ ?_⟩
    · simp only [Leaves, Enters, hf, Left.neg_pos_iff, Left.neg_neg_iff]
      exact ⟨or_comm, or_comm⟩
    · have e0 : G.endAt e 0 ≠ x := fun h ↦ hx (h ▸ h0)
      have e1 : G.endAt e 1 ≠ x := fun h ↦ hx (h ▸ h1)
      simp [Leaves, Enters, e0, e1]
  · have hf : flip G W U e = U e := by simp [flip, h0]
    have h1 := fun h ↦ h0 (h2.2 h)
    refine ⟨fun hx ↦ ?_, fun _ ↦ ?_⟩
    · have e0 : G.endAt e 0 ≠ x := fun h ↦ h0 (h ▸ hx)
      have e1 : G.endAt e 1 ≠ x := fun h ↦ h1 (h ▸ hx)
      simp [Leaves, Enters, e0, e1]
    · simp only [Leaves, Enters, hf, and_self]

/-! ### Directions from one colour to the other -/

omit [DecidableEq E] in
/-- If the ends of every edge of `M` have different colours and the edges are directed from the
colour `c`, then the divergence is plus or minus the degree. -/
theorem div_colour {M : Finset E} {χ : V → Bool} (c : Bool)
    (hM : ∀ e ∈ M, χ (G.endAt e 0) ≠ χ (G.endAt e 1)) (x : V) :
    ∑ e ∈ M, con G e (if χ (G.endAt e 0) = c then 1 else -1) x =
      (if χ x = c then 1 else -1) * (G.degreeIn M x : ℤ) := by
  rw [degreeIn_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h := hM e he
  unfold con inc
  by_cases h0 : G.endAt e 0 = x
  · by_cases h1 : G.endAt e 1 = x
    · rw [h0, h1] at h; exact absurd rfl h
    · simp [h0, h1]
  · by_cases h1 : G.endAt e 1 = x
    · rw [h1] at h
      simp only [h0, h1, ↓reduceIte]
      revert h
      cases χ (G.endAt e 0) <;> cases χ x <;> cases c <;> simp
    · simp [h0, h1]

end FMove
end FrankPermutation
end GraphPuzzles
