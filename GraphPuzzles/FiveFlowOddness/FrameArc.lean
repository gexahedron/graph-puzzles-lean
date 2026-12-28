module

public import GraphPuzzles.FiveFlowOddness.FrameBasic

@[expose] public section

/-!
# Short arcs of the circuits when the girth is at least six

The orbits of the successor permutation on vertices of degree two have length at least six, and
two neighbours of a vertex outside the circuits are at distance at least four.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Frame

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {t h : E → V} {s : Equiv.Perm V}

/-- The first `k` edges of the circuit through `y`, starting at `y`. -/
def arc (s : Equiv.Perm V) (o : V → E) (y : V) (k : ℕ) : Finset E :=
  (Finset.range k).image fun i ↦ o ((s ^ i) y)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem card_arc_le (o : V → E) (y : V) (k : ℕ) : (arc s o y k).card ≤ k :=
  Finset.card_image_le.trans (Finset.card_range k).le

/-- An arc of length `k` whose vertices before the last are distinct has the boundary
`{y, s ^ k y}`. -/
theorem sum_arc (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2)
    {o : V → E} (ho : ∀ w, G.degreeIn F w = 2 → o w ∈ F ∧ t (o w) = w) {y : V}
    (hy : G.degreeIn F y = 2) (k : ℕ) (hk : ∀ j, 1 ≤ j → j < k → (s ^ j) y ≠ y) (w : V) :
    ∑ e ∈ arc s o y k, G.edgeIncidence w e =
      (if y = w then 1 else 0) + if (s ^ k) y = w then 1 else 0 := by
  have hlt : ∀ i j, i < j → j < k → o ((s ^ i) y) ≠ o ((s ^ j) y) := by
    intro i j hij hjk he
    have h1 := congrArg t he
    rw [(ho _ (D.deg_pow hF hy i)).2, (ho _ (D.deg_pow hF hy j)).2] at h1
    refine hk (j - i) (by omega) (by omega) ((s ^ i).injective ?_)
    rw [← Equiv.Perm.mul_apply, ← pow_add, h1, show i + (j - i) = j by omega]
  unfold arc
  rw [Finset.sum_image]
  · clear hk hlt
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Equiv.Perm.one_apply]
      exact (CharTwo.add_self_eq_zero _).symm
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ho _ (D.deg_pow hF hy k)
      have h3 := D.succ _ h1
      rw [h2, ← Equiv.Perm.mul_apply, ← pow_succ'] at h3
      rw [Finset.sum_range_succ, ih, D.incidence, h2, ← h3, add_assoc,
        ← add_assoc (if (s ^ k) y = w then (1 : F₂) else 0), CharTwo.add_self_eq_zero, zero_add]
  · intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hlt i j hij hj he).elim
    · exact hij
    · exact (hlt j i hij hi he.symm).elim

/-- With girth at least six the circuits have length at least six. -/
theorem pow_ne (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2)
    (hG : Girth6 G)
    {o : V → E} (ho : ∀ w, G.degreeIn F w = 2 → o w ∈ F ∧ t (o w) = w) {y : V}
    (hy : G.degreeIn F y = 2) (k : ℕ) : 1 ≤ k → k ≤ 5 → (s ^ k) y ≠ y := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h1 h5 he
    have h6 := hG (arc s o y k) ⟨o y, Finset.mem_image.2 ⟨0, Finset.mem_range.2 h1, rfl⟩⟩
      (fun w ↦ by
        rw [sum_arc D hF ho hy k (fun j hj hjk ↦ ih j hjk hj (by omega)), he]
        exact CharTwo.add_self_eq_zero _)
    have := card_arc_le (s := s) o y k
    omega

omit [DecidableEq V] [DecidableEq E] in
/-- The incidence of an edge with given ends. -/
theorem incidence_of_ends [DecidableEq V] {e : E} {a b : V}
    (he : (G.endAt e 0 = a ∧ G.endAt e 1 = b) ∨ (G.endAt e 0 = b ∧ G.endAt e 1 = a)) (w : V) :
    G.edgeIncidence w e = (if a = w then 1 else 0) + if b = w then 1 else 0 := by
  unfold edgeIncidence
  rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exact add_comm _ _

omit [DecidableEq E] in
/-- An edge of `F` has no end of degree zero in `F`. -/
theorem not_mem_of_ends {e : E} {x b : V} (hx : G.degreeIn F x = 0)
    (he : (G.endAt e 0 = x ∧ G.endAt e 1 = b) ∨ (G.endAt e 0 = b ∧ G.endAt e 1 = x)) :
    e ∉ F := by
  intro hF
  rw [degreeIn_eq_sum, Finset.sum_eq_zero_iff] at hx
  have h1 := hx e hF
  rcases he with ⟨h0, -⟩ | ⟨-, h0⟩ <;> simp [h0] at h1

/-- With girth at least six two neighbours of a vertex outside the circuits are not at distance
one, two or three on a circuit. -/
theorem not_gadj_pow (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2)
    (hG : Girth6 G) {x y : V} (hx : G.degreeIn F x = 0) (hy : G.degreeIn F y = 2)
    (hxy : GAdj G x y) (k : ℕ) (h1 : 1 ≤ k) (h3 : k ≤ 3) : ¬ GAdj G x ((s ^ k) y) := by
  rintro ⟨e', -, he'⟩
  obtain ⟨e, -, he⟩ := hxy
  have hex : ∀ w, ∃ a, G.degreeIn F w = 2 → a ∈ F ∧ t a = w := by
    intro w
    by_cases hw : G.degreeIn F w = 2
    · obtain ⟨a, ha⟩ := D.tex w hw
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨e, fun h ↦ (hw h).elim⟩
  choose o ho using hex
  have hne := pow_ne D hF hG ho hy
  have hxy : x ≠ y := by rintro rfl; omega
  have hee : e ≠ e' := by
    rintro rfl
    have := hne k h1 (by omega)
    rcases he with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases he' with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact this (h7.symm.trans h5)
    · exact hxy (h7.symm.trans h5)
    · exact hxy (h6.symm.trans h4)
    · exact this (h6.symm.trans h4)
  have harc : arc s o y k ⊆ F := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact (ho _ (D.deg_pow hF hy i)).1
  have he1 : e' ∉ arc s o y k := fun h ↦ not_mem_of_ends hx he' (harc h)
  have he2 : e ∉ insert e' (arc s o y k) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hee, fun h ↦ not_mem_of_ends hx he (harc h)⟩
  have h6 := hG (insert e (insert e' (arc s o y k))) ⟨e, Finset.mem_insert_self _ _⟩
    (fun w ↦ by
      rw [Finset.sum_insert he2, Finset.sum_insert he1,
        sum_arc D hF ho hy k (fun j hj hjk ↦ hne j hj (by omega)),
        incidence_of_ends he, incidence_of_ends he']
      generalize (if x = w then (1 : F₂) else 0) = p
      generalize (if y = w then (1 : F₂) else 0) = q
      generalize (if (s ^ k) y = w then (1 : F₂) else 0) = r
      revert p q r
      decide)
  have h7 := card_arc_le (s := s) o y k
  have h8 := Finset.card_insert_le e (insert e' (arc s o y k))
  have h9 := Finset.card_insert_le e' (arc s o y k)
  omega

end Frame
end FiveFlowOddness
end GraphPuzzles
