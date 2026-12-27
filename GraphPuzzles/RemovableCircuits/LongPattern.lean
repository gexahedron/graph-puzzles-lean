module

public import GraphPuzzles.RemovableCircuits.LongGraph

@[expose] public section

/-!
# The pattern of a long chain has a removable circuit

The circuit `D` of the manuscript has the rim edges `(s + 1, s + 2)`, `(s - 3, s - 2)` of the first
rim, two rim edges of the second, and four spokes. The symmetric difference of the rims and `D` is
the manuscript's complementary 2-factor. It contains every retained rim edge and the four spokes
of `D`, and these spokes join the four remaining rim paths in a cycle.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Long

open LoopMultigraph

variable {n : ℕ}

/-- The rim edge between the positions `ε k` and `ε (k + 1)` after `r`. -/
def dirEdge (ε : ℤ) (b : Bool) (r : Fin n) (k : ℤ) : PermEdge n :=
  Sum.inl (b, rot n (if ε = 1 then k else -k - 1) r)

theorem dirEdge_joins (π : Equiv.Perm (Fin n)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (b : Bool)
    (r : Fin n) (k : ℤ) :
    Joins (permGraph π) (dirEdge ε b r k) (b, rot n (ε * k) r) (b, rot n (ε * (k + 1)) r) := by
  rcases hε with rfl | rfl
  · left
    constructor
    · simp [dirEdge, permGraph]
    · change (b, finRotate n (rot n (if (1 : ℤ) = 1 then k else -k - 1) r)) = _
      rw [rotate_rot]
      simp
  · right
    constructor
    · change (b, rot n (if (-1 : ℤ) = 1 then k else -k - 1) r) = _
      rw [ite_eq_right (by decide), show -k - 1 = -1 * (k + 1) by ring]
    · change (b, finRotate n (rot n (if (-1 : ℤ) = 1 then k else -k - 1) r)) = _
      rw [rotate_rot, ite_eq_right (by decide), show -k - 1 + 1 = -1 * k by ring]

theorem dirEdge_inj {ε : ℤ} {b b' : Bool} {r r' : Fin n} {k l : ℤ}
    (h : dirEdge ε b r k = dirEdge ε b' r' l) : b = b' ∧ (r = r' → l - k < n → k - l < n → k = l) := by
  have h1 := Prod.mk.inj (Sum.inl.inj h)
  refine ⟨h1.1, ?_⟩
  rintro rfl h2 h3
  have h4 := h1.2
  split_ifs at h4
  · exact rot_inj h4 h2 h3
  · have := rot_inj h4 (by omega) (by omega)
    omega

/-- A function on the integers that is constant along an interval. -/
theorem const_of_step {α : Type*} {f : ℤ → α} {a b : ℤ}
    (h : ∀ k, a ≤ k → k < b → f k = f (k + 1)) : ∀ k, a ≤ k → k ≤ b → f k = f a := by
  intro k hk hb
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = a + m := ⟨(k - a).toNat, by omega⟩
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih (by omega), h (a + m) (by omega) (by omega)]
    congr 1
    push_cast
    ring

variable (π : Equiv.Perm (Fin n)) (s : Fin n) (ε : ℤ)

/-- The offsets of the spokes of `D`. -/
def spokeOff : Fin 8 → ℤ := ![1, 2, 2, -3, -3, -2, -2, 1]

/-- The rims of the vertices of `D`. -/
def vertRim : Fin 8 → Bool := ![false, false, true, true, false, false, true, true]

/-- The vertices of `D` in cyclic order. -/
def dVert (i : Fin 8) : Bool × Fin n :=
  if vertRim i then (true, π (rot n (spokeOff i) s)) else (false, rot n (spokeOff i) s)

/-- The edges of `D` in cyclic order. -/
def dEdge : Fin 8 → PermEdge n :=
  ![dirEdge 1 false s 1, Sum.inr (rot n 2 s), dirEdge ε true (π (rot n 1 s)) 2,
    Sum.inr (rot n (-3) s), dirEdge 1 false s (-3), Sum.inr (rot n (-2) s),
    dirEdge ε true (π (rot n 1 s)) (-1), Sum.inr (rot n 1 s)]

theorem dVert_injective (hn : 7 ≤ n) : Function.Injective (dVert π s) := by
  intro i j h
  have key : ∀ i j : Fin 8, vertRim i = vertRim j → spokeOff i = spokeOff j → i = j := by decide
  have bd : ∀ i j : Fin 8, spokeOff i - spokeOff j ≤ 5 := by decide
  have h1 := bd i j
  have h2 := bd j i
  cases hi : vertRim i <;> cases hj : vertRim j <;> simp [dVert, hi, hj] at h
  · exact key i j (hi.trans hj.symm) (rot_inj h (by omega) (by omega))
  · exact key i j (hi.trans hj.symm) (rot_inj h (by omega) (by omega))

theorem spoke_joins (j : Fin n) : Joins (permGraph π) (Sum.inr j) (false, j) (true, π j) :=
  .inl ⟨rfl, rfl⟩

theorem Joins.symm' {V E : Type*} [Fintype V] [Fintype E] {G : LoopMultigraph V E} {e : E}
    {x y : V} (h : Joins G e x y) : Joins G e y x := Or.symm h

variable {π s ε}

theorem dEdge_joins (hε : ε = 1 ∨ ε = -1) (h : LongPattern π s ε) :
    ∀ i, Joins (permGraph π) (dEdge π s ε i) (dVert π s i) (dVert π s (i + 1)) := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have hb := dirEdge_joins π hε true (π (rot n 1 s))
  have ha := dirEdge_joins π (.inl rfl) false s
  intro i
  fin_cases i
  · exact ha 1
  · exact spoke_joins π _
  · have := hb 2
    rw [show ε * (2 + 1) = 3 * ε by ring, ← h3, mul_comm ε 2, ← h2] at this
    exact this
  · exact (spoke_joins π _).symm'
  · exact ha (-3)
  · exact spoke_joins π _
  · have := hb (-1)
    rw [show ε * (-1) = -ε by ring, ← h4, neg_add_cancel, mul_zero, rot_zero] at this
    exact this
  · exact (spoke_joins π _).symm'

/-- **The final configuration of a long chain has a removable circuit.** -/
theorem patternStatement : PatternStatement := by
  intro n π s ε hn hε h
  let C := octagon (dVert_injective π s hn) (dEdge_joins hε h)
  have hC : ∀ x, x ∈ C.edges ↔ ∃ i, dEdge π s ε i = x := fun x ↦ mem_octagon
  refine removable_of_few π (by omega) C fun c e₀ _ hc ↦ ?_
  -- all edges of the complementary 2-factor are respected
  have hU := fun e ↦ unbroken π C hc (e := e)
  -- the spokes of `D`
  have hsp : ∀ i : Fin 8, ∀ j : Fin n, dEdge π s ε i = Sum.inr j → c (false, j) = c (true, π j) :=
    fun i j hi ↦ (spoke_joins π j).colour (hU _ (.inr ⟨(hC _).2 ⟨i, hi⟩, by simp [permRim]⟩))
  have s1 := hsp 7 _ rfl
  have s2 := hsp 1 _ rfl
  have s3 := hsp 3 _ rfl
  have s4 := hsp 5 _ rfl
  -- the retained rim edges
  have hA : ∀ k : ℤ, -3 < k → k < n - 3 → k ≠ 1 →
      c (false, rot n k s) = c (false, rot n (k + 1) s) := by
    intro k h1 h2 h3
    have hj := dirEdge_joins π (.inl rfl) false s k
    rw [one_mul, one_mul] at hj
    refine hj.colour (hU _ (.inl ⟨by simp [permRim, dirEdge], ?_⟩))
    rw [hC]
    rintro ⟨i, hi⟩
    fin_cases i
    · exact h3 ((dirEdge_inj hi).2 rfl (by omega) (by omega)).symm
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact absurd hi (by simp [dEdge, dirEdge])
    · have := (dirEdge_inj hi).2 rfl (by omega) (by omega)
      omega
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact absurd hi (by simp [dEdge, dirEdge])
  have hB : ∀ k : ℤ, -1 < k → k < n - 1 → k ≠ 2 →
      c (true, rot n (ε * k) (π (rot n 1 s))) = c (true, rot n (ε * (k + 1)) (π (rot n 1 s))) := by
    intro k h1 h2 h3
    have hj := dirEdge_joins π hε true (π (rot n 1 s)) k
    refine hj.colour (hU _ (.inl ⟨by simp [permRim, dirEdge], ?_⟩))
    rw [hC]
    rintro ⟨i, hi⟩
    fin_cases i
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact h3 ((dirEdge_inj hi).2 rfl (by omega) (by omega)).symm
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact absurd hi (by simp [dEdge, dirEdge])
    · exact absurd hi (by simp [dEdge, dirEdge])
    · have := (dirEdge_inj hi).2 rfl (by omega) (by omega)
      omega
    · exact absurd hi (by simp [dEdge, dirEdge])
  -- the four paths
  have a1 := const_of_step (f := fun k ↦ c (false, rot n k s)) (a := -2) (b := 1)
    fun k h1 h2 ↦ hA k (by omega) (by omega) (by omega)
  have a2 := const_of_step (f := fun k ↦ c (false, rot n k s)) (a := 2) (b := n - 3)
    fun k h1 h2 ↦ hA k (by omega) (by omega) (by omega)
  have b1 := const_of_step (f := fun k ↦ c (true, rot n (ε * k) (π (rot n 1 s)))) (a := 0) (b := 2)
    fun k h1 h2 ↦ hB k (by omega) (by omega) (by omega)
  have b2 := const_of_step (f := fun k ↦ c (true, rot n (ε * k) (π (rot n 1 s)))) (a := 3)
    (b := n - 1) fun k h1 h2 ↦ hB k (by omega) (by omega) (by omega)
  obtain ⟨-, h2, h3, h4⟩ := h
  have e1 := a1 1 (by omega) (by omega)
  have e2 := a2 (n - 3) (by omega) (by omega)
  have e3 := b1 2 (by omega) (by omega)
  have e4 := b2 (n - 1) (by omega) (by omega)
  have p1 : rot n (n - 3) s = rot n (-3) s := by
    rw [← rot_period (-3) s, show (n : ℤ) - 3 = -3 + n by ring]
  have p2 : rot n (ε * (n - 1)) (π (rot n 1 s)) = rot n (-ε) (π (rot n 1 s)) := by
    rw [rot_eq_iff]
    exact ⟨-ε, by ring⟩
  simp only [p1, p2, mul_zero, rot_zero] at e1 e2 e3 e4 b1
  rw [mul_comm ε 2, ← h2] at e3
  rw [← h4, mul_comm ε 3, ← h3] at e4
  simp only [mul_comm ε 3, ← h3] at b2
  -- one colour
  have hall : ∀ x, c x = c (false, rot n 1 s) := by
    rintro ⟨b, i⟩
    cases b
    · obtain ⟨k, h1, h2, rfl⟩ := exists_rot (-2) s i
      rcases le_or_gt k 1 with hk | hk
      · rw [a1 k h1 hk, e1]
      · rw [a2 k (by omega) (by omega), s2, e3, ← s1]
    · obtain ⟨k, h1, h2, rfl⟩ := exists_rot_dir hε (π (rot n 1 s)) i
      rcases le_or_gt k 2 with hk | hk
      · rw [b1 k h1 hk, ← s1]
      · rw [b2 k (by omega) (by omega), ← s3, e2, s2, e3, ← s1]
  exact fun x y ↦ (hall x).trans (hall y).symm

end Long
end RemovableCircuits
end GraphPuzzles
