module

public import GraphPuzzles.NineHalves.ShorePalette

@[expose] public section

/-! # The obstruction to gluing two shores

The second shore is read on the old row 1 in the forward direction
and on the old row 0 in reverse. Its names in the coordinates of the
first shore are 3, 2, 0, 1, 4. -/

namespace GraphPuzzles.NineHalves

def toY (a : Pattern) : Pattern := fun t ↦ a (turn t)
def toX (a : Pattern) : Pattern := fun t ↦ a (unturn t)

@[simp] theorem toY_toX (a : Pattern) : toY (toX a) = a := by funext t; simp [toY,toX]
@[simp] theorem toX_toY (a : Pattern) : toX (toY a) = a := by funext t; simp [toY,toX]

theorem toY_eq {i j : Stub} : turn i = j ↔ i = unturn j := by
  constructor
  · intro h; rw [← h,unturn_turn]
  · intro h; rw [h,turn_unturn]

theorem toX_eq {i j : Stub} : unturn i = j ↔ i = turn j := by
  constructor
  · intro h; rw [← h,turn_unturn]
  · intro h; rw [h,unturn_turn]

@[simp] theorem toY_two (i j : Stub) : toY (two i j) = two (unturn i) (unturn j) := by
  funext t; simp [two,toY,toY_eq]

@[simp] theorem toY_four (i j : Stub) : toY (four i j) = four (unturn i) (unturn j) := by
  funext t; simp [four,toY,toY_eq,ne_eq]

@[simp] theorem toX_two (i j : Stub) : toX (two i j) = two (turn i) (turn j) := by
  funext t; simp [two,toX,toX_eq]

@[simp] theorem toX_four (i j : Stub) : toX (four i j) = four (turn i) (turn j) := by
  funext t; simp [four,toX,toX_eq,ne_eq]

def negateBoard {α : Type*} (w : Board α) : Board α := fun c u ↦ (w c u).neg

namespace Shore
variable {α : Type*} {H : Shore α} {w : Board α} {i j : Stub} {a : Pattern} {k : ℕ}

theorem Valid.neg (h : H.Valid w) : H.Valid (negateBoard w) := by
  refine ⟨h.wt,fun c i hi ↦ ?_,fun u hu ↦ ?_⟩
  · change (H.line w c i).neg.right = opp (H.line w c (i+1)).neg.left
    rw [Cell.right_neg, Cell.left_neg, h.row c i hi]
  · simp [negateBoard,h.spoke u hu]

theorem neg_out (H : Shore α) (w : Board α) : H.out (negateBoard w) = invert (H.out w) := by
  funext t
  change (w _ _).neg.emit (slot t) = opp ((w _ _).emit (slot t))
  cases slot t
  · exact Cell.left_neg _
  · exact Cell.right_neg _
  · exact Cell.spoke_neg _

theorem Full.neg (h : H.Full a) : H.Full (invert a) := by
  obtain ⟨w,hw,hc,rfl⟩ := h
  exact ⟨_,hw.neg,hc,H.neg_out w⟩

theorem Safe.neg (h : H.Safe w) : H.Safe (negateBoard w) := by
  rcases h with h | h
  · exact .inl h
  refine .inr fun c v hv hz ↦ ?_
  obtain ⟨i,hi|⟨hi,he⟩⟩ := h c v hv hz
  · exact ⟨i,.inl hi⟩
  · exact ⟨i,.inr ⟨hi,by rw [neg_out,invert,he]; rfl⟩⟩

variable [DecidableEq α]

/-- The palette of Y in the original names. -/
def P (H : Shore α) (i j : Stub) := H.Pair (unturn i) (unturn j)

theorem P.ne (h : H.P i j) : i ≠ j := fun e ↦ Pair.ne h (congrArg unturn e)
theorem P.symm (h : H.P i j) : H.P j i := Pair.symm h

variable [Fintype α]

theorem Has.neg (h : H.Has k a) : H.Has k (invert a) := by
  obtain ⟨w,hw,hc,rfl⟩ := h
  exact ⟨_,hw.neg,hc,H.neg_out w⟩

theorem Offers.neg (h : H.Offers k a) : H.Offers k (invert a) := by
  obtain ⟨w,hw,hc,rfl,hs⟩ := h
  exact ⟨_,hw.neg,hc,H.neg_out w,hs.neg⟩

def Lift (H : Shore α) (k : ℕ) (a : Pattern) := H.Offers k (toY a)

theorem Lift.neg (h : H.Lift k a) : H.Lift k (invert a) := Offers.neg h

theorem P.two (h : H.P i j) : H.Full (toY (two i j)) := by
  rw [toY_two]; exact Pair.two h

theorem P.choose (h : H.P i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ H.P i k ∧ ∀ l, l ≠ i → l ≠ j → l ≠ k → H.Full (toY (four i l)) := by
  obtain ⟨k,hi,hj,hk,hl⟩ := Pair.choose h
  have inj : Function.Injective unturn := Function.LeftInverse.injective turn_unturn
  refine ⟨turn k,mt toY_eq.mp hi,mt toY_eq.mp hj,by unfold P; rwa [unturn_turn],?_⟩
  intro l a b c
  rw [toY_four]
  exact hl _ (fun e ↦ a (inj e)) (fun e ↦ b (inj e)) (mt toX_eq.mp c)

end Shore

variable {α : Type*} [DecidableEq α] [Fintype α] {X Y : Shore α} {a : Pattern} {i j : Stub}

/-- Compare relative signs. The second board will be negated when actually gluing. -/
def Clash (X Y : Shore α) : Prop :=
  ∀ k m a, X.Has k a → Y.Lift m a → k+m = 0 ∨ k+m = 2 → False

namespace Clash

theorem full (h : Clash X Y) (hx : X.Full a) (hy : Y.Full (toY a)) : False :=
  h 0 0 a hx.has hy.offers (.inl rfl)

theorem separate (h : Clash X Y) (hx : X.Pair i j) (hy : Y.P i j) : False :=
  h.full hx.two hy.two

theorem one (h : Clash X Y) (hx : X.Has 1 a) (hy : Y.Lift 1 a) : False :=
  h 1 1 a hx hy (.inr rfl)

theorem left (h : Clash X Y) {k : ℕ} (hx : X.Has k a) (hy : Y.Full (toY a))
    (hk : k = 0 ∨ k = 2) : False := h k 0 a hx hy.offers hk

theorem right (h : Clash X Y) {k : ℕ} (hx : X.Full (toX a)) (hy : Y.Offers k a)
    (hk : k = 0 ∨ k = 2) : False :=
  h 0 k _ hx.has (by unfold Shore.Lift; rwa [toY_toX]) (by simpa)

end Clash
end GraphPuzzles.NineHalves
