module

public import GraphPuzzles.NineHalves.Shores
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # Gluing at the five stubs

Read the second board in the original coordinates and restore the
two rim edges of each cyclic order and the unique split spoke. -/

namespace GraphPuzzles.NineHalves.Chart
open Frame

variable {n : ℕ} [NeZero n] (D : Chart n) (x y : Board (Fin n))

def outer (y : Board (Fin n)) (c : Bool) (v : Fin n) : Cell :=
  if c then y false v else (y true v).rev

omit [NeZero n] in
theorem outer_wt (c : Bool) (v : Fin n) : (outer y c v).wt = (y (!c) v).wt := by
  cases c <;> simp [outer]

omit [NeZero n] in
theorem outer_spoke (c : Bool) (v : Fin n) : (outer y c v).spoke = (y (!c) v).spoke := by
  cases c <;> rfl

def join (v : Vertex n) : Cell := if v ∈ D.X then x v.1 v.2 else outer y v.1 v.2

theorem join_in {c : Bool} {v : Fin n} (h : (c,v) ∈ D.X) : D.join x y (c,v) = x c v :=
  ite_eq_left h

theorem join_out {c : Bool} {v : Fin n} (h : (c,v) ∈ D.Xᶜ) :
    D.join x y (c,v) = outer y c v := ite_eq_right (Finset.mem_compl.mp h)

variable {D x y}

structure Align (D : Chart n) (x y : Board (Fin n)) : Prop where
  left : ∀ c, (outer y c (D.get c (n-1))).right = opp (x c (D.get c 0)).left
  right : ∀ c, (x c (D.get c (D.len c-1))).right = opp (outer y c (D.get c (D.len c))).left
  spoke : (x D.J D.t).spoke = opp (outer y (!D.J) D.t).spoke

theorem align (h : D.B.out y = invert (toY (D.A.out x))) : D.Align x y := by
  have b0 : (y false ((D.B.row false).tip false)).left =
      opp (x true ((D.A.row true).tip true)).right := congrFun h 0
  have b1 : (y false ((D.B.row false).tip true)).right =
      opp (x true ((D.A.row true).tip false)).left := congrFun h 1
  have b2 : (y true ((D.B.row true).tip false)).left =
      opp (x false ((D.A.row false).tip false)).left := congrFun h 2
  have b3 : (y true ((D.B.row true).tip true)).right =
      opp (x false ((D.A.row false).tip true)).right := congrFun h 3
  rw [D.B_left] at b0
  rw [D.B_right] at b1
  rw [D.B_rev_left] at b2
  rw [D.B_rev_right] at b3
  refine ⟨?_,?_,?_⟩
  · intro c; cases c
    · exact b2
    · exact b1
  · intro c; cases c
    · exact opp_swap b3
    · exact opp_swap b0
  · rw [outer_spoke,Bool.not_not]
    exact opp_swap (congrFun h 4)

theorem outer_row (hy : D.B.Valid y) (c : Bool) (i : ℕ) (hl : D.len c ≤ i)
    (hi : i+1 < n) :
    (outer y c (D.get c i)).right = opp (outer y c (D.get c (i+1))).left := by
  have aux (b : Bool) (j : ℕ) (hj : j+1 < n-D.len (!b)) :
      (y b (D.get (!b) (if b then n-1-j else D.len (!b)+j))).right =
      opp (y b (D.get (!b) (if b then n-1-(j+1) else D.len (!b)+(j+1)))).left := by
    have h1 : j+1 < (D.rear b).n := by rwa [D.rear_n]
    rw [← D.rear_get (c:=b) (i:=j) (by omega),← D.rear_get h1]
    exact hy.row b j h1
  cases c
  · have h := aux true (n-1-(i+1)) (by simp only [Bool.not_true]; omega)
    simp only [Bool.not_true, ↓reduceIte] at h
    rw [show n-1-(n-1-(i+1)) = i+1 by omega,show n-1-(n-1-(i+1)+1) = i by omega] at h
    exact opp_swap h
  · have h := aux false (i-D.len true) (by simp only [Bool.not_false]; omega)
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h
    rw [← Nat.add_assoc,Nat.add_sub_of_le hl] at h
    exact h

theorem Align.row (h : D.Align x y) (hx : D.A.Valid x) (hy : D.B.Valid y)
    (c : Bool) (u : Fin n) :
    (D.join x y (c,u)).right = opp (D.join x y (c,D.F.succ c u)).left := by
  obtain ⟨i,hi,rfl⟩ : ∃ i < n, D.get c i = u := ⟨_,D.idx_lt c u,D.get_idx c u⟩
  have low := D.pos c
  have high := D.lt c
  by_cases h0 : i = n-1
  · subst i
    rw [D.wrap,D.join_out _ _ (D.before c),D.join_in _ _ (D.at_start c)]
    exact h.left c
  by_cases h1 : i = D.len c-1
  · subst i
    rw [D.succ_end,D.join_in _ _ (D.at_end c),D.join_out _ _ (D.after c)]
    exact h.right c
  have hi' : i+1 < n := by omega
  rw [D.succ]
  by_cases hi'' : i+1 < D.len c
  · have h2 : (c,D.get c i) ∈ D.X := by rw [D.mem,D.idx_get c hi]; omega
    have h3 : (c,D.get c (i+1)) ∈ D.X := by rwa [D.mem,D.idx_get c hi']
    rw [D.join_in _ _ h2,D.join_in _ _ h3]
    exact hx.row c i hi''
  · have h2 : (c,D.get c i) ∈ D.Xᶜ := by rw [D.mem',D.idx_get c hi]; omega
    have h3 : (c,D.get c (i+1)) ∈ D.Xᶜ := by rw [D.mem',D.idx_get c hi']; omega
    rw [D.join_out _ _ h2,D.join_out _ _ h3]
    exact outer_row hy c i (by omega) hi'

theorem Align.valid (h : D.Align x y) (hx : D.A.Valid x) (hy : D.B.Valid y) :
    D.F.Valid (D.join x y) := by
  refine ⟨?_,h.row hx hy,?_⟩
  · rintro ⟨c,u⟩
    by_cases h' : (c,u) ∈ D.X
    · rw [D.join_in x y h']; exact hx.wt c u (D.mem_A.mpr h')
    · have h'' := Finset.mem_compl.mpr h'
      rw [D.join_out x y h'',outer_wt]
      exact hy.wt _ _ (D.mem_B.mpr (by rwa [Bool.not_not]))
  · intro u
    by_cases h' : u = D.t
    · subst u
      have hh : (D.join x y (D.J,D.t)).spoke = opp (D.join x y (!D.J,D.t)).spoke := by
        rw [D.join_in x y D.path.2,D.join_out x y D.path'.2]
        exact h.spoke
      cases hj : D.J <;> rw [hj] at hh
      · exact hh
      · exact opp_swap hh
    have he := not_not.mp (mt (D.path.1 u).mp h')
    by_cases ha : (false,u) ∈ D.X
    · rw [D.join_in x y ha,D.join_in x y (he.mp ha)]
      exact hx.spoke u (S2Cut.mem_fullLabels.mpr ⟨ha,he.mp ha⟩)
    · have h0 := Finset.mem_compl.mpr ha
      have h1 := Finset.mem_compl.mpr (mt he.mpr ha)
      rw [D.join_out x y h0,D.join_out x y h1]
      exact opp_swap (hy.spoke u (S2Cut.mem_fullLabels.mpr ⟨h0,h1⟩))

end GraphPuzzles.NineHalves.Chart
