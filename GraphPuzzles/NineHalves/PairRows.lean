module

public import GraphPuzzles.NineHalves.Thread

@[expose] public section

/-! # Putting consecutive pairings on the physical intervals -/

namespace GraphPuzzles.NineHalves.Row

variable {α : Type*} {R : Row α} {z : α → Bool}

theorem even_all (hn : R.n % 2 = 0) (h0 : 0 < R.n)
    (alt : ∀ i, pick R.n R.n i → z (R.get (i+1)) = !z (R.get i)) :
    R.Thread z (fun _ ↦ 1) (fun _ ↦ true) := by
  apply thread_kept h0 alt
  intro i hi
  rw [marks_formula hi]
  simp only [Bool.toNat_true,pick]
  split_ifs <;> omega

theorem even_middle (hn : R.n % 2 = 0) (h0 : 0 < R.n)
    (alt : ∀ i, pick R.n 0 i → z (R.get (i+1)) = !z (R.get i)) :
    R.Thread z (fun _ ↦ 1) (fun _ ↦ false) := by
  apply thread_kept h0 alt
  intro i hi
  rw [marks_formula hi]
  simp only [Bool.toNat_false,pick]
  split_ifs <;> omega

/-- On an odd row the unpaired end retains its stub. -/
theorem odd_end (hn : R.n % 2 = 1) (e : Bool)
    (alt : ∀ i, pick R.n (R.side e) i → z (R.get (i+1)) = !z (R.get i)) :
    R.Thread z (fun _ ↦ 1) (fun f ↦ decide (f ≠ e)) := by
  apply thread_kept (by omega) alt
  intro i hi
  rw [marks_formula hi]
  cases e <;> simp [side,pick] <;> split_ifs <;> omega

variable [DecidableEq α]

theorem even_no_fixed (hn : R.n % 2 = 0) (v : α) (hv : v ∈ R.set) : R.along R.n v ≠ v := by
  have hi := R.lt _ hv
  rw [← R.get_idx v hv,Ne,(R.picked _).free hi]
  unfold prev pick
  omega

theorem odd_ends (hn : R.n % 2 = 1) (e : Bool) :
    (R.along (R.side e)).ends R.set = {R.tip e} := by
  apply R.root_end hn (R.side_lt (by omega) e)
  unfold side; split <;> omega

/-- Remove a dummy at the end of a row. Its incoming retained edge
becomes the real right stub, carrying the opposite of the dummy sign. -/
theorem Thread.drop {x : α} {hx : x ∉ R.set} {m : α → ℕ} {b : Bool → Bool}
    (h : (R.snoc x hx).Thread z m b) (h0 : 0 < R.n) (hm : m x = 1) (hb : b true = true) :
    R.Thread z m (fun e ↦ if e then false else b false) ∧ z (R.tip true) = !z x := by
  obtain ⟨l,r,he,hw,hl,hr⟩ := h
  have hend : (R.snoc x hx).tip true = x := by simp [tip,side]
  rw [hend,hb] at hr
  have hw' := hw x (by simp)
  have hlx : l x = false := by cases h : l x <;> simp_all
  have ha := he (R.n-1) (by simp only [snoc_n]; omega)
  rw [Nat.sub_add_cancel h0,R.snoc_last,R.snoc_get (by omega)] at ha
  obtain ⟨h1,h2⟩ := pin_opp.mp ha
  rw [hlx] at h1
  refine ⟨⟨l,r,?_,fun v hv ↦ hw _ (Finset.mem_insert_of_mem hv),?_,h1⟩,?_⟩
  · intro i hi
    have hh := he i (by rw [snoc_n]; omega)
    rw [R.snoc_get (by omega : i < R.n), R.snoc_get hi] at hh
    exact hh
  · have hh : (R.snoc x hx).tip false = R.tip false := R.snoc_get h0
    rwa [hh] at hl
  · have hn := h2 h1
    change z (R.get (R.n-1)) = !z x
    cases h3 : z (R.get (R.n-1)) <;> cases h4 : z x <;> simp_all

/-- If the root is internal, retain also its next edge. The next
position is then the only place with no marked rim end. -/
theorem extra_edge {j : ℕ} (hn : R.n % 2 = 1) (hj : j+1 < R.n) (he : j % 2 = 0)
    (alt : ∀ i, pick R.n j i → z (R.get (i+1)) = !z (R.get i))
    (ha : z (R.get (j+1)) = !z (R.get j)) :
    R.Thread z (fun v ↦ if v = R.get (j+1) then 0 else 1) (fun _ ↦ true) := by
  let e (i : ℕ) := pick R.n j i ∨ i = j
  have h (i) (hi : e i) : z (R.get (i+1)) = !z (R.get i) := by
    rcases hi with hi | rfl
    · exact alt i hi
    · exact ha
  classical
  apply thread_kept (by omega) h
  intro i hi
  rw [marks_formula hi]
  simp only [R.eq hi hj, Bool.toNat_true,e,pick]
  grind

end GraphPuzzles.NineHalves.Row
