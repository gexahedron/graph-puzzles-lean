module

public import GraphPuzzles.NineHalves.SweepBoard

@[expose] public section

/-! # The patterns supplied by a slide on the long row -/

namespace GraphPuzzles.NineHalves.Sweep

variable {α : Type*} {H : Shore α} (D : Sweep H)

theorem word_i : invert (D.word true false false none) = minor D.i D.j 4 := by
  funext t
  unfold word i j
  generalize D.e = e
  generalize D.f = f
  cases e <;> cases f <;> fin_cases t <;> rfl

theorem word_j : invert (D.word false true false none) = minor D.j D.i 4 := by
  funext t
  unfold word i j
  generalize D.e = e
  generalize D.f = f
  cases e <;> cases f <;> fin_cases t <;> rfl

theorem word_all : D.word true true true none = uniform D.i D.j 4 := by
  funext t
  unfold word i j
  generalize D.e = e
  generalize D.f = f
  cases e <;> cases f <;> fin_cases t <;> rfl

theorem word_closed : Function.update (D.word true true true none) 4 none = two D.i D.j := by
  funext t
  unfold word i j
  generalize D.e = e
  generalize D.f = f
  cases e <;> cases f <;> fin_cases t <;> rfl

theorem word_c : D.word true true true (some false) = four D.h D.c := by
  funext t
  unfold word h c
  generalize D.e = e
  generalize D.f = f
  cases e <;> cases f <;> fin_cases t <;> rfl

theorem word_j' : D.word true false true (some true) = four D.h D.j := by
  funext t
  unfold word h j
  generalize D.e = e
  generalize D.f = f
  cases e <;> cases f <;> fin_cases t <;> rfl

theorem ij : D.i ≠ D.j := by simp [i,j,rim_eq]

variable [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem ends_ti : D.fixed.ends D.W.set = {H.t,D.I,D.star} := by
  rw [D.ends]; ext; simp [or_left_comm]

omit [Fintype α] in
theorem ends_ts : D.fixed.ends D.W.set = {H.t,D.star,D.I} := by
  rw [D.ends]; ext; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

omit [Fintype α] in
theorem ends_is : D.fixed.ends D.W.set = {D.I,D.star,H.t} := by
  rw [D.ends]; ext; simp [or_comm]

theorem minority_i (h : D.walk.Change H.t D.I) : H.Offers 1 (minor D.i D.j 4) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨z,hf,ha,-,ht,hI,hs⟩ := hi.signs D.ends_ti
  have hh := D.change hi.1 hi.2.1 hf ha
  rw [ht,hI,hs] at hh
  rw [← D.word_i]
  exact (hh.all (by simp) (fun _ _ ↦ rfl)).neg

theorem minority_j (h : D.walk.Change H.t D.star) : H.Offers 1 (minor D.j D.i 4) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨z,hf,ha,-,ht,hs,hI⟩ := hi.signs D.ends_ts
  have hh := D.change hi.1 hi.2.1 hf ha
  rw [ht,hI,hs] at hh
  rw [← D.word_j]
  exact (hh.all (by simp) (fun _ _ ↦ rfl)).neg

theorem same (h : D.walk.Change D.I D.star) : H.Offers 1 (uniform D.i D.j 4) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨z,hf,ha,-,hI,hs,ht⟩ := hi.signs D.ends_is
  have hh := D.change hi.1 hi.2.1 hf ha
  rw [ht,hI,hs] at hh
  rw [← D.word_all]
  exact hh.all (by simp) (fun _ _ ↦ rfl)

theorem hit (hn : ¬ H.Pair D.i D.j) : D.walk.Visit H.t := by
  by_contra hno
  obtain ⟨i,hi,he⟩ := Walk.skipped D.ends_is hno
  obtain ⟨z,hf,ha,-,hI,hs,ht⟩ := hi.signs D.ends_is
  have hh := D.change hi.1 hi.2.1 hf ha
  have h4 : (true,H.t) = H.site 4 := by rw [H.site_t,D.long]
  rw [ht,hI,hs,he,h4] at hh
  have hfull := hh.close
  change H.Full (Function.update (D.word true true true none) 4 none) at hfull
  rw [D.word_closed] at hfull
  exact hn (hfull.two_pair D.ij)

theorem first_t (hn : ¬H.Full (four D.h D.c)) : D.walk.Visit H.t := by
  by_contra hno
  have hi : 0 < D.W.n := by rw [D.W_n]; omega
  have h' : D.walk.target 0 ≠ H.t := fun h ↦ hno ⟨0,hi,rfl,h⟩
  obtain ⟨z,hf,hr,h0,ht,h1⟩ := Walk.avoid hi rfl D.ends_is h' false true
  have hI : z D.I = false := by rcases h1 with h|h <;> exact h.1
  have hs : z D.star = false := by rcases h1 with h|h <;> exact h.2
  have hh := D.first hf hr
  rw [h0,ht,hI,hs] at hh
  rw [← D.word_c] at hn
  exact hn hh

theorem first_i (hn : ¬H.Full (four D.h D.j)) : D.walk.Visit D.I := by
  by_contra hno
  have hi : 0 < D.W.n := by rw [D.W_n]; omega
  have h' : D.walk.target 0 ≠ D.I := fun h ↦ hno ⟨0,hi,rfl,h⟩
  obtain ⟨z,hf,hr,h0,hI,h1⟩ := Walk.avoid hi rfl D.ends_ts h' true false
  have ht : z H.t = true := by rcases h1 with h|h <;> exact h.1
  have hs : z D.star = true := by rcases h1 with h|h <;> exact h.2
  have hh := D.first hf hr
  rw [h0,ht,hI,hs] at hh
  rw [← D.word_j'] at hn
  exact hn hh

theorem from_t (hv : D.walk.Visit H.t) :
    H.Offers 1 (minor D.j D.i 4) ∨ (H.Offers 1 (minor D.i D.j 4) ∧ H.Offers 1 (uniform D.i D.j 4)) := by
  rcases hv.bridge D.last D.ends_ts with h | ⟨h1,h2⟩
  · exact .inl (D.minority_j h)
  · exact .inr ⟨D.minority_i h1,D.same h2.symm⟩

theorem from_i (hv : D.walk.Visit D.I) :
    H.Offers 1 (uniform D.i D.j 4) ∨ (H.Offers 1 (minor D.i D.j 4) ∧ H.Offers 1 (minor D.j D.i 4)) := by
  rcases hv.bridge D.last D.ends_is with h | ⟨h1,h2⟩
  · exact .inl (D.same h)
  · exact .inr ⟨D.minority_i h1.symm,D.minority_j h2.symm⟩

end GraphPuzzles.NineHalves.Sweep
