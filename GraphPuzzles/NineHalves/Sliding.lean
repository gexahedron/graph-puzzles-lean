module

public import GraphPuzzles.NineHalves.Walk

@[expose] public section

/-! # The sliding-pairing lemma in the form used for the two replacements -/

namespace GraphPuzzles.NineHalves

namespace Row

/-- At a change use both pairings, counting their common edges just once. -/
def both (n i j : ℕ) := pick n i j ∨ pick n (i+2) j

instance (n i j : ℕ) : Decidable (both n i j) := by unfold both; infer_instance

theorem both_bound {n i j : ℕ} (h : both n i j) : j+1 < n := by
  rcases h with h | h <;> exact h.1

theorem both_degree {n i j : ℕ} (h : n % 2 = 1) (hi : i+2 < n)
    (he : i % 2 = 0) (hj : j < n) :
    (prev (both n i) j ∨ both n i j) ∧ (prev (both n i) j ∧ both n i j ↔ j = i+1) := by
  unfold prev both pick
  omega

end Row

namespace Walk

variable {α : Type*} [DecidableEq α] [Fintype α] {R : Row α} {p : Pairing α}
  {i : ℕ} {a b d : α} {w : Walk R p}

/-- If an omitted label is not reached, it lies at an odd position
and the other two labels exchange at precisely that centre. -/
theorem skipped (he : p.ends R.set = {a,b,d}) (h : ¬ w.Visit d) :
    ∃ i, w.Jump i a b ∧ R.get (i+1) = d := by
  have hd : d ∈ p.ends R.set := by simp [he]
  obtain ⟨hd,hf⟩ := Pairing.mem_ends.mp hd
  have hi := R.lt _ hd
  have hg := R.get_idx _ hd
  have ho : R.idx d % 2 ≠ 0 := by
    intro hz
    exact h ⟨_,hi,hz,(w.at_end hi hz (by rwa [hg])).trans hg⟩
  have hn := w.odd
  let j := R.idx d - 1
  have hj : j+2 < R.n := by dsimp [j]; omega
  have hj' : j < R.n := by omega
  have ev : j % 2 = 0 := by dsimp [j]; omega
  have ev' : (j+2) % 2 = 0 := by omega
  have hc : R.get (j+1) = d := by rw [show j+1 = R.idx d by dsimp [j]; omega,hg]
  have h0 : w.target j ≠ d := fun h' ↦ h ⟨j,hj',ev,h'⟩
  have h1 : w.target (j+2) ≠ d := fun h' ↦ h ⟨_,hj,ev',h'⟩
  have diff : w.target j ≠ w.target (j+2) := by
    rw [w.reached hj' ev] at h0 ⊢
    rw [w.reached hj ev']
    exact (R.slide hj ev).at_fixed (w.root hj' ev) (w.root hj ev') (by rwa [hc])
      (by rw [hc]; exact Ne.symm h0)
  have f := w.mem hj' ev
  have g := w.mem hj ev'
  simp only [he,Finset.mem_insert,Finset.mem_singleton] at f g
  exact ⟨j,⟨hj,ev,by grind⟩,hc⟩

omit [Fintype α] in
theorem distinct (w : Walk R p) (h : p.ends R.set = {a,b,d}) :
    a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  have hc := w.three
  rw [h] at hc
  have h2 : ({b,d} : Finset _).card ≤ 2 := by
    simpa using Finset.card_insert_le b ({d} : Finset _)
  have hn : a ∉ ({b,d} : Finset _) := by
    intro he
    rw [Finset.insert_eq_of_mem he] at hc
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  refine ⟨hn.1,hn.2,?_⟩
  rw [Finset.card_insert_of_notMem (by simp [hn.1,hn.2])] at hc
  rintro rfl
  simp at hc

/-- Use all retained pairs at a change. The two changing ends are
negative, and the centre and the third end are positive. -/
theorem Jump.signs (h : w.Jump i a b) (he : p.ends R.set = {a,b,d}) :
    ∃ z, p.Changes z ∧ (∀ j, Row.both R.n i j → z (R.get (j+1)) = !z (R.get j)) ∧
      z (R.get (i+1)) = true ∧ z a = false ∧ z b = false ∧ z d = true := by
  obtain ⟨hi,ev,hc⟩ := h
  obtain ⟨hab,had,hbd⟩ := w.distinct he
  have hi' : i < R.n := by omega
  have ev' : (i+2) % 2 = 0 := by omega
  rw [w.reached hi' ev,w.reached hi ev'] at hc
  have hd : (w.root hi' ev).target ≠ (w.root hi ev').target := by grind
  obtain ⟨z,hp,hq,hr,hz,h0,h1⟩ := (R.slide hi ev).signs (w.root hi' ev) (w.root hi ev') hd
  have h2 : z a = false ∧ z b = false := by grind
  refine ⟨z,hp,?_,hz,h2.1,h2.2,Pairing.third_sign w.stable (w.root hi' ev).right
    he hab had hbd (w.root hi' ev).single hp hq h2.1 h2.2⟩
  intro j hj
  rcases hj with hj|hj
  · exact (R.picked i).signs hq hj
  · exact (R.picked (i+2)).signs hr hj

end Walk
end GraphPuzzles.NineHalves
