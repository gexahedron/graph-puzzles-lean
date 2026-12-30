module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.LayerDefs
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Input
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.PackModels
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lifting the overlap calculation to all odd rims

Each passing record has its actual predecessor and successor on the rim.
Pruning can therefore be iterated arbitrarily. If a window has already
exhausted the rim then all its rows contain a forward neighbour.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n k : ℕ} {S L : List ℕ}

private theorem reverseD {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {x y : Bool × Fin n}
    (h : DAdj π m x y) : DAdj π m y x := by
  obtain ⟨e, he, hj⟩ := h
  exact ⟨e, he, hj.symm⟩

/-- An edge on both rims makes both doubled paths odd. -/
theorem TwoHyp.no_first {F : Frame n} (h : TwoHyp F) : F.D 0 1 ≠ n - 1 := by
  intro hd
  have hn := h.2.1
  have A := frame n F h.1 hn
  have hp := (A.p_iff 0 1).2 hd
  rw [Nat.mod_eq_of_lt (by omega)] at hp
  obtain ⟨_, dU, dV, _⟩ := dAdj n F 1 h.1 rfl (by omega)
  have f0 : F.fd (F.lab 0) = 0 := A.fdn_zero
  have eU := dU 0 (by omega)
  have eV := dV (F.lab 0) (by omega) (by rw [f0]; omega) (by rw [f0])
  have lp : F.lab (F.p 0) = F.up (F.lab 0) := A.lab_num _
  rw [← lp, hp] at eV
  refine h.not_succeeds (ℓ := 1) (.inl rfl) (by omega)
    (genZero n F 1 h.1 (.inl rfl) (by omega) fun i => ?_)
  fin_cases i
  · exact ⟨3, by decide, .single eU⟩
  · exact ⟨2, by decide, .single eV⟩
  · exact ⟨1, by decide, .single (reverseD eV)⟩
  · exact ⟨0, by decide, .single (reverseD eU)⟩

private theorem record_two_eq (F : Frame n) (h : TwoHyp F) :
    record F 2 = F.fdn 1 % 2 := by
  have hn := h.2.1
  have hp := h.no_first
  have hm := h.flip.no_first
  have A := frame n F h.1 hn
  rw [A.flip_D] at hm
  have hd := A.D_even 0 1
  have ho := h.1
  have hf := A.fdn_eq 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have h1 : F.fdn 1 ≠ 1 ∧ F.fdn 1 ≠ n - 1 := by split at hf <;> omega
  have hz : dis F 0 1 = F.fdn 1 := by simp [dis, rel, A.fdn_zero]
  simp [record, frRow, tag, hz, h1.1, h1.2]

theorem good_two : Good 2 [0,1] := by
  intro n F h
  have hn := h.2.1
  refine ⟨by omega, ?_⟩
  rw [record_two_eq F h]
  simp
  omega

/-- Both neighbours are realised even at the seam of the cyclic order. -/
theorem Good.pruned (g : Good k S) : Good k (prune k S) := by
  intro n F h
  obtain ⟨hle, hS⟩ := g n F h
  simp only [prune, List.mem_filter, Bool.and_eq_true]
  refine ⟨hle, hS, ?_, ?_⟩
  · exact List.contains_iff_mem.mpr (List.mem_map.mpr
      ⟨_, (g n (F.shift 1) (h.shift 1)).2, (overlap_record F k).symm⟩)
  · refine List.contains_iff_mem.mpr (List.mem_map.mpr
      ⟨_, (g n (F.shift (n-1)) (h.shift (n-1))).2, ?_⟩)
    have hn := h.2.1
    rw [overlap_record, shift_shift, Nat.sub_add_cancel (by omega), shift_n]

theorem Good.trimmed (g : Good k S) (t : ℕ) : Good k (trim k S t) := by
  induction t with
  | zero => exact g
  | succ t ih => exact ih.pruned

theorem Good.enlarge (g : Good k S) (h : ∀ r ∈ S, r ∈ L) : Good k L := by
  intro n F hf
  obtain ⟨hle, hm⟩ := g n F hf
  exact ⟨hle, h _ hm⟩

/-- The window covering the entire rim has no exterior neighbours. -/
theorem fullB_record (F : Frame n) (h : TwoHyp F) : fullB n (record F n) = true := by
  have A := frame n F h.1 h.2.1
  have M := models_record F n h.1 le_rfl
  apply List.all_eq_true.mpr
  intro a ha
  have ha' := List.mem_range.mp ha
  have hp := A.p_lt a
  have ne : a ≠ F.p a := by
    intro he
    have := dis_p F h.2.1 a
    rw [← he] at this
    simp [dis, rel] at this
  refine List.any_eq_true.mpr ⟨F.p a, List.mem_range.mpr hp, beq_iff_eq.mpr ?_⟩
  exact (M.three h.2.1 h.1 ha' hp ne).mpr (dis_p F h.2.1 a)

/-- Extend the current window using the two overlapping projections. -/
theorem Good.next (g : Good k S) (hk : 0 < k)
    (size : k % 2 = 0 ∨ ∀ r ∈ S, fullB k r = false)
    (pass : ∀ p ∈ S, ∀ s ∈ S, suff k p = pref k s → ∀ d < 4,
      extend k p s d ∈ L ∨ Rejected (k+1) (extend k p s d)) :
    Good (k+1) L := by
  intro n F h
  obtain ⟨hle, hp⟩ := g n F h
  have hlt : k < n := by
    rcases hle.eq_or_lt with rfl | hlt
    · rcases size with h0 | h0
      · have ho := h.1
        omega
      · have hf := fullB_record F h
        rw [h0 _ hp] at hf
        contradiction
    · exact hlt
  have hs := (g n (F.shift 1) (h.shift 1)).2
  have hd : edge (record F (k+1)) 0 k < 4 := by
    rw [edge, ite_eq_left hk]
    exact Nat.mod_lt _ (by decide)
  refine ⟨hlt, ?_⟩
  have ht := extend_record F k hk
  rcases pass _ hp _ hs (overlap_record F k) _ hd with hL | he
  · rw [ht]
    exact hL
  · exact (he n F h hlt ht).elim

theorem first4_record (F : Frame n) : first4 (record F 11) = record F 4 :=
  record_mod F (j := 4) (k := 11) (by decide)

theorem second4_record (F : Frame n) : second4 (record F 11) = record (F.shift 1) 4 := by
  unfold second4
  rw [suff_record F 10]
  exact record_mod (F.shift 1) (j := 4) (k := 10) (by decide)

/-- Every successive window has the same oriented four-label projection. -/
theorem Good.constant (g : Good 11 S)
    (hp : ∀ r ∈ S, (first4 r = 1105 ∨ first4 r = 260) ∧ second4 r = first4 r)
    (F : Frame n) (h : TwoHyp F) :
    (record F 4 = 1105 ∨ record F 4 = 260) ∧ ∀ i, record (F.shift i) 4 = record F 4 := by
  have hh (G : Frame n) (hG : TwoHyp G) :
      (record G 4 = 1105 ∨ record G 4 = 260) ∧ record (G.shift 1) 4 = record G 4 := by
    simpa only [first4_record, second4_record] using hp _ (g n G hG).2
  refine ⟨(hh F h).1, ?_⟩
  intro i
  induction i with
  | zero => rw [shift_zero]
  | succ i ih =>
    rw [← shift_shift]
    exact (hh (F.shift i) (h.shift i)).2.trans ih

/-- Orient V so that the three successive gaps are odd and have length at least three. -/
theorem Good.uniform (g : Good 11 S)
    (hp : ∀ r ∈ S, (first4 r = 1105 ∨ first4 r = 260) ∧ second4 r = first4 r)
    (F : Frame n) (h : TwoHyp F) :
    ∃ G : Frame n, TwoHyp G ∧ ∀ i, record (G.shift i) 4 = 1105 := by
  obtain ⟨hF, hF'⟩ := g.constant hp F h
  rcases hF with hF | hF
  · exact ⟨F, h, fun i => (hF' i).trans hF⟩
  obtain ⟨hG, hG'⟩ := g.constant hp F.flip h.flip
  rcases hG with hG | hG
  · exact ⟨F.flip, h.flip, fun i => (hG' i).trans hG⟩
  have h4 : 4 ≤ n := le_trans (by decide : 4 ≤ 11) (g n F h).1
  have h1 := models_record F 4 h.1 h4 1 0 (by decide) (by decide) (by decide)
  have h2 := models_record F.flip 4 h.1 h4 0 1 (by decide) (by decide) (by decide)
  rw [hF] at h1
  rw [hG, dis_flip] at h2
  exact absurd (h1.trans h2.symm) (by decide)

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
