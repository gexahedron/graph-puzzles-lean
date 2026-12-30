module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Input
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Trial
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Path
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Terminal
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Win

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n : ℕ} {F : Frame n} {k r i j : ℕ}

/-- Distinct starts cannot reach the same mark, since the partners on H form a matching. -/
theorem TrialData.distinct_marks (T : TrialData F k r i j) {a b : Fin 4} {s t : ℕ}
    (hab : a ≠ b)
    (h₁ : DJoin F.π ((F.shift i).mult (j-i)) ((F.shift i).start (j-i) a) (token F k s))
    (h₂ : DJoin F.π ((F.shift i).mult (j-i)) ((F.shift i).start (j-i) b) (token F k t))
    (hs : (F.shift i).onH (j-i) (token F k s)) (ht : (F.shift i).onH (j-i) (token F k t))
    (hsa : ∀ c, token F k s ≠ (F.shift i).start (j-i) c)
    (htb : ∀ c, token F k t ≠ (F.shift i).start (j-i) c) :
    token F k s ≠ token F k t := by
  have hl : j-i < n := Nat.lt_of_le_of_lt (Nat.sub_le j i) (T.jk.trans_le T.kn)
  have hinj := Gen.start_inj (frame n (F.shift i) T.hyp.1 T.hyp.2.1)
    (Nat.sub_pos_of_lt T.ij) hl
  obtain ⟨vert, S, -, hpos, surj, st, -, unique, -, -⟩ :=
    Gen.setup trav genReal (F.shift i) T.hyp.1 T.hyp.2.1 (Gen.odd_of T.len) hl
  obtain ⟨u, hu⟩ := surj _ (st a)
  obtain ⟨v, hv⟩ := surj _ (st b)
  obtain ⟨x, hx⟩ := surj _ hs
  obtain ⟨y, hy⟩ := surj _ ht
  have px := unique u x (by rw [hx, hu]; exact hsa a) (by rw [hu, hx]; exact h₁)
  have py := unique v y (by rw [hy, hv]; exact htb b) (by rw [hv, hy]; exact h₂)
  intro heq
  have hxy : x = y := Fin.ext (by rw [← hpos, ← hpos, hx, hy, heq])
  have huv : u = v := by
    calc
      u = S.partner x := by rw [← px, S.partner_partner]
      _ = S.partner y := by rw [hxy]
      _ = v := by rw [← py, S.partner_partner]
  exact hab (hinj (by rw [← hu, ← hv, huv]))

/-- An equal pair of ranks would identify the two vertices on the first rim. -/
theorem rank_ne_of_token_ne {e f : ℕ}
    (h : token F k (2*(k+e)) ≠ token F k (2*(k+f))) :
    rank F e ≠ rank F f := by
  intro heq
  apply h
  simp [token, label, heq]

/-- The two certified paths from different starts exclude equality of the two slot ranks. -/
theorem ne_sound {a b e f : ℕ} {ps qs : List ℕ}
    (T : TrialData F k r i j) (h : neB k r i j a b e f ps qs = true) :
    rank F e ≠ rank F f := by
  simp only [neB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hb, hab⟩, hp⟩, hq⟩, hs⟩, ht⟩ := h
  have hp' := path_sound dAdj T hp
  have hq' := path_sound dAdj T hq
  rw [T.start ⟨a, ha⟩] at hp'
  rw [T.start ⟨b, hb⟩] at hq'
  obtain ⟨hs₁, hs₂⟩ := T.mark hs
  obtain ⟨ht₁, ht₂⟩ := T.mark ht
  exact rank_ne_of_token_ne (T.distinct_marks (fun heq ↦ hab (congrArg Fin.val heq))
    hp' hq' hs₁ ht₁ hs₂ ht₂)

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
