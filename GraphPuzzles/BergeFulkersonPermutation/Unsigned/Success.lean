module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.SuccessCore
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Path
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Terminal

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n k r i j : ℕ} {F : Frame n} {R : List (ℕ × ℕ)}

namespace Win

variable (T : TrialData F k r i j)
  (hr : ∀ e ∈ R, rank F e.1 < rank F e.2)

include T

theorem zero_sound {mates : List ℕ} {paths : List (List ℕ)}
    (h : zeroB k r i j mates paths = true) : False := by
  have hn := (Nat.sub_le j i).trans_lt (T.jk.trans_le T.kn)
  apply (T.hyp.shift i).not_succeeds T.len hn
  apply genZero n (F.shift i) (j-i) T.hyp.1 T.len hn
  intro a
  simp only [zeroB, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    bne_iff_ne] at h
  obtain ⟨hne, hp⟩ := h a
  refine ⟨_, hne, ?_⟩
  have e := path_sound dAdj T hp
  simpa only [T.start, show (F.shift i).π = F.π by rfl] using e

include hr

theorem two_sound {a b c d : Fin 4} {ma mb : ℕ} {pa pb pcd o : List ℕ}
    (h : twoB k r i j R a b c d ma mb pa pb pcd o = true) : False := by
  simp only [twoB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, hcd⟩, ha⟩, hb⟩, hma⟩, hmb⟩, ho⟩ := h
  have hn := (Nat.sub_le j i).trans_lt (T.jk.trans_le T.kn)
  apply (T.hyp.shift i).not_succeeds T.len hn
  refine genTwo n (F.shift i) (j-i) T.hyp.1 T.len hn a b c d (distinct_sound hd) ?_
    (token F k ma) (token F k mb) ?_ ?_ (T.mark hma).1 (T.mark hmb).1
    (T.mark hma).2 (T.mark hmb).2 ?_
  · have e := path_sound dAdj T hcd
    simpa only [T.start, show (F.shift i).π = F.π by rfl] using e
  · have e := path_sound dAdj T ha
    simpa only [T.start, show (F.shift i).π = F.π by rfl] using e
  · have e := path_sound dAdj T hb
    simpa only [T.start, show (F.shift i).π = F.π by rfl] using e
  · have e := alternating_sound (pos := fun t => (F.shift i).hpos (j-i) (token F k t))
      (lt := beforeB k r i j R) (fun h => T.before hr h) ho
    simpa only [T.start] using e

theorem four_sound {marks : List ℕ} {paths : List (List ℕ)} {o : List ℕ}
    (h : fourB k r i j R marks paths o = true) : False := by
  simp only [fourB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const] at h
  obtain ⟨⟨hm, ho⟩, hw⟩ := h
  have hn := (Nat.sub_le j i).trans_lt (T.jk.trans_le T.kn)
  apply (T.hyp.shift i).not_succeeds T.len hn
  refine genFour n (F.shift i) (j-i) T.hyp.1 T.len hn
    (fun a => token F k (marks.getD a.val 0)) ?_ (fun a => (T.mark (hm a).2).1)
    (fun a => (T.mark (hm a).2).2) (order o) ?_ hw
  · intro a
    have e := path_sound dAdj T (hm a).1
    simpa only [T.start, show (F.shift i).π = F.π by rfl] using e
  · intro a
    have e := T.before hr (ho a)
    rwa [markTok_eq T, markTok_eq T] at e

end Win

/-- An accepted choice of paths and marks gives a successful pair, in contradiction
to the hypothesis that all short pairs fail. -/
theorem win_sound {c : Win} (T : TrialData F k r i j)
    (hr : ∀ e ∈ R, rank F e.1 < rank F e.2)
    (h : winB k r i j R c = true) : False := by
  cases c <;> simp only [winB] at h
  · exact Win.zero_sound T h
  · exact Win.two_sound T hr h
  · exact Win.four_sound T hr h

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
