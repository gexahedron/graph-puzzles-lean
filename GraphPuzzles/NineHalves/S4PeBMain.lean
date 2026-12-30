module

public import GraphPuzzles.NineHalves.S4PeAMain
public import GraphPuzzles.NineHalves.S3PathMain
public import GraphPuzzles.NineHalves.S2GenMain

@[expose] public section

/-!
# v1 Lemma 4.5 (`ac:pentagon`), second part: `d_B(0, 1)` is odd

The labels `0`, `1`, `2` are `p`, `q`, `w`, as in `S4PeAMain.lean`.

* `six_le_cutCard`: an even cut around at least six vertices, with a cycle on the other shore, has
  at least six edges;
* `exists_shore`: for even `d_B(0, 1)`, the violating set of the admissible choice at `0`;
* `exists_shore_two`: the same for the label `2`, by the symmetry;
* `acPentagonStatement`: the two sets are uncrossed.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4PeB

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- A set `W` of at least six vertices whose cut is even and whose complement contains a cycle is
left by at least six edges. -/
theorem six_le_cutCard (hcyc : NoCyclicCutBelow F.graph 5) {W : Finset (Frame.Vertex n)}
    (h6 : 6 ≤ W.card) (heven : Even W.card) (hc : HasCycle F.graph Wᶜ) :
    6 ≤ cutCard F.graph W := by
  have hpar := ((S2Gen.preParityStatement _ _ F.graph (S2Num.degree_graph F)).2 W).1.1 heven
  by_cases h : HasCycle F.graph W
  · have h5 := hcyc W ⟨h, hc⟩
    obtain ⟨k, hk⟩ := hpar
    omega
  · have h8 := Forest.forestStatement _ _ F.graph (S2Num.degree_graph F) W
      (Finset.card_pos.1 (by omega)) h
    omega

/-- The properties of the violating set `X` of the admissible choice `(u, 0, 1)` that the proof of
v1 Lemma 4.5 uses. -/
structure IsShore (X : Finset (Frame.Vertex n)) (p q w : Fin n) : Prop where
  cyclic : IsCyclicCut F.graph X
  five : cutCard F.graph X = 5
  split : ∀ a, Frame.IsSplit X a ↔ a = p
  bot : (true, p) ∉ X
  one : Frame.IsFull X q
  two : Frame.IsFull Xᶜ w
  left : Frame.IsFull Xᶜ (F.pred true p)
  right : Frame.IsFull Xᶜ (F.succ true w)
  next : (true, F.succ true q) ∈ X
  prev : (true, F.pred true q) ∈ X

/-- For even `d_B(0, 1)` the admissible choice at `0` gives a set with these properties. -/
theorem exists_shore (hF : F.IsCounter) {p q w : Fin n} (hq : F.succ false p = q)
    (hw : F.succ false q = w) (hB : F.succ true p = w) (hr : Even (F.dist true p q)) :
    ∃ X, IsShore F X p q w := by
  have h7 := hF.seven
  have hn : 3 ≤ n := by omega
  obtain ⟨hc, ha⟩ := S4PeA.isAdmissible_of_even F S3Path.sgPathStatement hF hq hw hB hr
  obtain ⟨⟨X, hpos, hviol⟩, hall⟩ := S4PeA.acBlocked S3Path.sgPathStatement n F hF _ _ _ hc ha
  obtain ⟨⟨hcy, h5, hsp⟩, ⟨-, -, -, hbot, -, -⟩, ⟨hone, -, htwo, hleft⟩, -⟩ := hall X hpos hviol
  rw [hq] at hone
  rw [hB] at htwo
  obtain ⟨-, hne, ⟨hvp, -, -⟩, -⟩ := S4PeA.pentagon_ne F hF.cyc hq hw hB
  -- `B_1` is exposed, so it is incident with no edge of the cut
  have hsig := S4Sig.acSigningStatement n F hF.cyc hF.odd _ _ _ hc
  have hexp := (S4PeA.sgViolating _ _ F.graph (S2Num.degree_graph F) hF.cyc _ _ (hsig.1.2 ha) X
    hpos hviol).2.2.2.1 (true, q) (by rw [(hsig.2 ha).1]; simp)
  have hnext : (true, F.succ true q) ∈ X := by
    by_contra h
    exact hexp (.inl (true, q)) (.inl ⟨hone.2, h⟩) 0 rfl
  have hprev : (true, F.pred true q) ∈ X := by
    by_contra h
    have he : F.graph.endAt (.inl (true, F.pred true q)) 1 = (true, q) :=
      congrArg (Prod.mk true) (S2Dist.succ_pred F true q)
    exact hexp (.inl (true, F.pred true q)) (.inr ⟨h, he ▸ hone.2⟩) 1 he
  -- `B_2` is positive and outside, so `B_v` is outside
  have hs : F.choiceSigning (F.pred true p) p q (true, w) = 1 := by
    have h1 : F.dist true p w = 1 := by rw [← hB, S2Dist.dist_self_succ F true (by omega)]
    rw [S4Sig.choiceSigning_true, Frame.pathSign, S4Par.pathDist_pred F hn, h1]
    decide
  have hw' : (true, w) ∉ X := Finset.mem_compl.1 htwo.2
  have hv : (true, F.succ true w) ∉ X := by
    intro h
    have h2 := (S4PeA.sign_of_crosses F hF hc ha hpos hviol (e := .inl (true, w))
      (.inr ⟨hw', h⟩) 0).2 hw'
    have h3 : F.choiceSigning (F.pred true p) p q (true, w) = -1 := h2
    omega
  have hv' : (false, F.succ true w) ∉ X := by
    have h := mt (hsp (F.succ true w)).1 hvp
    unfold Frame.IsSplit at h
    tauto
  exact ⟨X, hcy, h5, hsp, hbot, hone, htwo, hleft,
    ⟨Finset.mem_compl.2 hv', Finset.mem_compl.2 hv⟩, hnext, hprev⟩

/-- The same for the admissible choice `(v, 2, 1)`, by the symmetry: `0` and `2`, `u` and `v`
are exchanged. -/
theorem exists_shore_two (hF : F.IsCounter) {p q w : Fin n} (hq : F.succ false p = q)
    (hw : F.succ false q = w) (hB : F.succ true p = w) (hr : Even (F.dist true p q)) :
    ∃ Y, (IsCyclicCut F.graph Y ∧ cutCard F.graph Y = 5) ∧ (∀ a, Frame.IsSplit Y a ↔ a = w) ∧
      (true, w) ∉ Y ∧ Frame.IsFull Y q ∧ Frame.IsFull Yᶜ p ∧
      Frame.IsFull Yᶜ (F.succ true w) ∧ Frame.IsFull Yᶜ (F.pred true p) ∧
      (true, F.pred true q) ∈ Y ∧ (true, F.succ true q) ∈ Y := by
  have h7 := hF.seven
  obtain ⟨s1, s2, s3, -, s5⟩ := S4PeA.acPentagonSymStatement n F hF.odd (by omega) p q w hq hw hB
  obtain ⟨Y, h1, h2, h3, h4, h5, h6, hl, hr', hn, hp⟩ := exists_shore _
    ((S4PeA.isCounter_reverseBoth F).2 hF) s1 s2 s3 (by rwa [Nat.even_iff, s5, ← Nat.even_iff])
  rw [S2Sym.isCyclicCut_reverse, S2Sym.isCyclicCut_reverse] at h1
  rw [S2Sym.cutCard_reverse, S2Sym.cutCard_reverse] at h2
  rw [S4PeA.reverseBoth_pred] at hl hp
  rw [S4PeA.reverseBoth_succ] at hr' hn
  exact ⟨Y, ⟨h1, h2⟩, h3, h4, h5, h6, hl, hr', hn, hp⟩

/-- `d_B(0, 1)` is not even. -/
theorem not_even_dist (hF : F.IsCounter) {p q w : Fin n} (hq : F.succ false p = q)
    (hw : F.succ false q = w) (hB : F.succ true p = w) : ¬ Even (F.dist true p q) := by
  intro hr
  have h7 := hF.seven
  obtain ⟨X, hX⟩ := exists_shore F hF hq hw hB hr
  obtain ⟨Y, ⟨hYc, hY5⟩, hYs, hYw, hYq, hYp, hYv, hYu, hYm, hYk⟩ :=
    exists_shore_two F hF hq hw hB hr
  obtain ⟨⟨-, -, hpw⟩, ⟨hup, -, huw⟩, ⟨hvp, -, hvw⟩, huv⟩ :=
    S4PeA.pentagon_ne F hF.cyc hq hw hB
  -- `X ∩ Y` consists of the vertices over the labels that are full in both sets
  have hsplit : ∀ c a, (c, a) ∈ X → (c, a) ∈ Y → Frame.IsFull X a ∧ Frame.IsFull Y a := by
    intro c a hx hy
    have ha : a ≠ p := by
      rintro rfl
      cases c
      · exact Finset.mem_compl.1 hYp.1 hy
      · exact Finset.mem_compl.1 hYp.2 hy
    have hb : a ≠ w := by
      rintro rfl
      cases c
      · exact Finset.mem_compl.1 hX.two.1 hx
      · exact Finset.mem_compl.1 hX.two.2 hx
    have h1 := mt (hX.split a).1 ha
    have h2 := mt (hYs a).1 hb
    unfold Frame.IsSplit at h1 h2
    unfold Frame.IsFull
    cases c <;> tauto
  have hlift : X ∩ Y = Frame.lift (Frame.fullLabels X ∩ Frame.fullLabels Y) := by
    ext ⟨c, a⟩
    simp only [Finset.mem_inter, S2Cut.mem_lift, S2Cut.mem_fullLabels]
    refine ⟨fun h ↦ hsplit c a h.1 h.2, fun h ↦ ?_⟩
    cases c
    · exact ⟨h.1.1, h.2.1⟩
    · exact ⟨h.1.2, h.2.2⟩
  have hcard : (X ∩ Y).card = 2 * (Frame.fullLabels X ∩ Frame.fullLabels Y).card := by
    rw [hlift, S2Five.card_lift]
  -- the labels `1` and its two neighbours on `B` are among them
  have h3 : 3 ≤ (Frame.fullLabels X ∩ Frame.fullLabels Y).card := by
    have hsub : ({q, F.succ true q, F.pred true q} : Finset (Fin n)) ⊆
        Frame.fullLabels X ∩ Frame.fullLabels Y := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [Finset.mem_inter, S2Cut.mem_fullLabels]
      rcases ha with rfl | rfl | rfl
      · exact ⟨hX.one, hYq⟩
      · exact hsplit true _ hX.next hYk
      · exact hsplit true _ hX.prev hYm
    have h := Finset.card_le_card hsub
    rwa [Finset.card_eq_three.2 ⟨_, _, _, (S2Dist.succ_ne F true (by omega) q).symm,
      (S2Dist.pred_ne F true (by omega) q).symm, S2Dist.succ_ne_pred F true (by omega) q,
      rfl⟩] at h
  -- six vertices outside `X ∪ Y`
  have h6 : 6 ≤ (X ∪ Y)ᶜ.card := by
    have hsub : Frame.lift {F.pred true p, F.succ true w} ∪ {(true, p), (true, w)} ⊆
        (X ∪ Y)ᶜ := by
      have hu := hX.left
      have hv := hX.right
      have hw2 := hX.two.2
      have hp2 := hYp.2
      have hp1 := hX.bot
      unfold Frame.IsFull at hu hv hYu hYv
      simp only [Finset.mem_compl] at hu hv hYu hYv hw2 hp2
      rintro ⟨c, a⟩ ha
      simp only [Finset.mem_union, S2Cut.mem_lift, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at ha
      simp only [Finset.mem_compl, Finset.mem_union, not_or]
      rcases ha with (rfl | rfl) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases c
        · exact ⟨hu.1, hYu.1⟩
        · exact ⟨hu.2, hYu.2⟩
      · cases c
        · exact ⟨hv.1, hYv.1⟩
        · exact ⟨hv.2, hYv.2⟩
      · exact ⟨hp1, hp2⟩
      · exact ⟨hw2, hYw⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint, S2Five.card_lift, Finset.card_pair huv,
      Finset.card_pair (by simpa using hpw)] at h
    · exact h
    · rw [Finset.disjoint_left]
      rintro ⟨c, a⟩ h1 h2
      simp only [S2Cut.mem_lift, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hup h2
      · exact huw h2
      · exact hvp h2
      · exact hvw h2
  -- both sets have an even number of vertices
  have hpar := (S2Gen.preParityStatement _ _ F.graph (S2Num.degree_graph F))
  have hXodd : ¬ Even X.card := fun h ↦ by
    have := (hpar.2 X).1.1 h
    rw [hX.five] at this
    exact absurd this (by decide)
  have hYodd : ¬ Even Y.card := fun h ↦ by
    have := (hpar.2 Y).1.1 h
    rw [hY5] at this
    exact absurd this (by decide)
  have heven : Even (X ∪ Y)ᶜ.card := by
    have h1 := Finset.card_union_add_card_inter X Y
    have h2 := Finset.card_add_card_compl (X ∪ Y)
    have h3 := hpar.1
    rw [Nat.even_iff] at *
    omega
  -- uncrossing
  have a1 := six_le_cutCard F hF.cyc (W := X ∩ Y) (by omega) ⟨_, by rw [hcard, two_mul]⟩
    (Shore.HasCycle.mono hX.cyclic.2 (Finset.compl_subset_compl.2 Finset.inter_subset_left))
  have a2 := six_le_cutCard F hF.cyc h6 heven
    (by rw [compl_compl]; exact Shore.HasCycle.mono hX.cyclic.1 Finset.subset_union_left)
  rw [Shore.cutCard_compl] at a2
  have a3 := S2Gen.cutCard_inter_union F.graph X Y
  have a4 := hX.five
  omega

/-- **v1 Lemma 4.5** (`ac:pentagon`). -/
theorem acPentagonStatement : AcPentagonStatement := by
  intro n _ F hF p hB
  have h := Nat.not_even_iff_odd.1 (not_even_dist F hF rfl rfl hB)
  exact ⟨h, S4PeA.not_isActive_of_odd F S3Path.sgPathStatement hF rfl rfl hB h⟩

end S4PeB
end NineHalves
end GraphPuzzles
