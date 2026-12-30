module

public import GraphPuzzles.NineHalves.S3Statements
public import GraphPuzzles.NineHalves.S2CutBasic
public import GraphPuzzles.NineHalves.S2FiveMain
public import GraphPuzzles.NineHalves.S2NumMain
public import GraphPuzzles.NineHalves.S3ArithMain
public import GraphPuzzles.NineHalves.S3IneqMain
public import GraphPuzzles.NineHalves.S3LabMain
public import GraphPuzzles.NineHalves.S3ViolMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# A violating cut meets the lifted path in one edge

v1 Lemma 3.6 (`sg:path`). The lifted path begins in the violating set `U` and ends outside it. Its rim
edges belong to the matching, so they are not in the cut; hence every edge of the path in the cut
is the spoke of the only label split by `U`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Path

open LoopMultigraph SixFlow FiveFlowOddness

/-- A list whose first term has the property `p` and that contains a term without it has a first
place where the property is lost. -/
theorem exists_switch {α : Type*} (p : α → Prop) :
    ∀ (x : α) (l : List α), p x → (∃ y ∈ l, ¬ p y) →
      ∃ a v w b, x :: l = a ++ v :: w :: b ∧ (∀ z ∈ a, p z) ∧ p v ∧ ¬ p w
  | _, [], _, h => by simp at h
  | x, y :: l, hx, h => by
    by_cases hy : p y
    · have h1 : ∃ z ∈ l, ¬ p z := by
        obtain ⟨z, hz, hz'⟩ := h
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hy hz'
        · exact ⟨z, hz, hz'⟩
      obtain ⟨a, v, w, b, h2, h3, h4, h5⟩ := exists_switch p y l hy h1
      refine ⟨x :: a, v, w, b, by rw [h2]; rfl, ?_, h4, h5⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact h3 z hz
    · exact ⟨[], x, y, l, rfl, by simp, hx, hy⟩

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- The rim edge that joins two vertices, exactly one of which lies in `U`, is in the cut of
`U`. -/
theorem crosses_rimEdge {U : Finset (Frame.Vertex n)} {c : Bool} {a b : Fin n}
    (h : F.Adj c a b) (hU : ¬ ((c, a) ∈ U ↔ (c, b) ∈ U)) :
    Crosses F.graph U (.inl (F.rimEdge c a b)) := by
  have h0 : F.rimEdge c a b = (c, (F.rimEdge c a b).2) := rfl
  rw [h0, S2Cut.crosses_inl]
  rcases S3Lab.rimEdge_ends F h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1]
  · exact hU
  · exact fun h3 ↦ hU h3.symm

/-- If no edge of the matching of a label path is in the cut of `U`, then two consecutive vertices
of the lifted path that are separated by `U` are the two ends of the spoke of a split label. -/
theorem eq_of_separated {c : Bool} {l : List (Fin n)} (h : F.AltChain c l)
    {U : Finset (Frame.Vertex n)} (hM : ∀ e, Crosses F.graph U e → e ∉ F.pathMatching c l)
    {p q : List (Frame.Vertex n)} {v w : Frame.Vertex n}
    (h1 : Frame.liftedPath c l = p ++ v :: w :: q) (h2 : ¬ (v ∈ U ↔ w ∈ U)) :
    w = (!v.1, v.2) ∧ Frame.IsSplit U v.2 := by
  obtain ⟨d, a⟩ := v
  obtain ⟨d', b⟩ := w
  rcases S3Lab.liftedPath_consecutive F h h1 with ⟨h3, -⟩ | ⟨h3, h4, h5⟩
  · refine ⟨h3, ?_⟩
    rw [h3] at h2
    unfold Frame.IsSplit
    cases d
    · exact h2
    · exact fun h4 ↦ h2 h4.symm
  · simp only at h3 h4 h5
    subst h4
    exact absurd ((S3Lab.inl_mem_pathMatching F).2 h5) (hM _ (crosses_rimEdge F h3 h2))

omit [NeZero n] in
/-- A label of a label path that is neither the first nor the last label is internal. -/
theorem mem_internal {c : Bool} {l : List (Fin n)} (hl : 2 ≤ l.length) {a : Fin n} (ha : a ∈ l)
    (h1 : ∀ v, (Frame.liftedPath c l).head? = some v → v.2 ≠ a)
    (h2 : ∀ v, (Frame.liftedPath c l).getLast? = some v → v.2 ≠ a) : a ∈ l.tail.dropLast := by
  obtain ⟨x, m, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at hl)
  have hm : m ≠ [] := by rintro rfl; simp at hl
  obtain ⟨m', y, rfl⟩ : ∃ m' y, m = m' ++ [y] :=
    ⟨m.dropLast, m.getLast hm, (List.dropLast_append_getLast hm).symm⟩
  have h3 : x ≠ a := h1 _ (S3Lab.liftedPath_head? c x _)
  have h4 : y ≠ a := h2 _ (S3Lab.liftedPath_getLast? c (x :: m') y)
  have h5 : a = x ∨ a ∈ m' ∨ a = y := by simpa using ha
  rw [List.tail_cons, List.dropLast_concat]
  rcases h5 with h5 | h5 | h5
  · exact absurd h5.symm h3
  · exact h5
  · exact absurd h5.symm h4

/-- `sg:path` for the lifted path in its own direction. -/
theorem path_forward (hcyc : NoCyclicCutBelow F.graph 5)
    (hn : 7 ≤ n) {c : Bool} {l : List (Fin n)} {s : Frame.Vertex n → ℤ} (hl : F.IsLabelPath c l)
    (hs : IsAlternating F.graph (F.pathMatching c l) s)
    (h0 : ∀ v, (Frame.liftedPath c l).head? = some v → s v = -1)
    {U : Finset (Frame.Vertex n)} (hpos : 0 < ∑ v ∈ U, s v) (hU : Violates F.graph 9 5 s U) :
    ∃ (d : Bool) (a : Fin n) (p q : List (Frame.Vertex n)),
      Frame.liftedPath c l = p ++ (d, a) :: (!d, a) :: q ∧ a ∈ l.tail.dropLast ∧
      (∀ u, Frame.IsSplit U u ↔ u = a) ∧ s (d, a) = 1 ∧
      (∀ v ∈ p, v ∈ U) ∧ (d, a) ∈ U ∧ (!d, a) ∉ U ∧ ∀ v ∈ q, v ∉ U := by
  have hdeg := (S2Num.preGraphStatement n F).1
  have hIneq := S3Ineq.sgIneqStatement.{0, 0} S3Arith.sgArithStatement.{0, 0}
  obtain ⟨⟨h5, -⟩, hends, hcut, hinc, hcc⟩ :=
    S3Viol.sgViolatingStatement.{0, 0} hIneq _ _ F.graph hdeg hcyc _ s hs U hpos hU
  obtain ⟨-, -, -, d₀, t, ⟨hsplit, -⟩, -⟩ := S2Five.preFivecutStatement n F hcyc hn U hcc h5
  obtain ⟨x, y, hxy, hmiss, hx, hy⟩ := S3Lab.missed_pathMatching F (by omega) hl
  have hxm : x ∈ Frank.missed F.graph (F.pathMatching c l) := by rw [hmiss]; simp
  have hym : y ∈ Frank.missed F.graph (F.pathMatching c l) := by rw [hmiss]; simp
  -- the last vertex is positive
  have hsx := h0 x hx
  have hsy : s y = 1 := by
    obtain ⟨-, ⟨⟨p, q, hpq, hp, -⟩, -⟩, -⟩ := hIneq _ _ F.graph hdeg _ s hs
    have h1 : p ∈ ({x, y} : Finset (Frame.Vertex n)) := by rw [← hmiss, hpq]; simp
    rcases Finset.mem_insert.1 h1 with rfl | h1
    · rw [hp] at hsx; exact absurd hsx (by decide)
    · rwa [← Finset.mem_singleton.1 h1]
  have hxU : x ∈ U := (hends x hxm).1 hsx
  have hyU : y ∉ U := (hends y hym).2 hsy
  have hM : ∀ e, Crosses F.graph U e → e ∉ F.pathMatching c l := fun e he ↦ (hcut e he).1
  have hnd := S3Lab.liftedPath_nodup hl.2.1 c
  -- the first edge of the path in the cut
  obtain ⟨r, hr⟩ : ∃ r, Frame.liftedPath c l = x :: r := by
    cases hP : Frame.liftedPath c l with
    | nil => rw [hP] at hx; simp at hx
    | cons z r => rw [hP] at hx; exact ⟨r, by rw [Option.some.inj hx]⟩
  have hyr : y ∈ r := by
    have h1 := List.mem_of_getLast? hy
    rw [hr] at h1
    exact (List.mem_cons.1 h1).resolve_left hxy.symm
  obtain ⟨p, ⟨d, a⟩, w, q, h1, hp, hv, hw⟩ :=
    exists_switch (fun v ↦ v ∈ U) x r hxU ⟨y, hyr, hyU⟩
  rw [← hr] at h1
  obtain ⟨rfl, hsa⟩ := eq_of_separated F hl.2.2 hM h1 fun h ↦ hw (h.1 hv)
  change _ = p ++ (d, a) :: (!d, a) :: q at h1
  change (!d, a) ∉ U at hw
  have hsplit' : ∀ u, Frame.IsSplit U u ↔ u = a := fun u ↦ by
    rw [hsplit u, (hsplit a).1 hsa]
  have hcross : Crosses F.graph U (.inr a) := (S2Cut.crosses_inr_iff_isSplit F).2 hsa
  -- the ends of the path are not over the split label
  have hne : ∀ v ∈ Frank.missed F.graph (F.pathMatching c l), v.2 ≠ a := by
    rintro ⟨e, u⟩ hv' rfl
    cases e
    · exact hinc _ hv' _ hcross 0 rfl
    · exact hinc _ hv' _ hcross 1 rfl
  refine ⟨d, a, p, q, h1, ?_, hsplit', ?_, hp, hv, hw, ?_⟩
  · refine mem_internal (c := c) hl.1 (S3Lab.mem_liftedPath (c := c) (v := (d, a)) |>.1 ?_) ?_ ?_
    · rw [h1]; simp
    · intro v h2
      rw [hx] at h2
      exact Option.some.inj h2 ▸ hne x hxm
    · intro v h2
      rw [hy] at h2
      exact Option.some.inj h2 ▸ hne y hym
  · cases d
    · exact ((hcut _ hcross).2 0).1 hv
    · exact ((hcut _ hcross).2 1).1 hv
  · -- a second edge in the cut would be the same spoke
    intro z hz hzU
    obtain ⟨p', v', w', q', h2, -, hv', hw'⟩ :=
      exists_switch (fun v ↦ v ∉ U) (!d, a) q hw ⟨z, hz, not_not.2 hzU⟩
    have hw'' : w' ∈ U := not_not.1 hw'
    have h3 : Frame.liftedPath c l = (p ++ (d, a) :: p') ++ v' :: w' :: q' := by
      rw [h1, h2]; simp
    obtain ⟨h4, h5⟩ := eq_of_separated F hl.2.2 hM h3 fun h ↦ hv' (h.2 hw'')
    have h6 := (hsplit' _).1 h5
    have h7 : w' = (d, a) := by
      rw [h4, h6] at hw'' ⊢
      by_cases h8 : (!v'.1) = d
      · rw [h8]
      · have h9 : (!v'.1) = !d := by
          revert h8; cases v'.1 <;> cases d <;> decide
        rw [h9] at hw''
        exact absurd hw'' hw
    have h8 : (d, a) ∈ (!d, a) :: q := by rw [h2, ← h7]; simp
    rw [h1] at hnd
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 h8

/-- **v1 Lemma 3.6** (`sg:path`): a violating set with positive sum cuts the lifted path in the spoke
of one internal label. -/
theorem sgPathStatement : SgPathStatement := by
  intro n _ F hcyc hn c l s hl hs P hP h0 U hpos hU
  rcases hP with rfl | rfl
  · exact path_forward F hcyc hn hl hs h0 hpos hU
  · obtain ⟨c', hl', hm, hr⟩ := S3Lab.sgPathReverseStatement n F (by omega) c l hl
    rw [← hr] at h0 ⊢
    rw [← hm] at hs
    obtain ⟨d, a, p, q, h1, h2, h3⟩ := path_forward F hcyc hn hl' hs h0 hpos hU
    refine ⟨d, a, p, q, h1, ?_, h3⟩
    simpa [List.tail_reverse, List.dropLast_reverse, List.tail_dropLast] using h2

end S3Path
end NineHalves
end GraphPuzzles
