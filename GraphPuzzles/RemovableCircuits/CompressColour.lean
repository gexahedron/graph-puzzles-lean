module

public import GraphPuzzles.RemovableCircuits.CompressCore

@[expose] public section

/-!
# Compression of segments: the residual graph

The colouring of the compressed pair induced by a colouring of `M`, and the proof that the
expansion of a success leaves a connected bridgeless graph.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Compress

open MarkedPair

namespace Setup

variable {S S' : Type} {M : MarkedPair S} {M' : MarkedPair S'} {N n : ℕ} (A : Setup M M' N n)

/-- The site `v`. -/
def v : S := A.P.site 0

/-- The site `w`. -/
def w : S := A.P.site A.pw

theorem posPv : A.P.pos A.v = 0 := A.P.pos_site 0 (Nat.zero_le _)
theorem posQv : A.Q.pos A.v = 0 := by rw [v, ← A.v_eq]; exact A.Q.pos_site 0 (Nat.zero_le _)
theorem posPw : A.P.pos A.w = A.pw := A.P.pos_site _ A.TP.pw_le
theorem posQw : A.Q.pos A.w = A.qw := by rw [w, ← A.w_eq]; exact A.Q.pos_site _ A.TQ.pw_le
theorem pw_pos : 0 < A.pw := by have := A.TP.lt (A.P'.site 0); omega
theorem qw_pos : 0 < A.qw := by have := A.TQ.lt (A.Q'.site 0); omega

theorem ret_pos (k : S') (h : k ≠ M'.root) : (0 < A.P.pos (A.φ k) ∧ A.P.pos (A.φ k) < A.pw) ∧
    0 < A.Q.pos (A.φ k) ∧ A.Q.pos (A.φ k) < A.qw :=
  ⟨⟨A.TP.pos_pos ((A.posP' k).2 h), A.TP.lt k⟩, A.TQ.pos_pos ((A.posQ' k).2 h), A.TQ.lt k⟩

open Classical in
/-- The induced colouring of the compressed pair: the first slot of the new root has the colour
of the slot leaving `v`, the last one that of the slot entering `w`. -/
noncomputable def col (c : S × Bool → Bool) (y : S' × Bool) : Bool :=
  if y.1 = M'.root then
    (if y.2 = A.P'.inn M'.root then c (A.w, A.P.inn A.w) else c (A.v, !A.P.inn A.v))
  else c (Track.emb A.φ A.ε y)

theorem col_ne (c : S × Bool → Bool) (y : S' × Bool) (h : y.1 ≠ M'.root) :
    A.col c y = c (Track.emb A.φ A.ε y) := by simp [col, h]

theorem col_in (c : S × Bool → Bool) :
    A.col c (M'.root, A.P'.inn M'.root) = c (A.w, A.P.inn A.w) := by simp [col]

theorem col_out (c : S × Bool → Bool) :
    A.col c (M'.root, !A.P'.inn M'.root) = c (A.v, !A.P.inn A.v) := by simp [col]

theorem col_heavy (c : S × Bool → Bool) (k : S') (h : k ≠ M'.root)
    (hb : A.col c (k, true) ≠ A.col c (k, false)) :
    c (A.φ k, true) ≠ c (A.φ k, false) := by
  rw [A.col_ne c _ h, A.col_ne c _ h] at hb
  simp only [Track.emb] at hb
  cases hε : A.ε k <;> rw [hε] at hb
  · simpa using hb
  · simpa using hb.symm

/-- The induced colouring has at most one bichromatic edge. -/
theorem col_atMostOne (D' : M'.Links) (c : S × Bool → Bool) (hc : AtMostOne (A.expand D') c)
    (hroot : A.col c (M'.root, true) ≠ A.col c (M'.root, false) →
      ∃ s, c (s, true) ≠ c (s, false) ∧ ∀ k, k ≠ M'.root → A.φ k ≠ s)
    (hP : ∀ x, 0 < A.P.pos x → A.P.pos x < A.pw → (∀ l, A.φ l ≠ x) → c (x, true) = c (x, false))
    (hQ : ∀ x, 0 < A.Q.pos x → A.Q.pos x < A.qw → (∀ l, A.φ l ≠ x) → c (x, true) = c (x, false))
    (hv : c (A.v, !A.Q.inn A.v) = c (A.v, !A.P.inn A.v))
    (hw : c (A.w, A.Q.inn A.w) = c (A.w, A.P.inn A.w)) :
    AtMostOne D' (A.col c) := by
  have pwN := A.TP.pw_le
  have qwN := A.TQ.pw_le
  -- bichromatic heavy edges
  have H : ∀ k, A.col c (k, true) ≠ A.col c (k, false) → ∃ s, c (s, true) ≠ c (s, false) ∧
      ((k = M'.root ∧ ∀ l, l ≠ M'.root → A.φ l ≠ s) ∨ (k ≠ M'.root ∧ s = A.φ k)) := by
    intro k hk
    by_cases h : k = M'.root
    · subst h
      obtain ⟨s, h1, h2⟩ := hroot hk
      exact ⟨s, h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨_, A.col_heavy c k h hk, Or.inr ⟨h, rfl⟩⟩
  -- bichromatic links
  have LP : ∀ y, D'.inP y = false → A.col c (M'.p y) ≠ A.col c y → ∃ i, i < A.pw ∧
      (A.expand D').inP (A.P.site i, !A.P.inn (A.P.site i)) = false ∧
      c (M.p (A.P.site i, !A.P.inn (A.P.site i))) ≠ c (A.P.site i, !A.P.inn (A.P.site i)) ∧
      (y = (Track.fl A.P A.P' A.φ i, !A.P'.inn (Track.fl A.P A.P' A.φ i)) ∨
        M'.p y = (Track.fl A.P A.P' A.φ i, !A.P'.inn (Track.fl A.P A.P' A.φ i))) := by
    intro y hd hb
    obtain ⟨k, hk⟩ := A.P'.slot_or y
    have hk' : D'.inP (k, !A.P'.inn k) = false ∧
        A.col c (M'.p (k, !A.P'.inn k)) ≠ A.col c (k, !A.P'.inn k) := by
      rcases hk with hk | hk
      · rw [← hk]; exact ⟨hd, hb⟩
      · rw [← hk, D'.symP, A.P'.invol]; exact ⟨hd, hb.symm⟩
    obtain ⟨i, h1, h2, h3, h4⟩ := A.TP.path_colour D'.inP c (A.col c)
      (fun y hy ↦ A.col_ne c y ((A.posP' _).1 hy)) (by rw [A.rootP]; exact A.col_out c)
      (by rw [A.rootP]; exact A.col_in c) hP k hk'.1 hk'.2
    exact ⟨i, h1, h3, h4, by rw [h2]; exact hk⟩
  have LQ : ∀ y, D'.inQ y = false → A.col c (M'.q y) ≠ A.col c y → ∃ i, i < A.qw ∧
      (A.expand D').inQ (A.Q.site i, !A.Q.inn (A.Q.site i)) = false ∧
      c (M.q (A.Q.site i, !A.Q.inn (A.Q.site i))) ≠ c (A.Q.site i, !A.Q.inn (A.Q.site i)) ∧
      (y = (Track.fl A.Q A.Q' A.φ i, !A.Q'.inn (Track.fl A.Q A.Q' A.φ i)) ∨
        M'.q y = (Track.fl A.Q A.Q' A.φ i, !A.Q'.inn (Track.fl A.Q A.Q' A.φ i))) := by
    intro y hd hb
    obtain ⟨k, hk⟩ := A.Q'.slot_or y
    have hk' : D'.inQ (k, !A.Q'.inn k) = false ∧
        A.col c (M'.q (k, !A.Q'.inn k)) ≠ A.col c (k, !A.Q'.inn k) := by
      rcases hk with hk | hk
      · rw [← hk]; exact ⟨hd, hb⟩
      · rw [← hk, D'.symQ, A.Q'.invol]; exact ⟨hd, hb.symm⟩
    obtain ⟨i, h1, h2, h3, h4⟩ := A.TQ.path_colour D'.inQ c (A.col c)
      (fun y hy ↦ A.col_ne c y ((A.posQ' _).1 hy))
      (by rw [A.rootQ, A.v_eq, ← A.common, A.col_out]; exact hv.symm)
      (by rw [A.rootQ, A.w_eq, ← A.common, A.col_in]; exact hw.symm) hQ k hk'.1 hk'.2
    exact ⟨i, h1, h3, h4, by rw [h2]; exact hk⟩
  constructor
  · intro s t hs ht
    obtain ⟨a, ha, ha'⟩ := H s hs
    obtain ⟨b, hb, hb'⟩ := H t ht
    have hab := hc.hh a b ha hb
    subst hab
    rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h3]
    · exact absurd h4.symm (h2 t h3)
    · exact absurd h2.symm (h4 s h1)
    · exact A.TP.inj (h4.symm.trans h2)
  · intro x y hx hx' hy hy'
    obtain ⟨i, hi, i1, i2, i3⟩ := LP x hx hx'
    obtain ⟨j, hj, j1, j2, j3⟩ := LP y hy hy'
    have e := A.P.out_unique (hc.pp _ _ i1 i2 j1 j2)
    have e' : j = i := by rw [← A.P.pos_site j (by omega), e, A.P.pos_site i (by omega)]
    subst e'
    rcases i3 with i3 | i3 <;> rcases j3 with j3 | j3
    · exact Or.inl (j3.trans i3.symm)
    · exact Or.inr (by rw [i3, ← j3, A.P'.invol])
    · exact Or.inr (j3.trans i3.symm)
    · exact Or.inl (by rw [← A.P'.invol y, j3, ← i3, A.P'.invol])
  · intro x y hx hx' hy hy'
    obtain ⟨i, hi, i1, i2, i3⟩ := LQ x hx hx'
    obtain ⟨j, hj, j1, j2, j3⟩ := LQ y hy hy'
    have e := A.Q.out_unique (hc.qq _ _ i1 i2 j1 j2)
    have e' : j = i := by rw [← A.Q.pos_site j (by omega), e, A.Q.pos_site i (by omega)]
    subst e'
    rcases i3 with i3 | i3 <;> rcases j3 with j3 | j3
    · exact Or.inl (j3.trans i3.symm)
    · exact Or.inr (by rw [i3, ← j3, A.Q'.invol])
    · exact Or.inr (j3.trans i3.symm)
    · exact Or.inl (by rw [← A.Q'.invol y, j3, ← i3, A.Q'.invol])
  · intro s x hs hx
    by_contra hx'
    obtain ⟨a, ha, -⟩ := H s hs
    obtain ⟨i, hi, i1, i2, -⟩ := LP x hx hx'
    exact i2 (hc.hp a _ ha i1)
  · intro s x hs hx
    by_contra hx'
    obtain ⟨a, ha, -⟩ := H s hs
    obtain ⟨i, hi, i1, i2, -⟩ := LQ x hx hx'
    exact i2 (hc.hq a _ ha i1)
  · intro x y hx hx' hy
    by_contra hy'
    obtain ⟨i, hi, i1, i2, -⟩ := LP x hx hx'
    obtain ⟨j, hj, j1, j2, -⟩ := LQ y hy hy'
    exact j2 (hc.pq _ _ i1 i2 j1)

theorem col_root_ne (c : S × Bool → Bool)
    (h : A.col c (M'.root, true) ≠ A.col c (M'.root, false)) :
    c (A.w, A.P.inn A.w) ≠ c (A.v, !A.P.inn A.v) := by
  rw [← A.col_in c, ← A.col_out c]
  cases hb : A.P'.inn M'.root
  · simpa using h.symm
  · simpa using h

/-- The closed walk `R` has one colour, or the bichromatic edge is a heavy edge visited by both
complementary segments. -/
theorem walk (D' : M'.Links) (hr : ∀ b, D'.used (M'.root, b) = false) (c : S × Bool → Bool)
    (hc : AtMostOne (A.expand D') c) :
    (∃ r, (∀ s, A.pw < A.P.pos s ∨ A.qw < A.Q.pos s → ∀ b, c (s, b) = r) ∧
      c (A.v, A.P.inn A.v) = r ∧ c (A.v, A.Q.inn A.v) = r ∧
      c (A.w, !A.P.inn A.w) = r ∧ c (A.w, !A.Q.inn A.w) = r) ∨
    ∃ s, c (s, true) ≠ c (s, false) ∧ A.pw < A.P.pos s ∧ A.qw < A.Q.pos s := by
  have pwN := A.TP.pw_le
  have qwN := A.TQ.pw_le
  have oP : ∀ i, A.pw ≤ i → i ≤ N →
      (A.expand D').inP (A.P.site i, !A.P.inn (A.P.site i)) = false := fun i h1 h2 ↦
    A.inP_out D' hr _ (Or.inr (by rwa [A.P.pos_site i h2])) _
  have oQ : ∀ i, A.qw ≤ i → i ≤ N →
      (A.expand D').inQ (A.Q.site i, !A.Q.inn (A.Q.site i)) = false := fun i h1 h2 ↦
    A.inQ_out D' hr _ (Or.inr (by rwa [A.Q.pos_site i h2])) _
  by_cases hs : ∃ s, c (s, true) ≠ c (s, false) ∧ A.pw < A.P.pos s ∧ A.qw < A.Q.pos s
  · exact Or.inr hs
  left
  have nP := A.P.comp_none c A.pw pwN
  have nQ := A.Q.comp_none c A.qw qwN
  have cP := A.P.comp_of_eq c A.pw pwN
  have cQ := A.Q.comp_of_eq c A.qw qwN
  rw [A.v_eq, A.w_eq] at nQ cQ
  change _ → _ → c (A.v, A.P.inn A.v) = c (A.w, !A.P.inn A.w) ∧ _ at nP
  change _ → _ → c (A.v, A.Q.inn A.v) = c (A.w, !A.Q.inn A.w) ∧ _ at nQ
  change c (A.v, A.P.inn A.v) = c (A.w, !A.P.inn A.w) → _ at cP
  change c (A.v, A.Q.inn A.v) = c (A.w, !A.Q.inn A.w) → _ at cQ
  have vP := A.posPv
  have vQ := A.posQv
  have wP := A.posPw
  have wQ := A.posQw
  have same : ∀ s, c (s, true) = c (s, false) → ∀ b b', c (s, b) = c (s, b') := by
    intro s h b b'
    cases b <;> cases b' <;> simp [h]
  -- the two ends of each complementary segment have the same colour
  have eqP : c (A.v, A.P.inn A.v) = c (A.w, !A.P.inn A.w) := by
    by_cases h1 : ∃ s, A.pw < A.P.pos s ∧ c (s, true) ≠ c (s, false)
    · obtain ⟨s, h1, h2⟩ := h1
      have h3 := (nQ (fun t ht ↦ by
          by_contra hb
          have := hc.hh s t h2 hb
          subst this
          exact hs ⟨t, hb, h1, ht⟩) (fun j h3 h4 ↦ hc.hq s _ h2 (oQ j h3 h4))).1
      have gv : c (A.v, true) = c (A.v, false) := by
        by_contra hb
        have := hc.hh s _ h2 hb
        rw [this] at vP; omega
      have gw : c (A.w, true) = c (A.w, false) := by
        by_contra hb
        have := hc.hh s _ h2 hb
        rw [this] at wP; omega
      rw [same _ gv _ (A.Q.inn A.v), h3, same _ gw]
    push Not at h1
    by_cases h2 : ∃ i, A.pw ≤ i ∧ i ≤ N ∧ c (M.p (A.P.site i, !A.P.inn (A.P.site i))) ≠
        c (A.P.site i, !A.P.inn (A.P.site i))
    · obtain ⟨i, i1, i2, i3⟩ := h2
      have gh : ∀ t, c (t, true) = c (t, false) := fun t ↦ by
        by_contra hb
        exact i3 (hc.hp t _ hb (oP i i1 i2))
      have h3 := (nQ (fun t _ ↦ gh t) (fun j h3 h4 ↦ hc.pq _ _ (oP i i1 i2) i3 (oQ j h3 h4))).1
      rw [same _ (gh _) _ (A.Q.inn A.v), h3, same _ (gh _)]
    push Not at h2
    exact (nP h1 h2).1
  have eqQ : c (A.v, A.Q.inn A.v) = c (A.w, !A.Q.inn A.w) := by
    by_cases h1 : ∃ s, A.qw < A.Q.pos s ∧ c (s, true) ≠ c (s, false)
    · obtain ⟨s, h1, h2⟩ := h1
      have gv : c (A.v, true) = c (A.v, false) := by
        by_contra hb
        have := hc.hh s _ h2 hb
        rw [this] at vQ; omega
      have gw : c (A.w, true) = c (A.w, false) := by
        by_contra hb
        have := hc.hh s _ h2 hb
        rw [this] at wQ; omega
      rw [same _ gv _ (A.P.inn A.v), eqP, same _ gw]
    push Not at h1
    by_cases h2 : ∃ i, A.qw ≤ i ∧ i ≤ N ∧ c (M.q (A.Q.site i, !A.Q.inn (A.Q.site i))) ≠
        c (A.Q.site i, !A.Q.inn (A.Q.site i))
    · obtain ⟨i, i1, i2, i3⟩ := h2
      have gh : ∀ t, c (t, true) = c (t, false) := fun t ↦ by
        by_contra hb
        exact i3 (hc.hq t _ hb (oQ i i1 i2))
      rw [same _ (gh _) _ (A.P.inn A.v), eqP, same _ (gh _)]
    push Not at h2
    exact (nQ h1 h2).1
  have aP := cP eqP hc.hh (fun i j hi hj hi' hj' h1 h2 ↦ by
      have := A.P.out_unique (hc.pp _ _ (oP i h1 hi) hi' (oP j h2 hj) hj')
      rw [← A.P.pos_site j hj, this, A.P.pos_site i hi])
    (fun s i hi h1 hb ↦ hc.hp s _ hb (oP i h1 hi))
  have aQ := cQ eqQ hc.hh (fun i j hi hj hi' hj' h1 h2 ↦ by
      have := A.Q.out_unique (hc.qq _ _ (oQ i h1 hi) hi' (oQ j h2 hj) hj')
      rw [← A.Q.pos_site j hj, this, A.Q.pos_site i hi])
    (fun s i hi h1 hb ↦ hc.hq s _ hb (oQ i h1 hi))
  -- the two segments have the same colour, since `v` or `w` is monochromatic
  have ePQ : c (A.w, !A.Q.inn A.w) = c (A.w, !A.P.inn A.w) := by
    by_cases gv : c (A.v, true) = c (A.v, false)
    · rw [← eqP, ← eqQ]; exact same _ gv _ _
    · refine same _ ?_ _ _
      by_contra hb
      have := hc.hh _ _ gv hb
      have h0 := A.pw_pos
      rw [this] at wP; omega
  refine ⟨c (A.w, !A.P.inn A.w), ?_, eqP, eqQ.trans ePQ, rfl, ePQ⟩
  rintro s (h | h) b
  · exact aP s h b
  · exact (aQ s h b).trans ePQ

theorem expand_residual (D' : M'.Links) (hr : ∀ b, D'.used (M'.root, b) = false)
    (hD : D'.Residual2EC) : (A.expand D').Residual2EC := by
  refine residual_of _ A.P.invol A.Q.invol fun c hc ↦ ?_
  have pwN := A.TP.pw_le
  have qwN := A.TQ.pw_le
  have vP := A.posPv
  have vQ := A.posQv
  have wP := A.posPw
  have wQ := A.posQw
  have p0 := A.pw_pos
  have q0 := A.qw_pos
  have same : ∀ s, c (s, true) = c (s, false) → ∀ b b', c (s, b) = c (s, b') := by
    intro s h b b'
    cases b <;> cases b' <;> simp [h]
  rcases A.walk D' hr c hc with ⟨r, h1, h2, h3, h4, h5⟩ | ⟨s, hs, h1, h2⟩
  · -- contraction of `R`
    have hAt : AtMostOne D' (A.col c) := by
      refine A.col_atMostOne D' c hc (fun h ↦ ?_) (fun x x1 x2 x3 ↦ ?_) (fun x x1 x2 x3 ↦ ?_) ?_ ?_
      · have hne := A.col_root_ne c h
        by_cases gv : c (A.v, true) = c (A.v, false)
        · refine ⟨A.w, fun gw ↦ hne ?_, fun k hk e ↦ ?_⟩
          · rw [same _ gw _ (!A.P.inn A.w), h4, same _ gv _ (A.P.inn A.v), h2]
          · have := (A.ret_pos k hk).1.2
            rw [e] at this; omega
        · refine ⟨A.v, gv, fun k hk e ↦ ?_⟩
          have := (A.ret_pos k hk).1.1
          rw [e] at this; omega
      · have : A.qw < A.Q.pos x := by
          rcases A.cases_site x with ⟨k, -, hk⟩ | ⟨-, h | h⟩
          · exact absurd hk (x3 k)
          · omega
          · rcases h with h | h
            · have := A.Q.pos_inj (h.trans vQ.symm)
              rw [this] at x1; omega
            · rcases Nat.lt_or_ge A.qw (A.Q.pos x) with h' | h'
              · exact h'
              · have := A.Q.pos_inj ((le_antisymm h' h).trans wQ.symm)
                rw [this] at x2; omega
        rw [h1 x (Or.inr this), h1 x (Or.inr this)]
      · have : A.pw < A.P.pos x := by
          rcases A.cases_site x with ⟨k, -, hk⟩ | ⟨-, h | h⟩
          · exact absurd hk (x3 k)
          · rcases h with h | h
            · have := A.P.pos_inj (h.trans vP.symm)
              rw [this] at x1; omega
            · rcases Nat.lt_or_ge A.pw (A.P.pos x) with h' | h'
              · exact h'
              · have := A.P.pos_inj ((le_antisymm h' h).trans wP.symm)
                rw [this] at x2; omega
          · omega
        rw [h1 x (Or.inl this), h1 x (Or.inl this)]
      · by_cases e : A.Q.inn A.v = A.P.inn A.v
        · rw [e]
        · have e1 : (!A.Q.inn A.v) = A.P.inn A.v := by
            cases h : A.Q.inn A.v <;> cases h' : A.P.inn A.v <;> simp_all
          rw [e1, ← e1, Bool.not_not, h3, e1, h2]
      · by_cases e : A.Q.inn A.w = A.P.inn A.w
        · rw [e]
        · have e1 : A.Q.inn A.w = !A.P.inn A.w := by
            cases h : A.Q.inn A.w <;> cases h' : A.P.inn A.w <;> simp_all
          rw [e1, h4]
          rw [e1, Bool.not_not] at h5
          exact h5.symm
    have hconst := const_of_residual D' hD _ hAt
    have ev := A.col_out c
    have ew := A.col_in c
    have evw : c (A.w, A.P.inn A.w) = c (A.v, !A.P.inn A.v) := by
      rw [← ev, ← ew]; exact hconst _ _
    have er : c (A.v, !A.P.inn A.v) = r := by
      by_cases gv : c (A.v, true) = c (A.v, false)
      · rw [same _ gv _ (A.P.inn A.v), h2]
      · have gw : c (A.w, true) = c (A.w, false) := by
          by_contra hb
          have := hc.hh _ _ gv hb
          rw [this] at wP; omega
        rw [← evw, same _ gw _ (!A.P.inn A.w), h4]
    have all : ∀ x : S × Bool, c x = r := by
      rintro ⟨x, b⟩
      rcases A.cases_site x with ⟨k, hk, rfl⟩ | ⟨-, hx⟩
      · have : c (A.φ k, b) = A.col c (k, xor b (A.ε k)) := by
          rw [A.col_ne c _ hk]; simp [Track.emb]
        rw [this, hconst _ (M'.root, !A.P'.inn M'.root), ev, er]
      · by_cases xv : x = A.v
        · rw [xv]; exact A.P.slot_all c _ r h2 er b
        by_cases xw : x = A.w
        · rw [xw]; exact A.P.slot_all c _ r (evw.trans er) h4 b
        refine h1 x ?_ b
        have a1 : A.P.pos x ≠ 0 := fun h ↦ xv (A.P.pos_inj (h.trans vP.symm))
        have a2 : A.Q.pos x ≠ 0 := fun h ↦ xv (A.Q.pos_inj (h.trans vQ.symm))
        have a3 : A.P.pos x ≠ A.pw := fun h ↦ xw (A.P.pos_inj (h.trans wP.symm))
        have a4 : A.Q.pos x ≠ A.qw := fun h ↦ xw (A.Q.pos_inj (h.trans wQ.symm))
        omega
    intro x y
    rw [all, all]
  · -- a bridge of `R`, bypassed by the compressed graph without its root
    exfalso
    have good : ∀ t, t ≠ s → c (t, true) = c (t, false) := fun t ht ↦ by
      by_contra hb
      exact ht (hc.hh s t hs hb)
    have gv := good A.v (by rintro h; rw [h] at vP; omega)
    have gw := good A.w (by rintro h; rw [h] at wP; omega)
    have hAt : AtMostOne D' (A.col c) := by
      refine A.col_atMostOne D' c hc (fun _ ↦ ⟨s, hs, fun k hk e ↦ ?_⟩)
        (fun x x1 x2 _ ↦ good x ?_) (fun x x1 x2 _ ↦ good x ?_) (same _ gv _ _) (same _ gw _ _)
      · have := (A.ret_pos k hk).1.2
        rw [e] at this; omega
      · rintro rfl; omega
      · rintro rfl; omega
    have hconst := const_of_residual D' hD _ hAt
    have evw : c (A.w, A.P.inn A.w) = c (A.v, !A.P.inn A.v) := by
      rw [← A.col_out c, ← A.col_in c]; exact hconst _ _
    have hsp := A.P.comp_split_heavy c A.pw pwN s h1 (fun t _ ht ↦ good t ht) (fun j j1 j2 ↦
      hc.hp s _ hs (A.inP_out D' hr _ (Or.inr (by rwa [A.P.pos_site j j2])) _))
    change _ = c (A.w, !A.P.inn A.w) ∧ _ = c (A.v, A.P.inn A.v) at hsp
    have e : c (s, !A.P.inn s) = c (s, A.P.inn s) := by
      rw [hsp.1, hsp.2, same _ gv _ (!A.P.inn A.v), ← evw, same _ gw]
    have := A.P.slot_all c s _ rfl e
    exact hs ((this _).trans (this _).symm)

include A in
/-- A success of the compressed pair lifts. -/
theorem success (h : M'.Success) : M.Success := by
  obtain ⟨D', h1, h2, h3⟩ := h
  refine ⟨A.expand D', A.expand_alt D' h2 h1, fun b ↦ ?_, A.expand_residual D' h2 h3⟩
  rw [Links.used, A.inP_out D' h2 _ A.outer.1, A.inQ_out D' h2 _ A.outer.2]
  rfl

end Setup

end Compress
end RemovableCircuits
end GraphPuzzles
