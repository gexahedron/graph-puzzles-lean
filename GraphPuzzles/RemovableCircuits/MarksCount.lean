module

public import GraphPuzzles.RemovableCircuits.MarksHam

@[expose] public section

/-!
# Marks: the number of marked links of each kind

* `low_two`, `high_two`: at least two marked links on `C_i` for `1 < i`, and on `C_{i+1}` for
  `i + 1 < t`, from the rim edges leaving the union of the earlier or later circuits.
* `first_one`, `last_one`: exactly one marked link on `C_1` and on `C_t`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Marks

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {t : ℕ} {lev : Fin n → ℕ} {i k : ℕ}
  {pos : Fin (2 * k) → Bool × Fin n}

/-- A set of positions of a rim that is neither empty nor full is left going forward. -/
theorem rim_exit (P : Fin n → Prop) {a b : Fin n} (ha : P a) (hb : ¬ P b) :
    ∃ x, P x ∧ ¬ P (finRotate n x) := by
  by_contra hne
  have cl : ∀ x, P x → P (finRotate n x) := fun x h ↦ by
    by_contra h'; exact hne ⟨x, h, h'⟩
  have up : ∀ x : Fin n, P x → ∀ j (h : x.val + j < n), P ⟨x.val + j, h⟩ := by
    intro x hx j
    induction j with
    | zero => intro _; exact hx
    | succ j ih =>
      intro h
      have := cl _ (ih (by omega))
      convert this using 1
      apply Fin.ext
      rw [val_succ]
      simp only
      rw [ite_eq_right (by omega)]
      rfl
  have hn := a.2
  have h1 := cl _ (up a ha (n - 1 - a.val) (by omega))
  have h2 := up _ h1 b.val (by
    rw [val_succ, ite_eq_left (by simp only; omega)]; have := b.2; omega)
  apply hb
  convert h2 using 1
  apply Fin.ext
  simp only [val_succ]
  rw [ite_eq_left (by omega)]; omega

/-- Two vertices joined by a rim edge. -/
def Adj (x y : Bool × Fin n) : Prop := x = nxt y ∨ y = nxt x

theorem adj_rimNext (c : Bool) (x : Bool × Fin n) : Adj (rimNext π s c x) x := by
  rw [rimNext_eq]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (nxt_prv x).symm

/-- A set of vertices with members and nonmembers on both rims whose leaving rim edges all have
the colour `c` and lead to vertices of level `i` gives two boundary vertices on each rim. -/
theorem exits (h3 : 3 ≤ n) {c : Bool} (W : Bool × Fin n → Prop)
    (hin : ∀ r, ∃ j, W (r, j)) (hout : ∀ r, ∃ j, ¬ W (r, j))
    (hW : ∀ x y, Adj x y → W x → ¬ W y → (¬ IsRoot π s y ∧ lev (lab π y) = i) ∧
      rimNext π s c y = x ∧ Bdry π s lev i c y) (r : Bool) :
    ∃ x y : Bool × Fin n, x ≠ y ∧ x.1 = r ∧ y.1 = r ∧
      (¬ IsRoot π s x ∧ lev (lab π x) = i) ∧ (¬ IsRoot π s y ∧ lev (lab π y) = i) ∧
      Bdry π s lev i c x ∧ Bdry π s lev i c y := by
  obtain ⟨a, ha⟩ := hin r
  obtain ⟨b, hb⟩ := hout r
  obtain ⟨x, x1, x2⟩ := rim_exit (fun j ↦ W (r, j)) ha hb
  obtain ⟨y, y1, y2⟩ := rim_exit (fun j ↦ ¬ W (r, j)) hb (not_not.2 ha)
  have hx := hW (r, x) (nxt (r, x)) (Or.inr rfl) x1 x2
  have hy := hW (nxt (r, y)) (r, y) (Or.inl rfl) (not_not.1 y2) y1
  refine ⟨nxt (r, x), (r, y), ?_, rfl, rfl, hx.1, hy.1, hx.2.2, hy.2.2⟩
  intro e
  have h := hy.2.1
  rw [← e, hx.2.1] at h
  exact nxt_nxt_ne h3 _ h.symm

theorem edge_colour (hc : IsChain π s t lev) {x y : Bool × Fin n} (h : Adj x y)
    (hx : ¬ IsRoot π s x) (hy : ¬ IsRoot π s y) :
    ∃ c, rimNext π s c y = x ∧ circ c (lev (lab π x)) = circ c (lev (lab π y)) := by
  have key : ∃ c, rimNext π s c y = x := by
    rcases h with rfl | rfl
    · exact ⟨phase π s y, by rw [rimNext_eq, ite_eq_left rfl]⟩
    · refine ⟨phase π s x, ?_⟩
      rw [rimNext_eq, phase_nxt π s hy, ite_eq_right (by simp), prv_nxt]
  obtain ⟨c, rfl⟩ := key
  exact ⟨c, rfl, hc.rim c y hy hx⟩

/-- The rim neighbours of the ends of the deleted spoke. -/
theorem near_root (hc : IsChain π s t lev) {x y : Bool × Fin n} (hx : IsRoot π s x)
    (h : Adj x y ∨ Adj y x) : lev (lab π y) = if x.1 then t - 1 else 1 := by
  have h' : y = nxt x ∨ y = prv x := by
    rcases h with (h | h) | (h | h)
    · right; rw [h, prv_nxt]
    · exact Or.inl h
    · exact Or.inl h
    · right; rw [h, prv_nxt]
  obtain ⟨b, j⟩ := x
  have hj : j = rootPos π s b := hx
  have h1 := hc.first
  have h2 := hc.last
  rw [rot_one, rot_neg_one] at h1 h2
  subst hj
  cases b <;> rcases h' with rfl | rfl <;> simp only [lab, nxt, prv, rootPos]
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2

theorem lev_range (hc : IsChain π s t lev) {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    1 ≤ lev (lab π x) ∧ lev (lab π x) < t :=
  hc.range _ (by rwa [root_iff] at hx)

theorem low_two (hn : n % 2 = 1) (h3 : 3 ≤ n) (hc : IsChain π s t lev)
    (he : IsEnum π s lev i pos) (h1 : 1 < i) (hit : i < t) :
    ∃ p p' : Fin (2 * k), p ≠ p' ∧ p.val % 2 = 0 ∧ p'.val % 2 = 0 ∧
      LinkMarked π s lev i pos p ∧ LinkMarked π s lev i pos p' := by
  refine two_marked hn h3 he (by omega) (exits h3
    (fun x ↦ (IsRoot π s x ∧ x.1 = false) ∨ (¬ IsRoot π s x ∧ lev (lab π x) < i)) ?_ ?_ ?_)
  · obtain ⟨j, hj⟩ := hc.nonempty 1 le_rfl (by omega)
    intro r
    have := vtx_level (π := π) (b := r) hj
    exact ⟨_, Or.inr ⟨this.1, by have := this.2; change lev (lab π (vtx π r j)) < i; omega⟩⟩
  · obtain ⟨j, hj⟩ := hc.nonempty i (by omega) hit
    intro r
    have := vtx_level (π := π) (b := r) hj
    refine ⟨(vtx π r j).2, ?_⟩
    change ¬ ((IsRoot π s (vtx π r j) ∧ _) ∨ (¬ IsRoot π s (vtx π r j) ∧ lev (lab π (vtx π r j)) < i))
    rintro (h | h)
    · exact this.1 h.1
    · have := this.2; omega
  · intro x y hxy hx hy
    have hyr : ¬ IsRoot π s y := by
      intro hr
      have hl := near_root hc hr (Or.inr hxy)
      cases hb : y.1
      · exact hy (Or.inl ⟨hr, hb⟩)
      · rw [hb] at hl
        rcases hx with ⟨hx, -⟩ | ⟨-, hx⟩
        · rcases hxy with h | h
          · exact nxt_not_root π s (by omega) hr (h ▸ hx)
          · exact nxt_not_root π s (by omega) hx (h ▸ hr)
        · simp only [ite_true] at hl; omega
    have hly : i ≤ lev (lab π y) := by
      by_contra h
      exact hy (Or.inr ⟨hyr, by omega⟩)
    have hxr : ¬ IsRoot π s x ∧ lev (lab π x) < i := by
      rcases hx with ⟨hx, hb⟩ | hx
      · have hl := near_root hc hx (Or.inl hxy)
        rw [hb] at hl
        simp at hl; omega
      · exact hx
    obtain ⟨c, e1, e2⟩ := edge_colour hc hxy hxr.1 hyr
    have hl : lev (lab π y) = i ∧ circ c i = i := by
      rcases circ_cases c (lev (lab π x)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases circ_cases c (lev (lab π y)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] at e2
      · omega
      · omega
      · have : lev (lab π y) = i := by omega
        rw [this] at h'; exact ⟨this, h'⟩
      · omega
    have hcc := circ_eq_low hl.2
    subst hcc
    refine ⟨⟨hyr, hl.1⟩, e1, Or.inr ?_⟩
    rw [e1]; omega

theorem high_two (hn : n % 2 = 1) (h3 : 3 ≤ n) (hc : IsChain π s t lev)
    (he : IsEnum π s lev i pos) (h1 : 1 ≤ i) (hit : i + 1 < t) :
    ∃ p p' : Fin (2 * k), p ≠ p' ∧ p.val % 2 = 1 ∧ p'.val % 2 = 1 ∧
      LinkMarked π s lev i pos p ∧ LinkMarked π s lev i pos p' := by
  refine two_marked hn h3 he (by omega) (exits h3
    (fun x ↦ (IsRoot π s x ∧ x.1 = true) ∨ (¬ IsRoot π s x ∧ i < lev (lab π x))) ?_ ?_ ?_)
  · obtain ⟨j, hj⟩ := hc.nonempty (t - 1) (by omega) (by omega)
    intro r
    have := vtx_level (π := π) (b := r) hj
    exact ⟨_, Or.inr ⟨this.1, by have := this.2; change i < lev (lab π (vtx π r j)); omega⟩⟩
  · obtain ⟨j, hj⟩ := hc.nonempty i (by omega) (by omega)
    intro r
    have := vtx_level (π := π) (b := r) hj
    refine ⟨(vtx π r j).2, ?_⟩
    change ¬ ((IsRoot π s (vtx π r j) ∧ _) ∨ (¬ IsRoot π s (vtx π r j) ∧ i < lev (lab π (vtx π r j))))
    rintro (h | h)
    · exact this.1 h.1
    · have := this.2; omega
  · intro x y hxy hx hy
    have hyr : ¬ IsRoot π s y := by
      intro hr
      have hl := near_root hc hr (Or.inr hxy)
      cases hb : y.1
      · rw [hb] at hl
        rcases hx with ⟨hx, -⟩ | ⟨-, hx⟩
        · rcases hxy with h | h
          · exact nxt_not_root π s (by omega) hr (h ▸ hx)
          · exact nxt_not_root π s (by omega) hx (h ▸ hr)
        · simp at hl; omega
      · exact hy (Or.inl ⟨hr, hb⟩)
    have hly : lev (lab π y) ≤ i := by
      by_contra h
      exact hy (Or.inr ⟨hyr, by omega⟩)
    have hxr : ¬ IsRoot π s x ∧ i < lev (lab π x) := by
      rcases hx with ⟨hx, hb⟩ | hx
      · have hl := near_root hc hx (Or.inl hxy)
        rw [hb] at hl
        simp only [ite_true] at hl; omega
      · exact hx
    obtain ⟨c, e1, e2⟩ := edge_colour hc hxy hxr.1 hyr
    have hl : lev (lab π y) = i ∧ circ c i = i + 1 := by
      rcases circ_cases c (lev (lab π x)) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases circ_cases c (lev (lab π y)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h, h'] at e2
      · omega
      · have : lev (lab π y) = i := by omega
        rw [this] at h'; exact ⟨this, h'⟩
      · omega
      · omega
    have hcc := circ_eq_high hl.2
    subst hcc
    refine ⟨⟨hyr, hl.1⟩, e1, Or.inr ?_⟩
    rw [e1]; omega

/-- The rim edge of colour `false` at the vertex after an end of the deleted spoke. -/
theorem rimNext_after (h2 : 2 ≤ n) {r : Bool × Fin n} (hr : IsRoot π s r) :
    rimNext π s false (nxt r) = r := by
  rw [rimNext_eq, phase_nxt π s (nxt_not_root π s h2 hr), phase_root π s hr,
    ite_eq_right (by simp), prv_nxt]

theorem first_one (hn : n % 2 = 1) (h3 : 3 ≤ n) (hc : IsChain π s t lev)
    (he : IsEnum π s lev 1 pos) :
    ∃ p : Fin (2 * k), p.val % 2 = 0 ∧ LinkMarked π s lev 1 pos p ∧
      ∀ p' : Fin (2 * k), p'.val % 2 = 0 → LinkMarked π s lev 1 pos p' → p' = p := by
  have hr : IsRoot π s (false, s) := rfl
  have ho := hc.odd
  refine one_marked hn h3 he (by omega) hr ⟨nxt_not_root π s (by omega) hr, ?_⟩
    (rimNext_after (by omega) hr) ?_
  · exact near_root hc hr (Or.inr (Or.inl rfl))
  · intro x hx hl hb
    change rimNext π s false x = _
    change Bdry π s lev 1 false x at hb
    have hroot : IsRoot π s (rimNext π s false x) := by
      by_contra h
      have e := hc.rim false x hx h
      have hg := lev_range hc h
      have hl' : lev (lab π (rimNext π s false x)) ≠ 1 := hb.resolve_left h
      rw [hl] at e
      rcases circ_cases false (lev (lab π (rimNext π s false x))) with ⟨h', -⟩ | ⟨h', -⟩ <;>
        rw [h'] at e <;> simp [circ] at e <;> omega
    have hn' := near_root hc hroot (Or.inl (adj_rimNext false x))
    refine root_unique π s hroot hr ?_
    rw [rimNext_fst] at hn' ⊢
    cases hb : x.1
    · rfl
    · rw [hb, hl] at hn'
      simp only [ite_true] at hn'; omega

theorem last_one (hn : n % 2 = 1) (h3 : 3 ≤ n) (hc : IsChain π s t lev)
    (he : IsEnum π s lev i pos) (hit : i + 1 = t) :
    ∃ p : Fin (2 * k), p.val % 2 = 1 ∧ LinkMarked π s lev i pos p ∧
      ∀ p' : Fin (2 * k), p'.val % 2 = 1 → LinkMarked π s lev i pos p' → p' = p := by
  have hr : IsRoot π s (true, π s) := rfl
  have ho := hc.odd
  have ht := hc.three
  have hcol : linkColour i 1 = false := by
    have : i % 2 = 0 := by omega
    simp [linkColour, this]
  have hci : circ false i = i + 1 := by rw [← hcol]; exact circ_link_one i
  refine one_marked hn h3 he (by omega) hr ⟨nxt_not_root π s (by omega) hr, ?_⟩
    (by rw [hcol]; exact rimNext_after (by omega) hr) ?_
  · have := near_root hc hr (Or.inr (Or.inl rfl))
    simp only [ite_true] at this
    omega
  · intro x hx hl hb
    rw [hcol] at hb ⊢
    have hroot : IsRoot π s (rimNext π s false x) := by
      by_contra h
      have e := hc.rim false x hx h
      have hg := lev_range hc h
      have hl' : lev (lab π (rimNext π s false x)) ≠ i := hb.resolve_left h
      rw [hl, hci] at e
      rcases circ_cases false (lev (lab π (rimNext π s false x))) with ⟨h', -⟩ | ⟨h', -⟩ <;>
        rw [h'] at e <;> omega
    have hn' := near_root hc hroot (Or.inl (adj_rimNext false x))
    refine root_unique π s hroot hr ?_
    rw [rimNext_fst] at hn' ⊢
    cases hb : x.1
    · rw [hb, hl] at hn'
      simp at hn'; omega
    · rfl

end Marks
end RemovableCircuits
end GraphPuzzles
