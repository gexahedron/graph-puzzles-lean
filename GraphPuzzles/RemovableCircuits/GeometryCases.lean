module

public import GraphPuzzles.RemovableCircuits.GeometryRegions

@[expose] public section

/-!
# Geometry of a minimum counterexample: exhibiting a configuration

Every nonempty picture with the constraints shows one of the three configurations in some
orientation.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Geometry
namespace Pic

variable {α : Type} {p : Pic α} {l r a b : α}

/-- Check that one of the listed points is in the given list or outside the given quadrant. -/
scoped macro "quadcase" : tactic => `(tactic| first
  | exact fun _ ↦ Or.inl rfl
  | exact fun _ ↦ Or.inr rfl
  | exact fun _ ↦ Or.inr (Or.inl rfl)
  | exact fun _ ↦ Or.inr (Or.inr rfl)
  | (intro hz
     simp only [Pic.Quad, ite_true, Bool.false_eq_true, ite_false] at hz
     omega))

theorem Reg.c1 (E : p.Reg l r a b) (he : p.e = true) (hl : p.d l = true) (hr : p.d r = true) :
    p.C1 := ⟨he, l, r, E.xl, E.xr, E.lr, E.hQ, hl, hr⟩

/-- The first configuration occurs when `b` precedes `a` and the signs are one on `l`, `r` and
zero on `a`, `b`. -/
theorem Reg.good_ba (E : p.Reg l r a b) (hab : p.X b < p.X a) (hl : p.d l = true)
    (hr : p.d r = true) (ha : p.d a = false) (hb : p.d b = false) : p.Good := by
  cases he : p.e
  · refine good_of_tr (good_of_rv ⟨_, Sym.refl, Or.inl ((E.trv hab).c1 ?_ ?_ ?_)⟩) <;> simp [*]
  · exact ⟨p, Sym.refl, Or.inl (E.c1 he hl hr)⟩

/-- If a point lies in the upper left region, some point of sign zero in the lower right region is
noninverted with every other point below and right of it. -/
theorem Reg.fromU (E : p.Reg l r a b) (h : p.Con) (hab : p.X a < p.X b) (ha : p.d a = true)
    (hr : p.d r = true) (i : α) (hi : p.UL r a b i) :
    ∃ j, p.Y j < p.Y l ∧ p.X b < p.X j ∧ p.d j = false ∧
      ∀ z, p.X i < p.X z → p.Y z < p.Y i → z ≠ j → ¬ p.Inv j z := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  obtain ⟨i1, i2, i3⟩ := hi
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := E.southeast h i i1 i2 (by
    intro z h1 h2 h3
    by_contra h4
    have := h.neX (show p.Y z ≠ p.Y a by omega)
    have := E.incU h i z ⟨i1, i2, i3⟩ (by simp only [UL]; omega) h2
    omega)
  have hjr : j ≠ r := by rintro rfl; simp [hr] at j3
  have hja : j ≠ a := by rintro rfl; simp [ha] at j3
  have hjl : j ≠ l := by rintro rfl; have := E.xl i; omega
  have h1 := h.nY hjr
  have h2 := h.nY hjl
  have h3 := E.hQ j
  have h4 := h.nX hja
  have h5 := E.hP j
  have h6 := h.neX (show p.Y j ≠ p.Y b by omega)
  simp only [Btw] at h5
  refine ⟨j, by omega, ?_, j3, j5⟩
  by_contra h7
  have h8 := E.ya' h j h4
  exact j5 a i2 (by omega) (Ne.symm hja) (by geo)

/-- Five or more points, opposite extremes consecutive in the other orders. -/
theorem Reg.good_five [Fintype α] (E : p.Reg l r a b) (h : p.Con)
    (h5 : ∃ z, z ≠ l ∧ z ≠ r ∧ z ≠ a ∧ z ≠ b) : p.Good := by
  have hl := E.sign_l h h5
  have hr := E.sign_r h h5
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  have hne : p.X a ≠ p.X b := h.neX (by omega)
  by_cases hab : p.X b < p.X a
  · obtain ⟨ha, hb⟩ := E.sign_ba h hab h5
    exact E.good_ba hab hl hr ha hb
  replace hab : p.X a < p.X b := by omega
  obtain ⟨ha, hb⟩ := E.sign_ab h hab h5
  cases he : p.e
  swap
  · exact ⟨p, Sym.refl, Or.inl (E.c1 he hl hr)⟩
  have hP := E.hP
  simp only [Btw] at hP
  -- from the lower right region back to the upper left one
  have fromV : ∀ j, p.Y j < p.Y l → p.X b < p.X j → ∃ i, p.UL r a b i ∧ p.d i = false := by
    intro j j1 j2
    obtain ⟨i, i1, i2, i3, _⟩ := E.ht.fromU h.ht (by simp only [ht_X]; omega) (by simpa using hb)
      (by simpa using hl) j (by simp only [UL, ht_X, ht_Y]; omega)
    simp only [ht_X, ht_Y, ht_d] at i1 i2 i3
    exact ⟨i, by simp only [UL]; omega, i3⟩
  -- the upper left or the lower right region is nonempty
  have hUV : (∃ i, p.UL r a b i) ∨ ∃ j, p.Y j < p.Y l ∧ p.X b < p.X j := by
    by_contra hno
    obtain ⟨s, s1, s2⟩ := exMax (fun z ↦ p.Y z < p.Y l) ⟨a, q5⟩ p.Y
    have hA : ∀ z, p.Y z < p.Y l → p.X z ≤ p.X a := by
      intro z hz
      by_contra h1
      have := h.neX (show p.Y z ≠ p.Y b by omega)
      have := hP z
      exact hno (Or.inr ⟨z, hz, by omega⟩)
    have hls := E.xl' h s (by omega)
    have hsa := hA s s1
    refine h.digon l s (by rintro rfl; omega) ?_ ?_
    · intro z hz
      simp only [Btw] at hz
      have h1 := h.neY (show p.X z ≠ p.X l by omega)
      have h2 := h.neY (show p.X z ≠ p.X r by omega)
      have h3 := E.hQ z
      by_cases h4 : p.Y z < p.Y l
      · have h6 := s2 z h4
        by_cases h7 : p.X s = p.X a
        · have := E.ya' h z (by omega)
          have := h.injX _ _ h7
          subst this; omega
        · have := E.decL h z s (by simp only [LL]; omega) (by simp only [LL]; omega) (by omega)
          omega
      · exact hno (Or.inl ⟨z, by simp only [UL]; omega⟩)
    · intro z hz
      simp only [Btw] at hz
      have := s2 z (by omega)
      omega
  obtain ⟨i, hi, hi0⟩ : ∃ i, p.UL r a b i ∧ p.d i = false := by
    rcases hUV with ⟨i, hi⟩ | ⟨j, j1, j2⟩
    · obtain ⟨j, j1, j2, _⟩ := E.fromU h hab ha hr i hi
      exact fromV j j1 j2
    · exact fromV j j1 j2
  obtain ⟨j, j1, j2, j3, j4⟩ := E.fromU h hab ha hr i hi
  obtain ⟨i1, i2, i3⟩ := hi
  refine ⟨p, Sym.refl, Or.inr (Or.inl ⟨he, i, j, by omega, by omega, hi0, j3, ?_, ?_, ?_⟩)⟩
  · rintro z ⟨z1, z2, z3, z4⟩
    exact j4 z z1 z4 (by rintro rfl; omega) (by geo)
  · intro z hz
    by_contra h1
    have := h.neY (show p.X z ≠ p.X i by omega)
    have := E.incU h z i (by simp only [UL]; omega) ⟨i1, i2, i3⟩ hz
    omega
  · intro z hz
    by_contra h1
    have := h.neY (show p.X z ≠ p.X j by omega)
    have := E.incV h j z j1 (by omega) (by omega) hz
    omega

/-- In a set of two noninverted points in a noninverted quadrant one point has sign one. -/
theorem Con.pairPos (h : p.Con) (w : α) (c : Bool) (x y : α) (hxy : p.Inv x y)
    (hQ : ∀ z, p.Quad w c c z ↔ z = x ∨ z = y) : p.d x = true ∨ p.d y = true := by
  have hne : x ≠ y := by rintro rfl; simp only [Inv] at hxy; omega
  obtain ⟨u, u1, u2, -⟩ := h.quadPos w c x y ((hQ x).2 (Or.inl rfl)) ((hQ y).2 (Or.inr rfl)) hne
    (conn_of_univ x ((hQ x).2 (Or.inl rfl)) fun z hz hzx ↦ by
      rcases (hQ z).1 hz with e | e
      · exact absurd e hzx
      · rw [e]; exact hxy)
  rcases (hQ u).1 u1 with e | e
  · exact Or.inl (e ▸ u2)
  · exact Or.inr (e ▸ u2)

/-- Four points, opposite extremes consecutive in the other orders. -/
theorem Reg.good_four (E : p.Reg l r a b) (h : p.Con)
    (h4 : ∀ z, z = l ∨ z = r ∨ z = a ∨ z = b) : p.Good := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  have hne : p.X a ≠ p.X b := h.neX (by omega)
  have hab : p.X b < p.X a := by
    by_contra hab
    refine h.digon l a (by rintro rfl; omega) ?_ ?_ <;>
    · intro z hz
      simp only [Btw] at hz
      rcases h4 z with rfl | rfl | rfl | rfl <;> omega
  have quad : ∀ (w x y : α) (c d : Bool), (p.Quad w c d x ∧ p.Quad w c d y) →
      (∀ z, (z = l ∨ z = r ∨ z = a ∨ z = b) → p.Quad w c d z → z = x ∨ z = y) →
      ∀ z, p.Quad w c d z ↔ z = x ∨ z = y := by
    rintro w x y c d ⟨h1, h2⟩ h3 z
    exact ⟨h3 z (h4 z), by rintro (rfl | rfl) <;> assumption⟩
  have s1 : p.d l = true ∨ p.d a = true := h.pairPos r false l a (by geo)
    (quad r l a false false (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl) <;> quadcase))
  have s2 : p.d b = true ∨ p.d r = true := h.pairPos l true b r (by geo)
    (quad l b r true true (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl) <;> quadcase))
  have s3 : p.rv.d a = true ∨ p.rv.d r = true := h.rv.pairPos b true a r
    (by simp only [Inv, rv_X, rv_Y]; omega) (fun z ↦ (quad_rv b true true z).trans
    (quad b a r true false (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl) <;> quadcase) z))
  have s4 : p.rv.d l = true ∨ p.rv.d b = true := h.rv.pairPos a false l b
    (by simp only [Inv, rv_X, rv_Y]; omega) (fun z ↦ (quad_rv a false false z).trans
    (quad a l b false true (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl) <;> quadcase) z))
  simp only [rv_d, Bool.not_eq_true'] at s3 s4
  cases hl : p.d l
  · have ha : p.d a = true := by simpa [hl] using s1
    have hr : p.d r = false := by simpa [ha] using s3
    have hb : p.d b = true := by simpa [hr] using s2
    refine ⟨p, Sym.refl, Or.inr (Or.inr ⟨l, b, a, r, q2, hab, q3, q5, q7, q6, ?_, ?_, hl, hr,
      ha, hb⟩)⟩
    · intro z; rcases h4 z with rfl | rfl | rfl | rfl <;> simp <;> omega
    · intro z; rcases h4 z with rfl | rfl | rfl | rfl <;> simp <;> omega
  · have hb : p.d b = false := by simpa [hl] using s4
    have hr : p.d r = true := by simpa [hb] using s2
    have ha : p.d a = false := by simpa [hr] using s3
    exact E.good_ba hab hl hr ha hb

/-- In a noninverted quadrant with three points, one inverted with the two others, which are not
inverted with one another, that point has sign one. -/
theorem Con.triplePos (h : p.Con) (w : α) (c : Bool) (x y z : α) (hxy : p.Inv x y)
    (hxz : p.Inv x z) (hyz : ¬ p.Inv y z) (hne : y ≠ z)
    (hQ : ∀ t, p.Quad w c c t ↔ t = x ∨ t = y ∨ t = z) : p.d x = true := by
  have hne' : x ≠ y := by rintro rfl; simp only [Inv] at hxy; omega
  have hx := (hQ x).2 (Or.inl rfl)
  have hy := (hQ y).2 (Or.inr (Or.inl rfl))
  have hz := (hQ z).2 (Or.inr (Or.inr rfl))
  obtain ⟨u, u1, u2, u3⟩ := h.quadPos w c x y hx hy hne'
    (conn_of_univ x hx fun t ht htx ↦ by
      rcases (hQ t).1 ht with e | e | e
      · exact absurd e htx
      · rw [e]; exact hxy
      · rw [e]; exact hxz)
  rcases (hQ u).1 u1 with e | e | e
  · exact e ▸ u2
  · subst e; exact absurd (u3 z hz hne.symm) hyz
  · subst e; exact absurd ((inv_comm _ _).1 (u3 y hy hne)) hyz

/-- The case of five points with opposite extremes not consecutive in the other order. -/
theorem Ext.good_nonadj [Fintype α] (E : p.Ext l r a b) (h : p.Con)
    (hC : ∃ c, p.Y l < p.Y c ∧ p.Y c < p.Y r) : p.Good := by
  obtain ⟨c, x1, x2, x3, x4, y1, y2, y3, y4, all⟩ := E.extremes h hC
  have quad : ∀ (w x y z : α) (c' d : Bool),
      (p.Quad w c' d x ∧ p.Quad w c' d y ∧ p.Quad w c' d z) →
      (∀ t, (t = l ∨ t = b ∨ t = c ∨ t = a ∨ t = r) → p.Quad w c' d t → t = x ∨ t = y ∨ t = z) →
      ∀ t, p.Quad w c' d t ↔ t = x ∨ t = y ∨ t = z := by
    rintro w x y z c' d ⟨h1, h2, h3⟩ h4 t
    exact ⟨h4 t (all t), by rintro (rfl | rfl | rfl) <;> assumption⟩
  have ha : p.d a = true := h.triplePos r false a l c (by geo) (by geo) (by geo)
    (by rintro rfl; omega) (quad r a l c false false (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> quadcase))
  have hb : p.d b = true := h.triplePos l true b c r (by geo) (by geo) (by geo)
    (by rintro rfl; omega) (quad l b c r true true (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> quadcase))
  have hr : p.rv.d r = true := h.rv.triplePos b true r c a
    (by simp only [Inv, rv_X, rv_Y]; omega) (by simp only [Inv, rv_X, rv_Y]; omega)
    (by simp only [Inv, rv_X, rv_Y]; omega) (by rintro rfl; omega)
    (fun t ↦ (quad_rv b true true t).trans (quad b r c a true false (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> quadcase) t))
  have hl : p.rv.d l = true := h.rv.triplePos a false l b c
    (by simp only [Inv, rv_X, rv_Y]; omega) (by simp only [Inv, rv_X, rv_Y]; omega)
    (by simp only [Inv, rv_X, rv_Y]; omega) (by rintro rfl; omega)
    (fun t ↦ (quad_rv a false false t).trans (quad a l b c false true (by simp [Quad]; omega) (by
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> quadcase) t))
  simp only [rv_d, Bool.not_eq_true'] at hr hl
  refine ⟨p, Sym.refl, Or.inr (Or.inr ⟨l, b, a, r, x1, by omega, x4, y1, by omega, y4, ?_, ?_,
    hl, hr, ha, hb⟩)⟩
  · intro z
    rcases all z with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by omega))
  · intro z
    rcases all z with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (by omega))

/-- The case analysis for normalized extremes. -/
theorem Ext.good [Fintype α] (E : p.Ext l r a b) (h : p.Con) : p.Good := by
  by_cases hQ : ∃ c, p.Y l < p.Y c ∧ p.Y c < p.Y r
  · exact E.good_nonadj h hQ
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  have hne : p.X a ≠ p.X b := h.neX (by omega)
  by_cases hP : ∃ c, Btw p.X a b c
  · obtain ⟨c, hc⟩ := hP
    simp only [Btw] at hc
    by_cases hab : p.X a < p.X b
    · exact good_of_tr ((E.tr hab).good_nonadj h.tr ⟨c, by simp only [tr_Y]; omega⟩)
    · exact good_of_tr (good_of_rv ((E.trv (by omega)).good_nonadj h.tr.rv
        ⟨c, by simp only [rv_Y, tr_Y]; omega⟩))
  have R : p.Reg l r a b := ⟨E, fun z hz ↦ hQ ⟨z, hz⟩, fun z hz ↦ hP ⟨z, hz⟩⟩
  by_cases h5 : ∃ z, z ≠ l ∧ z ≠ r ∧ z ≠ a ∧ z ≠ b
  · exact R.good_five h h5
  · refine R.good_four h fun z ↦ ?_
    by_contra h6
    simp only [not_or] at h6
    exact h5 ⟨z, h6⟩

/-- **The geometry of a minimum counterexample.**  A nonempty picture with the constraints shows
one of the three configurations in some orientation. -/
theorem Con.good [Fintype α] [Nonempty α] (h : p.Con) : p.Good := by
  have hex : ∃ _ : α, True := ⟨Classical.arbitrary α, trivial⟩
  obtain ⟨l, -, hl⟩ := exMin (fun _ : α ↦ True) hex p.X
  obtain ⟨r, -, hr⟩ := exMax (fun _ : α ↦ True) hex p.X
  obtain ⟨a, -, ha⟩ := exMin (fun _ : α ↦ True) hex p.Y
  obtain ⟨b, -, hb⟩ := exMax (fun _ : α ↦ True) hex p.Y
  have hlr : p.Y l ≠ p.Y r := by
    intro e
    have e := h.injY _ _ e
    subst e
    have all : ∀ z, z = l := fun z ↦ by
      have := hl z trivial; have := hr z trivial; exact h.injX _ _ (by omega)
    exact h.corner l (Or.inl fun z ↦ by rw [all z]) (Or.inl fun z ↦ by rw [all z])
  rcases lt_or_gt_of_ne hlr with h1 | h1
  · exact Ext.good (l := l) (r := r) (a := a) (b := b) ⟨fun z ↦ hl z trivial, fun z ↦ hr z trivial,
      fun z ↦ ha z trivial, fun z ↦ hb z trivial, h1⟩ h
  · refine good_of_rv (Ext.good (l := l) (r := r) (a := b) (b := a) ⟨fun z ↦ hl z trivial,
      fun z ↦ hr z trivial, fun z ↦ ?_, fun z ↦ ?_, ?_⟩ h.rv)
    · have := hb z trivial; simp only [rv_Y]; omega
    · have := ha z trivial; simp only [rv_Y]; omega
    · simp only [rv_Y]; omega

end Pic
end Geometry
end RemovableCircuits
end GraphPuzzles
