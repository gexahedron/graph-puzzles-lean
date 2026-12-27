module

public import GraphPuzzles.RemovableCircuits.GeometryExtremes

@[expose] public section

/-!
# Geometry of a minimum counterexample: the four regions

Both pairs of opposite extremes are consecutive in the other order.  The heights decrease on the
lower left and upper right regions and increase on the two others, and the signs of the four
extremes are determined when there is a fifth point.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Geometry
namespace Pic

variable {α : Type} {p : Pic α} {l r a b : α}

/-- The extremes, with opposite extremes consecutive in the other order. -/
structure Reg (p : Pic α) (l r a b : α) : Prop extends p.Ext l r a b where
  hQ : ∀ z, ¬ (p.Y l < p.Y z ∧ p.Y z < p.Y r)
  hP : ∀ z, ¬ Btw p.X a b z

theorem Reg.ht (E : p.Reg l r a b) : p.ht.Reg r l b a where
  toExt := E.toExt.ht
  hQ z := by have := E.hQ z; simp only [ht_Y]; omega
  hP z := by have := E.hP z; simp only [Btw, ht_X] at this ⊢; omega

theorem Reg.tr (E : p.Reg l r a b) (hab : p.X a < p.X b) : p.tr.Reg a b l r where
  toExt := E.toExt.tr hab
  hQ z := by have := E.hP z; simp only [Btw, tr_Y] at this ⊢; omega
  hP z := by have := E.hQ z; have := E.lr; simp only [Btw, tr_X]; omega

theorem Reg.trv (E : p.Reg l r a b) (hab : p.X b < p.X a) : p.tr.rv.Reg a b r l where
  toExt := E.toExt.trv hab
  hQ z := by have := E.hP z; simp only [Btw, rv_Y, tr_Y] at this ⊢; omega
  hP z := by have := E.hQ z; have := E.lr; simp only [Btw, rv_X, tr_X]; omega

/-- The upper left region. -/
def UL (p : Pic α) (r a b z : α) : Prop := p.Y r < p.Y z ∧ p.X z < p.X a ∧ p.X z < p.X b

/-- The lower left region. -/
def LL (p : Pic α) (l a b z : α) : Prop := p.Y z < p.Y l ∧ p.X z < p.X a ∧ p.X z < p.X b

/-- The heights increase on the upper left region. -/
theorem Reg.incU (E : p.Reg l r a b) (h : p.Con) (u v : α) (hu : p.UL r a b u)
    (hv : p.UL r a b v) (huv : p.X u < p.X v) : p.Y u < p.Y v := by
  by_contra hno
  have e := h.neY (show p.X u ≠ p.X v by omega)
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  have key : ∀ u v z, p.UL r a b u → p.UL r a b v → p.X u < p.X v → p.Y v < p.Y u →
      (p.X u < p.X z ∧ p.X z < p.X v) ∨ (p.Y v < p.Y z ∧ p.Y z < p.Y u) → p.UL r a b z := by
    rintro u v z ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ h1 h2 (h3 | h3)
    · refine ⟨?_, by omega, by omega⟩
      by_contra h4
      have := h.neY (show p.X z ≠ p.X l by have := E.xl u; omega)
      have := h.neY (show p.X z ≠ p.X r by omega)
      have := E.hQ z
      have := E.xl' h u (by omega)
      have := E.ya' h z (by omega)
      have := E.ya' h v (by omega)
      exact h.nbr a l z u v (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo)
        (by geo) (by geo) (by geo)
    · have := E.yb u
      have h4 := h.neX (show p.Y z ≠ p.Y a by omega)
      have h5 := h.neX (show p.Y z ≠ p.Y b by omega)
      by_contra h6
      have h7 := E.hP z
      simp only [UL, Btw] at h6 h7
      have := E.xr' h z (by omega)
      have := E.yb' h u (by omega)
      exact h.nbr r b z u v (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo)
        (by geo) (by geo) (by geo)
  refine h.component (p.UL r a b) u v l hu hv (by geo) (by simp only [UL]; omega) ?_ ?_
  all_goals
    intro s t z hs ht hst hb
    simp only [Inv, Btw] at hst hb
    rcases hst with hst | hst
  · exact key s t z hs ht hst.1 hst.2 (by omega)
  · exact key t s z ht hs hst.1 hst.2 (by omega)
  · exact key s t z hs ht hst.1 hst.2 (by omega)
  · exact key t s z ht hs hst.1 hst.2 (by omega)

/-- The heights decrease on the lower left region. -/
theorem Reg.decL (E : p.Reg l r a b) (h : p.Con) (u v : α) (hu : p.LL l a b u)
    (hv : p.LL l a b v) (huv : p.X u < p.X v) : p.Y v < p.Y u := by
  by_contra hno
  have e := h.neY (show p.X u ≠ p.X v by omega)
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  have key : ∀ u v z, p.LL l a b u → p.LL l a b v → p.X u < p.X v → p.Y u < p.Y v →
      (p.X u < p.X z ∧ p.X z < p.X v) ∨ (p.Y u < p.Y z ∧ p.Y z < p.Y v) → p.LL l a b z := by
    rintro u v z ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ h1 h2 (h3 | h3)
    · refine ⟨?_, by omega, by omega⟩
      by_contra h4
      have := h.neY (show p.X z ≠ p.X l by have := E.xl u; omega)
      have := h.neY (show p.X z ≠ p.X r by omega)
      have := E.hQ z
      have := E.xl' h u (by omega)
      have := E.yb' h z (by omega)
      exact h.nonnbr b u l v z (by omega) (by omega) (by omega) (by omega) (by geo) (by geo)
        (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo)
    · have := E.ya u
      have h4 := h.neX (show p.Y z ≠ p.Y a by omega)
      have h5 := h.neX (show p.Y z ≠ p.Y b by omega)
      by_contra h6
      have h7 := E.hP z
      simp only [LL, Btw] at h6 h7
      have := E.xr' h z (by omega)
      have := E.ya' h u (by omega)
      exact h.nonnbr r u a v z (by omega) (by omega) (by omega) (by omega) (by geo) (by geo)
        (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo)
  have ne : ∀ s t, p.rv.Inv s t →
      (p.X s < p.X t ∧ p.Y s < p.Y t) ∨ (p.X t < p.X s ∧ p.Y t < p.Y s) := by
    intro s t hst
    simp only [Inv, rv_X, rv_Y] at hst
    omega
  refine h.rv.component (p.LL l a b) u v l hu hv (by simp only [Inv, rv_X, rv_Y]; omega)
    (by simp only [LL]; omega) ?_ ?_
  all_goals
    intro s t z hs ht hst hb
    simp only [Btw, rv_X, rv_Y] at hb
    rcases ne s t hst with hst | hst
  · exact key s t z hs ht hst.1 hst.2 (by omega)
  · exact key t s z ht hs hst.1 hst.2 (by omega)
  · exact key s t z hs ht hst.1 hst.2 (by omega)
  · exact key t s z ht hs hst.1 hst.2 (by omega)

/-- The heights increase on the lower right region. -/
theorem Reg.incV (E : p.Reg l r a b) (h : p.Con) (u v : α) (hu : p.Y u < p.Y l)
    (hu' : p.X a < p.X u ∧ p.X b < p.X u) (hv : p.Y v < p.Y l) (huv : p.X u < p.X v) :
    p.Y u < p.Y v := by
  have := E.ht.incU h.ht v u (by simp only [UL, ht_X, ht_Y]; omega)
    (by simp only [UL, ht_X, ht_Y]; omega) (by simp only [ht_X]; omega)
  simp only [ht_Y] at this; omega

/-- A quadrant below and right of a point `u` of `B` contains a point of sign zero that is
noninverted with all others there, provided the lower points of `B` after `u` come after `a`. -/
theorem Reg.southeast (E : p.Reg l r a b) (h : p.Con) (u : α) (hu : p.Y r < p.Y u)
    (hua : p.X u < p.X a)
    (hB : ∀ z, p.Y r < p.Y z → p.X u < p.X z → p.Y z < p.Y u → p.X a < p.X z) :
    ∃ v, p.X u < p.X v ∧ p.Y v < p.Y u ∧ p.d v = false ∧ p.Y v ≤ p.Y r ∧
      ∀ z, p.X u < p.X z → p.Y z < p.Y u → z ≠ v → ¬ p.Inv v z := by
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  have hur := E.xr' h u (by omega)
  have hrQ : p.Quad u true (!true) r := by simp [Quad]; omega
  have haQ : p.Quad u true (!true) a := by simp [Quad]; omega
  have hconn : Conn (p.Quad u true (!true)) (fun s t ↦ s ≠ t ∧ ¬ p.Inv s t) := by
    intro c hc
    have har : c a = c r := hc a r haQ hrQ ⟨by rintro rfl; omega, by geo⟩
    have key : ∀ z, p.Quad u true (!true) z → c z = c r := by
      intro z hz
      have hz' := hz
      simp only [Quad, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at hz'
      by_cases hzr : z = r
      · rw [hzr]
      by_cases hza : z = a
      · rw [hza, har]
      have := h.nX hzr
      have := E.xr z
      rcases lt_or_gt_of_ne (h.nY hzr) with h1 | h1
      · exact hc z r hz hrQ ⟨hzr, by geo⟩
      · rw [← har]
        have := hB z h1 hz'.1 hz'.2
        exact hc z a hz haQ ⟨hza, by geo⟩
    intro x y hx hy
    rw [key x hx, key y hy]
  obtain ⟨v, v1, v2, v3⟩ := h.quadNeg u true a r haQ hrQ (by rintro rfl; omega) hconn
  simp only [Quad, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at v1 v3
  refine ⟨v, v1.1, v1.2, v2, ?_, fun z h1 h2 ↦ v3 z ⟨h1, h2⟩⟩
  by_contra h4
  have h5 := E.xr' h v (by omega)
  exact v3 r (by omega) (by rintro rfl; omega) (by geo)

/-- With a fifth point, the leftmost point has sign one. -/
theorem Reg.sign_l [Fintype α] (E : p.Reg l r a b) (h : p.Con)
    (h5 : ∃ z, z ≠ l ∧ z ≠ r ∧ z ≠ a ∧ z ≠ b) : p.d l = true := by
  by_contra hd
  rw [Bool.not_eq_true] at hd
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have q7 := E.lr
  have hP := E.hP
  simp only [Btw] at hP
  -- a universal point `u` of sign one in `A`
  obtain ⟨u, u1, u2, u3⟩ : ∃ u, p.Y u < p.Y l ∧ p.d u = true ∧
      ∀ z, p.Y z < p.Y l → z ≠ u → p.Inv u z := by
    have hA : ∀ z, p.Quad r false false z → z ≠ l → p.Y z < p.Y l := by
      intro z hz hzl
      simp only [Quad, Bool.false_eq_true, ite_false] at hz
      have := h.nY hzl
      have := E.hQ z
      omega
    have hlQ : p.Quad r false false l := by simp [Quad]; omega
    have haQ : p.Quad r false false a := by simp [Quad]; omega
    obtain ⟨u, u1, u2, u3⟩ := h.quadPos r false l a hlQ haQ (by rintro rfl; omega)
      (conn_of_univ l hlQ fun z hz hzl ↦ by
        have := hA z hz hzl
        have := E.xl' h z (by omega)
        geo)
    refine ⟨u, hA u u1 (by rintro rfl; simp [hd] at u2), u2, fun z hz hzu ↦ u3 z ?_ hzu⟩
    have := E.xr' h z (by omega)
    simp only [Quad, Bool.false_eq_true, ite_false]
    omega
  -- the highest point `s` of `A` is first in `A`
  obtain ⟨s, s1, s2⟩ := exMax (fun z ↦ p.Y z < p.Y l) ⟨a, q5⟩ p.Y
  have s3 : ∀ z, p.Y z < p.Y l → p.X s ≤ p.X z := by
    intro z hz
    by_contra hzs
    have hzs' := h.neY (show p.X z ≠ p.X s by omega)
    have g1 := s2 z hz
    -- `s` is isolated in `A`
    have iso : ∀ t, p.Y t < p.Y l → t ≠ s → p.X t < p.X s := by
      intro t ht hts
      by_contra h1
      have h2 := h.nX hts
      have h3 := s2 t ht
      by_cases hsa : s = a
      · have := E.ya z; subst hsa; omega
      have h4 := h.nX hsa
      have h5 := hP s
      have hsb := h.neX (show p.Y s ≠ p.Y b by omega)
      by_cases h6 : p.X s < p.X a
      · have := E.decL h z s (by simp only [LL]; omega) (by simp only [LL]; omega) (by omega)
        omega
      · have := E.incV h s t s1 (by omega) ht (by omega)
        have := h.nY hts
        omega
    have hz1 : z ≠ s := by rintro rfl; omega
    have h1 := iso z hz hz1
    by_cases hus : u = s
    · subst hus
      have h2 := u3 z hz hz1
      simp only [Inv] at h2; omega
    · have h2 := u3 s s1 (Ne.symm hus)
      have := iso u u1 hus
      have := s2 u u1
      simp only [Inv] at h2; omega
  have hls := E.xl' h s (by omega)
  have hsr := E.xr' h s (by omega)
  -- the last point `w` of `B` before `s`
  obtain ⟨w, ⟨w1, w2⟩, w3⟩ := exMax (fun z ↦ p.Y r < p.Y z ∧ p.X z < p.X s) (by
    by_contra hno
    refine h.digon l s (by rintro rfl; omega) ?_ ?_
    · intro z hz
      simp only [Btw] at hz
      have h1 := h.neY (show p.X z ≠ p.X l by omega)
      have h2 := h.neY (show p.X z ≠ p.X r by omega)
      have h3 := s3 z
      have h4 := E.hQ z
      exact hno ⟨z, by omega, by omega⟩
    · intro z hz
      simp only [Btw] at hz
      have := s2 z (by omega)
      omega) p.X
  have hsa := s3 a q5
  have late : ∀ z, p.Y r < p.Y z → p.X w < p.X z → p.Y z < p.Y w → p.X a < p.X z := by
    intro z h1 h2 h3
    by_contra h4
    have := h.neX (show p.Y z ≠ p.Y a by omega)
    have h6 := hP z
    have h7 := E.yb w
    have := h.neX (show p.Y z ≠ p.Y b by omega)
    have := E.incU h w z (by simp only [UL]; omega) (by simp only [UL]; omega) h2
    omega
  -- `r` has sign zero and no point of `B` after `w` is lower than `w`
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := E.southeast h w w1 (by omega) late
  have hvr : v = r := by
    by_contra hvr
    have h1 := h.nY hvr
    have h2 : v ≠ l := by rintro rfl; have := E.xl w; omega
    have h3 := h.nY h2
    have h4 := E.hQ v
    have h6 : u ≠ v := by rintro rfl; simp [v3] at u2
    have h7 := u3 v (by omega) h6.symm
    have h8 := s3 u u1
    exact v5 u (by omega) (by omega) h6 ((inv_comm _ _).1 h7)
  subst hvr
  have low : ∀ z, p.Y v < p.Y z → p.X w < p.X z → p.Y w ≤ p.Y z := by
    intro z h1 h2
    by_contra h3
    have h4 := E.xr' h z (by omega)
    exact v5 z h2 (by omega) (by rintro rfl; omega) (by geo)
  -- the lowest point `t` of `B`
  obtain ⟨t, t1, t2⟩ := exMin (fun z ↦ p.Y v < p.Y z) ⟨b, q6⟩ p.Y
  have t3 : p.X t ≤ p.X w := by
    by_contra h1
    have h2 := low t t1 (by omega)
    have h3 := t2 w w1
    exact h1 (le_of_eq (by rw [h.injY t w (by omega)]))
  by_cases htb : t = b
  · -- both `A` and `B` are singletons
    subst htb
    have hB : ∀ z, p.Y v < p.Y z → z = t := by
      intro z hz
      have := t2 z hz
      have := E.yb z
      exact h.injY _ _ (by omega)
    have hsa' : s = a := by
      have := hP s
      exact h.injX _ _ (by omega)
    obtain ⟨z, z1, z2, z3, z4⟩ := h5
    have h1 := h.nY z1
    have h2 := h.nY z2
    have h3 := E.hQ z
    have h4 : ¬ p.Y v < p.Y z := fun h4 ↦ z4 (hB z h4)
    have h6 := s2 z (by omega)
    subst hsa'
    have h7 := E.ya z
    exact z3 (h.injY _ _ (by omega))
  · -- `t` is isolated in `B`
    have htb' := h.nX htb
    have htU : p.UL v a b t := by
      have := hP t
      simp only [UL]; omega
    have iso : ∀ z, p.Y v < p.Y z → z ≠ t → p.X t < p.X z ∧ p.Y t < p.Y z := by
      intro z hz hzt
      have h1 := h.nX hzt
      have h2 := h.nY hzt
      have h3 := t2 z hz
      refine ⟨?_, by omega⟩
      by_contra h4
      simp only [UL] at htU
      have := E.incU h z t (by simp only [UL]; omega) htU (by omega)
      omega
    have hrQ : p.Quad l true true v := by simp [Quad]; omega
    have hbQ : p.Quad l true true b := by simp [Quad]; omega
    obtain ⟨x, x1, x2, x3⟩ := h.quadPos l true v b hrQ hbQ (by rintro rfl; omega)
      (conn_of_univ v hrQ fun z hz hzr ↦ by
        simp only [Quad, ite_true] at hz
        have := h.nY hzr
        have := E.hQ z
        have := E.xr' h z (by omega)
        geo)
    simp only [Quad, ite_true] at x1 x3
    have hxr : x ≠ v := by rintro rfl; simp [v3] at x2
    have h1 := h.nY hxr
    have h2 := E.hQ x
    by_cases hxt : x = t
    · subst hxt
      have h3 := x3 b (by omega) (Ne.symm htb)
      have h4 := iso b q6 (Ne.symm htb)
      simp only [Inv] at h3; omega
    · have h4 := iso x (by omega) hxt
      have h3 := x3 t (by have := E.xl' h t (by omega); omega) (Ne.symm hxt)
      simp only [Inv] at h3; omega

/-- With a fifth point, the rightmost point has sign one. -/
theorem Reg.sign_r [Fintype α] (E : p.Reg l r a b) (h : p.Con)
    (h5 : ∃ z, z ≠ l ∧ z ≠ r ∧ z ≠ a ∧ z ≠ b) : p.d r = true := by
  obtain ⟨z, z1, z2, z3, z4⟩ := h5
  simpa using E.ht.sign_l h.ht ⟨z, z2, z1, z4, z3⟩

/-- With a fifth point, the lowest and highest points have sign one if `a` precedes `b`. -/
theorem Reg.sign_ab [Fintype α] (E : p.Reg l r a b) (h : p.Con) (hab : p.X a < p.X b)
    (h5 : ∃ z, z ≠ l ∧ z ≠ r ∧ z ≠ a ∧ z ≠ b) : p.d a = true ∧ p.d b = true := by
  obtain ⟨z, z1, z2, z3, z4⟩ := h5
  exact ⟨by simpa using (E.tr hab).sign_l h.tr ⟨z, z3, z4, z1, z2⟩,
    by simpa using (E.tr hab).sign_r h.tr ⟨z, z3, z4, z1, z2⟩⟩

/-- With a fifth point, the lowest and highest points have sign zero if `b` precedes `a`. -/
theorem Reg.sign_ba [Fintype α] (E : p.Reg l r a b) (h : p.Con) (hab : p.X b < p.X a)
    (h5 : ∃ z, z ≠ l ∧ z ≠ r ∧ z ≠ a ∧ z ≠ b) : p.d a = false ∧ p.d b = false := by
  obtain ⟨z, z1, z2, z3, z4⟩ := h5
  exact ⟨by simpa using (E.trv hab).sign_l h.tr.rv ⟨z, z3, z4, z2, z1⟩,
    by simpa using (E.trv hab).sign_r h.tr.rv ⟨z, z3, z4, z2, z1⟩⟩

end Pic
end Geometry
end RemovableCircuits
end GraphPuzzles
