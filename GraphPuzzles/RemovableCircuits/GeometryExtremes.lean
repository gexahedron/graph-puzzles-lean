module

public import GraphPuzzles.RemovableCircuits.GeometryPic

@[expose] public section

/-!
# Geometry of a minimum counterexample: the four extremes

The leftmost, rightmost, lowest and highest points `l`, `r`, `a`, `b`, and the lemma on the four
extremes: if `l`, `r` are not consecutive in the vertical order then there is a single further
point `c` and the orders are `l b c a r` and `a l c r b`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Geometry
namespace Pic

variable {α : Type} {p : Pic α} {l r a b : α}

/-- Decide inversion statements from the order facts in the context. -/
scoped macro "geo" : tactic => `(tactic| (simp only [Pic.Inv, Pic.Quad, Btw]; omega))

/-- The four extreme points, normalized so that `l` is below `r`. -/
structure Ext (p : Pic α) (l r a b : α) : Prop where
  xl : ∀ z, p.X l ≤ p.X z
  xr : ∀ z, p.X z ≤ p.X r
  ya : ∀ z, p.Y a ≤ p.Y z
  yb : ∀ z, p.Y z ≤ p.Y b
  lr : p.Y l < p.Y r

theorem Con.neY (h : p.Con) {x y : α} (e : p.X x ≠ p.X y) : p.Y x ≠ p.Y y :=
  fun e' ↦ e (by rw [h.injY _ _ e'])

theorem Con.neX (h : p.Con) {x y : α} (e : p.Y x ≠ p.Y y) : p.X x ≠ p.X y :=
  fun e' ↦ e (by rw [h.injX _ _ e'])

theorem Con.nX (h : p.Con) {x y : α} (e : x ≠ y) : p.X x ≠ p.X y := fun e' ↦ e (h.injX _ _ e')

theorem Con.nY (h : p.Con) {x y : α} (e : x ≠ y) : p.Y x ≠ p.Y y := fun e' ↦ e (h.injY _ _ e')

theorem Ext.ht (E : p.Ext l r a b) : p.ht.Ext r l b a where
  xl z := by have := E.xr z; simp only [ht_X]; omega
  xr z := by have := E.xl z; simp only [ht_X]; omega
  ya z := by have := E.yb z; simp only [ht_Y]; omega
  yb z := by have := E.ya z; simp only [ht_Y]; omega
  lr := by have := E.lr; simp only [ht_Y]; omega

theorem Ext.tr (E : p.Ext l r a b) (hab : p.X a < p.X b) : p.tr.Ext a b l r :=
  ⟨E.ya, E.yb, E.xl, E.xr, hab⟩

theorem Ext.trv (E : p.Ext l r a b) (hab : p.X b < p.X a) : p.tr.rv.Ext a b r l where
  xl := E.ya
  xr := E.yb
  ya z := by have := E.xr z; simp only [rv_Y, tr_Y]; omega
  yb z := by have := E.xl z; simp only [rv_Y, tr_Y]; omega
  lr := by simp only [rv_Y, tr_Y]; omega

theorem Ext.xl' (E : p.Ext l r a b) (h : p.Con) (z : α) (e : p.Y z ≠ p.Y l) : p.X l < p.X z := by
  have := h.neX e; have := E.xl z; omega

theorem Ext.xr' (E : p.Ext l r a b) (h : p.Con) (z : α) (e : p.Y z ≠ p.Y r) : p.X z < p.X r := by
  have := h.neX e; have := E.xr z; omega

theorem Ext.ya' (E : p.Ext l r a b) (h : p.Con) (z : α) (e : p.X z ≠ p.X a) : p.Y a < p.Y z := by
  have := h.neY e; have := E.ya z; omega

theorem Ext.yb' (E : p.Ext l r a b) (h : p.Con) (z : α) (e : p.X z ≠ p.X b) : p.Y z < p.Y b := by
  have := h.neY e; have := E.yb z; omega

/-- The four extreme points are distinct. -/
theorem Ext.pos (E : p.Ext l r a b) (h : p.Con) :
    p.X l < p.X a ∧ p.X l < p.X b ∧ p.X a < p.X r ∧ p.X b < p.X r ∧ p.Y a < p.Y l ∧
      p.Y r < p.Y b := by
  have h1 : a ≠ l := by rintro rfl; exact h.corner a (Or.inl E.xl) (Or.inl E.ya)
  have h2 : b ≠ l := by rintro rfl; exact h.corner b (Or.inl E.xl) (Or.inr E.yb)
  have h3 : a ≠ r := by rintro rfl; exact h.corner a (Or.inr E.xr) (Or.inl E.ya)
  have h4 : b ≠ r := by rintro rfl; exact h.corner b (Or.inr E.xr) (Or.inr E.yb)
  exact ⟨E.xl' h a (h.nY h1), E.xl' h b (h.nY h2), E.xr' h a (h.nY h3), E.xr' h b (h.nY h4),
    E.ya' h l (h.nX h1.symm), E.yb' h r (h.nX h4.symm)⟩

/-- The points of `A` before a point of `C` lie above those after it. -/
theorem Ext.cmpA (E : p.Ext l r a b) (h : p.Con) (c s t : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (hs : p.Y s < p.Y l) (ht : p.Y t < p.Y l) (h1 : p.X s < p.X c)
    (h2 : p.X c < p.X t) : p.Y t < p.Y s := by
  by_contra hst
  have e := h.neY (show p.X s ≠ p.X t by omega)
  have := E.lr
  have := E.xl' h s (by omega)
  have := E.xr' h t (by omega)
  have := E.xl' h r (by omega)
  exact h.nonnbr r c t l s (by omega) (by omega) (by omega) (by omega) (by geo) (by geo) (by geo)
    (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo)

/-- The points of `B` before a point of `C` lie above those after it. -/
theorem Ext.cmpB (E : p.Ext l r a b) (h : p.Con) (c s t : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (hs : p.Y r < p.Y s) (ht : p.Y r < p.Y t) (h1 : p.X s < p.X c)
    (h2 : p.X c < p.X t) : p.Y t < p.Y s := by
  have := E.ht.cmpA h.ht c t s (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)
  simp at this; omega

/-- No point of `A` lies between the ends of an inversion of `C`. -/
theorem Ext.noAbetween (E : p.Ext l r a b) (h : p.Con) (c d s : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (hd : p.Y l < p.Y d) (h1 : p.X c < p.X d)
    (h2 : p.Y d < p.Y c) (hs : p.Y s < p.Y l) : ¬ (p.X c < p.X s ∧ p.X s < p.X d) := by
  rintro ⟨h3, h4⟩
  have := E.xl' h c (by omega)
  have := E.xr' h d (by omega)
  exact h.nonnbr r l s c d (by omega) (by omega) (by omega) (by omega) (by geo) (by geo) (by geo)
    (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo)

theorem Ext.noBbetween (E : p.Ext l r a b) (h : p.Con) (c d s : α)
    (hc' : p.Y c < p.Y r) (hd : p.Y l < p.Y d) (h1 : p.X c < p.X d)
    (h2 : p.Y d < p.Y c) (hs : p.Y r < p.Y s) : ¬ (p.X c < p.X s ∧ p.X s < p.X d) := by
  have := E.ht.noAbetween h.ht d c s (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
  simp at this; omega

/-- The points of `C` increase in height. -/
theorem Ext.incC (E : p.Ext l r a b) (h : p.Con) (c d : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (hd : p.Y l < p.Y d) (hd' : p.Y d < p.Y r) (h1 : p.X c < p.X d) :
    p.Y c < p.Y d := by
  by_contra hcd
  have e := h.neY (show p.X c ≠ p.X d by omega)
  have key : ∀ u v z, p.Y l < p.Y u → p.Y u < p.Y r → p.Y l < p.Y v → p.Y v < p.Y r →
      p.X u < p.X v → p.Y v < p.Y u → p.X u < p.X z → p.X z < p.X v →
      p.Y l < p.Y z ∧ p.Y z < p.Y r := by
    intro u v z a1 a2 a3 a4 a5 a6 a7 a8
    have := E.noAbetween h u v z a1 a2 a3 a5 a6
    have := E.noBbetween h u v z a2 a3 a5 a6
    have := h.neY (show p.X z ≠ p.X l by have := E.xl u; omega)
    have := h.neY (show p.X z ≠ p.X r by have := E.xr v; omega)
    omega
  refine h.component (fun z ↦ p.Y l < p.Y z ∧ p.Y z < p.Y r) c d l ⟨hc, hc'⟩ ⟨hd, hd'⟩
    (by geo) (by omega) ?_ ?_
  · rintro u v z ⟨u1, u2⟩ ⟨v1, v2⟩ huv hb
    simp only [Inv, Btw] at huv hb
    rcases huv with huv | huv
    · exact key u v z u1 u2 v1 v2 huv.1 huv.2 (by omega) (by omega)
    · exact key v u z v1 v2 u1 u2 huv.1 huv.2 (by omega) (by omega)
  · rintro u v z ⟨u1, u2⟩ ⟨v1, v2⟩ huv hb
    simp only [Btw] at hb
    omega

/-- If a point of `A` follows `c`, no point of `B` is followed by a point of `A` before `c`. -/
theorem Ext.noBA (E : p.Ext l r a b) (h : p.Con) (c t z s : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (ht : p.Y t < p.Y l) (hct : p.X c < p.X t) (hz : p.Y r < p.Y z)
    (hs : p.Y s < p.Y l) (h1 : p.X z < p.X s) (h2 : p.X s < p.X c) : False := by
  have := E.cmpA h c s t hc hc' hs ht h2 hct
  have := E.lr
  have := E.xl' h z (by omega)
  exact h.nbr t l s z c (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo) (by geo)
    (by geo) (by geo)

/-- If a point of `B` precedes `c`, no point of `B` is followed by a point of `A` after `c`. -/
theorem Ext.noBA' (E : p.Ext l r a b) (h : p.Con) (c t z s : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (ht : p.Y r < p.Y t) (hct : p.X t < p.X c) (hz : p.Y r < p.Y z)
    (hs : p.Y s < p.Y l) (h1 : p.X z < p.X s) (h2 : p.X c < p.X z) : False :=
  E.ht.noBA h.ht c t s z (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)

/-- If some point of `A` precedes the first point `c` of `C`, then some point of `B` precedes `c`
and all points of `A` do. -/
theorem Ext.firstA (E : p.Ext l r a b) (h : p.Con) (c : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (hmin : ∀ z, p.Y l < p.Y z → p.Y z < p.Y r → p.X c ≤ p.X z)
    (s₀ : α) (hs₀ : p.Y s₀ < p.Y l) (hs₀' : p.X s₀ < p.X c) :
    (∃ z, p.Y r < p.Y z ∧ p.X z < p.X c) ∧ ∀ t, p.Y t < p.Y l → p.X t < p.X c := by
  have key : ∃ z s, p.Y r < p.Y z ∧ p.Y s < p.Y l ∧ p.X z < p.X s ∧ p.X s < p.X c := by
    by_contra hno
    have hno' : ∀ z s, p.Y r < p.Y z → p.Y s < p.Y l → p.X s < p.X c → p.X s < p.X z := by
      intro z s h1 h2 h3
      have := h.neX (show p.Y z ≠ p.Y s by have := E.lr; omega)
      by_contra h4
      exact hno ⟨z, s, h1, h2, by omega, h3⟩
    have := E.lr
    refine h.simple (fun z ↦ p.Y z ≤ p.Y l ∧ p.X z < p.X c) l s₀ r
      ⟨le_refl _, E.xl' h c (by omega)⟩ ⟨by omega, hs₀'⟩ (by rintro rfl; omega) (by omega) ?_ ?_
    · rintro u v z ⟨u1, u2⟩ ⟨v1, v2⟩ h1 h2
      refine ⟨?_, by omega⟩
      by_contra h3
      have h4 := hmin z (by omega)
      have h5 := h.neY (show p.X z ≠ p.X r by have := E.xr v; omega)
      have h6 := h.neY (show p.X v ≠ p.X l by have := E.xl u; omega)
      have h7 := hno' z v (by omega) (by omega) v2
      omega
    · rintro u v z ⟨u1, u2⟩ ⟨v1, v2⟩ h1 h2
      refine ⟨by omega, ?_⟩
      by_contra h3
      have h4 := h.neX (show p.Y z ≠ p.Y c by omega)
      have := E.cmpA h c u z hc hc' (by omega) (by omega) u2 (by omega)
      omega
  obtain ⟨z, s, h1, h2, h3, h4⟩ := key
  refine ⟨⟨z, h1, by omega⟩, fun t ht ↦ ?_⟩
  by_contra h5
  have h6 := h.neX (show p.Y t ≠ p.Y c by omega)
  exact E.noBA h c t z s hc hc' ht (by omega) h1 h2 h3 h4

/-- No point of `A` precedes the first point `c` of `C`; `c'` is the last point of `C`. -/
theorem Ext.noFirstA (E : p.Ext l r a b) (h : p.Con) (c c' : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (hmin : ∀ z, p.Y l < p.Y z → p.Y z < p.Y r → p.X c ≤ p.X z)
    (kc : p.Y l < p.Y c') (kc' : p.Y c' < p.Y r)
    (hmax : ∀ z, p.Y l < p.Y z → p.Y z < p.Y r → p.X z ≤ p.X c')
    (s : α) (hs : p.Y s < p.Y l) : p.X c < p.X s := by
  by_contra hs'
  have h1 := h.neX (show p.Y s ≠ p.Y c by omega)
  obtain ⟨⟨z, hz, hz'⟩, hA⟩ := E.firstA h c hc hc' hmin s hs (by omega)
  have hcc := hmin c' kc kc'
  by_cases hB : ∃ t, p.Y r < p.Y t ∧ p.X c' < p.X t
  · obtain ⟨t, ht, ht'⟩ := hB
    have := (E.ht.firstA h.ht c' (by simp; omega) (by simp; omega)
      (fun z h1 h2 ↦ by simp at h1 h2 ⊢; exact hmax z h2 h1) t (by simp; omega)
      (by simp; omega)).2 z (by simp; omega)
    simp at this; omega
  · -- `c'` and `r` form a digon
    have hcr := E.xr' h c' (by omega)
    refine h.digon c' r (by rintro rfl; omega) ?_ ?_
    · intro w hw
      simp only [Btw] at hw
      have h2 : p.X c' < p.X w := by omega
      have h3 := h.neY (show p.X w ≠ p.X l by have := E.xl c'; omega)
      have h4 := h.neY (show p.X w ≠ p.X r by omega)
      have h5 := hmax w
      have h6 : ¬ p.Y w < p.Y l := fun h6 ↦ by have := hA w h6; omega
      have h7 : ¬ p.Y r < p.Y w := fun h7 ↦ hB ⟨w, h7, h2⟩
      omega
    · intro w hw
      simp only [Btw] at hw
      have h2 := hmax w (by omega) (by omega)
      have h3 := h.neX (show p.Y w ≠ p.Y c' by omega)
      have := E.incC h w c' (by omega) (by omega) kc kc' (by omega)
      omega

/-- The points of `B` before the first point of `C`: there is exactly one, and it is `b`. -/
theorem Ext.beforeC (E : p.Ext l r a b) (h : p.Con) (c : α) (hc : p.Y l < p.Y c)
    (hc' : p.Y c < p.Y r) (hmin : ∀ z, p.Y l < p.Y z → p.Y z < p.Y r → p.X c ≤ p.X z)
    (hA : ∀ s, p.Y s < p.Y l → p.X c < p.X s) :
    ∃ b', p.Y r < p.Y b' ∧ p.X b' < p.X c ∧ ∀ z, p.X z < p.X c → z = l ∨ z = b' := by
  have hlc := E.xl' h c (by omega)
  have hcr := E.xr' h c (by omega)
  have cls : ∀ z, p.X l < p.X z → p.X z < p.X c → p.Y r < p.Y z := by
    intro z h1 h2
    have h3 := h.neY (show p.X z ≠ p.X l by omega)
    have h4 := h.neY (show p.X z ≠ p.X r by omega)
    have h5 := hmin z
    have h6 := hA z
    omega
  have hex : ∃ b', p.Y r < p.Y b' ∧ p.X b' < p.X c := by
    by_contra hno
    refine h.digon l c (by rintro rfl; omega) ?_ ?_
    · intro w hw
      simp only [Btw] at hw
      exact hno ⟨w, cls w (by omega) (by omega), by omega⟩
    · intro w hw
      simp only [Btw] at hw
      have h2 := hmin w (by omega) (by omega)
      have h3 := h.neX (show p.Y w ≠ p.Y c by omega)
      have := E.incC h c w hc hc' (by omega) (by omega) (by omega)
      omega
  obtain ⟨b', h1, h2⟩ := hex
  refine ⟨b', h1, h2, fun z hz ↦ ?_⟩
  by_contra hne
  simp only [not_or] at hne
  have := h.nX hne.1
  have := E.xl z
  have hz' := cls z (by omega) hz
  refine h.simple (fun z ↦ p.Y r < p.Y z ∧ p.X z < p.X c) z b' c ⟨hz', hz⟩ ⟨h1, h2⟩ hne.2
    (by omega) ?_ ?_
  · rintro u v w ⟨u1, u2⟩ ⟨v1, v2⟩ h3 h4
    exact ⟨cls w (by have := E.xl u; omega) (by omega), by omega⟩
  · rintro u v w ⟨u1, u2⟩ ⟨v1, v2⟩ h3 h4
    refine ⟨by omega, ?_⟩
    by_contra h5
    have h6 := h.neX (show p.Y w ≠ p.Y c by omega)
    have := E.cmpB h c u w hc hc' u1 (by omega) u2 (by omega)
    omega

/-- **The four extremes.**  If `l`, `r` are not consecutive in the vertical order, the orders are
`l b c a r` and `a l c r b`. -/
theorem Ext.extremes [Fintype α] (E : p.Ext l r a b) (h : p.Con)
    (hC : ∃ c, p.Y l < p.Y c ∧ p.Y c < p.Y r) :
    ∃ c, p.X l < p.X b ∧ p.X b < p.X c ∧ p.X c < p.X a ∧ p.X a < p.X r ∧ p.Y a < p.Y l ∧
      p.Y l < p.Y c ∧ p.Y c < p.Y r ∧ p.Y r < p.Y b ∧
      ∀ z, z = l ∨ z = b ∨ z = c ∨ z = a ∨ z = r := by
  obtain ⟨c, ⟨c1, c2⟩, c3⟩ := exMin (fun c ↦ p.Y l < p.Y c ∧ p.Y c < p.Y r) hC p.X
  obtain ⟨c', ⟨k1, k2⟩, k3⟩ := exMax (fun c ↦ p.Y l < p.Y c ∧ p.Y c < p.Y r) hC p.X
  have hA := E.noFirstA h c c' c1 c2 (fun z h1 h2 ↦ c3 z ⟨h1, h2⟩) k1 k2
    (fun z h1 h2 ↦ k3 z ⟨h1, h2⟩)
  have hB : ∀ s, p.Y r < p.Y s → p.X s < p.X c' := by
    intro s hs
    have := E.ht.noFirstA h.ht c' c (by simp; omega) (by simp; omega)
      (fun z h1 h2 ↦ by simp at h1 h2 ⊢; exact k3 z ⟨h2, h1⟩) (by simp; omega) (by simp; omega)
      (fun z h1 h2 ↦ by simp at h1 h2 ⊢; exact c3 z ⟨h2, h1⟩) s (by simp; omega)
    simp at this; omega
  obtain ⟨b', b1, b2, b3⟩ := E.beforeC h c c1 c2 (fun z h1 h2 ↦ c3 z ⟨h1, h2⟩) hA
  obtain ⟨a', a1, a2, a3⟩ := E.ht.beforeC h.ht c' (by simp; omega) (by simp; omega)
    (fun z h1 h2 ↦ by simp at h1 h2 ⊢; exact k3 z ⟨h2, h1⟩)
    (fun s hs ↦ by simp at hs ⊢; exact hB s hs)
  simp only [ht_X, ht_Y, neg_lt_neg_iff] at a1 a2 a3
  -- between two points of `C` there are only points of `C`
  have mid : ∀ z, p.X c < p.X z → p.X z < p.X c' → p.Y l < p.Y z ∧ p.Y z < p.Y r := by
    intro z h1 h2
    have h3 := h.neY (show p.X z ≠ p.X l by have := E.xl c; omega)
    have h4 := h.neY (show p.X z ≠ p.X r by have := E.xr c'; omega)
    have h5 : ¬ p.Y z < p.Y l := fun h5 ↦
      E.noBA h c' a' b' z k1 k2 a1 a2 b1 h5 (by omega) h2
    have h6 : ¬ p.Y r < p.Y z := fun h6 ↦
      E.noBA' h c b' z a' c1 c2 b1 b2 h6 a1 (by omega) h1
    omega
  have hcc : c = c' := by
    by_contra hne
    have := h.nX hne
    have := c3 c' ⟨k1, k2⟩
    obtain ⟨d, d1, d2⟩ := exMin (fun d ↦ (p.Y l < p.Y d ∧ p.Y d < p.Y r) ∧ p.X c < p.X d)
      ⟨c', ⟨k1, k2⟩, by omega⟩ p.X
    have := k3 d d1.1
    refine h.digon c d (by rintro rfl; omega) ?_ ?_
    · intro w hw
      simp only [Btw] at hw
      have := d2 w ⟨mid w (by omega) (by omega), by omega⟩
      omega
    · intro w hw
      have h1 := E.incC h c d c1 c2 d1.1.1 d1.1.2 d1.2
      simp only [Btw] at hw
      have h2 := c3 w ⟨by omega, by omega⟩
      have h3 := h.neX (show p.Y w ≠ p.Y c by omega)
      have h4 := d2 w ⟨⟨by omega, by omega⟩, by omega⟩
      have h5 := h.neX (show p.Y w ≠ p.Y d by omega)
      have := E.incC h d w d1.1.1 d1.1.2 (by omega) (by omega) (by omega)
      omega
  subst hcc
  have all : ∀ z, z = l ∨ z = b' ∨ z = c ∨ z = a' ∨ z = r := by
    intro z
    by_cases h1 : z = c
    · exact Or.inr (Or.inr (Or.inl h1))
    have := h.nX h1
    by_cases h2 : p.X z < p.X c
    · rcases b3 z h2 with h3 | h3 <;> simp [h3]
    · rcases a3 z (by omega) with h3 | h3 <;> simp [h3]
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := E.pos h
  have := E.lr
  have eb : b = b' := by
    rcases all b with e | e | e | e | e
    · subst e; omega
    · exact e
    · subst e; omega
    · subst e; omega
    · subst e; omega
  have ea : a = a' := by
    rcases all a with e | e | e | e | e
    · subst e; omega
    · subst e; omega
    · subst e; omega
    · exact e
    · subst e; omega
  subst eb ea
  exact ⟨c, q2, b2, a2, q3, q5, c1, c2, q6, all⟩

end Pic
end Geometry
end RemovableCircuits
end GraphPuzzles
