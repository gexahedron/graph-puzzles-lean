module

public import GraphPuzzles.RemovableCircuits.GeometryCases

@[expose] public section

/-!
# Geometry of a minimum counterexample: the contract statement

A normal form `g : Geo N` has a picture on `Fin N`.  The constraints of `g` are those of the
picture, orientations of the picture correspond to the symmetries of `g`, and so do the three
configurations.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Geometry

variable {N : ℕ} {α : Type}

/-- The picture of a normal form. -/
def pic (g : Geo N) : Pic (Fin N) := ⟨fun x ↦ x.1, fun x ↦ (g.ht x).1, g.sg, g.sgRoot⟩

theorem pic_inv (g : Geo N) : (pic g).Inv = g.Inv := by
  funext x y
  simp only [Pic.Inv, Geo.Inv, pic, Fin.lt_def, Nat.cast_lt]

theorem pic_quad (g : Geo N) : (pic g).Quad = g.Quad := by
  funext w b c z
  simp only [Pic.Quad, Geo.Quad, pic, Fin.lt_def, Nat.cast_lt]

theorem con_pic (g : Geo N) (h : g.Constraints) : (pic g).Con where
  injX x y e := by simp only [pic] at e; exact Fin.ext (by omega)
  injY x y e := by simp only [pic] at e; exact g.ht.injective (Fin.ext (by omega))
  digon := by
    -- consecutive for the integer coordinates means consecutive positions
    have step : ∀ f : Equiv.Perm (Fin N), ∀ x y : Fin N, (f x).1 < (f y).1 →
        (∀ z, ¬ ((f x).1 < (f z).1 ∧ (f z).1 < (f y).1)) → (f x).1 + 1 = (f y).1 := by
      intro f x y h1 h2
      have h3 := (f y).2
      have h4 := h2 (f.symm ⟨(f x).1 + 1, by omega⟩)
      simp only [Equiv.apply_symm_apply] at h4
      omega
    have main : ∀ x y : Fin N, x.1 < y.1 → (∀ z, ¬ Btw (pic g).X x y z) →
        (∀ z, ¬ Btw (pic g).Y x y z) → False := by
      intro x y hxy h1 h2
      simp only [pic, Btw, Nat.cast_lt] at h1 h2
      have hne : (g.ht x).1 ≠ (g.ht y).1 := fun e ↦ by
        have := g.ht.injective (Fin.ext e); subst this; omega
      have h3 := h.noDigon x y (step (Equiv.refl _) x y hxy fun z hz ↦ h1 z (Or.inl hz))
      rcases lt_or_gt_of_ne hne with h4 | h4
      · exact h3.1 (step g.ht x y h4 fun z hz ↦ h2 z (Or.inl hz))
      · exact h3.2 (step g.ht y x h4 fun z hz ↦ h2 z (Or.inr hz))
    intro x y hxy h1 h2
    rcases lt_or_gt_of_ne (fun e ↦ hxy (Fin.ext e) : x.1 ≠ y.1) with h3 | h3
    · exact main x y h3 h1 h2
    · exact main y x h3 (fun z hz ↦ h1 z (Or.symm hz)) (fun z hz ↦ h2 z (Or.symm hz))
  corner x h1 h2 := by
    have ext : ∀ f : Equiv.Perm (Fin N), ((∀ z, ((f x).1 : ℤ) ≤ (f z).1) ∨
        ∀ z, ((f z).1 : ℤ) ≤ (f x).1) → (f x).1 = 0 ∨ (f x).1 + 1 = N := by
      intro f hf
      have h3 := (f x).2
      rcases hf with hf | hf
      · have := hf (f.symm ⟨0, by omega⟩)
        simp only [Equiv.apply_symm_apply] at this
        omega
      · have := hf (f.symm ⟨N - 1, by omega⟩)
        simp only [Equiv.apply_symm_apply] at this
        omega
    have h3 := h.noCorner x (ext (Equiv.refl _) h1)
    have h4 := ext g.ht h2
    omega
  simple S x y w hx hy hxy hw h1 h2 := by
    obtain ⟨u, u1, u2⟩ := exMin S ⟨x, hx⟩ (pic g).X
    obtain ⟨v, v1, v2⟩ := exMax S ⟨x, hx⟩ (pic g).X
    obtain ⟨s, s1, s2⟩ := exMin S ⟨x, hx⟩ (pic g).Y
    obtain ⟨t, t1, t2⟩ := exMax S ⟨x, hx⟩ (pic g).Y
    have ex : ∀ z z' : Fin N, z.1 = z'.1 → S z → S z' := fun z z' e hz ↦ Fin.ext e ▸ hz
    have ey : ∀ z z' : Fin N, (g.ht z).1 = (g.ht z').1 → S z → S z' :=
      fun z z' e hz ↦ g.ht.injective (Fin.ext e) ▸ hz
    simp only [pic, Nat.cast_le, Nat.cast_lt] at u2 v2 s2 t2 h1 h2
    have hX : ∀ z, S z ↔ (u.1 ≤ z.1 ∧ z.1 < v.1 + 1) := by
      refine fun z ↦ ⟨fun hz ↦ ⟨u2 z hz, by have := v2 z hz; omega⟩, fun hz ↦ ?_⟩
      by_cases e1 : u.1 = z.1
      · exact ex _ _ e1 u1
      by_cases e2 : v.1 = z.1
      · exact ex _ _ e2 v1
      exact h1 u v z u1 v1 (by omega) (by omega)
    have hY : ∀ z, S z ↔ ((g.ht s).1 ≤ (g.ht z).1 ∧ (g.ht z).1 < (g.ht t).1 + 1) := by
      refine fun z ↦ ⟨fun hz ↦ ⟨s2 z hz, by have := t2 z hz; omega⟩, fun hz ↦ ?_⟩
      by_cases e1 : (g.ht s).1 = (g.ht z).1
      · exact ey _ _ e1 s1
      by_cases e2 : (g.ht t).1 = (g.ht z).1
      · exact ey _ _ e2 t1
      exact h2 s t z s1 t1 (by omega) (by omega)
    have hne : x.1 ≠ y.1 := fun e ↦ hxy (Fin.ext e)
    have k1 := (hX x).1 hx
    have k2 := (hX y).1 hy
    have := h.simple u.1 (v.1 + 1) (g.ht s).1 ((g.ht t).1 + 1) (by omega) (by have := v.2; omega)
      (fun z ↦ (hX z).symm.trans (hY z))
    exact hw ((hX w).2 (by have := w.2; omega))
  nbr v p₁ p₂ p₃ p₄ := by
    rw [pic_inv]
    intro a1 a2 a3 a4 b1 b2 b3 c1 c2 c3
    exact h.nbr v p₁ p₂ p₃ p₄ a1 a2 a3 a4 ⟨b1, b2, b3, c1, c2, c3⟩
  nonnbr v p₁ p₂ p₃ p₄ := by
    rw [pic_inv]
    intro x1 x2 x3 x4 a1 a2 a3 a4 b1 b2 b3 c1 c2 c3
    exact h.nonnbr v p₁ p₂ p₃ p₄ (fun e ↦ x1 (by rw [e])) (fun e ↦ x2 (by rw [e]))
      (fun e ↦ x3 (by rw [e])) (fun e ↦ x4 (by rw [e])) a1 a2 a3 a4 ⟨b1, b2, b3, c1, c2, c3⟩
  quadPos := by rw [pic_inv, pic_quad]; exact h.quadPos
  quadNeg := by rw [pic_inv, pic_quad]; exact h.quadNeg

/-- A normal form reads a picture: a bijection respects both orders and all signs. -/
def Reads (g : Geo N) (p : Pic α) : Prop :=
  ∃ φ : Fin N ≃ α, (∀ x y, x.1 < y.1 ↔ p.X (φ x) < p.X (φ y)) ∧
    (∀ x y, (g.ht x).1 < (g.ht y).1 ↔ p.Y (φ x) < p.Y (φ y)) ∧
    (∀ x, g.sg x = p.d (φ x)) ∧ g.sgRoot = p.e

theorem reads_pic (g : Geo N) : Reads g (pic g) :=
  ⟨Equiv.refl _, fun x y ↦ by simp [pic], fun x y ↦ by simp [pic], fun _ ↦ rfl, rfl⟩

theorem Reads.tr {g : Geo N} {p : Pic α} (h : Reads g p) : Reads g.transpose p.tr := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨g.ht.symm.trans φ, fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ h3 _, h4⟩
  · have := h2 (g.ht.symm x) (g.ht.symm y)
    simpa using this
  · exact h1 (g.ht.symm x) (g.ht.symm y)

theorem Reads.rv {g : Geo N} {p : Pic α} (h : Reads g p) : Reads g.revQ p.rv := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨φ, h1, fun x y ↦ ?_, fun x ↦ ?_, ?_⟩
  · have := h2 y x
    have h5 := (g.ht x).2
    have h6 := (g.ht y).2
    simp only [Geo.revQ, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, Pic.rv_Y,
      neg_lt_neg_iff]
    omega
  · simp [Geo.revQ, h3]
  · simp [Geo.revQ, h4]

theorem reads_sym {g : Geo N} {p q : Pic α} (h : Reads g p) (hq : p.Sym q) :
    ∃ g', g.Sym g' ∧ Reads g' q := by
  induction hq with
  | refl => exact ⟨g, .refl, h⟩
  | tr _ ih => obtain ⟨g', h1, h2⟩ := ih; exact ⟨_, h1.transpose, h2.tr⟩
  | rv _ ih => obtain ⟨g', h1, h2⟩ := ih; exact ⟨_, h1.revQ, h2.rv⟩

/-- Two points consecutive for a coordinate are consecutive in the order. -/
theorem succ_of_consecutive (f : Equiv.Perm (Fin N)) (x y : Fin N) (h1 : (f x).1 < (f y).1)
    (h2 : ∀ z, ¬ ((f x).1 < (f z).1 ∧ (f z).1 < (f y).1)) : (f x).1 + 1 = (f y).1 := by
  have h3 := (f y).2
  have h4 := h2 (f.symm ⟨(f x).1 + 1, by omega⟩)
  simp only [Equiv.apply_symm_apply] at h4
  omega

theorem first_of_min (f : Equiv.Perm (Fin N)) (x : Fin N) (h : ∀ z, ¬ (f z).1 < (f x).1) :
    (f x).1 = 0 := by
  have h3 := (f x).2
  have h4 := h (f.symm ⟨0, by omega⟩)
  simp only [Equiv.apply_symm_apply] at h4
  omega

theorem last_of_max (f : Equiv.Perm (Fin N)) (x : Fin N) (h : ∀ z, ¬ (f x).1 < (f z).1) :
    (f x).1 + 1 = N := by
  have h3 := (f x).2
  have h4 := h (f.symm ⟨N - 1, by omega⟩)
  simp only [Equiv.apply_symm_apply] at h4
  omega

/-- Positions of four points that are first, second, last but one and last in an order. -/
theorem four_positions (f : Equiv.Perm (Fin N)) (x y z w : Fin N) (h1 : (f x).1 < (f y).1)
    (h2 : (f y).1 < (f z).1) (h3 : (f z).1 < (f w).1)
    (h : ∀ t, t = x ∨ t = w ∨ (¬ (f t).1 < (f y).1 ∧ ¬ (f z).1 < (f t).1)) :
    (f x).1 = 0 ∧ (f y).1 = 1 ∧ (f z).1 + 2 = N ∧ (f w).1 + 1 = N := by
  have k1 := first_of_min f x (fun t ↦ by rcases h t with rfl | rfl | h <;> omega)
  have k2 := last_of_max f w (fun t ↦ by rcases h t with rfl | rfl | h <;> omega)
  have k3 := succ_of_consecutive f x y h1 (fun t ↦ by rcases h t with rfl | rfl | h <;> omega)
  have k4 := succ_of_consecutive f z w h3 (fun t ↦ by rcases h t with rfl | rfl | h <;> omega)
  omega

theorem config1 {g : Geo N} {p : Pic α} (h : Reads g p) (hp : p.C1) : g.Config1 := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  obtain ⟨he, l, r, xl, xr, hlr, hQ, hl, hr⟩ := hp
  obtain ⟨l, rfl⟩ := φ.surjective l
  obtain ⟨r, rfl⟩ := φ.surjective r
  refine ⟨h4.trans he, l, r, first_of_min (Equiv.refl _) l fun z hz ↦ ?_,
    last_of_max (Equiv.refl _) r fun z hz ↦ ?_,
    succ_of_consecutive g.ht l r ((h2 l r).2 hlr) fun z hz ↦ ?_, (h3 l).trans hl, (h3 r).trans hr⟩
  · have := (h1 z l).1 hz; have := xl (φ z); omega
  · have := (h1 r z).1 hz; have := xr (φ z); omega
  · exact hQ (φ z) ⟨(h2 l z).1 hz.1, (h2 z r).1 hz.2⟩

theorem config2 {g : Geo N} {p : Pic α} (h : Reads g p) (hp : p.C2) : g.Config2 := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  obtain ⟨he, i, j, hij, hji, hi, hj, hR, hL, hU⟩ := hp
  obtain ⟨i, rfl⟩ := φ.surjective i
  obtain ⟨j, rfl⟩ := φ.surjective j
  have ij := (h1 i j).2 hij
  have ji := (h2 j i).2 hji
  refine ⟨h4.trans he, i, j, ij, ji, (h3 i).trans hi, (h3 j).trans hj, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Geo.Rect, Fin.lt_def] at hz
    refine hR (φ z) ⟨(h1 _ _).1 ?_, (h1 _ _).1 ?_, (h2 _ _).1 ?_, (h2 _ _).1 ?_⟩ <;> omega
  · exact fun z hz ↦ (h2 z i).2 (hL (φ z) ((h1 z i).1 hz))
  · exact fun z hz ↦ (h2 j z).2 (hU (φ z) ((h1 j z).1 hz))

theorem config3 {g : Geo N} {p : Pic α} (h : Reads g p) (hp : p.C3) : g.Config3 := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  obtain ⟨l, b, a, r, x1, x2, x3, y1, y2, y3, hX, hY, hl, hr, ha, hb⟩ := hp
  obtain ⟨l, rfl⟩ := φ.surjective l
  obtain ⟨r, rfl⟩ := φ.surjective r
  obtain ⟨a, rfl⟩ := φ.surjective a
  obtain ⟨b, rfl⟩ := φ.surjective b
  obtain ⟨k1, k2, k3, k4⟩ := four_positions (Equiv.refl _) l b a r ((h1 _ _).2 x1) ((h1 _ _).2 x2)
    ((h1 _ _).2 x3) (fun t ↦ by
      rcases hX (φ t) with e | e | e
      · exact Or.inl (φ.injective e)
      · exact Or.inr (Or.inl (φ.injective e))
      · exact Or.inr (Or.inr ⟨fun k ↦ by have := (h1 t b).1 k; omega,
          fun k ↦ by have := (h1 a t).1 k; omega⟩))
  obtain ⟨m1, m2, m3, m4⟩ := four_positions g.ht a l r b ((h2 _ _).2 y1) ((h2 _ _).2 y2)
    ((h2 _ _).2 y3) (fun t ↦ by
      rcases hY (φ t) with e | e | e
      · exact Or.inl (φ.injective e)
      · exact Or.inr (Or.inl (φ.injective e))
      · exact Or.inr (Or.inr ⟨fun k ↦ by have := (h2 _ _).1 k; omega,
          fun k ↦ by have := (h2 _ _).1 k; omega⟩))
  have x2' := (h1 _ _).2 x2
  simp only [Equiv.refl_apply] at k1 k2 k3 k4
  exact ⟨l, b, a, r, k1, k2, k3, k4, m1, m2, m3, m4, by omega, (h3 l).trans hl, (h3 r).trans hr,
    (h3 a).trans ha, (h3 b).trans hb⟩

/-- **The geometry of a minimum counterexample** (contract of the lane). -/
theorem geometryStatement : GeometryStatement := by
  intro N g hN h
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨q, hq, hc⟩ := (con_pic g (h g .refl)).good
  obtain ⟨g', h1, h2⟩ := reads_sym (reads_pic g) hq
  exact ⟨g', h1, hc.imp (config1 h2) (Or.imp (config2 h2) (config3 h2))⟩

end Geometry
end RemovableCircuits
end GraphPuzzles
