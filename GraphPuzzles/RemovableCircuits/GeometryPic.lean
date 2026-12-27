module

public import GraphPuzzles.RemovableCircuits.RootedDefs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Geometry of a minimum counterexample: pictures

A *picture* is a finite set of points with integer coordinates `X`, `Y`, signs `d` and a sign `e`
of the root.  Exchanging the axes (`tr`) and reversing the second one (`rv`) keep the points, so
that statements about points move freely between the eight orientations.  `Con` collects the
constraints (a), (b), (c) of the manuscript; it is invariant under both moves.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Geometry

/-- Points with coordinates and signs. -/
structure Pic (α : Type) where
  X : α → ℤ
  Y : α → ℤ
  d : α → Bool
  e : Bool

/-- `z` lies strictly between `x` and `y` for the coordinate `f`. -/
def Btw {α : Type} (f : α → ℤ) (x y z : α) : Prop :=
  (f x < f z ∧ f z < f y) ∨ (f y < f z ∧ f z < f x)

/-- Connectedness of a graph on a set, by two-colourings. -/
def Conn {α : Type} (R : α → Prop) (adj : α → α → Prop) : Prop :=
  ∀ c : α → Bool, (∀ x y, R x → R y → adj x y → c x = c y) → ∀ x y, R x → R y → c x = c y

theorem conn_of_univ {α : Type} {R : α → Prop} {adj : α → α → Prop} (u : α) (hu : R u)
    (h : ∀ z, R z → z ≠ u → adj u z) : Conn R adj := by
  intro c hc
  have key : ∀ z, R z → c z = c u := by
    intro z hz
    by_cases hzu : z = u
    · rw [hzu]
    · exact (hc u z hu hz (h z hz hzu)).symm
  intro x y hx hy
  rw [key x hx, key y hy]

namespace Pic

variable {α : Type} (p : Pic α)

/-- Exchange the axes. -/
def tr : Pic α := ⟨p.Y, p.X, p.d, p.e⟩

/-- Reverse the second axis. -/
def rv : Pic α := ⟨p.X, fun x ↦ -p.Y x, fun x ↦ !p.d x, !p.e⟩

@[simp] theorem tr_X (x : α) : p.tr.X x = p.Y x := rfl
@[simp] theorem tr_Y (x : α) : p.tr.Y x = p.X x := rfl
@[simp] theorem tr_d (x : α) : p.tr.d x = p.d x := rfl
@[simp] theorem tr_e : p.tr.e = p.e := rfl
@[simp] theorem rv_X (x : α) : p.rv.X x = p.X x := rfl
@[simp] theorem rv_Y (x : α) : p.rv.Y x = -p.Y x := rfl
@[simp] theorem rv_d (x : α) : p.rv.d x = !p.d x := rfl
@[simp] theorem rv_e : p.rv.e = !p.e := rfl

/-- The half-turn. -/
def ht : Pic α := p.rv.tr.rv.tr

@[simp] theorem ht_X (x : α) : p.ht.X x = -p.X x := rfl
@[simp] theorem ht_Y (x : α) : p.ht.Y x = -p.Y x := rfl
@[simp] theorem ht_d (x : α) : p.ht.d x = p.d x := by simp [ht]
@[simp] theorem ht_e : p.ht.e = p.e := by simp [ht]

/-- Inverted points. -/
def Inv (x y : α) : Prop := (p.X x < p.X y ∧ p.Y y < p.Y x) ∨ (p.X y < p.X x ∧ p.Y x < p.Y y)

/-- Open quadrants. -/
def Quad (w : α) (right up : Bool) (z : α) : Prop :=
  (if right then p.X w < p.X z else p.X z < p.X w) ∧
    (if up then p.Y w < p.Y z else p.Y z < p.Y w)

/-- The constraints (a), (b), (c), together with the absence of digons and corners. -/
structure Con : Prop where
  injX : ∀ x y, p.X x = p.X y → x = y
  injY : ∀ x y, p.Y x = p.Y y → x = y
  digon : ∀ x y, x ≠ y → (∀ z, ¬ Btw p.X x y z) → (∀ z, ¬ Btw p.Y x y z) → False
  corner : ∀ x, ((∀ z, p.X x ≤ p.X z) ∨ ∀ z, p.X z ≤ p.X x) →
    ((∀ z, p.Y x ≤ p.Y z) ∨ ∀ z, p.Y z ≤ p.Y x) → False
  simple : ∀ (S : α → Prop) (x y w : α), S x → S y → x ≠ y → ¬ S w →
    (∀ u v z, S u → S v → p.X u < p.X z → p.X z < p.X v → S z) →
    (∀ u v z, S u → S v → p.Y u < p.Y z → p.Y z < p.Y v → S z) → False
  nbr : ∀ v p₁ p₂ p₃ p₄, p.Inv v p₁ → p.Inv v p₂ → p.Inv v p₃ → p.Inv v p₄ →
    p.Inv p₁ p₂ → p.Inv p₂ p₃ → p.Inv p₃ p₄ → ¬ p.Inv p₁ p₃ → ¬ p.Inv p₁ p₄ → ¬ p.Inv p₂ p₄ →
    False
  nonnbr : ∀ v p₁ p₂ p₃ p₄, p.X p₁ ≠ p.X v → p.X p₂ ≠ p.X v → p.X p₃ ≠ p.X v → p.X p₄ ≠ p.X v →
    ¬ p.Inv v p₁ → ¬ p.Inv v p₂ → ¬ p.Inv v p₃ → ¬ p.Inv v p₄ →
    p.Inv p₁ p₂ → p.Inv p₂ p₃ → p.Inv p₃ p₄ → ¬ p.Inv p₁ p₃ → ¬ p.Inv p₁ p₄ → ¬ p.Inv p₂ p₄ →
    False
  quadPos : ∀ (w : α) (b : Bool) (x y : α), p.Quad w b b x → p.Quad w b b y → x ≠ y →
    Conn (p.Quad w b b) p.Inv →
    ∃ u, p.Quad w b b u ∧ p.d u = true ∧ ∀ z, p.Quad w b b z → z ≠ u → p.Inv u z
  quadNeg : ∀ (w : α) (b : Bool) (x y : α), p.Quad w b (!b) x → p.Quad w b (!b) y → x ≠ y →
    Conn (p.Quad w b (!b)) (fun s t ↦ s ≠ t ∧ ¬ p.Inv s t) →
    ∃ u, p.Quad w b (!b) u ∧ p.d u = false ∧ ∀ z, p.Quad w b (!b) z → z ≠ u → ¬ p.Inv u z

variable {p}

theorem inv_comm (x y : α) : p.Inv x y ↔ p.Inv y x := by
  simp only [Inv]; tauto

theorem inv_tr (x y : α) : p.tr.Inv x y ↔ p.Inv x y := by
  simp only [Inv, tr_X, tr_Y]; tauto

theorem quad_tr (w : α) (b c : Bool) (z : α) : p.tr.Quad w b c z ↔ p.Quad w c b z := by
  simp only [Quad, tr_X, tr_Y]; tauto

theorem quad_rv (w : α) (b c : Bool) (z : α) : p.rv.Quad w b c z ↔ p.Quad w b (!c) z := by
  cases c <;> simp [Quad]

theorem Con.inv_rv (h : p.Con) (x y : α) : p.rv.Inv x y ↔ x ≠ y ∧ ¬ p.Inv x y := by
  have h1 := h.injX x y
  have h2 := h.injY x y
  simp only [Inv, rv_X, rv_Y]
  by_cases hxy : x = y
  · subst hxy; simp
  · have h3 : p.X x ≠ p.X y := fun e ↦ hxy (h1 e)
    have h4 : p.Y x ≠ p.Y y := fun e ↦ hxy (h2 e)
    simp only [ne_eq, hxy, not_false_eq_true, true_and]
    omega

theorem Con.tr (h : p.Con) : p.tr.Con where
  injX := h.injY
  injY := h.injX
  digon x y hxy h1 h2 := h.digon x y hxy h2 h1
  corner x h1 h2 := h.corner x h2 h1
  simple S x y w hx hy hxy hw h1 h2 := h.simple S x y w hx hy hxy hw h2 h1
  nbr v p₁ p₂ p₃ p₄ := by simp only [inv_tr]; exact h.nbr v p₁ p₂ p₃ p₄
  nonnbr v p₁ p₂ p₃ p₄ := by
    have key : ∀ q, p.tr.X q ≠ p.tr.X v → p.X q ≠ p.X v := by
      intro q hq e
      exact hq (by rw [h.injX _ _ e])
    simp only [inv_tr]
    intro h1 h2 h3 h4
    exact h.nonnbr v p₁ p₂ p₃ p₄ (key _ h1) (key _ h2) (key _ h3) (key _ h4)
  quadPos w b x y := by
    have e : p.tr.Inv = p.Inv := by funext s t; exact propext (inv_tr s t)
    have e' : p.tr.Quad w b b = p.Quad w b b := by funext s; exact propext (quad_tr w b b s)
    rw [e, e']; exact h.quadPos w b x y
  quadNeg w b x y := by
    have e : p.tr.Inv = p.Inv := by funext s t; exact propext (inv_tr s t)
    have e' : p.tr.Quad w b (!b) = p.Quad w (!b) (!!b) := by
      funext s; rw [Bool.not_not]; exact propext (quad_tr w b (!b) s)
    rw [e, e']; exact h.quadNeg w (!b) x y

theorem Con.rv_nbr (h : p.Con) (v p₁ p₂ p₃ p₄ : α) : p.rv.Inv v p₁ → p.rv.Inv v p₂ →
    p.rv.Inv v p₃ → p.rv.Inv v p₄ → p.rv.Inv p₁ p₂ → p.rv.Inv p₂ p₃ → p.rv.Inv p₃ p₄ →
    ¬ p.rv.Inv p₁ p₃ → ¬ p.rv.Inv p₁ p₄ → ¬ p.rv.Inv p₂ p₄ → False := by
  simp only [h.inv_rv]
  intro a1 a2 a3 a4 b1 b2 b3 c1 c2 c3
  have n (x y : α) : p.Inv x y ↔ p.Inv y x := inv_comm x y
  have k (q : α) (hq : v ≠ q ∧ ¬ p.Inv v q) : p.X q ≠ p.X v :=
    fun e ↦ hq.1 (h.injX _ _ e).symm
  have e13 : p₁ ≠ p₃ := by rintro rfl; exact c2 b3
  have e24 : p₂ ≠ p₄ := by rintro rfl; exact c2 b1
  have e14 : p₁ ≠ p₄ := by
    rintro rfl; exact c1 ⟨fun e ↦ b3.1 e.symm, fun e ↦ b3.2 ((n _ _).1 e)⟩
  refine h.nonnbr v p₃ p₁ p₄ p₂ (k _ a3) (k _ a1) (k _ a4) (k _ a2) a3.2 a1.2 a4.2 a2.2
    ?_ ?_ ?_ b3.2 (fun e ↦ b2.2 ((n _ _).1 e)) b1.2
  · by_contra e; exact c1 ⟨e13, fun e' ↦ e ((n _ _).1 e')⟩
  · by_contra e; exact c2 ⟨e14, e⟩
  · by_contra e; exact c3 ⟨e24, fun e' ↦ e ((n _ _).1 e')⟩

theorem Con.rv_nonnbr (h : p.Con) (v p₁ p₂ p₃ p₄ : α) : p.X p₁ ≠ p.X v → p.X p₂ ≠ p.X v →
    p.X p₃ ≠ p.X v → p.X p₄ ≠ p.X v → ¬ p.rv.Inv v p₁ → ¬ p.rv.Inv v p₂ → ¬ p.rv.Inv v p₃ →
    ¬ p.rv.Inv v p₄ → p.rv.Inv p₁ p₂ → p.rv.Inv p₂ p₃ → p.rv.Inv p₃ p₄ →
    ¬ p.rv.Inv p₁ p₃ → ¬ p.rv.Inv p₁ p₄ → ¬ p.rv.Inv p₂ p₄ → False := by
  simp only [h.inv_rv]
  intro x1 x2 x3 x4 a1 a2 a3 a4 b1 b2 b3 c1 c2 c3
  have n (x y : α) : p.Inv x y ↔ p.Inv y x := inv_comm x y
  have k (q : α) (hq : p.X q ≠ p.X v) (hq' : ¬ (v ≠ q ∧ ¬ p.Inv v q)) : p.Inv v q := by
    by_contra e; exact hq' ⟨fun e' ↦ hq (by rw [e']), e⟩
  have e13 : p₁ ≠ p₃ := by rintro rfl; exact c2 b3
  have e24 : p₂ ≠ p₄ := by rintro rfl; exact c2 b1
  have e14 : p₁ ≠ p₄ := by
    rintro rfl; exact c1 ⟨fun e ↦ b3.1 e.symm, fun e ↦ b3.2 ((n _ _).1 e)⟩
  refine h.nbr v p₃ p₁ p₄ p₂ (k _ x3 a3) (k _ x1 a1) (k _ x4 a4) (k _ x2 a2)
    ?_ ?_ ?_ b3.2 (fun e ↦ b2.2 ((n _ _).1 e)) b1.2
  · by_contra e; exact c1 ⟨e13, fun e' ↦ e ((n _ _).1 e')⟩
  · by_contra e; exact c2 ⟨e14, e⟩
  · by_contra e; exact c3 ⟨e24, fun e' ↦ e ((n _ _).1 e')⟩

theorem Con.rv (h : p.Con) : p.rv.Con where
  injX := h.injX
  injY x y e := h.injY x y (by simpa using e)
  digon x y hxy h1 h2 := h.digon x y hxy h1 (by
    intro z hz; apply h2 z; simp only [Btw, rv_Y] at hz ⊢; omega)
  corner x h1 h2 := h.corner x h1 (by
    rcases h2 with h2 | h2
    · exact Or.inr fun z ↦ by have := h2 z; simp only [rv_Y] at this; omega
    · exact Or.inl fun z ↦ by have := h2 z; simp only [rv_Y] at this; omega)
  simple S x y w hx hy hxy hw h1 h2 := h.simple S x y w hx hy hxy hw h1 (by
    intro u v z hu hv h3 h4
    exact h2 v u z hv hu (by simp only [rv_Y]; omega) (by simp only [rv_Y]; omega))
  nbr := h.rv_nbr
  nonnbr := h.rv_nonnbr
  quadPos w b x y := by
    have e : p.rv.Inv = fun s t ↦ s ≠ t ∧ ¬ p.Inv s t := by
      funext s t; exact propext (h.inv_rv s t)
    have e' : p.rv.Quad w b b = p.Quad w b (!b) := by funext s; exact propext (quad_rv w b b s)
    rw [e, e']
    intro hx hy hxy hc
    obtain ⟨u, h1, h2, h3⟩ := h.quadNeg w b x y hx hy hxy hc
    exact ⟨u, h1, by simp [h2], fun z hz hzu ↦ ⟨hzu.symm, h3 z hz hzu⟩⟩
  quadNeg w b x y := by
    have e' : p.rv.Quad w b (!b) = p.Quad w b b := by
      funext s; have := propext (quad_rv (p := p) w b (!b) s); rwa [Bool.not_not] at this
    have e : (fun s t ↦ s ≠ t ∧ ¬ p.rv.Inv s t) = fun s t ↦ s ≠ t ∧ p.Inv s t := by
      funext s t; apply propext; rw [h.inv_rv s t]
      exact ⟨fun k ↦ ⟨k.1, by_contra fun k' ↦ k.2 ⟨k.1, k'⟩⟩, fun k ↦ ⟨k.1, fun k' ↦ k'.2 k.2⟩⟩
    rw [e, e']
    intro hx hy hxy hc
    obtain ⟨u, h1, h2, h3⟩ := h.quadPos w b x y hx hy hxy
      (fun c hc' ↦ hc c fun s t hs ht hst ↦ hc' s t hs ht hst.2)
    refine ⟨u, h1, by simp [h2], fun z hz hzu ↦ ?_⟩
    rw [h.inv_rv]
    exact fun e ↦ e.2 (h3 z hz hzu)

theorem Con.ht (h : p.Con) : p.ht.Con := h.rv.tr.rv.tr

/-- Orientations of a picture. -/
inductive Sym (p : Pic α) : Pic α → Prop
  | refl : Sym p p
  | tr {q : Pic α} : Sym p q → Sym p q.tr
  | rv {q : Pic α} : Sym p q → Sym p q.rv

theorem Sym.trans {q r : Pic α} (h : p.Sym q) (h' : q.Sym r) : p.Sym r := by
  induction h' with
  | refl => exact h
  | tr _ ih => exact ih.tr
  | rv _ ih => exact ih.rv

variable (p)

/-- The first configuration. -/
def C1 : Prop :=
  p.e = true ∧ ∃ l r : α, (∀ z, p.X l ≤ p.X z) ∧ (∀ z, p.X z ≤ p.X r) ∧ p.Y l < p.Y r ∧
    (∀ z, ¬ (p.Y l < p.Y z ∧ p.Y z < p.Y r)) ∧ p.d l = true ∧ p.d r = true

/-- The second configuration. -/
def C2 : Prop :=
  p.e = false ∧ ∃ i j : α, p.X i < p.X j ∧ p.Y j < p.Y i ∧ p.d i = false ∧ p.d j = false ∧
    (∀ z, ¬ (p.X i < p.X z ∧ p.X z < p.X j ∧ p.Y j < p.Y z ∧ p.Y z < p.Y i)) ∧
    (∀ z, p.X z < p.X i → p.Y z < p.Y i) ∧ (∀ z, p.X j < p.X z → p.Y j < p.Y z)

/-- The third configuration. -/
def C3 : Prop :=
  ∃ l b a r : α, p.X l < p.X b ∧ p.X b < p.X a ∧ p.X a < p.X r ∧
    p.Y a < p.Y l ∧ p.Y l < p.Y r ∧ p.Y r < p.Y b ∧
    (∀ z, z = l ∨ z = r ∨ (p.X b ≤ p.X z ∧ p.X z ≤ p.X a)) ∧
    (∀ z, z = a ∨ z = b ∨ (p.Y l ≤ p.Y z ∧ p.Y z ≤ p.Y r)) ∧
    p.d l = false ∧ p.d r = false ∧ p.d a = true ∧ p.d b = true

/-- Some orientation shows one of the three configurations. -/
def Good : Prop := ∃ q, p.Sym q ∧ (q.C1 ∨ q.C2 ∨ q.C3)

variable {p}

theorem good_of_tr (h : p.tr.Good) : p.Good := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, (Sym.refl.tr).trans h1, h2⟩

theorem good_of_rv (h : p.rv.Good) : p.Good := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, (Sym.refl.rv).trans h1, h2⟩

/-- A connected component, with an edge, of the inversion graph on a set that contains every point
between the ends of an inversion of the set is a common interval. -/
theorem Con.component (h : p.Con) (C : α → Prop) (c d w : α) (hc : C c) (hd : C d)
    (hcd : p.Inv c d) (hw : ¬ C w)
    (hX : ∀ u v z, C u → C v → p.Inv u v → Btw p.X u v z → C z)
    (hY : ∀ u v z, C u → C v → p.Inv u v → Btw p.Y u v z → C z) : False := by
  let S : α → Prop := fun z ↦ C z ∧ Relation.ReflTransGen (fun u v ↦ C u ∧ C v ∧ p.Inv u v) c z
  have hS : ∀ u v, S u → C v → p.Inv u v → S v := fun u v hu hv huv ↦
    ⟨hv, hu.2.tail ⟨hu.1, hv, huv⟩⟩
  -- a point between the ends of an inversion is adjacent to one of them
  have adj : ∀ u v z, S u → S v → p.Inv u v → C z → (Btw p.X u v z ∨ Btw p.Y u v z) → S z := by
    intro u v z hu hv huv hz hb
    by_cases h1 : p.Inv u z
    · exact hS u z hu hz h1
    by_cases h2 : p.Inv v z
    · exact hS v z hv hz h2
    exfalso
    have e1 := h.injX u z
    have e2 := h.injY u z
    have e3 := h.injX v z
    have e4 := h.injY v z
    have e5 : u ≠ z := by rintro rfl; simp only [Btw] at hb; omega
    have e6 : v ≠ z := by rintro rfl; simp only [Btw] at hb; omega
    simp only [Inv, Btw] at *
    simp only [e5, e6, imp_false] at e1 e2 e3 e4
    omega
  have sideX : ∀ z, ¬ S z → ∀ y, Relation.ReflTransGen (fun u v ↦ C u ∧ C v ∧ p.Inv u v) c y →
      C y ∧ (p.X c < p.X z ↔ p.X y < p.X z) := by
    intro z hz y hy
    induction hy with
    | refl => exact ⟨hc, Iff.rfl⟩
    | @tail u v huv' huv ih =>
      refine ⟨huv.2.1, ih.2.trans ?_⟩
      have su : S u := ⟨ih.1, huv'⟩
      have sv := hS u v su huv.2.1 huv.2.2
      have e1 : p.X u ≠ p.X z := fun e ↦ hz (h.injX _ _ e ▸ su)
      have e2 : p.X v ≠ p.X z := fun e ↦ hz (h.injX _ _ e ▸ sv)
      have e3 : ¬ Btw p.X u v z := fun hb ↦
        hz (adj u v z su sv huv.2.2 (hX u v z su.1 sv.1 huv.2.2 hb) (Or.inl hb))
      simp only [Btw] at e3
      omega
  have sideY : ∀ z, ¬ S z → ∀ y, Relation.ReflTransGen (fun u v ↦ C u ∧ C v ∧ p.Inv u v) c y →
      C y ∧ (p.Y c < p.Y z ↔ p.Y y < p.Y z) := by
    intro z hz y hy
    induction hy with
    | refl => exact ⟨hc, Iff.rfl⟩
    | @tail u v huv' huv ih =>
      refine ⟨huv.2.1, ih.2.trans ?_⟩
      have su : S u := ⟨ih.1, huv'⟩
      have sv := hS u v su huv.2.1 huv.2.2
      have e1 : p.Y u ≠ p.Y z := fun e ↦ hz (h.injY _ _ e ▸ su)
      have e2 : p.Y v ≠ p.Y z := fun e ↦ hz (h.injY _ _ e ▸ sv)
      have e3 : ¬ Btw p.Y u v z := fun hb ↦
        hz (adj u v z su sv huv.2.2 (hY u v z su.1 sv.1 huv.2.2 hb) (Or.inr hb))
      simp only [Btw] at e3
      omega
  have sc : S c := ⟨hc, Relation.ReflTransGen.refl⟩
  refine h.simple S c d w sc (hS c d sc hd hcd) ?_ (fun hw' ↦ hw hw'.1) ?_ ?_
  · rintro rfl; simp only [Inv] at hcd; omega
  · intro u v z hu hv h1 h2
    by_contra hz
    have k1 := (sideX z hz u hu.2).2
    have k2 := (sideX z hz v hv.2).2
    omega
  · intro u v z hu hv h1 h2
    by_contra hz
    have k1 := (sideY z hz u hu.2).2
    have k2 := (sideY z hz v hv.2).2
    omega

end Pic

theorem exMin {α : Type} [Fintype α] (S : α → Prop) (hS : ∃ x, S x) (f : α → ℤ) :
    ∃ x, S x ∧ ∀ y, S y → f x ≤ f y := by
  classical
  obtain ⟨x₀, h₀⟩ := hS
  obtain ⟨x, hx, h⟩ := Finset.exists_min_image (Finset.univ.filter S) f ⟨x₀, by simp [h₀]⟩
  exact ⟨x, by simpa using hx, fun y hy ↦ h y (by simp [hy])⟩

theorem exMax {α : Type} [Fintype α] (S : α → Prop) (hS : ∃ x, S x) (f : α → ℤ) :
    ∃ x, S x ∧ ∀ y, S y → f y ≤ f x := by
  obtain ⟨x, hx, h⟩ := exMin S hS (fun x ↦ -f x)
  exact ⟨x, hx, fun y hy ↦ by have := h y hy; omega⟩

end Geometry
end RemovableCircuits
end GraphPuzzles
