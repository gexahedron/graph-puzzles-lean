module

public import GraphPuzzles.RemovableCircuits.RootedDefs

@[expose] public section

/-!
# The local operation: the slot map and one Hamilton circuit

The facts about an inner digon reduction that concern one of the two circuits only.  They are
stated for a link map `p` with the digon link `(i, a) — (j, b)` and are used for `P` and for `Q`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Lift

open MarkedPair

variable {S S' : Type} [DecidableEq S]

/-- The map `f` identifies `i` with `j` and nothing else. -/
structure FData (f : S → S') (i j : S) : Prop where
  hij : i ≠ j
  surj : Function.Surjective f
  fij : f i = f j
  inj : ∀ s t, f s = f t → s = t ∨ (s = i ∧ t = j) ∨ (s = j ∧ t = i)

/-- The slot `x` is not an end of the digon link `(i, a) — (j, b)`. -/
def Ext (i j : S) (a b : Bool) (x : S × Bool) : Prop := x ≠ (i, a) ∧ x ≠ (j, b)

theorem slotMap_i (f : S → S') (i j : S) (t : Bool) : slotMap f i j (i, t) = (f i, false) := by
  simp [slotMap]

theorem slotMap_j {f : S → S'} {i j : S} (F : FData f i j) (t : Bool) :
    slotMap f i j (j, t) = (f i, true) := by
  simp [slotMap, F.hij.symm]

theorem slotMap_other (f : S → S') {i j s : S} (hi : s ≠ i) (hj : s ≠ j) (t : Bool) :
    slotMap f i j (s, t) = (f s, t) := by
  simp [slotMap, hi, hj]

namespace FData

variable {f : S → S'} {i j : S} (F : FData f i j)
include F

omit [DecidableEq S] in
theorem f_ne {s : S} (hi : s ≠ i) (hj : s ≠ j) : f s ≠ f i := by
  intro h
  rcases F.inj _ _ h with h | h | h
  · exact hi h
  · exact hi h.1
  · exact hj h.1

omit [DecidableEq S] in
theorem f_inj_other {s t : S} (hi : s ≠ i) (hj : s ≠ j) (h : f s = f t) : s = t := by
  rcases F.inj _ _ h with h | h | h
  · exact h
  · exact absurd h.1 hi
  · exact absurd h.1 hj

/-- Two slots with the same image lie at the same site, and are equal outside the digon. -/
theorem fibre {x y : S × Bool} (h : slotMap f i j x = slotMap f i j y) :
    x = y ∨ y = flipSlot x := by
  have key : ∀ (s : S) (t t' : Bool), ((s, t) : S × Bool) = (s, t') ∨
      ((s, t') : S × Bool) = flipSlot (s, t) := by
    intro s t t'
    cases t <;> cases t' <;> simp [flipSlot]
  obtain ⟨s, t⟩ := x
  obtain ⟨s', t'⟩ := y
  by_cases hi : s = i
  · subst hi
    by_cases hi' : s' = s
    · subst hi'; exact key _ _ _
    · by_cases hj' : s' = j
      · subst hj'; rw [slotMap_i, slotMap_j F] at h; simp at h
      · rw [slotMap_i, slotMap_other f hi' hj'] at h
        exact absurd (congrArg Prod.fst h).symm (F.f_ne hi' hj')
  · by_cases hj : s = j
    · subst hj
      by_cases hi' : s' = i
      · subst hi'; rw [slotMap_i, slotMap_j F] at h; simp at h
      · by_cases hj' : s' = s
        · subst hj'; exact key _ _ _
        · rw [slotMap_j F, slotMap_other f hi' hj'] at h
          exact absurd (congrArg Prod.fst h).symm (F.f_ne hi' hj')
    · by_cases hi' : s' = i
      · subst hi'; rw [slotMap_i, slotMap_other f hi hj] at h
        exact absurd (congrArg Prod.fst h) (F.f_ne hi hj)
      · by_cases hj' : s' = j
        · subst hj'; rw [slotMap_j F, slotMap_other f hi hj] at h
          exact absurd (congrArg Prod.fst h) (F.f_ne hi hj)
        · rw [slotMap_other f hi hj, slotMap_other f hi' hj'] at h
          have h1 := F.f_inj_other hi hj (congrArg Prod.fst h)
          have h2 := congrArg Prod.snd h
          left
          simp only at h1 h2
          rw [h1, h2]

omit [DecidableEq S] in
theorem ext_i {a : Bool} (b : Bool) : Ext i j a b (i, !a) := by
  refine ⟨by simp, fun h ↦ F.hij (congrArg Prod.fst h)⟩

omit [DecidableEq S] in
theorem ext_j (a : Bool) {b : Bool} : Ext i j a b (j, !b) := by
  refine ⟨fun h ↦ F.hij (congrArg Prod.fst h).symm, by simp⟩

theorem ext_surj (a b : Bool) (y : S' × Bool) : ∃ x, Ext i j a b x ∧ slotMap f i j x = y := by
  obtain ⟨s', t⟩ := y
  obtain ⟨s, rfl⟩ := F.surj s'
  by_cases h : f s = f i
  · cases t
    · exact ⟨_, F.ext_i b, by rw [slotMap_i, h]⟩
    · exact ⟨_, F.ext_j a, by rw [slotMap_j F, h]⟩
  · have hi : s ≠ i := fun e ↦ h (by rw [e])
    have hj : s ≠ j := fun e ↦ h (by rw [e, F.fij])
    exact ⟨(s, t), ⟨fun e ↦ hi (congrArg Prod.fst e), fun e ↦ hj (congrArg Prod.fst e)⟩,
      slotMap_other f hi hj t⟩

theorem ext_inj {a b : Bool} {x y : S × Bool} (hx : Ext i j a b x) (hy : Ext i j a b y)
    (h : slotMap f i j x = slotMap f i j y) : x = y := by
  rcases F.fibre h with e | e
  · exact e
  · exfalso
    obtain ⟨s, t⟩ := x
    subst e
    have hs : s = i ∨ s = j := by
      by_contra hs
      push Not at hs
      simp [flipSlot, slotMap_other f hs.1 hs.2] at h
    rcases hs with rfl | rfl
    · have h1 := hx.1
      have h2 := hy.1
      cases t <;> cases a <;> simp [flipSlot] at h1 h2
    · have h1 := hx.2
      have h2 := hy.2
      cases t <;> cases b <;> simp [flipSlot] at h1 h2

/-- A heavy edge becomes a heavy edge or is contracted. -/
theorem map_flip (x : S × Bool) : slotMap f i j (flipSlot x) = slotMap f i j x ∨
    slotMap f i j (flipSlot x) = flipSlot (slotMap f i j x) := by
  obtain ⟨s, t⟩ := x
  by_cases hi : s = i
  · subst hi; left; simp [flipSlot, slotMap_i]
  · by_cases hj : s = j
    · subst hj; left; simp [flipSlot, slotMap_j F]
    · right; simp [flipSlot, slotMap_other f hi hj]

theorem card [Fintype S] [Fintype S'] : Fintype.card S' + 1 = Fintype.card S := by
  classical
  have e : Function.Bijective (fun s : {s : S // s ≠ j} ↦ f s.1) := by
    constructor
    · rintro ⟨s, hs⟩ ⟨t, ht⟩ h
      rcases F.inj _ _ h with h | h | h
      · exact Subtype.ext h
      · exact absurd h.2 ht
      · exact absurd h.1 hs
    · intro y
      obtain ⟨s, rfl⟩ := F.surj y
      by_cases hs : s = j
      · exact ⟨⟨i, F.hij⟩, by rw [hs]; exact F.fij⟩
      · exact ⟨⟨s, hs⟩, rfl⟩
  rw [← Fintype.card_of_bijective e, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

end FData

/-- One link map before and after the reduction. -/
structure LData (f : S → S') (i j : S) (a b : Bool) (p : S × Bool → S × Bool)
    (p' : S' × Bool → S' × Bool) : Prop where
  invol : ∀ x, p (p x) = x
  ne : ∀ x, p x ≠ x
  link : p (i, a) = (j, b)
  map : ∀ x, Ext i j a b x → p' (slotMap f i j x) = slotMap f i j (p x)

namespace LData

variable {f : S → S'} {i j : S} {a b : Bool} {p : S × Bool → S × Bool}
  {p' : S' × Bool → S' × Bool} (F : FData f i j) (L : LData f i j a b p p')

include L in
theorem link' : p (j, b) = (i, a) := by rw [← L.link, L.invol]

include L in
theorem ext_p {x : S × Bool} (h : Ext i j a b x) : Ext i j a b (p x) := by
  refine ⟨fun e ↦ h.2 ?_, fun e ↦ h.1 ?_⟩
  · rw [← L.invol x, e, L.link]
  · rw [← L.invol x, e, L.link']

include F L

theorem invol' (y : S' × Bool) : p' (p' y) = y := by
  obtain ⟨x, hx, rfl⟩ := F.ext_surj a b y
  rw [L.map x hx, L.map _ (L.ext_p hx), L.invol]

theorem ne' (y : S' × Bool) : p' y ≠ y := by
  obtain ⟨x, hx, rfl⟩ := F.ext_surj a b y
  rw [L.map x hx]
  exact fun h ↦ L.ne x (F.ext_inj (L.ext_p hx) hx h)

/-- The Hamilton circuit shortens. -/
theorem ham' (h : ∀ x y, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = p a) x y)
    (y z : S' × Bool) : Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = p' a) y z := by
  obtain ⟨x, -, rfl⟩ := F.ext_surj a b y
  obtain ⟨w, -, rfl⟩ := F.ext_surj a b z
  have := h x w
  induction this with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    rcases huv with rfl | rfl
    · rcases F.map_flip u with e | e
      · rw [e]; exact ih
      · exact ih.tail (Or.inl e)
    · by_cases hu : Ext i j a b u
      · exact ih.tail (Or.inr (L.map u hu).symm)
      · have hu' : u = (i, a) ∨ u = (j, b) := by
          unfold Ext at hu; tauto
        rcases hu' with rfl | rfl
        · refine ih.tail (Or.inl ?_)
          rw [L.link, slotMap_i, slotMap_j F]; rfl
        · refine ih.tail (Or.inl ?_)
          rw [L.link', slotMap_i, slotMap_j F]; rfl

/-- A colouring that is constant along the remaining links of `M` gives one that is constant
along the remaining links of `M'`. -/
theorem resp {I' : S' × Bool → Bool} (hI' : ∀ y, I' (p' y) = I' y)
    {c : S × Bool → Bool} {c' : S' × Bool → Bool}
    (hc : ∀ x, Ext i j a b x → I' (slotMap f i j x) = false → c' (slotMap f i j x) = c x)
    (x₀ : Option (S × Bool))
    (h : ∀ x, Ext i j a b x → some x ≠ x₀ → some (p x) ≠ x₀ → I' (slotMap f i j x) = false →
      c (p x) = c x) (y : S' × Bool) (h1 : some y ≠ x₀.map (slotMap f i j))
    (h2 : some (p' y) ≠ x₀.map (slotMap f i j)) (hy : I' y = false) : c' (p' y) = c' y := by
  obtain ⟨x, hx, rfl⟩ := F.ext_surj a b y
  have hy' := hI' (slotMap f i j x)
  rw [L.map x hx] at h2 hy' ⊢
  rw [hc x hx hy, hc _ (L.ext_p hx) (hy'.trans hy)]
  refine h x hx ?_ ?_ hy
  · rintro rfl; exact h1 rfl
  · intro e; apply h2; rw [← e]; rfl

end LData

/-- The new link set for one of the circuits: the digon link is chosen according to `g`, every
other link according to the old choice. -/
def newIn (f : S → S') (i j : S) (a b g : Bool) (I' : S' × Bool → Bool) (x : S × Bool) : Bool :=
  if x = (i, a) ∨ x = (j, b) then g else I' (slotMap f i j x)

theorem newIn_ext {f : S → S'} {i j : S} {a b g : Bool} {I' : S' × Bool → Bool} {x : S × Bool}
    (h : Ext i j a b x) : newIn f i j a b g I' x = I' (slotMap f i j x) := by
  have : ¬ (x = (i, a) ∨ x = (j, b)) := by unfold Ext at h; tauto
  simp [newIn, this]

theorem newIn_i (f : S → S') (i j : S) (a b g : Bool) (I' : S' × Bool → Bool) :
    newIn f i j a b g I' (i, a) = g := by simp [newIn]

theorem newIn_j (f : S → S') (i j : S) (a b g : Bool) (I' : S' × Bool → Bool) :
    newIn f i j a b g I' (j, b) = g := by simp [newIn]

theorem newIn_i' {f : S → S'} {i j : S} (F : FData f i j) (a b g : Bool) (I' : S' × Bool → Bool)
    (t : Bool) : newIn f i j a b g I' (i, t) = if t = a then g else I' (f i, false) := by
  by_cases h : t = a
  · subst h; simp [newIn]
  · simp [newIn, h, F.hij, slotMap_i]

theorem newIn_j' {f : S → S'} {i j : S} (F : FData f i j) (a b g : Bool) (I' : S' × Bool → Bool)
    (t : Bool) : newIn f i j a b g I' (j, t) = if t = b then g else I' (f i, true) := by
  by_cases h : t = b
  · subst h; simp [newIn]
  · simp [newIn, h, F.hij.symm, slotMap_j F]

theorem newIn_other (f : S → S') {i j s : S} (hi : s ≠ i) (hj : s ≠ j) (a b g : Bool)
    (I' : S' × Bool → Bool) (t : Bool) : newIn f i j a b g I' (s, t) = I' (f s, t) := by
  simp [newIn, hi, hj, slotMap_other f hi hj]

theorem newIn_sym {f : S → S'} {i j : S} {a b : Bool} {p : S × Bool → S × Bool}
    {p' : S' × Bool → S' × Bool} (L : LData f i j a b p p') (g : Bool)
    {I' : S' × Bool → Bool} (hI' : ∀ y, I' (p' y) = I' y) (x : S × Bool) :
    newIn f i j a b g I' (p x) = newIn f i j a b g I' x := by
  by_cases hx : Ext i j a b x
  · rw [newIn_ext hx, newIn_ext (L.ext_p hx), ← L.map x hx, hI']
  · have hx' : x = (i, a) ∨ x = (j, b) := by unfold Ext at hx; tauto
    rcases hx' with rfl | rfl
    · rw [L.link, newIn_i, newIn_j]
    · rw [L.link', newIn_i, newIn_j]

/-- Two slots with the same image are joined by a path of heavy edges. -/
theorem fibre_path {f : S → S'} {i j : S} (F : FData f i j) {R : S × Bool → S × Bool → Prop}
    (hR : ∀ x, R x (flipSlot x)) {x y : S × Bool} (h : slotMap f i j x = slotMap f i j y) :
    Relation.ReflTransGen R x y := by
  rcases F.fibre h with rfl | rfl
  · exact .refl
  · exact .single (hR x)

end Lift
end RemovableCircuits
end GraphPuzzles
