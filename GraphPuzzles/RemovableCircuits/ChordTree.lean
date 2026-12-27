module

public import GraphPuzzles.RemovableCircuits.ChordCover
public import GraphPuzzles.RemovableCircuits.LiftMain

@[expose] public section

/-!
# A Hamilton circuit of light edges: contraction of a triangle

For a marked pair whose light links form one circuit, `Sep M s w` says that `w` is the colouring
of the light circuit that changes exactly at the two slots of the site `s`; it is recorded at
every slot by the colour of the link of `P` there.  Two sites cross (`Crs`) if the colouring of
the first separates the slots of the second.  Contracting a triangle deletes a leaf of the graph
of crossing sites and keeps the light circuit.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Chord

open MarkedPair

/-- The colouring `w` of the links of `P`, continued to the links of `Q`, changes along the light
circuit exactly at the slots of `s`. -/
structure Sep {S : Type} [DecidableEq S] (M : MarkedPair S) (s : S) (w : S × Bool → Bool) :
    Prop where
  p : ∀ x, w (M.p x) = w x
  q : ∀ x, xor (w (M.q x)) (decide ((M.q x).1 = s)) = xor (w x) (decide (x.1 = s))

/-- The chords `s` and `t` of the light circuit cross. -/
def Crs {S : Type} [DecidableEq S] (M : MarkedPair S) (s t : S) : Prop :=
  s ≠ t ∧ ∃ w, Sep M s w ∧ w (t, false) ≠ w (t, true)

theorem sep_unique {S : Type} [DecidableEq S] {M : MarkedPair S} (hL : Light M) {s : S}
    {w v : S × Bool → Bool} (hw : Sep M s w) (hv : Sep M s v) (x y : S × Bool) :
    w x ≠ w y ↔ v x ≠ v y := by
  have := hL.conn (fun x ↦ xor (w x) (v x)) (fun x ↦ by simp only [hw.p, hv.p]) (fun x ↦ by
    have h1 := hw.q x
    have h2 := hv.q x
    revert h1 h2
    generalize w (M.q x) = a1; generalize v (M.q x) = a2
    generalize decide ((M.q x).1 = s) = a3; generalize decide (x.1 = s) = a4
    generalize w x = a5; generalize v x = a6
    revert a1 a2 a3 a4 a5 a6; decide) x y
  revert this
  generalize w x = a1; generalize v x = a2; generalize w y = a3; generalize v y = a4
  revert a1 a2 a3 a4; decide

theorem crs_iff {S : Type} [DecidableEq S] {M : MarkedPair S} (hL : Light M) {s : S}
    {w : S × Bool → Bool} (hw : Sep M s w) (t : S) :
    Crs M s t ↔ s ≠ t ∧ w (t, false) ≠ w (t, true) := by
  constructor
  · rintro ⟨h, v, hv, k⟩
    exact ⟨h, (sep_unique hL hw hv _ _).mpr k⟩
  · rintro ⟨h, k⟩
    exact ⟨h, w, hw, k⟩

/-- The light links form one circuit, and it can be cut at every site. -/
structure Good {S : Type} [DecidableEq S] (M : MarkedPair S) : Prop where
  light : Light M
  sep : ∀ s, ∃ w, Sep M s w

/-- The contraction of a triangle.  The slots `(β, h)`, `(μ, e)`, `(β, !h)` are consecutive on the
light circuit; the site `β` is merged into `μ`. -/
structure Tri {S S' : Type} (M : MarkedPair S) (M' : MarkedPair S')
    (φ : S × Bool → S' × Bool) (f : S → S') (μ β : S) (e h τ : Bool) : Prop where
  ne : μ ≠ β
  p : M.p (μ, e) = (β, h)
  q : M.q (μ, e) = (β, !h)
  mapP : ∀ x, x ≠ (μ, e) → x ≠ (β, h) → M'.p (φ x) = φ (M.p x)
  mapQ : ∀ x, x ≠ (μ, e) → x ≠ (β, !h) → M'.q (φ x) = φ (M.q x)
  φμ : ∀ t, φ (μ, t) = (f μ, !τ)
  φβ : ∀ t, φ (β, t) = (f μ, τ)
  φo : ∀ s, s ≠ μ → s ≠ β → ∀ t, φ (s, t) = (f s, t)
  inj : ∀ s t, s ≠ β → t ≠ β → f s = f t → s = t
  surj : ∀ s', ∃ s, s ≠ β ∧ f s = s'

namespace Tri

variable {S S' : Type} [DecidableEq S] [DecidableEq S'] {M : MarkedPair S} {M' : MarkedPair S'}
  {φ : S × Bool → S' × Bool} {f : S → S'} {μ β : S} {e h τ : Bool}
  (T : Tri M M' φ f μ β e h τ)
include T

omit [DecidableEq S] [DecidableEq S'] in
theorem slots (y : S' × Bool) : y = φ (β, true) ∨ y = φ (μ, !e) ∨
    ∃ s t, s ≠ μ ∧ s ≠ β ∧ y = φ (s, t) := by
  obtain ⟨s', t⟩ := y
  obtain ⟨s, hs, rfl⟩ := T.surj s'
  by_cases hm : s = μ
  · subst hm
    rw [T.φβ, T.φμ]
    cases t <;> cases τ <;> simp
  · exact Or.inr (Or.inr ⟨s, t, hm, hs, (T.φo s hm hs t).symm⟩)

omit [DecidableEq S] [DecidableEq S'] in
theorem φββ (t t' : Bool) : φ (β, t) = φ (β, t') := by rw [T.φβ, T.φβ]

omit [DecidableEq S'] in
/-- The light circuit survives. -/
theorem light (hL : Light M) (hM' : M'.IsValid) : Light M' := by
  refine ⟨hM'.p_invol, hM'.q_invol, hM'.p_ne, hM'.q_ne, fun d h1 h2 ↦ ?_⟩
  let D : S × Bool → Bool := fun x ↦ if x = (μ, e) then d (φ (β, h)) else d (φ x)
  have Do : ∀ x, x ≠ (μ, e) → D x = d (φ x) := fun x hx ↦ by simp [D, hx]
  have Dm : D (μ, e) = d (φ (β, h)) := by simp [D]
  have hb : ∀ t, ((β, t) : S × Bool) ≠ (μ, e) := fun t k ↦ T.ne (congrArg Prod.fst k).symm
  have k := hL.conn D (fun x ↦ ?_) (fun x ↦ ?_)
  · have im : ∀ y, ∃ x, d y = D x := by
      intro y
      rcases T.slots y with rfl | rfl | ⟨s, t, hm, -, rfl⟩
      · exact ⟨_, (Do _ (hb _)).symm⟩
      · exact ⟨_, (Do _ (by simp)).symm⟩
      · exact ⟨(s, t), (Do _ fun k ↦ hm (congrArg Prod.fst k)).symm⟩
    intro x y
    obtain ⟨x', hx⟩ := im x
    obtain ⟨y', hy⟩ := im y
    rw [hx, hy]; exact k _ _
  · by_cases hx : x = (μ, e)
    · rw [hx, T.p, Dm, Do _ (hb _)]
    · by_cases hx' : x = (β, h)
      · rw [hx', ← T.p, hL.p_invol, T.p, Dm, Do _ (hb _)]
      · have : M.p x ≠ (μ, e) := fun k ↦ hx' (by rw [← hL.p_invol x, k, T.p])
        rw [Do _ hx, Do _ this, ← T.mapP x hx hx', h1]
  · by_cases hx : x = (μ, e)
    · rw [hx, T.q, Dm, Do _ (hb _), T.φββ]
    · by_cases hx' : x = (β, !h)
      · rw [hx', ← T.q, hL.q_invol, T.q, Dm, Do _ (hb _), T.φββ]
      · have : M.q x ≠ (μ, e) := fun k ↦ hx' (by rw [← hL.q_invol x, k, T.q])
        rw [Do _ hx, Do _ this, ← T.mapQ x hx hx', h2]

/-- A colouring that cuts at a site other than `β` descends. -/
theorem descend (hL : Light M) {s : S} (hs : s ≠ β) {w : S × Bool → Bool} (hw : Sep M s w) :
    ∃ w' : S' × Bool → Bool, Sep M' (f s) w' ∧ (∀ t, w' (φ (β, t)) = w (β, !h)) ∧
      (∀ t, w' (φ (μ, t)) = w (μ, !e)) ∧
      ∀ u t, u ≠ μ → u ≠ β → w' (φ (u, t)) = w (u, t) := by
  choose g hg1 hg2 using T.surj
  have gf : ∀ u, u ≠ β → g (f u) = u := fun u hu ↦ T.inj _ _ (hg1 _) hu (hg2 _)
  let w' : S' × Bool → Bool := fun y ↦
    if y.1 = f μ then (if y.2 = τ then w (β, !h) else w (μ, !e)) else w (g y.1, y.2)
  have w1 : ∀ t, w' (φ (β, t)) = w (β, !h) := fun t ↦ by simp [w', T.φβ]
  have w2 : ∀ t, w' (φ (μ, t)) = w (μ, !e) := fun t ↦ by simp [w', T.φμ]
  have w3 : ∀ u t, u ≠ μ → u ≠ β → w' (φ (u, t)) = w (u, t) := fun u t h1 h2 ↦ by
    have : f u ≠ f μ := fun k ↦ h1 (T.inj _ _ h2 T.ne k)
    simp [w', T.φo u h1 h2, this, gf u h2]
  refine ⟨w', ⟨?_, ?_⟩, w1, w2, w3⟩
  · -- the values at the slots that keep their link of `P`
    have val : ∀ x, x ≠ (μ, e) → x ≠ (β, h) → w' (φ x) = w x := by
      rintro ⟨u, t⟩ h1 h2
      by_cases hm : u = μ
      · subst hm
        have : t = !e := by cases t <;> cases e <;> simp_all
        rw [w2, this]
      · by_cases hb : u = β
        · subst hb
          have : t = !h := by cases t <;> cases h <;> simp_all
          rw [w1, this]
        · exact w3 u t hm hb
    have main : ∀ x, x ≠ (μ, e) → x ≠ (β, h) → w' (M'.p (φ x)) = w' (φ x) := by
      intro x h1 h2
      rw [T.mapP x h1 h2, val x h1 h2, val _ ?_ ?_, hw.p]
      · exact fun k ↦ h2 (by rw [← hL.p_invol x, k, T.p])
      · exact fun k ↦ h1 (by rw [← hL.p_invol x, k, ← T.p, hL.p_invol])
    intro y
    rcases T.slots y with rfl | rfl | ⟨u, t, hm, hb, rfl⟩
    · rw [T.φββ true (!h)]
      exact main _ (fun k ↦ T.ne (congrArg Prod.fst k).symm) (by simp)
    · exact main _ (by simp) (fun k ↦ T.ne (congrArg Prod.fst k))
    · exact main _ (fun k ↦ hm (congrArg Prod.fst k)) (fun k ↦ hb (congrArg Prod.fst k))
  · have hf : ∀ u, u ≠ β → decide (f u = f s) = decide (u = s) := fun u hu ↦
      decide_eq_decide.mpr ⟨T.inj _ _ hu hs, congrArg f⟩
    have e1 : w (β, h) = w (μ, e) := by rw [← T.p, hw.p]
    have e2 := hw.q (μ, e)
    rw [T.q] at e2
    have val : ∀ x, x ≠ (μ, e) → x ≠ (β, !h) →
        xor (w' (φ x)) (decide ((φ x).1 = f s)) = xor (w x) (decide (x.1 = s)) := by
      rintro ⟨u, t⟩ h1 h2
      by_cases hm : u = μ
      · subst hm
        have : t = !e := by cases t <;> cases e <;> simp_all
        rw [w2, this, T.φμ, hf _ T.ne]
      · by_cases hb : u = β
        · subst hb
          have : t = h := by cases t <;> cases h <;> simp_all
          rw [w1, this, T.φβ, hf _ T.ne, e1]
          have h0 : decide (u = s) = false := by simpa using fun k ↦ hs k.symm
          simp only [h0, Bool.xor_false] at e2 ⊢
          rw [e2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · rw [w3 u t hm hb, T.φo u hm hb, hf _ hb]
    have main : ∀ x, x ≠ (μ, e) → x ≠ (β, !h) →
        xor (w' (M'.q (φ x))) (decide ((M'.q (φ x)).1 = f s)) =
          xor (w' (φ x)) (decide ((φ x).1 = f s)) := by
      intro x h1 h2
      rw [T.mapQ x h1 h2, val x h1 h2, val _ ?_ ?_, hw.q]
      · exact fun k ↦ h2 (by rw [← hL.q_invol x, k, T.q])
      · exact fun k ↦ h1 (by rw [← hL.q_invol x, k, ← T.q, hL.q_invol])
    intro y
    rcases T.slots y with rfl | rfl | ⟨u, t, hm, hb, rfl⟩
    · rw [T.φββ true h]
      exact main _ (fun k ↦ T.ne (congrArg Prod.fst k).symm) (by simp)
    · exact main _ (by simp) (fun k ↦ T.ne (congrArg Prod.fst k))
    · exact main _ (fun k ↦ hm (congrArg Prod.fst k)) (fun k ↦ hb (congrArg Prod.fst k))

theorem good (hM : Good M) (hM' : M'.IsValid) : Good M' := by
  refine ⟨T.light hM.light hM', fun s' ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := T.surj s'
  obtain ⟨w, hw⟩ := hM.sep s
  obtain ⟨w', hw', -⟩ := T.descend hM.light hs hw
  exact ⟨w', hw'⟩

/-- Crossings of the remaining sites are kept. -/
theorem crs_other (hM : Good M) (hM' : M'.IsValid) {s t : S} (hs : s ≠ β) (ht : t ≠ β) :
    Crs M s t ↔ Crs M' (f s) (f t) := by
  obtain ⟨w, hw⟩ := hM.sep s
  obtain ⟨w', hw', w1, w2, w3⟩ := T.descend hM.light hs hw
  rw [crs_iff hM.light hw, crs_iff (T.light hM.light hM') hw']
  have h1 : s ≠ t ↔ f s ≠ f t := not_congr ⟨congrArg f, T.inj _ _ hs ht⟩
  rw [← h1]
  refine and_congr_right fun hst ↦ ?_
  by_cases hm : t = μ
  · subst hm
    have e2 := hw.q (t, e)
    rw [T.q] at e2
    have a1 : decide (β = s) = false := by simpa using fun k ↦ hs k.symm
    have a2 : decide (t = s) = false := by simpa using fun k ↦ hst k.symm
    simp only [a1, a2, Bool.xor_false] at e2
    have b1 := w1 true
    have b2 := w2 true
    rw [T.φβ, e2] at b1
    rw [T.φμ] at b2
    clear w1 w2 w3 e2
    cases τ <;> cases e <;> simp_all [ne_comm]
  · rw [← T.φo t hm ht, ← T.φo t hm ht, w3 t _ hm ht, w3 t _ hm ht]

omit [DecidableEq S'] in
/-- The site `β` crosses `μ` and no other site. -/
theorem crs_left (hM : Good M) (t : S) : Crs M β t ↔ t = μ := by
  have hw : Sep M β fun x ↦ decide (x = (μ, e) ∨ x = (β, h)) := by
    constructor
    · intro x
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · rintro (k | k)
        · right; rw [← hM.light.p_invol x, k, T.p]
        · left; rw [← hM.light.p_invol x, k, ← T.p, hM.light.p_invol]
      · rintro (k | k)
        · right; rw [k, T.p]
        · left; rw [k, ← T.p, hM.light.p_invol]
    · have k0 : ∀ x : S × Bool, xor (decide (x = (μ, e) ∨ x = (β, h))) (decide (x.1 = β)) =
          decide (x = (μ, e) ∨ x = (β, !h)) := by
        rintro ⟨u, t⟩
        by_cases hb : u = β
        · subst hb
          have := T.ne.symm
          cases t <;> cases h <;> simp [this]
        · simp [hb]
      intro x
      rw [k0, k0]
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · rintro (k | k)
        · right; rw [← hM.light.q_invol x, k, T.q]
        · left; rw [← hM.light.q_invol x, k, ← T.q, hM.light.q_invol]
      · rintro (k | k)
        · right; rw [k, T.q]
        · left; rw [k, ← T.q, hM.light.q_invol]
  rw [crs_iff hM.light hw]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hm
    apply h2
    simp [hm, h1.symm]
  · rintro rfl
    refine ⟨T.ne.symm, ?_⟩
    cases e <;> simp [T.ne]

omit [DecidableEq S'] in
theorem crs_right (hM : Good M) (s : S) : Crs M s β ↔ s = μ := by
  obtain ⟨w, hw⟩ := hM.sep s
  rw [crs_iff hM.light hw]
  have e1 : w (β, h) = w (μ, e) := by rw [← T.p, hw.p]
  have e2 := hw.q (μ, e)
  rw [T.q] at e2
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hm
    have a1 : decide (β = s) = false := by simpa using fun k ↦ h1 k.symm
    have a2 : decide (μ = s) = false := by simpa using fun k ↦ hm k.symm
    simp only [a1, a2, Bool.xor_false] at e2
    apply h2
    cases h
    · exact e1.trans e2.symm
    · exact e2.trans e1.symm
  · rintro rfl
    refine ⟨T.ne, fun k ↦ ?_⟩
    have a1 : decide (β = s) = false := by simpa using T.ne.symm
    have k' : w (β, !h) = w (β, h) := by cases h <;> simp [k]
    simp [a1, k', e1] at e2

end Tri

/-! ## The tree -/

open scoped Classical in
/-- A symmetric relation without loops is a tree: it is connected, and the number of its ordered
adjacent pairs is `2 * (|S| - 1)`. -/
def TreeLike {S : Type} [Fintype S] (R : S → S → Prop) : Prop :=
  (∀ col : S → Bool, (∀ i j, R i j → col i = col j) → ∀ i j, col i = col j) ∧
    (Finset.univ.filter fun p : S × S ↦ R p.1 p.2).card + 2 = 2 * Fintype.card S

/-- Adding a leaf `β` at `μ` to a tree gives a tree. -/
theorem treeLike_leaf {S S' : Type} [Fintype S] [Fintype S'] {R : S → S → Prop}
    {R' : S' → S' → Prop} {f : S → S'} {μ β : S} (hne : μ ≠ β)
    (inj : ∀ s t, s ≠ β → t ≠ β → f s = f t → s = t) (surj : ∀ s', ∃ s, s ≠ β ∧ f s = s')
    (hcard : Fintype.card S' + 1 = Fintype.card S)
    (h1 : ∀ s t, s ≠ β → t ≠ β → (R s t ↔ R' (f s) (f t))) (h2 : ∀ t, R β t ↔ t = μ)
    (h3 : ∀ s, R s β ↔ s = μ) (h : TreeLike R') : TreeLike R := by
  classical
  choose g hg1 hg2 using surj
  have gf : ∀ u, u ≠ β → g (f u) = u := fun u hu ↦ inj _ _ (hg1 _) hu (hg2 _)
  have gi : Function.Injective g := fun a b k ↦ by rw [← hg2 a, k, hg2]
  constructor
  · intro col hc
    have k := h.1 (fun s ↦ col (g s)) fun i j hij ↦
      hc _ _ ((h1 _ _ (hg1 i) (hg1 j)).mpr (by rwa [hg2, hg2]))
    have k' : ∀ s, col s = col μ := by
      intro s
      by_cases hs : s = β
      · rw [hs]; exact hc _ _ ((h2 μ).mpr rfl)
      · have := k (f s) (f μ)
        rwa [gf s hs, gf μ hne] at this
    intro i j
    rw [k' i, k' j]
  · have hF : (Finset.univ.filter fun p : S × S ↦ R p.1 p.2) =
        insert (β, μ) (insert (μ, β)
          ((Finset.univ.filter fun p : S' × S' ↦ R' p.1 p.2).image (Prod.map g g))) := by
      ext ⟨s, t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      by_cases hs : s = β
      · subst hs
        rw [h2]
        refine ⟨fun k ↦ Or.inl ⟨rfl, k⟩, ?_⟩
        rintro (k | k | ⟨a, b, -, k, -⟩)
        · exact k.2
        · exact absurd k.1.symm hne
        · exact absurd k (hg1 a)
      · by_cases ht : t = β
        · subst ht
          rw [h3]
          refine ⟨fun k ↦ Or.inr (Or.inl ⟨k, rfl⟩), ?_⟩
          rintro (k | k | ⟨a, b, -, -, k⟩)
          · exact absurd k.1 hs
          · exact k.1
          · exact absurd k (hg1 b)
        · rw [h1 s t hs ht]
          refine ⟨fun k ↦ Or.inr (Or.inr ⟨f s, f t, k, gf s hs, gf t ht⟩), ?_⟩
          rintro (k | k | ⟨a, b, k, rfl, rfl⟩)
          · exact absurd k.1 hs
          · exact absurd k.2 ht
          · rwa [hg2, hg2]
    have n1 : (μ, β) ∉ (Finset.univ.filter fun p : S' × S' ↦ R' p.1 p.2).image
        (Prod.map g g) := by
      simp only [Finset.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq, not_exists,
        not_and]
      exact fun a b _ _ k ↦ hg1 b k
    have n2 : (β, μ) ∉ insert (μ, β)
        ((Finset.univ.filter fun p : S' × S' ↦ R' p.1 p.2).image (Prod.map g g)) := by
      simp only [Finset.mem_insert, Finset.mem_image, Prod.exists, Prod.map_apply,
        Prod.mk.injEq, not_or, not_exists, not_and]
      exact ⟨fun k ↦ absurd k.symm hne, fun a b _ k ↦ absurd k (hg1 a)⟩
    have := h.2
    rw [hF, Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1,
      Finset.card_image_of_injective _ (gi.prodMap gi)]
    omega

/-! ## Induction along the reductions -/

/-- On a light Hamilton circuit with another site, no two links have the same ends. -/
theorem no_double {S : Type} [DecidableEq S] {M : MarkedPair S} (hL : Light M) {i j : S}
    {a b : Bool} (hij : i ≠ j) (hp : M.p (i, a) = (j, b)) : M.q (i, a) ≠ (j, b) := by
  intro hq
  have hp' : M.p (j, b) = (i, a) := by rw [← hp, hL.p_invol]
  have hq' : M.q (j, b) = (i, a) := by rw [← hq, hL.q_invol]
  have key : ∀ (p : S × Bool → S × Bool), (∀ x, p (p x) = x) → p (i, a) = (j, b) →
      p (j, b) = (i, a) → ∀ x, decide (p x = (i, a) ∨ p x = (j, b)) =
        decide (x = (i, a) ∨ x = (j, b)) := by
    intro p h0 h1 h2 x
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · rintro (k | k)
      · right; rw [← h0 x, k, h1]
      · left; rw [← h0 x, k, h2]
    · rintro (rfl | rfl)
      · exact Or.inr h1
      · exact Or.inl h2
  have := hL.conn (fun x ↦ decide (x = (i, a) ∨ x = (j, b))) (key _ hL.p_invol hp hp')
    (key _ hL.q_invol hq hq') (i, a) (i, !a)
  simp [hij] at this

/-- An inner digon reduction on a light Hamilton circuit contracts a triangle. -/
theorem tri_of_reduction {S S' : Type} [DecidableEq S] {M : MarkedPair S} {M' : MarkedPair S'}
    (hL : Light M) (r : Reduction M M') :
    ∃ μ β e h τ, Tri M M' (slotMap r.f r.i r.j) r.f μ β e h τ := by
  obtain ⟨i, j, a, c, f, hij, hp, hq, inner, f_surj, f_ij, f_inj, map_p, map_q, root⟩ := r
  dsimp only
  obtain ⟨b, hb⟩ : ∃ b, M.p (i, a) = (j, b) := ⟨_, Prod.ext hp rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, M.q (i, c) = (j, d) := ⟨_, Prod.ext hq rfl⟩
  have F : Lift.FData f i j := ⟨hij, f_surj, f_ij, f_inj⟩
  rw [hb, hd] at inner
  rw [hb] at map_p
  rw [hd] at map_q
  by_cases hac : a = c
  · subst hac
    have hdb : d = !b := by
      have := no_double hL hij hb
      rw [hd] at this
      cases d <;> cases b <;> simp_all
    subst hdb
    refine ⟨i, j, a, b, true, hij, hb, hd, map_p, map_q, Lift.slotMap_i f i j, Lift.slotMap_j F,
      fun s h1 h2 t ↦ Lift.slotMap_other f h1 h2 t, fun s t h1 h2 k ↦ ?_, fun s' ↦ ?_⟩
    · rcases f_inj s t k with k | k | k
      · exact k
      · exact absurd k.2 h2
      · exact absurd k.1 h1
    · obtain ⟨s, rfl⟩ := f_surj s'
      by_cases hs : s = j
      · exact ⟨i, hij, by rw [hs, f_ij]⟩
      · exact ⟨s, hs, rfl⟩
  · have hbd : b = d := by
      rcases inner with k | k
      · exact absurd k hac
      · exact congrArg Prod.snd k
    subst hbd
    have hca : c = !a := by cases c <;> cases a <;> simp_all
    subst hca
    refine ⟨j, i, b, a, false, hij.symm, by rw [← hb, hL.p_invol], by rw [← hd, hL.q_invol],
      fun x h1 h2 ↦ map_p x h2 h1, fun x h1 h2 ↦ map_q x h2 h1,
      fun t ↦ by rw [Lift.slotMap_j F, f_ij]; rfl, fun t ↦ by rw [Lift.slotMap_i, f_ij],
      fun s h1 h2 t ↦ Lift.slotMap_other f h2 h1 t, fun s t h1 h2 k ↦ ?_, fun s' ↦ ?_⟩
    · rcases f_inj s t k with k | k | k
      · exact k
      · exact absurd k.1 h1
      · exact absurd k.2 h2
    · obtain ⟨s, rfl⟩ := f_surj s'
      by_cases hs : s = i
      · exact ⟨j, hij.symm, by rw [hs, f_ij]⟩
      · exact ⟨s, hs, rfl⟩

theorem tree_of_reducible {S : Type} [Fintype S] [DecidableEq S] {M : MarkedPair S}
    (h : Reducible M) : Good M → TreeLike (Crs M) ∧ TriangleReducible M := by
  induction h with
  | @single S _ _ M hc =>
    intro _
    have hs : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hc.le
    refine ⟨⟨fun col _ i j ↦ by rw [Subsingleton.elim i j], ?_⟩, .single M hc⟩
    rw [hc, Finset.card_eq_zero.mpr]
    ext p
    simpa using fun k : Crs M p.1 p.2 ↦ k.1 (Subsingleton.elim _ _)
  | @step S S' _ _ _ _ M M' hr hM' _ ih =>
    intro hM
    obtain ⟨r⟩ := hr
    obtain ⟨μ, β, e, k, τ, T⟩ := tri_of_reduction hM.light r
    obtain ⟨h1, h2⟩ := ih (T.good hM hM')
    have F : Lift.FData r.f r.i r.j := ⟨r.hij, r.f_surj, r.f_ij, r.f_inj⟩
    refine ⟨treeLike_leaf T.ne T.inj T.surj F.card (fun s t hs ht ↦ T.crs_other hM hM' hs ht)
      (T.crs_left hM) (T.crs_right hM) h1, .step M M' r ?_ h2⟩
    rintro ⟨k1, k2⟩
    have k3 : M.p (r.i, r.a) = (r.j, (M.p (r.i, r.a)).2) := Prod.ext r.hp rfl
    refine no_double hM.light r.hij k3 ?_
    rw [← k3, k2, k1]

end Chord
end RemovableCircuits
end GraphPuzzles
