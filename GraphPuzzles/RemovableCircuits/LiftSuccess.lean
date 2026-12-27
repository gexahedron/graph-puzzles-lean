module

public import GraphPuzzles.RemovableCircuits.LiftBasic
public import GraphPuzzles.RemovableCircuits.LiftLocal

@[expose] public section

/-!
# The local operation: a success lifts

Given a success of the reduced pair, the new circuit is the old one, expanded through one of the
two digon links if it passes through the merged site.  In the residual the merged heavy edge is
subdivided, replaced by a path with doubled middle edge, or one of its ends is expanded to a
triangle; the three cases are treated together by `local_colour`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Lift

open MarkedPair

variable {S S' : Type} [DecidableEq S]

/-- An inner digon reduction, both link maps being described by `LData`. -/
structure Setup (M : MarkedPair S) (M' : MarkedPair S') (f : S → S') (i j : S)
    (a b c d : Bool) : Prop where
  F : FData f i j
  P : LData f i j a b M.p M'.p
  Q : LData f i j c d M.q M'.q
  inner : a = c ∨ b = d
  root : M'.root = f M.root

section

variable {M : MarkedPair S} {M' : MarkedPair S'} {f : S → S'} {i j : S} {a b c d : Bool}

/-- The choice of the digon links for the circuit `D'`. -/
def GoodChoice (f : S → S') (i : S) (a b c d : Bool) (D' : M'.Links) (gP gQ : Bool) : Prop :=
  Choice a b c d (D'.inP (f i, false)) (D'.inQ (f i, false)) (D'.inP (f i, true))
    (D'.inQ (f i, true)) gP gQ

/-- The lifted set of links. -/
def liftLinks (H : Setup M M' f i j a b c d) (D' : M'.Links) (gP gQ : Bool) : M.Links where
  inP := newIn f i j a b gP D'.inP
  inQ := newIn f i j c d gQ D'.inQ
  symP := newIn_sym H.P gP D'.symP
  symQ := newIn_sym H.Q gQ D'.symQ

theorem used_ends {D' : M'.Links} (hD : D'.IsAltCircuit) (s : S') :
    (D'.inP (s, false) || D'.inQ (s, false)) = (D'.inP (s, true) || D'.inQ (s, true)) := by
  have h1 := hD.closed (s, false)
  have h2 := hD.closed (s, true)
  simp only [Links.used, flipSlot, Bool.not_false, Bool.not_true] at h1 h2
  exact Bool.eq_iff_iff.mpr ⟨h1, h2⟩

variable (H : Setup M M' f i j a b c d) {D' : M'.Links} (hD : D'.IsAltCircuit) {gP gQ : Bool}
  (hg : GoodChoice f i a b c d D' gP gQ)

include hD hg in
/-- The new circuit meets exactly the slots over the old one, each on one link. -/
theorem lift_slot (x : S × Bool) :
    ¬ ((liftLinks H D' gP gQ).inP x = true ∧ (liftLinks H D' gP gQ).inQ x = true) ∧
      (liftLinks H D' gP gQ).used x = D'.used (slotMap f i j x) := by
  obtain ⟨s, t⟩ := x
  have hl := local_circuit a b c d _ _ _ _ gP gQ H.inner (hD.one _) (hD.one _)
    (used_ends hD (f i)) hg t
  simp only [Links.used, liftLinks]
  by_cases hi : s = i
  · subst hi
    rw [newIn_i' H.F, newIn_i' H.F, slotMap_i]
    exact ⟨hl.1, hl.2.2.1⟩
  · by_cases hj : s = j
    · subst hj
      rw [newIn_j' H.F, newIn_j' H.F, slotMap_j H.F]
      exact ⟨hl.2.1, hl.2.2.2.trans (used_ends hD (f i))⟩
    · rw [newIn_other f hi hj, newIn_other f hi hj, slotMap_other f hi hj]
      exact ⟨hD.one _, rfl⟩

include hD hg in
theorem lift_path {y z : S' × Bool} (hy : D'.used y = true)
    (h : Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ (D'.inP a = true ∧ b = M'.p a) ∨
      (D'.inQ a = true ∧ b = M'.q a)) y z) :
    D'.used z = true ∧ ∀ x w, slotMap f i j x = y → slotMap f i j w = z →
      Relation.ReflTransGen (fun u v ↦ v = flipSlot u ∨
        ((liftLinks H D' gP gQ).inP u = true ∧ v = M.p u) ∨
        ((liftLinks H D' gP gQ).inQ u = true ∧ v = M.q u)) x w := by
  induction h with
  | refl =>
    exact ⟨hy, fun x w hx hw ↦ fibre_path H.F (fun _ ↦ Or.inl rfl) (hx.trans hw.symm)⟩
  | @tail u v _ huv ih =>
    obtain ⟨hu, ih⟩ := ih
    rcases huv with rfl | ⟨hin, rfl⟩ | ⟨hin, rfl⟩
    · refine ⟨hD.closed _ hu, fun x w hx hw ↦ ?_⟩
      obtain ⟨s', t⟩ := u
      obtain ⟨s, rfl⟩ := H.F.surj s'
      by_cases hs : f s = f i
      · rw [hs] at hu ih hw
        have hu' : (gP || gQ) = true := by
          rw [hg.2.1]
          cases t
          · exact hu
          · rw [used_ends hD]; exact hu
        have hij : ∀ R : S × Bool → S × Bool → Prop, (gP = true → R (i, a) (j, b)) →
            (gQ = true → R (i, c) (j, d)) → ∃ t t', R (i, t) (j, t') := by
          intro R h1 h2
          rcases Bool.or_eq_true_iff.mp hu' with h | h
          · exact ⟨_, _, h1 h⟩
          · exact ⟨_, _, h2 h⟩
        cases t
        · obtain ⟨t, t', h⟩ := hij (fun u v ↦ v = flipSlot u ∨
              ((liftLinks H D' gP gQ).inP u = true ∧ v = M.p u) ∨
              ((liftLinks H D' gP gQ).inQ u = true ∧ v = M.q u))
            (fun h ↦ Or.inr (Or.inl ⟨(newIn_i ..).trans h, H.P.link.symm⟩))
            (fun h ↦ Or.inr (Or.inr ⟨(newIn_i ..).trans h, H.Q.link.symm⟩))
          refine ((ih x (i, t) hx (slotMap_i ..)).tail h).trans
            (fibre_path H.F (fun _ ↦ Or.inl rfl) ?_)
          rw [slotMap_j H.F, hw]; rfl
        · obtain ⟨t, t', h⟩ := hij (fun v u ↦ v = flipSlot u ∨
              ((liftLinks H D' gP gQ).inP u = true ∧ v = M.p u) ∨
              ((liftLinks H D' gP gQ).inQ u = true ∧ v = M.q u))
            (fun h ↦ Or.inr (Or.inl ⟨(newIn_j ..).trans h, H.P.link'.symm⟩))
            (fun h ↦ Or.inr (Or.inr ⟨(newIn_j ..).trans h, H.Q.link'.symm⟩))
          refine ((ih x (j, t') hx (slotMap_j H.F _)).tail h).trans
            (fibre_path H.F (fun _ ↦ Or.inl rfl) ?_)
          rw [slotMap_i, hw]; rfl
      · have hi : s ≠ i := fun e ↦ hs (by rw [e])
        have hj : s ≠ j := fun e ↦ hs (by rw [e, H.F.fij])
        refine ((ih x (s, t) hx (slotMap_other f hi hj t)).tail (Or.inl rfl)).trans
          (fibre_path H.F (fun _ ↦ Or.inl rfl) ?_)
        rw [hw]; exact slotMap_other f hi hj _
    · refine ⟨by simp only [Links.used, D'.symP, hin, Bool.true_or], fun x w hx hw ↦ ?_⟩
      obtain ⟨x₀, h0, rfl⟩ := H.F.ext_surj a b u
      refine ((ih x x₀ hx rfl).tail (Or.inr (Or.inl ⟨(newIn_ext h0).trans hin, rfl⟩))).trans
        (fibre_path H.F (fun _ ↦ Or.inl rfl) ?_)
      rw [hw, H.P.map _ h0]
    · refine ⟨by simp only [Links.used, D'.symQ, hin, Bool.or_true], fun x w hx hw ↦ ?_⟩
      obtain ⟨x₀, h0, rfl⟩ := H.F.ext_surj c d u
      refine ((ih x x₀ hx rfl).tail (Or.inr (Or.inr ⟨(newIn_ext h0).trans hin, rfl⟩))).trans
        (fibre_path H.F (fun _ ↦ Or.inl rfl) ?_)
      rw [hw, H.Q.map _ h0]

include hD hg in
theorem lift_circuit : (liftLinks H D' gP gQ).IsAltCircuit where
  nonempty := by
    obtain ⟨y, hy⟩ := hD.nonempty
    obtain ⟨x, -, rfl⟩ := H.F.ext_surj a b y
    exact ⟨x, (lift_slot H hD hg x).2.trans hy⟩
  one x := (lift_slot H hD hg x).1
  closed x hx := by
    rw [(lift_slot H hD hg _).2] at hx ⊢
    rcases H.F.map_flip x with e | e
    · rw [e]; exact hx
    · rw [e]; exact hD.closed _ hx
  connected x y hx hy := by
    rw [(lift_slot H hD hg _).2] at hx hy
    exact (lift_path H hD hg hx (hD.connected _ _ hx hy)).2 x y rfl rfl

include hD hg in
theorem lift_root (hr : ∀ t, D'.used (M'.root, t) = false) (t : Bool) :
    (liftLinks H D' gP gQ).used (M.root, t) = false := by
  rw [(lift_slot H hD hg _).2]
  have : (slotMap f i j (M.root, t)).1 = M'.root := by
    rw [H.root]
    by_cases hi : M.root = i
    · rw [hi, slotMap_i]
    · by_cases hj : M.root = j
      · rw [hj, slotMap_j H.F, H.F.fij]
      · rw [slotMap_other f hi hj]
  rw [← hr (slotMap f i j (M.root, t)).2, ← this]

/-- At most one of the four edges of the digon is exceptional for `C`. -/
def AlmostLocal (i j : S) (a b c d gP gQ : Bool) (C : S × Bool → Bool) : Prop :=
  (C (j, true) = C (j, false) ∧ (gP = false → C (i, a) = C (j, b)) ∧
      (gQ = false → C (i, c) = C (j, d))) ∨
    (C (i, true) = C (i, false) ∧ (gP = false → C (i, a) = C (j, b)) ∧
      (gQ = false → C (i, c) = C (j, d))) ∨
    (C (i, true) = C (i, false) ∧ C (j, true) = C (j, false) ∧
      (gQ = false → C (i, c) = C (j, d))) ∨
    (C (i, true) = C (i, false) ∧ C (j, true) = C (j, false) ∧
      (gP = false → C (i, a) = C (j, b)))

include H hD hg in
/-- A colouring of the slots of `M` descends to `M'`, and is constant if its image is. -/
theorem descend (C : S × Bool → Bool) (h : AlmostLocal i j a b c d gP gQ C) :
    ∃ C' : S' × Bool → Bool,
      (∀ x, Ext i j a b x → D'.inP (slotMap f i j x) = false → C' (slotMap f i j x) = C x) ∧
      (∀ x, Ext i j c d x → D'.inQ (slotMap f i j x) = false → C' (slotMap f i j x) = C x) ∧
      (∀ s t, s ≠ i → s ≠ j → C' (f s, t) = C (s, t)) ∧
      ((C (i, true) = C (i, false) ∧ C (j, true) = C (j, false) ∧
        (gP = false → C (i, a) = C (j, b)) ∧ (gQ = false → C (i, c) = C (j, d))) →
          C' (f i, true) = C' (f i, false)) ∧
      ((∀ x y, C' x = C' y) → ∀ x y, C x = C y) := by
  classical
  obtain ⟨u, v, k1, k2, k3, k4, k5, k6⟩ := local_colour H.inner (hD.one _) (hD.one _)
    (used_ends hD (f i)) hg (fun t ↦ C (i, t)) (fun t ↦ C (j, t)) h
  let g := Function.surjInv H.F.surj
  let C' : S' × Bool → Bool := fun y ↦
    if y.1 = f i then (if y.2 = true then v else u) else C (g y.1, y.2)
  have e0 : C' (f i, false) = u := by simp [C']
  have e1 : C' (f i, true) = v := by simp [C']
  have e2 : ∀ s t, s ≠ i → s ≠ j → C' (f s, t) = C (s, t) := by
    intro s t hi hj
    have : g (f s) = s := (H.F.f_inj_other hi hj (Function.surjInv_eq H.F.surj (f s)).symm).symm
    simp [C', H.F.f_ne hi hj, this]
  have ext_cases : ∀ (a b : Bool) (I : S' × Bool → Bool),
      (I (f i, false) = false → u = C (i, !a)) → (I (f i, true) = false → v = C (j, !b)) →
      ∀ x, Ext i j a b x → I (slotMap f i j x) = false → C' (slotMap f i j x) = C x := by
    intro a b I h1 h2 x hx hI
    obtain ⟨s, t⟩ := x
    by_cases hi : s = i
    · subst hi
      have ht : t = !a := by
        have := hx.1
        cases t <;> cases a <;> simp at this ⊢
      rw [slotMap_i] at hI ⊢
      rw [e0, h1 hI, ht]
    · by_cases hj : s = j
      · subst hj
        have ht : t = !b := by
          have := hx.2
          cases t <;> cases b <;> simp at this ⊢
        rw [slotMap_j H.F] at hI ⊢
        rw [e1, h2 hI, ht]
      · rw [slotMap_other f hi hj, e2 s t hi hj]
  refine ⟨C', ext_cases a b _ k1 k3, ext_cases c d _ k2 k4, e2, ?_, ?_⟩
  · intro hh
    rw [e0, e1]; exact k5 hh
  · intro hc
    have huv : u = v := by rw [← e0, ← e1]; exact hc _ _
    have key : ∀ x, C x = u := by
      rintro ⟨s, t⟩
      by_cases hi : s = i
      · subst hi; exact (k6 huv t).1
      · by_cases hj : s = j
        · subst hj; exact (k6 huv t).2
        · rw [← e2 s t hi hj, ← e0]; exact hc _ _
    intro x y
    rw [key, key]

end

section residual

variable {M : MarkedPair S} {M' : MarkedPair S'} {f : S → S'} {i j : S} {a b c d : Bool}
  (H : Setup M M' f i j a b c d) {D' : M'.Links} (hD : D'.IsAltCircuit) {gP gQ : Bool}
  (hg : GoodChoice f i a b c d D' gP gQ)

omit [DecidableEq S] in
theorem respHeavy' (F : FData f i j) {C : S × Bool → Bool} {C' : S' × Bool → Bool}
    (e : ∀ s t, s ≠ i → s ≠ j → C' (f s, t) = C (s, t)) (s₀ : Option S)
    (h : ∀ s, s ≠ i → s ≠ j → some s ≠ s₀ → C (s, true) = C (s, false))
    (hi : some (f i) ≠ s₀.map f → C' (f i, true) = C' (f i, false)) :
    RespHeavy C' (s₀.map f) := by
  intro s' hs'
  obtain ⟨s, rfl⟩ := F.surj s'
  by_cases hs : f s = f i
  · rw [hs] at hs' ⊢; exact hi hs'
  · have h1 : s ≠ i := fun e ↦ hs (by rw [e])
    have h2 : s ≠ j := fun e ↦ hs (by rw [e, F.fij])
    rw [e s _ h1 h2, e s _ h1 h2]
    exact h s h1 h2 (fun e ↦ hs' (by rw [← e]; rfl))

include H in
/-- The surviving digon link of `P` is not exceptional. -/
theorem linkP_ok {C : S × Bool → Bool} {x₀ : Option (S × Bool)}
    (h : (liftLinks H D' gP gQ).RespP C x₀) (h1 : some (i, a) ≠ x₀) (h2 : some (j, b) ≠ x₀)
    (hgP : gP = false) : C (i, a) = C (j, b) := by
  have := h (i, a) h1 (by rwa [H.P.link]) ((newIn_i ..).trans hgP)
  rw [H.P.link] at this
  exact this.symm

include H in
/-- The surviving digon link of `Q` is not exceptional. -/
theorem linkQ_ok {C : S × Bool → Bool} {x₀ : Option (S × Bool)}
    (h : (liftLinks H D' gP gQ).RespQ C x₀) (h1 : some (i, c) ≠ x₀) (h2 : some (j, d) ≠ x₀)
    (hgQ : gQ = false) : C (i, c) = C (j, d) := by
  have := h (i, c) h1 (by rwa [H.Q.link]) ((newIn_i ..).trans hgQ)
  rw [H.Q.link] at this
  exact this.symm

theorem respP' {C : S × Bool → Bool} {C' : S' × Bool → Bool} {x₀ : Option (S × Bool)}
    (hc : ∀ x, Ext i j a b x → D'.inP (slotMap f i j x) = false → C' (slotMap f i j x) = C x)
    (h : (liftLinks H D' gP gQ).RespP C x₀) : D'.RespP C' (x₀.map (slotMap f i j)) :=
  H.P.resp H.F D'.symP hc x₀ fun x hx h1 h2 h3 ↦ h x h1 h2 ((newIn_ext hx).trans h3)

theorem respQ' {C : S × Bool → Bool} {C' : S' × Bool → Bool} {x₀ : Option (S × Bool)}
    (hc : ∀ x, Ext i j c d x → D'.inQ (slotMap f i j x) = false → C' (slotMap f i j x) = C x)
    (h : (liftLinks H D' gP gQ).RespQ C x₀) : D'.RespQ C' (x₀.map (slotMap f i j)) :=
  H.Q.resp H.F D'.symQ hc x₀ fun x hx h1 h2 h3 ↦ h x h1 h2 ((newIn_ext hx).trans h3)

/-- If the exceptional link is the digon link, no other link is exceptional. -/
theorem respP_int {C : S × Bool → Bool} {C' : S' × Bool → Bool} {x₀ : S × Bool}
    (hc : ∀ x, Ext i j a b x → D'.inP (slotMap f i j x) = false → C' (slotMap f i j x) = C x)
    (hx₀ : x₀ = (i, a) ∨ x₀ = (j, b))
    (h : (liftLinks H D' gP gQ).RespP C (some x₀)) : D'.RespP C' none := by
  refine H.P.resp H.F D'.symP hc none fun x hx _ _ h3 ↦ h x ?_ ?_ ((newIn_ext hx).trans h3)
  · rintro ⟨⟩; exact hx₀.elim hx.1 hx.2
  · intro e
    have e := Option.some.inj e
    exact hx₀.elim (fun h ↦ (H.P.ext_p hx).1 (e.trans h)) (fun h ↦ (H.P.ext_p hx).2 (e.trans h))

/-- The same for `Q`. -/
theorem respQ_int {C : S × Bool → Bool} {C' : S' × Bool → Bool} {x₀ : S × Bool}
    (hc : ∀ x, Ext i j c d x → D'.inQ (slotMap f i j x) = false → C' (slotMap f i j x) = C x)
    (hx₀ : x₀ = (i, c) ∨ x₀ = (j, d))
    (h : (liftLinks H D' gP gQ).RespQ C (some x₀)) : D'.RespQ C' none := by
  refine H.Q.resp H.F D'.symQ hc none fun x hx _ _ h3 ↦ h x ?_ ?_ ((newIn_ext hx).trans h3)
  · rintro ⟨⟩; exact hx₀.elim hx.1 hx.2
  · intro e
    have e := Option.some.inj e
    exact hx₀.elim (fun h ↦ (H.Q.ext_p hx).1 (e.trans h)) (fun h ↦ (H.Q.ext_p hx).2 (e.trans h))

include hD hg in
theorem lift_heavy (hR : D'.Residual2EC) (s₀ : S) (C : S × Bool → Bool)
    (hH : RespHeavy C (some s₀)) (hP : (liftLinks H D' gP gQ).RespP C none)
    (hQ : (liftLinks H D' gP gQ).RespQ C none) : ∀ x y, C x = C y := by
  have lp := linkP_ok H hP (by simp) (by simp)
  have lq := linkQ_ok H hQ (by simp) (by simp)
  have hloc : AlmostLocal i j a b c d gP gQ C := by
    by_cases hi : i = s₀
    · exact Or.inl ⟨hH j (fun e ↦ H.F.hij (hi.trans (Option.some.inj e).symm)), lp, lq⟩
    · exact Or.inr (Or.inl ⟨hH i (fun e ↦ hi (Option.some.inj e)), lp, lq⟩)
  obtain ⟨C', c1, c2, c3, c4, c5⟩ := descend H hD hg C hloc
  refine c5 (hR.heavy (f s₀) C' ?_ (respP' H c1 hP) (respQ' H c2 hQ))
  refine respHeavy' H.F c3 (some s₀) (fun s _ _ h ↦ hH s h) fun h ↦ c4 ⟨?_, ?_, lp, lq⟩
  · exact hH i (fun e ↦ h (by rw [← e]; rfl))
  · exact hH j (fun e ↦ h (by rw [← e, H.F.fij]; rfl))

include hD hg in
theorem lift_linkP (hR : D'.Residual2EC) (x₀ : S × Bool) (C : S × Bool → Bool)
    (hH : RespHeavy C none) (hP : (liftLinks H D' gP gQ).RespP C (some x₀))
    (hQ : (liftLinks H D' gP gQ).RespQ C none) : ∀ x y, C x = C y := by
  have hi := hH i (by simp)
  have hj := hH j (by simp)
  have lq := linkQ_ok H hQ (by simp) (by simp)
  obtain ⟨C', c1, c2, c3, c4, c5⟩ := descend H hD hg C (Or.inr (Or.inr (Or.inl ⟨hi, hj, lq⟩)))
  apply c5
  by_cases hx₀ : x₀ = (i, a) ∨ x₀ = (j, b)
  · refine hR.heavy (f i) C' ?_ (respP_int H c1 hx₀ hP) (respQ' H c2 hQ)
    exact respHeavy' H.F c3 (some i) (fun s _ _ _ ↦ hH s (by simp)) (fun h ↦ absurd rfl h)
  · push Not at hx₀
    have lp := linkP_ok H hP (fun e ↦ hx₀.1 (Option.some.inj e).symm)
      (fun e ↦ hx₀.2 (Option.some.inj e).symm)
    refine hR.linkP (slotMap f i j x₀) C' ?_ (respP' H c1 hP) (respQ' H c2 hQ)
    exact respHeavy' H.F c3 none (fun s _ _ h ↦ hH s h) (fun _ ↦ c4 ⟨hi, hj, lp, lq⟩)

include hD hg in
theorem lift_linkQ (hR : D'.Residual2EC) (x₀ : S × Bool) (C : S × Bool → Bool)
    (hH : RespHeavy C none) (hP : (liftLinks H D' gP gQ).RespP C none)
    (hQ : (liftLinks H D' gP gQ).RespQ C (some x₀)) : ∀ x y, C x = C y := by
  have hi := hH i (by simp)
  have hj := hH j (by simp)
  have lp := linkP_ok H hP (by simp) (by simp)
  obtain ⟨C', c1, c2, c3, c4, c5⟩ := descend H hD hg C (Or.inr (Or.inr (Or.inr ⟨hi, hj, lp⟩)))
  apply c5
  by_cases hx₀ : x₀ = (i, c) ∨ x₀ = (j, d)
  · refine hR.heavy (f i) C' ?_ (respP' H c1 hP) (respQ_int H c2 hx₀ hQ)
    exact respHeavy' H.F c3 (some i) (fun s _ _ _ ↦ hH s (by simp)) (fun h ↦ absurd rfl h)
  · push Not at hx₀
    have lq := linkQ_ok H hQ (fun e ↦ hx₀.1 (Option.some.inj e).symm)
      (fun e ↦ hx₀.2 (Option.some.inj e).symm)
    refine hR.linkQ (slotMap f i j x₀) C' ?_ (respP' H c1 hP) (respQ' H c2 hQ)
    exact respHeavy' H.F c3 none (fun s _ _ h ↦ hH s h) (fun _ ↦ c4 ⟨hi, hj, lp, lq⟩)

include hD hg in
theorem lift_residual (hR : D'.Residual2EC) : (liftLinks H D' gP gQ).Residual2EC where
  conn C hH hP hQ := lift_heavy H hD hg hR i C (fun s _ ↦ hH s (by simp)) hP hQ
  heavy := lift_heavy H hD hg hR
  linkP := lift_linkP H hD hg hR
  linkQ := lift_linkQ H hD hg hR

end residual

/-- A success after an inner digon reduction lifts to a success before it. -/
theorem Setup.success {M : MarkedPair S} {M' : MarkedPair S'} {f : S → S'} {i j : S}
    {a b c d : Bool} (H : Setup M M' f i j a b c d) (h : M'.Success) : M.Success := by
  obtain ⟨D', hD, hr, hR⟩ := h
  obtain ⟨gP, gQ, hg⟩ := exists_choice a b c d _ _ _ _ H.inner (hD.one _) (hD.one _)
    (used_ends hD (f i))
  exact ⟨liftLinks H D' gP gQ, lift_circuit H hD hg, lift_root H hD hg hr,
    lift_residual H hD hg hR⟩

end Lift
end RemovableCircuits
end GraphPuzzles
