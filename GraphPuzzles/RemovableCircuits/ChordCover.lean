module

public import GraphPuzzles.RemovableCircuits.NormalIso
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# A Hamilton circuit of light edges: the two-circuit argument

If the light links of a marked pair form one circuit and there is no success, then the pair is
valid.  The component circuits of the heavy edges with the links of `P`, and those with the links
of `Q`, form a faithful cover.  If there is a circuit besides the two through the root, some
circuit other than these two is a leaf of a spanning tree of the intersection graph of the
circuits that contains the adjacency of the two, and that circuit is a success.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Chord

open MarkedPair

/-! ## Leaves -/

section Leaf

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph `R` is connected on `X`. -/
def ColConn (R : V → V → Prop) (X : Finset V) : Prop :=
  ∀ d : V → Bool, (∀ u ∈ X, ∀ v ∈ X, R u v → d u = d v) → ∀ u ∈ X, ∀ v ∈ X, d u = d v

/-- A connected subgraph that misses a vertex grows to a spanning tree; the last vertex added is
a leaf, and the rest is connected. -/
theorem exists_leaf {R : V → V → Prop} (hall : ColConn R Finset.univ) :
    ∀ (n : ℕ) (X : Finset V), Xᶜ.card = n → X.Nonempty → ColConn R X → X ≠ Finset.univ →
      ∃ v, v ∉ X ∧ ColConn R (Finset.univ.erase v) := by
  intro n
  induction n with
  | zero =>
    intro X h _ _ hX
    exact absurd ((Finset.compl_eq_empty_iff X).mp (Finset.card_eq_zero.mp h)) hX
  | succ n ih =>
    intro X hn hne hc hX
    obtain ⟨u₀, hu₀⟩ := hne
    have : ∃ u ∈ X, ∃ w, w ∉ X ∧ (R u w ∨ R w u) := by
      by_contra hcon
      push Not at hcon
      apply hX
      ext w
      simp only [Finset.mem_univ, iff_true]
      have := hall (fun v ↦ decide (v ∈ X)) (fun u _ v _ huv ↦ by
        by_cases h1 : u ∈ X <;> by_cases h2 : v ∈ X
        · simp [h1, h2]
        · exact absurd huv (hcon u h1 v h2).1
        · exact absurd huv (hcon v h2 u h1).2
        · simp [h1, h2]) u₀ (Finset.mem_univ _) w (Finset.mem_univ _)
      simpa [hu₀] using this
    obtain ⟨u, hu, w, hw, huw⟩ := this
    have hc' : ColConn R (insert w X) := by
      intro d hd
      have h1 := hc d fun a ha b hb ↦ hd a (Finset.mem_insert_of_mem ha) b
        (Finset.mem_insert_of_mem hb)
      have h2 : d w = d u := by
        rcases huw with h | h
        · exact (hd u (Finset.mem_insert_of_mem hu) w (Finset.mem_insert_self _ _) h).symm
        · exact hd w (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) h
      have h3 : ∀ a ∈ insert w X, d a = d u := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact h2
        · exact h1 a ha u hu
      intro a ha b hb
      rw [h3 a ha, h3 b hb]
    by_cases hU : insert w X = Finset.univ
    · refine ⟨w, hw, ?_⟩
      rw [← hU, Finset.erase_insert hw]
      exact hc
    · have hcard : (insert w X)ᶜ.card = n := by
        have h1 := Finset.card_compl_add_card X
        have h2 := Finset.card_compl_add_card (insert w X)
        rw [Finset.card_insert_of_notMem hw] at h2
        omega
      obtain ⟨v, hv, h⟩ := ih _ hcard ⟨w, Finset.mem_insert_self _ _⟩ hc' hU
      exact ⟨v, fun h' ↦ hv (Finset.mem_insert_of_mem h'), h⟩

end Leaf

/-! ## A circuit is bridgeless -/

section Parity

variable {α : Type} [DecidableEq α]

theorem even_of_invol {σ : α → α} (hi : ∀ x, σ (σ x) = x) (hn : ∀ x, σ x ≠ x) :
    ∀ (n : ℕ) (T : Finset α), T.card = n → (∀ x ∈ T, σ x ∈ T) → Even T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT hs
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have h1 : σ x ∈ T.erase x := Finset.mem_erase.mpr ⟨hn x, hs x hx⟩
      have c1 := Finset.card_erase_add_one hx
      have c2 := Finset.card_erase_add_one h1
      have := ih ((T.erase x).erase (σ x)).card (by omega) _ rfl (fun y hy ↦ by
        simp only [Finset.mem_erase] at hy ⊢
        refine ⟨fun e ↦ hy.2.1 ?_, fun e ↦ hy.1 ?_, hs y hy.2.2⟩
        · rw [← hi y, e, hi]
        · rw [← hi y, e])
      obtain ⟨m, hm⟩ := this
      exact ⟨m + 1, by omega⟩

/-- A two-colouring of a union `U` of alternating circuits cannot change along exactly one
edge. -/
theorem no_bridge [Fintype α] {σ τ : α → α} (hi : ∀ x, σ (σ x) = x) (hn : ∀ x, σ x ≠ x)
    (hi' : ∀ x, τ (τ x) = x) (hn' : ∀ x, τ x ≠ x) (U : α → Prop) (hU : ∀ x, U x → U (σ x))
    (hU' : ∀ x, U x → U (τ x)) (c : α → Bool) (x₀ : α) (h' : ∀ x, U x → c (τ x) = c x)
    (h : ∀ x, U x → x ≠ x₀ → σ x ≠ x₀ → c (σ x) = c x) (x : α) (hx : U x) :
    c (σ x) = c x := by
  classical
  by_contra hne
  obtain ⟨z, hz, hcz, hcz'⟩ : ∃ z, U z ∧ c z = true ∧ c (σ z) = false := by
    cases e : c x <;> cases e' : c (σ x)
    · exact absurd (e'.trans e.symm) hne
    · exact ⟨σ x, hU x hx, e', by rw [hi, e]⟩
    · exact ⟨x, hx, e, e'⟩
    · exact absurd (e'.trans e.symm) hne
  have hz0 : z = x₀ ∨ σ z = x₀ := by
    by_contra hh
    push Not at hh
    have := h z hz hh.1 hh.2
    rw [hcz, hcz'] at this
    exact absurd this (by simp)
  let T : Finset α := Finset.univ.filter fun y ↦ U y ∧ c y = true
  have mT : ∀ y, y ∈ T ↔ U y ∧ c y = true := by simp [T]
  have hzT : z ∈ T := (mT z).mpr ⟨hz, hcz⟩
  have e1 := even_of_invol hi' hn' _ T rfl fun y hy ↦ by
    rw [mT] at hy ⊢
    exact ⟨hU' y hy.1, by rw [h' y hy.1, hy.2]⟩
  have e2 := even_of_invol hi hn _ (T.erase z) rfl fun y hy ↦ by
    rw [Finset.mem_erase, mT] at hy ⊢
    have hy2 : σ y ≠ z := by
      intro e
      rw [← e, hi, hy.2.2] at hcz'
      exact absurd hcz' (by simp)
    refine ⟨hy2, hU y hy.2.1, ?_⟩
    rw [h y hy.2.1, hy.2.2]
    · intro e
      rcases hz0 with h0 | h0
      · exact hy.1 (e.trans h0.symm)
      · exact hy2 (by rw [e, ← h0, hi])
    · intro e
      rcases hz0 with h0 | h0
      · exact hy2 (e.trans h0.symm)
      · exact hy.1 (by rw [← hi y, e, ← h0, hi])
  have c1 := Finset.card_erase_add_one hzT
  obtain ⟨m, hm⟩ := e1
  obtain ⟨m', hm'⟩ := e2
  omega

end Parity

/-! ## A leaf circuit is a success -/

variable {S : Type}

/-- Two slots lie on one circuit of heavy edges and links `p`. -/
def Reach (p : S × Bool → S × Bool) : S × Bool → S × Bool → Prop :=
  Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = p a)

theorem reach_symm {p : S × Bool → S × Bool} (hp : ∀ x, p (p x) = x) {x y : S × Bool}
    (h : Reach p x y) : Reach p y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    refine .head ?_ ih
    rcases h with rfl | rfl
    · exact Or.inl (Normal.flipSlot_flipSlot _).symm
    · exact Or.inr (hp _).symm

theorem reach_flip {p : S × Bool → S × Bool} {x y : S × Bool} (h : Reach p x y) :
    Reach p x (flipSlot y) := h.tail (Or.inl rfl)

theorem reach_link {p : S × Bool → S × Bool} {x y : S × Bool} (h : Reach p x y) :
    Reach p x (p y) := h.tail (Or.inr rfl)

/-- The light links of `M` are edges without loops and form one circuit: a two-colouring of the
slots that is constant along all of them is constant. -/
structure Light (M : MarkedPair S) : Prop where
  p_invol : ∀ x, M.p (M.p x) = x
  q_invol : ∀ x, M.q (M.q x) = x
  p_ne : ∀ x, M.p x ≠ x
  q_ne : ∀ x, M.q x ≠ x
  conn : ∀ d : S × Bool → Bool, (∀ x, d (M.p x) = d x) → (∀ x, d (M.q x) = d x) →
    ∀ x y, d x = d y

theorem Light.swap {M : MarkedPair S} (h : Light M) : Light M.swap :=
  ⟨h.q_invol, h.p_invol, h.q_ne, h.p_ne, fun d h1 h2 ↦ h.conn d h2 h1⟩

/-- The circuits other than the `P`-circuit through `x₀` have a connected union. -/
def RestConn (M : MarkedPair S) (x₀ : S × Bool) : Prop :=
  ∀ c : S × Bool → Bool, (∀ x, c (flipSlot x) = c x) → (∀ x, c (M.q x) = c x) →
    (∀ x, ¬ Reach M.p x₀ x → c (M.p x) = c x) → ∀ x y, c x = c y

theorem success_of_rest [Fintype S] {M : MarkedPair S} (hL : Light M) {x₀ : S × Bool}
    (h : RestConn M x₀) (hr : ¬ Reach M.p x₀ (M.root, false)) : M.Success := by
  classical
  have hs : ∀ x, Reach M.p x₀ (M.p x) ↔ Reach M.p x₀ x := fun x ↦
    ⟨fun k ↦ by simpa only [hL.p_invol] using reach_link k, reach_link⟩
  have hf : ∀ x, Reach M.p x₀ (flipSlot x) ↔ Reach M.p x₀ x := fun x ↦
    ⟨fun k ↦ by simpa only [Normal.flipSlot_flipSlot] using reach_flip k, reach_flip⟩
  let D : M.Links := ⟨fun x ↦ decide (Reach M.p x₀ x), fun _ ↦ false,
    fun x ↦ by simp only [hs], fun _ ↦ rfl⟩
  have hu : ∀ x, D.used x = true ↔ Reach M.p x₀ x := fun x ↦ by simp [D, Links.used]
  have hP : ∀ x, D.inP x = false ↔ ¬ Reach M.p x₀ x := fun x ↦ by simp [D]
  have flips : ∀ c : S × Bool → Bool, RespHeavy c none → ∀ x, c (flipSlot x) = c x := by
    rintro c hc ⟨s, b⟩
    have := hc s (by simp)
    cases b
    · exact this
    · exact this.symm
  refine ⟨D, ⟨⟨x₀, (hu _).mpr .refl⟩, fun x k ↦ absurd k.2 (by simp [D]), fun x k ↦ ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hu] at k ⊢; exact reach_flip k
  · intro x y hx hy
    rw [hu] at hx hy
    have hxy : Reach M.p x y := (reach_symm hL.p_invol hx).trans hy
    clear hy
    induction hxy with
    | refl => exact .refl
    | @tail u v huv e ih =>
      refine ih.tail ?_
      rcases e with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨decide_eq_true (hx.trans huv), e⟩)
  · intro b
    rw [← Bool.not_eq_true, hu]
    cases b
    · exact hr
    · intro k; exact hr (reach_flip k)
  · intro c h1 h2 h3
    exact h c (flips c h1) (fun x ↦ h3 x (by simp) (by simp) rfl)
      fun x hx ↦ h2 x (by simp) (by simp) ((hP x).mpr hx)
  · intro s₀ c h1 h2 h3
    have hq : ∀ x, c (M.q x) = c x := fun x ↦ h3 x (by simp) (by simp) rfl
    refine h c (fun x ↦ ?_) hq fun x hx ↦ h2 x (by simp) (by simp) ((hP x).mpr hx)
    refine no_bridge Normal.flipSlot_flipSlot Normal.flipSlot_ne hL.q_invol hL.q_ne
      (fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) c (s₀, false) (fun x _ ↦ hq x)
      ?_ x trivial
    rintro ⟨s, b⟩ - k1 k2
    have hne : s ≠ s₀ := by
      rintro rfl
      cases b
      · exact k1 rfl
      · exact k2 rfl
    have := h1 s (by simpa using hne)
    cases b
    · exact this
    · exact this.symm
  · intro z c h1 h2 h3
    refine h c (flips c h1) (fun x ↦ h3 x (by simp) (by simp) rfl) fun x hx ↦ ?_
    exact no_bridge hL.p_invol hL.p_ne Normal.flipSlot_flipSlot Normal.flipSlot_ne
      (fun x ↦ ¬ Reach M.p x₀ x) (fun x ↦ mt (hs x).mp) (fun x ↦ mt (hf x).mp) c z
      (fun x _ ↦ flips c h1 x)
      (fun x hx k1 k2 ↦ h2 x (by simpa using k1) (by simpa using k2) ((hP x).mpr hx)) x hx
  · intro z c h1 h2 h3
    refine h c (flips c h1) (fun x ↦ ?_) fun x hx ↦ h2 x (by simp) (by simp) ((hP x).mpr hx)
    exact no_bridge hL.q_invol hL.q_ne Normal.flipSlot_flipSlot Normal.flipSlot_ne
      (fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) c z (fun x _ ↦ flips c h1 x)
      (fun x _ k1 k2 ↦ h3 x (by simpa using k1) (by simpa using k2) rfl) x trivial

/-! ## The intersection graph of the circuits -/

/-- The circuits of heavy edges and links `p`. -/
def circ (p : S × Bool → S × Bool) (hp : ∀ x, p (p x) = x) : Setoid (S × Bool) where
  r := Reach p
  iseqv := ⟨fun _ ↦ .refl, reach_symm hp, fun h h' ↦ h.trans h'⟩

/-- Without a success the heavy edges form a Hamilton circuit with the links of `P`, and also
with those of `Q`. -/
theorem valid_of_no_success [Fintype S] {M : MarkedPair S} (hL : Light M) (h : ¬ M.Success) :
    M.IsValid := by
  classical
  let sP := circ M.p hL.p_invol
  let sQ := circ M.q hL.q_invol
  let cP : S × Bool → Quotient sP := Quotient.mk sP
  let cQ : S × Bool → Quotient sQ := Quotient.mk sQ
  have eP : ∀ x y, cP x = cP y ↔ Reach M.p x y := fun x y ↦ Quotient.eq (r := sP)
  have eQ : ∀ x y, cQ x = cQ y ↔ Reach M.q x y := fun x y ↦ Quotient.eq (r := sQ)
  have oP : ∀ x, Reach M.p (cP x).out x := fun x ↦ (eP _ _).mp (Quotient.out_eq _)
  have oQ : ∀ x, Reach M.q (cQ x).out x := fun x ↦ (eQ _ _).mp (Quotient.out_eq _)
  let R : Quotient sP ⊕ Quotient sQ → Quotient sP ⊕ Quotient sQ → Prop :=
    fun u v ↦ ∃ x, u = .inl (cP x) ∧ v = .inr (cQ x)
  have hall : ColConn R Finset.univ := by
    intro d hd
    have h0 : ∀ x, d (.inl (cP x)) = d (.inr (cQ x)) := fun x ↦
      hd _ (Finset.mem_univ _) _ (Finset.mem_univ _) ⟨x, rfl, rfl⟩
    have h1 := hL.conn (fun x ↦ d (.inl (cP x)))
      (fun x ↦ by
        have : cP (M.p x) = cP x := (eP _ _).mpr (reach_symm hL.p_invol (reach_link .refl))
        simp only [this])
      (fun x ↦ by
        have : cQ (M.q x) = cQ x := (eQ _ _).mpr (reach_symm hL.q_invol (reach_link .refl))
        simp only [h0, this])
    have h2 : ∀ v, ∃ x, d v = d (.inl (cP x)) := by
      rintro (v | v)
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep v; exact ⟨x, rfl⟩
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep v; exact ⟨x, (h0 x).symm⟩
    intro u _ v _
    obtain ⟨x, hx⟩ := h2 u
    obtain ⟨y, hy⟩ := h2 v
    rw [hx, hy]; exact h1 x y
  let r : S × Bool := (M.root, false)
  let X : Finset (Quotient sP ⊕ Quotient sQ) := {.inl (cP r), .inr (cQ r)}
  have hX : ColConn R X := by
    intro d hd
    have h0 := hd (.inl (cP r)) (by simp [X]) (.inr (cQ r)) (by simp [X]) ⟨r, rfl, rfl⟩
    have h3 : ∀ a ∈ X, d a = d (.inr (cQ r)) := by
      intro a ha
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h0
      · rfl
    intro a ha b hb
    rw [h3 a ha, h3 b hb]
  by_cases hU : X = Finset.univ
  · refine ⟨hL.p_invol, hL.q_invol, hL.p_ne, hL.q_ne, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have : ∀ x, cP x = cP r := fun x ↦ by
        have := Finset.mem_univ (Sum.inl (cP x) : Quotient sP ⊕ Quotient sQ)
        rw [← hU] at this
        simpa [X] using this
      exact (eP _ _).mp ((this x).trans (this y).symm)
    · have : ∀ x, cQ x = cQ r := fun x ↦ by
        have := Finset.mem_univ (Sum.inr (cQ x) : Quotient sP ⊕ Quotient sQ)
        rw [← hU] at this
        simpa [X] using this
      exact (eQ _ _).mp ((this x).trans (this y).symm)
  · exfalso
    obtain ⟨v, hv, hc⟩ := exists_leaf hall _ X rfl ⟨.inl (cP r), by simp [X]⟩ hX hU
    -- a colouring of the slots that is constant on the circuits other than `v`
    have key : ∀ c : S × Bool → Bool,
        (∀ x, Sum.inl (cP x) ≠ v → c (cP x).out = c x) →
        (∀ x, Sum.inr (cQ x) ≠ v → c (cQ x).out = c x) →
        ∀ a b, a ≠ v → b ≠ v → Sum.elim (fun u ↦ c u.out) (fun u ↦ c u.out) a =
          Sum.elim (fun u : Quotient sP ↦ c u.out) (fun u : Quotient sQ ↦ c u.out) b := by
      intro c h1 h2 a b ha hb
      refine hc _ ?_ a (by simp [ha]) b (by simp [hb])
      rintro _ hu _ hw ⟨x, rfl, rfl⟩
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [h1 x (Finset.ne_of_mem_erase hu), h2 x (Finset.ne_of_mem_erase hw)]
    have along : ∀ (p : S × Bool → S × Bool) (c : S × Bool → Bool) (x y : S × Bool),
        Reach p x y → (∀ z, Reach p x z → c (flipSlot z) = c z ∧ c (p z) = c z) →
        c x = c y := by
      intro p c x y hxy hc
      induction hxy with
      | refl => rfl
      | tail h1 h2 ih =>
        rcases h2 with rfl | rfl
        · rw [(hc _ h1).1, ih]
        · rw [(hc _ h1).2, ih]
    rcases v with v | v
    · obtain ⟨x₀, rfl⟩ := Quotient.exists_rep v
      apply h
      refine success_of_rest hL (x₀ := x₀) ?_ fun k ↦ hv ?_
      · intro c h1 h2 h3 x y
        have k1 : ∀ x, c (cQ x).out = c x := fun x ↦
          along M.q c _ _ (oQ x) fun z _ ↦ ⟨h1 z, h2 z⟩
        have := key c (fun x hx ↦ along M.p c _ _ (oP x) fun z hz ↦ ⟨h1 z, h3 z fun k ↦ hx ?_⟩)
          (fun x _ ↦ k1 x) (.inr (cQ x)) (.inr (cQ y)) (by simp) (by simp)
        · simpa only [Sum.elim_inr, k1] using this
        · exact congrArg Sum.inl ((eP _ _).mpr
            (reach_symm hL.p_invol (k.trans ((reach_symm hL.p_invol hz).trans (oP x)))))
      · have : cP x₀ = cP r := (eP _ _).mpr k
        change Sum.inl (cP x₀) ∈ X
        simp [X, this]
    · obtain ⟨x₀, rfl⟩ := Quotient.exists_rep v
      apply h
      refine Normal.success_swap (M := M.swap)
        (success_of_rest hL.swap (x₀ := x₀) ?_ fun k ↦ hv ?_)
      · intro c h1 h2 h3 x y
        have k1 : ∀ x, c (cP x).out = c x := fun x ↦
          along M.p c _ _ (oP x) fun z _ ↦ ⟨h1 z, h2 z⟩
        have := key c (fun x _ ↦ k1 x)
          (fun x hx ↦ along M.q c _ _ (oQ x) fun z hz ↦ ⟨h1 z, h3 z fun k ↦ hx ?_⟩)
          (.inl (cP x)) (.inl (cP y)) (by simp) (by simp)
        · simpa only [Sum.elim_inl, k1] using this
        · exact congrArg Sum.inr ((eQ _ _).mpr
            (reach_symm hL.q_invol (Relation.ReflTransGen.trans k
              ((reach_symm hL.q_invol hz).trans (oQ x)))))
      · have : cQ x₀ = cQ r := (eQ _ _).mpr k
        change Sum.inr (cQ x₀) ∈ X
        simp [X, this]

end Chord
end RemovableCircuits
end GraphPuzzles
