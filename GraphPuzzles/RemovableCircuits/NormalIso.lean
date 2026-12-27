module

public import GraphPuzzles.RemovableCircuits.RootedDefs

@[expose] public section

/-!
# Isomorphisms of marked pairs

Validity, successes and reducibility are transported along isomorphisms and along the exchange
of `P` and `Q`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

open MarkedPair

variable {S S' : Type}

@[simp] theorem flipSlot_flipSlot (x : S × Bool) : flipSlot (flipSlot x) = x := by
  simp [flipSlot]

theorem flipSlot_ne (x : S × Bool) : flipSlot x ≠ x := by
  intro h
  have := congrArg Prod.snd h
  simp [flipSlot] at this

/-- The inverse of an isomorphism. -/
def isoSymm {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') : Iso M' M where
  slot := e.slot.symm
  map_flip x := by rw [Equiv.symm_apply_eq, e.map_flip, Equiv.apply_symm_apply]
  map_p x := by rw [Equiv.symm_apply_eq, e.map_p, Equiv.apply_symm_apply]
  map_q x := by rw [Equiv.symm_apply_eq, e.map_q, Equiv.apply_symm_apply]
  map_root := by
    have h := e.map_root
    rcases hx : e.slot (M.root, false) with ⟨s, b⟩
    rw [hx] at h
    simp only at h
    subst h
    cases b
    · rw [← hx, Equiv.symm_apply_apply]
    · have h2 : (M'.root, false) = e.slot (flipSlot (M.root, false)) := by
        rw [e.map_flip, hx]; rfl
      rw [h2, Equiv.symm_apply_apply]; rfl

theorem iso_snd {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') (s : S) (b : Bool) :
    e.slot (s, b) = ((e.slot (s, false)).1, xor b (e.slot (s, false)).2) := by
  cases b
  · simp
  · have := e.map_flip (s, false)
    simp only [flipSlot, Bool.not_false] at this
    rw [this]; simp

theorem iso_fst {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') (x : S × Bool) :
    (e.slot x).1 = (e.slot (x.1, false)).1 := by
  rcases x with ⟨s, b⟩; rw [iso_snd]

/-- The bijection of the sites. -/
def isoSite {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') : S ≃ S' where
  toFun s := (e.slot (s, false)).1
  invFun s := (e.slot.symm (s, false)).1
  left_inv s := by
    have h := iso_fst (isoSymm e) (e.slot (s, false))
    simp only [isoSymm, Equiv.symm_apply_apply] at h
    exact h.symm
  right_inv s := by
    have h := iso_fst e (e.slot.symm (s, false))
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

theorem reach_map {α β : Type} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → r' (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r' (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail (h _ _ h2)

theorem valid_of_iso {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') (h : M.IsValid) :
    M'.IsValid where
  p_invol x := by
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    rw [← e.map_p, ← e.map_p, h.p_invol]
  q_invol x := by
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    rw [← e.map_q, ← e.map_q, h.q_invol]
  p_ne x := by
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    rw [← e.map_p]
    exact fun hh ↦ h.p_ne x (e.slot.injective hh)
  q_ne x := by
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    rw [← e.map_q]
    exact fun hh ↦ h.q_ne x (e.slot.injective hh)
  hamP x y := by
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    obtain ⟨y, rfl⟩ := e.slot.surjective y
    refine reach_map e.slot ?_ (h.hamP x y)
    rintro a b (rfl | rfl)
    · exact .inl (e.map_flip a)
    · exact .inr (e.map_p a)
  hamQ x y := by
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    obtain ⟨y, rfl⟩ := e.slot.surjective y
    refine reach_map e.slot ?_ (h.hamQ x y)
    rintro a b (rfl | rfl)
    · exact .inl (e.map_flip a)
    · exact .inr (e.map_q a)

/-- The image of a set of links. -/
def mapLinks {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') (D : M.Links) : M'.Links where
  inP x := D.inP (e.slot.symm x)
  inQ x := D.inQ (e.slot.symm x)
  symP x := by
    have := (isoSymm e).map_p x
    simp only [isoSymm] at this
    rw [this, D.symP]
  symQ x := by
    have := (isoSymm e).map_q x
    simp only [isoSymm] at this
    rw [this, D.symQ]

theorem mapLinks_used {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') (D : M.Links)
    (x : S × Bool) : (mapLinks e D).used (e.slot x) = D.used x := by
  simp [mapLinks, Links.used]

theorem respHeavy_iff (c : S × Bool → Bool) (s₀ : Option S) :
    RespHeavy c s₀ ↔ ∀ x, some x.1 ≠ s₀ → c (flipSlot x) = c x := by
  constructor
  · rintro h ⟨s, b⟩ hs
    cases b
    · exact h s hs
    · exact (h s hs).symm
  · exact fun h s hs ↦ h (s, false) hs

theorem respHeavy_iso {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M')
    {c : S' × Bool → Bool} {s₀ : Option S'} (h : RespHeavy c s₀) :
    RespHeavy (fun x ↦ c (e.slot x)) (s₀.map (isoSite e).symm) := by
  rw [respHeavy_iff] at h ⊢
  intro x hx
  rw [e.map_flip]
  refine h _ ?_
  rintro rfl
  apply hx
  rw [Option.map_some, iso_fst]
  exact congrArg some ((isoSite e).symm_apply_apply x.1).symm

theorem respP_iso {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') {D : M.Links}
    {c : S' × Bool → Bool} {x₀ : Option (S' × Bool)} (h : (mapLinks e D).RespP c x₀) :
    D.RespP (fun x ↦ c (e.slot x)) (x₀.map e.slot.symm) := by
  intro x h1 h2 h3
  simp only
  rw [e.map_p]
  refine h _ ?_ ?_ (by simpa [mapLinks] using h3)
  · rintro rfl; simp at h1
  · rintro rfl; rw [← e.map_p] at h2; simp at h2

theorem respQ_iso {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M') {D : M.Links}
    {c : S' × Bool → Bool} {x₀ : Option (S' × Bool)} (h : (mapLinks e D).RespQ c x₀) :
    D.RespQ (fun x ↦ c (e.slot x)) (x₀.map e.slot.symm) := by
  intro x h1 h2 h3
  simp only
  rw [e.map_q]
  refine h _ ?_ ?_ (by simpa [mapLinks] using h3)
  · rintro rfl; simp at h1
  · rintro rfl; rw [← e.map_q] at h2; simp at h2

theorem success_of_iso {M : MarkedPair S} {M' : MarkedPair S'} (e : Iso M M')
    (h : M.Success) : M'.Success := by
  obtain ⟨D, hA, hr, hR⟩ := h
  have key : ∀ (c : S' × Bool → Bool), (∀ x y, c (e.slot x) = c (e.slot y)) →
      ∀ x y, c x = c y := fun c h x y ↦ by
    simpa using h (e.slot.symm x) (e.slot.symm y)
  refine ⟨mapLinks e D, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hA.nonempty
    exact ⟨e.slot x, by rw [mapLinks_used, hx]⟩
  · exact fun x ↦ hA.one _
  · intro x
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    rw [← e.map_flip, mapLinks_used, mapLinks_used]
    exact hA.closed x
  · intro x y
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    obtain ⟨y, rfl⟩ := e.slot.surjective y
    rw [mapLinks_used, mapLinks_used]
    intro hx hy
    refine reach_map e.slot ?_ (hA.connected x y hx hy)
    rintro a b (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact .inl (e.map_flip a)
    · exact .inr (.inl ⟨by simpa [mapLinks] using h, e.map_p a⟩)
    · exact .inr (.inr ⟨by simpa [mapLinks] using h, e.map_q a⟩)
  · intro b
    have h1 : ∃ b', (M'.root, b) = e.slot (M.root, b') := by
      refine ⟨xor b (e.slot (M.root, false)).2, ?_⟩
      rw [iso_snd, e.map_root]; simp
    obtain ⟨b', hb⟩ := h1
    rw [hb, mapLinks_used, hr]
  · exact fun c h1 h2 h3 ↦ key c
      (hR.conn _ (respHeavy_iso e h1) (respP_iso e h2) (respQ_iso e h3))
  · exact fun s₀ c h1 h2 h3 ↦ key c
      (hR.heavy _ _ (respHeavy_iso e h1) (respP_iso e h2) (respQ_iso e h3))
  · exact fun s₀ c h1 h2 h3 ↦ key c
      (hR.linkP _ _ (respHeavy_iso e h1) (respP_iso e h2) (respQ_iso e h3))
  · exact fun s₀ c h1 h2 h3 ↦ key c
      (hR.linkQ _ _ (respHeavy_iso e h1) (respP_iso e h2) (respQ_iso e h3))

/-! ## Relabelling the slots of single sites -/

/-- Exchange the two slots at the sites where `ρ` is `true`. -/
def twist (ρ : S → Bool) : S × Bool ≃ S × Bool where
  toFun x := (x.1, xor x.2 (ρ x.1))
  invFun x := (x.1, xor x.2 (ρ x.1))
  left_inv x := by simp
  right_inv x := by simp

/-- The marked pair with relabelled slots. -/
def twistPair (ρ : S → Bool) (M : MarkedPair S) : MarkedPair S where
  p x := twist ρ (M.p ((twist ρ).symm x))
  q x := twist ρ (M.q ((twist ρ).symm x))
  root := M.root

def twistIso (ρ : S → Bool) (M : MarkedPair S) : Iso M (twistPair ρ M) where
  slot := twist ρ
  map_flip x := by simp [twist, flipSlot]
  map_p x := by simp [twistPair]
  map_q x := by simp [twistPair]
  map_root := rfl

open Classical in
/-- The slots to be exchanged after a reduction: those of the images of the sites whose slots are
exchanged, except at the merged site. -/
noncomputable def pushTwist {S₁ : Type} (f : S → S₁) (i : S) (τ : S → Bool) (t : S₁) : Bool :=
  if h : t ≠ f i ∧ ∃ s, f s = t then τ h.2.choose else false

/-- A reduction is transported along an isomorphism, up to exchanging slots in the result. -/
theorem reduction_of_iso [DecidableEq S] [DecidableEq S'] {S₁ : Type} {M : MarkedPair S}
    {M' : MarkedPair S'} {M₁ : MarkedPair S₁} (e : Iso M M') (r : Reduction M M₁) :
    ∃ ρ, Nonempty (Reduction M' (twistPair ρ M₁)) := by
  set τ : S → Bool := fun s ↦ (e.slot (s, false)).2 with hτ
  set σ := isoSite e with hσ
  have hslot : ∀ s b, e.slot (s, b) = (σ s, xor b (τ s)) := fun s b ↦ iso_snd e s b
  set ρ := pushTwist r.f r.i τ with hρ
  have hρi : ρ (r.f r.i) = false := by simp [hρ, pushTwist]
  have hρs : ∀ s, s ≠ r.i → s ≠ r.j → ρ (r.f s) = τ s := by
    intro s h1 h2
    have hne : r.f s ≠ r.f r.i := by
      intro h
      rcases r.f_inj _ _ h with h | h | h
      · exact h1 h
      · exact h1 h.1
      · exact h2 h.1
    have hex : r.f s ≠ r.f r.i ∧ ∃ s', r.f s' = r.f s := ⟨hne, s, rfl⟩
    have hc := hex.2.choose_spec
    have : hex.2.choose = s := by
      rcases r.f_inj _ _ hc with h | h | h
      · exact h
      · exact absurd h.2 h2
      · exact absurd h.2 h1
    simp only [hρ, pushTwist, dite_eq_left hex, this]
  have hmap : ∀ x, slotMap (r.f ∘ σ.symm) (σ r.i) (σ r.j) (e.slot x) =
      twist ρ (slotMap r.f r.i r.j x) := by
    rintro ⟨s, b⟩
    rw [hslot]
    by_cases h1 : s = r.i
    · subst h1; simp [slotMap, twist, hρi]
    · by_cases h2 : s = r.j
      · subst h2; simp [slotMap, twist, hρi, h1]
      · simp [slotMap, twist, h1, h2, hρs s h1 h2]
  have hpt : ∀ b, (σ r.i, xor b (τ r.i)) = e.slot (r.i, b) := fun b ↦ (hslot _ _).symm
  refine ⟨ρ, ⟨{
    i := σ r.i
    j := σ r.j
    a := xor r.a (τ r.i)
    c := xor r.c (τ r.i)
    f := r.f ∘ σ.symm
    hij := fun h ↦ r.hij (σ.injective h)
    hp := ?_
    hq := ?_
    inner := ?_
    f_surj := r.f_surj.comp σ.symm.surjective
    f_ij := by simpa using r.f_ij
    f_inj := ?_
    map_p := ?_
    map_q := ?_
    root := ?_ }⟩⟩
  · rw [hpt, ← e.map_p, iso_fst, r.hp]; rfl
  · rw [hpt, ← e.map_q, iso_fst, r.hq]; rfl
  · rw [hpt, hpt, ← e.map_p, ← e.map_q]
    rcases r.inner with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h])
  · intro s t h
    rcases r.f_inj _ _ h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (σ.symm.injective h)
    · exact .inr (.inl ⟨(Equiv.symm_apply_eq _).1 h1, (Equiv.symm_apply_eq _).1 h2⟩)
    · exact .inr (.inr ⟨(Equiv.symm_apply_eq _).1 h1, (Equiv.symm_apply_eq _).1 h2⟩)
  · intro x
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    rw [hpt, ← e.map_p, ← e.map_p, hmap, hmap]
    intro h1 h2
    have := r.map_p x (fun h ↦ h1 (by rw [h])) (fun h ↦ h2 (by rw [h]))
    simp [twistPair, this]
  · intro x
    obtain ⟨x, rfl⟩ := e.slot.surjective x
    rw [hpt, ← e.map_q, ← e.map_q, hmap, hmap]
    intro h1 h2
    have := r.map_q x (fun h ↦ h1 (by rw [h])) (fun h ↦ h2 (by rw [h]))
    simp [twistPair, this]
  · have h1 : M'.root = σ M.root := e.map_root.symm
    simp [twistPair, r.root, h1]

theorem reducible_of_iso {S : Type} [Fintype S] [DecidableEq S] {M : MarkedPair S}
    (h : Reducible M) : ∀ {S' : Type} [Fintype S'] [DecidableEq S'] {M' : MarkedPair S'},
    Iso M M' → Reducible M' := by
  induction h with
  | single M hc =>
    intro S' _ _ M' e
    exact .single M' (by rw [← Fintype.card_congr (isoSite e), hc])
  | step M M₁ hr hv _ ih =>
    intro S' _ _ M' e
    obtain ⟨r⟩ := hr
    obtain ⟨ρ, hρ⟩ := reduction_of_iso e r
    exact .step M' (twistPair ρ M₁) hρ (valid_of_iso (twistIso ρ M₁) hv) (ih (twistIso ρ M₁))

theorem isoTransfer : IsoTransferStatement := by
  rintro S S' _ _ _ _ M M' ⟨e⟩
  exact ⟨valid_of_iso e, success_of_iso e, fun h ↦ reducible_of_iso h e⟩

/-! ## The exchange of `P` and `Q` -/

theorem valid_swap {M : MarkedPair S} (h : M.IsValid) : M.swap.IsValid :=
  ⟨h.q_invol, h.p_invol, h.q_ne, h.p_ne, h.hamQ, h.hamP⟩

theorem success_swap {M : MarkedPair S} (h : M.Success) : M.swap.Success := by
  obtain ⟨D, hA, hr, hR⟩ := h
  have hu : ∀ x, (⟨D.inQ, D.inP, D.symQ, D.symP⟩ : M.swap.Links).used x = D.used x :=
    fun x ↦ Bool.or_comm _ _
  refine ⟨⟨D.inQ, D.inP, D.symQ, D.symP⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa only [hu] using hA.nonempty
  · exact fun x h ↦ hA.one x h.symm
  · simpa only [hu] using hA.closed
  · intro x y
    rw [hu, hu]
    intro hx hy
    refine reach_map id ?_ (hA.connected x y hx hy)
    rintro a b (h | h | h)
    exacts [.inl h, .inr (.inr h), .inr (.inl h)]
  · exact fun b ↦ (hu _).trans (hr b)
  · exact fun c h1 h2 h3 ↦ hR.conn c h1 h3 h2
  · exact fun s₀ c h1 h2 h3 ↦ hR.heavy s₀ c h1 h3 h2
  · exact fun s₀ c h1 h2 h3 ↦ hR.linkQ s₀ c h1 h3 h2
  · exact fun s₀ c h1 h2 h3 ↦ hR.linkP s₀ c h1 h3 h2

/-- A reduction after the exchange. -/
def swapReduction [DecidableEq S] {M : MarkedPair S} {M' : MarkedPair S'} (r : Reduction M M') :
    Reduction M.swap M'.swap where
  i := r.i
  j := r.j
  a := r.c
  c := r.a
  f := r.f
  hij := r.hij
  hp := r.hq
  hq := r.hp
  inner := r.inner.imp Eq.symm Eq.symm
  f_surj := r.f_surj
  f_ij := r.f_ij
  f_inj := r.f_inj
  map_p := r.map_q
  map_q := r.map_p
  root := r.root

theorem reducible_swap {S : Type} [Fintype S] [DecidableEq S] {M : MarkedPair S}
    (h : Reducible M) : Reducible M.swap := by
  induction h with
  | single M hc => exact .single _ hc
  | step M M₁ hr hv _ ih => exact .step _ _ (hr.map swapReduction) (valid_swap hv) ih

theorem swapS : SwapStatement :=
  fun _ _ _ _ ↦ ⟨valid_swap, success_swap, reducible_swap⟩

end Normal
end RemovableCircuits
end GraphPuzzles
