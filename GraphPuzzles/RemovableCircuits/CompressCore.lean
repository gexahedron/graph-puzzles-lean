module

public import GraphPuzzles.RemovableCircuits.CompressPath

@[expose] public section

/-!
# Compression of segments: lifting a success

`Setup` collects the two circuits of a marked pair `M`, read from a site `v` along the chosen
segments to a site `w`, and those of the compressed pair `M'`.  `Setup.success` lifts a success.
The complementary segments, joined at `v` and `w`, form the closed walk `R`: either `R` has one
colour (contraction of `R`), or the only bichromatic edge is a bridge of `R`, which is bypassed
by the compressed graph without its root.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Compress

open MarkedPair

/-- At most one edge outside `D` is bichromatic. -/
structure AtMostOne {S : Type} {M : MarkedPair S} (D : M.Links) (c : S × Bool → Bool) : Prop where
  hh : ∀ s t, c (s, true) ≠ c (s, false) → c (t, true) ≠ c (t, false) → t = s
  pp : ∀ x y, D.inP x = false → c (M.p x) ≠ c x → D.inP y = false → c (M.p y) ≠ c y →
    y = x ∨ y = M.p x
  qq : ∀ x y, D.inQ x = false → c (M.q x) ≠ c x → D.inQ y = false → c (M.q y) ≠ c y →
    y = x ∨ y = M.q x
  hp : ∀ s x, c (s, true) ≠ c (s, false) → D.inP x = false → c (M.p x) = c x
  hq : ∀ s x, c (s, true) ≠ c (s, false) → D.inQ x = false → c (M.q x) = c x
  pq : ∀ x y, D.inP x = false → c (M.p x) ≠ c x → D.inQ y = false → c (M.q y) = c y

theorem residual_of {S : Type} {M : MarkedPair S} (D : M.Links) (ip : ∀ x, M.p (M.p x) = x)
    (iq : ∀ x, M.q (M.q x) = x) (h : ∀ c, AtMostOne D c → ∀ x y, c x = c y) :
    D.Residual2EC := by
  have np : ∀ c, D.RespP c none → ∀ x, D.inP x = false → c (M.p x) = c x := fun c hc x hx ↦
    hc x (by simp) (by simp) hx
  have nq : ∀ c, D.RespQ c none → ∀ x, D.inQ x = false → c (M.q x) = c x := fun c hc x hx ↦
    hc x (by simp) (by simp) hx
  have nh : ∀ c : S × Bool → Bool, RespHeavy c none → ∀ s, c (s, true) = c (s, false) :=
    fun c hc s ↦ hc s (by simp)
  constructor
  · intro c h1 h2 h3
    exact h c ⟨fun s t a ↦ absurd (nh c h1 s) a, fun x y a b ↦ absurd (np c h2 x a) b,
      fun x y a b ↦ absurd (nq c h3 x a) b, fun s x a ↦ absurd (nh c h1 s) a,
      fun s x a ↦ absurd (nh c h1 s) a, fun x y a b ↦ absurd (np c h2 x a) b⟩
  · intro s₀ c h1 h2 h3
    have key : ∀ s, c (s, true) ≠ c (s, false) → s = s₀ := fun s hs ↦ by
      by_contra hne
      exact hs (h1 s (by simpa using hne))
    exact h c ⟨fun s t a b ↦ (key t b).trans (key s a).symm,
      fun x y a b ↦ absurd (np c h2 x a) b,
      fun x y a b ↦ absurd (nq c h3 x a) b, fun s x _ b ↦ np c h2 x b,
      fun s x _ b ↦ nq c h3 x b, fun x y a b ↦ absurd (np c h2 x a) b⟩
  · intro x₀ c h1 h2 h3
    have key : ∀ x, D.inP x = false → c (M.p x) ≠ c x → x = x₀ ∨ M.p x = x₀ := fun x a b ↦ by
      by_contra hne
      push Not at hne
      exact b (h2 x (by simpa using hne.1) (by simpa using hne.2) a)
    refine h c ⟨fun s t a ↦ absurd (nh c h1 s) a, fun x y a b a' b' ↦ ?_,
      fun x y a b ↦ absurd (nq c h3 x a) b, fun s x a ↦ absurd (nh c h1 s) a,
      fun s x a ↦ absurd (nh c h1 s) a, fun x y _ _ b ↦ nq c h3 y b⟩
    rcases key x a b with e | e <;> rcases key y a' b' with e' | e'
    · exact Or.inl (e'.trans e.symm)
    · exact Or.inr (by rw [e, ← e', ip])
    · exact Or.inr (by rw [e, e'])
    · exact Or.inl (by rw [← ip y, e', ← e, ip])
  · intro x₀ c h1 h2 h3
    have key : ∀ x, D.inQ x = false → c (M.q x) ≠ c x → x = x₀ ∨ M.q x = x₀ := fun x a b ↦ by
      by_contra hne
      push Not at hne
      exact b (h3 x (by simpa using hne.1) (by simpa using hne.2) a)
    refine h c ⟨fun s t a ↦ absurd (nh c h1 s) a, fun x y a b ↦ absurd (np c h2 x a) b,
      fun x y a b a' b' ↦ ?_, fun s x a ↦ absurd (nh c h1 s) a,
      fun s x a ↦ absurd (nh c h1 s) a, fun x y a b ↦ absurd (np c h2 x a) b⟩
    rcases key x a b with e | e <;> rcases key y a' b' with e' | e'
    · exact Or.inl (e'.trans e.symm)
    · exact Or.inr (by rw [e, ← e', iq])
    · exact Or.inr (by rw [e, e'])
    · exact Or.inl (by rw [← iq y, e', ← e, iq])

theorem const_of_residual {S : Type} {M : MarkedPair S} (D : M.Links) (h : D.Residual2EC)
    (c : S × Bool → Bool) (hc : AtMostOne D c) (x y : S × Bool) : c x = c y := by
  by_cases h1 : ∃ s, c (s, true) ≠ c (s, false)
  · obtain ⟨s, hs⟩ := h1
    refine h.heavy s c (fun t ht ↦ ?_) (fun z _ _ hz ↦ hc.hp s z hs hz)
      (fun z _ _ hz ↦ hc.hq s z hs hz) x y
    by_contra hb
    exact ht (by rw [hc.hh s t hs hb])
  push Not at h1
  by_cases h2 : ∃ z, D.inP z = false ∧ c (M.p z) ≠ c z
  · obtain ⟨z, hz, hz'⟩ := h2
    refine h.linkP z c (fun t _ ↦ h1 t) (fun u hu hu' hd ↦ ?_)
      (fun u _ _ hu ↦ hc.pq z u hz hz' hu) x y
    by_contra hb
    rcases hc.pp u z hd hb hz hz' with e | e
    · exact hu (by rw [e])
    · exact hu' (by rw [e])
  push Not at h2
  by_cases h3 : ∃ z, D.inQ z = false ∧ c (M.q z) ≠ c z
  · obtain ⟨z, hz, hz'⟩ := h3
    refine h.linkQ z c (fun t _ ↦ h1 t) (fun u _ _ hu ↦ h2 u hu) (fun u hu hu' hd ↦ ?_) x y
    by_contra hb
    rcases hc.qq u z hd hb hz hz' with e | e
    · exact hu (by rw [e])
    · exact hu' (by rw [e])
  push Not at h3
  exact h.conn c (fun t _ ↦ h1 t) (fun u _ _ hu ↦ h2 u hu) (fun u _ _ hu ↦ h3 u hu) x y

/-- The two circuits of a marked pair and of its compression, read from `v` along the chosen
segments. -/
structure Setup {S S' : Type} (M : MarkedPair S) (M' : MarkedPair S') (N n : ℕ) where
  P : COrd M.p N
  Q : COrd M.q N
  P' : COrd M'.p n
  Q' : COrd M'.q n
  φ : S' → S
  ε : S' → Bool
  pw : ℕ
  qw : ℕ
  TP : Track P P' φ ε pw
  TQ : Track Q Q' φ ε qw
  rootP : P'.site 0 = M'.root
  rootQ : Q'.site 0 = M'.root
  common : P'.inn M'.root = Q'.inn M'.root
  v_eq : Q.site 0 = P.site 0
  w_eq : Q.site qw = P.site pw
  ret : ∀ x, 0 < P.pos x → P.pos x < pw → 0 < Q.pos x → Q.pos x < qw → ∃ k, φ k = x
  outer : (P.pos M.root = 0 ∨ pw ≤ P.pos M.root) ∧ (Q.pos M.root = 0 ∨ qw ≤ Q.pos M.root)

namespace Setup

variable {S S' : Type} {M : MarkedPair S} {M' : MarkedPair S'} {N n : ℕ} (A : Setup M M' N n)

theorem posP' (k : S') : A.P'.pos k ≠ 0 ↔ k ≠ M'.root := by
  rw [← A.rootP]
  constructor
  · rintro h rfl
    exact h (A.P'.pos_site 0 (Nat.zero_le _))
  · exact fun h h0 ↦ h (A.P'.site_eq h0).symm

theorem posQ' (k : S') : A.Q'.pos k ≠ 0 ↔ k ≠ M'.root := by
  rw [← A.rootQ]
  constructor
  · rintro h rfl
    exact h (A.Q'.pos_site 0 (Nat.zero_le _))
  · exact fun h h0 ↦ h (A.Q'.site_eq h0).symm

/-- The expansion of a set of links of the compressed pair. -/
def expand (D' : M'.Links) : M.Links where
  inP := Track.ex A.P A.P' A.φ A.pw D'.inP
  inQ := Track.ex A.Q A.Q' A.φ A.qw D'.inQ
  symP := A.TP.ex_symm D'.inP
  symQ := A.TQ.ex_symm D'.inQ

section alt

variable (D' : M'.Links) (hr : ∀ b, D'.used (M'.root, b) = false)
include hr

theorem rootfP (b : Bool) : D'.inP (A.P'.site 0, b) = false := by
  have := hr b
  rw [A.rootP]
  simp only [Links.used, Bool.or_eq_false_iff] at this
  exact this.1

theorem rootfQ (b : Bool) : D'.inQ (A.Q'.site 0, b) = false := by
  have := hr b
  rw [A.rootQ]
  simp only [Links.used, Bool.or_eq_false_iff] at this
  exact this.2

omit A in
theorem used_ne (y : S' × Bool) (h : D'.used y = true) : y.1 ≠ M'.root := by
  intro e
  have := hr y.2
  rw [← e] at this
  rw [this] at h
  exact absurd h (by simp)

omit hr in
theorem inP_emb (y : S' × Bool) (h : y.1 ≠ M'.root) :
    (A.expand D').inP (Track.emb A.φ A.ε y) = D'.inP y :=
  A.TP.ex_emb D'.inP D'.symP y ((A.posP' _).2 h)

omit hr in
theorem inQ_emb (y : S' × Bool) (h : y.1 ≠ M'.root) :
    (A.expand D').inQ (Track.emb A.φ A.ε y) = D'.inQ y :=
  A.TQ.ex_emb D'.inQ D'.symQ y ((A.posQ' _).2 h)

theorem inP_out (x : S) (h : A.P.pos x = 0 ∨ A.pw ≤ A.P.pos x) (b : Bool) :
    (A.expand D').inP (x, b) = false :=
  A.TP.ex_outside D'.inP D'.symP (A.rootfP D' hr) x h b

theorem inQ_out (x : S) (h : A.Q.pos x = 0 ∨ A.qw ≤ A.Q.pos x) (b : Bool) :
    (A.expand D').inQ (x, b) = false :=
  A.TQ.ex_outside D'.inQ D'.symQ (A.rootfQ D' hr) x h b

omit hr in
/-- Every site is retained or outside one of the two chosen segments. -/
theorem cases_site (x : S) : (∃ k, k ≠ M'.root ∧ A.φ k = x) ∨
    ((∀ k, A.φ k ≠ x ∨ k = M'.root) ∧
      ((A.P.pos x = 0 ∨ A.pw ≤ A.P.pos x) ∨ (A.Q.pos x = 0 ∨ A.qw ≤ A.Q.pos x))) := by
  by_cases h : ∃ k, k ≠ M'.root ∧ A.φ k = x
  · exact Or.inl h
  refine Or.inr ⟨fun k ↦ ?_, ?_⟩
  · by_cases hk : k = M'.root
    · exact Or.inr hk
    · exact Or.inl fun e ↦ h ⟨k, hk, e⟩
  · by_contra hc
    push Not at hc
    obtain ⟨k, hk⟩ := A.ret x (by omega) (by omega) (by omega) (by omega)
    refine h ⟨k, ?_, hk⟩
    rintro rfl
    have := A.TP.zero
    rw [A.rootP, hk] at this
    omega

theorem expand_alt (hD : D'.IsAltCircuit) : (A.expand D').IsAltCircuit := by
  have ne := used_ne D' hr
  have usedemb : ∀ y : S' × Bool, y.1 ≠ M'.root →
      (A.expand D').used (Track.emb A.φ A.ε y) = D'.used y := fun y hy ↦ by
    rw [Links.used, A.inP_emb D' y hy, A.inQ_emb D' y hy, Links.used]
  have embs : ∀ (k : S') (b : Bool), Track.emb A.φ A.ε (k, xor b (A.ε k)) = (A.φ k, b) :=
    fun k b ↦ by simp [Track.emb]
  constructor
  · obtain ⟨y, hy⟩ := hD.nonempty
    exact ⟨_, (usedemb y (ne y hy)).trans hy⟩
  · rintro ⟨x, b⟩ ⟨h1, h2⟩
    rcases A.cases_site x with ⟨k, hk, rfl⟩ | ⟨-, h | h⟩
    · rw [← embs, A.inP_emb D' _ hk] at h1
      rw [← embs, A.inQ_emb D' _ hk] at h2
      exact hD.one _ ⟨h1, h2⟩
    · rw [A.inP_out D' hr x h] at h1
      exact absurd h1 (by simp)
    · rw [A.inQ_out D' hr x h] at h2
      exact absurd h2 (by simp)
  · rintro ⟨x, b⟩ h
    rcases A.cases_site x with ⟨k, hk, rfl⟩ | ⟨hx, hx'⟩
    · rw [← embs, usedemb _ hk] at h
      have := hD.closed _ h
      rw [← usedemb _ hk, Track.emb_flip, embs] at this
      exact this
    · have z : (∃ k, k = M'.root ∧ A.φ k = x) → A.P.pos x = 0 := by
        rintro ⟨k, rfl, rfl⟩
        have := A.TP.zero
        rwa [A.rootP] at this
      have z' : (∃ k, k = M'.root ∧ A.φ k = x) → A.Q.pos x = 0 := by
        rintro ⟨k, rfl, rfl⟩
        have := A.TQ.zero
        rwa [A.rootQ] at this
      have eP : (A.expand D').inP (x, !b) = (A.expand D').inP (x, b) := by
        by_cases hc : A.P.pos x = 0 ∨ A.pw ≤ A.P.pos x
        · rw [A.inP_out D' hr x hc, A.inP_out D' hr x hc]
        · push Not at hc
          exact A.TP.ex_private D'.inP x (by omega) hc.2
            (fun k hk ↦ (hx k).elim (fun h ↦ h hk) fun h ↦ hc.1 (z ⟨k, h, hk⟩)) b
      have eQ : (A.expand D').inQ (x, !b) = (A.expand D').inQ (x, b) := by
        by_cases hc : A.Q.pos x = 0 ∨ A.qw ≤ A.Q.pos x
        · rw [A.inQ_out D' hr x hc, A.inQ_out D' hr x hc]
        · push Not at hc
          exact A.TQ.ex_private D'.inQ x (by omega) hc.2
            (fun k hk ↦ (hx k).elim (fun h ↦ h hk) fun h ↦ hc.1 (z' ⟨k, h, hk⟩)) b
      rw [Links.used] at h ⊢
      simp only [flipSlot]
      rw [eP, eQ, h]
  · set D := A.expand D' with hDdef
    let step : S × Bool → S × Bool → Prop := fun a b ↦
      b = flipSlot a ∨ (D.inP a = true ∧ b = M.p a) ∨ (D.inQ a = true ∧ b = M.q a)
    let E := Relation.ReflTransGen step
    have stepsymm : ∀ a b, step a b → step b a := by
      rintro a b (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact Or.inl (by simp [flipSlot])
      · exact Or.inr (Or.inl ⟨by rw [D.symP, h], (A.P.invol a).symm⟩)
      · exact Or.inr (Or.inr ⟨by rw [D.symQ, h], (A.Q.invol a).symm⟩)
    have Er : ∀ x, E x x := fun _ ↦ Relation.ReflTransGen.refl
    have Et : ∀ x y z, E x y → E y z → E x z := fun _ _ _ ↦ Relation.ReflTransGen.trans
    have Es : ∀ x y, E x y → E y x := fun x y h ↦ by
      induction h with
      | refl => exact Er _
      | tail _ h2 ih => exact Relation.ReflTransGen.head (stepsymm _ _ h2) ih
    have EF : ∀ x, E x (flipSlot x) := fun x ↦ Relation.ReflTransGen.single (Or.inl rfl)
    have EP : ∀ x, D.inP x = true → E x (M.p x) := fun x h ↦
      Relation.ReflTransGen.single (Or.inr (Or.inl ⟨h, rfl⟩))
    have EQ : ∀ x, D.inQ x = true → E x (M.q x) := fun x h ↦
      Relation.ReflTransGen.single (Or.inr (Or.inr ⟨h, rfl⟩))
    have nP : ∀ y, D'.inP y = true → A.P'.pos y.1 ≠ 0 := fun y h ↦
      (A.posP' _).2 (ne y (by simp [Links.used, h]))
    have nQ : ∀ y, D'.inQ y = true → A.Q'.pos y.1 ≠ 0 := fun y h ↦
      (A.posQ' _).2 (ne y (by simp [Links.used, h]))
    have near : ∀ x, D.used x = true → ∃ y, D'.used y = true ∧ E (Track.emb A.φ A.ε y) x := by
      intro x hx
      rw [Links.used, Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · obtain ⟨y, h1, h2⟩ := A.TP.ex_to_emb D'.inP E Er Et EP EF nP x hx
        exact ⟨y, by simp [Links.used, h1], h2⟩
      · obtain ⟨y, h1, h2⟩ := A.TQ.ex_to_emb D'.inQ E Er Et EQ EF nQ x hx
        exact ⟨y, by simp [Links.used, h1], h2⟩
    intro x y hx hy
    obtain ⟨x', hx', ex⟩ := near x hx
    obtain ⟨y', hy', ey⟩ := near y hy
    refine Et _ _ _ (Es _ _ ex) (Et _ _ _ ?_ ey)
    have h := hD.connected x' y' hx' hy'
    clear hy ey hy'
    induction h with
    | refl => exact Er _
    | tail _ h2 ih =>
      refine Et _ _ _ ih ?_
      rcases h2 with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rw [Track.emb_flip]
        exact EF _
      · exact A.TP.emb_link D'.inP E Er Et Es EP EF D'.symP nP _ h
      · exact A.TQ.emb_link D'.inQ E Er Et Es EQ EF D'.symQ nQ _ h

end alt

end Setup

end Compress
end RemovableCircuits
end GraphPuzzles
