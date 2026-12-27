module

public import GraphPuzzles.RemovableCircuits.NormalGeo

@[expose] public section

/-!
# Explicit sets of links in a normal form

A set of links is given by the positions of its links along `P` and along `Q`.  The conditions
for a success become statements about the two sequences of colours read along `P` and `Q`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

open MarkedPair

variable {S : Type} {N : ℕ}

/-! ## At most one broken edge -/

/-- At most one edge outside `D` joins slots of different colours. -/
structure Few {M : MarkedPair S} (D : M.Links) (c : S × Bool → Bool) : Prop where
  pp : ∀ x y, D.inP x = false → D.inP y = false → c (M.p x) ≠ c x → c (M.p y) ≠ c y →
    x = y ∨ x = M.p y
  qq : ∀ x y, D.inQ x = false → D.inQ y = false → c (M.q x) ≠ c x → c (M.q y) ≠ c y →
    x = y ∨ x = M.q y
  hh : ∀ x y, c (flipSlot x) ≠ c x → c (flipSlot y) ≠ c y → x.1 = y.1
  pq : ∀ x y, D.inP x = false → c (M.p x) ≠ c x → D.inQ y = false → c (M.q y) = c y
  ph : ∀ x y, D.inP x = false → c (M.p x) ≠ c x → c (flipSlot y) = c y
  qh : ∀ x y, D.inQ x = false → c (M.q x) ≠ c x → c (flipSlot y) = c y

theorem respP_at {M : MarkedPair S} {D : M.Links} {c : S × Bool → Bool} {x₀ : S × Bool}
    (h : D.RespP c (some x₀)) (x : S × Bool) (hx : D.inP x = false) (hb : c (M.p x) ≠ c x) :
    x = x₀ ∨ M.p x = x₀ := by
  by_contra hh
  rw [not_or] at hh
  exact hb (h x (by simpa using hh.1) (by simpa using hh.2) hx)

theorem respQ_at {M : MarkedPair S} {D : M.Links} {c : S × Bool → Bool} {x₀ : S × Bool}
    (h : D.RespQ c (some x₀)) (x : S × Bool) (hx : D.inQ x = false) (hb : c (M.q x) ≠ c x) :
    x = x₀ ∨ M.q x = x₀ := by
  by_contra hh
  rw [not_or] at hh
  exact hb (h x (by simpa using hh.1) (by simpa using hh.2) hx)

theorem respHeavy_none {c : S × Bool → Bool} (h : RespHeavy c none) (x : S × Bool) :
    c (flipSlot x) = c x := (respHeavy_iff c none).1 h x (by simp)

theorem respP_none {M : MarkedPair S} {D : M.Links} {c : S × Bool → Bool}
    (h : D.RespP c none) (x : S × Bool) (hx : D.inP x = false) : c (M.p x) = c x :=
  h x (by simp) (by simp) hx

theorem respQ_none {M : MarkedPair S} {D : M.Links} {c : S × Bool → Bool}
    (h : D.RespQ c none) (x : S × Bool) (hx : D.inQ x = false) : c (M.q x) = c x :=
  h x (by simp) (by simp) hx

theorem residual_of_few {M : MarkedPair S} (hM : M.IsValid) (D : M.Links)
    (h : ∀ c, Few D c → ∀ x y, c x = c y) : D.Residual2EC where
  conn c h1 h2 h3 := by
    have a1 := respHeavy_none h1
    have a2 := respP_none h2
    have a3 := respQ_none h3
    exact h c ⟨fun x _ hx _ hb ↦ absurd (a2 x hx) hb, fun x _ hx _ hb ↦ absurd (a3 x hx) hb,
      fun x _ hb ↦ absurd (a1 x) hb, fun _ y _ _ hy ↦ a3 y hy, fun _ y _ _ ↦ a1 y,
      fun _ y _ _ ↦ a1 y⟩
  heavy s₀ c h1 h2 h3 := by
    have a1 : ∀ x, c (flipSlot x) ≠ c x → x.1 = s₀ := fun x hx ↦ by
      by_contra hh
      exact hx ((respHeavy_iff c _).1 h1 x (by simpa using hh))
    have a2 := respP_none h2
    have a3 := respQ_none h3
    exact h c ⟨fun x _ hx _ hb ↦ absurd (a2 x hx) hb, fun x _ hx _ hb ↦ absurd (a3 x hx) hb,
      fun x y hx hy ↦ (a1 x hx).trans (a1 y hy).symm, fun _ y _ _ hy ↦ a3 y hy,
      fun x _ hx hb ↦ absurd (a2 x hx) hb, fun x _ hx hb ↦ absurd (a3 x hx) hb⟩
  linkP x₀ c h1 h2 h3 := by
    have a1 := respHeavy_none h1
    have a2 := respP_at h2
    have a3 := respQ_none h3
    refine h c ⟨fun x y hx hy hbx hby ↦ ?_, fun x _ hx _ hb ↦ absurd (a3 x hx) hb,
      fun x _ hb ↦ absurd (a1 x) hb, fun _ y _ _ hy ↦ a3 y hy, fun _ y _ _ ↦ a1 y,
      fun _ y _ _ ↦ a1 y⟩
    rcases a2 x hx hbx with h1 | h1 <;> rcases a2 y hy hby with h2 | h2
    · exact .inl (h1.trans h2.symm)
    · exact .inr (h1.trans h2.symm)
    · exact .inr (by rw [h2, ← h1, hM.p_invol])
    · exact .inl (by rw [← hM.p_invol x, h1, ← h2, hM.p_invol])
  linkQ x₀ c h1 h2 h3 := by
    have a1 := respHeavy_none h1
    have a2 := respP_none h2
    have a3 := respQ_at h3
    refine h c ⟨fun x _ hx _ hb ↦ absurd (a2 x hx) hb, fun x y hx hy hbx hby ↦ ?_,
      fun x _ hb ↦ absurd (a1 x) hb, fun x _ hx hb ↦ absurd (a2 x hx) hb, fun _ y _ _ ↦ a1 y,
      fun _ y _ _ ↦ a1 y⟩
    rcases a3 x hx hbx with h1 | h1 <;> rcases a3 y hy hby with h2 | h2
    · exact .inl (h1.trans h2.symm)
    · exact .inr (h1.trans h2.symm)
    · exact .inr (by rw [h2, ← h1, hM.q_invol])
    · exact .inl (by rw [← hM.q_invol x, h1, ← h2, hM.q_invol])

/-! ## Sets of links given by positions -/

theorem sub_add_val (x : Fin (N + 1)) : x - 1 + 1 = x := by abel

/-- The links of `P` at the positions in `A` and the links of `Q` at the positions in `B`; the
link at the position `k` joins the sites at the positions `k` and `k + 1`. -/
def posLinks (g : Geo N) (A B : ℕ → Bool) : g.toMarkedPair.Links where
  inP x := if x.2 = true then A x.1.1 else A (x.1 - 1).1
  inQ x := if x.2 = !g.sign x.1 then B (g.qpos x.1).1 else B (g.qpos x.1 - 1).1
  symP x := by
    rcases x with ⟨k, b⟩
    cases b <;> simp [Geo.toMarkedPair]
  symQ x := by
    rcases x with ⟨k, b⟩
    by_cases h : b = !g.sign k <;> simp [Geo.toMarkedPair, h]

variable (g : Geo N) (A B : ℕ → Bool)

theorem inP_wP (k : ℕ) (hk : k ≤ N) : (posLinks g A B).inP (wP N (2 * k + 1)) = A k := by
  rw [wP_odd]
  simp [posLinks, site_val, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]

theorem inQ_wQ (k : ℕ) (hk : k ≤ N) : (posLinks g A B).inQ (wQ g (2 * k + 1)) = B k := by
  rw [wQ_odd]
  simp [posLinks, site_val, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]

/-- The step from the position `n` to the next slot is an edge outside the set of links and
joins different colours. -/
def Br (f : ℕ → Bool) (A : ℕ → Bool) (n : ℕ) : Prop :=
  f (n + 1) ≠ f n ∧ (n % 2 = 1 → A (n / 2) = false)

theorem br_even {f A : ℕ → Bool} {k : ℕ} (h : Br f A (2 * k)) : f (2 * k + 1) ≠ f (2 * k) := h.1

theorem br_odd {f A : ℕ → Bool} {k : ℕ} (h : Br f A (2 * k + 1)) :
    f (2 * k + 2) ≠ f (2 * k + 1) ∧ A k = false := by
  have h2 := h.2 (by omega)
  rw [show (2 * k + 1) / 2 = k by omega] at h2
  exact ⟨h.1, h2⟩

/-- The two sequences of colours read along `P` and `Q`. -/
structure SeqPair (f f' : ℕ → Bool) : Prop where
  perP : f (2 * N + 2) = f 0
  perQ : f' (2 * N + 2) = f' 0
  root0 : f 0 = if g.sgRoot then f' 1 else f' 0
  root1 : f 1 = if g.sgRoot then f' 0 else f' 1
  site0 : ∀ z : Fin N, f (2 * z.1 + 2) =
    if g.sg z then f' (2 * (g.ht z).1 + 3) else f' (2 * (g.ht z).1 + 2)
  site1 : ∀ z : Fin N, f (2 * z.1 + 3) =
    if g.sg z then f' (2 * (g.ht z).1 + 2) else f' (2 * (g.ht z).1 + 3)
  onceP : ∀ n m, n < 2 * N + 2 → m < 2 * N + 2 → Br f A n → Br f A m → n = m
  onceQ : ∀ n m, n < 2 * N + 2 → m < 2 * N + 2 → Br f' B n → Br f' B m → n = m
  both : ∀ n m, n < 2 * N + 2 → m < 2 * N + 2 → Br f A n → Br f' B m →
    (n = 0 ∧ m = 0) ∨ ∃ z : Fin N, n = 2 * z.1 + 2 ∧ m = 2 * (g.ht z).1 + 2

theorem wP_succ (z : Fin N) (b : Bool) : wP N (2 * z.1 + 2 + b.toNat) = (z.succ, b) := by
  cases b
  · exact (wP_even' z.1).trans (by rw [site_fin_succ])
  · exact (wP_odd (z.1 + 1)).trans (by rw [site_fin_succ])

theorem wQ_two (z : Fin N) : wQ g (2 * (g.ht z).1 + 2) = (z.succ, g.sg z) := by
  have := wQ_even g ((g.ht z).1 + 1)
  rw [site_fin_succ, qsite_succ, Equiv.symm_apply_apply, sign_succ] at this
  exact this

theorem wQ_three (z : Fin N) : wQ g (2 * (g.ht z).1 + 3) = (z.succ, !g.sg z) := by
  have := wQ_odd g ((g.ht z).1 + 1)
  rw [site_fin_succ, qsite_succ, Equiv.symm_apply_apply, sign_succ] at this
  exact this

theorem reader_once {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (hw : Reader T r w)
    (L : S × Bool → Bool) (A : ℕ → Bool) (hL : ∀ k, k < T → L (w (2 * k + 1)) = A k)
    (c : S × Bool → Bool)
    (hl : ∀ x y, L x = false → L y = false → c (r x) ≠ c x → c (r y) ≠ c y → x = y ∨ x = r y)
    (hh : ∀ x y, c (flipSlot x) ≠ c x → c (flipSlot y) ≠ c y → x.1 = y.1)
    (hx : ∀ x y, L x = false → c (r x) ≠ c x → c (flipSlot y) = c y)
    (n m : ℕ) (hn : n < 2 * T) (hm : m < 2 * T)
    (h1 : Br (fun k ↦ c (w k)) A n) (h2 : Br (fun k ↦ c (w k)) A m) : n = m := by
  rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' m with ⟨b, rfl | rfl⟩
  · have e1 := br_even h1
    have e2 := br_even h2
    simp only [hw.flip] at e1 e2
    have e3 := hh _ _ e1 e2
    by_cases h : (w (2 * a)).2 = (w (2 * b)).2
    · exact hw.inj _ _ hn hm (Prod.ext e3 h)
    · have : w (2 * a) = w (2 * b + 1) := by
        rw [hw.flip]
        refine Prod.ext e3 ?_
        change _ = !_
        revert h
        cases (w (2 * a)).2 <;> cases (w (2 * b)).2 <;> simp
      have := hw.inj _ _ hn (by omega) this
      omega
  · have e1 := br_even h1
    obtain ⟨e2, e3⟩ := br_odd h2
    simp only [hw.flip, hw.link] at e1 e2
    rw [← hL b (by omega), hw.flip] at e3
    exact absurd (hx _ _ e3 e2) e1
  · have e1 := br_even h2
    obtain ⟨e2, e3⟩ := br_odd h1
    simp only [hw.flip, hw.link] at e1 e2
    rw [← hL a (by omega), hw.flip] at e3
    exact absurd (hx _ _ e3 e2) e1
  · obtain ⟨e1, e2⟩ := br_odd h1
    obtain ⟨e3, e4⟩ := br_odd h2
    rw [← hL a (by omega)] at e2
    rw [← hL b (by omega)] at e4
    simp only [hw.link] at e1 e3
    rcases hl _ _ e2 e4 e1 e3 with h | h
    · exact hw.inj _ _ hn hm h
    · rw [← hw.link] at h
      by_cases hb : b + 1 < T
      · have := hw.inj _ _ hn (by omega) h
        omega
      · rw [show 2 * b + 2 = 0 + 2 * T by omega, hw.per] at h
        have := hw.inj _ _ hn (by omega) h
        omega

theorem seqPair_of_few {c : Fin (N + 1) × Bool → Bool} (h : Few (posLinks g A B) c) :
    SeqPair g A B (fun n ↦ c (wP N n)) (fun n ↦ c (wQ g n)) := by
  have rP := readerP g
  have rQ := readerQ g
  have p0 : wP N 0 = (0, false) := (wP_even 0).trans (by rw [site_zero])
  have p1 : wP N 1 = (0, true) := (wP_odd 0).trans (by rw [site_zero])
  have q0 : wQ g 0 = (0, g.sgRoot) := (wQ_even g 0).trans (by rw [site_zero]; rfl)
  have q1 : wQ g 1 = (0, !g.sgRoot) := (wQ_odd g 0).trans (by rw [site_zero]; rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := rP.per 0
    rw [show 0 + 2 * (N + 1) = 2 * N + 2 by omega] at this
    simp only [this]
  · have := rQ.per 0
    rw [show 0 + 2 * (N + 1) = 2 * N + 2 by omega] at this
    simp only [this]
  · simp only [p0, q0, q1]; cases g.sgRoot <;> simp
  · simp only [p1, q0, q1]; cases g.sgRoot <;> simp
  · intro z
    have := wP_succ z false
    simp only [Bool.toNat_false, Nat.add_zero] at this
    simp only [this, wQ_two, wQ_three]
    cases g.sg z <;> simp
  · intro z
    have := wP_succ z true
    simp only [Bool.toNat_true] at this
    rw [show 2 * z.1 + 2 + 1 = 2 * z.1 + 3 by omega] at this
    simp only [this, wQ_two, wQ_three]
    cases g.sg z <;> simp
  · intro n m hn hm h1 h2
    exact reader_once rP _ A (fun k hk ↦ inP_wP g A B k (by omega)) c h.pp h.hh h.ph n m
      (by omega) (by omega) h1 h2
  · intro n m hn hm h1 h2
    exact reader_once rQ _ B (fun k hk ↦ inQ_wQ g A B k (by omega)) c h.qq h.hh h.qh n m
      (by omega) (by omega) h1 h2
  · intro n m hn hm h1 h2
    rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' m with ⟨b, rfl | rfl⟩
    · have e1 := br_even h1
      have e2 := br_even h2
      simp only [rP.flip, rQ.flip] at e1 e2
      have e3 := h.hh _ _ e1 e2
      rw [wP_even, wQ_even] at e3
      simp only at e3
      have e4 : g.qpos (site N a) = site N b := by rw [e3, qpos_qsite]
      rcases a with _ | a
      · left
        rw [site_zero, qpos_zero] at e4
        have := congrArg Fin.val e4
        rw [site_val, Nat.mod_eq_of_lt (by omega)] at this
        have h0 : ((0 : Fin (N + 1)) : ℕ) = 0 := rfl
        omega
      · right
        refine ⟨⟨a, by omega⟩, rfl, ?_⟩
        rw [site_fin_succ ⟨a, by omega⟩, qpos_succ] at e4
        have := congrArg Fin.val e4
        rw [site_val, Nat.mod_eq_of_lt (by omega), Fin.val_succ] at this
        omega
    · have e1 := br_even h1
      obtain ⟨e2, e3⟩ := br_odd h2
      simp only [rP.flip, rQ.link] at e1 e2
      rw [← inQ_wQ g A B b (by omega)] at e3
      exact absurd (h.qh _ _ e3 e2) e1
    · have e1 := br_even h2
      obtain ⟨e2, e3⟩ := br_odd h1
      simp only [rQ.flip, rP.link] at e1 e2
      rw [← inP_wP g A B a (by omega)] at e3
      exact absurd (h.ph _ _ e3 e2) e1
    · obtain ⟨e1, e2⟩ := br_odd h1
      obtain ⟨e3, e4⟩ := br_odd h2
      simp only [rP.link, rQ.link] at e1 e3
      rw [← inP_wP g A B a (by omega)] at e2
      rw [← inQ_wQ g A B b (by omega)] at e4
      exact absurd (h.pq _ _ e2 e1 e4) e3

/-- The residual condition in terms of the two sequences. -/
theorem residual_of_seq
    (h : ∀ f f', SeqPair g A B f f' → ∃ v, f 0 = v ∧ f 1 = v ∧ ∀ z : Fin N,
      (f (2 * z.1 + 2) = v ∧ f (2 * z.1 + 3) = v) ∨
        (f' (2 * (g.ht z).1 + 2) = v ∧ f' (2 * (g.ht z).1 + 3) = v)) :
    (posLinks g A B).Residual2EC := by
  refine residual_of_few (toMarkedPairValid N g) _ fun c hc ↦ ?_
  have hs := seqPair_of_few g A B hc
  obtain ⟨v, h0, h1, h2⟩ := h _ _ hs
  have key : ∀ x, c x = v := by
    rintro ⟨k, b⟩
    revert b
    refine Fin.cases ?_ (fun z ↦ ?_) k
    · intro b
      cases b
      · rw [← h0]; exact congrArg c ((wP_even 0).trans (by rw [site_zero])).symm
      · rw [← h1]; exact congrArg c ((wP_odd 0).trans (by rw [site_zero])).symm
    · have s0 := hs.site0 z
      have s1 := hs.site1 z
      have h3 : c (wP N (2 * z.1 + 2)) = v ∧ c (wP N (2 * z.1 + 3)) = v := by
        rcases h2 z with h3 | ⟨h3, h4⟩
        · exact h3
        · simp only [h3, h4, ite_self] at s0 s1
          exact ⟨s0, s1⟩
      intro b
      cases b
      · rw [← h3.1]; exact congrArg c (wP_succ z false).symm
      · rw [← h3.2]; exact congrArg c (wP_succ z true).symm
  exact fun x y ↦ (key x).trans (key y).symm

end Normal
end RemovableCircuits
end GraphPuzzles
