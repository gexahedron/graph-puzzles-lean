module

public import GraphPuzzles.RemovableCircuits.MinimalDigon

@[expose] public section

/-!
# No digon between two points
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Minimal

open MarkedPair

variable {N : ℕ} {g : Geo N}

theorem invol_pair {α : Type} {f : α → α} (hf : ∀ z, f (f z) = z) {a b : α} (hab : f a = b)
    (z : α) : (f z = a ∨ f z = b) ↔ (z = a ∨ z = b) := by
  have hba : f b = a := by rw [← hab, hf]
  constructor
  · rintro (h | h)
    · right; rw [← hf z, h, hab]
    · left; rw [← hf z, h, hba]
  · rintro (rfl | rfl)
    · exact Or.inr hab
    · exact Or.inl hba

/-- The two links of a digon between the sites `X` and `Y`, joined by the `P`-link from `(X, true)`
to `(Y, false)` and by the `Q`-link from `(X, false)` to `(Y, true)`. -/
def digonLinks {S : Type} [DecidableEq S] (M : MarkedPair S) (hM : M.IsValid) (X Y : S)
    (hp : M.p (X, true) = (Y, false)) (hq : M.q (X, false) = (Y, true)) : M.Links where
  inP z := decide (z = (X, true) ∨ z = (Y, false))
  inQ z := decide (z = (X, false) ∨ z = (Y, true))
  symP z := by rw [decide_eq_decide]; exact invol_pair hM.p_invol hp z
  symQ z := by rw [decide_eq_decide]; exact invol_pair hM.q_invol hq z

theorem digonLinks_used {S : Type} [DecidableEq S] (M : MarkedPair S) (hM : M.IsValid) (X Y : S)
    (hp : M.p (X, true) = (Y, false)) (hq : M.q (X, false) = (Y, true)) (z : S × Bool) :
    (digonLinks M hM X Y hp hq).used z = true ↔ z.1 = X ∨ z.1 = Y := by
  obtain ⟨s, b⟩ := z
  cases b <;> simp [Links.used, digonLinks, or_comm]

theorem digonLinks_alt {S : Type} [DecidableEq S] (M : MarkedPair S) (hM : M.IsValid) (X Y : S)
    (hXY : X ≠ Y) (hp : M.p (X, true) = (Y, false)) (hq : M.q (X, false) = (Y, true)) :
    (digonLinks M hM X Y hp hq).IsAltCircuit := by
  have hu := digonLinks_used M hM X Y hp hq
  refine ⟨⟨(X, true), (hu _).2 (Or.inl rfl)⟩, ?_, fun z hz ↦ (hu _).2 ((hu z).1 hz), ?_⟩
  · rintro ⟨s, b⟩ ⟨h1, h2⟩
    simp only [digonLinks, decide_eq_true_eq, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact hXY h
    · rcases h2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact hXY h.symm
      · exact absurd h (by decide)
  · intro x y hx hy
    set r := fun a b : S × Bool ↦ b = flipSlot a ∨
      ((digonLinks M hM X Y hp hq).inP a = true ∧ b = M.p a) ∨
      ((digonLinks M hM X Y hp hq).inQ a = true ∧ b = M.q a) with hr
    have s1 : r (X, true) (Y, false) := Or.inr (Or.inl ⟨by simp [digonLinks], hp.symm⟩)
    have s2 : r (Y, false) (Y, true) := Or.inl rfl
    have s3 : r (Y, true) (X, false) := by
      refine Or.inr (Or.inr ⟨by simp [digonLinks], ?_⟩)
      rw [← hq, hM.q_invol]
    have s4 : r (X, false) (X, true) := Or.inl rfl
    have hto : ∀ z : S × Bool, (z.1 = X ∨ z.1 = Y) → Relation.ReflTransGen r z (X, true) := by
      rintro ⟨s, b⟩ (h | h) <;> obtain rfl : s = _ := h <;> cases b
      · exact .single s4
      · exact .refl
      · exact .head s2 (.head s3 (.single s4))
      · exact .head s3 (.single s4)
    have frm : ∀ z : S × Bool, (z.1 = X ∨ z.1 = Y) → Relation.ReflTransGen r (X, true) z := by
      rintro ⟨s, b⟩ (h | h) <;> obtain rfl : s = _ := h <;> cases b
      · exact .head s1 (.head s2 (.single s3))
      · exact .refl
      · exact .single s1
      · exact .head s1 (.single s2)
    exact (hto x ((hu x).1 hx)).trans (frm y ((hu y).1 hy))

theorem dirP {c : Fin (N + 1) × Bool → Bool} {X : Fin (N + 1)}
    (h : ∀ s, s ≠ X → c (g.toMarkedPair.p (s, true)) = c (s, true)) :
    Dir id (fun _ ↦ false) c X where
  surj := Function.surjective_id
  zero := rfl
  link s t hst hs := by rw [← p_next g (s := s) (t := t) hst]; exact (h s hs).symm
  last s hl hs := by rw [← p_last g (s := s) hl]; exact (h s hs).symm

theorem qpos_surj (g : Geo N) : Function.Surjective g.qpos :=
  Finite.surjective_of_injective fun _ _ ↦ qpos_inj g

theorem dirQ {c : Fin (N + 1) × Bool → Bool} {X : Fin (N + 1)}
    (h : ∀ s, s ≠ X → c (g.toMarkedPair.q (s, !g.sign s)) = c (s, !g.sign s)) :
    Dir g.qpos g.sign c X where
  surj := qpos_surj g
  zero := rfl
  link s t hst hs := by rw [← q_next g hst]; exact (h s hs).symm
  last s hl hs := by rw [← q_last g hl]; exact (h s hs).symm

/-- The heavy edges are no bridges once the two links after `x` are deleted. -/
theorem Bad.heavy_key (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hT : TreeStatement) (hC : CompressRectStatement)
    (hC' : CompressQuadStatement) (h : Bad g) {x : Fin N} (hx : g.sg x = true)
    {c : Fin (N + 1) × Bool → Bool} (DP : Dir id (fun _ ↦ false) c x.succ)
    (DQ : Dir g.qpos g.sign c x.succ) (H : Fin (N + 1))
    (hh : ∀ u, u ≠ H → c (u, true) = c (u, false)) : c (H, true) = c (H, false) := by
  have hiP : Function.Injective (id : Fin (N + 1) → Fin (N + 1)) := Function.injective_id
  have hiQ : Function.Injective g.qpos := fun _ _ ↦ qpos_inj g
  by_contra hne
  have hx0 : x.succ ≠ 0 := Fin.succ_ne_zero x
  by_cases hH : H = 0
  · -- the root
    subst hH
    have rP := DP.root hiP hh
    have rQ := DQ.root hiQ hh
    have hr : g.sgRoot = false := by
      by_contra hr
      have e1 := (rP x.succ hx0 true).1 le_rfl
      have e2 := (rQ x.succ hx0 true).1 le_rfl
      rw [e1] at e2
      simp only [Bool.not_eq_false] at hr
      simp only [sign_zero, hr] at e2
      exact hne e2
    refine h.common_prefix hV hR hE hT hC' hr x fun z ↦ ?_
    have aP := rP z.succ (Fin.succ_ne_zero z) true
    have aQ := rQ z.succ (Fin.succ_ne_zero z) true
    simp only [sign_zero, hr, id, qpos_succ, Fin.val_succ, Bool.not_false] at aP aQ
    have key : z.1 ≤ x.1 ↔ (g.ht z).1 ≤ (g.ht x).1 := by
      constructor
      · intro h1
        by_contra h2
        exact hne ((aP.1 (by omega)).symm.trans (aQ.2 (by omega)))
      · intro h1
        by_contra h2
        exact hne ((aQ.1 (by omega)).symm.trans (aP.2 (by omega)))
    by_cases hzx : z = x
    · subst hzx; simp
    have n1 : z.1 ≠ x.1 := fun e ↦ hzx (Fin.ext e)
    have n2 : (g.ht z).1 ≠ (g.ht x).1 := fun e ↦ hzx (g.ht.injective (Fin.ext e))
    rw [Fin.lt_def, Fin.lt_def]
    omega
  · -- another site
    obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.2 hH
    have key : ∀ b, c (y.succ, b) = c (0, true) → c (y.succ, !b) ≠ c (0, true) := by
      intro b h1 h2
      apply hne
      cases b
      · exact h2.trans h1.symm
      · exact h1.trans h2.symm
    have bnd : ∀ z : Fin N, z ≠ y → z.1 ≠ y.1 ∧ (g.ht z).1 ≠ (g.ht y).1 := fun z hz ↦
      ⟨fun e ↦ hz (Fin.ext e), fun e ↦ hz (g.ht.injective (Fin.ext e))⟩
    have bndx : ∀ z : Fin N, z ≠ x → z.1 ≠ x.1 ∧ (g.ht z).1 ≠ (g.ht x).1 := fun z hz ↦
      ⟨fun e ↦ hz (Fin.ext e), fun e ↦ hz (g.ht.injective (Fin.ext e))⟩
    have hsucc : ∀ z : Fin N, z ≠ y → z.succ ≠ y.succ := fun z hz e ↦ hz (Fin.succ_injective _ e)
    -- in each order `y` is before or after the digon
    have cP := le_or_gt (y.1 + 1) (x.1 + 1)
    have cQ := le_or_gt ((g.ht y).1 + 1) ((g.ht x).1 + 1)
    have bP := DP.before hiP hH hh
    have aP := DP.after hiP hH hh
    have bQ := DQ.before hiQ hH hh
    have aQ := DQ.after hiQ hH hh
    simp only [id, qpos_succ, Fin.val_succ, sign_succ, Bool.not_false] at bP aP bQ aQ
    by_cases hyx : y = x
    · subst hyx
      have h1 := (bP le_rfl).1
      have h2 := (bQ le_rfl).1
      rw [hx] at h2
      exact key false h1 h2
    have hxy : x.succ ≠ y.succ := hsucc x (Ne.symm hyx)
    obtain ⟨n1, n2⟩ := bnd x (Ne.symm hyx)
    rcases cP with cP | cP <;> rcases cQ with cQ | cQ
    · obtain ⟨p1, p2⟩ := bP cP
      obtain ⟨q1, q2⟩ := bQ cQ
      have hs : g.sg y = false := by
        by_contra hs
        rw [Bool.not_eq_false] at hs
        rw [hs] at q1
        exact key false p1 q1
      refine h.common_interval hV hR hE hT hC (u := y) (v := x) (by rw [Fin.lt_def]; omega)
        (by rw [Fin.lt_def]; omega) (Or.inl hs) fun z ↦ ?_
      by_cases hzy : z = y
      · subst hzy; simp
      by_cases hzx : z = x
      · subst hzx; simp
      have a1 := p2 z.succ (hsucc z hzy) true
      have a2 := q2 z.succ (hsucc z hzy) true
      have k := key false p1
      rw [hs] at a2
      simp only [Fin.val_succ, qpos_succ] at a1 a2
      obtain ⟨m1, m2⟩ := bndx z hzx
      simp only [Fin.lt_def]
      constructor
      · intro hz
        by_contra hc
        exact k ((a1.1 (by omega)).symm.trans (a2.2 (by omega)))
      · intro hz
        by_contra hc
        exact k ((a2.1 (by omega)).symm.trans (a1.2 (by omega)))
    · exact key false (bP cP).1 (((bP cP).2 x.succ hxy true).1
        (by simp only [Fin.val_succ]; omega) |>.symm.trans
        (((aQ cQ).2 x.succ hxy true).2 (by simp only [qpos_succ, Fin.val_succ]; omega)))
    · exact key _ (bQ cQ).1 (((bQ cQ).2 x.succ hxy true).1
        (by simp only [qpos_succ, Fin.val_succ]; omega) |>.symm.trans
        (((aP cP).2 x.succ hxy true).2 (by simp only [Fin.val_succ]; omega)))
    · obtain ⟨p1, p2⟩ := aP cP
      obtain ⟨q1, q2⟩ := aQ cQ
      have hs : g.sg y = false := by
        by_contra hs
        rw [Bool.not_eq_false] at hs
        rw [hs] at q1
        exact key true p1 q1
      refine h.common_interval hV hR hE hT hC (u := x) (v := y) (by rw [Fin.lt_def]; omega)
        (by rw [Fin.lt_def]; omega) (Or.inr hs) fun z ↦ ?_
      by_cases hzy : z = y
      · subst hzy; simp
      have a1 := p2 z.succ (hsucc z hzy) true
      have a2 := q2 z.succ (hsucc z hzy) true
      have k := key true p1
      rw [hs] at a2
      simp only [Fin.val_succ, qpos_succ] at a1 a2
      simp only [Fin.lt_def]
      constructor
      · intro hz
        by_contra hc
        exact k ((a1.1 (by omega)).symm.trans (a2.2 (by omega)))
      · intro hz
        by_contra hc
        exact k ((a2.1 (by omega)).symm.trans (a1.2 (by omega)))

/-- A digon between two points traversed in the same direction by both orders. -/
theorem Bad.no_digon_same (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hT : TreeStatement) (hC : CompressRectStatement)
    (hC' : CompressQuadStatement) (h : Bad g) (x y : Fin N) (hxy : x.1 + 1 = y.1) :
    (g.ht x).1 + 1 ≠ (g.ht y).1 := by
  intro hh
  have hin := h.no_innerDigon hV hR hE x y
  have hx : g.sg x = true := by
    by_contra e
    exact hin ⟨hxy, Or.inl ⟨hh, Or.inl (by simpa using e)⟩⟩
  have hy : g.sg y = true := by
    by_contra e
    exact hin ⟨hxy, Or.inl ⟨hh, Or.inr (by simpa using e)⟩⟩
  have hp := p_next g (s := x.succ) (t := y.succ) (by simp [hxy])
  have hq := q_next g (s := x.succ) (t := y.succ) (by simp [hh])
  simp only [sign_succ, hx, hy, Bool.not_true] at hq
  have hXY : x.succ ≠ y.succ := fun e ↦ by
    have := Fin.succ_injective _ e; subst this; omega
  let D := digonLinks g.toMarkedPair (hV N g) x.succ y.succ hp hq
  have hdP : ∀ c, D.RespP c none → Dir id (fun _ ↦ false) c x.succ := fun c hc ↦
    dirP fun s hs ↦ hc (s, true) (by simp) (by simp) (by simp [D, digonLinks, hs])
  have hdQ : ∀ c, D.RespQ c none → Dir g.qpos g.sign c x.succ := fun c hc ↦
    dirQ fun s hs ↦ hc (s, !g.sign s) (by simp) (by simp) (by
      simp only [D, digonLinks, decide_eq_false_iff_not, Prod.mk.injEq, hs, false_and, false_or]
      rintro ⟨rfl, e⟩
      simp [hy] at e)
  have hhv : ∀ c : Fin (N + 1) × Bool → Bool, RespHeavy c none →
      ∀ u, c (u, true) = c (u, false) := fun c hc u ↦ hc u (by simp)
  refine h.nosucc ⟨D, digonLinks_alt _ _ _ _ hXY hp hq, fun b ↦ ?_, ?_, ?_, ?_, ?_⟩
  · by_contra e
    have := (digonLinks_used g.toMarkedPair (hV N g) x.succ y.succ hp hq _).1
      (by simpa using e)
    rcases this with e | e
    · exact Fin.succ_ne_zero x e.symm
    · exact Fin.succ_ne_zero y e.symm
  · intro c h1 h2 _
    exact (hdP c h2).const Function.injective_id (hhv c h1)
  · intro s₀ c h1 h2 h3
    have hh' : ∀ u, u ≠ s₀ → c (u, true) = c (u, false) := fun u hu ↦ h1 u (by simpa using hu)
    have hk := h.heavy_key hV hR hE hT hC hC' hx (hdP c h2) (hdQ c h3) s₀ hh'
    refine (hdP c h2).const Function.injective_id fun u ↦ ?_
    by_cases hu : u = s₀
    · rw [hu]; exact hk
    · exact hh' u hu
  · intro x₀ c h1 _ h3
    exact (hdQ c h3).const (fun _ _ ↦ qpos_inj g) (hhv c h1)
  · intro x₀ c h1 h2 _
    exact (hdP c h2).const Function.injective_id (hhv c h1)

end Minimal
end RemovableCircuits
end GraphPuzzles
