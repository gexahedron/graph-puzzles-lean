module

public import GraphPuzzles.RemovableCircuits.NormalGeo
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-!
# Normal forms

The sites of a valid marked pair are enumerated along `P` and along `Q`, starting with the links
that leave a common slot of the root.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

open MarkedPair

variable {S : Type}

/-- From the slot where a site is left to the slot where the next site is left. -/
def adv (r : S × Bool → S × Bool) (x : S × Bool) : S × Bool := flipSlot (r x)

section Enum

variable {r : S × Bool → S × Bool} (hr : ∀ x, r (r x) = x) (hne : ∀ x, r x ≠ x)
include hr

theorem adv_injective : Function.Injective (adv r) := by
  intro x y h
  have h1 := congrArg flipSlot h
  simp only [adv, flipSlot_flipSlot] at h1
  rw [← hr x, h1, hr]

/-- The flip reverses the direction of the reading. -/
theorem adv_flip_adv (x : S × Bool) : adv r (flipSlot (adv r x)) = flipSlot x := by
  simp [adv, hr]

theorem iter_flip_iter (n : ℕ) (x : S × Bool) :
    (adv r)^[n] (flipSlot ((adv r)^[n] x)) = flipSlot x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply (f := adv r) (x := x), ih,
      adv_flip_adv hr]

include hne

/-- No site is passed in both directions. -/
theorem iter_ne_flip (n m : ℕ) (u : S × Bool) : (adv r)^[n] u ≠ flipSlot ((adv r)^[m] u) := by
  have hinj := adv_injective hr
  intro h
  have h1 : (adv r)^[m + n] u = flipSlot u := by
    rw [Function.iterate_add_apply, h, iter_flip_iter hr]
  rcases Nat.even_or_odd' (m + n) with ⟨k, hk | hk⟩
  · rw [hk, two_mul, Function.iterate_add_apply, ← iter_flip_iter hr k u] at h1
    exact flipSlot_ne _ (hinj.iterate k h1).symm
  · rw [hk, show 2 * k + 1 = k + (k + 1) by omega, Function.iterate_add_apply,
      ← iter_flip_iter hr k u] at h1
    have h2 := hinj.iterate k h1
    rw [Function.iterate_succ_apply'] at h2
    have h3 := congrArg flipSlot h2
    simp only [adv, flipSlot_flipSlot] at h3
    exact hne _ h3

theorem iter_inj_of_site (n m : ℕ) (u : S × Bool)
    (h : ((adv r)^[n] u).1 = ((adv r)^[m] u).1) : (adv r)^[n] u = (adv r)^[m] u := by
  have h1 := iter_ne_flip hr hne n m u
  rcases h2 : (adv r)^[n] u with ⟨s, b⟩
  rcases h3 : (adv r)^[m] u with ⟨t, c⟩
  rw [h2, h3] at h h1
  simp only at h
  subst h
  cases b <;> cases c <;> simp_all [flipSlot]

omit hne in
theorem iter_surj [Fintype S]
    (ham : ∀ x y, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = r a) x y)
    (u : S × Bool) (s : S) : ∃ n, ((adv r)^[n] u).1 = s := by
  have hinj := adv_injective hr
  have hper := hinj.mem_periodicPts u
  set m := Function.minimalPeriod (adv r) u with hm
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hmu : (adv r)^[m] u = u := Function.iterate_minimalPeriod
  have key : ∀ y, ∃ n, y = (adv r)^[n] u ∨ y = flipSlot ((adv r)^[n] u) := by
    intro y
    induction ham u y with
    | refl => exact ⟨0, .inl rfl⟩
    | tail _ h ih =>
      obtain ⟨n, h2 | h2⟩ := ih <;> subst h2 <;> rcases h with rfl | rfl
      · exact ⟨n, .inr rfl⟩
      · refine ⟨n + 1, .inr ?_⟩
        rw [Function.iterate_succ_apply']; simp [adv]
      · exact ⟨n, .inl (by simp)⟩
      · have h3 : ∃ k, (adv r)^[n] u = adv r ((adv r)^[k] u) := by
          rcases n with _ | n
          · refine ⟨m - 1, ?_⟩
            rw [← Function.iterate_succ_apply' (adv r), show (m - 1).succ = m by omega, hmu]; rfl
          · exact ⟨n, Function.iterate_succ_apply' _ _ _⟩
        obtain ⟨k, hk⟩ := h3
        refine ⟨k, .inl ?_⟩
        rw [hk]; simp [adv, hr]
  obtain ⟨n, h | h⟩ := key (s, false)
  · exact ⟨n, by rw [← h]⟩
  · refine ⟨n, ?_⟩
    have := congrArg Prod.fst h
    exact this.symm

/-- The sites in the order of the circuit, starting at a slot `u`. -/
theorem enum [Fintype S] {N : ℕ} (hS : Fintype.card S = N + 1)
    (ham : ∀ x y, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = r a) x y)
    (u : S × Bool) :
    ∃ w : Fin (N + 1) → S × Bool, w 0 = u ∧ Function.Bijective (fun k ↦ (w k).1) ∧
      ∀ k, r (w k) = flipSlot (w (k + 1)) := by
  have hinj := adv_injective hr
  have hper := hinj.mem_periodicPts u
  set m := Function.minimalPeriod (adv r) u with hm
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hbij : Function.Bijective (fun k : Fin m ↦ ((adv r)^[k.1] u).1) := by
    constructor
    · intro a b h
      have h1 := iter_inj_of_site hr hne _ _ u h
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 h1)
    · intro s
      obtain ⟨n, hn⟩ := iter_surj hr ham u s
      exact ⟨⟨n % m, Nat.mod_lt _ hmpos⟩, by
        simpa only [hm, Function.iterate_mod_minimalPeriod_eq] using hn⟩
  have hmN : m = N + 1 := by
    rw [← hS, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [hmN] at hbij
  have hN : (adv r)^[N + 1] u = u := by rw [← hmN]; exact Function.iterate_minimalPeriod
  refine ⟨fun k ↦ (adv r)^[k.1] u, rfl, hbij, fun k ↦ ?_⟩
  have h1 : (adv r)^[(k + 1).1] u = adv r ((adv r)^[k.1] u) := by
    rw [← Function.iterate_succ_apply' (adv r)]
    by_cases hk : k.1 + 1 < N + 1
    · have : (k + 1).1 = k.1 + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
      rw [this]
    · have h2 : k.1 + 1 = N + 1 := by omega
      have : (k + 1).1 = 0 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, h2, Nat.mod_self]
      rw [this, Nat.succ_eq_add_one, h2, hN]; rfl
  beta_reduce
  rw [h1]; simp [adv]

end Enum

/-- A permutation that fixes the first position, on the other positions. -/
def dropZero {N : ℕ} (π : Equiv.Perm (Fin (N + 1))) (h : π 0 = 0) : Equiv.Perm (Fin N) where
  toFun x := (π x.succ).pred (fun hh ↦ Fin.succ_ne_zero x (π.injective (hh.trans h.symm)))
  invFun x := (π.symm x.succ).pred (fun hh ↦ Fin.succ_ne_zero x (by
    rw [Equiv.symm_apply_eq, h] at hh; exact hh))
  left_inv x := by simp
  right_inv x := by simp

theorem normalForm : NormalFormStatement := by
  intro S _ _ M N hv hS
  obtain ⟨w, hw0, hwb, hw⟩ := enum hv.p_invol hv.p_ne hS hv.hamP (M.root, true)
  obtain ⟨v, hv0, hvb, hvv⟩ := enum hv.q_invol hv.q_ne hS hv.hamQ (M.root, true)
  set eP := Equiv.ofBijective _ hwb with heP
  set eQ := Equiv.ofBijective _ hvb with heQ
  have hP : ∀ k, eP k = (w k).1 := fun _ ↦ rfl
  have hQ : ∀ k, eQ k = (v k).1 := fun _ ↦ rfl
  set π : Equiv.Perm (Fin (N + 1)) := eP.trans eQ.symm with hπ
  have hπ0 : π 0 = 0 := by
    rw [hπ, Equiv.trans_apply, Equiv.symm_apply_eq, hP, hQ, hw0, hv0]
  have hvπ : ∀ k, (v (π k)).1 = (w k).1 := fun k ↦ by
    rw [← hQ, ← hP, hπ, Equiv.trans_apply, Equiv.apply_symm_apply]
  set g : Geo N := ⟨dropZero π hπ0, fun x ↦ xor (v (π x.succ)).2 (w x.succ).2, false⟩ with hg
  have hpos : ∀ k, g.qpos k = π k := by
    refine Fin.cases ?_ fun x ↦ ?_
    · simp [hπ0]
    · simp [hg, dropZero]
  have hsg : ∀ k, g.sign k = xor (v (π k)).2 (w k).2 := by
    refine Fin.cases ?_ fun x ↦ ?_
    · rw [hπ0, hw0, hv0]; rfl
    · rfl
  -- the slot map
  let ψ : Fin (N + 1) × Bool ≃ S × Bool :=
    { toFun := fun x ↦ (eP x.1, xor x.2 (!(w x.1).2))
      invFun := fun x ↦ (eP.symm x.1, xor x.2 (!(w (eP.symm x.1)).2))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  have hψ : ∀ k b, ψ (k, b) = ((w k).1, xor b (!(w k).2)) := fun _ _ ↦ rfl
  have hψ1 : ∀ k, ψ (k, true) = w k := fun k ↦ by rw [hψ]; simp
  have hψf : ∀ x, ψ (flipSlot x) = flipSlot (ψ x) := by
    rintro ⟨k, b⟩; simp only [flipSlot, hψ]; simp
  have hψ2 : ∀ k, ψ (k, !g.sign k) = v (g.qpos k) := fun k ↦ by
    rw [hψ, hpos, hsg, ← hvπ]
    apply Prod.ext <;> simp
  have hgv := toMarkedPairValid N g
  have ext2 : ∀ (r' : Fin (N + 1) × Bool → Fin (N + 1) × Bool) (r : S × Bool → S × Bool),
      (∀ x, r' (r' x) = x) → (∀ x, r (r x) = x) →
      (∀ x, ψ (r' x) = r (ψ x) ∨ ψ (r' (r' x)) = r (ψ (r' x))) → ∀ x, ψ (r' x) = r (ψ x) := by
    intro r' r h1 h2 h x
    rcases h x with h | h
    · exact h
    · rw [h1] at h; rw [h, h2]
  have hp1 : ∀ k, ψ (g.toMarkedPair.p (k, true)) = M.p (ψ (k, true)) := by
    intro k
    rw [hψ1, hw, ← hψ1, ← hψf]
    simp [Geo.toMarkedPair, flipSlot]
  have hq1 : ∀ k, ψ (g.toMarkedPair.q (k, !g.sign k)) = M.q (ψ (k, !g.sign k)) := by
    intro k
    have h1 : g.qpos k + 1 = g.qpos (g.qsite (g.qpos k + 1)) := by simp
    rw [hψ2, hvv, h1, ← hψ2, ← hψf]
    simp [Geo.toMarkedPair, flipSlot]
  refine ⟨g, rfl, ⟨isoSymm ⟨ψ, hψf, ?_, ?_, ?_⟩⟩⟩
  · refine ext2 _ _ hgv.p_invol hv.p_invol ?_
    rintro ⟨k, b⟩
    cases b
    · right
      have : g.toMarkedPair.p (k, false) = (k - 1, true) := by simp [Geo.toMarkedPair]
      rw [this, hp1]
    · exact .inl (hp1 k)
  · refine ext2 _ _ hgv.q_invol hv.q_invol ?_
    rintro ⟨k, b⟩
    by_cases hb : b = !g.sign k
    · subst hb; exact .inl (hq1 k)
    · right
      have : g.toMarkedPair.q (k, b) =
          (g.qsite (g.qpos k - 1), !g.sign (g.qsite (g.qpos k - 1))) := by
        simp [Geo.toMarkedPair, hb]
      rw [this, hq1]
  · rw [hψ]; exact congrArg Prod.fst hw0

end Normal
end RemovableCircuits
end GraphPuzzles
