module

public import GraphPuzzles.RemovableCircuits.NormalIso
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Nat.ModEq

@[expose] public section

/-!
# The marked pair of a normal form

The two symmetries of normal forms, and the reading of the slots along each of the two orders.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

open MarkedPair

variable {S S' : Type} {N : ℕ}

/-! ## Readings -/

/-- `w` lists all slots along the circuit formed by the heavy edges and the links `r`; the site at
the position `k` is entered at `w (2 * k)` and left at `w (2 * k + 1)`. -/
structure Reader (T : ℕ) (r : S × Bool → S × Bool) (w : ℕ → S × Bool) : Prop where
  flip : ∀ k, w (2 * k + 1) = flipSlot (w (2 * k))
  link : ∀ k, w (2 * k + 2) = r (w (2 * k + 1))
  back : ∀ k, r (w (2 * k + 2)) = w (2 * k + 1)
  per : ∀ n, w (n + 2 * T) = w n
  inj : ∀ n m, n < 2 * T → m < 2 * T → w n = w m → n = m
  surj : ∀ x, ∃ n, n < 2 * T ∧ w n = x

theorem Reader.map {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (h : Reader T r w)
    {r' : S' × Bool → S' × Bool} (e : S × Bool ≃ S' × Bool)
    (hf : ∀ x, e (flipSlot x) = flipSlot (e x)) (hr : ∀ x, e (r x) = r' (e x)) :
    Reader T r' (fun n ↦ e (w n)) where
  flip k := by rw [h.flip, hf]
  link k := by rw [h.link, hr]
  back k := by rw [← hr, h.back]
  per n := by rw [h.per]
  inj n m hn hm hh := h.inj n m hn hm (e.injective hh)
  surj x := by
    obtain ⟨n, hn, hx⟩ := h.surj (e.symm x)
    exact ⟨n, hn, by rw [hx, e.apply_symm_apply]⟩

theorem Reader.pos {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (h : Reader T r w) :
    0 < T := by
  obtain ⟨n, hn, -⟩ := h.surj (w 0)
  omega

/-- Every slot is an end of a link that is read off the list. -/
theorem Reader.cases {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (h : Reader T r w)
    (x : S × Bool) : ∃ k, k < T ∧ (x = w (2 * k + 1) ∨ x = w (2 * k + 2)) := by
  obtain ⟨n, hn, rfl⟩ := h.surj x
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · refine ⟨T - 1, by omega, .inr ?_⟩
      rw [← h.per]; congr 1; omega
    · exact ⟨k, by omega, .inr rfl⟩
  · exact ⟨k, by omega, .inl rfl⟩

theorem Reader.invol {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (h : Reader T r w)
    (x : S × Bool) : r (r x) = x := by
  obtain ⟨k, -, rfl | rfl⟩ := h.cases x
  · rw [← h.link, h.back]
  · rw [h.back, ← h.link]

theorem Reader.ne_next {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (h : Reader T r w)
    (k : ℕ) (hk : k < T) : w (2 * k + 2) ≠ w (2 * k + 1) := by
  intro hh
  by_cases h1 : k + 1 < T
  · have := h.inj _ _ (by omega) (by omega) hh
    omega
  · have h2 : 2 * k + 2 = 0 + 2 * T := by omega
    rw [h2, h.per] at hh
    have := h.inj _ _ (by omega) (by omega) hh
    omega

theorem Reader.ne {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (h : Reader T r w)
    (x : S × Bool) : r x ≠ x := by
  obtain ⟨k, hk, rfl | rfl⟩ := h.cases x
  · rw [← h.link]; exact h.ne_next k hk
  · rw [h.back]; exact (h.ne_next k hk).symm

theorem Reader.ham {T : ℕ} {r : S × Bool → S × Bool} {w : ℕ → S × Bool} (h : Reader T r w)
    (x y : S × Bool) :
    Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = r a) x y := by
  have h1 : ∀ n, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = r a) (w 0) (w n) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine ih.tail ?_
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact .inl (h.flip k)
      · exact .inr (h.link k)
  have h2 : ∀ n, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = r a) (w n) (w 0) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine .head ?_ ih
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact .inl (by rw [h.flip k, flipSlot_flipSlot])
      · exact .inr (h.back k).symm
  obtain ⟨n, -, rfl⟩ := h.surj x
  obtain ⟨m, -, rfl⟩ := h.surj y
  exact (h2 n).trans (h1 m)

/-! ## The order `P` -/

/-- The position `k`, read modulo the number of sites. -/
def site (N k : ℕ) : Fin (N + 1) := Fin.ofNat (N + 1) k

theorem site_val (N k : ℕ) : (site N k).1 = k % (N + 1) := rfl

theorem site_succ (N k : ℕ) : site N (k + 1) = site N k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, site_val, site_val, Fin.val_one', Nat.add_mod]

theorem site_fin (i : Fin (N + 1)) : site N i.1 = i :=
  Fin.ext (Nat.mod_eq_of_lt i.2)

theorem site_zero : site N 0 = 0 := Fin.ext (Nat.zero_mod _)

theorem site_fin_succ (z : Fin N) : site N (z.1 + 1) = z.succ := site_fin z.succ

/-- The slots along `P`. -/
def wP (N n : ℕ) : Fin (N + 1) × Bool := (site N (n / 2), decide (n % 2 = 1))

theorem wP_even (k : ℕ) : wP N (2 * k) = (site N k, false) := by
  have h1 : 2 * k / 2 = k := by omega
  have h2 : 2 * k % 2 = 0 := by omega
  simp [wP]

theorem wP_odd (k : ℕ) : wP N (2 * k + 1) = (site N k, true) := by
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1) % 2 = 1 := by omega
  simp [wP, h1, h2]

theorem wP_even' (k : ℕ) : wP N (2 * k + 2) = (site N (k + 1), false) := wP_even (k + 1)

theorem readerP (g : Geo N) : Reader (N + 1) g.toMarkedPair.p (wP N) where
  flip k := by rw [wP_odd, wP_even]; rfl
  link k := by
    rw [wP_odd, wP_even', site_succ]; simp [Geo.toMarkedPair]
  back k := by
    rw [wP_odd, wP_even', site_succ]; simp [Geo.toMarkedPair]
  per n := by
    have h1 : (n + 2 * (N + 1)) / 2 = n / 2 + (N + 1) := by omega
    have h2 : (n + 2 * (N + 1)) % 2 = n % 2 := by omega
    have h3 : site N (n / 2 + (N + 1)) = site N (n / 2) :=
      Fin.ext (by simp [site_val])
    rw [wP, wP, h1, h2, h3]
  inj n m hn hm h := by
    have h1 := congrArg (fun x ↦ x.1.1) h
    have h2 := congrArg (fun x ↦ x.2) h
    simp only [wP, site_val] at h1 h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have h3 : n % 2 = 1 ↔ m % 2 = 1 := decide_eq_decide.1 h2
    omega
  surj := by
    rintro ⟨i, b⟩
    have := i.2
    cases b
    · exact ⟨2 * i.1, by omega, by rw [wP_even, site_fin]⟩
    · exact ⟨2 * i.1 + 1, by omega, by rw [wP_odd, site_fin]⟩

/-! ## The symmetries -/

@[simp] theorem qsite_zero (g : Geo N) : g.qsite 0 = 0 := rfl
@[simp] theorem qsite_succ (g : Geo N) (h : Fin N) : g.qsite h.succ = (g.ht.symm h).succ := rfl
@[simp] theorem qpos_zero (g : Geo N) : g.qpos 0 = 0 := rfl
@[simp] theorem qpos_succ (g : Geo N) (x : Fin N) : g.qpos x.succ = (g.ht x).succ := rfl
@[simp] theorem sign_zero (g : Geo N) : g.sign 0 = g.sgRoot := rfl
@[simp] theorem sign_succ (g : Geo N) (x : Fin N) : g.sign x.succ = g.sg x := rfl

@[simp] theorem qsite_qpos (g : Geo N) (k : Fin (N + 1)) : g.qsite (g.qpos k) = k := by
  refine Fin.cases ?_ (fun x ↦ ?_) k <;> simp

@[simp] theorem qpos_qsite (g : Geo N) (k : Fin (N + 1)) : g.qpos (g.qsite k) = k := by
  refine Fin.cases ?_ (fun x ↦ ?_) k <;> simp

theorem transpose_qsite (g : Geo N) (k : Fin (N + 1)) : g.transpose.qsite k = g.qpos k := by
  refine Fin.cases ?_ (fun x ↦ ?_) k <;> simp [Geo.transpose]

theorem transpose_qpos (g : Geo N) (k : Fin (N + 1)) : g.transpose.qpos k = g.qsite k := by
  refine Fin.cases ?_ (fun x ↦ ?_) k <;> simp [Geo.transpose]

theorem transpose_sign (g : Geo N) (k : Fin (N + 1)) :
    g.transpose.sign k = g.sign (g.qsite k) := by
  refine Fin.cases ?_ (fun x ↦ ?_) k <;> simp [Geo.transpose]

theorem revQ_sign (g : Geo N) (k : Fin (N + 1)) : g.revQ.sign k = !g.sign k := by
  refine Fin.cases ?_ (fun x ↦ ?_) k <;> simp [Geo.revQ]

theorem neg_succ (x : Fin N) : -x.succ = (Fin.rev x).succ := by
  rw [neg_eq_iff_add_eq_zero]
  apply Fin.ext
  have := x.2
  rw [Fin.val_add, Fin.val_succ, Fin.val_succ, Fin.val_rev]
  have h : x.1 + 1 + (N - (x.1 + 1) + 1) = N + 1 := by omega
  rw [h, Nat.mod_self]; rfl

theorem revQ_qpos (g : Geo N) (k : Fin (N + 1)) : g.revQ.qpos k = -g.qpos k := by
  refine Fin.cases ?_ (fun x ↦ ?_) k
  · simp
  · rw [qpos_succ, qpos_succ, neg_succ]; simp [Geo.revQ]

theorem revQ_qsite (g : Geo N) (k : Fin (N + 1)) : g.revQ.qsite k = g.qsite (-k) := by
  have h : k = g.revQ.qpos (g.qsite (-k)) := by rw [revQ_qpos, qpos_qsite, neg_neg]
  conv_lhs => rw [h, qsite_qpos]

theorem revQ_toMarkedPair (g : Geo N) : g.revQ.toMarkedPair = g.toMarkedPair := by
  have hq : g.revQ.toMarkedPair.q = g.toMarkedPair.q := by
    funext x
    have h1 : -(-g.qpos x.1 + 1) = g.qpos x.1 - 1 := by abel
    have h2 : -(-g.qpos x.1 - 1) = g.qpos x.1 + 1 := by abel
    simp only [Geo.toMarkedPair, revQ_sign, revQ_qpos, revQ_qsite, Bool.not_not, h1, h2]
    cases x.2 <;> cases g.sign x.1 <;> simp
  have hp : g.revQ.toMarkedPair.p = g.toMarkedPair.p := rfl
  have hr : g.revQ.toMarkedPair.root = g.toMarkedPair.root := rfl
  cases h1 : g.revQ.toMarkedPair
  cases h2 : g.toMarkedPair
  rw [h1, h2] at hq hp hr
  simp only at hq hp hr
  rw [hq, hp, hr]

/-- The slot map of the transposition. -/
def transSlot (g : Geo N) : Fin (N + 1) × Bool ≃ Fin (N + 1) × Bool where
  toFun x := (g.qsite x.1, xor x.2 (g.sign (g.qsite x.1)))
  invFun x := (g.qpos x.1, xor x.2 (g.sign x.1))
  left_inv x := by simp
  right_inv x := by simp

/-- Transposition exchanges `P` and `Q`. -/
def transIso (g : Geo N) : Iso g.transpose.toMarkedPair g.toMarkedPair.swap where
  slot := transSlot g
  map_flip x := by simp [transSlot, flipSlot]
  map_p x := by
    rcases x with ⟨k, b⟩
    cases b <;> cases h : g.sign (g.qsite k) <;>
      simp [transSlot, Geo.toMarkedPair, MarkedPair.swap, h]
  map_q x := by
    rcases x with ⟨k, b⟩
    simp only [transSlot, Geo.toMarkedPair, MarkedPair.swap, Equiv.coe_fn_mk, transpose_sign,
      transpose_qsite, transpose_qpos]
    cases b <;> cases h : g.sign (g.qsite k) <;> simp
  map_root := rfl

theorem sym : SymStatement := fun _ g ↦ ⟨revQ_toMarkedPair g, ⟨transIso g⟩⟩

/-! ## The order `Q` -/

/-- The slots along `Q`. -/
def wQ (g : Geo N) (n : ℕ) : Fin (N + 1) × Bool := transSlot g (wP N n)

theorem readerQ (g : Geo N) : Reader (N + 1) g.toMarkedPair.q (wQ g) :=
  (readerP g.transpose).map (transSlot g) (transIso g).map_flip (transIso g).map_p

theorem wQ_even (g : Geo N) (k : ℕ) :
    wQ g (2 * k) = (g.qsite (site N k), g.sign (g.qsite (site N k))) := by
  simp [wQ, wP_even, transSlot]

theorem wQ_odd (g : Geo N) (k : ℕ) :
    wQ g (2 * k + 1) = (g.qsite (site N k), !g.sign (g.qsite (site N k))) := by
  simp [wQ, wP_odd, transSlot]

theorem toMarkedPairValid : ToMarkedPairValidStatement := fun _ g ↦
  ⟨(readerP g).invol, (readerQ g).invol, (readerP g).ne, (readerQ g).ne, (readerP g).ham,
    (readerQ g).ham⟩

end Normal
end RemovableCircuits
end GraphPuzzles
