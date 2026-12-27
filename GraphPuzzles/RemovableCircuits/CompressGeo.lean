module

public import GraphPuzzles.RemovableCircuits.CompressColour

@[expose] public section

/-!
# Compression of segments: normal forms

The numberings of the two circuits of a normal form, their reversals and rotations, and the
`Setup` of a restriction.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Compress

open MarkedPair

namespace COrd

variable {S : Type} {p : S × Bool → S × Bool} {N : ℕ}

/-- A numbering from the forward rules and the involution. -/
def ofStep (hp : ∀ x, p (p x) = x) (site : ℕ → S) (pos : S → ℕ) (inn : S → Bool)
    (h1 : ∀ x, pos x ≤ N) (h2 : ∀ x, site (pos x) = x) (h3 : ∀ i, i ≤ N → pos (site i) = i)
    (h4 : ∀ i, i < N → p (site i, !inn (site i)) = (site (i + 1), inn (site (i + 1))))
    (h5 : p (site N, !inn (site N)) = (site 0, inn (site 0))) : COrd p N :=
  ⟨site, pos, inn, h1, h2, h3, h4, fun i hi ↦ by rw [← h4 i hi, hp], h5, by rw [← h5, hp]⟩

/-- Read the circuit backwards from the same site. -/
def rev (O : COrd p N) : COrd p N :=
  ofStep O.invol (fun i ↦ if i = 0 then O.site 0 else O.site (N + 1 - i))
    (fun x ↦ if O.pos x = 0 then 0 else N + 1 - O.pos x) (fun x ↦ !O.inn x)
    (fun x ↦ by split_ifs <;> omega)
    (fun x ↦ by
      have := O.pos_le x
      by_cases h : O.pos x = 0
      · rw [ite_eq_left h, ite_eq_left rfl, O.site_eq h]
      · rw [ite_eq_right h, ite_eq_right (by omega), O.site_eq (x := x) (by omega)])
    (fun i hi ↦ by
      by_cases h : i = 0
      · rw [ite_eq_left h, O.pos_site 0 (by omega), ite_eq_left rfl, h]
      · rw [ite_eq_right h, O.pos_site _ (by omega), ite_eq_right (by omega)]; omega)
    (fun i hi ↦ by
      rw [Bool.not_not, ite_eq_right (Nat.succ_ne_zero i)]
      by_cases h : i = 0
      · subst h
        rw [ite_eq_left rfl]
        exact O.first
      · rw [ite_eq_right h]
        have := O.back (N - i) (by omega)
        rwa [show N - i + 1 = N + 1 - i by omega, show N - i = N + 1 - (i + 1) by omega] at this)
    (by
      rw [Bool.not_not, ite_eq_left rfl]
      by_cases h : N = 0
      · subst h
        exact O.first
      · rw [ite_eq_right h, show N + 1 - N = 0 + 1 by omega]
        exact O.back 0 (by omega))

/-- Start the numbering at the position `k`. -/
def rot (O : COrd p N) (k : ℕ) (hk : k ≤ N) : COrd p N :=
  ofStep O.invol (fun i ↦ if i + k ≤ N then O.site (i + k) else O.site (i + k - (N + 1)))
    (fun x ↦ if k ≤ O.pos x then O.pos x - k else O.pos x + (N + 1 - k)) O.inn
    (fun x ↦ by have := O.pos_le x; split_ifs <;> omega)
    (fun x ↦ by
      have := O.pos_le x
      by_cases h : k ≤ O.pos x
      · rw [ite_eq_left h, ite_eq_left (by omega), O.site_eq (x := x) (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega), O.site_eq (x := x) (by omega)])
    (fun i hi ↦ by
      by_cases h : i + k ≤ N
      · rw [ite_eq_left h, O.pos_site _ h, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right h, O.pos_site _ (by omega), ite_eq_right (by omega)]; omega)
    (fun i hi ↦ by
      rcases Nat.lt_trichotomy (i + k) N with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), show i + 1 + k = i + k + 1 by omega]
        exact O.step _ h
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), O.site_eq (O.pos_site (i + k) (by omega)),
          show i + 1 + k - (N + 1) = 0 by omega, h]
        exact O.last
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show i + 1 + k - (N + 1) = i + k - (N + 1) + 1 by omega]
        exact O.step _ (by omega))
    (by
      by_cases h : k = 0
      · subst h
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact O.last
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have := O.step (N + k - (N + 1)) (by omega)
        rwa [show N + k - (N + 1) + 1 = 0 + k by omega] at this)

theorem rev_pos (O : COrd p N) (x : S) :
    O.rev.pos x = if O.pos x = 0 then 0 else N + 1 - O.pos x := rfl

theorem rot_pos (O : COrd p N) (k : ℕ) (hk : k ≤ N) (x : S) :
    (O.rot k hk).pos x = if k ≤ O.pos x then O.pos x - k else O.pos x + (N + 1 - k) := rfl

/-- The numbering used for a quadrant. -/
theorem quadOrd {p : Fin (N + 1) × Bool → Fin (N + 1) × Bool} (O : COrd p N) (b : Fin N → Fin N)
    (h0 : O.pos 0 = 0) (hb : ∀ x, O.pos x.succ = (b x).1 + 1) (r : Bool) :
    ∃ O₂ : COrd p N, (∀ s, O₂.inn s = xor (O.inn s) r) ∧ O₂.pos 0 = 0 ∧
      (∀ x : Fin N, 0 < O₂.pos x.succ) ∧
      ∀ x y : Fin N, O₂.pos x.succ < O₂.pos y.succ ↔ if r then b y < b x else b x < b y := by
  cases r
  · exact ⟨O, by simp, h0, fun x ↦ by rw [hb]; omega, fun x y ↦ by
      rw [hb, hb]; exact Nat.succ_lt_succ_iff⟩
  · refine ⟨O.rev, fun s ↦ (Bool.xor_true _).symm, by rw [rev_pos, h0]; rfl, fun x ↦ ?_,
      fun x y ↦ ?_⟩
    · have := (b x).2
      rw [rev_pos, hb, ite_eq_right (by omega)]; omega
    · have := (b x).2
      have := (b y).2
      rw [rev_pos, rev_pos, hb, hb, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, Fin.lt_def]
      omega

/-- The numbering used for a rectangle. -/
theorem rectOrd {p : Fin (N + 1) × Bool → Fin (N + 1) × Bool} (O : COrd p N) (b : Fin N → Fin N)
    (h0 : O.pos 0 = 0) (hb : ∀ x, O.pos x.succ = (b x).1 + 1) (v w : Fin N) (hvw : b v ≠ b w) :
    ∃ O₂ : COrd p N, (∀ s, O₂.inn s = xor (O.inn s) (decide (b w < b v))) ∧
      O₂.pos v.succ = 0 ∧ O₂.pos w.succ ≤ O₂.pos 0 ∧ 0 < O₂.pos w.succ ∧
      (∀ x : Fin N, (0 < O₂.pos x.succ ∧ O₂.pos x.succ < O₂.pos w.succ) ↔
        ((b v < b x ∧ b x < b w) ∨ (b w < b x ∧ b x < b v))) ∧
      ∀ x y : Fin N, O₂.pos x.succ < O₂.pos w.succ → O₂.pos y.succ < O₂.pos w.succ →
        (if decide (b w < b v) = true then b y < b x else b x < b y) →
        O₂.pos x.succ < O₂.pos y.succ := by
  have hv := (b v).2
  have hw := (b w).2
  have hne : (b v).1 ≠ (b w).1 := fun h ↦ hvw (Fin.ext h)
  simp only [Fin.lt_def, decide_eq_true_eq]
  by_cases h : (b w).1 < (b v).1
  · have key : ∀ x, O.rev.pos x.succ = N - (b x).1 := fun x ↦ by
      rw [rev_pos, hb, ite_eq_right (Nat.succ_ne_zero _)]; omega
    have key0 : O.rev.pos 0 = 0 := by rw [rev_pos, h0]; rfl
    have kv : ∀ x : Fin N, (O.rev.rot (N - (b v).1) (by omega)).pos x.succ =
        if (b x).1 ≤ (b v).1 then (b v).1 - (b x).1 else N + 1 + (b v).1 - (b x).1 := fun x ↦ by
      have := (b x).2
      rw [rot_pos, key]
      split_ifs <;> omega
    refine ⟨O.rev.rot (N - (b v).1) (by omega), fun s ↦ ?_, ?_, ?_, ?_,
      fun x ↦ ?_, fun x y ↦ ?_⟩
    · change (!O.inn s) = _
      simp [h]
    · rw [kv]; split_ifs <;> omega
    · rw [kv, rot_pos, key0]; split_ifs <;> omega
    · rw [kv]; split_ifs <;> omega
    · have := (b x).2
      rw [kv, kv]; split_ifs <;> omega
    · have := (b x).2
      have := (b y).2
      rw [kv, kv, kv]
      split_ifs <;> omega
  · refine ⟨O.rot ((b v).1 + 1) (by omega), fun s ↦ ?_, ?_, ?_, ?_,
      fun x ↦ ?_, fun x y ↦ ?_⟩
    · change O.inn s = _
      simp [h]
    · rw [rot_pos, hb]; split_ifs <;> omega
    · rw [rot_pos, rot_pos, hb, h0]; split_ifs <;> omega
    · rw [rot_pos, hb]; split_ifs <;> omega
    · have := (b x).2
      rw [rot_pos, rot_pos, hb, hb]; split_ifs <;> omega
    · have := (b x).2
      have := (b y).2
      rw [rot_pos, rot_pos, rot_pos, hb, hb, hb]
      split_ifs <;> omega

end COrd

section base

variable {N : ℕ} (g : Geo N)

theorem fin_add_one {i : ℕ} (h : i < N) :
    (⟨i, by omega⟩ : Fin (N + 1)) + 1 = ⟨i + 1, by omega⟩ := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; exact h)]

theorem fin_last_add_one : (⟨N, by omega⟩ : Fin (N + 1)) + 1 = 0 := Fin.last_add_one N

theorem qpos_qsite (i : Fin (N + 1)) : g.qpos (g.qsite i) = i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Geo.qpos, Geo.qsite]

theorem qsite_qpos (i : Fin (N + 1)) : g.qsite (g.qpos i) = i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Geo.qpos, Geo.qsite]

theorem p_invol (x : Fin (N + 1) × Bool) : g.toMarkedPair.p (g.toMarkedPair.p x) = x := by
  obtain ⟨x, b⟩ := x
  cases b <;> simp [Geo.toMarkedPair]

theorem q_invol (x : Fin (N + 1) × Bool) : g.toMarkedPair.q (g.toMarkedPair.q x) = x := by
  obtain ⟨x, b⟩ := x
  by_cases h : b = !g.sign x
  · simp [Geo.toMarkedPair, h, qpos_qsite, qsite_qpos]
  · have h' : b = g.sign x := by cases b <;> cases hs : g.sign x <;> simp_all
    simp [Geo.toMarkedPair, h', qpos_qsite, qsite_qpos]

/-- The circuit `P` of a normal form, read from the root. -/
def baseP : COrd g.toMarkedPair.p N :=
  COrd.ofStep (p_invol g) (fun i ↦ if h : i ≤ N then ⟨i, by omega⟩ else 0) (fun x ↦ x.1)
    (fun _ ↦ false) (fun x ↦ by omega) (fun x ↦ by simp [Nat.le_of_lt_succ x.2])
    (fun i hi ↦ by simp [hi])
    (fun i hi ↦ by
      have h1 : i ≤ N := by omega
      have h2 : i + 1 ≤ N := by omega
      simp only [h1, h2, dite_true, Geo.toMarkedPair, Bool.not_false, ite_true]
      rw [fin_add_one hi])
    (by
      simp only [le_refl, dite_true, Geo.toMarkedPair, Bool.not_false, ite_true]
      rw [fin_last_add_one]
      simp)

/-- The circuit `Q` of a normal form, read from the root. -/
def baseQ : COrd g.toMarkedPair.q N :=
  COrd.ofStep (q_invol g) (fun i ↦ g.qsite (if h : i ≤ N then ⟨i, by omega⟩ else 0))
    (fun x ↦ (g.qpos x).1) g.sign (fun x ↦ by omega)
    (fun x ↦ by simp [Nat.le_of_lt_succ (g.qpos x).2, qsite_qpos])
    (fun i hi ↦ by simp [hi, qpos_qsite])
    (fun i hi ↦ by
      have h1 : i ≤ N := by omega
      have h2 : i + 1 ≤ N := by omega
      simp only [h1, h2, dite_true, Geo.toMarkedPair, ite_true]
      rw [qpos_qsite, fin_add_one hi])
    (by
      simp only [le_refl, dite_true, Geo.toMarkedPair, ite_true]
      rw [qpos_qsite, fin_last_add_one]
      simp)

theorem baseP_pos (x : Fin (N + 1)) : (baseP g).pos x = x.1 := rfl
theorem baseQ_pos (x : Fin (N + 1)) : (baseQ g).pos x = (g.qpos x).1 := rfl
theorem baseP_inn (x : Fin (N + 1)) : (baseP g).inn x = false := rfl
theorem baseQ_inn (x : Fin (N + 1)) : (baseQ g).inn x = g.sign x := rfl
theorem baseP_site : (baseP g).site 0 = 0 := COrd.site_eq _ rfl
theorem baseQ_site : (baseQ g).site 0 = 0 := COrd.site_eq _ rfl

end base

/-- A success of a restriction lifts, for any numberings of the two circuits that start at a
common site `v`, number the retained points increasingly, and pass exactly them before `w`. -/
theorem lift_of_ords {N n : ℕ} (g : Geo N) (g' : Geo n) (OP : COrd g.toMarkedPair.p N)
    (OQ : COrd g.toMarkedPair.q N) (v w : Fin (N + 1)) (φ : Fin n → Fin N) (rP rQ : Bool)
    (iP : ∀ s, OP.inn s = rP) (iQ : ∀ s, OQ.inn s = xor (g.sign s) rQ)
    (vP : OP.pos v = 0) (vQ : OQ.pos v = 0) (wP : 0 < OP.pos w) (wQ : 0 < OQ.pos w)
    (hR : ∀ x : Fin (N + 1), (0 < OP.pos x ∧ OP.pos x < OP.pos w ∧ 0 < OQ.pos x ∧
      OQ.pos x < OQ.pos w) ↔ ∃ k, (φ k).succ = x)
    (mP : ∀ k l, k < l → OP.pos (φ k).succ < OP.pos (φ l).succ)
    (mQ : ∀ k l, g'.ht k < g'.ht l → OQ.pos (φ k).succ < OQ.pos (φ l).succ)
    (hsg : ∀ k, g'.sg k = xor (g.sg (φ k)) (xor rP rQ)) (h0 : g'.sgRoot = false)
    (oP : OP.pos 0 = 0 ∨ OP.pos w ≤ OP.pos 0) (oQ : OQ.pos 0 = 0 ∨ OQ.pos w ≤ OQ.pos 0)
    (h : g'.toMarkedPair.Success) : g.toMarkedPair.Success := by
  have hφ := fun k ↦ (hR (φ k).succ).2 ⟨k, rfl⟩
  let ψ : Fin (n + 1) → Fin (N + 1) := Fin.cases v fun k ↦ (φ k).succ
  have ψ0 : ψ 0 = v := rfl
  have ψs : ∀ k : Fin n, ψ k.succ = (φ k).succ := fun _ ↦ rfl
  have TP : Track OP (baseP g') ψ (fun _ ↦ rP) (OP.pos w) := by
    refine ⟨OP.pos_le _, by rw [baseP_site, ψ0, vP], ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k ↦ ?_) k
      · rw [ψ0, vP]; exact wP
      · rw [ψs]; exact (hφ k).2.1
    · intro k l
      rw [baseP_pos, baseP_pos]
      refine Fin.cases ?_ (fun k ↦ ?_) k <;> refine Fin.cases ?_ (fun l ↦ ?_) l
      · intro h; exact absurd h (lt_irrefl _)
      · intro _; rw [ψ0, vP, ψs]; exact (hφ l).1
      · intro h; exact absurd h (Nat.not_lt_zero _)
      · intro h
        rw [ψs, ψs]
        refine mP k l ?_
        exact Nat.lt_of_succ_lt_succ h
    · intro k _
      rw [iP, baseP_inn, Bool.false_xor]
  have TQ : Track OQ (baseQ g') ψ (fun _ ↦ rP) (OQ.pos w) := by
    refine ⟨OQ.pos_le _, by rw [baseQ_site, ψ0, vQ], ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k ↦ ?_) k
      · rw [ψ0, vQ]; exact wQ
      · rw [ψs]; exact (hφ k).2.2.2
    · intro k l
      rw [baseQ_pos, baseQ_pos]
      refine Fin.cases ?_ (fun k ↦ ?_) k <;> refine Fin.cases ?_ (fun l ↦ ?_) l
      · intro h; exact absurd h (lt_irrefl _)
      · intro _; rw [ψ0, vQ, ψs]; exact (hφ l).2.2.1
      · intro h; exact absurd h (Nat.not_lt_zero _)
      · intro h
        rw [ψs, ψs]
        refine mQ k l ?_
        exact Nat.lt_of_succ_lt_succ h
    · intro k
      refine Fin.cases ?_ (fun k ↦ ?_) k
      · intro h; exact absurd rfl h
      · intro _
        rw [iQ, baseQ_inn, ψs]
        change xor (g.sg (φ k)) rQ = xor (g'.sg k) rP
        rw [hsg]
        cases g.sg (φ k) <;> cases rP <;> cases rQ <;> rfl
  let A : Setup g.toMarkedPair g'.toMarkedPair N n :=
    { P := OP, Q := OQ, P' := baseP g', Q' := baseQ g', φ := ψ, ε := fun _ ↦ rP
      pw := OP.pos w, qw := OQ.pos w, TP := TP, TQ := TQ
      rootP := baseP_site g', rootQ := baseQ_site g'
      common := h0.symm
      v_eq := by rw [OP.site_eq vP, OQ.site_eq vQ]
      w_eq := by rw [OP.site_pos, OQ.site_pos]
      ret := fun x h1 h2 h3 h4 ↦ by
        obtain ⟨k, hk⟩ := (hR x).1 ⟨h1, h2, h3, h4⟩
        exact ⟨k.succ, hk⟩
      outer := ⟨oP, oQ⟩ }
  exact A.success h

end Compress
end RemovableCircuits
end GraphPuzzles
