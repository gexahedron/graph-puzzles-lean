module

public import GraphPuzzles.Planarity.Minor

@[expose] public section

/-!
# `K₃,₃` and `K₅` minors from a cycle and two hubs

Let `C` be a cycle of `G` avoiding two vertices `a`, `b`, given by its half-edges
`cd 0, cd 1, …` (period `N`), and let `a`, `b` be adjacent.  Cutting `C` into arcs gives branch
sets; together with `{a}` and `{b}` they form a `K₃,₃` minor if `a` and `b` have alternating
neighbours `p₁ < p₂ < p₃ < p₄` on `C`, and a `K₅` minor if they have three common neighbours
(Diestel, *Graph Theory*, proof of Lemma 4.4.3).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

section Darts

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype W]
  [Fintype F] {G : LoopMultigraph V E}

/-- The two ends of a half-edge are adjacent. -/
theorem eqvGen_adjIn_dart (S : V → Prop) (d : HalfEdge E) (h0 : S (G.vertex d))
    (h1 : S (G.vertex (endFlip E d))) :
    EqvGen (AdjIn G S) (G.vertex d) (G.vertex (endFlip E d)) := by
  obtain ⟨f, i⟩ := d
  fin_cases i
  · exact EqvGen.rel _ _ ⟨h0, h1, f, rfl, rfl⟩
  · exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨h1, h0, f, rfl, rfl⟩)

/-- A minor model whose edges are given by half-edges pointing from the first end to the
second; edge-injectivity is automatic when `K` is simple. -/
def MinorModel.ofDarts (K : LoopMultigraph W F) (hK : IsSimple K) (branch : V → Option W)
    (nonempty : ∀ w, ∃ v, branch v = some w)
    (connected : ∀ w a b, branch a = some w → branch b = some w →
      EqvGen (AdjIn G fun x ↦ branch x = some w) a b)
    (edgeDart : F → HalfEdge E)
    (h0 : ∀ f, branch (G.vertex (edgeDart f)) = some (K.endAt f 0))
    (h1 : ∀ f, branch (G.vertex (endFlip E (edgeDart f))) = some (K.endAt f 1)) :
    MinorModel K G where
  branch := branch
  nonempty := nonempty
  connected := connected
  edge f := (edgeDart f).1
  edge_injective := by
    intro f f' hff
    change (edgeDart f).1 = (edgeDart f').1 at hff
    have key : ∀ f, ∀ i, branch (G.endAt (edgeDart f).1 i) =
        some (K.endAt f (if i = (edgeDart f).2 then 0 else 1)) := by
      intro f i
      by_cases hi : i = (edgeDart f).2
      · rw [ite_eq_left hi, hi]; exact h0 f
      · rw [ite_eq_right hi]
        have : i = Fin.rev (edgeDart f).2 := by
          revert hi; generalize (edgeDart f).2 = k; fin_cases i <;> fin_cases k <;> simp
        rw [this]; exact h1 f
    have e0 := key f (edgeDart f).2
    have e1 := key f (Fin.rev (edgeDart f).2)
    rw [hff] at e0 e1
    rw [key f' _] at e0 e1
    simp only [ite_true, Option.some.injEq] at e0 e1
    have hrev : Fin.rev (edgeDart f).2 ≠ (edgeDart f).2 := by
      generalize (edgeDart f).2 = k; fin_cases k <;> decide
    rw [ite_eq_right hrev] at e1
    by_cases hk : (edgeDart f).2 = (edgeDart f').2
    · rw [ite_eq_left hk] at e0
      rw [ite_eq_right (by rw [← hk]; exact hrev)] at e1
      exact (hK.2 f f' 0 0 e0.symm e1.symm)
    · rw [ite_eq_right hk] at e0
      have : Fin.rev (edgeDart f).2 = (edgeDart f').2 := by
        revert hk; generalize (edgeDart f).2 = k; generalize (edgeDart f').2 = k'
        fin_cases k <;> fin_cases k' <;> simp
      rw [ite_eq_left this] at e1
      exact hK.2 f f' 0 1 e0.symm e1.symm
  endMap f := if (edgeDart f).2 = 0 then Equiv.refl _ else Equiv.swap 0 1
  edge_ends f i := by
    have a0 := h0 f
    have a1 := h1 f
    rcases hd : edgeDart f with ⟨g, k⟩
    rw [hd] at a0 a1
    change branch (G.endAt g k) = _ at a0
    change branch (G.endAt g (Fin.rev k)) = _ at a1
    fin_cases k <;> fin_cases i <;> simp at a0 a1 ⊢ <;> first | exact a0 | exact a1

end Darts

section Hub

variable {V E W : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype W]
  [DecidableEq W]

open Classical in
/-- The branch sets: `{a}`, `{b}`, and the arcs of the cycle `cv` read in the window
`[p₀, p₀ + N)`. -/
noncomputable def hubBranch (a b : V) (wa wb : W) (cv : ℕ → V) (N p₀ : ℕ) (arcOf : ℕ → W)
    (g : V) : Option W :=
  if g = a then some wa else if g = b then some wb else
    if h : ∃ j, p₀ ≤ j ∧ j < p₀ + N ∧ cv j = g then some (arcOf (Nat.find h)) else none

variable {a b : V} {wa wb : W} {cv : ℕ → V} {N p₀ : ℕ} {arcOf : ℕ → W}

theorem window_inj (hper : ∀ j, cv (j + N) = cv j)
    (hinj : ∀ j j', j < N → j' < N → cv j = cv j' → j = j') {j j' : ℕ}
    (hj : p₀ ≤ j ∧ j < p₀ + N) (hj' : p₀ ≤ j' ∧ j' < p₀ + N) (h : cv j = cv j') : j = j' := by
  have hmod : ∀ t, cv t = cv (t % N) := by
    intro t
    conv_lhs => rw [← Nat.mod_add_div t N]
    induction t / N with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  have hN : 0 < N := by omega
  rw [hmod j, hmod j'] at h
  have := hinj _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) h
  have h1 := Nat.mod_add_div j N
  have h2 := Nat.mod_add_div j' N
  -- both `j` and `j'` lie in a window of length `N`
  have hq : j / N = j' / N ∨ j / N + 1 = j' / N ∨ j' / N + 1 = j / N := by
    have : j / N ≤ j' / N + 1 := by
      by_contra hc
      have : N * (j' / N + 2) ≤ N * (j / N) := Nat.mul_le_mul_left _ (by omega)
      have := Nat.mod_lt j' hN
      nlinarith
    have : j' / N ≤ j / N + 1 := by
      by_contra hc
      have : N * (j / N + 2) ≤ N * (j' / N) := Nat.mul_le_mul_left _ (by omega)
      have := Nat.mod_lt j hN
      nlinarith
    omega
  rcases hq with hq | hq | hq
  · rw [← h1, ← h2, this, hq]
  · exfalso
    have : N * (j' / N) = N * (j / N) + N := by rw [← hq, Nat.mul_succ]
    omega
  · exfalso
    have : N * (j / N) = N * (j' / N) + N := by rw [← hq, Nat.mul_succ]
    omega

theorem hubBranch_a : hubBranch a b wa wb cv N p₀ arcOf a = some wa := by
  simp [hubBranch]

theorem hubBranch_b (hab : a ≠ b) : hubBranch a b wa wb cv N p₀ arcOf b = some wb := by
  simp [hubBranch, hab.symm]

theorem hubBranch_cv (hper : ∀ j, cv (j + N) = cv j)
    (hinj : ∀ j j', j < N → j' < N → cv j = cv j' → j = j') (hna : ∀ j, cv j ≠ a)
    (hnb : ∀ j, cv j ≠ b) {j : ℕ} (hj : p₀ ≤ j ∧ j < p₀ + N) :
    hubBranch a b wa wb cv N p₀ arcOf (cv j) = some (arcOf j) := by
  classical
  have hex : ∃ t, p₀ ≤ t ∧ t < p₀ + N ∧ cv t = cv j := ⟨j, hj.1, hj.2, rfl⟩
  unfold hubBranch
  rw [ite_eq_right (hna j), ite_eq_right (hnb j), dite_eq_left hex]
  congr 2
  have hs := Nat.find_spec hex
  exact window_inj hper hinj ⟨hs.1, hs.2.1⟩ hj hs.2.2

theorem hubBranch_eq_some {g : V} {w : W} (h : hubBranch a b wa wb cv N p₀ arcOf g = some w) :
    (g = a ∧ w = wa) ∨ (g ≠ a ∧ g = b ∧ w = wb) ∨
      (g ≠ a ∧ g ≠ b ∧ ∃ j, p₀ ≤ j ∧ j < p₀ + N ∧ cv j = g ∧ arcOf j = w) := by
  classical
  unfold hubBranch at h
  by_cases ha : g = a
  · rw [ite_eq_left ha] at h; exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  rw [ite_eq_right ha] at h
  by_cases hb : g = b
  · rw [ite_eq_left hb] at h; exact Or.inr (Or.inl ⟨ha, hb, (Option.some.inj h).symm⟩)
  rw [ite_eq_right hb] at h
  by_cases hex : ∃ j, p₀ ≤ j ∧ j < p₀ + N ∧ cv j = g
  · rw [dite_eq_left hex] at h
    have hs := Nat.find_spec hex
    exact Or.inr (Or.inr ⟨ha, hb, _, hs.1, hs.2.1, hs.2.2, Option.some.inj h⟩)
  · rw [dite_eq_right hex] at h; exact absurd h (by simp)

/-- The arcs of a cycle are connected. -/
theorem eqvGen_arc {G : LoopMultigraph V E} (cd : ℕ → HalfEdge E)
    (hsucc : ∀ j, G.vertex (endFlip E (cd j)) = G.vertex (cd (j + 1))) (S : V → Prop)
    {l j j' : ℕ} (hS : ∀ t, l ≤ t → t ≤ j' → S (G.vertex (cd t))) (hlj : l ≤ j) (hjj : j ≤ j') :
    EqvGen (AdjIn G S) (G.vertex (cd j)) (G.vertex (cd j')) := by
  induction j' with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact EqvGen.refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjj with h | h
    · rw [h]; exact EqvGen.refl _
    · refine (ih (fun t ht htn ↦ hS t ht (by omega)) (by omega)).trans _ _ _ ?_
      rw [← hsucc n]
      exact eqvGen_adjIn_dart S (cd n) (hS n (by omega) (by omega))
        (by rw [hsucc n]; exact hS (n + 1) (by omega) le_rfl)

end Hub

section Models

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- **A minor from a cycle with two hubs.** -/
theorem minorModel_of_hubCycle {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W]
    (K : LoopMultigraph W F) (hK : IsSimple K) {a b : V} (hab : a ≠ b) {wa wb : W}
    (hwab : wa ≠ wb) (cd : ℕ → HalfEdge E) {N : ℕ} (p₀ : ℕ)
    (hsucc : ∀ j, G.vertex (endFlip E (cd j)) = G.vertex (cd (j + 1)))
    (hper : ∀ j, cd (j + N) = cd j)
    (hinj : ∀ j j', j < N → j' < N → G.vertex (cd j) = G.vertex (cd j') → j = j')
    (hna : ∀ j, G.vertex (cd j) ≠ a) (hnb : ∀ j, G.vertex (cd j) ≠ b) (arcOf : ℕ → W)
    (harc_a : ∀ j, arcOf j ≠ wa) (harc_b : ∀ j, arcOf j ≠ wb)
    (hconv : ∀ j j' t, p₀ ≤ j → j ≤ t → t ≤ j' → j' < p₀ + N → arcOf j = arcOf j' →
      arcOf t = arcOf j)
    (hsurj : ∀ w, w ≠ wa → w ≠ wb → ∃ j, p₀ ≤ j ∧ j < p₀ + N ∧ arcOf j = w)
    (edgeDart : F → HalfEdge E)
    (h0 : ∀ f, hubBranch a b wa wb (fun j ↦ G.vertex (cd j)) N p₀ arcOf
      (G.vertex (edgeDart f)) = some (K.endAt f 0))
    (h1 : ∀ f, hubBranch a b wa wb (fun j ↦ G.vertex (cd j)) N p₀ arcOf
      (G.vertex (endFlip E (edgeDart f))) = some (K.endAt f 1)) :
    Nonempty (MinorModel K G) := by
  classical
  set cv : ℕ → V := fun j ↦ G.vertex (cd j)
  have hper' : ∀ j, cv (j + N) = cv j := fun j ↦ by simp only [cv, hper]
  set br := hubBranch a b wa wb cv N p₀ arcOf with hbr
  refine ⟨MinorModel.ofDarts K hK br ?_ ?_ edgeDart h0 h1⟩
  · intro w
    by_cases ha : w = wa
    · exact ⟨a, by rw [ha]; exact hubBranch_a⟩
    by_cases hb : w = wb
    · exact ⟨b, by rw [hb]; exact hubBranch_b hab⟩
    obtain ⟨j, hj1, hj2, rfl⟩ := hsurj w ha hb
    exact ⟨cv j, hubBranch_cv hper' hinj hna hnb ⟨hj1, hj2⟩⟩
  · intro w g g' hg hg'
    rcases hubBranch_eq_some hg with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, j, hj1, hj2, rfl, rfl⟩
    · rcases hubBranch_eq_some hg' with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, -, j, -, -, -, h⟩
      · exact EqvGen.refl _
      · exfalso; exact hwab h
      · exact absurd h (harc_a j)
    · rcases hubBranch_eq_some hg' with ⟨-, h⟩ | ⟨-, rfl, -⟩ | ⟨-, -, j, -, -, -, h⟩
      · exfalso; exact hwab (by exact h.symm)
      · exact EqvGen.refl _
      · exact absurd h (harc_b j)
    · rcases hubBranch_eq_some hg' with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, j', hj1', hj2', rfl, h⟩
      · exact absurd h (harc_a j)
      · exact absurd h (harc_b j)
      · have key : ∀ j j', p₀ ≤ j → j ≤ j' → j' < p₀ + N → arcOf j = arcOf j' →
            EqvGen (AdjIn G fun x ↦ br x = some (arcOf j)) (cv j) (cv j') := by
          intro j j' hj hjj hj' heq
          refine eqvGen_arc cd hsucc _ (l := j) (fun t ht htj ↦ ?_) le_rfl hjj
          change br (cv t) = _
          rw [hbr, hubBranch_cv hper' hinj hna hnb ⟨by omega, by omega⟩,
            hconv j j' t hj ht htj hj' heq]
        rcases le_total j j' with hjj | hjj
        · exact key j j' hj1 hjj hj2' h.symm
        · have := key j' j hj1' hjj hj2 h
          rw [h] at this
          exact this.symm

/-- **`K₃,₃` minor** from alternating neighbours `p₁ < p₂ < p₃ < p₄ < p₁ + N` of `b, a, b, a`. -/
theorem minorModel_K33_of_hubCycle {a b : V} (hab : a ≠ b) (e₀ : HalfEdge E)
    (he₀ : G.vertex e₀ = a) (he₀' : G.vertex (endFlip E e₀) = b) (cd : ℕ → HalfEdge E) {N : ℕ}
    (hsucc : ∀ j, G.vertex (endFlip E (cd j)) = G.vertex (cd (j + 1)))
    (hper : ∀ j, cd (j + N) = cd j)
    (hinj : ∀ j j', j < N → j' < N → G.vertex (cd j) = G.vertex (cd j') → j = j')
    (hna : ∀ j, G.vertex (cd j) ≠ a) (hnb : ∀ j, G.vertex (cd j) ≠ b) {p₁ p₂ p₃ p₄ : ℕ}
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄) (h41 : p₄ < p₁ + N)
    (db₁ da₂ db₃ da₄ : HalfEdge E)
    (hb₁ : G.vertex db₁ = b) (hb₁' : G.vertex (endFlip E db₁) = G.vertex (cd p₁))
    (ha₂ : G.vertex da₂ = a) (ha₂' : G.vertex (endFlip E da₂) = G.vertex (cd p₂))
    (hb₃ : G.vertex db₃ = b) (hb₃' : G.vertex (endFlip E db₃) = G.vertex (cd p₃))
    (ha₄ : G.vertex da₄ = a) (ha₄' : G.vertex (endFlip E da₄) = G.vertex (cd p₄)) :
    Nonempty (MinorModel K33 G) := by
  classical
  set cv : ℕ → V := fun j ↦ G.vertex (cd j)
  have hper' : ∀ j, cv (j + N) = cv j := fun j ↦ by simp only [cv, hper]
  let arcOf : ℕ → Bool × Fin 3 := fun j ↦
    if j < p₂ then (false, 1) else if j < p₃ then (true, 1) else if j < p₄ then (false, 2)
    else (true, 2)
  let ed : Fin 3 × Fin 3 → HalfEdge E := fun f ↦
    match f.1, f.2 with
    | 0, 0 => e₀
    | 0, 1 => da₂
    | 0, 2 => da₄
    | 1, 0 => endFlip E db₁
    | 1, 1 => cd (p₂ - 1)
    | 1, 2 => endFlip E (cd (p₁ + N - 1))
    | 2, 0 => endFlip E db₃
    | 2, 1 => endFlip E (cd (p₃ - 1))
    | 2, 2 => cd (p₄ - 1)
  have hbv : ∀ j, p₁ ≤ j → j < p₁ + N →
      hubBranch a b (false, 0) (true, 0) cv N p₁ arcOf (cv j) = some (arcOf j) :=
    fun j hj hj' ↦ hubBranch_cv hper' hinj hna hnb ⟨hj, hj'⟩
  have hflip : ∀ j, G.vertex (endFlip E (cd j)) = cv (j + 1) := hsucc
  have hN1 : p₁ + N - 1 + 1 = p₁ + N := by omega
  have hcvN : cv (p₁ + N) = cv p₁ := hper' p₁
  refine minorModel_of_hubCycle K33 isSimple_K33 hab (wa := (false, 0)) (wb := (true, 0))
    (by decide) cd p₁ hsucc hper hinj hna hnb arcOf ?_ ?_ ?_ ?_ ed ?_ ?_
  · intro j; simp only [arcOf]; split_ifs <;> decide
  · intro j; simp only [arcOf]; split_ifs <;> decide
  · intro j j' t hj hjt htj hj' heq
    simp only [arcOf] at heq ⊢
    split_ifs at heq ⊢ <;> first | rfl | (exfalso; omega) | (simp at heq)
  · rintro ⟨s, i⟩ hwa hwb
    fin_cases i <;> cases s
    · exact absurd rfl hwa
    · exact absurd rfl hwb
    · exact ⟨p₁, le_rfl, by omega, by simp [arcOf, h12]⟩
    · exact ⟨p₂, by omega, by omega, by simp [arcOf, h23]⟩
    · exact ⟨p₃, by omega, by omega, by simp [arcOf, h34, show ¬ p₃ < p₂ by omega]⟩
    · exact ⟨p₄, by omega, h41, by simp [arcOf, show ¬ p₄ < p₂ by omega,
        show ¬ p₄ < p₃ by omega]⟩
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [ed, K33] <;> norm_num [-endFlip_apply]
    · rw [he₀]; exact hubBranch_a
    · rw [ha₂]; exact hubBranch_a
    · rw [ha₄]; exact hubBranch_a
    · rw [hb₁', hbv p₁ le_rfl (by omega)]; simp [arcOf, h12]
    · rw [hbv _ (by omega) (by omega)]; simp [arcOf, show p₂ - 1 < p₂ by omega]
    · rw [hflip, hN1, hcvN, hbv p₁ le_rfl (by omega)]; simp [arcOf, h12]
    · rw [hb₃', hbv p₃ (by omega) (by omega)]
      simp [arcOf, h34, show ¬ p₃ < p₂ by omega]
    · rw [hflip, show p₃ - 1 + 1 = p₃ by omega, hbv p₃ (by omega) (by omega)]
      simp [arcOf, h34, show ¬ p₃ < p₂ by omega]
    · rw [hbv _ (by omega) (by omega)]
      simp [arcOf, show ¬ p₄ - 1 < p₂ by omega, show ¬ p₄ - 1 < p₃ by omega,
        show p₄ - 1 < p₄ by omega]
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [ed, K33, endFlip_endFlip] <;> norm_num [-endFlip_apply]
    · rw [he₀']; exact hubBranch_b hab
    · rw [ha₂', hbv p₂ (by omega) (by omega)]; simp [arcOf, h23]
    · rw [ha₄', hbv p₄ (by omega) (by omega)]
      simp [arcOf, show ¬ p₄ < p₂ by omega, show ¬ p₄ < p₃ by omega]
    · rw [hb₁]; exact hubBranch_b hab
    · rw [hflip, show p₂ - 1 + 1 = p₂ by omega, hbv p₂ (by omega) (by omega)]
      simp [arcOf, h23]
    · rw [hbv _ (by omega) (by omega)]
      simp [arcOf, show ¬ p₁ + N - 1 < p₂ by omega, show ¬ p₁ + N - 1 < p₃ by omega,
        show ¬ p₁ + N - 1 < p₄ by omega]
    · rw [hb₃]; exact hubBranch_b hab
    · rw [hbv _ (by omega) (by omega)]
      simp [arcOf, show ¬ p₃ - 1 < p₂ by omega, show p₃ - 1 < p₃ by omega]
    · rw [hflip, show p₄ - 1 + 1 = p₄ by omega, hbv p₄ (by omega) (by omega)]
      simp [arcOf, show ¬ p₄ < p₂ by omega, show ¬ p₄ < p₃ by omega]

/-- **`K₅` minor** from three common neighbours `q₁ < q₂ < q₃ < q₁ + N` of `a` and `b`. -/
theorem minorModel_K5_of_hubCycle {a b : V} (hab : a ≠ b) (e₀ : HalfEdge E)
    (he₀ : G.vertex e₀ = a) (he₀' : G.vertex (endFlip E e₀) = b) (cd : ℕ → HalfEdge E) {N : ℕ}
    (hsucc : ∀ j, G.vertex (endFlip E (cd j)) = G.vertex (cd (j + 1)))
    (hper : ∀ j, cd (j + N) = cd j)
    (hinj : ∀ j j', j < N → j' < N → G.vertex (cd j) = G.vertex (cd j') → j = j')
    (hna : ∀ j, G.vertex (cd j) ≠ a) (hnb : ∀ j, G.vertex (cd j) ≠ b) {q₁ q₂ q₃ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h31 : q₃ < q₁ + N)
    (da₁ da₂ da₃ db₁ db₂ db₃ : HalfEdge E)
    (ha₁ : G.vertex da₁ = a) (ha₁' : G.vertex (endFlip E da₁) = G.vertex (cd q₁))
    (ha₂ : G.vertex da₂ = a) (ha₂' : G.vertex (endFlip E da₂) = G.vertex (cd q₂))
    (ha₃ : G.vertex da₃ = a) (ha₃' : G.vertex (endFlip E da₃) = G.vertex (cd q₃))
    (hb₁ : G.vertex db₁ = b) (hb₁' : G.vertex (endFlip E db₁) = G.vertex (cd q₁))
    (hb₂ : G.vertex db₂ = b) (hb₂' : G.vertex (endFlip E db₂) = G.vertex (cd q₂))
    (hb₃ : G.vertex db₃ = b) (hb₃' : G.vertex (endFlip E db₃) = G.vertex (cd q₃)) :
    Nonempty (MinorModel K5 G) := by
  classical
  set cv : ℕ → V := fun j ↦ G.vertex (cd j)
  have hper' : ∀ j, cv (j + N) = cv j := fun j ↦ by simp only [cv, hper]
  let arcOf : ℕ → Fin 5 := fun j ↦ if j < q₂ then 2 else if j < q₃ then 3 else 4
  let ed : {p : Fin 5 × Fin 5 // p.1 < p.2} → HalfEdge E := fun f ↦
    let i := f.1.1.val
    let j := f.1.2.val
    if i = 0 ∧ j = 2 then da₁ else if i = 0 ∧ j = 3 then da₂ else if i = 0 ∧ j = 4 then da₃
    else if i = 1 ∧ j = 2 then db₁ else if i = 1 ∧ j = 3 then db₂
    else if i = 1 ∧ j = 4 then db₃ else if i = 2 ∧ j = 3 then cd (q₂ - 1)
    else if i = 2 ∧ j = 4 then endFlip E (cd (q₁ + N - 1))
    else if i = 3 ∧ j = 4 then cd (q₃ - 1) else e₀
  have hbv : ∀ j, q₁ ≤ j → j < q₁ + N →
      hubBranch a b (0 : Fin 5) 1 cv N q₁ arcOf (cv j) = some (arcOf j) :=
    fun j hj hj' ↦ hubBranch_cv hper' hinj hna hnb ⟨hj, hj'⟩
  have hflip : ∀ j, G.vertex (endFlip E (cd j)) = cv (j + 1) := hsucc
  have hN1 : q₁ + N - 1 + 1 = q₁ + N := by omega
  have hcvN : cv (q₁ + N) = cv q₁ := hper' q₁
  refine minorModel_of_hubCycle K5 isSimple_K5 hab (wa := (0 : Fin 5)) (wb := 1)
    (by decide) cd q₁ hsucc hper hinj hna hnb arcOf ?_ ?_ ?_ ?_ ed ?_ ?_
  · intro j; simp only [arcOf]; split_ifs <;> decide
  · intro j; simp only [arcOf]; split_ifs <;> decide
  · intro j j' t hj hjt htj hj' heq
    simp only [arcOf] at heq ⊢
    split_ifs at heq ⊢ <;> first | rfl | (exfalso; omega)
  · intro w hwa hwb
    fin_cases w
    · exact absurd rfl hwa
    · exact absurd rfl hwb
    · exact ⟨q₁, le_rfl, by omega, by simp [arcOf, h12]⟩
    · exact ⟨q₂, by omega, by omega, by simp [arcOf, h23]⟩
    · exact ⟨q₃, by omega, h31, by simp [arcOf, show ¬ q₃ < q₂ by omega]⟩
  · rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      norm_num [ed, K5, -endFlip_apply]
    · rw [he₀]; exact hubBranch_a
    · rw [ha₁]; exact hubBranch_a
    · rw [ha₂]; exact hubBranch_a
    · rw [ha₃]; exact hubBranch_a
    · rw [hb₁]; exact hubBranch_b hab
    · rw [hb₂]; exact hubBranch_b hab
    · rw [hb₃]; exact hubBranch_b hab
    · rw [hbv _ (by omega) (by omega)]; simp [arcOf, show q₂ - 1 < q₂ by omega]
    · rw [hflip, hN1, hcvN, hbv q₁ le_rfl (by omega)]; simp [arcOf, h12]
    · rw [hbv _ (by omega) (by omega)]
      simp [arcOf, show ¬ q₃ - 1 < q₂ by omega, show q₃ - 1 < q₃ by omega]
  · rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      norm_num [ed, K5, -endFlip_apply]
    · rw [he₀']; exact hubBranch_b hab
    · rw [ha₁', hbv q₁ le_rfl (by omega)]; simp [arcOf, h12]
    · rw [ha₂', hbv q₂ (by omega) (by omega)]; simp [arcOf, h23]
    · rw [ha₃', hbv q₃ (by omega) (by omega)]; simp [arcOf, show ¬ q₃ < q₂ by omega]
    · rw [hb₁', hbv q₁ le_rfl (by omega)]; simp [arcOf, h12]
    · rw [hb₂', hbv q₂ (by omega) (by omega)]; simp [arcOf, h23]
    · rw [hb₃', hbv q₃ (by omega) (by omega)]; simp [arcOf, show ¬ q₃ < q₂ by omega]
    · rw [hflip, show q₂ - 1 + 1 = q₂ by omega, hbv q₂ (by omega) (by omega)]
      simp [arcOf, h23]
    · rw [hbv _ (by omega) (by omega)]
      simp [arcOf, show ¬ q₁ + N - 1 < q₂ by omega, show ¬ q₁ + N - 1 < q₃ by omega]
    · rw [hflip, show q₃ - 1 + 1 = q₃ by omega, hbv q₃ (by omega) (by omega)]
      simp [arcOf, show ¬ q₃ < q₂ by omega]

end Models

end GraphPuzzles.Planarity
