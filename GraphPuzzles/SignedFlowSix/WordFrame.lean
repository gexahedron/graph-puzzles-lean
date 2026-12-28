module

public import GraphPuzzles.SignedFlowSix.WordCode

@[expose] public section

/-!
# The word of a ring: the copies of `D_1` in `wordRing w`

A copy of `D_1` in a graph is an injective map of the eight places that respects adjacency and
parallel edges. We show that in `wordRing w` (at least five pieces) the only copies are the
pieces with the letter `true`, up to the symmetries of `D_1`.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Word

variable {k : ℕ}

/-- A copy of the piece `D_1`. -/
structure IsCopy (S : SG) (t : Fin 8 → S.V) : Prop where
  inj : Function.Injective t
  adj : ∀ x y, loc true x y = true → Adj S (t x) (t y)
  par : ∀ x y, dbl true x y = true → Par S (t x) (t y)

theorem exists_copy (hk : 5 ≤ k) (w : Fin k → Bool) (i : Fin k) (hi : w i = true) :
    ∃ t, IsCopy (wordRing w) t ∧ ∀ x, code w (t x) = (i, x) := by
  have hs : ∀ x, ∃ v : (wordRing w).V, code w v = (i, x) := by
    have : ∀ b, b = true → ∀ x, ∃ v, place b v = x := by
      rintro _ rfl; exact place_surjective
    intro x
    obtain ⟨v, hv⟩ := this _ hi x
    exact ⟨⟨i, v⟩, Prod.ext rfl hv⟩
  choose t ht using hs
  refine ⟨t, ⟨fun x y h ↦ ?_, fun x y h ↦ ?_, fun x y h ↦ ?_⟩, ht⟩
  · have := congrArg (code w) h
    rw [ht, ht] at this
    exact (Prod.ext_iff.mp this).2
  · rw [adj_iff, ht, ht]
    exact .inl ⟨rfl, by rw [hi]; exact h⟩
  · rw [par_iff hk, ht, ht]
    exact ⟨rfl, by rw [hi]; exact h⟩

variable {w : Fin k → Bool} {i : Fin k} {a b : Fin k × Fin 8}

theorem par_cases (h : CPar w a b) : ∃ i,
    (w i = false ∧ ((a = (i, 0) ∧ b = (i, 2)) ∨ (a = (i, 2) ∧ b = (i, 0)))) ∨
    (w i = true ∧ ((a = (i, 4) ∧ b = (i, 5)) ∨ (a = (i, 5) ∧ b = (i, 4)) ∨
      (a = (i, 6) ∧ b = (i, 7)) ∨ (a = (i, 7) ∧ b = (i, 6)))) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain ⟨h1, h2⟩ := h
  change i = j at h1
  subst h1
  refine ⟨i, ?_⟩
  change dbl (w i) x y = true at h2
  cases hw : w i <;> rw [hw] at h2 <;> simp [dbl] at h2 <;> simp [h2]

/-- The neighbours of a vertex, by its place. -/
theorem nb (h : CAdj w (i, a.2) b) : (b.1 = i ∧ loc (w i) a.2 b.2 = true) ∨
    (a.2 = 2 ∧ b = (finRotate k i, 0)) ∨ (a.2 = 0 ∧ ∃ j, b = (j, 2) ∧ i = finRotate k j) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h1.symm, h2⟩
  · exact .inr (.inl ⟨h1, Prod.ext h3 h2⟩)
  · exact .inr (.inr ⟨h1, b.1, Prod.ext rfl h2, h3⟩)

theorem nb2 (h : CAdj w (i, 2) b) : (b.1 = i ∧ loc (w i) 2 b.2 = true) ∨
    b = (finRotate k i, 0) := by
  rcases nb (a := (i, 2)) h with h | ⟨_, h⟩ | ⟨h, _⟩
  · exact .inl h
  · exact .inr h
  · exact absurd h (show ¬ (2 : Fin 8) = 0 by decide)

theorem nb0 (h : CAdj w (i, 0) b) : (b.1 = i ∧ loc (w i) 0 b.2 = true) ∨
    ∃ j, b = (j, 2) ∧ i = finRotate k j := by
  rcases nb (a := (i, 0)) h with h | ⟨h, _⟩ | ⟨_, h⟩
  · exact .inl h
  · exact absurd h (show ¬ (0 : Fin 8) = 2 by decide)
  · exact .inr h

theorem nbIn (hw : w i = true) {x : Fin 8} (h0 : x ≠ 0) (h2 : x ≠ 2) (h : CAdj w (i, x) b) :
    ∃ y, b = (i, y) ∧ loc true x y = true := by
  rcases nb (a := (i, x)) h with ⟨h, h'⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨b.2, Prod.ext h rfl, (congrArg (loc · x b.2) hw).symm.trans h'⟩
  · exact absurd h h2
  · exact absurd h h0

theorem loc_false2 : ∀ y, loc false 2 y = true → y = 0 := by decide
theorem loc_false0 : ∀ y, loc false 0 y = true → y = 2 := by decide

/-- Two consecutive digon pieces do not lie on a copy of `D_1`. -/
theorem no_digons (hk : 5 ≤ k) {c0 c1 c3 c4 c5 c6 c7 : Fin k × Fin 8} (hw : w i = false)
    (h4 : c4 = (i, 0)) (h5 : c5 = (i, 2)) (h01 : CAdj w c1 c0) (h03 : CAdj w c3 c0)
    (h41 : CAdj w c4 c1) (h56 : CAdj w c5 c6) (h67 : CPar w c6 c7) (h73 : CAdj w c7 c3)
    (n46 : c6 ≠ c4) (n51 : c1 ≠ c5) (n04 : c0 ≠ c4) (n07 : c0 ≠ c7) (n36 : c3 ≠ c6) : False := by
  subst h4 h5
  have e6 : c6 = (finRotate k i, 0) := by
    rcases nb2 h56 with ⟨h, h'⟩ | h
    · rw [hw] at h'
      exact absurd (Prod.ext h (loc_false2 _ h')) n46
    · exact h
  subst e6
  obtain ⟨hw', e7⟩ : w (finRotate k i) = false ∧ c7 = (finRotate k i, 2) := by
    obtain ⟨j, ⟨hj, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩ :=
      par_cases h67
    · have : finRotate k i = j := congrArg Prod.fst h1
      rw [this]
      exact ⟨hj, h2⟩
    all_goals exact absurd (congrArg Prod.snd h1) (by simp)
  subst e7
  have e3 : c3 = (finRotate k (finRotate k i), 0) := by
    rcases nb2 h73 with ⟨h, h'⟩ | h
    · rw [hw'] at h'
      exact absurd (Prod.ext h (loc_false2 _ h')) n36
    · exact h
  subst e3
  obtain ⟨j, e1, hj⟩ : ∃ j, c1 = (j, 2) ∧ i = finRotate k j := by
    rcases nb0 h41 with ⟨h, h'⟩ | h
    · rw [hw] at h'
      exact absurd (Prod.ext h (loc_false0 _ h')) n51
    · exact h
  subst e1
  have hj0 : c0.1 = j := by
    rcases nb2 h01 with ⟨h, _⟩ | h
    · exact h
    · exact absurd (h.trans (by rw [hj])) n04
  have hj1 : c0.1 = finRotate k (finRotate k i) := by
    rcases nb0 h03 with ⟨h, _⟩ | ⟨l, h, hl⟩
    · exact h
    · exact absurd (h.trans (by rw [(finRotate k).injective hl])) n07
  exact rot3_ne hk j (by rw [← hj, ← hj1, hj0])

theorem loc1 : ∀ y, loc true 1 y = true → y = 0 ∨ y = 2 ∨ y = 4 := by decide
theorem loc3 : ∀ y, loc true 3 y = true → y = 0 ∨ y = 2 ∨ y = 7 := by decide
theorem loc4 : ∀ y, loc true 4 y = true → y = 1 ∨ y = 5 := by decide
theorem loc5 : ∀ y, loc true 5 y = true → y = 4 ∨ y = 6 := by decide
theorem loc6 : ∀ y, loc true 6 y = true → y = 5 ∨ y = 7 := by decide
theorem loc7 : ∀ y, loc true 7 y = true → y = 6 ∨ y = 3 := by decide

/-- A vertex of a frame that is not on its digons and is adjacent to both `p` and `q`. -/
theorem corner (hw : w i = true) {c : Fin k × Fin 8} (h1 : CAdj w (i, 1) c)
    (h3 : CAdj w (i, 3) c) : c = (i, 0) ∨ c = (i, 2) := by
  obtain ⟨y, rfl, hy⟩ := nbIn hw (by decide) (by decide) h1
  obtain ⟨z, hz, hz'⟩ := nbIn hw (by decide) (by decide) h3
  obtain rfl : y = z := congrArg Prod.snd hz
  rcases loc1 y hy with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd hz' (by decide)

theorem par_true (hw : w i = true) {x : Fin 8} (h : CPar w (i, x) b) :
    ∃ y, b = (i, y) ∧ dbl true x y = true :=
  ⟨b.2, Prod.ext h.1.symm rfl, (congrArg (dbl · x b.2) hw).symm.trans h.2⟩

/-- The conclusion of the classification. -/
def Std (w : Fin k → Bool) (c : Fin 8 → Fin k × Fin 8) : Prop :=
  ∃ i, w i = true ∧ ((c 0 = (i, 0) ∧ c 2 = (i, 2)) ∨ (c 0 = (i, 2) ∧ c 2 = (i, 0))) ∧
    ∀ x : Fin 8, 4 ≤ x → 4 ≤ (c x).2

theorem ge_four (c : Fin 8 → Fin k × Fin 8) (h4 : 4 ≤ (c 4).2) (h5 : 4 ≤ (c 5).2)
    (h6 : 4 ≤ (c 6).2) (h7 : 4 ≤ (c 7).2) : ∀ x : Fin 8, 4 ≤ x → 4 ≤ (c x).2 := by
  intro x hx
  have : x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by revert x; decide
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem corners (hw : w i = true) (c : Fin 8 → Fin k × Fin 8) (hne : c 0 ≠ c 2)
    (h0 : CAdj w (i, 1) (c 0)) (h0' : CAdj w (i, 3) (c 0))
    (h2 : CAdj w (i, 1) (c 2)) (h2' : CAdj w (i, 3) (c 2)) :
    (c 0 = (i, 0) ∧ c 2 = (i, 2)) ∨ (c 0 = (i, 2) ∧ c 2 = (i, 0)) := by
  rcases corner hw h0 h0' with h | h <;> rcases corner hw h2 h2' with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) hne

theorem classify (hk : 5 ≤ k) (c : Fin 8 → Fin k × Fin 8) (hinj : Function.Injective c)
    (hadj : ∀ x y, loc true x y = true → CAdj w (c x) (c y))
    (hpar : ∀ x y, dbl true x y = true → CPar w (c x) (c y)) : Std w c := by
  have ne : ∀ x y, x ≠ y → c x ≠ c y := fun x y h h' ↦ h (hinj h')
  have a56 := hadj 5 6 (by decide)
  have a41 := hadj 4 1 (by decide)
  have a73 := hadj 7 3 (by decide)
  have a10 := hadj 1 0 (by decide)
  have a12 := hadj 1 2 (by decide)
  have a30 := hadj 3 0 (by decide)
  have a32 := hadj 3 2 (by decide)
  have p67 := hpar 6 7 (by decide)
  obtain ⟨i, ⟨hw, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ | ⟨hw, ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩⟩⟩ :=
    par_cases (hpar 4 5 (by decide))
  · exact (no_digons hk hw h4 h5 a10 a30 a41 a56 p67 a73 (ne _ _ (by decide)) (ne _ _ (by decide))
      (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))).elim
  · exfalso
    have a65 := hadj 6 5 (by decide)
    obtain ⟨j, e6, hj⟩ : ∃ j, c 6 = (j, 2) ∧ i = finRotate k j := by
      rw [h5] at a56
      rcases nb0 a56 with ⟨h, h'⟩ | h
      · rw [hw] at h'
        exact absurd ((Prod.ext h (loc_false0 _ h') : c 6 = (i, 2)).trans h4.symm)
          (ne _ _ (by decide))
      · exact h
    obtain ⟨hw', e7⟩ : w j = false ∧ c 7 = (j, 0) := by
      obtain ⟨l, ⟨hl, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩⟩ :=
        par_cases p67
      · exact absurd (congrArg Prod.snd (e6.symm.trans h1)) (by simp)
      · have : j = l := congrArg Prod.fst (e6.symm.trans h1)
        rw [this]
        exact ⟨hl, h2⟩
      all_goals exact absurd (congrArg Prod.snd (e6.symm.trans h1)) (by simp)
    exact no_digons hk hw' e7 e6 a30 a10 a73 a65 (hpar 5 4 (by decide)) a41
      (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
      (ne _ _ (by decide))
  · have h6 : c 6 = (i, 6) := by
      rw [h5] at a56
      obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a56
      rcases loc5 y h with rfl | rfl
      · exact absurd (hy.trans h4.symm) (ne _ _ (by decide))
      · exact hy
    have h7 : c 7 = (i, 7) := by
      rw [h6] at p67
      obtain ⟨y, hy, h⟩ := par_true hw p67
      rw [hy, (by decide : ∀ y, dbl true 6 y = true → y = 7) y h]
    have h1 : c 1 = (i, 1) := by
      rw [h4] at a41
      obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a41
      rcases loc4 y h with rfl | rfl
      · exact hy
      · exact absurd (hy.trans h5.symm) (ne _ _ (by decide))
    have h3 : c 3 = (i, 3) := by
      rw [h7] at a73
      obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a73
      rcases loc7 y h with rfl | rfl
      · exact absurd (hy.trans h6.symm) (ne _ _ (by decide))
      · exact hy
    rw [h1] at a10 a12
    rw [h3] at a30 a32
    refine ⟨i, hw, corners hw c (ne _ _ (by decide)) a10 a30 a12 a32, ge_four c ?_ ?_ ?_ ?_⟩
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 4) (congrArg Prod.snd h4).symm
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 5) (congrArg Prod.snd h5).symm
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 6) (congrArg Prod.snd h6).symm
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 7) (congrArg Prod.snd h7).symm
  · exfalso
    rw [h5] at a56
    obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a56
    rcases loc4 y h with rfl | rfl
    · rw [hy] at p67
      obtain ⟨z, _, h⟩ := par_true hw p67
      clear * - h
      revert z; decide
    · exact absurd (hy.trans h4.symm) (ne _ _ (by decide))
  · exfalso
    rw [h5] at a56
    obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a56
    rcases loc7 y h with rfl | rfl
    · exact absurd (hy.trans h4.symm) (ne _ _ (by decide))
    · rw [hy] at p67
      obtain ⟨z, _, h⟩ := par_true hw p67
      clear * - h
      revert z; decide
  · have h6 : c 6 = (i, 5) := by
      rw [h5] at a56
      obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a56
      rcases loc6 y h with rfl | rfl
      · exact hy
      · exact absurd (hy.trans h4.symm) (ne _ _ (by decide))
    have h7 : c 7 = (i, 4) := by
      rw [h6] at p67
      obtain ⟨y, hy, h⟩ := par_true hw p67
      rw [hy, (by decide : ∀ y, dbl true 5 y = true → y = 4) y h]
    have h1 : c 1 = (i, 3) := by
      rw [h4] at a41
      obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a41
      rcases loc7 y h with rfl | rfl
      · exact absurd (hy.trans h5.symm) (ne _ _ (by decide))
      · exact hy
    have h3 : c 3 = (i, 1) := by
      rw [h7] at a73
      obtain ⟨y, hy, h⟩ := nbIn hw (by decide) (by decide) a73
      rcases loc4 y h with rfl | rfl
      · exact hy
      · exact absurd (hy.trans h6.symm) (ne _ _ (by decide))
    rw [h1] at a10 a12
    rw [h3] at a30 a32
    refine ⟨i, hw, corners hw c (ne _ _ (by decide)) a30 a10 a32 a12, ge_four c ?_ ?_ ?_ ?_⟩
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 7) (congrArg Prod.snd h4).symm
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 6) (congrArg Prod.snd h5).symm
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 5) (congrArg Prod.snd h6).symm
    · exact le_of_le_of_eq (by decide : (4 : Fin 8) ≤ 4) (congrArg Prod.snd h7).symm

theorem IsCopy.std (hk : 5 ≤ k) {t : Fin 8 → (wordRing w).V} (ht : IsCopy (wordRing w) t) :
    Std w fun x ↦ code w (t x) :=
  classify hk _ ((code_injective w).comp ht.inj)
    (fun x y h ↦ (adj_iff w _ _).mp (ht.adj x y h))
    (fun x y h ↦ (par_iff hk w _ _).mp (ht.par x y h))

end Word
end SignedFlowSix
end GraphPuzzles
