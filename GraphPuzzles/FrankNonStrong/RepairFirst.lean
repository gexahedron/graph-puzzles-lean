module

public import GraphPuzzles.FrankNonStrong.RepairSetup

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: the assignment `f'`

`f'` is obtained from `f = F + 2U` by reversing the arc from `m` to `p`. It gives a strong
orientation, in which the following edges are deletable: the edges of the rim outside `T_m`, the
edges of `T_m` other than `pq` on which `F` and `U` disagree, and the spoke at `a₂`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A unit arc whose ends have divergence zero passes the local test. -/
theorem passes_zero (hZ : ZeroStatement.{u, v}) (h3 : ∀ v, G.degree v = 3) {h : E → ℤ}
    (h0 : ∀ e, h e ≠ 0) {e : E} (h1 : |h e| = 1)
    (hd : ∀ x, AtVertex G e x → divergence G h x = 0) : PassesLocal G (orientationOf h) e := by
  obtain ⟨ha, hb⟩ := hZ V E G h h3 h0 e h1
  exact ⟨ha (hd _ ⟨_, rfl⟩), hb (hd _ ⟨_, rfl⟩)⟩

theorem value_ite (hs : G.IsSimple) (h : E → ℤ) {e : E} {a b : V} (he : G.Joins e a b) (x : V) :
    valueAt G h e x = if x = a then valueAt G h e a else if x = b then -valueAt G h e a else 0 := by
  by_cases h1 : x = a
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : x = b
    · have : b ≠ a := (joins_ne hs he).symm
      simp only [h2, this, ↓reduceIte]
      exact value_other hs h he
    · simp only [h1, h2, ↓reduceIte]
      exact value_zero h fun h3 ↦ (joins_ends he h3).elim h1 h2

theorem signOf_true {σ : V → Bool} {x : V} (h : σ x = true) : signOf σ x = 1 := by
  simp [signOf, h]

theorem signOf_false {σ : V → Bool} {x : V} (h : σ x = false) : signOf σ x = -1 := by
  simp [signOf, h]

theorem abs_value {h : E → ℤ} {e : E} {x : V} {c : ℤ} (he : AtVertex G e x)
    (hc : valueAt G h e x = c) : |h e| = |c| := by rw [← hc, value_abs h he]

namespace Setup

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E} {F U : E → ℤ}
  {σ : V → Bool} {i₁ i₂ : ℕ} {a₃ p' q' : V}

theorem p_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') :
    p' ≠ w ∧ p' ≠ r 0 ∧ p' ≠ r 1 ∧ p' ≠ r 2 ∧ p' ≠ r i₁ ∧ σ p' = false := by
  obtain ⟨e, he, -, h2, rfl⟩ := S.rankP
  have F := S.frame
  refine ⟨F.ne _, F.ne_lt he (by omega) (by omega), F.ne_lt he (by omega) (by omega),
    F.ne_lt he (by omega) (by omega), ?_, ?_⟩
  · intro h
    exact F.mate_not_anchor (mate_symm S.mateP) (h ▸ S.signs.anchor₁)
  · have := S.signs.chord _ _ S.mateP
    rw [S.signs.one] at this
    simpa using this.symm

theorem neg_two (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') : σ (r 2) = false := by
  have := S.signs.pair 1 (by have := S.frame.three; omega) odd_one
  rw [S.signs.one] at this
  simpa using this.symm

theorem q_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') :
    q' ≠ w ∧ q' ≠ r 0 ∧ q' ≠ r 1 ∧ q' ≠ r 2 ∧ q' ≠ r i₁ ∧ σ q' = true ∧ q' ≠ p' := by
  obtain ⟨e, he, -, h2, rfl⟩ := S.rankQ
  have F := S.frame
  have h3 : σ (r e) = true := by
    have := S.signs.chord _ _ S.mateQ
    rw [S.neg_two] at this
    simpa using this.symm
  refine ⟨F.ne _, F.ne_lt he (by omega) (by omega), F.ne_lt he (by omega) (by omega),
    F.ne_lt he (by omega) (by omega), ?_, h3, ?_⟩
  · intro h
    exact F.mate_not_anchor (mate_symm S.mateQ) (h ▸ S.signs.anchor₁)
  · intro h
    have h4 := S.p_ne.2.2.2.2.2
    rw [← h, h3] at h4
    cases h4

theorem a_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') :
    r i₁ ≠ r 0 ∧ r i₁ ≠ r 1 ∧ r i₁ ≠ r 2 :=
  ⟨fun h ↦ S.na0 (h ▸ S.signs.anchor₁), fun h ↦ S.na1 (h ▸ S.signs.anchor₁),
    fun h ↦ S.na2 (h ▸ S.signs.anchor₁)⟩

theorem low_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') :
    r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2 := by
  have F := S.frame
  have := F.three
  exact ⟨F.ne_lt (by omega) (by omega) (by omega), F.ne_lt (by omega) (by omega) (by omega),
    F.ne_lt (by omega) (by omega) (by omega)⟩

/-- The value of `f` on the outer edge at `x`. -/
theorem f_ou (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {x : V} (hx : x ≠ w) :
    valueAt G (fOf F U) (ou x) x = 2 * signOf σ x := by
  rw [(value_comb F U _ _).1, S.Uou x hx, value_mul, S.F0 _ (S.frame.ouNot x hx)]
  ring

theorem f_even (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {i : ℕ} (hi : i < n)
    (he : Even i) : valueAt G (fOf F U) (ed i) (r i) = 1 := by
  rw [(value_comb F U _ _).1, S.along, value_mul U, S.Ueven i hi he]
  ring

theorem f_odd (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {i : ℕ} (hi : i < n)
    (ho : Odd i) (hs : σ (r i) = true) : valueAt G (fOf F U) (ed i) (r i) = -1 := by
  rw [(value_comb F U _ _).1, S.along, S.Uodd i hi ho, signOf_true hs]
  norm_num

theorem ou_ne_ed (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {x : V} (hx : x ≠ w) (i : ℕ) :
    ou x ≠ ed i := fun h ↦ S.frame.ouNot x hx (h ▸ S.frame.edMem i)

theorem fp_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (e : E) :
    flipAt (fOf F U) (ed 0) e ≠ 0 := by
  have := S.f0 e
  unfold flipAt
  split_ifs <;> omega

theorem fp_div (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (x : V) :
    divergence G (flipAt (fOf F U) (ed 0)) x = if x = r 1 then 2 else if x = w then -2 else 0 := by
  have h3 := S.frame.three
  have h01 := S.low_ne.1
  have h0w := S.frame.ne 0
  have h1w := S.frame.ne 1
  rw [div_flip S.frame.simple, S.divf, value_ite S.frame.simple _ (S.frame.edJoin 0) x,
    S.f_even (by omega) Even.zero]
  by_cases h0 : x = r 0
  · subst h0; simp [h01, h0w]
  · by_cases h1 : x = r 1
    · subst h1; simp [h01.symm, h1w]
    · by_cases h2 : x = w <;> simp [h0, h1, h2, h0w.symm, h1w.symm]

theorem fp_sum (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (X : Finset V) :
    ∑ x ∈ X, divergence G (flipAt (fOf F U) (ed 0)) x =
      (if r 1 ∈ X then 2 else 0) + if w ∈ X then -2 else 0 := by
  have h1w := S.frame.ne 1
  have : ∀ x, divergence G (flipAt (fOf F U) (ed 0)) x =
      (if x = r 1 then 2 else 0) + if x = w then -2 else 0 := by
    intro x
    rw [S.fp_div]
    by_cases h1 : x = r 1
    · subst h1; simp [h1w]
    · simp [h1]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem fp_strong (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (hStr : StrongStatement.{u, v})
    (hG : IsSnark G) : IsStrong G (orientationOf (flipAt (fOf F U) (ed 0))) := by
  refine (hStr V E G _).2.2 hG S.fp_ne fun X ↦ ?_
  rw [S.fp_sum]
  split_ifs <;> norm_num

theorem fp_unit (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (hStr : StrongStatement.{u, v})
    (hU : UnitStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5) {e : E}
    (h1 : |flipAt (fOf F U) (ed 0) e| = 1)
    (hp : PassesLocal G (orientationOf (flipAt (fOf F U) (ed 0))) e) :
    IsDeletable G (orientationOf (flipAt (fOf F U) (ed 0))) e := by
  refine hU V E G 5 hG (by omega) h5 _ S.fp_ne (S.fp_strong hStr hG) e hp fun X _ _ ↦ ?_
  rw [h1, S.fp_sum]
  split_ifs <;> norm_num

/-- The value of `f'` on the rim. -/
theorem fp_ed (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {i : ℕ} (hi : i < n) (h0 : i ≠ 0)
    (x : V) : valueAt G (flipAt (fOf F U) (ed 0)) (ed i) x = valueAt G (fOf F U) (ed i) x :=
  value_flip_ne _ (fun h ↦ h0 (S.frame.ed_inj hi (by omega) h)) x

/-- The edges of the rim that are deletable in `f'`. -/
theorem fp_del_rim (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q')
    (hStr : StrongStatement.{u, v}) (hU : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v})
    (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5) {i : ℕ} (hi : i < n)
    (h : Even i ∨ (i ≠ 1 ∧ σ (r i) = true)) :
    IsDeletable G (orientationOf (flipAt (fOf F U) (ed 0))) (ed i) := by
  have F' := S.frame
  have h3 := F'.three
  have hs := F'.simple
  by_cases h0 : i = 0
  · subst h0
    have hv : valueAt G (flipAt (fOf F U) (ed 0)) (ed 0) (r 0) = -1 := by
      rw [value_flip_self, S.f_even hi Even.zero]
    have h1 : |flipAt (fOf F U) (ed 0) (ed 0)| = 1 := by
      rw [abs_value (joins_left (F'.edJoin 0)) hv]; norm_num
    refine S.fp_unit hStr hU hG h5 h1 ⟨⟨ou (r 1), S.ou_ne_ed (F'.ne 1) 0, ?_⟩, ?_⟩
    · have ht : tail G (orientationOf (flipAt (fOf F U) (ed 0))) (ed 0) = r 1 := by
        rw [tail_iff hs (S.fp_ne _), value_other hs _ (F'.edJoin 0), hv]; norm_num
      rw [ht, tail_iff hs (S.fp_ne _), value_flip_ne _ (S.ou_ne_ed (F'.ne 1) 0),
        S.f_ou (F'.ne 1), signOf_true S.signs.one]
      norm_num
    · refine (hZ V E G _ hG.cubic S.fp_ne (ed 0) h1).2 ?_
      have ht : head G (orientationOf (flipAt (fOf F U) (ed 0))) (ed 0) = r 0 := by
        rw [head_iff hs (S.fp_ne _), hv]; norm_num
      rw [ht, S.fp_div]
      simp only [S.low_ne.1, F'.ne 0, ↓reduceIte]
  · have hi1 : i ≠ 1 := by
      rintro rfl
      rcases h with h | h
      · exact absurd h (by decide)
      · exact h.1 rfl
    have hv : |valueAt G (fOf F U) (ed i) (r i)| = 1 := by
      rcases Nat.even_or_odd i with he | ho
      · rw [S.f_even hi he]; norm_num
      · rcases h with h | h
        · exact absurd ho (Nat.not_odd_iff_even.mpr h)
        · rw [S.f_odd hi ho h.2]; norm_num
    have h1 : |flipAt (fOf F U) (ed 0) (ed i)| = 1 := by
      rw [← value_abs _ (joins_left (F'.edJoin i)), S.fp_ed hi h0, hv]
    refine S.fp_unit hStr hU hG h5 h1 (passes_zero hZ hG.cubic S.fp_ne h1 fun x hx ↦ ?_)
    have hx1 : x ≠ r 1 := by
      rcases joins_ends (F'.edJoin i) hx with rfl | rfl
      · exact F'.ne_lt hi (by omega) hi1
      · intro h2
        rcases Nat.lt_or_ge (i + 1) n with h4 | h4
        · exact h0 (by have := F'.inj_lt h4 (by omega) h2; omega)
        · rw [show i + 1 = 0 + n by omega, F'.per] at h2
          exact S.low_ne.1 h2
    have hxw : x ≠ w := fun h2 ↦ F'.ed_not_w i (h2 ▸ hx)
    rw [S.fp_div]
    simp only [hx1, hxw, ↓reduceIte]

theorem ou_spoke_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {x y : V}
    (hx : IsAnchor G w x) (hy : IsAnchor G w y) (hxy : x ≠ y) : ou x ≠ ou y := by
  intro h
  have h1 := S.frame.spoke hx (S.frame.anchor_ne hx)
  rw [h] at h1
  exact hxy (joins_other h1 (S.frame.spoke hy (S.frame.anchor_ne hy)))

theorem anchors_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') :
    r i₁ ≠ r i₂ ∧ r i₁ ≠ a₃ ∧ r i₂ ≠ a₃ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := S.frame.inj_lt S.signs.lt₁ S.signs.lt₂ h
    exact Nat.not_odd_iff_even.mpr S.signs.even₂ (this ▸ S.signs.odd₁)
  · have := S.signs.pos₁; rw [h, S.signs.neg₃] at this; cases this
  · have := S.signs.pos₂; rw [h, S.signs.neg₃] at this; cases this

/-- The spoke at `a₂` is deletable in `f'`. -/
theorem fp_del_spoke (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q')
    (hStr : StrongStatement.{u, v}) (hU : UnitStatement.{u, v})
    (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5) :
    IsDeletable G (orientationOf (flipAt (fOf F U) (ed 0))) (ou (r i₂)) := by
  have F' := S.frame
  have hs := F'.simple
  have hv : ∀ x, x ≠ w → valueAt G (flipAt (fOf F U) (ed 0)) (ou x) x = 2 * signOf σ x := by
    intro x hx
    rw [value_flip_ne _ (S.ou_ne_ed hx 0), S.f_ou hx]
  have h2 := hv _ (F'.ne i₂)
  have h1 := hv _ (F'.ne i₁)
  rw [signOf_true S.signs.pos₂] at h2
  rw [signOf_true S.signs.pos₁] at h1
  have hw : ∀ i, IsAnchor G w (r i) → valueAt G (flipAt (fOf F U) (ed 0)) (ou (r i)) (r i) = 2 * 1 →
      valueAt G (flipAt (fOf F U) (ed 0)) (ou (r i)) w = -2 := by
    intro i ha h
    rw [value_other hs _ (G.joins_comm.mp (F'.spoke ha (F'.ne i))), h]; norm_num
  have hi0 : i₂ ≠ 0 := by rintro h; exact S.na0 (h ▸ S.signs.anchor₂)
  have hp : PassesLocal G (orientationOf (flipAt (fOf F U) (ed 0))) (ou (r i₂)) := by
    refine passes hs S.fp_ne (e₁ := ed i₂) (e₂ := ou (r i₁)) (a := r i₂) (b := w)
      (by rw [h2]; norm_num) (by rw [hw _ S.signs.anchor₂ h2]; norm_num)
      (S.ou_ne_ed (F'.ne i₂) i₂).symm ?_
      (S.ou_spoke_ne S.signs.anchor₁ S.signs.anchor₂ S.anchors_ne.1)
      (by rw [hw _ S.signs.anchor₁ h1]; norm_num)
    rw [S.fp_ed S.signs.lt₂ hi0, S.f_even S.signs.lt₂ S.signs.even₂]
    norm_num
  refine hU V E G 5 hG (by omega) h5 _ S.fp_ne (S.fp_strong hStr hG) _ hp fun X _ hX ↦ ?_
  have hh : head G (orientationOf (flipAt (fOf F U) (ed 0))) (ou (r i₂)) = w := by
    rw [head_iff hs (S.fp_ne _), hw _ S.signs.anchor₂ h2]; norm_num
  rw [hh] at hX
  rw [abs_value (F'.ouAt _ (F'.ne i₂)) h2, S.fp_sum]
  simp only [hX, ↓reduceIte]
  split_ifs <;> norm_num

end Setup

end Repair
end FrankNonStrong
end GraphPuzzles
