module

public import GraphPuzzles.FrankNonStrong.RepairSigns

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: the setting in terms of ranks

`Setup` contains the data of the proof of Lemma 5.16 before the assignments `f'` and `g'` are
defined: the signs, the assignments `F` and `U` of the contact test with their values at the
vertices of the rim, the divergences (1), and the ranks of `p^*` and `q^*`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The data of the proof of Lemma 5.16. -/
structure Setup (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (n : ℕ) (ed : ℕ → E)
    (ou : V → E) (F U : E → ℤ) (σ : V → Bool) (i₁ i₂ : ℕ) (a₃ p' q' : V) : Prop where
  frame : Frame G w C r n ed ou
  signs : Signs G w C r n σ i₁ i₂ a₃
  along : ∀ i, valueAt G F (ed i) (r i) = 1
  F0 : ∀ e, e ∉ C → F e = 0
  Ueven : ∀ i < n, Even i → U (ed i) = 0
  Uodd : ∀ i < n, Odd i → valueAt G U (ed i) (r i) = -signOf σ (r i)
  Uou : ∀ x, x ≠ w → valueAt G U (ou x) x = signOf σ x
  na0 : ¬ IsAnchor G w (r 0)
  na1 : ¬ IsAnchor G w (r 1)
  na2 : ¬ IsAnchor G w (r 2)
  mateP : IsMate G w C (r 1) p'
  mateQ : IsMate G w C (r 2) q'
  rankP : ∃ e < n, Even e ∧ 2 < e ∧ r e = p'
  rankQ : ∃ e < n, Odd e ∧ 2 < e ∧ r e = q'
  f0 : ∀ e, fOf F U e ≠ 0
  g0 : ∀ e, flipAt (gOf F U) (ou (r i₁)) e ≠ 0
  divf : ∀ x, divergence G (fOf F U) x = if x = r 0 then 2 else if x = w then -2 else 0
  divg : ∀ x, divergence G (flipAt (gOf F U) (ou (r i₁))) x =
    if x = r i₁ then 2 else if x = r 0 ∨ x = w then -1 else 0

/-- The edges of `T_m` are the edges `ed i` with `i` odd. -/
theorem mem_mark {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}
    (F : Frame G w C r n ed ou) {i : ℕ} (hi : i < n) :
    ed i ∈ markMatching G C (Finset.univ.erase w) r ↔ Odd i := by
  classical
  obtain ⟨m, hm⟩ := F.odd
  unfold markMatching
  rw [Finset.mem_filter, card_erase w F.card]
  constructor
  · rintro ⟨-, k, hk, hj⟩
    have h1 := joins_unique F.simple hj (F.edJoin (2 * k + 1))
    exact ⟨k, F.ed_inj hi (by omega) h1⟩
  · rintro ⟨k, rfl⟩
    exact ⟨F.edMem _, k, by omega, F.edJoin _⟩

/-- A mate at an odd distance has a rank of the other parity. -/
theorem rank_mate {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}
    (F : Frame G w C r n ed ou) {i : ℕ} {y : V} (ho : OddType G w C r i)
    (hy : IsMate G w C (r i) y) : ∃ l, 2 * l + 1 < n ∧ y = r (i + (2 * l + 1)) := by
  obtain ⟨l, hl, hm⟩ := ho
  rw [F.card] at hl
  exact ⟨l, by omega, F.mate_unique hy hm⟩

/-- **Proof of Lemma 5.16, "Signs"**, with the assignments of the contact test. -/
theorem exists_setup (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hEnd : EndTypesStatement.{u, v}) (hCon : ContactAssignStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (h6 : GirthAtLeast G 6) (hP : ¬ HasPair G) {w : V}
    {C : Finset E} {r : ℕ → V} {p' q' : V} (hS : IsRepairSetting G w C r p' q') :
    ∃ n ed ou F U σ i₁ i₂ a₃, Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q' ∧
      IsStrong G (orientationOf (fOf F U)) ∧
      IsStrong G (orientationOf (flipAt (gOf F U) (ou (r i₁)))) := by
  classical
  obtain ⟨n, ed, ou, F⟩ := exists_frame hB hR hG hS.rim hS.reading
  have h3 := F.three
  obtain ⟨no, hno⟩ := F.odd
  have h0 : ¬ IsAnchor G w (r 0) := by
    intro h
    obtain ⟨⟨l, hl0, hl, hm⟩, -⟩ := hEnd V E G hG h5 hP w C r hS.rim hS.reading h
    obtain ⟨l', hl', h⟩ := rank_mate F hS.oddP hm
    rw [F.card] at hl
    have h1 := (F.inj _ _).mp h
    have h2 : 2 * l % n = (2 * l' + 1) % n := Nat.ModEq.add_left_cancel' 1 h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl'] at h2
    omega
  obtain ⟨σ, i₁, i₂, a₃, S⟩ :=
    exists_sign_data hR hGaps hRule hG h5 hP hS.rim hS.reading F h0
  have hcard : (Finset.univ.erase w).card = n := card_erase w F.card
  have ha₃ : a₃ ≠ w := F.anchor_ne S.anchor₃
  have hcontact : IsContact G w C (Finset.univ.erase w) ∅ r σ i₁ i₂ a₃ :=
    { pair := ((hB V E G).2 hG).2.2.2.2.2.2.2 w C hS.rim
      even := ⟨by simp, fun x _ ↦ by simp [degreeIn], fun x h1 h2 ↦ absurd (by simp [h2]) h1⟩
      reading := hS.reading
      sign := by
        intro e he
        rw [Finset.union_empty, Finset.mem_union] at he
        rcases he with he | he
        · simp only [chordSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact S.chord _ _ ⟨he.2.1, he.2.2, e, he.1, .inl ⟨rfl, rfl⟩⟩
        · obtain ⟨i, hi, rfl⟩ := F.edAll e (Finset.mem_of_mem_filter _ he)
          have h1 := S.pair i hi ((mem_mark F hi).mp he)
          rcases F.edJoin i with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;> rw [h2, h4]
          · exact h1
          · exact h1.symm
      mark := S.mark
      lt₁ := by rw [hcard]; exact S.lt₁
      odd₁ := S.odd₁
      anchor₁ := S.anchor₁
      pos₁ := S.pos₁
      lt₂ := by rw [hcard]; exact S.lt₂
      even₂ := S.even₂
      anchor₂ := S.anchor₂
      pos₂ := S.pos₂
      anchor₃ := S.anchor₃
      neg₃ := S.neg₃ }
  obtain ⟨A, U, hA, hf0, hg0, hdf, hdg, hsf, hsg⟩ := hCon V E G hG w C (Finset.univ.erase w) ∅ r σ
    i₁ i₂ a₃ hcontact (ou (r i₁)) (F.spoke S.anchor₁ (F.ne _))
  refine ⟨n, ed, ou, A, U, σ, i₁, i₂, a₃, ⟨F, S, fun i ↦ hA.along i _ (F.edMem i) (F.edJoin i),
    hA.signsF.1, ?_, ?_, fun x hx ↦ hA.outer _ (F.ouNot x hx) x hx (F.ouAt x hx), h0,
    hS.notAnchorP, hS.notAnchorQ, hS.mateP, hS.mateQ, ?_, ?_, hf0, hg0, hdf, hdg⟩, hsf, hsg⟩
  · intro i hi he
    refine hA.signsU.1 _ ?_
    have h1 : ed i ∉ markMatching G C (Finset.univ.erase w) r := fun h ↦
      Nat.not_odd_iff_even.mpr he ((mem_mark F hi).mp h)
    simp [F.edMem i, h1]
  · intro i hi ho
    exact hA.inner _ (Finset.mem_union_right _ ((mem_mark F hi).mpr ho)) _ (joins_left (F.edJoin i))
  · obtain ⟨l, hl, h⟩ := rank_mate F hS.oddP hS.mateP
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact F.not_mate_succ 1 (h ▸ hS.mateP)
    exact ⟨1 + (2 * l + 1), by omega, ⟨l + 1, by ring⟩, by omega, h.symm⟩
  · obtain ⟨l, hl, h⟩ := rank_mate F hS.oddQ hS.mateQ
    refine ⟨2 + (2 * l + 1), ?_, ⟨l + 1, by ring⟩, by omega, h.symm⟩
    by_contra hcon
    have h1 : 2 + (2 * l + 1) = 0 + n := by omega
    rw [h1, F.per] at h
    have h2 := mate_symm (h ▸ hS.mateQ)
    exact F.no_mate hB hG h6 (i := 0) (d := 2) (by omega) (by omega) (by simpa using h2)

end Repair
end FrankNonStrong
end GraphPuzzles
