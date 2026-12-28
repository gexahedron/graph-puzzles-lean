module

public import GraphPuzzles.BergeFulkersonPermutation.GenCycle

@[expose] public section

/-!
# Two-label trials: from the joins of the starts to success

The circuit `H` of a two-label trial of a frame is one even circuit, read in the order of `hpos`.
The three theorems apply the parity test to it: no mark, four marks which alternate, eight marks
whose word of letters is good.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Gen

open LoopMultigraph RemovableCircuits

variable {n : ℕ}

/-- An active vertex is a vertex of `H`. -/
theorem isH_of_active {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v : Bool × Fin n}
    (h : Active π m v) : IsH π m v := by
  obtain ⟨b, i⟩ := v
  refine ⟨_, h, ?_⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr (by simp [permGraph, spokeAt])

/-- The four starts are distinct. -/
theorem start_inj {F : Frame n} (hF : FrameApi F) {ℓ : ℕ} (h0 : 0 < ℓ) (hl : ℓ < n) :
    Function.Injective (F.start ℓ) := by
  have h : F.lab 0 ≠ F.lab ℓ := by
    rw [Ne, hF.lab_inj, Nat.zero_mod, Nat.mod_eq_of_lt hl]
    omega
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp_all [Frame.start, Frame.uv, Frame.vv, Ne.symm h]

/-- The mark system of a two-label trial on the positions of `H`. -/
theorem setup (hT : TravStatement) (hG : GenRealStatement) (F : Frame n) {ℓ : ℕ}
    (hn : n % 2 = 1) (h3 : 3 ≤ n) (ho : ℓ % 2 = 1) (hl : ℓ < n) :
    ∃ (vert : Fin (F.hlen ℓ) → Bool × Fin n) (S : MarkSystem (Fin (F.hlen ℓ))),
      IsCycle S ∧ (∀ k, F.hpos ℓ (vert k) = k.val) ∧ (∀ v, F.onH ℓ v → ∃ w, vert w = v) ∧
      (∀ k, F.onH ℓ (F.start ℓ k)) ∧
      (∀ w, DJoin F.π (F.mult ℓ) (vert w) (vert (S.partner w))) ∧
      (∀ w w', vert w' ≠ vert w → DJoin F.π (F.mult ℓ) (vert w) (vert w') →
        S.partner w = w') ∧
      (∀ w, S.even w = true ↔
        ¬ ((∃ k, vert w = F.start ℓ k) ↔ ∃ k, vert (S.partner w) = F.start ℓ k)) ∧
      ((S.numMarks = 0 ∨ (S.numMarks = 4 ∧ S.Marked ∧ S.Loopless) ∨
        (S.numMarks = 8 ∧ S.Marked ∧ S.Loopless ∧ S.OddPair)) → Succeeds F.π (F.mult ℓ)) := by
  obtain ⟨hlike, hH, hA, heven, T, hnext, hpos⟩ := hT n F ℓ hn h3 ho hl
  obtain ⟨S, hS, hj, hu, he, hs⟩ := hG n F.π (F.mult ℓ) h3 hlike (Fin (F.hlen ℓ)) T
  refine ⟨T.vert, S, fun k ↦ by rw [hS, hnext], hpos, fun v hv ↦ T.vert_surj v ((hH v).2 hv),
    fun k ↦ (hH _).1 (isH_of_active ((hA _).2 ⟨k, rfl⟩)), hj,
    fun w w' hne h ↦ (hu w w' (fun e ↦ hne (by rw [e])) h).symm, fun w ↦ ?_, hs ?_⟩
  · rw [he, hA, hA]
  · refine ⟨fun w ↦ decide (w.val % 2 = 0), fun w ↦ ?_⟩
    have hw := w.isLt
    have hv := hnext w
    have : (T.next w).val % 2 ≠ w.val % 2 := by
      rcases Nat.lt_or_ge (w.val + 1) (F.hlen ℓ) with h | h
      · rw [Nat.mod_eq_of_lt h] at hv
        omega
      · rw [show w.val + 1 = F.hlen ℓ by omega, Nat.mod_self] at hv
        omega
    intro h
    rw [decide_eq_decide] at h
    omega

theorem odd_of {ℓ : ℕ} (h : ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) : ℓ % 2 = 1 := by omega

theorem genZeroStatement (hT : TravStatement) (hG : GenRealStatement) (hF : FrameStatement) :
    GenZeroStatement := by
  intro n F ℓ hn hℓ hl hk
  have ho := odd_of hℓ
  have h3 : 3 ≤ n := by omega
  have hinj := start_inj (hF n F hn h3) (by omega) hl
  obtain ⟨vert, S, -, -, hsurj, hst, -, hu, he, hs⟩ := setup hT hG F hn h3 ho hl
  have key : ∀ w, (∃ k, vert w = F.start ℓ k) → ∃ k, vert (S.partner w) = F.start ℓ k := by
    rintro w ⟨k, hw⟩
    obtain ⟨k', hne, hj⟩ := hk k
    obtain ⟨w', hw'⟩ := hsurj _ (hst k')
    refine ⟨k', ?_⟩
    rw [hu w w' (by rw [hw, hw']; exact fun h ↦ hne (hinj h)) (by rwa [hw, hw']), hw']
  refine hs (Or.inl ?_)
  refine numMarks_eq (M := Fin.elim0) (fun a ↦ a.elim0) fun w ↦ ?_
  rw [he]
  refine ⟨fun h ↦ (h ⟨key w, fun h' ↦ ?_⟩).elim, fun ⟨j, _⟩ ↦ j.elim0⟩
  have := key _ h'
  rwa [S.partner_partner] at this

theorem genTwoStatement (hT : TravStatement) (hG : GenRealStatement) (hF : FrameStatement) :
    GenTwoStatement := by
  intro n F ℓ hn hℓ hl a b c d habcd hcd ma mb hma hmb hHa hHb hna hnb hint
  have ho := odd_of hℓ
  have h3 : 3 ≤ n := by omega
  have hinj := start_inj (hF n F hn h3) (by omega) hl
  obtain ⟨vert, S, hS, hpos, hsurj, hst, -, hu, he, hs⟩ := setup hT hG F hn h3 ho hl
  obtain ⟨A, hA⟩ := hsurj _ (hst a)
  obtain ⟨B, hB⟩ := hsurj _ (hst b)
  obtain ⟨C, hC⟩ := hsurj _ (hst c)
  obtain ⟨D, hD⟩ := hsurj _ (hst d)
  obtain ⟨A', hA'⟩ := hsurj _ hHa
  obtain ⟨B', hB'⟩ := hsurj _ hHb
  have hvi : Function.Injective vert := fun x y h ↦ Fin.ext (by rw [← hpos, ← hpos, h])
  have hab : a ≠ b := fun h ↦ absurd (@habcd 0 1 h) (by decide)
  have hcd' : c ≠ d := fun h ↦ absurd (@habcd 2 3 h) (by decide)
  have hall : ∀ k, k = a ∨ k = b ∨ k = c ∨ k = d := by
    intro k
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective habcd k
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr (Or.inl hj.symm)
    · exact Or.inr (Or.inr (Or.inl hj.symm))
    · exact Or.inr (Or.inr (Or.inr hj.symm))
  have pA : S.partner A = A' := hu _ _ (by rw [hA, hA']; exact hna a) (by rwa [hA, hA'])
  have pB : S.partner B = B' := hu _ _ (by rw [hB, hB']; exact hnb b) (by rwa [hB, hB'])
  have pC : S.partner C = D :=
    hu _ _ (by rw [hC, hD]; exact fun h ↦ hcd' (hinj h).symm) (by rwa [hC, hD])
  have pA' : S.partner A' = A := by rw [← pA, S.partner_partner]
  have pB' : S.partner B' = B := by rw [← pB, S.partner_partner]
  have pD : S.partner D = C := by rw [← pC, S.partner_partner]
  have nA' : ¬ ∃ k, vert A' = F.start ℓ k := fun ⟨k, h⟩ ↦ hna k (by rw [← h, hA'])
  have nB' : ¬ ∃ k, vert B' = F.start ℓ k := fun ⟨k, h⟩ ↦ hnb k (by rw [← h, hB'])
  have hAB : A ≠ B := fun h ↦ hab (hinj (by rw [← hA, ← hB, h]))
  have hAB' : A' ≠ B' := fun h ↦ hAB (by rw [← pA', ← pB', h])
  have eA : S.even A = true := (he A).2 (by rw [pA]; exact fun h ↦ nA' (h.1 ⟨a, hA⟩))
  have eB : S.even B = true := (he B).2 (by rw [pB]; exact fun h ↦ nB' (h.1 ⟨b, hB⟩))
  have eA' : S.even A' = true := by rw [← pA, S.even_partner, eA]
  have eB' : S.even B' = true := by rw [← pB, S.even_partner, eB]
  have ev : ∀ w, S.even w = true → w = A ∨ w = B ∨ w = A' ∨ w = B' := by
    have start : ∀ w, S.even w = true → (∃ k, vert w = F.start ℓ k) → w = A ∨ w = B := by
      rintro w hw ⟨k, hk⟩
      rcases hall k with rfl | rfl | rfl | rfl
      · exact Or.inl (hvi (hk.trans hA.symm))
      · exact Or.inr (hvi (hk.trans hB.symm))
      · obtain rfl : w = C := hvi (hk.trans hC.symm)
        exact absurd ⟨fun _ ↦ ⟨d, by rw [pC, hD]⟩, fun _ ↦ ⟨_, hk⟩⟩ ((he _).1 hw)
      · obtain rfl : w = D := hvi (hk.trans hD.symm)
        exact absurd ⟨fun _ ↦ ⟨c, by rw [pD, hC]⟩, fun _ ↦ ⟨_, hk⟩⟩ ((he _).1 hw)
    intro w hw
    by_cases h : ∃ k, vert w = F.start ℓ k
    · rcases start w hw h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have h' : ∃ k, vert (S.partner w) = F.start ℓ k := by
        by_contra h'
        exact (he w).1 hw ⟨fun x ↦ (h x).elim, fun x ↦ (h' x).elim⟩
      rcases start _ (by rw [S.even_partner, hw]) h' with e | e
      · exact Or.inr (Or.inr (Or.inl (by rw [← pA, ← e, S.partner_partner])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← pB, ← e, S.partner_partner])))
  have nAA' : A ≠ A' := fun h ↦ nA' ⟨a, by rw [← h, hA]⟩
  have nBA' : B ≠ A' := fun h ↦ nA' ⟨b, by rw [← h, hB]⟩
  have nAB' : A ≠ B' := fun h ↦ nB' ⟨a, by rw [← h, hA]⟩
  have nBB' : B ≠ B' := fun h ↦ nB' ⟨b, by rw [← h, hB]⟩
  have hint' : Interleave A.val A'.val B.val B'.val := by
    rw [← hA, ← hB, ← hA', ← hB', hpos, hpos, hpos, hpos] at hint
    exact hint
  refine hs (Or.inr (Or.inl ⟨numMarks_eq (M := ![A, B, A', B']) ?_ fun w ↦ ⟨fun h ↦ ?_, ?_⟩,
    marked_of_mark hS eA, ?_⟩))
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hAB hij).elim
      | exact (hAB hij.symm).elim
      | exact (nAA' hij).elim
      | exact (nAA' hij.symm).elim
      | exact (nAB' hij).elim
      | exact (nAB' hij.symm).elim
      | exact (nBA' hij).elim
      | exact (nBA' hij.symm).elim
      | exact (nBB' hij).elim
      | exact (nBB' hij.symm).elim
      | exact (hAB' hij).elim
      | exact (hAB' hij.symm).elim
  · rcases ev w h with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j
    exacts [eA, eB, eA', eB']
  · intro w w' hw h
    obtain ⟨-, hgap⟩ := nextMark_gap hS h
    have gA := hgap A eA
    have gB := hgap B eB
    have gA' := hgap A' eA'
    have gB' := hgap B' eB'
    have v1 := Fin.val_ne_of_ne nAA'
    have v2 := Fin.val_ne_of_ne nBA'
    have v3 := Fin.val_ne_of_ne nAB'
    have v4 := Fin.val_ne_of_ne nBB'
    have v5 := Fin.val_ne_of_ne hAB
    have v6 := Fin.val_ne_of_ne hAB'
    clear hint
    unfold Interleave at hint'
    unfold Btw at gA gB gA' gB'
    rcases ev w hw with rfl | rfl | rfl | rfl
    · rw [pA]
      constructor <;> rintro rfl <;> omega
    · rw [pB]
      constructor <;> rintro rfl <;> omega
    · rw [pA']
      constructor <;> rintro rfl <;> omega
    · rw [pB']
      constructor <;> rintro rfl <;> omega

theorem genFourStatement (hT : TravStatement) (hG : GenRealStatement) : GenFourStatement := by
  intro n F ℓ hn hℓ hl mk hj hH hne o hord hg
  have ho := odd_of hℓ
  have h3 : 3 ≤ n := by omega
  obtain ⟨vert, S, hS, hpos, hsurj, hst, -, hu, he, hs⟩ := setup hT hG F hn h3 ho hl
  have hvi : Function.Injective vert := fun x y h ↦ Fin.ext (by rw [← hpos, ← hpos, h])
  have m1 : ∀ k : Fin 4, F.marks8 ℓ mk (Fin.castLE (by decide) k) = F.start ℓ k := by
    intro k
    simp [Frame.marks8]
  have m2 : ∀ k : Fin 4, F.marks8 ℓ mk (Fin.castLE (by decide) k + 4) = mk k := by
    intro k
    fin_cases k <;> rfl
  have split : ∀ j : Fin 8, ∃ k : Fin 4,
      j = Fin.castLE (by decide) k ∨ j = Fin.castLE (by decide) k + 4 := by decide
  have h8 : ∀ j, ∃ w, vert w = F.marks8 ℓ mk j := by
    intro j
    obtain ⟨k, rfl | rfl⟩ := split j
    · rw [m1]
      exact hsurj _ (hst k)
    · rw [m2]
      exact hsurj _ (hH k)
  choose M hM using h8
  have hp1 : ∀ k : Fin 4, S.partner (M (Fin.castLE (by decide) k)) =
      M (Fin.castLE (by decide) k + 4) := by
    intro k
    refine hu _ _ ?_ ?_
    · rw [hM, hM, m1, m2]
      exact hne k k
    · rw [hM, hM, m1, m2]
      exact hj k
  have h44 : ∀ j : Fin 8, j + 4 + 4 = j := by decide
  have hp : ∀ j, S.partner (M j) = M (j + 4) := by
    intro j
    obtain ⟨k, rfl | rfl⟩ := split j
    · exact hp1 k
    · rw [← hp1, S.partner_partner, h44]
  have hsM : ∀ k : Fin 4, vert (M (Fin.castLE (by decide) k)) = F.start ℓ k := fun k ↦ by
    rw [hM, m1]
  have hnM : ∀ k : Fin 4, ¬ ∃ k', vert (M (Fin.castLE (by decide) k + 4)) = F.start ℓ k' :=
    fun k ⟨k', h⟩ ↦ hne k k' (by rw [← h, hM, m2])
  have hev1 : ∀ k : Fin 4, S.even (M (Fin.castLE (by decide) k)) = true := fun k ↦
    (he _).2 fun h ↦ hnM k (by rw [← hp1]; exact h.1 ⟨k, hsM k⟩)
  have hev : ∀ w, S.even w = true ↔ ∃ j, M j = w := by
    intro w
    constructor
    · intro hw
      by_cases h : ∃ k, vert w = F.start ℓ k
      · obtain ⟨k, hk⟩ := h
        exact ⟨_, hvi ((hsM k).trans hk.symm)⟩
      · have h' : ∃ k, vert (S.partner w) = F.start ℓ k := by
          by_contra h'
          exact (he w).1 hw ⟨fun x ↦ (h x).elim, fun x ↦ (h' x).elim⟩
        obtain ⟨k, hk⟩ := h'
        have e : M (Fin.castLE (by decide) k) = S.partner w := hvi ((hsM k).trans hk.symm)
        exact ⟨_, by rw [← hp1, e, S.partner_partner]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, rfl | rfl⟩ := split j
      · exact hev1 k
      · rw [← hp1, S.even_partner, hev1]
  refine hs (Or.inr (Or.inr (eight hS hev hp (o := o) ?_ hg)))
  rw [Fin.strictMono_iff_lt_succ]
  intro k
  have := hord k
  rwa [← hM, ← hM, hpos, hpos] at this

end Gen
end BergeFulkersonPermutation
end GraphPuzzles
