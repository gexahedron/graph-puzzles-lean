module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S7Statements

@[expose] public section

/-!
# The display of length three and the reduction to (H3)

Lemma 7.2 and Lemma 7.6 of *Graph Puzzles V.8*.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Fin

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ## Length three -/

/-- The currents of the second row: `1, 3, 2, 4`, with the increments `2, -1, 2`. -/
def baseY : ℕ → ZMod 5
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | _ => 4

/-- The currents of the first row with the first current `x₀` and the increments `e₀, e₁, e₂`. -/
def baseX (x₀ e₀ e₁ e₂ : ZMod 5) : ℕ → ZMod 5
  | 0 => x₀
  | 1 => x₀ + e₀
  | 2 => x₀ + e₀ + e₁
  | _ => x₀ + e₀ + e₁ + e₂

theorem exists_start : ∀ e₀ e₁ : ZMod 5, ∃ x₀ : ZMod 5, x₀ ≠ 0 ∧ x₀ + e₀ ≠ 0 ∧ x₀ + e₀ + e₁ ≠ 0 := by
  decide

/-- If every edge of `C_B` is a break, every index is a break. -/
theorem isBreakAt_of_breaks_eq (h : T.breaks = T.len) {k : ℕ} (hk : k < T.len) :
    T.IsBreakAt k := by
  classical
  unfold Strip.breaks at h
  have h' := (Finset.card_filter_eq_iff (s := Finset.range T.len)
    (p := fun k ↦ T.IsBreakAt k)).mp (by rw [Finset.card_range]; convert h)
  exact h' k (Finset.mem_range.mpr hk)

/-- **Lemma 7.2.** -/
theorem baseStatement : BaseStatement := by
  intro ι _ T hlen hbr
  obtain ⟨a, b, c, hα⟩ := List.length_eq_three.mp (show T.α.length = 3 from hlen)
  obtain ⟨p, q, r, hβ⟩ := List.length_eq_three.mp (T.perm.length_eq.symm.trans hlen)
  have hnα := T.nodup
  have hnβ := T.perm.nodup_iff.mp T.nodup
  have hall : ∀ k < 3, T.IsBreakAt k := fun k hk ↦
    isBreakAt_of_breaks_eq (hbr.trans hlen.symm) (hlen.symm ▸ hk)
  have h0 : T.ρ p ≠ T.ρ q := by simpa [Strip.IsBreakAt, hlen, hβ] using hall 0 (by decide)
  have h1 : T.ρ q ≠ T.ρ r := by simpa [Strip.IsBreakAt, hlen, hβ] using hall 1 (by decide)
  rw [hα] at hnα
  rw [hβ] at hnβ
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnα hnβ
  obtain ⟨⟨hab, hac⟩, hbc⟩ := hnα
  obtain ⟨⟨hpq, hpr⟩, hqr⟩ := hnβ
  have rp : T.rkB p = 0 := by simp [Strip.rkB, hβ]
  have rq : T.rkB q = 1 := by simp [Strip.rkB, hβ, hpq]
  have rr : T.rkB r = 2 := by simp [Strip.rkB, hβ, hpr, hqr]
  have ra : T.rkA a = 0 := by simp [Strip.rkA, hα]
  have rb : T.rkA b = 1 := by simp [Strip.rkA, hα, hab]
  have rc : T.rkA c = 2 := by simp [Strip.rkA, hα, hac, hbc]
  -- the increments of the first row
  let e : ι → ZMod 5 := fun i ↦ sg (T.ρ i) * (baseY (T.rkB i + 1) - baseY (T.rkB i))
  have hsumβ : e p + e q + e r = 0 := by
    simp only [e, rp, rq, rr, baseY]
    revert h0 h1
    generalize T.ρ p = u
    generalize T.ρ q = v
    generalize T.ρ r = w
    revert u v w
    decide
  have hsum : e a + e b + e c = 0 := by
    have h := (T.perm.map e).sum_eq
    rw [hα, hβ] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ← add_assoc] at h
    exact h.trans hsumβ
  have hmem : ∀ i ∈ T.α, i = p ∨ i = q ∨ i = r := by
    intro i hi
    have := T.perm.mem_iff.mp hi
    simpa [hβ] using this
  have hne : ∀ i ∈ T.α, e i ≠ 0 := by
    intro i hi
    have key : ∀ u : ℤˣ, sg u * (3 - 1) ≠ 0 ∧ sg u * (2 - 3) ≠ 0 ∧ sg u * (4 - 2) ≠ 0 := by
      decide
    rcases hmem i hi with rfl | rfl | rfl
    · simpa only [e, rp, baseY] using (key _).1
    · simpa only [e, rq, baseY] using (key _).2.1
    · simpa only [e, rr, baseY] using (key _).2.2
  obtain ⟨x₀, hx0, hx1, hx2⟩ := exists_start (e a) (e b)
  have hx3 : x₀ + e a + e b + e c = x₀ := by
    rw [add_assoc x₀, add_assoc x₀, hsum, add_zero]
  have hinc : ∀ i ∈ T.α, baseX x₀ (e a) (e b) (e c) (T.rkA i + 1)
      - baseX x₀ (e a) (e b) (e c) (T.rkA i) = e i := by
    intro i hi
    rw [hα] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp only [ra, baseX, add_sub_cancel_left]
    · simp only [rb, baseX, add_sub_cancel_left]
    · simp only [rc, baseX, add_sub_cancel_left]
  refine ⟨baseX x₀ (e a) (e b) (e c), baseY, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    rw [hlen] at hj
    match j, hj with
    | 0, _ => exact hx0
    | 1, _ => exact hx1
    | 2, _ => exact hx2
    | 3, _ => exact fun h ↦ hx0 (hx3.symm.trans h)
  · intro k hk
    rw [hlen] at hk
    match k, hk with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
  · intro i hi
    rw [hinc i hi]
    have key : ∀ (u : ℤˣ) (d : ZMod 5), d = sg u * (sg u * d) := by decide
    exact key _ _
  · intro i hi h
    exact hne i hi (by rw [← hinc i hi, h, sub_self])
  · rw [hlen]
    have key : ∀ z : ZMod 5, z = sg 1 * z := by decide
    exact hx3.symm.trans (key _)
  · rw [hlen]
    decide

/-! ## The reduction to (H3) -/

/-- Moving both closing edges gives a cut form of the same signed display. -/
theorem sameDisplay_shiftPN (T : Strip ι) (a b : ℕ) : T.SameDisplay (T.shiftPN a b) := by
  unfold Strip.shiftPN
  induction b with
  | zero =>
    induction a with
    | zero => exact .refl
    | succ a ih => rw [Function.iterate_succ_apply']; exact .rotA ih
  | succ b ih => rw [Function.iterate_succ_apply']; exact .rotB ih

/-- A strip of odd length `n' < n`, `n' ≥ 3`, with `D' ≠ 1` satisfies the conclusion of
Proposition 2.6, by (H2). -/
theorem pnAt_of_h2 (hBr : BreaksSymStatement) (h2 : T.H2) {U : Strip ι} (hodd : Odd U.len)
    (h3 : 3 ≤ U.len) (hlt : U.len < T.len) (hne : U.breaks ≠ 1) : U.PNAt := by
  obtain ⟨m, hm⟩ := (hBr ι U (by omega)).2.2.2.2.2
  exact h2 U hodd h3 hlt (by omega)

/-- **Lemma 7.6.** -/
theorem reduceStatement (hBr : BreaksSymStatement) (hSame : S7SameStatement)
    (hStd : S7StandardAStatement) (hOdd : S7ExpandOddStatement)
    (hEven : S7ExpandEvenStatement) : ReduceStatement := by
  intro ι _ T h1 h2 h3
  unfold Strip.H3 at h3
  push Not at h3
  obtain ⟨U', ⟨I, U, hI, ⟨a, b, hU, hB⟩, hprim, hrep⟩, hne⟩ := h3
  have hTU : T.SameDisplay U := hU ▸ sameDisplay_shiftPN T a b
  obtain ⟨-, -, hlen, -, hcl, -⟩ := hSame ι T U hTU
  obtain ⟨-, hc2, hcn⟩ := hI
  obtain ⟨n, hn⟩ := h1.odd
  have hBl : U.IsBlock I := ⟨0, 0, hB⟩
  apply hcl.mp
  rcases hrep with ⟨hcard, r, hr, τ, hτ, rfl⟩ | ⟨hcard, hcls, rfl⟩
  · have hl := hB.len_contract hr τ
    obtain ⟨m, hm⟩ := hcard
    have hR : U.IsReplaceable I := ⟨⟨m, hm⟩, hprim⟩
    rcases pnAt_of_h2 hBr h2 ⟨n - m, by omega⟩ (by omega) (by omega) hne with h | h
    · exact hStd ι U _ I hBl (by omega) (.inl ⟨hR, r, hr, τ, hτ, rfl⟩) h
    · exact hOdd ι U I r τ hB hc2 hR hr hτ h
  · have hl := hB.len_erase
    obtain ⟨m, hm⟩ := hcard
    have hE : U.IsErasable I := ⟨⟨m, hm⟩, hcls, hprim⟩
    rcases pnAt_of_h2 hBr h2 ⟨n - m, by omega⟩ (by omega) (by omega) hne with h | h
    · exact hStd ι U _ I hBl (by omega) (.inr ⟨hE, rfl⟩) h
    · exact hEven ι U I hB hE h

end S7Fin
end SignedPermutationSnarks
end GraphPuzzles
