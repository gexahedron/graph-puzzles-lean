module

public import GraphPuzzles.NineHalves.S4RotMain
public import GraphPuzzles.NineHalves.S4PeBMain
public import GraphPuzzles.NineHalves.S4ParMain

@[expose] public section

/-!
# v1 Lemma 4.6 (`ac:seven`): the labels `k` and `x`, parities, the case of even `x`

In the normalized situation `Frame.SevenConfig` put `k = F.succ true 2` and `x = F.succ true 1`.

* `acSevenParityStatement`: `k, x ≥ 4`, `k ≠ x`, `d_B(3, 1)` is even, `d_B(0, 1)` is odd, `k` is even;
* `acSevenEvenStatement`: `x` is odd, by the two-root test with the root `x` on `A` and the root `0`
  on `B`. The root path is `x, 1, 0`: this is `rootClosed_compl`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Evn

open S4Rot

variable {n : ℕ} [NeZero n] {F : Frame n}

/-- In a numbered frame `F.succ false u = v` if `v` is the number after `u`. -/
theorem succ_false_eq (h : F.IsNumbered) (h1 : 1 < n) {u v : Fin n} (huv : v.val = u.val + 1) :
    F.succ false u = v := by
  rw [h u]
  have h2 := val_add_one h1 u
  have h3 := v.isLt
  exact Fin.ext (by omega)

/-- The parts "The labels `k` and `x`" and "Parities" of the proof of v1 Lemma 4.6. -/
theorem acSevenParityStatement : AcSevenParityStatement := by
  intro n _ F hF
  have hn := hF.counter.odd
  have h7 := hF.counter.seven
  have v0 : (0 : Fin n).val = 0 := rfl
  have v1 : (1 : Fin n).val = 1 := val_one (by omega)
  have v2 : (2 : Fin n).val = 2 := val_two (by omega)
  have v3 : (3 : Fin n).val = 3 := val_three (by omega)
  have s01 : F.succ false 0 = 1 := succ_false_eq hF.num (by omega) (by omega)
  have s12 : F.succ false 1 = 2 := succ_false_eq hF.num (by omega) (by omega)
  have s23 : F.succ false 2 = 3 := succ_false_eq hF.num (by omega) (by omega)
  have hadj := (S2Bas.preBasicStatement n F hF.counter.cyc).2.2.1
  have hinj : ∀ {u v : Fin n}, F.succ true u = F.succ true v → u.val = v.val :=
    fun h ↦ congrArg Fin.val (S2Dist.succ_injective F true h)
  have hne : ∀ {u v : Fin n}, u ≠ v → u.val ≠ v.val := fun h h' ↦ h (Fin.ext h')
  -- the label `k`
  have k0 := hne fun h : F.succ true 2 = 0 ↦ by
    have := hinj (h.trans hF.three.symm); omega
  have k1 := hne fun h : F.succ true 2 = 1 ↦ hadj 1 2 ⟨.inl s12, .inr h⟩
  have k2 := hne (S2Dist.succ_ne F true (by omega) 2)
  have k3 := hne fun h : F.succ true 2 = 3 ↦ hadj 2 3 ⟨.inl s23, .inl h⟩
  -- the label `x`
  have x0 := hne fun h : F.succ true 1 = 0 ↦ by
    have := hinj (h.trans hF.three.symm); omega
  have x1 := hne (S2Dist.succ_ne F true (by omega) 1)
  have x2 := hne fun h : F.succ true 1 = 2 ↦ by
    have := hinj (h.trans hF.zero.symm); omega
  have x3 := hne hF.one
  have hk4 : 4 ≤ (F.succ true 2).val := by omega
  -- the pentagon lemma at the label `0`
  obtain ⟨h01, -, hina⟩ := S4PeB.acPentagonStatement n F hF.counter 0 (by rw [s01, s12, hF.zero])
  rw [s01] at h01 hina
  rw [s12] at hina
  -- the parity rule at the label `2`
  have hpar := ((S4Par.acParity_unconditional n F hF.counter.cyc hn 2).1 hina).1
  have hp : F.pred true 2 = 0 := by rw [← hF.zero, S2Dist.pred_succ]
  rw [hp] at hpar
  have d1 := numbered_dist_cases hF.num 2 (F.succ true 2)
  have d2 := numbered_dist_cases hF.num 0 2
  -- the distance from `3` to `1`
  have d30 : F.dist true 3 0 = 1 := by
    rw [← hF.three]; exact S2Dist.dist_self_succ F true (by omega) 3
  have d31 := S2Dist.dist_add_cases F true 3 0 1
  have dlt := S2Dist.dist_lt F true 0 1
  refine ⟨hk4, by omega, fun h ↦ ?_, ?_, h01, ?_⟩
  · have := hinj h; omega
  · rw [Nat.even_iff]
    rw [Nat.odd_iff] at h01 hn
    omega
  · rw [Nat.even_iff]
    omega

/-- For even `x` no edge of `Q_A(x) ∪ Q_B(0)` leaves the complement of `{x, 1, 0}`. -/
theorem rootClosed_compl (hn : Odd n) (h1n : 1 < n) (hnum : F.IsNumbered) {x : Fin n}
    (hx : F.succ true 1 = x) (hx2 : 2 ≤ x.val) (hxe : Even x.val)
    (h01 : Odd (F.dist true 0 1)) : F.RootClosed x 0 ({x, 1, 0} : Finset (Fin n))ᶜ := by
  have v0 : (0 : Fin n).val = 0 := rfl
  have v1 : (1 : Fin n).val = 1 := val_one h1n
  have hmem : ∀ u : Fin n, u ∈ ({x, 1, 0} : Finset (Fin n))ᶜ ↔
      u.val ≠ x.val ∧ u.val ≠ 1 ∧ u.val ≠ 0 := fun u ↦ by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v1,
      not_or]
  rw [Nat.odd_iff] at hn h01
  rw [Nat.even_iff] at hxe
  refine (S3Root.forall_rootEdges F).2 ⟨fun u h ↦ ?_, fun u h ↦ ?_⟩
  · rw [S3Root.mk_mem_rootMatching, Nat.odd_iff] at h
    dsimp only
    rw [hnum u, hmem, hmem]
    have h1 := numbered_dist_cases hnum x u
    have h2 := val_add_one h1n u
    have h3 := u.isLt
    have h4 := x.isLt
    omega
  · rw [S3Root.mk_mem_rootMatching, Nat.odd_iff] at h
    dsimp only
    -- the distances from `0` on `B` determine the labels
    have hd : ∀ v : Fin n, v ∈ ({x, 1, 0} : Finset (Fin n))ᶜ ↔
        F.dist true 0 v ≠ F.dist true 0 x ∧ F.dist true 0 v ≠ F.dist true 0 1 ∧
          F.dist true 0 v ≠ 0 := fun v ↦ by
      have h0 : F.dist true 0 v ≠ 0 ↔ v ≠ 0 :=
        not_congr ((S2Dist.dist_eq_zero F true 0 v).trans eq_comm)
      rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        (S2Dist.dist_injective F true 0).ne_iff, (S2Dist.dist_injective F true 0).ne_iff, h0,
        not_or, not_or]
    have hdx : F.dist true 0 x = F.dist true 0 1 + 1 := by
      rw [← hx]
      refine S2Dist.dist_succ F true fun h' ↦ ?_
      rw [← hx, h'] at hx2
      omega
    have hu : F.succ true u ≠ 0 := fun h1 ↦ by
      have h2 := S2Dist.fwd_pred F true 0
      rw [← (S2Dist.succ_eq_iff F true).1 h1] at h2
      have h3 := S2Dist.dist_fwd F true 0 (i := n - 1) (by omega)
      rw [h2] at h3
      omega
    rw [hd, hd, S2Dist.dist_succ F true hu]
    omega

/-- The part "The case of even `x`" of the proof of v1 Lemma 4.6. -/
theorem acSevenEvenStatement (hTwo : SgTworootStatement) : AcSevenEvenStatement := by
  intro n _ F hF hxe
  have hn := hF.counter.odd
  have h7 := hF.counter.seven
  obtain ⟨-, hx4, -, -, h01, -⟩ := acSevenParityStatement n F hF
  obtain ⟨x, hx⟩ : ∃ x, F.succ true 1 = x := ⟨_, rfl⟩
  rw [hx] at hxe hx4
  have hxn := x.isLt
  have v0 : (0 : Fin n).val = 0 := rfl
  have v1 : (1 : Fin n).val = 1 := val_one (by omega)
  have v2 : (2 : Fin n).val = 2 := val_two (by omega)
  have v3 : (3 : Fin n).val = 3 := val_three (by omega)
  let v : Fin n := ⟨x.val - 1, by omega⟩
  have hv : v.val = x.val - 1 := rfl
  have hvS : v ∈ ({x, 1, 0} : Finset (Fin n))ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  obtain ⟨σ, hσ, hσv⟩ := S3Uni.sgUnionSignStatement n F hF.counter.cyc hn x 0 _
    (rootClosed_compl hn (by omega) hF.num hx (by omega) hxe h01) (by simp) (by simp) v hvS
  -- the label before `x` on `A` is negative
  have hvx : F.succ false v = x := succ_false_eq hF.num (by omega) (by omega)
  -- the labels `2` and `3` form a pair of `Q_A(x)`
  have h23 : F.succ false 2 = 3 := succ_false_eq hF.num (by omega) (by omega)
  have hmem : (false, (2 : Fin n)) ∈ F.rootEdges x 0 := by
    rw [S3Root.false_mem_rootEdges, S3Root.mk_mem_rootMatching]
    have h1 := numbered_dist_cases hF.num x 2
    rw [Nat.even_iff] at hxe
    rw [Nat.odd_iff] at hn ⊢
    omega
  have halt := hσ.alt _ hmem
  dsimp only at halt
  rw [h23] at halt
  have hB : ∃ y', F.Adj true 0 y' ∧ σ y' = -1 := by
    rcases hσ.sign 2 with h | h
    · exact ⟨3, .inr hF.three, by omega⟩
    · exact ⟨2, .inl hF.zero, h⟩
  obtain ⟨h4, h5⟩ := hTwo n F hF.counter.cyc hn h7 x 0 σ hσ ⟨v, .inr hvx, hσv⟩ hB
  exact (S2Bas.preCounterStatement n F hF.counter _ h4) h5

end S4Evn
end NineHalves
end GraphPuzzles
