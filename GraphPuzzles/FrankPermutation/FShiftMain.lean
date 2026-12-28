module

public import GraphPuzzles.FrankPermutation.FShiftBasic

@[expose] public section

/-!
# Three added spokes, and the root `A⁻¹Br`

Lemma 5.2 (`fr:shift`) and Lemma 5.3 (`fr:last`) of *Graph Puzzles IV.9*. The first uses Lemma 3.4
in the form `FShift.pair_of_ranks`. For the second, the eight vertices of the circuit of `P ∪ S`
in the paper are described by their ranks; only their closedness under `P ∪ S` is used.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FShift

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation

variable {n : ℕ}

theorem sh_pred_succ (r : Fin n) (h : 1 ≤ n) : sh (sh r (n - 1)) 1 = r := by
  rw [Cover.sh_sh, Nat.sub_add_cancel h]
  apply Fin.ext
  simp [sh, Nat.mod_eq_of_lt r.isLt]

/-- The parities on the first rim, formula (10) (`fr:distances`): `E` is the rank of `d`. -/
def parA (E k : ℕ) : ℕ := if k ≤ E then k + 1 else k

/-- The parities on the second rim: `l` and `m` are the ranks of `v` and `x`. -/
def parB (l m k : ℕ) : ℕ := if k = 0 then 0 else if k ≤ l then k + 1 else if k ≤ m then k else k + 1

theorem parA_step {n E k : ℕ} (hn : n % 2 = 1) (hE : E % 2 = 0) (hk : k < n)
    (h : k % 2 = 1 ∨ ¬ (k = n - 1 ∨ k = E)) :
    (parA E k + parA E (if k + 1 = n then 0 else k + 1)) % 2 = 1 := by
  unfold parA
  by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> split_ifs <;> omega

theorem parB_step {n l m k : ℕ} (hn : n % 2 = 1) (hl : l % 2 = 0) (hm : m % 2 = 0) (h1 : l < m)
    (h2 : m + 1 < n) (hk : k < n) (h : k % 2 = 1 ∨ ¬ (k = 0 ∨ k = l ∨ k = m)) :
    (parB l m k + parB l m (if k + 1 = n then 0 else k + 1)) % 2 = 1 := by
  unfold parB
  by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> split_ifs <;>
    first | contradiction | omega

theorem degA_shift {n E k : ℕ} (hn : n % 2 = 1) (hE : E % 2 = 0) (h2 : 2 ≤ E) (h3 : E + 3 ≤ n)
    (hk : k < n) : rimDeg n (fun k ↦ k = n - 1 ∨ k = E) k +
      (if k = n - 1 ∨ k = E ∨ k = E + 1 then 1 else 0) = 1 := by
  unfold rimDeg
  split_ifs <;> omega

theorem degB_shift {n l m k : ℕ} (hn : n % 2 = 1) (hl : l % 2 = 0) (hm : m % 2 = 0) (h0 : 2 ≤ l)
    (h1 : l + 1 < m) (h2 : m + 3 ≤ n) :
    rimDeg n (fun k ↦ k = 0 ∨ k = l ∨ k = m) k + (if k = l ∨ k = 1 ∨ k = m then 1 else 0) =
      if k = m + 1 ∨ k = l + 1 then 0 else 1 := by
  unfold rimDeg
  split_ifs <;> omega

/-- Lemma 5.2 (`fr:shift`), three added spokes. -/
theorem shiftStatement (hP : ParityStatement) (hR : RangeStatement) : ShiftStatement := by
  intro n π hS hev r hmax hH hsum
  have range := hR n π hS hev
  obtain ⟨hn, h7, -⟩ := hS
  have n1 : 1 < n := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = up π r := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = sh d 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = up π x := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = sh r (n - 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = up π v := ⟨_, rfl⟩
  have vr : sh v 1 = r := by rw [hv, sh_pred_succ r (by omega)]
  rw [← hd] at hH hsum
  rw [← hv] at hsum
  have rr := range r
  have rd := range d
  have rx := range x
  have rv := range v
  have er := hev r
  have ed := hev d
  have ex := hev x
  have ev := hev v
  have mx := hmax x
  have mv := hmax v
  simp only [eD, hD, ← hd, ← hx, ← ht, ← hq, vr] at hH hsum rr rd rx rv er ed ex ev mx mv
  have pd : π d = sh (π r) 1 := by rw [hd, pi_up]
  have pt : π t = sh (π x) 1 := by rw [ht, pi_up]
  have pq : π q = sh (π v) 1 := by rw [hq, pi_up]
  -- the ranks
  have Bd : off (π r) (π d) = 1 := by rw [pd, Cover.off_sh _ n1]
  have Av : off r v = n - 1 := by rw [hv, Cover.off_sh _ (by omega)]
  have Ax : off r x = off r d + 1 := by
    rw [hx, off_step _ _ (by omega)]
    split_ifs <;> omega
  have Bx : off (π r) (π x) + off (π x) (π d) = n + 1 := by
    have h := off_add (π r) (π x) (π d)
    have := off_lt (π r) (π x)
    omega
  have Bt : off (π r) (π t) = off (π r) (π x) + 1 := by
    rw [pt, off_step _ _ (by omega)]
    split_ifs <;> omega
  have Bq : off (π r) (π q) = off (π r) (π v) + 1 := by
    rw [pq, off_step _ _ (by omega)]
    split_ifs <;> omega
  have Aq : off r q + 1 = off v q := by
    have h := off_add r v q
    have := off_lt r q
    omega
  have eqA : ∀ u v : Fin n, u = v ↔ off r u = off r v := fun u v ↦ (off_inj r).symm
  have eqB : ∀ u v : Fin n, u = v ↔ off (π r) (π u) = off (π r) (π v) := fun u v ↦ by
    rw [off_inj, π.injective.eq_iff]
  have tr : t ≠ r := by
    rw [Ne, eqB, Bt, off_self]
    omega
  have qr : q ≠ r := by
    rw [Ne, eqB, Bq, off_self]
    omega
  have At := off_add r x t
  have Atl := off_lt r t
  have At0 : off r t ≠ 0 := by
    rw [← off_self r, Ne, off_inj]
    exact tr
  refine pair_of_ranks hP π r hn (by omega) (fun k ↦ k = n - 1 ∨ k = off r d)
    (fun k ↦ k = 0 ∨ k = off (π r) (π v) ∨ k = off (π r) (π x)) (fun u ↦ u = v ∨ u = d ∨ u = x)
    (parA (off r d)) (parB (off (π r) (π v)) (off (π r) (π x))) (true, π t) (true, π q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u (h | h | h) h' <;> rw [h', eqA, off_self] at h <;> omega
  · intro u
    simp only [Prod.mk.injEq, reduceCtorEq, false_and, or_self, ↓reduceIte, eqA u, Av, Ax]
    exact degA_shift hn er.1 rr.1 rr.2.1 (off_lt _ _)
  · intro u
    simp only [Prod.mk.injEq, true_and, π.injective.eq_iff, eqB u, Bd, Bt, Bq]
    exact degB_shift hn (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro k hk h
    exact parA_step hn er.1 hk h
  · intro k hk h
    exact parB_step hn (by omega) (by omega) (by omega) (by omega) hk h
  · simp [parA, parB]
  · rintro u (h | h | h) <;> rw [h]
    · rw [Av]
      unfold parA parB
      split_ifs <;> omega
    · rw [Bd]
      unfold parA parB
      split_ifs <;> first | contradiction | omega
    · rw [Ax]
      unfold parA parB
      split_ifs <;> omega
  · simp only [rank, ↓reduceIte, Bt, parB]
    split_ifs <;> omega
  · simp only [rank, ↓reduceIte, Bq, parB]
    split_ifs <;> omega
  · refine ⟨(false, t), ?_, spoke_joins π tr⟩
    simp only [rank, Bool.false_eq_true, ↓reduceIte, parA]
    split_ifs <;> omega
  · refine ⟨(false, q), ?_, spoke_joins' π qr⟩
    simp only [rank, Bool.false_eq_true, ↓reduceIte, parA]
    split_ifs <;> omega

/-- A set of ranks on each rim that is closed under `P ∪ S` contains, with a vertex, everything
connected to it. -/
theorem closed_of_ranks (π : Equiv.Perm (Fin n)) (r : Fin n) (h2 : 2 ≤ n) (WA WB : ℕ → Prop)
    (stepA : ∀ k, k < n → k % 2 = 1 → (WA k ↔ WA (if k + 1 = n then 0 else k + 1)))
    (stepB : ∀ k, k < n → k % 2 = 1 → (WB k ↔ WB (if k + 1 = n then 0 else k + 1)))
    (spoke : ∀ u, WA (off r u) ↔ WB (off (π r) (π u))) {v w : Bool × Fin n}
    (h : FConn (permGraph π) (PSet π r ∪ SSet r) v w)
    (hv : if v.1 then WB (rank π r v) else WA (rank π r v)) :
    if w.1 then WB (rank π r w) else WA (rank π r w) := by
  have key : ∀ e ∈ PSet π r ∪ SSet r,
      ((if ((permGraph π).endAt e 0).1 then WB (rank π r ((permGraph π).endAt e 0))
          else WA (rank π r ((permGraph π).endAt e 0))) ↔
        if ((permGraph π).endAt e 1).1 then WB (rank π r ((permGraph π).endAt e 1))
          else WA (rank π r ((permGraph π).endAt e 1))) := by
    rintro (⟨_ | _, q⟩ | i) he
    · have h : off r q % 2 = 1 := by simpa [PSet, SSet, rank] using he
      simpa [permGraph, rank, off_step r q h2, Cover.finRotate_eq_sh, -finRotate_apply] using
        stepA (off r q) (off_lt _ _) h
    · have h : off (π r) q % 2 = 1 := by simpa [PSet, SSet, rank] using he
      simpa [permGraph, rank, off_step (π r) q h2, Cover.finRotate_eq_sh, -finRotate_apply] using
        stepB (off (π r) q) (off_lt _ _) h
    · simpa [permGraph, rank] using spoke i
  induction h with
  | refl => exact hv
  | tail _ hadj ih =>
    obtain ⟨e, he, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hadj
    · have := key e he
      rw [h0, h1] at this
      exact this.mp ih
    · have := key e he
      rw [h0, h1] at this
      exact this.mpr ih

/-- Lemma 5.3 (`fr:last`). -/
theorem lastStatement (hR : RangeStatement) : LastStatement := by
  intro n π hS hev r hmax hH hl hB
  have range := hR n π hS hev
  obtain ⟨hn, h7, -⟩ := hS
  have n1 : 1 < n := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = up π r := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = sh d 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = sh r (n - 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sh d (n - 1) := ⟨_, rfl⟩
  have vr : sh v 1 = r := by rw [hv, sh_pred_succ r (by omega)]
  have sd : sh s 1 = d := by rw [hs, sh_pred_succ d (by omega)]
  rw [← hd] at hH hB
  rw [← hv] at hl
  rw [← hs] at hB
  have rr := range r
  have rs := range s
  have er := hev r
  have es := hev s
  have md := hmax d
  simp only [eD, hD, ← hd, ← hx, vr, sd] at hH hl rr rs er es md
  have pd : π d = sh (π r) 1 := by rw [hd, pi_up]
  have rd1 : off (π r) (π d) = 1 := by rw [pd, Cover.off_sh _ n1]
  have Av : off r v = n - 1 := by rw [hv, Cover.off_sh _ (by omega)]
  -- `v = Bd`
  have vd : up π d = v := by
    apply π.injective
    rw [pi_up, ← off_inj (π r), off_step _ _ (by omega), rd1, hl]
    split_ifs <;> omega
  rw [vd] at md
  have dv : off r d + off d v = n - 1 := by
    have h := off_add r d v
    have := off_lt d v
    omega
  -- the ranks from the root `s`
  have Ad : off s d = 1 := by rw [← sd, Cover.off_sh _ n1]
  have Ax : off s x = 2 := by
    rw [hx, off_step _ _ (by omega), Ad]
    split_ifs <;> omega
  have Av' : off s v = 1 + off d v := by
    have h := off_add s d v
    have := off_lt s v
    omega
  have Ar : off s r = off s v + 1 := by
    rw [← vr, off_step _ _ (by omega)]
    split_ifs <;> omega
  have Bd : off (π s) (π d) + off (π d) (π s) = n := by
    have h := off_add (π s) (π d) (π s)
    rw [off_self] at h
    omega
  have Bx : off (π s) (π x) + 2 = off (π s) (π d) := by
    have h := off_add (π s) (π x) (π d)
    have := off_lt (π s) (π x)
    omega
  have Br : off (π s) (π r) + 1 = off (π s) (π d) := by
    have h := off_add (π s) (π r) (π d)
    have := off_lt (π s) (π r)
    omega
  have Bv : off (π s) (π v) = off (π s) (π d) + 1 := by
    rw [← vd, pi_up, off_step _ _ (by omega)]
    split_ifs <;> omega
  have eqA : ∀ u v : Fin n, off s u = off s v ↔ u = v := fun u v ↦ off_inj s
  have eqB : ∀ u v : Fin n, off (π s) (π u) = off (π s) (π v) ↔ u = v := fun u v ↦ by
    rw [off_inj, π.injective.eq_iff]
  have hc := hB.1 (false, sh s 1) (by simp [rootNbrs]) (false, sh s (n - 1)) (by simp [rootNbrs])
  have := closed_of_ranks π s (by omega)
    (fun k ↦ k = off s d ∨ k = off s x ∨ k = off s v ∨ k = off s r)
    (fun k ↦ k = off (π s) (π d) ∨ k = off (π s) (π x) ∨ k = off (π s) (π v) ∨
      k = off (π s) (π r)) ?_ ?_ ?_ hc (by simp [rank, sd])
  · simp only [rank, Bool.false_eq_true, ↓reduceIte, Cover.off_sh s (by omega : n - 1 < n)] at this
    omega
  · intro k hk h
    by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> omega
  · intro k hk h
    by_cases hk' : k + 1 = n <;> simp only [hk', ↓reduceIte] <;> omega
  · intro u
    simp only [eqA, eqB]

end FShift
end FrankPermutation
end GraphPuzzles
