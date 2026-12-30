module

public import GraphPuzzles.NineHalves.S4EvnMain
public import GraphPuzzles.NineHalves.S3LabBasic
public import GraphPuzzles.NineHalves.S2RunBasic

@[expose] public section

/-!
# v1 Lemma 4.6 (`ac:seven`), the case of odd `x`: the label path and its signing

In the normalized situation put `k = F.succ true 2`, `x = F.succ true 1`, `l = F.dist true 3 1`.

* `split_unique`: the place of a term in a list without repetitions;
* `interval_around`: an interval of a rim described by the distances from one of its labels;
* `Data`: the labels, distances and parities used in the proof;
* `setSigning`: the signing `s`, by the number of a label on `A` (`signA`) and by the distance from
  `3` on `B` (`signB`);
* `isLabelPath`, `isAlternating`: the label path `k, 2, 3, 0, 1, x` and its alternating pair.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Set

open S4Rot

/-! ### Lists -/

/-- A term of a list without repetitions determines the terms before and after it. -/
theorem split_unique {α : Type*} {l p q p' q' : List α} {a : α} (h : l.Nodup)
    (h1 : l = p ++ a :: q) (h2 : l = p' ++ a :: q') : p' = p ∧ q' = q := by
  have h3 := h
  rw [h1, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at h3
  have h4 := (List.append_cons_inj_of_notMem h3.1.1 h3.1.2).1 (h1.symm.trans h2)
  exact ⟨h4.1.symm, h4.2.2.symm⟩

variable {n : ℕ} [NeZero n] {F : Frame n}

/-! ### Intervals -/

/-- An interval that contains the label `w` consists of the `a` labels before `w`, the label `w`
and the `b` labels after `w`. -/
theorem interval_around {c : Bool} {K : Finset (Fin n)} (hK : F.IsInterval c K) {w : Fin n}
    (hw : w ∈ K) : ∃ a b, ∀ u, u ∈ K ↔ (F.dist c w u ≤ b ∨ n ≤ F.dist c w u + a) := by
  obtain ⟨s, m, -, hm, rfl⟩ := (S2Run.isInterval_iff_arc F c).1 hK
  rw [S2Run.mem_arc F c hm.le] at hw
  refine ⟨F.dist c s w, m - 1 - F.dist c s w, fun u ↦ ?_⟩
  rw [S2Run.mem_arc F c hm.le]
  have h1 := S2Dist.dist_add_cases F c s w u
  have h2 := S2Dist.dist_lt F c w u
  have h3 := S2Dist.dist_lt F c s u
  omega

/-! ### The labels, the distances and the parities -/

/-- The labels `k`, `x` and the distance `l` from `3` to `1` on `B`, with all facts on them that
are used in the case of odd `x`. -/
structure Data (F : Frame n) (k x : Fin n) (l : ℕ) : Prop where
  odd : n % 2 = 1
  seven : 7 ≤ n
  num : F.IsNumbered
  v1 : (1 : Fin n).val = 1
  v2 : (2 : Fin n).val = 2
  v3 : (3 : Fin n).val = 3
  s01 : F.succ false 0 = 1
  s12 : F.succ false 1 = 2
  s23 : F.succ false 2 = 3
  s30 : F.succ true 3 = 0
  s02 : F.succ true 0 = 2
  s2k : F.succ true 2 = k
  s1x : F.succ true 1 = x
  k4 : 4 ≤ k.val
  keven : k.val % 2 = 0
  x4 : 4 ≤ x.val
  xodd : x.val % 2 = 1
  d0 : F.dist true 3 0 = 1
  d2 : F.dist true 3 2 = 2
  dk : F.dist true 3 k = 3
  d1 : F.dist true 3 1 = l
  dx : F.dist true 3 x = l + 1
  l4 : 4 ≤ l
  leven : l % 2 = 0
  ln : l + 1 < n

theorem exists_data (hF : F.SevenConfig) (hx : Odd (F.succ true 1).val) :
    ∃ k x l, Data F k x l := by
  have hn := Nat.odd_iff.1 hF.counter.odd
  have h7 := hF.counter.seven
  have v1 : (1 : Fin n).val = 1 := val_one (by omega)
  have v2 : (2 : Fin n).val = 2 := val_two (by omega)
  have v3 : (3 : Fin n).val = 3 := val_three (by omega)
  have v0 : (0 : Fin n).val = 0 := rfl
  obtain ⟨hk4, hx4, -, hl, -, hk⟩ := S4Evn.acSevenParityStatement n F hF
  rw [Nat.odd_iff] at hx
  rw [Nat.even_iff] at hl hk
  have hne : ∀ {u v : Fin n}, u.val ≠ v.val → u ≠ v := fun h h' ↦ h (congrArg Fin.val h')
  have d3 := S2Dist.dist_self F true 3
  have d0 : F.dist true 3 0 = 1 := by
    have h := S2Dist.dist_succ F true (u := 3) (v := 3) (by rw [hF.three]; exact hne (by omega))
    rwa [hF.three, d3] at h
  have d2 : F.dist true 3 2 = 2 := by
    have h := S2Dist.dist_succ F true (u := 3) (v := 0) (by rw [hF.zero]; exact hne (by omega))
    rwa [hF.zero, d0] at h
  have dk : F.dist true 3 (F.succ true 2) = 3 := by
    rw [S2Dist.dist_succ F true (hne (by omega)), d2]
  have dx := S2Dist.dist_succ F true hF.one
  have hdn := S2Dist.dist_lt F true 3 (F.succ true 1)
  -- the distance `l` is not `0` or `2`
  have l0 : F.dist true 3 1 ≠ 0 := fun h ↦ by
    have := congrArg Fin.val ((S2Dist.dist_eq_zero F true 3 1).1 h)
    omega
  have l2 : F.dist true 3 1 ≠ 2 := fun h ↦ by
    have := congrArg Fin.val (S2Dist.dist_injective F true 3 (h.trans d2.symm))
    omega
  exact ⟨_, _, _, {
    odd := hn, seven := h7, num := hF.num, v1 := v1, v2 := v2, v3 := v3
    s01 := S4Evn.succ_false_eq hF.num (by omega) (by omega)
    s12 := S4Evn.succ_false_eq hF.num (by omega) (by omega)
    s23 := S4Evn.succ_false_eq hF.num (by omega) (by omega)
    s30 := hF.three, s02 := hF.zero, s2k := rfl, s1x := rfl
    k4 := hk4, keven := hk, x4 := hx4, xodd := hx
    d0 := d0, d2 := d2, dk := dk, d1 := rfl, dx := dx
    l4 := by omega, leven := hl, ln := by omega }⟩

/-! ### The signing -/

/-- The sign of `A_i`. -/
def signA (i : ℕ) : ℤ := if i = 0 ∨ i % 2 = 1 then 1 else -1

/-- The sign of the vertex of `B` at distance `D` from `B_3`, where `l` is the distance of `B_1`. -/
def signB (l D : ℕ) : ℤ :=
  if D ≤ 1 then -1
  else if D ≤ l then (if D = 2 ∨ D % 2 = 1 then 1 else -1)
  else (if D % 2 = 1 then -1 else 1)

/-- The signing `s` in the case of odd `x`. -/
def setSigning (F : Frame n) (l : ℕ) : Frame.Vertex n → ℤ :=
  fun v ↦ if v.1 then signB l (F.dist true 3 v.2) else signA v.2.val

theorem setSigning_false (l : ℕ) (u : Fin n) : setSigning F l (false, u) = signA u.val := rfl

theorem setSigning_true (l : ℕ) (u : Fin n) :
    setSigning F l (true, u) = signB l (F.dist true 3 u) := rfl

theorem isSigning (l : ℕ) : IsSigning (setSigning F l) := by
  rintro ⟨_ | _, u⟩
  · rw [setSigning_false]; unfold signA; split_ifs <;> simp
  · rw [setSigning_true]; unfold signB; split_ifs <;> simp

variable {k x : Fin n} {l : ℕ}

/-- The signs alternate on `A` except along `A_0 A_1`. -/
theorem alt_A (h : Data F k x l) {u : Fin n} (h0 : u.val ≠ 0) :
    signA u.val = -signA (F.succ false u).val := by
  have h1 := h.odd
  have h2 := val_add_one (by have := h.seven; omega) u
  rw [h.num u]
  unfold signA
  split_ifs <;> omega

/-- The signs alternate on `B` except along `B_3 B_0`, `B_2 B_k` and `B_1 B_x`. -/
theorem alt_B (h : Data F k x l) {u : Fin n} (h0 : F.dist true 3 u ≠ 0)
    (h2 : F.dist true 3 u ≠ 2) (h1 : F.dist true 3 u ≠ l) :
    signB l (F.dist true 3 u) = -signB l (F.dist true 3 (F.succ true u)) := by
  have e1 := h.odd
  have e2 := h.l4
  have e3 := h.leven
  have e4 := h.ln
  have e5 := S2Dist.dist_lt F true 3 u
  have e6 : F.dist true 3 (F.succ true u) = F.dist true 3 u + 1 ∨
      (F.dist true 3 (F.succ true u) = 0 ∧ F.dist true 3 u + 1 = n) := by
    by_cases h3 : F.succ true u = 3
    · have h4 : u ≠ 3 := fun h4 ↦ h0 (by rw [h4, S2Dist.dist_self])
      have h5 := S2Dist.dist_add_dist F true h4
      have h6 := S2Dist.dist_self_succ F true (by omega) u
      rw [h3] at h6
      exact .inr ⟨by rw [h3, S2Dist.dist_self], by omega⟩
    · exact .inl (S2Dist.dist_succ F true h3)
  unfold signB
  split_ifs <;> omega

/-! ### The label path -/

/-- The labels `k, 2, 3, 0, 1, x` form a label path whose first edge lies on `B`. -/
theorem isLabelPath (h : Data F k x l) : F.IsLabelPath true [k, 2, 3, 0, 1, x] := by
  have v0 : (0 : Fin n).val = 0 := rfl
  refine ⟨by simp, ?_, .inr h.s2k, .inl h.s23, .inl h.s30, .inl h.s01, .inl h.s1x, trivial⟩
  have h1 := h.k4
  have h2 := h.x4
  have h3 := h.keven
  have h4 := h.xodd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Fin.ext_iff, v0,
    h.v1, h.v2, h.v3, not_false_eq_true, List.nodup_nil, and_true]
  omega

theorem pathRim_eq (h : Data F k x l) : F.pathRim true [k, 2, 3, 0, 1, x] =
    [(true, 2), (false, 2), (true, 3), (false, 0), (true, 1)] := by
  have h1 : F.succ true k ≠ 2 := fun h1 ↦ by
    have h2 := congrArg Fin.val (S2Dist.succ_injective F true (h1.trans h.s02.symm))
    have h3 := h.k4
    have v0 : (0 : Fin n).val = 0 := rfl
    omega
  simp [Frame.pathRim, Frame.rimEdge, h1, h.s23, h.s30, h.s01, h.s1x]

/-- The matching of the label path and the signing form an alternating pair. -/
theorem isAlternating (h : Data F k x l) :
    IsAlternating F.graph (F.pathMatching true [k, 2, 3, 0, 1, x]) (setSigning F l) := by
  have h7 := h.seven
  have hl := h.l4
  have hl' := h.leven
  have hk := h.k4
  have hk' := h.keven
  have hx' := h.xodd
  refine (S3Lab.isAlternating_pathMatching_iff F (by omega) (isLabelPath h) (isSigning l)).2
    ⟨fun a ha ↦ ?_, ?_⟩
  · rw [setSigning_false, setSigning_true]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h.dk]; unfold signA signB; split_ifs <;> omega
    · have e : signB l 2 = 1 := by simp [signB, show 2 ≤ l by omega]
      rw [h.d2, h.v2, e]; rfl
    · rw [S2Dist.dist_self, h.v3]; rfl
    · rw [h.d0]; rfl
    · rw [h.d1, h.v1]; unfold signA signB; split_ifs <;> omega
    · rw [h.dx]; unfold signA signB; split_ifs <;> omega
  · rintro ⟨_ | _, u⟩ he
    · refine alt_A h fun h0 ↦ he ?_
      rw [pathRim_eq h, show u = 0 from Fin.ext h0]
      simp
    · have hd := S2Dist.dist_injective F true 3
      refine alt_B h (fun h0 ↦ he ?_) (fun h0 ↦ he ?_) fun h0 ↦ he ?_
      · rw [pathRim_eq h, show u = _ from hd (h0.trans (S2Dist.dist_self F true 3).symm)]; simp
      · rw [pathRim_eq h, show u = _ from hd (h0.trans h.d2.symm)]; simp
      · rw [pathRim_eq h, show u = _ from hd (h0.trans h.d1.symm)]; simp

end S4Set
end NineHalves
end GraphPuzzles
