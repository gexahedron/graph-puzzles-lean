module

public import GraphPuzzles.EvenCycles.AlgoCycleT3

@[expose] public section

/-!
# Lemma 7.1, timed layer 4: the main loop

Timed versions of `step2V`, `innerV`, `outerV` and `indCycV` (`AlgoCycle10`), with the cost
bound of the whole algorithm: `(tindCycT n adj).cost ≤ 860 (n + 1)⁶` (`indCycT_spec`). The
loops are bounded along the invariants of their correctness proofs; each loop has fuel
`n + 1`, as in the measure of the paper (`|V(B)|`, `|V(R)|`, `-|V(C)|`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed

/-! ### The second step -/

/-- The pendant-path branch of `step2V`: `B' = V ∖ Π(ℓ*)`, and a new cycle in `ℓ*`. -/
def tstep2C (n : ℕ) (adj c : List ℕ) : Option (ℕ × ℕ) → Timed (List ℕ ⊕ (List ℕ ⊕ (ℕ × List ℕ)))
  | some (l, P) => do
    let f ← tfull n
    let W' ← tsd f P
    let s ← tlog2 l
    let c' ← tdfsT adj n l s
    pure (.inr (.inr (W', c')))
  | none => pure (.inl c)

/-- The branch of `step2V` after the search for a single-vertex leaf. -/
def tstep2B (n : ℕ) (adj : List ℕ) (W : ℕ) (c fam lv : List ℕ) :
    Option ℕ → Timed (List ℕ ⊕ (List ℕ ⊕ (ℕ × List ℕ)))
  | some l => do
    let x ← tlog2 l
    let c' ← tcutT adj c x
    pure (.inr (.inl c'))
  | none => do
    let nt ← cyTfilter (tnoTwoT fam) fam
    let ch ← tchooseT n W nt lv
    tstep2C n adj c ch

/-- The branch of `step2V` after the test whether `Θ` is a path. -/
def tstep2A (n : ℕ) (adj : List ℕ) (W : ℕ) (c fam lv : List ℕ) :
    Option (ℕ × ℕ × ℕ) → Timed (List ℕ ⊕ (List ℕ ⊕ (ℕ × List ℕ)))
  | none => pure (.inl c)
  | some _ => do
    let sg ← tsingleT W lv
    tstep2B n adj W c fam lv sg

/-- `step2V`, timed. -/
def tstep2T (n : ℕ) (adj : List ℕ) (W : ℕ) (c : List ℕ) :
    Timed (List ℕ ⊕ (List ℕ ⊕ (ℕ × List ℕ))) := do
  let O ← toutT n c
  let fam ← tfamT n adj O
  let lv ← tleavesT fam
  let tr ← ttripleT lv
  tstep2A n adj W c fam lv tr

/-- `innerV`, timed. -/
def tinnerT (n : ℕ) (adj : List ℕ) (W : ℕ) : ℕ → List ℕ → Timed (List ℕ ⊕ (ℕ × List ℕ))
  | 0, c => pure (.inl c)
  | f + 1, c => do
    let r ← tstep2T n adj W c
    match r with
    | .inl c' => pure (.inl c')
    | .inr (.inl c') => tinnerT n adj W f c'
    | .inr (.inr p) => pure (.inr p)

/-- `outerV`, timed. -/
def touterT (n : ℕ) (adj : List ℕ) : ℕ → ℕ → List ℕ → Timed (List ℕ)
  | 0, _, c => pure c
  | f + 1, W, c => do
    let c1 ← tloop1T n adj (n + 1) c
    let r ← tinnerT n adj W (n + 1) c1
    match r with
    | .inl c' => pure c'
    | .inr (W', c') => touterT n adj f W' c'

/-- **The algorithm of Lemma 7.1**, timed (core form, on positions). -/
def tindCycT (n : ℕ) (adj : List ℕ) : Timed (List ℕ) := do
  let f ← tfull n
  let A ← tsd f 1
  let c ← tdfsT adj n A 1
  touterT n adj (n + 1) 1 c

@[simp] theorem val_tstep2T (n : ℕ) (adj : List ℕ) (W : ℕ) (c : List ℕ) :
    (tstep2T n adj W c).val = step2V n adj W c := by
  unfold tstep2T step2V
  simp only [val_bind, val_toutT, val_tfamT, val_tleavesT, val_ttripleT]
  cases tripleV (leavesV (famV n adj (outV n c))) with
  | none => rfl
  | some _ =>
    simp only [tstep2A, val_bind, val_tsingleT]
    cases singleV W (leavesV (famV n adj (outV n c))) with
    | some l => simp [tstep2B]
    | none =>
      simp only [tstep2B, val_bind, val_cyTfilter, val_tnoTwoT, val_tchooseT]
      cases chooseV n W ((famV n adj (outV n c)).filter (noTwoV (famV n adj (outV n c))))
          (leavesV (famV n adj (outV n c))) with
      | none => rfl
      | some p => obtain ⟨l, P⟩ := p; simp [tstep2C]

theorem val_tinnerT (n : ℕ) (adj : List ℕ) (W f : ℕ) (c : List ℕ) :
    (tinnerT n adj W f c).val = innerV n adj W f c := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    unfold tinnerT innerV
    simp only [val_bind, val_tstep2T]
    rcases step2V n adj W c with c' | c' | p
    · rfl
    · exact ih c'
    · rfl

theorem val_touterT (n : ℕ) (adj : List ℕ) (f W : ℕ) (c : List ℕ) :
    (touterT n adj f W c).val = outerV n adj f W c := by
  induction f generalizing W c with
  | zero => rfl
  | succ f ih =>
    unfold touterT outerV
    simp only [val_bind, val_tloop1T, val_tinnerT]
    rcases innerV n adj W (n + 1) (loop1V n adj (n + 1) c) with c' | ⟨W', c'⟩
    · rfl
    · exact ih W' c'

@[simp] theorem val_tindCycT (n : ℕ) (adj : List ℕ) : (tindCycT n adj).val = indCycV n adj := by
  simp only [tindCycT, val_bind, val_tfull, val_tsd, val_tdfsT, val_touterT, indCycV]

/-! ### Cost of the second step -/

section Step2Cost

variable {n : ℕ} {adj : List ℕ} (hb : AdjB n adj)
include hb

theorem cost_tstep2C {c nt lv : List ℕ} {W : ℕ} (hnt : VL n nt) (hlv : VL n lv) {ch : Option (ℕ × ℕ)}
    (hch : chooseV n W nt lv = ch) : (tstep2C n adj c ch).cost ≤ 24 * (n + 1) ^ 2 := by
  cases ch with
  | none => simp [tstep2C]
  | some p =>
    obtain ⟨l, P⟩ := p
    obtain ⟨hl, hP⟩ := chooseV_mem hch
    have hl' := hlv.2 l hl
    have hP' : P < 2 ^ (n + 1) := by
      rcases hP with rfl | hP
      · exact hl'
      · exact hnt.2 P hP
    simp only [tstep2C, cost_bind, cost_tfull, val_tfull, val_tsd, cost_tlog2, val_tlog2, cost_pure]
    have := cost_tsd (full_up n) hP'
    have := bitLen_le hl'
    have := cost_tdfsT hb hl' (log2_le hl')
    have e1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    omega

theorem cost_tstep2B {c fam lv : List ℕ} {W : ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1)
    (hf : VL n fam) (hlv : VL n lv) (hW : W < 2 ^ (n + 1)) {sg : Option ℕ}
    (hsg : singleV W lv = sg) : (tstep2B n adj W c fam lv sg).cost ≤ 450 * (n + 1) ^ 4 := by
  have e1 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  have e2 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  cases sg with
  | some l =>
    simp only [tstep2B, cost_bind, cost_tlog2, val_tlog2, cost_pure]
    have hl : l ∈ lv := List.mem_of_find?_eq_some hsg
    have := cost_tcutT (x := l.log2) hb hc hL
    have := bitLen_le (hlv.2 l hl)
    omega
  | none =>
    simp only [tstep2B, cost_bind, val_cyTfilter, val_tnoTwoT, val_tchooseT]
    have hnt : VL n (fam.filter fun a => noTwoV fam a) := hf.filter _
    have := cost_tntT hf
    have := cost_tchooseT hnt hlv hW
    have := cost_tstep2C hb (c := c) (W := W) hnt hlv rfl
    omega

theorem cost_tstep2A {c fam lv : List ℕ} {W : ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1)
    (hf : VL n fam) (hlv : VL n lv) (hW : W < 2 ^ (n + 1)) (tr : Option (ℕ × ℕ × ℕ)) :
    (tstep2A n adj W c fam lv tr).cost ≤ 480 * (n + 1) ^ 4 := by
  cases tr with
  | none => simp [tstep2A]
  | some _ =>
    simp only [tstep2A, cost_bind, val_tsingleT]
    have := cost_tsingleT hlv hW
    have := cost_tstep2B hb hc hL hf hlv hW (rfl : singleV W lv = _)
    have e1 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
    omega

theorem famV_VL (O : ℕ) : VL n (famV n adj O) := ⟨length_famV hb O, famV_up hb⟩

theorem cost_tstep2T {c : List ℕ} {W : ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1)
    (hW : W < 2 ^ (n + 1)) : (tstep2T n adj W c).cost ≤ 650 * (n + 1) ^ 4 := by
  have e1 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  have e2 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  unfold tstep2T
  simp only [cost_bind, val_toutT, val_tfamT, val_tleavesT, val_ttripleT]
  have hf := famV_VL hb (outV n c)
  have c1 := cost_toutT hc hL
  have c2 := cost_tfamT hb (outV_up (n := n) c)
  have c3 := cost_tleavesT hf
  have c4 := cost_ttripleT hf.leaves
  have c5 := cost_tstep2A hb hc hL hf hf.leaves hW (tripleV (leavesV (famV n adj (outV n c))))
  omega

omit hb in
theorem step2V_inr_up {W : ℕ} {c c' : List ℕ} {W' : ℕ}
    (h : step2V n adj W c = .inr (.inr (W', c'))) : W' < 2 ^ (n + 1) := by
  unfold step2V at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split at h
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact sd_up (full_up n)
      · exact absurd h (by simp)

end Step2Cost

theorem innerV_inr_up {n : ℕ} {adj : List ℕ} {W : ℕ} :
    ∀ (f : ℕ) (c : List ℕ) {W' : ℕ} {c' : List ℕ}, innerV n adj W f c = .inr (W', c') →
      W' < 2 ^ (n + 1)
  | 0, c, _, _, h => by simp [innerV] at h
  | f + 1, c, W', c', h => by
    unfold innerV at h
    split at h
    · exact absurd h (by simp)
    · exact innerV_inr_up f _ h
    · next p hp =>
      simp only [Sum.inr.injEq] at h
      subst h
      exact step2V_inr_up hp

/-! ### Cost of the main loop -/

section MainCost

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

theorem cost_tinnerT (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) {W : ℕ}
    (hW0 : 0 ∈ dec n W) (hWt : F.TEC (dec n W)) (hWb : W < 2 ^ (n + 1)) :
    ∀ (f : ℕ) (c : List ℕ), (∀ y ∈ c, y < n ∧ y ∉ dec n W) → CycL F c → F.ICyc c.toFinset →
      F.RConn (F.vs \ c.toFinset) → (tinnerT n adj W f c).cost ≤ f * (650 * (n + 1) ^ 4 + 1)
  | 0, c, _, _, _, _ => by simp [tinnerT]
  | f + 1, c, hcW, hc, hZ, hO => by
    have hL := length_le_of_cycL hc fun y hy => (hcW y hy).1
    have h1 := cost_tstep2T he.adjB (W := W) (c := c) (fun y hy => (hcW y hy).1.le) (by omega) hWb
    obtain ⟨-, s2, -⟩ := step2V_spec he hs h3 hW0 hWt hcW hc hZ hO
    unfold tinnerT
    rw [cost_bind, val_tstep2T]
    split
    · simp only [cost_pure]; nlinarith
    · next c' h =>
      obtain ⟨k1, k2, k3, k4, -⟩ := s2 c' h
      have := cost_tinnerT he hs h3 hW0 hWt hWb f c' k2 k1 k3 k4
      nlinarith
    · simp only [cost_pure]; nlinarith

theorem cost_touterT (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) :
    ∀ (f W : ℕ) (c : List ℕ), 0 ∈ dec n W → F.TEC (dec n W) → W < 2 ^ (n + 1) → CycL F c →
      (∀ y ∈ c, y < n ∧ y ∉ dec n W) → (touterT n adj f W c).cost ≤ f * (830 * (n + 1) ^ 5 + 1)
  | 0, _, _, _, _, _, _, _ => by simp [touterT]
  | f + 1, W, c, hW0, hWt, hWb, hc, hcW => by
    obtain ⟨c1, c1W, c1Z, c1O⟩ := loop1V_spec he hs h3 hW0 hWt (n + 1) c hc hcW (by omega)
    have hlen := length_le_of_cycL c1 fun y hy => (c1W y hy).1
    obtain ⟨-, i2⟩ := innerV_spec he hs h3 hW0 hWt (n + 1) _ c1W c1 c1Z c1O (by omega)
    have k1 := cost_tloop1T he hs h3 hW0 hWt (n + 1) c hc hcW
    have k2 := cost_tinnerT he hs h3 hW0 hWt hWb (n + 1) _ c1W c1 c1Z c1O
    have k4 : (n + 1) * (175 * (n + 1) ^ 4 + 1) ≤ 176 * (n + 1) ^ 5 := loop_le (by omega) le_rfl le_rfl
    have k5 : (n + 1) * (650 * (n + 1) ^ 4 + 1) ≤ 651 * (n + 1) ^ 5 := loop_le (by omega) le_rfl le_rfl
    unfold touterT
    rw [cost_bind, cost_bind, val_tloop1T, val_tinnerT]
    split
    · simp only [cost_pure]; nlinarith
    · next W' c' h =>
      obtain ⟨j1, j2, -, j4, j5⟩ := i2 W' c' h
      have := cost_touterT he hs h3 f W' c' j1 j2 (innerV_inr_up _ _ h) j4 j5
      nlinarith

/-- The output of `outerV` is a cycle of `G` (a list of distinct vertices). -/
theorem outerV_cycL (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) :
    ∀ (f W : ℕ) (c : List ℕ), 0 ∈ dec n W → F.TEC (dec n W) → CycL F c →
      (∀ y ∈ c, y < n ∧ y ∉ dec n W) → CycL F (outerV n adj f W c) ∧ ∀ y ∈ outerV n adj f W c, y < n
  | 0, _, c, _, _, hc, hcW => ⟨hc, fun y hy => (hcW y hy).1⟩
  | f + 1, W, c, hW0, hWt, hc, hcW => by
    obtain ⟨c1, c1W, c1Z, c1O⟩ := loop1V_spec he hs h3 hW0 hWt (n + 1) c hc hcW (by omega)
    have hlen := length_le_of_cycL c1 fun y hy => (c1W y hy).1
    obtain ⟨i1, i2⟩ := innerV_spec he hs h3 hW0 hWt (n + 1) _ c1W c1 c1Z c1O (by omega)
    unfold outerV
    split
    · next c' h =>
      obtain ⟨j1, j2, -⟩ := i1 c' h
      exact ⟨j1, fun y hy => (j2 y hy).1⟩
    · next W' c' h =>
      obtain ⟨j1, j2, -, j4, j5⟩ := i2 W' c' h
      exact outerV_cycL he hs h3 f W' c' j1 j2 j4 j5

/-- The first cycle: a depth-first search in `G - 0`. -/
theorem init_facts (he : AdjEnc F n adj) (hs : F.Simple) (hn : 2 ≤ n) :
    0 ∈ dec n 1 ∧ F.TEC (dec n 1) ∧ CycL F (dfsV adj n (sd (2 ^ n - 1) 1) 1) ∧
      ∀ y ∈ dfsV adj n (sd (2 ^ n - 1) 1) 1, y < n ∧ y ∉ dec n 1 := by
  have hcub := he.cub
  have h0 : (0 : ℕ) ∈ dec n 1 := by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, dec_single (by omega)]; exact Finset.mem_singleton_self 0
  have hd1 : dec n 1 = {0} := by rw [show (1 : ℕ) = 2 ^ 0 from rfl, dec_single (by omega)]
  have hA : dec n (sd (2 ^ n - 1) 1) = F.vs \ {0} := by rw [dec_sd, dec_full, hd1, he.vs]
  have h0v : (0 : ℕ) ∈ F.vs := (mem_vs he).mpr (by omega)
  have hmd : ∀ y ∈ dec n (sd (2 ^ n - 1) 1), 2 ≤ F.dg (dec n (sd (2 ^ n - 1) 1)) y := by
    intro y hy
    rw [hA] at hy ⊢
    have hyv := (Finset.mem_sdiff.mp hy).1
    have := Frame.dg_compl (Finset.singleton_subset_iff.mpr h0v) hyv
    have := Frame.dg_singleton_le hs (u := 0) hyv
    omega
  have h1 : (1 : ℕ) ∈ dec n (sd (2 ^ n - 1) 1) := by
    rw [hA, Finset.mem_sdiff, mem_vs he, Finset.mem_singleton]; omega
  obtain ⟨hcy, hcin⟩ := dfsV_spec he hs hmd h1
  refine ⟨h0, by rw [hd1]; exact Frame.tec_singleton 0, hcy, fun y hy => ?_⟩
  have := hcin y hy
  rw [hA, Finset.mem_sdiff, mem_vs he, Finset.mem_singleton] at this
  rw [hd1, Finset.mem_singleton]
  exact this

/-- **Lemma 7.1, core form.** For a simple `3`-edge-connected cubic frame on `{0, …, n-1}`,
`n ≥ 2`, given by its adjacency bit vectors, the program `tindCycT` outputs an induced
cycle `C` (a list of distinct vertices) such that `G - V(C)` is connected and has no three
pairwise disjoint sides (all bridges lie on one path), in at most `860 (n + 1)⁶` steps. -/
theorem indCycT_spec (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) (hn : 2 ≤ n) :
    F.Concl51 (tindCycT n adj).val.toFinset ∧ (tindCycT n adj).val.Nodup ∧
      (∀ y ∈ (tindCycT n adj).val, y < n) ∧ (tindCycT n adj).cost ≤ 860 * (n + 1) ^ 6 := by
  obtain ⟨h0, hT, hcy, hcW⟩ := init_facts he hs hn
  have hcl := outerV_cycL he hs h3 (n + 1) 1 _ h0 hT hcy hcW
  rw [val_tindCycT]
  refine ⟨indCycV_spec he hs h3 hn, hcl.1.1, hcl.2, ?_⟩
  have hb := he.adjB
  unfold tindCycT
  simp only [cost_bind, cost_tfull, val_tfull, val_tsd, val_tdfsT]
  have c1 := cost_tsd (n := n) (full_up n) (T := 1) (Nat.one_lt_two_pow (by omega))
  have c2 := cost_tdfsT hb (A := sd (2 ^ n - 1) 1) (s := 1) (sd_up (full_up n)) (by omega)
  have c3 := cost_touterT he hs h3 (n + 1) 1 _ h0 hT (Nat.one_lt_two_pow (by omega)) hcy hcW
  have c4 : (n + 1) * (830 * (n + 1) ^ 5 + 1) ≤ 831 * (n + 1) ^ 6 := loop_le (by omega) le_rfl le_rfl
  have e1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pw_le (by omega) (by omega)
  have e2 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  omega

end MainCost

end GraphPuzzles.EvenCycles.Algo
