module

public import GraphPuzzles.EvenCycles.AlgoStepSupp7

@[expose] public section

/-!
# The steps `supp` (Lemma 2.4) and `theta` (Lemma 4.2, the theta graph) as programs

`suppStep`: find a dangling dart `(v, k)` (`findDang`); with `(u, a)`, `(w, b)` the mates of
`(v, k+1)`, `(v, k+2)`:

* `u = w`: the frame is a cycle of length two (the base case of `lemma_2_4`); the output is
  computed directly (`outBaseI`, Lemma 2.3 with `p_v`, `p_u` restored), no recursive call;
* otherwise the chain of the path `u v w` is read off the records (`pathChainI`); if it has an
  odd digon (case A) the recursive call is on `suppAI`, and its output is turned into one for
  the instance by `outAI` (Lemma 2.1, then `p_v` restored); otherwise (case B) on `suppBI`,
  with `outBI` (Operation II undone, then `p_v` restored).

`thetaStep`: the two vertices of the theta graph; the output is the decomposition of the
cyclic chain of its three digons (`thetaOutI`, Lemma 2.3).

**Costs.** Using the bulk charges of `AlgoCost`, `findDang` traverses the
records (`|I| + 1`); `pathChainI`, the sub-instance records and the base output use a bounded
number (≤ 40) of record look-ups, each a traversal of `I`, and constant-size list work
(`40 (|I| + 1)`, `1000 (|I| + 1)`); the restorations `outAI`, `outBI` use ≤ 20 look-ups and
a bounded number of passes `pick`/`atE`/`atV` over the returned cycles, each cycle of length
`ℓ` scanned at its `ℓ` rotations (`O(ℓ²)`), plus constant-size chain work: charged
`100 (S + |I| + 1)²` with `S` the total length of the returned cycles (`suppCost`). The theta
output is of constant size (charged `1000`).
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles Pres Timed

open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Reading the chains off the records -/

/-- The mark of the edge at `d` as a chain (`edgeChain`), from the records. -/
def ecI (I : Inst) (d : Dart ℕ) : List (F₂ × F₂ × ℕ) :=
  if mkI I d = true then
    (if kpI I d = 0 then [(0, 1, midI I d), (0, 1, nuI I (mateI I d))]
      else [(epI I d, epI I (mateI I d), nuI I (mateI I d))])
  else []

theorem ecI_eq {I : Inst} (hF : FrameOK I) (d : Dart ℕ) :
    ecI I d = edgeChain (frameI I) (presI I) d := by
  simp only [ecI, edgeChain, frameI_mkd hF, frameI_mate hF]
  rfl

/-- The chain of the path `u v w` (`pathChain`), from the records. -/
def pathChainI (I : Inst) (v : ℕ) (k : Fin 3) (u : ℕ) (a : Fin 3) : List (F₂ × F₂ × ℕ) :=
  ecI I (u, a) ++ [(tauI I v k, tauI I v (k + 2) + tauI I v (k + 1), nuI I (v, k + 2))] ++
    ecI I (v, k + 2)

theorem pathChainI_eq {I : Inst} (hF : FrameOK I) (v : ℕ) (k : Fin 3) (u : ℕ) (a : Fin 3) :
    pathChainI I v k u a = pathChain (frameI I) (presI I) v k u a := by
  simp only [pathChainI, pathChain, ecI_eq hF]
  rfl

/-! ### Finding a vertex of degree two -/

/-- The first record with a dangling dart. -/
def findDang : Inst → Option (VR × Fin 3)
  | [] => none
  | r :: I =>
    if r.dang 0 then some (r, 0) else if r.dang 1 then some (r, 1)
    else if r.dang 2 then some (r, 2) else findDang I

theorem findDang_some : ∀ {I : Inst} {r : VR} {i : Fin 3}, findDang I = some (r, i) →
    r ∈ I ∧ r.dang i = true
  | [], _, _, h => by simp [findDang] at h
  | r' :: I, r, i, h => by
    unfold findDang at h
    split_ifs at h with h0 h1 h2
    · cases h; exact ⟨List.mem_cons_self, h0⟩
    · cases h; exact ⟨List.mem_cons_self, h1⟩
    · cases h; exact ⟨List.mem_cons_self, h2⟩
    · obtain ⟨hr, hd⟩ := findDang_some h
      exact ⟨List.mem_cons_of_mem _ hr, hd⟩

theorem findDang_exists : ∀ {I : Inst}, (∃ r ∈ I, ∃ i, r.dang i = true) →
    ∃ r i, findDang I = some (r, i)
  | [], ⟨_, hr, _⟩ => by simp at hr
  | r' :: I, ⟨r, hr, i, hi⟩ => by
    unfold findDang
    split_ifs with h0 h1 h2
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · fin_cases i
        · exact absurd hi h0
        · exact absurd hi h1
        · exact absurd hi h2
      · exact findDang_exists ⟨r, hr, i, hi⟩

/-! ### The outputs -/

/-- **Case A, restoration**: Lemma 2.1 on the returned cycles, then `p_v` restored. -/
def outAI (I : Inst) (v : ℕ) (k : Fin 3) (u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3)
    (L : List (F₂ × F₂ × ℕ)) (o : Out) : Out :=
  subdivOut (nuI I (v, k + 1)) (nuI I (v, k + 2)) (nuI I (v, k)) (tauI I v (k + 2))
    (tauI I v (k + 1)) (chainRestoreOut (nuI I (u, a)) (nuI I (w, b)) (nuI I (v, k))
      (chainParity L) L o)

/-- **Case B, restoration**: Operation II undone on the returned cycles, then `p_v`
restored. -/
def outBI (I : Inst) (v : ℕ) (k : Fin 3) (u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (o : Out) :
    Out :=
  subdivOut (nuI I (v, k + 1)) (nuI I (v, k + 2)) (nuI I (v, k)) (tauI I v (k + 2))
    (tauI I v (k + 1)) (unsplitOut (nuI I (u, a)) (nuI I (w, b)) (nuI I (u, a + 2))
      (nuI I (u, a + 1)) (nuI I (w, b + 2)) (nuI I (w, b + 1)) (tauI I u (a + 1))
      (tauI I u (a + 2)) (tauI I w (b + 1)) (tauI I w (b + 2)) (tauI I v k) o)

/-- **The base case**: the frame is a cycle of length two. -/
def outBaseI (I : Inst) (v : ℕ) (k : Fin 3) (u : ℕ) (a b : Fin 3) : Out :=
  subdivOut (nuI I (u, b)) (nuI I (u, a)) (nuI I (u, third a b)) (tauI I u a) (tauI I u b)
    (subdivOut (nuI I (v, k + 1)) (nuI I (v, k + 2)) (nuI I (v, k)) (tauI I v (k + 2))
      (tauI I v (k + 1)) (cycChainOut (nuI I (u, a)) (ecI I (u, a) ++
        [(tauI I v k, tauI I v (k + 2) + tauI I v (k + 1), nuI I (v, k + 2))] ++ ecI I (v, k + 2) ++
        [(tauI I u (third a b), tauI I u a + tauI I u b, nuI I (u, a))])))

theorem outBaseI_eq {I : Inst} (hF : FrameOK I) (v : ℕ) (k : Fin 3) (u : ℕ) (a b : Fin 3) :
    outBaseI I v k u a b = baseOut (presI I) (edgeChain (frameI I) (presI I) (u, a))
      (edgeChain (frameI I) (presI I) (v, k + 2)) v k u a b := by
  simp only [outBaseI, baseOut, ecI_eq hF]
  rfl

/-- The charge of a restoration. -/
def suppCost (I : Inst) (o : Out) : ℕ := 100 * ((o.map List.length).sum + I.length + 1) ^ 2

/-- **The step `supp`** (Lemma 2.4, one vertex of degree two). -/
def suppStep (rec : Inst → Timed Out) (I : Inst) : Timed Out :=
  charge (I.length + 1) (findDang I) >>= fun f =>
    match f with
    | none => pure []
    | some (r, k) =>
      if (r.dr (k + 1)).mv = (r.dr (k + 2)).mv then
        charge (1000 * (I.length + 1))
          (outBaseI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi (r.dr (k + 2)).mi)
      else
        charge (40 * (I.length + 1)) (pathChainI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi)
          >>= fun L =>
        if hasOddB L then
          charge (40 * (I.length + 1)) (suppAI I r.v (r.dr (k + 1)).mv (r.dr (k + 1)).mi
              (r.dr (k + 2)).mv (r.dr (k + 2)).mi (nuI I (r.v, k)) (chainParity L)) >>= fun J =>
            rec J >>= fun o => charge (suppCost I o) (outAI I r.v k (r.dr (k + 1)).mv
              (r.dr (k + 1)).mi (r.dr (k + 2)).mv (r.dr (k + 2)).mi L o)
        else
          charge (40 * (I.length + 1)) (suppBI I r.v (r.dr (k + 1)).mv (r.dr (k + 1)).mi
              (r.dr (k + 2)).mv (r.dr (k + 2)).mi (nuI I ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi))
              (tauI I r.v k)) >>= fun J =>
            rec J >>= fun o => charge (suppCost I o) (outBI I r.v k (r.dr (k + 1)).mv
              (r.dr (k + 1)).mi (r.dr (k + 2)).mv (r.dr (k + 2)).mi o)

/-- **The theta graph**: the decomposition of the cyclic chain of its three digons. -/
def thetaOutI (r₁ r₂ : VR) : Out :=
  cycChainOut r₁.d0.nu [(r₁.t2, r₂.tau r₁.d2.mi, r₁.d1.nu), (r₁.t0, r₂.tau r₁.d0.mi, r₁.d2.nu),
    (r₁.t1, r₂.tau r₁.d1.mi, r₁.d0.nu)]

/-- **The step `theta`** (Lemma 4.2, the theta graph). -/
def thetaStep (_rec : Inst → Timed Out) (I : Inst) : Timed Out :=
  match I with
  | [r₁, r₂] => charge 1000 (thetaOutI r₁ r₂)
  | _ => pure []

/-! ### Correctness and cost -/

theorem cost_bound {S L μ nm : ℕ} (hS : S ≤ 9 * μ) (hL : L ≤ μ) :
    100 * (S + L + 1) ^ 2 + 81 * (L + 1) ≤ 20000 * (μ + nm + 1) ^ 2 := by
  have h1 : S + L + 1 ≤ 10 * (μ + nm + 1) := by omega
  have h2 : (S + L + 1) ^ 2 ≤ 100 * (μ + nm + 1) ^ 2 := by
    calc (S + L + 1) ^ 2 ≤ (10 * (μ + nm + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 100 * (μ + nm + 1) ^ 2 := by ring
  have h3 : L + 1 ≤ (μ + nm + 1) ^ 2 := by
    calc L + 1 ≤ μ + nm + 1 := by omega
      _ ≤ (μ + nm + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

theorem lin_bound {L μ nm : ℕ} (hL : L ≤ μ) : L + 1 ≤ (μ + nm + 1) ^ 2 :=
  calc L + 1 ≤ μ + nm + 1 := by omega
    _ ≤ (μ + nm + 1) ^ 2 := Nat.le_self_pow (by norm_num) _

/-- **The step `supp` meets its specification.** -/
theorem suppStep_ok : StepOK μI nmI ValidI GoodI CaseSupp suppStep 20000 2 := by
  intro I hI hcase
  have hF := hI.1
  obtain ⟨-, hc, hb, hP, hs⟩ := hI
  obtain ⟨r, k, hf⟩ : ∃ r k, findDang I = some (r, k) := by
    apply findDang_exists
    unfold CaseSupp Frame.Cubic at hcase
    push Not at hcase
    obtain ⟨d, hd, hdd⟩ := hcase
    rw [frameI_vs hF] at hd
    rw [frameI_mate hF] at hdd
    obtain ⟨r, hr, hrv⟩ := mem_vsI.mp hd
    refine ⟨r, hr, d.2, ?_⟩
    rw [VR.dang_iff, ← mateI_of_mem hF.nodup hr, show (r.v, d.2) = d from Prod.ext hrv rfl]
    exact hdd
  obtain ⟨hr, hdang⟩ := findDang_some hf
  have hv : r.v ∈ (frameI I).vs := by rw [frameI_vs hF]; exact mem_vsI.mpr ⟨r, hr, rfl⟩
  have hk : (frameI I).mate (r.v, k) = (r.v, k) := by
    rw [frameI_mate hF, mateI_of_mem hF.nodup hr]; exact (VR.dang_iff r k).mp hdang
  have hM₁ : (frameI I).mate (r.v, k + 1) = ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi) := by
    rw [frameI_mate hF, mateI_of_mem hF.nodup hr]
  have hM₂ : (frameI I).mate (r.v, k + 2) = ((r.dr (k + 2)).mv, (r.dr (k + 2)).mi) := by
    rw [frameI_mate hF, mateI_of_mem hF.nodup hr]
  have hlen := length_le_μI hF
  by_cases huw : (r.dr (k + 1)).mv = (r.dr (k + 2)).mv
  · -- the base case: no recursive call
    refine ⟨[], by simp, by simp, by simp, fun rec _ => ?_⟩
    have hval : (suppStep rec I).val =
        outBaseI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi (r.dr (k + 2)).mi := by
      simp [suppStep, hf, huw]
    have hcost : (suppStep rec I).cost = I.length + 1 + 1000 * (I.length + 1) := by
      simp [suppStep, hf, huw]
    refine ⟨?_, ?_⟩
    · rw [hval, outBaseI_eq hF]
      exact outBase hP hc hb hv hk hM₁ (by rw [hM₂, huw]) hs
    · rw [hcost]
      have := lin_bound (nm := nmI I) hlen
      simp only [List.map_nil, List.sum_nil, add_zero]
      omega
  have h : (frameI I).SuppHyp r.v k ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi)
      ((r.dr (k + 2)).mv, (r.dr (k + 2)).mi) := ⟨hv, hk, hM₁, hM₂, huw⟩
  have hL := pathChainI_eq hF r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi
  have hμ1 := one_le_μI hF h
  by_cases hodd : HasOddDigon (pathChain (frameI I) (presI I) r.v k (r.dr (k + 1)).mv
    (r.dr (k + 1)).mi)
  · -- case A
    have hb' : hasOddB (pathChainI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi) = true := by
      rw [hL]; exact (hasOddB_iff _).mpr hodd
    set J := suppAI I r.v (r.dr (k + 1)).mv (r.dr (k + 1)).mi (r.dr (k + 2)).mv
      (r.dr (k + 2)).mi (nuI I (r.v, k))
      (chainParity (pathChainI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi)) with hJ
    have hμJ := μI_suppAI hF h (nuI I (r.v, k))
      (chainParity (pathChainI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi))
    rw [← hJ] at hμJ
    refine ⟨[J], ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [List.mem_singleton] at hy
      subst hy
      refine ⟨?_, by omega, ?_⟩
      · rw [hJ, hL]; exact validI_suppAI hF h ⟨hF, hc, hb, hP, hs⟩ hodd
      · have := nmI_suppAI hF h (chainParity (pathChainI I r.v k (r.dr (k + 1)).mv
          (r.dr (k + 1)).mi))
        rw [← hJ] at this
        omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.length_cons, List.length_nil]; omega
    · intro rec hrec
      have hg := hrec J (List.mem_singleton_self _)
      have hval : (suppStep rec I).val = outAI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi
          (r.dr (k + 2)).mv (r.dr (k + 2)).mi
          (pathChainI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi) (rec J).val := by
        simp [suppStep, hf, huw, hb', hJ]
      have hcost : (suppStep rec I).cost = I.length + 1 + (40 * (I.length + 1) +
          (40 * (I.length + 1) + ((rec J).cost + suppCost I (rec J).val))) := by
        simp [suppStep, hf, huw, hb', hJ]
      refine ⟨?_, ?_⟩
      · rw [hval]
        have h1 : HHI J = HH ((frameI I).suppress h true)
            (presA (presI I) (nuI I (r.v, k)) ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi)
              ((r.dr (k + 2)).mv, (r.dr (k + 2)).mi)
              (chainParity (pathChain (frameI I) (presI I) r.v k (r.dr (k + 1)).mv
                (r.dr (k + 1)).mi))) := by
          rw [hJ, HHI_suppAI hF h, hL]
        have hg' : OutECD (HH ((frameI I).suppress h true)
            (presA (presI I) (nuI I (r.v, k)) ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi)
              ((r.dr (k + 2)).mv, (r.dr (k + 2)).mi)
              (chainParity (pathChain (frameI I) (presI I) r.v k (r.dr (k + 1)).mv
                (r.dr (k + 1)).mi)))) (rec J).val := by
          have := hg
          unfold GoodI at this
          rw [h1] at this
          exact this
        have := outA hP h hodd hg'
        unfold outAI
        rw [hL]
        exact this
      · rw [hcost]
        have ht := hg.total_le
        have := cost_bound (S := ((rec J).val.map List.length).sum) (L := I.length)
          (μ := μI I) (nm := nmI I) (by omega) hlen
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        unfold suppCost
        omega
  · -- case B
    have hb' : hasOddB (pathChainI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi) = false := by
      rw [hL]
      cases h' : hasOddB (pathChain (frameI I) (presI I) r.v k (r.dr (k + 1)).mv
        (r.dr (k + 1)).mi)
      · rfl
      · exact absurd ((hasOddB_iff _).mp h') hodd
    set J := suppBI I r.v (r.dr (k + 1)).mv (r.dr (k + 1)).mi (r.dr (k + 2)).mv
      (r.dr (k + 2)).mi (nuI I ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi)) (tauI I r.v k) with hJ
    have hμJ := μI_suppBI hF h (nuI I ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi)) (tauI I r.v k)
    rw [← hJ] at hμJ
    refine ⟨[J], ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [List.mem_singleton] at hy
      subst hy
      refine ⟨validI_suppBI hF h ⟨hF, hc, hb, hP, hs⟩ hodd, by omega, ?_⟩
      have := nmI_suppBI hF h (tauI I r.v k)
      rw [← hJ] at this
      omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.length_cons, List.length_nil]; omega
    · intro rec hrec
      have hg := hrec J (List.mem_singleton_self _)
      have hval : (suppStep rec I).val = outBI I r.v k (r.dr (k + 1)).mv (r.dr (k + 1)).mi
          (r.dr (k + 2)).mv (r.dr (k + 2)).mi (rec J).val := by
        simp [suppStep, hf, huw, hb', hJ]
      have hcost : (suppStep rec I).cost = I.length + 1 + (40 * (I.length + 1) +
          (40 * (I.length + 1) + ((rec J).cost + suppCost I (rec J).val))) := by
        simp [suppStep, hf, huw, hb', hJ]
      refine ⟨?_, ?_⟩
      · rw [hval]
        have hg' : OutECD (HH ((frameI I).suppress h false)
            (presB (presI I) ((r.dr (k + 1)).mv, (r.dr (k + 1)).mi)
              ((r.dr (k + 2)).mv, (r.dr (k + 2)).mi) ((presI I).τ r.v k))) (rec J).val := by
          have := hg
          unfold GoodI at this
          rw [hJ, HHI_suppBI hF h] at this
          exact this
        exact outB hP h hodd hg'
      · rw [hcost]
        have ht := hg.total_le
        have := cost_bound (S := ((rec J).val.map List.length).sum) (L := I.length)
          (μ := μI I) (nm := nmI I) (by omega) hlen
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        unfold suppCost
        omega

/-- **The step `theta` meets its specification.** -/
theorem thetaStep_ok : StepOK μI nmI ValidI GoodI CaseTheta thetaStep 1000 1 := by
  intro I hI hcase
  obtain ⟨hcub, -, hM, hcard⟩ := hcase
  have hF := hI.1
  obtain ⟨-, -, -, hP, hs⟩ := hI
  have hlen : I.length = 2 := by rw [← card_vsI hF.nodup, ← frameI_vs hF]; exact hcard
  match I, hF, hcub, hM, hP, hs, hlen with
  | [r₁, r₂], hF, hcub, hM, hP, hs, _ =>
    refine ⟨[], by simp, by simp, by simp, fun rec _ => ⟨?_, ?_⟩⟩
    · show OutECD (HHI [r₁, r₂]) (thetaOutI r₁ r₂)
      have hnd := hF.nodup
      have h₁ : r₁ ∈ [r₁, r₂] := by simp
      have h₂ : r₂ ∈ [r₁, r₂] := by simp
      have huv : r₁.v ≠ r₂.v := by simpa using hnd
      have hvs : (frameI [r₁, r₂]).vs = {r₁.v, r₂.v} := by
        rw [frameI_vs hF]; ext x; simp [vsI]
      have := outTheta (frameI [r₁, r₂]) (presI [r₁, r₂]) hcub hP huv hvs hM hs
      have heq : thetaOut (presI [r₁, r₂]) r₁.v r₂.v
          (fun i ↦ ((frameI [r₁, r₂]).mate (r₁.v, i)).2) = thetaOutI r₁ r₂ := by
        simp only [thetaOut, thetaOutI, presI, frameI_mate hF, mateI_of_mem hnd h₁,
          nuI_of_mem hnd h₁, tauI_of_mem hnd h₁, tauI_of_mem hnd h₂, VR.dr_zero, VR.dr_one,
          VR.dr_two, VR.tau_zero, VR.tau_one, VR.tau_two]
      rw [heq] at this
      exact this
    · show 1000 ≤ 1000 * (μI [r₁, r₂] + nmI [r₁, r₂] + 1) ^ 1 + 0
      have : 1 ≤ μI [r₁, r₂] + nmI [r₁, r₂] + 1 := by omega
      simp only [pow_one, add_zero]
      omega

end GraphPuzzles.EvenCycles.Algo.Supp
