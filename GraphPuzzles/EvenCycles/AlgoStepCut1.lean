module

public import GraphPuzzles.EvenCycles.AlgoRec3
public import GraphPuzzles.EvenCycles.AlgoGraph

@[expose] public section

/-!
# Lemma 3.1 step, part 1: reachability inside an instance

Tools for the `2`-edge-cut test and the cut step of Theorem 1.3.

* `bitsB W R`: the bits of `R` below `W`; `iter_fix`: an inflationary map on bit vectors
  below `2 ^ W` is stable after `W` iterations.
* `cloV ps W u = closureV ps W (2 ^ u)` (`AlgoGraph`): `W` passes over the edge list `ps` from
  `{u}`. When all entries of `ps` are `< W`, it contains `u`, is closed under the edges of
  `ps` (`cloV_closed`) and lies in every closed set containing `u` (`cloV_sub`).
* `epairs I keep`: the pairs of ends `(v, mate v)` of the non-dangling darts of the records of
  `I` selected by `keep`; `mem_epairs_iff` reads it in the frame `frameI I`.
* `tfirst`: the first element of a list passing a charged test.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Pres Timed

open scoped BigOperators

/-! ### Bit vectors -/

/-- The bits of `R` below `W`. -/
def bitsB (W R : ℕ) : Finset ℕ := (Finset.range W).filter fun x => R.testBit x = true

theorem mem_bitsB {W R x : ℕ} : x ∈ bitsB W R ↔ x < W ∧ R.testBit x = true := by
  simp [bitsB]

theorem testBit_eq_false_of_lt {R W x : ℕ} (hR : R < 2 ^ W) (hx : W ≤ x) : R.testBit x = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega) hx))

theorem lt_of_testBit {R W x : ℕ} (hR : R < 2 ^ W) (h : R.testBit x = true) : x < W := by
  by_contra hx
  rw [testBit_eq_false_of_lt hR (by omega)] at h
  exact Bool.false_ne_true h

theorem eq_of_bitsB {W R S : ℕ} (hR : R < 2 ^ W) (hS : S < 2 ^ W) (h : bitsB W R = bitsB W S) :
    R = S := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < W
  · have h1 : x ∈ bitsB W R ↔ x ∈ bitsB W S := by rw [h]
    simp only [mem_bitsB, hx, true_and] at h1
    cases hr : R.testBit x <;> cases hs : S.testBit x <;> simp_all
  · rw [testBit_eq_false_of_lt hR (by omega), testBit_eq_false_of_lt hS (by omega)]

theorem card_bitsB_le (W R : ℕ) : (bitsB W R).card ≤ W := by
  have := Finset.card_filter_le (Finset.range W) fun x => R.testBit x = true
  simpa [bitsB] using this

/-- An inflationary map on bit vectors below `2 ^ W` is stable after `W` iterations. -/
theorem iter_fix (W : ℕ) (f : ℕ → ℕ) (hlt : ∀ R, R < 2 ^ W → f R < 2 ^ W)
    (hmono : ∀ R x, R.testBit x = true → (f R).testBit x = true) {R : ℕ} (hR : R < 2 ^ W) :
    f (f^[W] R) = f^[W] R := by
  have hlt' : ∀ k, f^[k] R < 2 ^ W := by
    intro k; induction k with
    | zero => exact hR
    | succ k ih => rw [Function.iterate_succ_apply']; exact hlt _ ih
  have hsub : ∀ S, bitsB W S ⊆ bitsB W (f S) := by
    intro S x hx
    rw [mem_bitsB] at hx ⊢
    exact ⟨hx.1, hmono S x hx.2⟩
  have hstep : ∃ k ≤ W, f^[k + 1] R = f^[k] R := by
    by_contra hc
    push Not at hc
    have hgrow : ∀ k ≤ W + 1, k ≤ (bitsB W (f^[k] R)).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have hne := hc k (by omega)
        have hs : bitsB W (f^[k] R) ⊆ bitsB W (f^[k + 1] R) := by
          rw [Function.iterate_succ_apply']; exact hsub _
        have hss : bitsB W (f^[k] R) ⊂ bitsB W (f^[k + 1] R) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun h => hne ?_⟩
          exact eq_of_bitsB (hlt' _) (hlt' _) h.symm
        have := Finset.card_lt_card hss
        omega
    have := hgrow (W + 1) le_rfl
    have := card_bitsB_le W (f^[W + 1] R)
    omega
  obtain ⟨k, hk, hfix⟩ := hstep
  have hall : ∀ m, f^[k + m] R = f^[k] R := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' f k,
        hfix]
  obtain ⟨m, rfl⟩ : ∃ m, W = k + m := ⟨W - k, by omega⟩
  rw [← Function.iterate_succ_apply' f, show (k + m).succ = k + (m + 1) by omega, hall, hall]

/-! ### Closure -/

/-- `W` passes over `ps` from `{u}`. -/
def cloV (ps : List (ℕ × ℕ)) (W u : ℕ) : ℕ := closureV ps W (2 ^ u)

section Clo

variable {ps : List (ℕ × ℕ)} {W u : ℕ} (hps : ∀ p ∈ ps, p.1 < W ∧ p.2 < W) (hu : u < W)

include hps hu

theorem cloV_lt : cloV ps W u < 2 ^ W :=
  closureV_lt_of ps W W hps (Nat.pow_lt_pow_right (by omega) hu)

omit hps hu in
theorem cloV_self : (cloV ps W u).testBit u = true := by
  apply closureV_mono
  rw [Nat.testBit_two_pow_self]

theorem cloV_fix : passV ps (cloV ps W u) = cloV ps W u :=
  iter_fix W (passV ps) (fun R hR => passV_lt ps W hps hR) (fun R x h => passV_mono ps h)
    (Nat.pow_lt_pow_right (by omega) hu)

/-- The closure is closed under the edges of `ps`. -/
theorem cloV_closed {x y : ℕ} (hxy : (x, y) ∈ ps ∨ (y, x) ∈ ps)
    (hx : (cloV ps W u).testBit x = true) : (cloV ps W u).testBit y = true := by
  rw [← cloV_fix hps hu]
  exact passV_adj ps hxy hx

omit hps hu in
/-- The closure lies in every set containing `u` and closed under the edges of `ps`. -/
theorem cloV_sub (S : ℕ → Prop) (hS : S u)
    (hcl : ∀ x y, ((x, y) ∈ ps ∨ (y, x) ∈ ps) → S x → S y) :
    ∀ x, (cloV ps W u).testBit x = true → S x := by
  -- the invariant: every bit is in `S`
  have hstep : ∀ R, (∀ x, R.testBit x = true → S x) → ∀ p ∈ ps,
      ∀ x, (passStepV R p).testBit x = true → S x := by
    intro R hR p hp x hx
    unfold passStepV at hx
    split at hx
    · next hb =>
      have hboth : S p.1 ∧ S p.2 := by
        rcases Bool.or_eq_true_iff.mp hb with h | h
        · have h1 := hR _ h
          exact ⟨h1, hcl p.1 p.2 (Or.inl (by simpa using hp)) h1⟩
        · have h2 := hR _ h
          exact ⟨hcl p.2 p.1 (Or.inr (by simpa using hp)) h2, h2⟩
      simp only [testBit_or_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with (hx | rfl) | rfl
      · exact hR x hx
      · exact hboth.1
      · exact hboth.2
    · exact hR x hx
  have hpass : ∀ R, (∀ x, R.testBit x = true → S x) → ∀ x, (passV ps R).testBit x = true → S x := by
    intro R hR
    unfold passV
    suffices ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p ∈ ps) → ∀ R, (∀ x, R.testBit x = true → S x) →
        ∀ x, (l.foldl passStepV R).testBit x = true → S x from this ps (fun p hp => hp) R hR
    intro l
    induction l with
    | nil => intro _ R hR; exact hR
    | cons p l ih =>
      intro hl R hR
      rw [List.foldl_cons]
      exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
        (hstep R hR p (hl p List.mem_cons_self))
  have hiter : ∀ N R, (∀ x, R.testBit x = true → S x) →
      ∀ x, (closureV ps N R).testBit x = true → S x := by
    intro N
    induction N with
    | zero => intro R hR; exact hR
    | succ N ih =>
      intro R hR
      unfold closureV
      rw [Function.iterate_succ_apply]
      exact ih _ (hpass R hR)
  apply hiter W
  intro x hx
  rw [Nat.testBit_two_pow] at hx
  simp only [decide_eq_true_eq] at hx
  rw [← hx]; exact hS

end Clo

/-! ### Records -/

/-- The three slots. -/
def fin3L : List (Fin 3) := [0, 1, 2]

theorem mem_fin3L (i : Fin 3) : i ∈ fin3L := by fin_cases i <;> simp [fin3L]

/-- The pairs of ends of the non-dangling darts `(r.v, i)` selected by `keep`, which is given
the dart and its mate. -/
def epairs (I : Inst) (keep : Dart ℕ → Dart ℕ → Bool) : List (ℕ × ℕ) :=
  I.flatMap fun r => fin3L.filterMap fun i =>
    if keep (r.v, i) ((r.dr i).mv, (r.dr i).mi) && !r.dang i then some (r.v, (r.dr i).mv)
    else none

theorem mem_epairs {I : Inst} {keep : Dart ℕ → Dart ℕ → Bool} {p : ℕ × ℕ} :
    p ∈ epairs I keep ↔ ∃ r ∈ I, ∃ i : Fin 3, keep (r.v, i) ((r.dr i).mv, (r.dr i).mi) = true ∧
      r.dang i = false ∧ p = (r.v, (r.dr i).mv) := by
  simp only [epairs, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, i, -, hi⟩
    split at hi
    · next h =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨r, hr, i, h.1, h.2, (Option.some.inj hi).symm⟩
    · exact absurd hi (by simp)
  · rintro ⟨r, hr, i, hk, hd, rfl⟩
    exact ⟨r, hr, i, mem_fin3L i, by simp [hk, hd]⟩

theorem length_epairs_le (I : Inst) (keep : Dart ℕ → Dart ℕ → Bool) :
    (epairs I keep).length ≤ 3 * I.length := by
  unfold epairs
  induction I with
  | nil => simp
  | cons r I ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have : (fin3L.filterMap fun i =>
        if keep (r.v, i) ((r.dr i).mv, (r.dr i).mi) && !r.dang i then some (r.v, (r.dr i).mv)
        else none).length ≤ 3 := by
      have := List.length_filterMap_le (fun i : Fin 3 =>
        if keep (r.v, i) ((r.dr i).mv, (r.dr i).mi) && !r.dang i then some (r.v, (r.dr i).mv)
        else none) fin3L
      simpa [fin3L] using this
    omega

theorem v_lt_nmI {I : Inst} {r : VR} (hr : r ∈ I) : r.v < nmI I := by
  have := recMax_le_nmI hr
  have : r.v + 1 ≤ r.recMax := le_max_left _ _
  omega

theorem mv_lt_nmI {I : Inst} {r : VR} (hr : r ∈ I) (i : Fin 3) : (r.dr i).mv < nmI I := by
  have h1 := recMax_le_nmI hr
  have h2 : VR.drMax (r.dr i) ≤ r.recMax := by
    unfold VR.recMax
    fin_cases i
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h3 : (r.dr i).mv + 1 ≤ VR.drMax (r.dr i) := le_max_left _ _
  omega

theorem epairs_lt (I : Inst) (keep : Dart ℕ → Dart ℕ → Bool) :
    ∀ p ∈ epairs I keep, p.1 < nmI I ∧ p.2 < nmI I := by
  intro p hp
  obtain ⟨r, hr, i, -, -, rfl⟩ := mem_epairs.mp hp
  exact ⟨v_lt_nmI hr, mv_lt_nmI hr i⟩

theorem lt_nmI_of_mem {I : Inst} {v : ℕ} (hv : v ∈ vsI I) : v < nmI I := by
  obtain ⟨r, hr, rfl⟩ := mem_vsI.mp hv
  exact v_lt_nmI hr

/-- `epairs` in the frame. -/
theorem mem_epairs_iff {I : Inst} (h : FrameOK I) {keep : Dart ℕ → Dart ℕ → Bool} {x y : ℕ} :
    (x, y) ∈ epairs I keep ↔ ∃ d : Dart ℕ, d.1 ∈ (frameI I).vs ∧
      keep d ((frameI I).mate d) = true ∧ (frameI I).mate d ≠ d ∧ d.1 = x ∧
      ((frameI I).mate d).1 = y := by
  rw [mem_epairs, frameI_vs h, frameI_mate h]
  constructor
  · rintro ⟨r, hr, i, hk, hd, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨(r.v, i), mem_vsI.mpr ⟨r, hr, rfl⟩, ?_, ?_, rfl, ?_⟩
    · rw [mateI_of_mem h.nodup hr]; exact hk
    · rw [mateI_of_mem h.nodup hr]
      intro he
      exact absurd ((VR.dang_iff r i).mpr he) (by simp [hd])
    · rw [mateI_of_mem h.nodup hr]
  · rintro ⟨⟨v, i⟩, hv, hk, hd, rfl, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_vsI.mp hv
    rw [mateI_of_mem h.nodup hr] at hk hd ⊢
    refine ⟨r, hr, i, hk, ?_, rfl⟩
    cases h' : r.dang i
    · rfl
    · exact absurd ((VR.dang_iff r i).mp h') hd

/-- The active darts. -/
def dartsI (I : Inst) : List (Dart ℕ) := I.flatMap fun r => fin3L.map fun i => (r.v, i)

theorem mem_dartsI {I : Inst} {d : Dart ℕ} : d ∈ dartsI I ↔ d.1 ∈ vsI I := by
  simp only [dartsI, List.mem_flatMap, List.mem_map, mem_vsI]
  constructor
  · rintro ⟨r, hr, i, -, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, he⟩; exact ⟨r, hr, d.2, mem_fin3L _, by rw [he]⟩

theorem length_dartsI (I : Inst) : (dartsI I).length = 3 * I.length := by
  unfold dartsI
  induction I with
  | nil => simp
  | cons r I ih => simp [List.flatMap_cons, fin3L]; ring

/-! ### Search -/

/-- The first element of a list passing a charged test; one step per element. (The test and
the search of the rest are each evaluated once: `let` bindings, the rest only when the test
fails.) -/
def tfirst {α : Type} (p : α → Timed Bool) : List α → Timed (Option α)
  | [] => pure none
  | a :: l =>
    let r := p a
    if r.val then ⟨some a, 1 + r.cost⟩ else
      let t := tfirst p l
      ⟨t.val, 1 + r.cost + t.cost⟩

theorem val_tfirst {α : Type} (p : α → Timed Bool) (l : List α) :
    (tfirst p l).val = l.find? fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tfirst, List.find?_cons]
    cases (p a).val <;> simp [ih]

theorem cost_tfirst_le {α : Type} (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tfirst p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tfirst]
  | cons a l ih =>
    have h1 := hc a List.mem_cons_self
    have h2 := ih fun b hb => hc b (List.mem_cons_of_mem _ hb)
    simp only [tfirst, List.length_cons]
    split <;> nlinarith

end GraphPuzzles.EvenCycles.Algo.StepCut
