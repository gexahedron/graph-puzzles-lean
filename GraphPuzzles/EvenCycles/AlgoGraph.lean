module

public import GraphPuzzles.EvenCycles.AlgoCost
public import CDCLean.NashWilliams

@[expose] public section

/-!
# Reachability in encoded multigraphs, with a cost bound

A set of edges is given to the programs as the list of its pairs of ends
`(end₀, end₁) ∈ ℕ × ℕ`; vertex sets are bit vectors. `closureT ps N R` performs `N` passes
over the list; a pass adds both ends of every edge with an end in the current set. After `n`
passes from `{u}` the set is exactly the set of vertices reachable from `u` in the support
graph of the edge set (`closureV_spec`): a path has fewer than `n` edges, and each pass
advances one edge along it.

The specification is stated for a `CDCLean.FiniteGraph (Fin n) E` and a `Finset E`, in the
language of cdc_lean (`ReachableIn`, `Connects`, `supportGraph`), which is the language of
the tree-packing argument used in Lemma 7.2.
-/

-- Use the simplified test when splitting on the result of a `Timed` computation.
set_option backward.split false

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean

/-! ### One pass -/

/-- Add both ends of `p` if one of them is in `R` (pure form). -/
def passStepV (R : ℕ) (p : ℕ × ℕ) : ℕ :=
  if R.testBit p.1 || R.testBit p.2 then R ||| 2 ^ p.1 ||| 2 ^ p.2 else R

/-- Add both ends of `p` if one of them is in `R`. -/
def passStep (R : ℕ) (p : ℕ × ℕ) : Timed ℕ := do
  let a ← ttest R p.1
  let b ← ttest R p.2
  if a || b then
    let x ← tsingle p.1
    let y ← tsingle p.2
    let R₁ ← tor R x
    tor R₁ y
  else pure R

theorem val_passStep (R : ℕ) (p : ℕ × ℕ) : (passStep R p).val = passStepV R p := by
  unfold passStep passStepV
  simp only [val_bind, val_ttest]
  split <;> rfl

/-- One pass over the edge list. -/
def passT (ps : List (ℕ × ℕ)) (R : ℕ) : Timed ℕ := tfold passStep R ps

/-- One pass (pure form). -/
def passV (ps : List (ℕ × ℕ)) (R : ℕ) : ℕ := ps.foldl passStepV R

theorem val_passT (ps : List (ℕ × ℕ)) (R : ℕ) : (passT ps R).val = passV ps R := by
  unfold passT passV; rw [val_tfold]; simp only [val_passStep]

/-- `N` passes. -/
def closureT (ps : List (ℕ × ℕ)) (N R : ℕ) : Timed ℕ := titer (passT ps) N R

/-- `N` passes (pure form). -/
def closureV (ps : List (ℕ × ℕ)) (N R : ℕ) : ℕ := (passV ps)^[N] R

theorem val_closureT (ps : List (ℕ × ℕ)) (N R : ℕ) : (closureT ps N R).val = closureV ps N R := by
  unfold closureT closureV; rw [val_titer]; simp only [val_passT]

/-! ### Monotonicity and the two inclusions -/

theorem testBit_or_two_pow (R a x : ℕ) : (R ||| 2 ^ a).testBit x = (R.testBit x || decide (a = x)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem passStepV_mono {R x : ℕ} (p : ℕ × ℕ) (h : R.testBit x) : (passStepV R p).testBit x := by
  unfold passStepV; split
  · simp [h]
  · exact h

theorem passV_mono {R x : ℕ} (ps : List (ℕ × ℕ)) (h : R.testBit x) : (passV ps R).testBit x := by
  induction ps generalizing R with
  | nil => exact h
  | cons p ps ih => exact ih (passStepV_mono p h)

theorem closureV_mono {R x : ℕ} (ps : List (ℕ × ℕ)) (N : ℕ) (h : R.testBit x) :
    (closureV ps N R).testBit x := by
  induction N generalizing R with
  | zero => exact h
  | succ N ih =>
    unfold closureV; rw [Function.iterate_succ_apply]; exact ih (passV_mono ps h)

/-- A pass adds the other end of every listed edge with an end in the set. -/
theorem passV_adj {R a b : ℕ} (ps : List (ℕ × ℕ)) (hab : (a, b) ∈ ps ∨ (b, a) ∈ ps)
    (ha : R.testBit a) : (passV ps R).testBit b := by
  induction ps generalizing R with
  | nil => simp at hab
  | cons p ps ih =>
    unfold passV; rw [List.foldl_cons]
    rcases hab with hab | hab <;> rcases List.mem_cons.mp hab with rfl | hmem
    · apply passV_mono
      unfold passStepV; simp [ha]
    · exact ih (Or.inl hmem) (passStepV_mono _ ha)
    · apply passV_mono
      unfold passStepV; simp [ha]
    · exact ih (Or.inr hmem) (passStepV_mono _ ha)

variable {n : ℕ} {E : Type*} [Fintype E]

/-- The pair of ends of an edge, as natural numbers. -/
def endPair (G : FiniteGraph (Fin n) E) (e : E) : ℕ × ℕ := ((G.endAt e 0 : ℕ), (G.endAt e 1 : ℕ))

/-- `ps` lists exactly the pairs of ends of the edges of `S`. -/
def Lists (G : FiniteGraph (Fin n) E) (S : Finset E) (ps : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ ps, ∃ e ∈ S, p = endPair G e) ∧ ∀ e ∈ S, endPair G e ∈ ps

/-- Every bit of `R` is a vertex reachable from `u`. -/
def Good (G : FiniteGraph (Fin n) E) (S : Finset E) (u : Fin n) (R : ℕ) : Prop :=
  ∀ x, R.testBit x → ∃ hx : x < n, G.ReachableIn S u ⟨x, hx⟩

theorem good_single (G : FiniteGraph (Fin n) E) (S : Finset E) (u : Fin n) :
    Good G S u (2 ^ (u : ℕ)) := by
  intro x hx
  rw [Nat.testBit_two_pow] at hx
  simp only [decide_eq_true_eq] at hx
  subst hx
  exact ⟨u.2, SimpleGraph.Reachable.refl _⟩

theorem reach_of_pair (G : FiniteGraph (Fin n) E) (S : Finset E) {e : E} (he : e ∈ S) :
    G.ReachableIn S (G.endAt e 0) (G.endAt e 1) := by
  apply SimpleGraph.Adj.reachable
  rw [G.supportGraph_adj_iff]
  exact ⟨G.loopless e, e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem good_passStepV (G : FiniteGraph (Fin n) E) (S : Finset E) (u : Fin n) {R : ℕ}
    (hR : Good G S u R) {p : ℕ × ℕ} (hp : ∃ e ∈ S, p = endPair G e) :
    Good G S u (passStepV R p) := by
  obtain ⟨e, he, rfl⟩ := hp
  unfold passStepV
  split
  · next hbit =>
    have hre := reach_of_pair G S he
    -- one of the ends is in `R`, hence reachable; so both are
    have hboth : G.ReachableIn S u (G.endAt e 0) ∧ G.ReachableIn S u (G.endAt e 1) := by
      rcases Bool.or_eq_true_iff.mp hbit with h | h
      · obtain ⟨_, hr⟩ := hR _ h
        exact ⟨hr, hr.trans hre⟩
      · obtain ⟨_, hr⟩ := hR _ h
        exact ⟨hr.trans hre.symm, hr⟩
    intro x hx
    simp only [testBit_or_two_pow, Bool.or_eq_true, decide_eq_true_eq, endPair] at hx
    rcases hx with (hx | rfl) | rfl
    · exact hR x hx
    · exact ⟨(G.endAt e 0).2, hboth.1⟩
    · exact ⟨(G.endAt e 1).2, hboth.2⟩
  · exact hR

theorem good_passV (G : FiniteGraph (Fin n) E) (S : Finset E) (u : Fin n) (ps : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, ∃ e ∈ S, p = endPair G e) {R : ℕ} (hR : Good G S u R) :
    Good G S u (passV ps R) := by
  induction ps generalizing R with
  | nil => exact hR
  | cons p ps ih =>
    exact ih (fun q hq => hps q (by simp [hq])) (good_passStepV G S u hR (hps p (by simp)))

theorem good_closureV (G : FiniteGraph (Fin n) E) (S : Finset E) (u : Fin n)
    (ps : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, ∃ e ∈ S, p = endPair G e) (N : ℕ) {R : ℕ}
    (hR : Good G S u R) : Good G S u (closureV ps N R) := by
  induction N generalizing R with
  | zero => exact hR
  | succ N ih =>
    unfold closureV; rw [Function.iterate_succ_apply]; exact ih (good_passV G S u ps hps hR)

/-- Along a walk of length `≤ N`, `N` passes reach the end. -/
theorem closureV_walk (G : FiniteGraph (Fin n) E) (S : Finset E) (ps : List (ℕ × ℕ))
    (hps : ∀ e ∈ S, endPair G e ∈ ps) {u v : Fin n} (w : (G.supportGraph S).Walk u v) :
    ∀ N R, w.length ≤ N → R.testBit u → (closureV ps N R).testBit v := by
  induction w with
  | nil => intro N R _ h; exact closureV_mono ps N h
  | @cons a x b hadj w ih =>
    intro N R hN h
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    unfold closureV; rw [Function.iterate_succ_apply]
    apply ih N _ (by simp at hN; omega)
    rw [G.supportGraph_adj_iff] at hadj
    obtain ⟨-, e, he, hends⟩ := hadj
    have hmem := hps e he
    apply passV_adj ps _ h
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; simpa [endPair, h0, h1] using hmem
    · right; simpa [endPair, h0, h1] using hmem

/-- **Specification of reachability**: after `n` passes from `{u}` the set is the set of
vertices reachable from `u`, and has no bit beyond `n`. -/
theorem closureV_spec (G : FiniteGraph (Fin n) E) (S : Finset E) (ps : List (ℕ × ℕ))
    (hps : Lists G S ps) (u : Fin n) :
    (∀ v : Fin n, (closureV ps n (2 ^ (u : ℕ))).testBit v ↔ G.ReachableIn S u v) ∧
      ∀ x, (closureV ps n (2 ^ (u : ℕ))).testBit x → x < n := by
  have hgood := good_closureV G S u ps hps.1 n (good_single G S u)
  refine ⟨fun v => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => (hgood x hx).1⟩
  · obtain ⟨_, hr⟩ := hgood v h
    exact hr
  · obtain ⟨p, hp⟩ := h.exists_isPath
    apply closureV_walk G S ps hps.2 p n _ _ (by simp)
    have := hp.length_lt
    simp at this
    omega

theorem closureV_lt (G : FiniteGraph (Fin n) E) (S : Finset E) (ps : List (ℕ × ℕ))
    (hps : Lists G S ps) (u : Fin n) : closureV ps n (2 ^ (u : ℕ)) < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun x hx => by
    by_contra h
    have := (closureV_spec G S ps hps u).2 x (by simpa using h)
    omega

/-! ### Cost -/

theorem passStepV_lt {R : ℕ} {p : ℕ × ℕ} {w : ℕ} (hR : R < 2 ^ w) (h1 : p.1 < w) (h2 : p.2 < w) :
    passStepV R p < 2 ^ w := by
  unfold passStepV; split
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hR (Nat.pow_lt_pow_right (by omega) h1))
      (Nat.pow_lt_pow_right (by omega) h2)
  · exact hR

theorem cost_passStep_le {R : ℕ} {p : ℕ × ℕ} {w : ℕ} (hR : R < 2 ^ w) (h1 : p.1 < w)
    (h2 : p.2 < w) : (passStep R p).cost ≤ 8 * w := by
  have hw : 1 ≤ w := by omega
  have hb := bitLen_le_of_lt_two_pow hR hw
  have hx : 2 ^ p.1 < 2 ^ w := Nat.pow_lt_pow_right (by omega) h1
  have hy : 2 ^ p.2 < 2 ^ w := Nat.pow_lt_pow_right (by omega) h2
  have hb1 := bitLen_le_of_lt_two_pow hx hw
  have hb2 := bitLen_le_of_lt_two_pow hy hw
  have hb3 := bitLen_le_of_lt_two_pow (Nat.or_lt_two_pow hR hx) hw
  unfold passStep
  simp only [cost_bind, cost_ttest, val_ttest]
  split
  · simp only [cost_bind, cost_tsingle, val_tsingle, cost_tor, val_tor]; omega
  · simp only [cost_pure]; omega

theorem passV_lt (ps : List (ℕ × ℕ)) (w : ℕ) (hps : ∀ p ∈ ps, p.1 < w ∧ p.2 < w) {R : ℕ}
    (hR : R < 2 ^ w) : passV ps R < 2 ^ w := by
  induction ps generalizing R with
  | nil => exact hR
  | cons p ps ih =>
    exact ih (fun q hq => hps q (by simp [hq]))
      (passStepV_lt hR (hps p (by simp)).1 (hps p (by simp)).2)

theorem closureV_lt_of (ps : List (ℕ × ℕ)) (w N : ℕ) (hps : ∀ p ∈ ps, p.1 < w ∧ p.2 < w)
    {R : ℕ} (hR : R < 2 ^ w) : closureV ps N R < 2 ^ w := by
  induction N generalizing R with
  | zero => exact hR
  | succ N ih =>
    unfold closureV; rw [Function.iterate_succ_apply]; exact ih (passV_lt ps w hps hR)

theorem cost_passT_le (ps : List (ℕ × ℕ)) (w : ℕ) (hps : ∀ p ∈ ps, p.1 < w ∧ p.2 < w) {R : ℕ}
    (hR : R < 2 ^ w) : (passT ps R).cost ≤ ps.length * (8 * w + 1) := by
  unfold passT
  apply cost_tfold_le passStep (fun R => R < 2 ^ w)
  · intro R hR p hp
    rw [val_passStep]; exact passStepV_lt hR (hps p hp).1 (hps p hp).2
  · intro R hR p hp
    exact cost_passStep_le hR (hps p hp).1 (hps p hp).2
  · exact hR

theorem cost_closureT_le (ps : List (ℕ × ℕ)) (w N : ℕ) (hps : ∀ p ∈ ps, p.1 < w ∧ p.2 < w)
    {R : ℕ} (hR : R < 2 ^ w) : (closureT ps N R).cost ≤ N * (ps.length * (8 * w + 1) + 1) := by
  unfold closureT
  apply cost_titer_le (passT ps) (fun R => R < 2 ^ w)
  · intro R hR; rw [val_passT]; exact passV_lt ps w hps hR
  · intro R hR; exact cost_passT_le ps w hps hR
  · exact hR

/-! ### Derived tests -/

/-- The set of vertices reachable from `u` (with `n` passes). -/
def reachFromT (ps : List (ℕ × ℕ)) (n u : ℕ) : Timed ℕ := do
  let s ← tsingle u
  closureT ps n s

theorem val_reachFromT (ps : List (ℕ × ℕ)) (n u : ℕ) :
    (reachFromT ps n u).val = closureV ps n (2 ^ u) := by
  unfold reachFromT; simp [val_closureT]

theorem cost_reachFromT_le (ps : List (ℕ × ℕ)) (n u : ℕ) (hu : u < n)
    (hps : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) :
    (reachFromT ps n u).cost ≤ n * (ps.length * (8 * n + 1) + 1) + n := by
  unfold reachFromT
  simp only [cost_bind, cost_tsingle, val_tsingle]
  have := cost_closureT_le ps n n hps (R := 2 ^ u) (Nat.pow_lt_pow_right (by omega) hu)
  omega

/-- Is `v` reachable from `u`? -/
def reachB (ps : List (ℕ × ℕ)) (n u v : ℕ) : Timed Bool := do
  let R ← reachFromT ps n u
  ttest R v

theorem val_reachB (G : FiniteGraph (Fin n) E) (S : Finset E) (ps : List (ℕ × ℕ))
    (hps : Lists G S ps) (u v : Fin n) : (reachB ps n u v).val = true ↔ G.ReachableIn S u v := by
  unfold reachB
  simp only [val_bind, val_reachFromT, val_ttest]
  exact (closureV_spec G S ps hps u).1 v

theorem cost_reachB_le (ps : List (ℕ × ℕ)) (n u v : ℕ) (hu : u < n)
    (hps : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) :
    (reachB ps n u v).cost ≤ n * (ps.length * (8 * n + 1) + 1) + 2 * n := by
  unfold reachB
  simp only [cost_bind, cost_ttest]
  have h1 := cost_reachFromT_le ps n u hu hps
  have h2 : bitLen (reachFromT ps n u).val ≤ n := by
    rw [val_reachFromT]
    exact bitLen_le_of_lt_two_pow
      (closureV_lt_of ps n n hps (Nat.pow_lt_pow_right (by omega) hu)) (by omega)
  omega

/-- The vector `2 ^ n - 1` of `n` ones. -/
def tfull (n : ℕ) : Timed ℕ := charge (n + 1) (2 ^ n - 1)

@[simp] theorem val_tfull (n : ℕ) : (tfull n).val = 2 ^ n - 1 := rfl
@[simp] theorem cost_tfull (n : ℕ) : (tfull n).cost = n + 1 := rfl

theorem eq_full_iff {R n : ℕ} (hR : R < 2 ^ n) : R = 2 ^ n - 1 ↔ ∀ x < n, R.testBit x := by
  constructor
  · rintro rfl x hx
    rw [Nat.testBit_two_pow_sub_one]; simpa using hx
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hx : x < n
    · simp [h x hx, hx]
    · simp only [hx, decide_false]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hR (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Does the edge set connect all `n` vertices? -/
def connectsT (ps : List (ℕ × ℕ)) (n : ℕ) : Timed Bool := do
  let R ← reachFromT ps n 0
  let F ← tfull n
  teqb R F

theorem val_connectsT (G : FiniteGraph (Fin n) E) (S : Finset E) (ps : List (ℕ × ℕ))
    (hps : Lists G S ps) (hn : 0 < n) : (connectsT ps n).val = true ↔ G.Connects S := by
  unfold connectsT
  simp only [val_bind, val_reachFromT, val_tfull, val_teqb, beq_iff_eq]
  have hspec := closureV_spec G S ps hps ⟨0, hn⟩
  have hlt := closureV_lt G S ps hps ⟨0, hn⟩
  simp only at hspec hlt
  rw [eq_full_iff hlt]
  constructor
  · intro h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine { preconnected := ?_ }
    intro a b
    have ha := (hspec.1 a).mp (h a a.2)
    have hb := (hspec.1 b).mp (h b b.2)
    exact ha.symm.trans hb
  · intro h x hx
    exact (hspec.1 ⟨x, hx⟩).mpr (h.preconnected _ _)

end GraphPuzzles.EvenCycles.Algo
