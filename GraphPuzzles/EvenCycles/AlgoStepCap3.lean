module

public import GraphPuzzles.EvenCycles.AlgoStepCap2

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 3: the walk around `Z` is the Euler tour of `C`

The existential proof of §6 (Cap1–Cap11) runs along an Euler tour `T` of the circuit `C = G[Z]`
(`circOf`, positions `T.Pos`, vertex `wp T p`, arrival dart `αP T p`, departure dart
`δP T (T.next p)`, attachment dart `att T p = (wp T p, κP T p)`). The program `walk` of
AlgoStepCap2 walks around `Z` from `z_a` through the mates of the darts, without `T`; it starts
in one of the two directions. `TourDir T` records a direction (forward along `T`, or backward),
and `walk_eq` says that the walk is the list of the entries `ent D (σ^[i] p₀)`, `i < |Z|`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Frame

/-! ### Iterates of the rotation -/

theorem iter_finRotate_val {m : ℕ} (q : Fin (m + 1)) (i : ℕ) :
    ((finRotate (m + 1))^[i] q).val = (q.val + i) % (m + 1) := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt q.isLt]
  | succ i ih =>
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih, Fin.val_one']
    rw [← Nat.add_mod, ← add_assoc]

theorem iter_finRotate_ne {m k : ℕ} (q : Fin (m + 1)) (hk : 0 < k) (hk' : k < m + 1) :
    (finRotate (m + 1))^[k] q ≠ q := by
  intro h
  have := congrArg Fin.val h
  rw [iter_finRotate_val] at this
  have h2 : (q.val + k) % (m + 1) = (q.val + 0) % (m + 1) := by
    rw [this, add_zero, Nat.mod_eq_of_lt q.isLt]
  have h3 := Nat.ModEq.add_left_cancel' q.val h2
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk', Nat.zero_mod] at h3
  omega

theorem iter_finRotate_per {m : ℕ} (q : Fin (m + 1)) : (finRotate (m + 1))^[m + 1] q = q := by
  apply Fin.ext
  rw [iter_finRotate_val, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]

theorem iter_inj_of {α : Type*} {f : α → α} (hf : Function.Injective f) {N : ℕ}
    (hne : ∀ q k, 0 < k → k < N → f^[k] q ≠ q) (q : α) (i j : ℕ) (hi : i < N) (hj : j < N)
    (h : f^[i] q = f^[j] q) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exfalso
    apply hne q (j - i) (by omega) (by omega)
    apply hf.iterate i
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le, h]
  · rfl
  · exfalso
    apply hne q (i - j) (by omega) (by omega)
    apply hf.iterate j
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le, h]

theorem iter_symm_eq {m : ℕ} (q : Fin (m + 1)) (k : ℕ) :
    (finRotate (m + 1))^[k] ((finRotate (m + 1)).symm^[k] q) = q :=
  Function.LeftInverse.iterate (fun x ↦ Equiv.apply_symm_apply _ x) k q

theorem cont_iff {zs : List ℕ} {x : ℕ} : zs.contains x = true ↔ x ∈ zs.toFinset := by
  simp

section Tour

variable {I : Inst} (hF : FrameOK I) {zs : List ℕ}
  {hcub : (frameI I).Cubic} {hZv : zs.toFinset ⊆ (frameI I).vs}
  {hZc : (frameI I).ICyc zs.toFinset}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)

include hF in
/-- The attachment index at `wp T q` is `κP T q`. -/
theorem attIdx_eq (q : T.Pos) : attIdx I zs (wp T q) = κP T q := by
  have h : ∀ k, zs.contains (mateI I (wp T q, k)).1 = decide (k ≠ κP T q) := by
    intro k
    rw [← frameI_mate hF, Bool.eq_iff_iff, decide_eq_true_iff, cont_iff]
    exact mem_Z_iff T q k
  unfold attIdx
  rw [h 0, h 1]
  generalize κP T q = c
  fin_cases c <;> decide

include hF in
theorem attO_eq (q : T.Pos) : attO I zs (wp T q) = tA T q := by
  rw [attO, attIdx_eq hF T, tA, att, frameI_mate hF]

include hF in
theorem xeOf_eq (q : T.Pos) : xeOf I zs (wp T q) = nuI I (att T q) := by
  rw [xeOf, attIdx_eq hF T, att]

/-- **A direction along the Euler tour**: the successor `σ` (`T.next` or `T.prev`), the arrival
dart `arr` (its departure dart is the third dart `-(arr + κ)`), and the departure dart of `T`
whose edge is the arrival edge (`ρ`). -/
structure TourDir where
  σ : T.Pos → T.Pos
  arr : T.Pos → Fin 3
  ρ : T.Pos → T.Pos
  arr_ne : ∀ q, arr q ≠ κP T q
  mate_dep : ∀ q, (frameI I).mate (wp T q, -(arr q + κP T q)) = (wp T (σ q), arr (σ q))
  ρ_inj : Function.Injective ρ
  arr_dart : ∀ q, (wp T q, arr q) = δP T (ρ q) ∨ (wp T q, arr q) = (frameI I).mate (δP T (ρ q))
  orb : ∀ q (i j : ℕ), i < T.n + 1 → j < T.n + 1 → σ^[i] q = σ^[j] q → i = j
  per : ∀ q, σ^[T.n + 1] q = q

theorem fin3_dep : ∀ a d : Fin 3, -(a + -(a + d)) = d := by decide

theorem fin3_start : ∀ a d : Fin 3, a ≠ d → -(a + d) + 1 = a ∨ -(a + d) + 1 = d := by decide

theorem fin3_b0 : ∀ k : Fin 3, -(k + 1 + k) = k + 2 := by decide

/-- **There is a direction** whose arrival dart at `p₀` is `κ + 1`. -/
theorem exists_dir (p₀ : T.Pos) : ∃ D : TourDir T, D.arr p₀ = κP T p₀ + 1 := by
  have hnext : ∀ q : T.Pos, T.next q = finRotate (T.n + 1) q := fun _ ↦ rfl
  have hprev : ∀ q : T.Pos, T.prev q = (finRotate (T.n + 1)).symm q := fun _ ↦ rfl
  have hnp : ∀ q : T.Pos, T.next (T.prev q) = q := fun q ↦ by
    rw [hnext, hprev, Equiv.apply_symm_apply]
  rcases fin3_start _ _ (ne_αδ T p₀) with h | h
  · -- forward along `T`
    refine ⟨⟨T.next, fun q ↦ (αP T q).2, id, fun q ↦ κP_ne_α T q, fun q ↦ ?_,
      Function.injective_id, fun q ↦ Or.inr (by rw [← αP_eta, αP_eq]; rfl), ?_, ?_⟩, ?_⟩
    · show (frameI I).mate (wp T q, -((αP T q).2 + -((αP T q).2 + (δP T (T.next q)).2))) =
        αP T (T.next q)
      rw [fin3_dep, ← δP_next, ← αP_eq]
    · have e : T.next = ⇑(finRotate (T.n + 1)) := funext hnext
      rw [e]
      exact iter_inj_of (finRotate (T.n + 1)).injective
        (fun q k hk hk' ↦ iter_finRotate_ne q hk hk')
    · intro q
      have e : T.next = ⇑(finRotate (T.n + 1)) := funext hnext
      rw [e, iter_finRotate_per]
    · show (αP T p₀).2 = κP T p₀ + 1
      rw [← h]; rfl
  · -- backward along `T`
    refine ⟨⟨T.prev, fun q ↦ (δP T (T.next q)).2, T.next, fun q ↦ κP_ne_δ T q, fun q ↦ ?_,
      fun a b hab ↦ (finRotate (T.n + 1)).injective hab, fun q ↦ Or.inl (δP_next T q).symm,
      ?_, ?_⟩, ?_⟩
    · show (frameI I).mate (wp T q, -((δP T (T.next q)).2 + -((αP T q).2 + (δP T (T.next q)).2))) =
        (wp T (T.prev q), (δP T (T.next (T.prev q))).2)
      have e1 : -((δP T (T.next q)).2 + -((αP T q).2 + (δP T (T.next q)).2)) = (αP T q).2 := by
        generalize (δP T (T.next q)).2 = d
        generalize (αP T q).2 = a
        revert a d; decide
      rw [e1, ← αP_eta, αP_eq, (frameI I).mate_mate, ← δP_next, hnp]
    · have e : T.prev = ⇑(finRotate (T.n + 1)).symm := funext hprev
      rw [e]
      refine iter_inj_of (finRotate (T.n + 1)).symm.injective (fun q k hk hk' h ↦ ?_)
      have h2 := iter_symm_eq q k
      rw [h] at h2
      exact iter_finRotate_ne q hk hk' h2
    · intro q
      have e : T.prev = ⇑(finRotate (T.n + 1)).symm := funext hprev
      rw [e]
      have h2 := iter_symm_eq q (T.n + 1)
      rw [iter_finRotate_per] at h2
      exact h2
    · show (δP T (T.next p₀)).2 = κP T p₀ + 1
      rw [← h]; rfl

variable {T}

/-- The entry of the walk at the position `q`, in the direction `D`. -/
noncomputable def ent (D : TourDir T) (q : T.Pos) : WE :=
  ⟨wp T q, D.arr q, -(D.arr q + κP T q), κP T q⟩

include hF in
theorem wstep_ent (D : TourDir T) (q : T.Pos) : wstep I zs (ent D q) = ent D (D.σ q) := by
  simp only [wstep, ent]
  rw [← frameI_mate hF, D.mate_dep, attIdx_eq hF T]

include hF in
theorem walkL_ent (D : TourDir T) (m : ℕ) (q : T.Pos) :
    walkL I zs m (ent D q) = (List.range m).map fun i ↦ ent D (D.σ^[i] q) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [walkL, wstep_ent hF D, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

include hF in
/-- **The walk is the tour** (in the direction `D`). -/
theorem walk_eq (hnd : zs.Nodup) (p₀ : T.Pos) (D : TourDir T) (hD : D.arr p₀ = κP T p₀ + 1) :
    walk I zs (wp T p₀) = (List.range (T.n + 1)).map fun i ↦ ent D (D.σ^[i] p₀) := by
  have hl : zs.length = T.n + 1 := by
    rw [card_pos_eq T, List.toFinset_card_of_nodup hnd]
  have hs : wstart I zs (wp T p₀) = ent D p₀ := by
    simp only [wstart, ent, attIdx_eq hF T, hD, fin3_b0]
  rw [walk, hs, hl, walkL_ent hF]

/-- The positions of the walk, as a function on `Fin (T.n + 1)`. -/
theorem orbit_bij (D : TourDir T) (p₀ : T.Pos) :
    Function.Bijective fun i : Fin (T.n + 1) ↦ D.σ^[i.val] p₀ := by
  have hinj : Function.Injective fun i : Fin (T.n + 1) ↦ D.σ^[i.val] p₀ :=
    fun i j h ↦ Fin.ext (D.orb p₀ i j i.isLt j.isLt h)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- Sums along the walk are sums over the positions. -/
theorem sum_orbit {M : Type*} [AddCommMonoid M] (D : TourDir T) (p₀ : T.Pos) (g : T.Pos → M) :
    ∑ i : Fin (T.n + 1), g (D.σ^[i.val] p₀) = ∑ q, g q :=
  Function.Bijective.sum_comp (orbit_bij D p₀) g

/-- The successor of the last position is the first. -/
theorem iter_succ_mod (D : TourDir T) (p₀ : T.Pos) (i : Fin (T.n + 1)) :
    D.σ^[(finRotate (T.n + 1) i).val] p₀ = D.σ (D.σ^[i.val] p₀) := by
  rw [← Function.iterate_succ_apply' D.σ]
  rcases eq_or_ne i (Fin.last T.n) with rfl | h
  · rw [finRotate_last, Fin.val_zero, Fin.val_last, Function.iterate_zero_apply, D.per]
  · rw [coe_finRotate_of_ne_last h]

theorem range_map_eq (N : ℕ) {β : Type*} (f : ℕ → β) :
    (List.range N).map f = (List.finRange N).map fun i ↦ f i.val := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

end Tour

end GraphPuzzles.EvenCycles.Algo.StepCap
