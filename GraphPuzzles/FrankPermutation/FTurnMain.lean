module

public import GraphPuzzles.FrankPermutation.FTurnBasic
public import GraphPuzzles.FrankPermutation.FrankStatementsBridge
public import GraphPuzzles.PfaffianPermutation.VariantMain
public import GraphPuzzles.BergeFulkersonPermutation.DisplayOdd

@[expose] public section

/-!
# Other directions of the rims, and even pairs of orders

`turnGraphStatement`: reversing or exchanging the rims preserves the graph and the standing
assumption. `turnTableStatement`: the table (6) (`fr:turns`). `rangeStatement`: the range (5)
(`fr:range`). `evenStatement`: Lemma 4.2 (`fr:even`).
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FTurn

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation Cover
open PfaffianPermutation.Variant (rot_rev_rot rot_rev noCommon_inv)

variable {n : ℕ}

/-! ### The graph -/

/-- The reversal of the second rim on the vertices. -/
def revV (p : Bool × Fin n) : Bool × Fin n := (p.1, if p.1 then Fin.rev p.2 else p.2)

/-- The reversal of the second rim on the rim edges. -/
def revE (p : Bool × Fin n) : Bool × Fin n :=
  (p.1, if p.1 then Fin.rev (finRotate n p.2) else p.2)

theorem revV_invol : Function.Involutive (revV (n := n)) := by
  rintro ⟨_ | _, i⟩ <;> simp [revV]

theorem revE_invol : Function.Involutive (revE (n := n)) := by
  rintro ⟨_ | _, i⟩
  · rfl
  · change (true, Fin.rev (finRotate n (Fin.rev (finRotate n i)))) = _
    rw [rot_rev_rot, Fin.rev_rev]

/-- Reversing the second rim gives an isomorphic graph. -/
noncomputable def revIso (π : Equiv.Perm (Fin n)) :
    EndpointIso (permGraph (Fin.revPerm * π)) (permGraph π) :=
  Bridge.isoOfJoins revV revV_invol.bijective (Sum.map revE id)
    (Function.Bijective.sumMap revE_invol.bijective Function.bijective_id)
    (by
      rintro (⟨_ | _, i⟩ | i)
      · exact .inl ⟨rfl, rfl⟩
      · refine .inr ⟨rfl, ?_⟩
        change (true, finRotate n (Fin.rev (finRotate n i))) = (true, Fin.rev i)
        rw [rot_rev_rot]
      · refine .inl ⟨rfl, ?_⟩
        change (true, π i) = (true, Fin.rev (Fin.rev (π i)))
        rw [Fin.rev_rev])

theorem noCommon_revB {π : Equiv.Perm (Fin n)} (h : NoCommonAdjacency π) :
    NoCommonAdjacency (Fin.revPerm * π) := fun i ↦
  ⟨fun e ↦ (h i).2 (rot_rev e.symm), fun e ↦ (h i).1 (rot_rev e).symm⟩

theorem mul_rev_eq (π : Equiv.Perm (Fin n)) : π * Fin.revPerm = (Fin.revPerm * π⁻¹)⁻¹ := by
  rw [mul_inv_rev, inv_inv]
  rfl

/-- Reversing or exchanging the rims. -/
theorem turnGraphStatement (h : PairIsoStatement.{0, 0, 0, 0}) : TurnGraphStatement := by
  intro n π π' hπ
  have hB (ρ : Equiv.Perm (Fin n)) : HasPair (permGraph (Fin.revPerm * ρ)) →
      HasPair (permGraph ρ) := (h _ _ _ _ _ _ (revIso ρ)).1
  have hI (ρ : Equiv.Perm (Fin n)) : HasPair (permGraph ρ⁻¹) → HasPair (permGraph ρ) := by
    have := (h _ _ _ _ _ _ (DisplayOdd.swapIso ρ⁻¹)).1
    rwa [inv_inv] at this
  rcases hπ with rfl | rfl | rfl
  · exact ⟨hB π, fun s ↦ ⟨s.1, s.2.1, noCommon_revB s.2.2⟩⟩
  · rw [mul_rev_eq]
    exact ⟨fun p ↦ hI π (hB _ (hI _ p)),
      fun s ↦ ⟨s.1, s.2.1, noCommon_inv (noCommon_revB (noCommon_inv s.2.2))⟩⟩
  · exact ⟨hI π, fun s ↦ ⟨s.1, s.2.1, noCommon_inv s.2.2⟩⟩

/-! ### The table and the range -/

/-- The table (6) (`fr:turns`). -/
theorem turnTableStatement : TurnTableStatement := by
  intro n π _
  have t1 : ∀ u, sh (π u) 1 = π (up π u) ∧
      up (Fin.revPerm * π⁻¹) (π u) = π (sh u (n - 1)) ∧
      eD (Fin.revPerm * π⁻¹) (π u) = hD π (sh u (n - 1)) ∧
      hD (Fin.revPerm * π⁻¹) (π u) = eD π u := by
    intro u
    have h : up (Fin.revPerm * π⁻¹) (π u) = π (sh u (n - 1)) :=
      up_eq _ (by rw [one_apply, one_apply, sh_rev])
    refine ⟨(app_up π u).symm, h, ?_, ?_⟩
    · rw [eD, h, hD, sh_pred]
    · rw [hD, ← app_up, one_apply, one_apply, off_rev, eD]
  have t2 : ∀ u, sh (Fin.rev (π u)) 1 = Fin.rev (π (dn π u)) ∧
      up (π⁻¹ * Fin.revPerm) (Fin.rev (π u)) = Fin.rev (π (sh u 1)) ∧
      eD (π⁻¹ * Fin.revPerm) (Fin.rev (π u)) = hD π u ∧
      hD (π⁻¹ * Fin.revPerm) (Fin.rev (π u)) = eD π (dn π u) := by
    intro u
    have h : up (π⁻¹ * Fin.revPerm) (Fin.rev (π u)) = Fin.rev (π (sh u 1)) :=
      up_eq _ (by rw [two_apply, two_apply])
    have h' : sh (Fin.rev (π u)) 1 = Fin.rev (π (dn π u)) := by rw [sh_rev, app_dn]
    refine ⟨h', h, ?_, ?_⟩
    · rw [eD, h, off_rev, hD]
    · rw [hD, h', two_apply, two_apply, eD, up_dn]
  have t3 : ∀ u, sh (Fin.rev u) 1 = Fin.rev (sh u (n - 1)) ∧
      up (Fin.revPerm * π * Fin.revPerm) (Fin.rev u) = Fin.rev (dn π u) ∧
      eD (Fin.revPerm * π * Fin.revPerm) (Fin.rev u) = eD π (dn π u) ∧
      hD (Fin.revPerm * π * Fin.revPerm) (Fin.rev u) = hD π (sh u (n - 1)) := by
    intro u
    have h : up (Fin.revPerm * π * Fin.revPerm) (Fin.rev u) = Fin.rev (dn π u) :=
      up_eq _ (by rw [three_apply, three_apply, sh_rev, app_dn])
    refine ⟨sh_rev u, h, ?_, ?_⟩
    · rw [eD, h, off_rev, eD, up_dn]
    · rw [hD, sh_rev, three_apply, three_apply, off_rev, hD, sh_pred]
  refine ⟨⟨t1, fun hp v ↦ ?_⟩, ⟨t2, fun hp v ↦ ?_⟩, ⟨t3, fun hp v ↦ ?_⟩⟩
  · obtain ⟨u, rfl⟩ := π.surjective v
    rw [(t1 u).2.2.1, (t1 u).2.2.2]
    exact ⟨(hp _).2, (hp _).1⟩
  · obtain ⟨w, rfl⟩ := Fin.rev_surjective v
    obtain ⟨u, rfl⟩ := π.surjective w
    rw [(t2 u).2.2.1, (t2 u).2.2.2]
    exact ⟨(hp _).2, (hp _).1⟩
  · obtain ⟨u, rfl⟩ := Fin.rev_surjective v
    rw [(t3 u).2.2.1, (t3 u).2.2.2]
    exact ⟨(hp _).1, (hp _).2⟩

/-- The range (5) (`fr:range`). -/
theorem rangeStatement : RangeStatement := by
  intro n π ⟨hodd, h7, hc⟩ hp u
  have e1 := off_lt u (up π u)
  have e2 := off_lt (π (sh u 1)) (π u)
  have p := hp u
  simp only [eD, hD] at p ⊢
  have a0 : off u (up π u) ≠ 0 := by
    intro h
    have := sh_off u (up π u)
    rw [h, sh_zero] at this
    exact up_ne π (by omega) u this.symm
  have a1 : off u (up π u) ≠ n - 1 := by
    intro h
    have := sh_off u (up π u)
    rw [h] at this
    have h1 := (hc (up π u)).2
    rw [finRotate_eq_sh, finRotate_eq_sh, ← this, sh_pred, this, app_up] at h1
    exact h1 rfl
  have b0 : off (π (sh u 1)) (π u) ≠ 0 := by
    intro h
    have := sh_off (π (sh u 1)) (π u)
    rw [h, sh_zero] at this
    exact sh_ne (by omega) u (π.injective this)
  have b1 : off (π (sh u 1)) (π u) ≠ n - 1 := by
    intro h
    have := sh_off (π (sh u 1)) (π u)
    rw [h] at this
    have h1 := (hc u).1
    rw [finRotate_eq_sh, finRotate_eq_sh, ← this, sh_pred] at h1
    exact h1 rfl
  omega

/-! ### Even pairs -/

/-- A property of labels invariant under `up` holds for all labels or for none. -/
theorem up_const (π : Equiv.Perm (Fin n)) {P : Fin n → Prop} (h : ∀ u, P u → P (up π u))
    {u : Fin n} (hu : P u) (v : Fin n) : P v := by
  have key : ∀ k, P (π.symm (sh (π u) k)) := by
    intro k
    induction k with
    | zero => rwa [sh_zero, Equiv.symm_apply_apply]
    | succ k ih =>
      have := h _ ih
      rwa [up, Equiv.apply_symm_apply, sh_sh] at this
  have := key (off (π u) (π v))
  rwa [sh_off, Equiv.symm_apply_apply] at this

theorem revA_apply (π : Equiv.Perm (Fin n)) (u : Fin n) :
    (π * Fin.revPerm : Equiv.Perm (Fin n)) (Fin.rev u) = π u := by
  change π (Fin.rev (Fin.rev u)) = _
  rw [Fin.rev_rev]

theorem revA_up (π : Equiv.Perm (Fin n)) (u : Fin n) :
    up (π * Fin.revPerm) (Fin.rev u) = Fin.rev (up π u) :=
  up_eq _ (by rw [revA_apply, revA_apply, app_up])

theorem revB_up (π : Equiv.Perm (Fin n)) (u : Fin n) : up (Fin.revPerm * π) u = dn π u :=
  up_eq _ (by
    change Fin.rev (π (dn π u)) = sh (Fin.rev (π u)) 1
    rw [app_dn, sh_rev])

/-- Lemma 4.1 for the given direction of `B` and both directions of `A`, for `r = B⁻¹u`: if there
is no Frank pair, then the parity of `e(B⁻¹u)` decides about `h(u)` and `h(A⁻¹u)`. -/
theorem signs (h : PairIsoStatement.{0, 0, 0, 0}) (h1 : OneStatement) {π : Equiv.Perm (Fin n)}
    (s : Standing π) (hp : ¬ HasPair (permGraph π)) (u : Fin n) :
    (off (dn π u) u % 2 = 0 → off (π (sh u 1)) (π u) % 2 = 0) ∧
      (off (dn π u) u % 2 = 1 → off (π u) (π (sh u (n - 1))) % 2 = 1) := by
  have hn : 2 ≤ n := by have := s.2.1; omega
  have hodd := s.1
  have s1 := off_swap fun e ↦ sh_ne hn u (π.injective e)
  have s2 := off_swap fun e ↦ up_ne π hn (dn π u) ((up_dn π u).trans e)
  constructor
  · intro ha
    by_contra hc
    refine hp (h1 n π s (dn π u) ?_ ?_)
    · rwa [up_dn]
    · rw [up_dn]
      omega
  · intro ha
    by_contra hc
    have t := turnGraphStatement h n π _ (.inr (.inl rfl))
    refine hp (t.1 (h1 n _ (t.2 s) (Fin.rev (dn π u)) ?_ ?_))
    · rw [revA_up, up_dn, off_rev]
      omega
    · rw [revA_up, up_dn, sh_rev, revA_apply, revA_apply]
      omega

/-- Lemma 4.2 (`fr:even`). -/
theorem evenStatement (h : PairIsoStatement.{0, 0, 0, 0}) (h1 : OneStatement) :
    EvenStatement := by
  intro n π s hp
  have hn : 2 ≤ n := by have := s.2.1; omega
  have hodd := s.1
  have t := turnGraphStatement h n π _ (.inl rfl)
  have sA (u : Fin n) := off_swap fun e ↦ up_ne π hn u e
  have sB (u : Fin n) := off_swap fun e ↦ sh_ne hn u (π.injective e)
  -- relation (4) for `B` and for `B⁻¹`
  have r1 := signs h h1 s hp
  have r2 (u : Fin n) : (off (up π u) u % 2 = 0 → off (π u) (π (sh u 1)) % 2 = 0) ∧
      (off (up π u) u % 2 = 1 → off (π (sh u (n - 1))) (π u) % 2 = 1) := by
    have := signs h h1 (t.2 s) (fun p ↦ hp (t.1 p)) u
    have hd : dn (Fin.revPerm * π) u = up π u := dn_eq _ (by
      change Fin.rev (π (up π u)) = sh (Fin.rev (π u)) (n - 1)
      rw [app_up, sh_rev'])
    rw [hd] at this
    change (_ → off (Fin.rev (π (sh u 1))) (Fin.rev (π u)) % 2 = 0) ∧
      (_ → off (Fin.rev (π u)) (Fin.rev (π (sh u (n - 1)))) % 2 = 1) at this
    rwa [off_rev, off_rev] at this
  have sP (u : Fin n) : off (π u) (π (sh u (n - 1))) + off (π (sh u (n - 1))) (π u) = n := by
    have := sB (sh u (n - 1))
    rwa [sh_pred] at this
  by_cases hall : ∀ u, eD π u % 2 = 0
  · left
    intro u
    refine ⟨hall u, (r1 u).1 ?_⟩
    have := hall (dn π u)
    rwa [eD, up_dn] at this
  · right
    obtain ⟨u₀, h0⟩ := not_forall.mp hall
    have hno : ∀ u, eD π u % 2 = 1 := by
      refine up_const π (P := fun u ↦ eD π u % 2 = 1) (fun u hu ↦ ?_) (u := u₀) (by omega)
      have a := (r1 (up π u)).2
      rw [dn_up] at a
      have a := a hu
      have b := (r2 (up π u)).2
      have c := sP (up π u)
      have d := sA (up π u)
      change off (up π u) (up π (up π u)) % 2 = 1
      omega
    intro v
    obtain ⟨u, rfl⟩ := Fin.rev_surjective v
    have a := (r1 u).2 (by
      have := hno (dn π u)
      rwa [eD, up_dn] at this)
    have b := hno u
    have c := sA u
    have d := sP u
    simp only [eD] at b
    rw [eD, hD, revA_up, off_rev, sh_rev, revA_apply, revA_apply]
    omega

end FTurn
end FrankPermutation
end GraphPuzzles
