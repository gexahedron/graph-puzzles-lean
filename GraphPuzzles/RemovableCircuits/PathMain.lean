module

public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# Covers of a display with a deleted spoke

`layerCoverStatement` (`PathBasic`), `fullCoverStatement` (`PathCover`), `pathStatement` and
`phaseStatement`.

* `pathStatement`: without a removable circuit the intersection graph of a cover of `G - s` is a
  path between the two members at the ends of `s`.
* `phaseStatement`: the parity of the index on this path and `phase` both alternate along each
  rim, except at the ends of `s`; hence they differ by a constant on each rim.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Path

open LoopMultigraph

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

theorem pathStatement : PathStatement := by
  classical
  intro n π s F hn hR hF
  obtain ⟨a, ha, hua⟩ := exists_mem_rim hF (false, s)
  obtain ⟨b, hb, hvb⟩ := exists_mem_rim hF (true, π s)
  have hua' : (false, s) ∈ (permGraph π).edgeSupport a := mem_support_perm.mpr (Or.inl hua)
  have hvb' : (true, π s) ∈ (permGraph π).edgeSupport b := mem_support_perm.mpr (Or.inl hvb)
  have hconn := cover_conn hF (by omega)
  -- a member whose removal keeps the others connected contains an end of `s`
  have hdrop : ∀ D ∈ F, Conn Share (F.erase D) → D = a ∨ D = b := by
    intro D hD hc
    by_contra hno
    push Not at hno
    refine hR (removable_of_conn hF hn hD hc fun x ↦ ?_)
    by_cases hx : lab π x = s
    · obtain ⟨_ | _, i⟩ := x
      · have hi : i = s := hx
        subst hi
        exact ⟨a, ha, hno.1.symm, hua'⟩
      · have hi : i = π s := (Equiv.symm_apply_eq π).mp hx
        subst hi
        exact ⟨b, hb, hno.2.symm, hvb'⟩
    · exact covered_of_spoke hF D fun h ↦ hx (Option.some.inj h)
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ s := by
      by_contra h
      push Not at h
      have := (h ⟨0, by omega⟩).trans (h ⟨1, by omega⟩).symm
      simp at this
    obtain ⟨S, hS, T, hT, hne, -, -⟩ := exists_two hF (fun h ↦ hj (Option.some.inj h))
    obtain ⟨D, hD, hDa, hDc⟩ := exists_drop share_symm hconn _ {a} rfl (by simpa using ha)
      (fun h ↦ hne (by
        rw [← h, Finset.mem_singleton] at hS hT
        rw [hS, hT]))
      (Finset.singleton_nonempty a) (conn_singleton _ a)
    exact hDa (Finset.mem_singleton.mpr ((hdrop D hD hDc).elim id id))
  obtain ⟨m, idx, h0, hm, hle, hinj, hsurj, hadj⟩ := path_index share_symm hconn ha hb (by
    intro m p hp i hi
    by_contra hno
    push Not at hno
    have hsub : (Finset.range (m + 1)).image p ⊆ F := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hp.mem k (by have := Finset.mem_range.mp hk; omega)
    have hmem : ∀ k ≤ m, p k ∈ (Finset.range (m + 1)).image p := fun k hk ↦
      Finset.mem_image_of_mem p (Finset.mem_range.mpr (by omega))
    obtain ⟨D, hD, hDp, hDc⟩ := exists_drop share_symm hconn _ _ rfl hsub
      (fun h ↦ by
        rw [← h] at hi
        obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hi
        exact hno k (by have := Finset.mem_range.mp hk; omega) hki)
      ⟨_, hmem 0 (Nat.zero_le _)⟩ hp.conn
    rcases hdrop D hD hDc with rfl | rfl
    · exact hDp (hp.first ▸ hmem 0 (Nat.zero_le _))
    · exact hDp (hp.last ▸ hmem m le_rfl))
  have hm0 : m ≠ 0 := fun h ↦ hab (hinj a ha b hb (by omega))
  refine ⟨m + 1, fun S ↦ idx S + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    have := hle S hS
    constructor <;> simp only <;> omega
  · intro S hS T hT h
    exact hinj S hS T hT (Nat.succ_injective h)
  · intro i h1 h2
    obtain ⟨S, hS, h⟩ := hsurj (i - 1) (by omega)
    exact ⟨S, hS, by simp only; omega⟩
  · intro S hS T hT
    refine (hadj S hS T hT).trans ?_
    simp only [Nat.add_right_cancel_iff]
  · intro S hS h
    rw [rim_unique hF hS ha h hua]
    simp only [h0]
  · intro S hS h
    rw [rim_unique hF hS hb h hvb]
    simp only [hm]

/-! ### Phases -/

theorem offset_eq (r i : Fin n) :
    offset r i = if r.val ≤ i.val then i.val - r.val else i.val + n - r.val := by
  have h1 := r.isLt
  have h2 := i.isLt
  unfold offset
  split_ifs with h
  · rw [show i.val + (n - r.val) = i.val - r.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The colours of the two rim edges at a vertex: `false` at the ends of `s`, and different at
all other vertices. -/
theorem phase_rot (hn : n % 2 = 1) (s : Fin n) (b : Bool) (i : Fin n) :
    if IsRoot π s (b, finRotate n i) then
      phase π s (b, finRotate n i) = false ∧ phase π s (b, i) = false
    else phase π s (b, finRotate n i) = !phase π s (b, i) := by
  have hr := (rootPos π s b).isLt
  have hi := i.isLt
  have hv := rot_val i
  by_cases h : IsRoot π s (b, finRotate n i)
  · rw [ite_eq_left h]
    have h' : (finRotate n i).val = (rootPos π s b).val := congrArg Fin.val h
    simp only [phase, offset_eq, decide_eq_false_iff_not]
    split_ifs at hv ⊢ <;> omega
  · rw [ite_eq_right h]
    have h' : (finRotate n i).val ≠ (rootPos π s b).val := fun h' ↦ h (Fin.ext h')
    simp only [phase, offset_eq]
    rw [← decide_not, decide_eq_decide]
    split_ifs at hv ⊢ <;> omega

theorem phaseStatement : PhaseStatement := by
  classical
  intro n π s F hodd hn hR hF
  obtain ⟨t, idx, -, -, -, -, hadj, -, -⟩ := pathStatement n π s F hn hR hF
  choose mem hmemF hmem using fun x ↦ exists_mem_rim hF x
  let κ : Bool × Fin n → Bool := fun x ↦ decide (idx (mem x) % 2 = 1)
  -- the difference between the two colourings is constant on each rim
  have hstep : ∀ b i, (κ (b, finRotate n i) != phase π s (b, finRotate n i)) =
      (κ (b, i) != phase π s (b, i)) := by
    intro b i
    have hph := phase_rot (π := π) hodd s b i
    have hback : (finRotate n).symm (finRotate n i) = i := Equiv.symm_apply_apply _ _
    by_cases hr : IsRoot π s (b, finRotate n i)
    · rw [ite_eq_left hr] at hph
      have h := (root_rims hF (hmemF (b, finRotate n i))
        (mem_support_perm.mpr (Or.inl (hmem (b, finRotate n i))))
        (congrArg some (isRoot_iff.mp hr))).2
      rw [hback] at h
      have : mem (b, finRotate n i) = mem (b, i) :=
        rim_unique hF (hmemF _) (hmemF _) h (hmem _)
      simp only [κ, this, hph.1, hph.2]
    · rw [ite_eq_right hr] at hph
      have hl : some (lab π (b, finRotate n i)) ≠ some s :=
        fun h ↦ hr (isRoot_iff.mpr (Option.some.inj h))
      have h1 := hmem (b, finRotate n i)
      have h2 : Sum.inl (b, (finRotate n).symm (finRotate n i)) ∈ mem (b, i) := by
        rw [hback]
        exact hmem (b, i)
      have hne := rims_ne hF (hmemF _) hl h1 h2
      have hc := (hadj _ (hmemF _) _ (hmemF _)).mp ⟨hne, _,
        spoke_mem hF (hmemF _) (mem_support_perm.mpr (Or.inl h1)) hl,
        spoke_mem hF (hmemF _) (mem_support_perm.mpr (Or.inr (Or.inl h2))) hl⟩
      have hκ : κ (b, finRotate n i) = !κ (b, i) := by
        simp only [κ]
        rw [← decide_not, decide_eq_decide]
        omega
      rw [hκ, hph]
      cases κ (b, i) <;> cases phase π s (b, i) <;> rfl
  have hconst : ∀ b i, (κ (b, i) != phase π s (b, i)) = (κ (b, s) != phase π s (b, s)) :=
    fun b i ↦ rot_const (fun i ↦ κ (b, i) != phase π s (b, i)) (hstep b) i s
  refine ⟨(κ (false, s) != phase π s (false, s)) != (κ (true, s) != phase π s (true, s)), ?_⟩
  rintro S hS j ⟨b, i⟩ ⟨b', i'⟩ - hx hy hxj hyj
  have hb : b = false := by rcases hxj with h | h <;> exact (congrArg Prod.fst h).symm
  have hb' : b' = true := by rcases hyj with h | h <;> exact (congrArg Prod.fst h).symm
  subst hb hb'
  rw [← hconst false i, ← hconst true i']
  have hκ : κ (false, i) = κ (true, i') := by
    simp only [κ]
    rw [rim_unique hF (hmemF _) hS (hmem _) hx, rim_unique hF (hmemF _) hS (hmem _) hy]
  rw [hκ]
  cases κ (true, i') <;> cases phase π s (false, i) <;> cases phase π s (true, i') <;> rfl

end Path
end RemovableCircuits
end GraphPuzzles
