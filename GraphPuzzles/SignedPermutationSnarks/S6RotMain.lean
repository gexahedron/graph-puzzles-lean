module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Changes of the cut form of a display with positive rims
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Rot

open Strip

variable {ι : Type} [DecidableEq ι]

theorem S6rot_zero (T : Strip ι) : T.S6rot 0 0 = T :=
  Strip.ext' (List.rotate_zero _) (List.rotate_zero _) rfl

/-- One more step on the first rim. -/
theorem S6rot_succ_left (T : Strip ι) (a b : ℕ) :
    T.S6rot (a + 1) b = (T.S6rot a b).rotA 1 := by
  refine Strip.ext' (List.rotate_rotate T.α a 1).symm rfl ?_
  funext i
  simp [Strip.S6rot, Strip.rotA]

/-- One more step on the second rim. -/
theorem S6rot_succ_right (T : Strip ι) (a b : ℕ) :
    T.S6rot a (b + 1) = (T.S6rot a b).rotB 1 := by
  refine Strip.ext' rfl (List.rotate_rotate T.β b 1).symm ?_
  funext i
  simp [Strip.S6rot, Strip.rotB]

/-- A property of strips that is invariant under both one-step changes of the closing edges is
invariant under all of them. -/
theorem S6rot_invariant {P : Strip ι → Prop} (hA : ∀ U, P (U.rotA 1) ↔ P U)
    (hB : ∀ U, P (U.rotB 1) ↔ P U) (T : Strip ι) (a b : ℕ) : P (T.S6rot a b) ↔ P T := by
  induction a with
  | zero =>
    induction b with
    | zero => rw [S6rot_zero]
    | succ b ih => rw [S6rot_succ_right, hB, ih]
  | succ a ih => rw [S6rot_succ_left, hA, ih]

theorem len_S6rot (T : Strip ι) (a b : ℕ) : (T.S6rot a b).len = T.len :=
  List.length_rotate _ _

theorem labels_S6rot (T : Strip ι) (a b : ℕ) : (T.S6rot a b).labels = T.labels := by
  ext i
  simp only [Strip.labels, Strip.S6rot, List.mem_toFinset, List.mem_rotate]

theorem ratioClass_S6rot (T : Strip ι) (a b : ℕ) (τ : ℤˣ) :
    (T.S6rot a b).ratioClass τ = T.ratioClass τ := by
  unfold Strip.ratioClass
  rw [labels_S6rot]
  rfl

theorem isCommonInterval_S6rot (T : Strip ι) (a b : ℕ) (J : Finset ι) :
    (T.S6rot a b).IsCommonInterval J ↔ T.IsCommonInterval J :=
  and_congr (Strip.isCycArc_rotate a) (Strip.isCycArc_rotate b)

/-- A common interval occupies the first places of both rows of a suitable cut form. -/
theorem exists_isBlockAt {T : Strip ι} {J : Finset ι} (h : T.IsCommonInterval J) :
    ∃ a b, (T.S6rot a b).IsBlockAt J 0 0 := by
  obtain ⟨⟨hne, hlt, a, ha⟩, _, _, b, hb⟩ := h
  have hle : 0 + J.card ≤ (T.S6rot a b).len := by
    rw [len_S6rot, Nat.zero_add]
    exact hlt.le
  exact ⟨a, b, hne, hle, hle, ha, hb⟩

omit [DecidableEq ι] in
/-- Filtering a rotated list gives a rotation of the filtered list. -/
theorem exists_filter_rotate (l : List ι) (p : ι → Bool) (a : ℕ) :
    ∃ a', (l.rotate a).filter p = (l.filter p).rotate a' := by
  refine ⟨((l.take (a % l.length)).filter p).length, ?_⟩
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  conv_rhs => rw [← List.take_append_drop (a % l.length) l, List.filter_append]
  rw [List.take_append_drop, List.rotate_append_length_eq]

theorem exists_restrict_S6rot (T : Strip ι) (K : Finset ι) (a b : ℕ) :
    ∃ a' b', (T.S6rot a b).restrict K = (T.restrict K).S6rot a' b' := by
  obtain ⟨a', ha⟩ := exists_filter_rotate T.α (· ∈ K) a
  obtain ⟨b', hb⟩ := exists_filter_rotate T.β (· ∈ K) b
  exact ⟨a', b', Strip.ext' ha hb rfl⟩

/-- `S6RotStatement`. The property of being closed is the only part that uses the assumption. -/
theorem s6RotStatement (hClosed : ClosedSymStatement) : S6RotStatement := by
  intro ι _ T
  refine ⟨fun a b ↦ ⟨?_, ?_, labels_S6rot T a b, isCommonInterval_S6rot T a b⟩,
    colourable_revA T, colourable_revB T, colourable_swap T,
    fun _ ↦ isCommonInterval_revA T, fun _ ↦ isCommonInterval_revB T,
    fun _ ↦ isCommonInterval_swap T, fun _ ↦ exists_isBlockAt, exists_restrict_S6rot T⟩
  · exact S6rot_invariant (P := fun U ↦ U.Closed 1 1) (fun U ↦ (hClosed ι U 1 1).1)
      (fun U ↦ (hClosed ι U 1 1).2.1) T a b
  · exact S6rot_invariant (P := Strip.Colourable) (fun U ↦ colourable_rotA U 1)
      (fun U ↦ colourable_rotB U 1) T a b

/-- A strip with the same length, the same class `𝒪` and the same answers for colourings and
closed current systems is a minimal counterexample as well. -/
theorem s6MinCex_congr {T U : Strip ι} (hlen : U.len = T.len)
    (hO : U.ratioClass 1 = T.ratioClass 1) (hcol : U.Colourable ↔ T.Colourable)
    (hcl : U.Closed 1 1 ↔ T.Closed 1 1) (h : T.S6MinCex) : U.S6MinCex := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hmin⟩ := h
  refine ⟨⟨hlen ▸ h1, hlen ▸ h2, hO ▸ h3, hO ▸ h4, fun h ↦ h5 (hcol.mp h),
    fun h ↦ h6 (hcl.mp h)⟩, fun W hW ↦ hmin W (hlen ▸ hW)⟩

/-- `S6CexSymStatement`. -/
theorem s6CexSymStatement (hClosed : ClosedSymStatement) : S6CexSymStatement := by
  intro ι _ T h
  obtain ⟨hrot, -⟩ := s6RotStatement hClosed ι T
  obtain ⟨-, -, hrA, hrB, -, hsw⟩ := hClosed ι T 1 1
  exact ⟨fun a b ↦ s6MinCex_congr (len_S6rot T a b) (ratioClass_S6rot T a b 1)
      (hrot a b).2.1 (hrot a b).1 h,
    s6MinCex_congr (List.length_reverse (as := T.α)) (ratioClass_revA T 1) (colourable_revA T) hrA h,
    s6MinCex_congr (T := T) rfl (ratioClass_revB T 1) (colourable_revB T) hrB h,
    s6MinCex_congr T.len_swap (ratioClass_swap T 1) (colourable_swap T) hsw h⟩

end S6Rot
end SignedPermutationSnarks
end GraphPuzzles
