module

public import GraphPuzzles.RemovableCircuits.PathBasic
public import GraphPuzzles.RemovableCircuits.PathGraph
public import GraphPuzzles.RemovableCircuits.BridgeMain

@[expose] public section

/-!
# Spoke covers: members at a vertex, connectivity, and removable members

* `spoke_mem`: a member through a vertex that is not an end of the deleted spoke contains the
  spoke of the vertex.
* `cover_conn`: the intersection graph of a cover is connected.
* `removable_of_conn`: a member whose removal leaves the intersection graph connected and every
  vertex covered is removable.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Path

open LoopMultigraph

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

theorem isRoot_iff {s : Fin n} {x : Bool × Fin n} : IsRoot π s x ↔ lab π x = s := by
  obtain ⟨b, i⟩ := x
  cases b
  · simp [IsRoot, rootPos, lab]
  · simp [IsRoot, rootPos, lab, Equiv.symm_apply_eq]

/-- The next position of a rim. -/
theorem rot_val (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨k, hk⟩ := i
    by_cases h : k = m
    · subst h
      simp only [ite_true]
      exact congrArg Fin.val finRotate_last'
    · rw [ite_eq_right (by simpa using h)]
      exact congrArg Fin.val (finRotate_of_lt (by omega))

/-- A function invariant under the rotation is constant. -/
theorem rot_const {α : Type*} (f : Fin n → α) (h : ∀ i, f (finRotate n i) = f i) (i j : Fin n) :
    f i = f j := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have key : ∀ k (hk : k < m + 1), f ⟨k, hk⟩ = f 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [← ih (by omega), ← h ⟨k, by omega⟩]
        exact congrArg f (finRotate_of_lt (by omega)).symm
    rw [key i.val i.isLt, key j.val j.isLt]

theorem degree_perm (x : Bool × Fin n) : (permGraph π).degree x = 3 := by
  obtain ⟨b, i⟩ := x
  have h := degreeIn_perm (π := π) Finset.univ b i
  rw [Weighted.degreeIn_eq] at h
  rw [← Weighted.card_inc]
  simpa using h

/-- Two members share a spoke. -/
def Share (S T : Finset (PermEdge n)) : Prop := ∃ j : Fin n, Sum.inr j ∈ S ∧ Sum.inr j ∈ T

theorem share_symm (S T : Finset (PermEdge n)) (h : Share S T) : Share T S :=
  let ⟨j, h1, h2⟩ := h; ⟨j, h2, h1⟩

section Cover

variable {s : Option (Fin n)} {F : Finset (Finset (PermEdge n))} (hF : IsSpokeCover π s F)
include hF

theorem rim_unique {S T : Finset (PermEdge n)} (hS : S ∈ F) (hT : T ∈ F) {x : Bool × Fin n}
    (h : Sum.inl x ∈ S) (h' : Sum.inl x ∈ T) : S = T :=
  Finset.card_le_one.mp (hF.rim x).le S (Finset.mem_filter.mpr ⟨hS, h⟩) T
    (Finset.mem_filter.mpr ⟨hT, h'⟩)

theorem exists_mem_rim (x : Bool × Fin n) : ∃ S ∈ F, Sum.inl x ∈ S := by
  obtain ⟨S, hS⟩ := Finset.card_pos.mp (by rw [hF.rim x]; omega :
    0 < (F.filter fun S ↦ Sum.inl x ∈ S).card)
  exact ⟨S, Finset.mem_filter.mp hS⟩

theorem exists_two {j : Fin n} (hj : some j ≠ s) :
    ∃ S ∈ F, ∃ T ∈ F, S ≠ T ∧ Sum.inr j ∈ S ∧ Sum.inr j ∈ T := by
  have h := hF.spoke j
  rw [ite_eq_right hj] at h
  obtain ⟨S, T, hne, h⟩ := Finset.card_eq_two.mp h
  have hS := Finset.mem_filter.mp (h ▸ Finset.mem_insert_self S {T})
  have hT := Finset.mem_filter.mp
    (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T) :
      T ∈ F.filter fun S ↦ Sum.inr j ∈ S)
  exact ⟨S, hS.1, T, hT.1, hne, hS.2, hT.2⟩

theorem not_mem_deleted {j : Fin n} (hj : some j = s) {S : Finset (PermEdge n)} (hS : S ∈ F) :
    Sum.inr j ∉ S := by
  intro h
  have h0 := hF.spoke j
  rw [ite_eq_left hj, Finset.card_eq_zero] at h0
  exact absurd (Finset.mem_filter.mpr ⟨hS, h⟩) (by rw [h0]; simp)

theorem degree_two {S : Finset (PermEdge n)} (hS : S ∈ F) {x : Bool × Fin n}
    (hx : x ∈ (permGraph π).edgeSupport S) : (permGraph π).degreeIn S x = 2 := by
  obtain ⟨C, rfl⟩ := hF.circuit S hS
  exact C.twoRegular x hx

/-- A member through a vertex contains the spoke of the vertex, unless it is deleted. -/
theorem spoke_mem {S : Finset (PermEdge n)} (hS : S ∈ F) {b : Bool} {i : Fin n}
    (hx : (b, i) ∈ (permGraph π).edgeSupport S) (hj : some (lab π (b, i)) ≠ s) :
    Sum.inr (lab π (b, i)) ∈ S := by
  by_contra hno
  have h := degree_two hF hS hx
  rw [degreeIn_perm] at h
  have h1 : Sum.inl (b, i) ∈ S := by
    by_contra h1; simp only [h1, hno, ite_false] at h; split_ifs at h; omega
  have h2 : Sum.inl (b, (finRotate n).symm i) ∈ S := by
    by_contra h2; simp only [h2, hno, ite_false] at h; split_ifs at h; omega
  obtain ⟨T, hT, T', hT', hne, hm, hm'⟩ := exists_two hF hj
  have key : ∀ U ∈ F, Sum.inr (lab π (b, i)) ∈ U → U = S := by
    intro U hU hm
    have hU2 := degree_two hF hU (mem_support_perm.mpr (Or.inr (Or.inr hm)))
    rw [degreeIn_perm] at hU2
    by_cases h3 : Sum.inl (b, i) ∈ U
    · exact rim_unique hF hU hS h3 h1
    · by_cases h4 : Sum.inl (b, (finRotate n).symm i) ∈ U
      · exact rim_unique hF hU hS h4 h2
      · simp only [h3, h4, ite_false] at hU2
        split_ifs at hU2
        omega
  exact hne ((key T hT hm).trans (key T' hT' hm').symm)

/-- The two rim edges at a vertex whose spoke is not deleted lie on different members. -/
theorem rims_ne {S T : Finset (PermEdge n)} (hS : S ∈ F) {b : Bool} {i : Fin n}
    (hj : some (lab π (b, i)) ≠ s) (h : Sum.inl (b, i) ∈ S)
    (h' : Sum.inl (b, (finRotate n).symm i) ∈ T) : S ≠ T := by
  rintro rfl
  have hx := mem_support_perm (π := π).mpr (Or.inl h)
  have h2 := degree_two hF hS hx
  rw [degreeIn_perm] at h2
  simp only [h, h', spoke_mem hF hS hx hj, ite_true] at h2
  omega

/-- A member through an end of the deleted spoke contains both rim edges there. -/
theorem root_rims {S : Finset (PermEdge n)} (hS : S ∈ F) {b : Bool} {i : Fin n}
    (hx : (b, i) ∈ (permGraph π).edgeSupport S) (hj : some (lab π (b, i)) = s) :
    Sum.inl (b, i) ∈ S ∧ Sum.inl (b, (finRotate n).symm i) ∈ S := by
  have h := degree_two hF hS hx
  rw [degreeIn_perm] at h
  simp only [not_mem_deleted hF hj hS, ite_false] at h
  split_ifs at h with h1 h2 <;> first | exact ⟨h1, h2⟩ | omega

/-- Members through the same vertex are equal or share its spoke. -/
theorem eq_or_share {S T : Finset (PermEdge n)} (hS : S ∈ F) (hT : T ∈ F) {x : Bool × Fin n}
    (hxS : x ∈ (permGraph π).edgeSupport S) (hxT : x ∈ (permGraph π).edgeSupport T) :
    S = T ∨ Share S T := by
  obtain ⟨b, i⟩ := x
  by_cases hj : some (lab π (b, i)) = s
  · exact Or.inl (rim_unique hF hS hT (root_rims hF hS hxS hj).1 (root_rims hF hT hxT hj).1)
  · exact Or.inr ⟨_, spoke_mem hF hS hxS hj, spoke_mem hF hT hxT hj⟩

theorem exists_vertex {S : Finset (PermEdge n)} (hS : S ∈ F) :
    ∃ x, x ∈ (permGraph π).edgeSupport S := by
  obtain ⟨C, rfl⟩ := hF.circuit S hS
  obtain ⟨e, he⟩ := C.nonempty
  exact ⟨_, Weighted.mem_support he 0⟩

/-- The intersection graph of a cover is connected. -/
theorem cover_conn (hn : 2 ≤ n) : Conn Share F := by
  classical
  intro col hcol
  let c : Bool × Fin n → Bool := fun x ↦
    decide (∃ S ∈ F, x ∈ (permGraph π).edgeSupport S ∧ col S = true)
  have hc : ∀ S ∈ F, ∀ x ∈ (permGraph π).edgeSupport S, c x = col S := by
    intro S hS x hx
    have h1 : (∃ T ∈ F, x ∈ (permGraph π).edgeSupport T ∧ col T = true) ↔ col S = true := by
      constructor
      · rintro ⟨T, hT, hxT, h⟩
        rcases eq_or_share hF hS hT hx hxT with rfl | h'
        · exact h
        · rwa [hcol S hS T hT h']
      · exact fun h ↦ ⟨S, hS, hx, h⟩
    rw [Bool.eq_iff_iff, ← h1]
    exact decide_eq_true_iff
  have hrim : ∀ b i j, c (b, i) = c (b, j) := by
    intro b
    refine rot_const (fun i ↦ c (b, i)) fun i ↦ ?_
    obtain ⟨S, hS, h⟩ := exists_mem_rim hF (b, i)
    have h0 := hc S hS (b, i) (Weighted.mem_support (G := permGraph π) h 0)
    have h1 := hc S hS (b, finRotate n i) (Weighted.mem_support (G := permGraph π) h 1)
    exact h1.trans h0.symm
  obtain ⟨j, hj⟩ : ∃ j : Fin n, some j ≠ s := by
    by_contra h
    push Not at h
    have := (h ⟨0, by omega⟩).trans (h ⟨1, by omega⟩).symm
    simp at this
  obtain ⟨S, hS, -, -, -, h, -⟩ := exists_two hF hj
  have h0 := hc S hS (false, j) (Weighted.mem_support (G := permGraph π) h 0)
  have h1 := hc S hS (true, π j) (Weighted.mem_support (G := permGraph π) h 1)
  have hall : ∀ x, c x = col S := by
    rintro ⟨b, i⟩
    cases b
    · rw [hrim false i j, h0]
    · rw [hrim true i (π j), h1]
  intro T hT T' hT'
  obtain ⟨x, hx⟩ := exists_vertex hF hT
  obtain ⟨y, hy⟩ := exists_vertex hF hT'
  rw [← hc T hT x hx, ← hc T' hT' y hy, hall, hall]

/-- A member of a cover is removable if the other members form a connected intersection graph
and cover all vertices. -/
theorem removable_of_conn (hn : 3 ≤ n) {D : Finset (PermEdge n)} (hD : D ∈ F)
    (hconn : Conn Share (F.erase D))
    (hcov : ∀ x, ∃ S ∈ F, S ≠ D ∧ x ∈ (permGraph π).edgeSupport S) : PermRemovable π := by
  classical
  have hloop : ∀ e, (permGraph π).endAt e 0 ≠ (permGraph π).endAt e 1 := by
    rintro (⟨b, i⟩ | j) h
    · have h' : i = finRotate n i := congrArg Prod.snd h
      have h2 := congrArg Fin.val h'
      rw [rot_val] at h2
      split_ifs at h2 <;> omega
    · exact absurd (congrArg Prod.fst h) (by simp [permGraph])
  -- a colouring constant on the edges of the other members is constant
  have hconst : ∀ c : Bool × Fin n → Bool, (∀ S ∈ F, S ≠ D → ∀ e ∈ S,
      c ((permGraph π).endAt e 0) = c ((permGraph π).endAt e 1)) → ∀ x y, c x = c y := by
    intro c hc
    let col : Finset (PermEdge n) → Bool := fun S ↦
      decide (∃ x ∈ (permGraph π).edgeSupport S, c x = true)
    have hcol : ∀ S ∈ F, S ≠ D → ∀ x ∈ (permGraph π).edgeSupport S, col S = c x := by
      intro S hS hne x hx
      obtain ⟨C, rfl⟩ := hF.circuit S hS
      rw [Bool.eq_iff_iff]
      refine decide_eq_true_iff.trans ⟨?_, fun h ↦ ⟨x, hx, h⟩⟩
      rintro ⟨y, hy, h⟩
      rwa [Weighted.circuit_const C c (hc _ hS hne) hx hy]
    have h := hconn col (by
      rintro S hS T hT ⟨j, h1, h2⟩
      obtain ⟨hSD, hS⟩ := Finset.mem_erase.mp hS
      obtain ⟨hTD, hT⟩ := Finset.mem_erase.mp hT
      rw [hcol S hS hSD _ (Weighted.mem_support h1 0), hcol T hT hTD _ (Weighted.mem_support h2 0)])
    intro x y
    obtain ⟨S, hS, hSD, hx⟩ := hcov x
    obtain ⟨T, hT, hTD, hy⟩ := hcov y
    rw [← hcol S hS hSD x hx, ← hcol T hT hTD y hy]
    exact h S (Finset.mem_erase.mpr ⟨hSD, hS⟩) T (Finset.mem_erase.mpr ⟨hTD, hT⟩)
  obtain ⟨C, rfl⟩ := hF.circuit D hD
  refine ⟨C, ?_⟩
  -- the other members survive the deletion
  have hkeep : ∀ S ∈ F, S ≠ C.edges → ∀ e ∈ S, e ∉ C.edges ∩ permRim n := by
    intro S hS hne e he h
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
    rcases e with x | j
    · exact hne (rim_unique hF hS hD he h1)
    · simp [permRim] at h2
  refine (Bridge.isTwoConnected_iff _ ?_ ?_ (fun e ↦ hloop e.1) ?_).mpr ?_
  · simp
    omega
  · intro v
    rw [← degree_perm v]
    refine Fintype.card_le_of_injective
      (fun h ↦ (⟨(h.1.1.1, h.1.2), h.2⟩ : (permGraph π).halfEdgesAt v)) ?_
    rintro ⟨⟨⟨e, he⟩, i⟩, h⟩ ⟨⟨⟨e', he'⟩, i'⟩, h'⟩ heq
    have h1 := congrArg (fun z : (permGraph π).halfEdgesAt v ↦ z.1.1) heq
    have h2 := congrArg (fun z : (permGraph π).halfEdgesAt v ↦ z.1.2) heq
    simp only at h1 h2
    subst h1 h2
    rfl
  · intro c hc
    exact hconst c fun S hS hne e he ↦ hc ⟨e, hkeep S hS hne e he⟩
  · rintro ⟨e, he⟩ c hc
    change c ((permGraph π).endAt e 0) = c ((permGraph π).endAt e 1)
    have hc' : ∀ S ∈ F, S ≠ C.edges → ∀ f ∈ S, f ≠ e →
        c ((permGraph π).endAt f 0) = c ((permGraph π).endAt f 1) :=
      fun S hS hne f hf hfe ↦ hc ⟨f, hkeep S hS hne f hf⟩ fun h ↦ hfe (congrArg Subtype.val h)
    by_cases hex : ∃ S ∈ F, S ≠ C.edges ∧ e ∈ S
    · obtain ⟨S, hS, hne, heS⟩ := hex
      obtain ⟨C', rfl⟩ := hF.circuit S hS
      exact Weighted.even_no_single C'.even heS c (hc' _ hS hne)
    · push Not at hex
      exact hconst c (fun S hS hne f hf ↦ hc' S hS hne f hf
        fun h ↦ hex S hS hne (h ▸ hf)) _ _

/-- A vertex whose spoke is not deleted lies on a member other than `D`. -/
theorem covered_of_spoke (D : Finset (PermEdge n)) {x : Bool × Fin n} (hx : some (lab π x) ≠ s) :
    ∃ S ∈ F, S ≠ D ∧ x ∈ (permGraph π).edgeSupport S := by
  obtain ⟨S, hS, T, hT, hne, h1, h2⟩ := exists_two hF hx
  obtain ⟨b, i⟩ := x
  by_cases h : S = D
  · exact ⟨T, hT, fun h' ↦ hne (h.trans h'.symm), mem_support_perm.mpr (Or.inr (Or.inr h2))⟩
  · exact ⟨S, hS, h, mem_support_perm.mpr (Or.inr (Or.inr h1))⟩

end Cover

theorem fullCoverStatement : FullCoverStatement := by
  intro n π F hn hF
  obtain ⟨S, hS, T, hT, hne, -, -⟩ := exists_two hF (j := ⟨0, by omega⟩) (by simp)
  obtain ⟨D, hD, -, hDc⟩ := exists_drop share_symm (cover_conn hF (by omega)) _ {S} rfl
    (by simpa using hS) (fun h ↦ hne (Finset.mem_singleton.mp (h ▸ hT)).symm)
    (Finset.singleton_nonempty S) (conn_singleton _ S)
  exact removable_of_conn hF hn hD hDc fun x ↦ covered_of_spoke hF D (by simp)

end Path
end RemovableCircuits
end GraphPuzzles
