module

public import GraphPuzzles.SignedPermutationSnarks.S9SglCount

@[expose] public section

/-!
# A failed test has a component with more than one vertex

The step *There is a component with more than one vertex* of the proof of Lemma 9.11 of
*Graph Puzzles V.8* (`S9NotAllSingleStatement`). If every edge of the test graph meets `S`, then
membership in `S` alternates along the `A`-path, the spoke paths carry this over to the
`B`-paths, and there the equal consecutive entries are the breaks. So `D ≤ 1`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Sgl

variable {ι : Type} [DecidableEq ι] {Θ : TestGraph ι} {S : Finset (TV ι)}

theorem u_mem_verts {i : ι} (h : i ∈ Θ.A) : TV.u i ∈ Θ.verts := by
  simp [TestGraph.verts, h]

theorem v_mem_verts {i : ι} (h : i ∈ Θ.A) : TV.v i ∈ Θ.verts := by
  simp [TestGraph.verts, h]

theorem w_mem_verts {i : ι} (h : i ∈ Θ.A) (ht : Θ.t i = true) : TV.w i ∈ Θ.verts := by
  simp [TestGraph.verts, h, ht]

theorem z_mem_verts (h : Θ.hasZ = true) : TV.z ∈ Θ.verts := by
  simp [TestGraph.verts, h]

theorem mem_of_one (hQ : Θ.Q ⊆ S) {x : TV ι} (h : (x, true) ∈ Θ.ends) : x ∈ S :=
  hQ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x, true), List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩))

omit [DecidableEq ι] in
theorem endPair_ends (mk : ι → TV ι) {l : List ι} (hl : l ≠ []) (g g' : Bool) :
    (∀ i, l.head? = some i → (mk i, g) ∈ endPair mk l g g') ∧
      ∀ i, l.getLast? = some i → (mk i, g') ∈ endPair mk l g g' := by
  obtain ⟨i, hi⟩ : ∃ i, l.head? = some i := ⟨_, List.head?_eq_some_head hl⟩
  obtain ⟨i', hi'⟩ : ∃ i, l.getLast? = some i := ⟨_, List.getLast?_eq_some_getLast hl⟩
  simp [endPair, hi, hi']

/-- The set `S` meets every edge of `Θ`. -/
def Meets (Θ : TestGraph ι) (S : Finset (TV ι)) : Prop :=
  ∀ x ∈ Θ.verts, ∀ y ∈ Θ.verts, 0 < Θ.arcW x y → x ∈ S ∨ y ∈ S

/-- An edge of weight `2` has exactly one end in `S`. -/
theorem spoke_edge (hM : Meets Θ S) (hw : Θ.wIn S ≤ 1) {x y : TV ι} (hx : x ∈ Θ.verts)
    (hy : y ∈ Θ.verts) (h : Θ.arcW x y = 2) : x ∈ S ↔ y ∉ S := by
  constructor
  · intro h1 h2
    have := arcW_le_wIn Θ S h1 h2
    omega
  · intro h2
    exact (hM x hx y hy (by omega)).resolve_right h2

/-- Membership in `S` alternates along the spoke path. -/
theorem spoke_path (hM : Meets Θ S) (hw : Θ.wIn S ≤ 1) {i : ι} (hi : i ∈ Θ.A) :
    (TV.u i ∈ S ↔ TV.v i ∈ S) ↔ Θ.t i = true := by
  cases ht : Θ.t i with
  | false =>
    have := spoke_edge hM hw (u_mem_verts hi) (v_mem_verts hi)
      (by simp [TestGraph.arcW, hi, ht])
    simp only [Bool.false_eq_true, iff_false]
    tauto
  | true =>
    have h1 := spoke_edge hM hw (u_mem_verts hi) (w_mem_verts hi ht)
      (by simp [TestGraph.arcW, hi, ht])
    have h2 := spoke_edge hM hw (w_mem_verts hi ht) (v_mem_verts hi)
      (by simp [TestGraph.arcW, hi, ht])
    simp only [iff_true]
    tauto

/-- The three paths: the indicators alternate on the `A`-path and begin with `1`, and the
`B`-paths have together at most one pair of equal consecutive entries. -/
theorem paths (hG : Θ.Good) (ha' : Θ.hasZ = true → Θ.a' = true) (hQ : Θ.Q ⊆ S)
    (hz : TV.z ∉ S) (hM : Meets Θ S) (hle : Θ.zerosIn S + Θ.wIn S ≤ 1) :
    (∀ i ∈ Θ.A, (TV.u i ∈ S ↔ Even (Θ.A.idxOf i))) ∧
    eqCount id ((!Θ.e) :: (Θ.E.map (ind S .v) ++ [!Θ.e'])) ≤ 1 ∧
    (Θ.hasZ = true → eqCount id ((!Θ.e) :: (Θ.E.map (ind S .v) ++ [!Θ.e'])) +
      eqCount id ((!Θ.f) :: (Θ.F.map (ind S .v) ++ [!Θ.f'])) ≤ 1) := by
  have hAne : Θ.A ≠ [] := by
    intro h
    have := hG.two
    simp [h] at this
  have hEA : ∀ i ∈ Θ.E, i ∈ Θ.A := fun i hi ↦ hG.perm.subset (List.mem_append_left _ hi)
  have hFA : ∀ i ∈ Θ.F, i ∈ Θ.A := fun i hi ↦ hG.perm.subset (List.mem_append_right _ hi)
  -- the ends of the `A`-path
  have hzA : Θ.hasZ = true → ∀ i, (Θ.A.head? = some i ∨ Θ.A.getLast? = some i) → TV.u i ∈ S := by
    intro hZ i hi
    have hiA : i ∈ Θ.A := hi.elim List.mem_of_mem_head? List.mem_of_getLast?
    exact (hM _ (z_mem_verts hZ) _ (u_mem_verts hiA)
      (by simp [TestGraph.arcW, hZ, hi])).resolve_left hz
  have hAend : Θ.hasZ = false → ∀ x ∈ endPair .u Θ.A Θ.a Θ.a', x ∈ Θ.ends := by
    intro hZ x hx
    simp [TestGraph.ends, hZ, hx]
  have hEend : ∀ x ∈ endPair .v Θ.E Θ.e Θ.e', x ∈ Θ.ends := by
    intro x hx
    simp [TestGraph.ends, hx]
  have hFend : ∀ x ∈ endPair .v Θ.F Θ.f Θ.f', x ∈ Θ.ends := by
    intro x hx
    simp [TestGraph.ends, hx]
  have dA := delta_eq S .u hAne Θ.a Θ.a'
    (fun i i' h ↦ hM _ (u_mem_verts (consec_mem h).1) _ (u_mem_verts (consec_mem h).2)
      (by simp [TestGraph.arcW, h]))
    (fun hg i hi ↦ by
      cases hZ : Θ.hasZ with
      | true => exact hzA hZ i (.inl hi)
      | false => exact mem_of_one hQ (hAend hZ _ (hg ▸ (endPair_ends .u hAne Θ.a Θ.a').1 i hi)))
    (fun hg i hi ↦ by
      cases hZ : Θ.hasZ with
      | true => exact hzA hZ i (.inr hi)
      | false => exact mem_of_one hQ (hAend hZ _ (hg ▸ (endPair_ends .u hAne Θ.a Θ.a').2 i hi)))
  have dE := delta_eq S .v hG.E_ne Θ.e Θ.e'
    (fun i i' h ↦ hM _ (v_mem_verts (hEA _ (consec_mem h).1)) _
      (v_mem_verts (hEA _ (consec_mem h).2)) (by simp [TestGraph.arcW, h]))
    (fun hg i hi ↦ mem_of_one hQ (hEend _ (hg ▸ (endPair_ends .v hG.E_ne Θ.e Θ.e').1 i hi)))
    (fun hg i hi ↦ mem_of_one hQ (hEend _ (hg ▸ (endPair_ends .v hG.E_ne Θ.e Θ.e').2 i hi)))
  have hw := both_le_wIn Θ S hG.nodup (hG.perm.nodup_iff.mpr hG.nodup)
  have hzer := zerosIn_eq Θ S
  have hzA0 : zer S .u Θ.A Θ.a Θ.a' ≤ if Θ.hasZ then 0 else zer S .u Θ.A Θ.a Θ.a' := by
    cases hZ : Θ.hasZ with
    | false => simp
    | true =>
      obtain ⟨i, hi⟩ : ∃ i, Θ.A.head? = some i := ⟨_, List.head?_eq_some_head hAne⟩
      obtain ⟨i', hi'⟩ : ∃ i, Θ.A.getLast? = some i := ⟨_, List.getLast?_eq_some_getLast hAne⟩
      simp [zer, endPair, hi, hi', hG.a_true, ha' hZ]
  have par := eqCount_parity (!Θ.a') (!Θ.a) (Θ.A.map (ind S .u))
  have hA0 : eqCount id ((!Θ.a) :: (Θ.A.map (ind S .u) ++ [!Θ.a'])) = 0 := by
    have hodd := hG.oddA
    rw [List.length_map] at par
    rw [Nat.even_iff] at par
    rw [Nat.odd_iff] at hodd
    have h1 : (!Θ.a).toNat + Θ.a.toNat = 1 := by cases Θ.a <;> rfl
    have h2 : (!Θ.a').toNat + Θ.a'.toNat = 1 := by cases Θ.a' <;> rfl
    omega
  refine ⟨fun i hi ↦ ?_, by omega, fun hZ ↦ ?_⟩
  · have := alt_of_eqCount _ _ _ hA0 (Θ.A.idxOf i) (ind S .u i)
      (by rw [List.getElem?_map, getElem?_idxOf_of_mem hi]; rfl)
    rw [hG.a_true] at this
    simpa [ind] using this
  · have hFne := (hG.F_ne hZ).1
    have dF := delta_eq S .v hFne Θ.f Θ.f'
      (fun i i' h ↦ hM _ (v_mem_verts (hFA _ (consec_mem h).1)) _
        (v_mem_verts (hFA _ (consec_mem h).2)) (by simp [TestGraph.arcW, h]))
      (fun hg i hi ↦ mem_of_one hQ (hFend _ (hg ▸ (endPair_ends .v hFne Θ.f Θ.f').1 i hi)))
      (fun hg i hi ↦ mem_of_one hQ (hFend _ (hg ▸ (endPair_ends .v hFne Θ.f Θ.f').2 i hi)))
    omega

omit [DecidableEq ι] in
/-- The extended sequence of the values `R` along a path from `x` to `y`. -/
theorem eqCount_bits (R : ι → Bool) (x y : ι) (l : List ι) :
    eqCount id (R x :: (l.map R ++ [R y])) = eqCount R (x :: l ++ [y]) := by
  have := eqCount_map R id (x :: l ++ [y])
  simpa using this

omit [DecidableEq ι] in
/-- The same for the complementary bits. -/
theorem eqCount_bits_not (R : ι → Bool) (x y : ι) (l : List ι) :
    eqCount id ((!R x) :: (l.map (fun i ↦ !R i) ++ [!R y])) = eqCount R (x :: l ++ [y]) := by
  rw [← eqCount_not R (x :: l ++ [y]), ← eqCount_bits]

/-- The label after `x` in the first row is `A`-adjacent to `x`. -/
theorem aAdj_cycNext {T : Strip ι} (h5 : 2 ≤ T.len) {x : ι} (hx : x ∈ T.α) :
    T.AAdj x (cycNext T.α x) := by
  have hlt : (T.α.idxOf x + 1) % T.α.length < T.α.length :=
    Nat.mod_lt _ (List.length_pos_of_mem hx)
  have he : cycNext T.α x = T.α[(T.α.idxOf x + 1) % T.α.length] := by
    simp [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hidx : T.α.idxOf (cycNext T.α x) = (T.α.idxOf x + 1) % T.α.length := by
    rw [he]
    exact T.nodup.idxOf_getElem _ hlt
  refine ⟨hx, by rw [he]; exact List.getElem_mem _, fun h ↦ ?_, .inl hidx.symm⟩
  rw [← h] at hidx
  have hxl := List.idxOf_lt_length_iff.mpr hx
  have h5' : 2 ≤ T.α.length := h5
  rcases Nat.lt_or_ge (T.α.idxOf x + 1) T.α.length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hidx
    omega
  · rw [show T.α.idxOf x + 1 = T.α.length by omega, Nat.mod_self] at hidx
    omega

/-- **Proof of Lemma 9.11, *There is a component with more than one vertex*.** -/
theorem s9NotAllSingleStatement (hBit : S9BreakBitStatement) (hNo : S9NoIntervalStatement)
    (hArc : S9ArcStatement) (hGood : S9TestGoodStatement) : S9NotAllSingleStatement := by
  intro ι _ T Θ h1 h3 h4 hT _ S _ hQ hz hle
  by_contra hcon
  have hM : Meets Θ S := by
    intro x hx y hy hxy
    by_contra h
    rw [not_or] at h
    exact hcon ⟨x, Finset.mem_sdiff.mpr ⟨hx, h.1⟩, y, Finset.mem_sdiff.mpr ⟨hy, h.2⟩, .inl hxy⟩
  have hw : Θ.wIn S ≤ 1 := by omega
  have hD := h1.breaks
  obtain ⟨hg1, hg2⟩ := hGood ι T h1.odd h1.five
  rcases hT with ⟨d, r, ⟨hr, hRr, -⟩, rfl⟩ | ⟨x, hx, h5, rfl⟩
  · have hG := (hg1 d r hr hRr).1
    obtain ⟨hA, hE, -⟩ := paths hG (fun h ↦ by simp [Strip.testR] at h) hQ hz hM hle
    have hB : ∀ i ∈ (T.testR d r).E, ind S .v i = !T.bitR i := by
      intro i hi
      have hiA : i ∈ (T.testR d r).A := hG.perm.subset (List.mem_append_left _ hi)
      have h1 := hA i hiA
      have h2 := spoke_path hM hw hiA
      have h3 : (T.testR d r).t i = true ↔
          Odd ((T.testR d r).A.idxOf i + 1 + (T.bitR i).toNat) := by simp [Strip.testR]
      rw [h3, h1] at h2
      by_cases hj : Even ((T.testR d r).A.idxOf i) <;> cases hR : T.bitR i <;>
        simp_all [ind, Nat.odd_add, Nat.even_add_one]
    rw [List.map_congr_left hB] at hE
    have hb := (hBit ι T h1.odd).2 r hr
    have he : (!(T.testR d r).e) = !T.bitR r := by rw [hRr]; rfl
    have he' : (!(T.testR d r).e') = !T.bitR r := by rw [hRr]; rfl
    rw [he, he', eqCount_bits_not] at hE
    have : T.breaks ≤ 1 := hb.trans_le hE
    omega
  · have hadj := aAdj_cycNext (by have := h1.five; omega) hx
    have hnb : ¬ T.BAdj x (cycNext T.α x) := fun h ↦
      (hNo ι T h1 h3 h4 h5).2 _ _ ⟨hadj, h⟩
    have hG := (hg2 x hx hnb).1
    obtain ⟨hA, -, hEF⟩ := paths hG (fun _ ↦ rfl) hQ hz hM hle
    have hEF := hEF rfl
    obtain ⟨-, -, -, -, -, hb, -⟩ :=
      hArc ι T x (cycNext T.α x) h1.odd hx hadj.2.1 hadj.2.2.1 hnb
    have hd := (List.nodup_append.mp (hG.perm.nodup_iff.mpr hG.nodup)).2.2
    have key : ∀ i ∈ (T.testE x).A,
        ind S .v i = ((!T.bitR i) ^^ decide (i ∈ (T.testE x).F)) := by
      intro i hiA
      have h1 := hA i hiA
      have h2 := spoke_path hM hw hiA
      have h3 : (T.testE x).t i = true ↔ Odd ((T.testE x).A.idxOf i + 1 + (T.bitR i).toNat +
          if i ∈ (T.testE x).F then 1 else 0) := decide_eq_true_iff
      rw [h3, h1] at h2
      by_cases hj : Even ((T.testE x).A.idxOf i) <;> cases hR : T.bitR i <;>
        by_cases hF : i ∈ (T.testE x).F <;>
        simp_all [ind, Nat.odd_add, Nat.even_add_one]
    have hE : ∀ i ∈ (T.testE x).E, ind S .v i = !T.bitR i := by
      intro i hi
      rw [key i (hG.perm.subset (List.mem_append_left _ hi))]
      simp [show i ∉ (T.testE x).F from fun h ↦ hd i hi i h rfl]
    have hF : ∀ i ∈ (T.testE x).F, ind S .v i = T.bitR i := by
      intro i hi
      rw [key i (hG.perm.subset (List.mem_append_right _ hi))]
      simp [hi]
    rw [List.map_congr_left hE, List.map_congr_left hF] at hEF
    have hf : (!(T.testE x).f) = T.bitR x := Bool.not_not _
    have hf' : (!(T.testE x).f') = T.bitR (cycNext T.α x) := Bool.not_not _
    have he : (!(T.testE x).e) = !T.bitR x := rfl
    have he' : (!(T.testE x).e') = !T.bitR (cycNext T.α x) := rfl
    rw [hf, hf', he, he', eqCount_bits_not, eqCount_bits] at hEF
    have : T.breaks ≤ 1 := hb.trans_le hEF
    omega

end S9Sgl
end SignedPermutationSnarks
end GraphPuzzles
