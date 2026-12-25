module

public import GraphPuzzles.EvenCycles.AlgoStepCap3

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 4: the cycles `L_1` and `L_2`

Along the walk `W = [ent D (σ^[i] p₀) | i < |Z|]` (AlgoStepCap3), the lists `Lof I W A pos` are
the cycles `L_1(A)` (`pos = false`) and `L_2(A)` (`pos = true`) of §6 (`Pres.Lcyc`): their edges
add up to the triangles of `Z` (`Lof_add`, as `Pres.Lcyc_add_compl`), their names are distinct
(`Lof_nodup`; the arrival names `x_c` and the attachment names `x_e`), and the parity of `L_1`
changes by `z_v` when one more vertex `v` becomes active (`par_Lof_cons`, as
`Pres.parity_Lcyc_erase`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Frame

open scoped BigOperators

section L

variable {I : Inst} (hF : FrameOK I) {zs : List ℕ}
  {hcub : (frameI I).Cubic} {hZv : zs.toFinset ⊆ (frameI I).vs}
  {hZc : (frameI I).ICyc zs.toFinset}
  {T : (circOf hcub hZv hZc).restricted.EulerTour}
  (hP : WF (frameI I) (presI I))
  (hM0 : ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = false)
  (D : TourDir T) (p₀ : T.Pos)

/-- The name `x_c` of the arrival edge at the position `q`. -/
noncomputable def nA (q : T.Pos) : ℕ := nuI I (wp T q, D.arr q)

/-- The name `x_e` of the attachment edge at `q`. -/
noncomputable def nK (q : T.Pos) : ℕ := nuI I (att T q)

/-- The name of the departure edge at `q`. -/
noncomputable def nB (q : T.Pos) : ℕ := nuI I (wp T q, -(D.arr q + κP T q))

theorem firstOr_seg (act : Bool) (e : WE) (z : ℕ) : firstOr (seg I act e) z = nuI I (e.z, e.a) := by
  unfold seg; split_ifs <;> rfl

include hP hM0 in
/-- The name of the arrival edge at the next position is the name of the departure edge. -/
theorem nA_σ (q : T.Pos) : nA D (D.σ q) = nB D q := by
  unfold nA nB
  rw [← (D.mate_dep q)]
  exact ν_mate hcub hP hM0 (hZv (List.mem_toFinset.mpr (List.mem_toFinset.mp (wp_mem T q))))

include hP hM0 in
theorem nA_eq (q : T.Pos) : nA D q = nuI I (δP T (D.ρ q)) := by
  unfold nA
  rcases D.arr_dart q with h | h
  · rw [h]
  · rw [h]
    exact ν_mate hcub hP hM0 (hZv (δP_mem T _))

include hP hM0 in
theorem nA_inj {q q' : T.Pos} (h : nA D q = nA D q') : q = q' :=
  D.ρ_inj (xc_inj T hP hM0 ((nA_eq hP hM0 D q).symm.trans (h.trans (nA_eq hP hM0 D q'))))

include hP hM0 in
theorem nK_inj {q q' : T.Pos} (h : nK (I := I) q = nK q') : q = q' :=
  ν_att_inj T hP hM0 h

include hP hM0 in
theorem nA_ne_nK (q q' : T.Pos) : nA D q ≠ nK (I := I) q' := by
  rw [nA_eq hP hM0]
  exact xc_ne_xe T hP hM0 _ q'

/-- The walk. -/
noncomputable def walkT : List WE := (List.range (T.n + 1)).map fun i ↦ ent D (D.σ^[i] p₀)

theorem walkT_eq : walkT D p₀ = (List.finRange (T.n + 1)).map fun i ↦ ent D (D.σ^[i.val] p₀) :=
  range_map_eq _ _

theorem seg_ent (act : Bool) (q : T.Pos) : seg I act (ent D q) =
    if act then [(nA D q, tauI I (wp T q) (-(D.arr q + κP T q))), (nK (I := I) q,
      tauI I (wp T q) (D.arr q))]
    else [(nA D q, tauI I (wp T q) (κP T q))] := rfl

include hP hM0 in
/-- **The edges of `L`**, one segment per position. -/
theorem cycEdges_walk (f : WE → Bool) :
    (cycEdges ((walkT D p₀).flatMap fun e ↦ seg I (f e) e) : SGraph ℕ) =
      ∑ q, (pathEdges (seg I (f (ent D q)) (ent D q)) (nB D q) : SGraph ℕ) := by
  rw [walkT_eq, List.flatMap_map]
  rw [cycEdges_flatMap_finRange T.n (fun i ↦ seg I (f (ent D (D.σ^[i.val] p₀))) (ent D (D.σ^[i.val] p₀)))
    (fun i ↦ nA D (D.σ^[i.val] p₀)) (fun i z ↦ firstOr_seg _ _ z)]
  rw [← sum_orbit D p₀ (fun q ↦ (pathEdges (seg I (f (ent D q)) (ent D q)) (nB D q) : SGraph ℕ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iter_succ_mod, nA_σ hP hM0]

theorem fin3_kap : ∀ a k : Fin 3, -(a + -(a + k)) = k := by decide

theorem fin3_ne_dep : ∀ a k : Fin 3, a ≠ k → a ≠ -(a + k) := by decide

/-- The two segments at a position make up its triangle. -/
theorem seg_pair (q : T.Pos) :
    (pathEdges (seg I true (ent D q)) (nB D q) : SGraph ℕ) +
      (pathEdges (seg I false (ent D q)) (nB D q) : SGraph ℕ) = tri (presI I) (wp T q) := by
  have hne := fin3_ne_dep _ _ (D.arr_ne q)
  rw [tri_three (presI I) (wp T q) hne, fin3_kap]
  simp only [seg_ent, ite_true, pathEdges_cons, firstOr_cons, firstOr_nil, pathEdges_nil,
    Bool.false_eq_true, ite_false, nA, nK, nB, att, presI]
  mabel

include hP hM0 in
/-- **`L_1 + L_2` is the union of the triangles of `Z`** (`Pres.Lcyc_add_compl`). -/
theorem Lof_add (A : List ℕ) :
    (cycEdges (Lof I (walkT D p₀) A false) : SGraph ℕ) + cycEdges (Lof I (walkT D p₀) A true) =
      ∑ z ∈ zs.toFinset, tri (presI I) z := by
  unfold Lof
  rw [cycEdges_walk hP hM0, cycEdges_walk hP hM0, ← Finset.sum_add_distrib,
    ← sum_pos T (tri (presI I))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases hb : A.contains (ent D q).z with _ | _
  · exact seg_pair D q
  · rw [add_comm]; exact seg_pair D q

/-! ### Names -/

theorem seg_names (act : Bool) (q : T.Pos) :
    (seg I act (ent D q)).map Prod.fst = if act then [nA D q, nK q] else [nA D q] := by
  rw [seg_ent]; split_ifs <;> rfl

theorem walkT_pairwise (R : WE → WE → Prop)
    (h : ∀ q q', q ≠ q' → R (ent D q) (ent D q')) : (walkT D p₀).Pairwise R := by
  unfold walkT
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
  intro i j hi hj hij
  rw [List.mem_range] at hi hj
  exact h _ _ fun e ↦ hij (D.orb p₀ i j hi hj e)

theorem mem_walkT {e : WE} : e ∈ walkT D p₀ ↔ ∃ q, ent D q = e := by
  unfold walkT
  rw [List.mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨i, hi⟩ := (orbit_bij D p₀).2 q
    exact ⟨i.val, List.mem_range.mpr i.isLt, by rw [← hi]⟩

include hP hM0 in
/-- **The names of `L` are distinct.** -/
theorem Lof_nodup (A : List ℕ) (pos : Bool) :
    ((Lof I (walkT D p₀) A pos).map Prod.fst).Nodup := by
  unfold Lof
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun e he ↦ ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := (mem_walkT D p₀).mp he
    rw [seg_names]
    split_ifs
    · simp [nA_ne_nK hP hM0 D q q]
    · simp
  · refine walkT_pairwise D p₀ _ fun q q' hqq' ↦ ?_
    simp only [Function.onFun, seg_names]
    rw [List.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    split_ifs at ha hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb <;>
      rcases ha with rfl | rfl <;> (try rcases hb with h | h) <;>
      first
      | exact hqq' (nA_inj hP hM0 D (by assumption))
      | exact hqq' (nK_inj hP hM0 h)
      | exact nA_ne_nK hP hM0 D _ _ h
      | exact nA_ne_nK hP hM0 D _ _ hb.symm
      | exact nA_ne_nK hP hM0 D _ _ h.symm

theorem mem_Lof_names (A : List ℕ) (pos : Bool) {v : ℕ} :
    v ∈ (Lof I (walkT D p₀) A pos).map Prod.fst ↔
      (∃ q, v = nA D q) ∨ ∃ q, (A.contains (wp T q) == pos) = true ∧ v = nK q := by
  unfold Lof
  rw [List.map_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨q, rfl⟩ := (mem_walkT D p₀).mp he
    rw [seg_names] at hv
    split_ifs at hv with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl ⟨q, rfl⟩
      · exact Or.inr ⟨q, h, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      exact Or.inl ⟨q, hv⟩
  · rintro (⟨q, rfl⟩ | ⟨q, h, rfl⟩)
    · refine ⟨ent D q, (mem_walkT D p₀).mpr ⟨q, rfl⟩, ?_⟩
      rw [seg_names]; split_ifs <;> simp
    · refine ⟨ent D q, (mem_walkT D p₀).mpr ⟨q, rfl⟩, ?_⟩
      rw [seg_names]
      have : (A.contains (ent D q).z == pos) = true := h
      rw [ite_eq_left this]; simp

theorem length_Lof (A : List ℕ) (pos : Bool) : T.n + 1 ≤ (Lof I (walkT D p₀) A pos).length := by
  unfold Lof walkT
  rw [List.length_flatMap, List.map_map]
  have : ∀ i ∈ List.range (T.n + 1), 1 ≤ ((fun e ↦ (seg I (A.contains e.z == pos) e).length) ∘
      fun i ↦ ent D (D.σ^[i] p₀)) i := by
    intro i _
    simp only [Function.comp, seg]
    split_ifs <;> simp
  calc T.n + 1 = ((List.range (T.n + 1)).map fun _ ↦ 1).sum := by simp
    _ ≤ _ := List.sum_le_sum this

/-! ### Parities -/

theorem par_flatMap {β : Type*} (l : List β) (f : β → List (ℕ × F₂)) :
    par (l.flatMap f) = (l.map fun x ↦ par (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [par]

theorem par_Lof (A : List ℕ) (pos : Bool) :
    par (Lof I (walkT D p₀) A pos) =
      ∑ q, par (seg I (A.contains (wp T q) == pos) (ent D q)) := by
  unfold Lof
  rw [par_flatMap, walkT_eq, List.map_map, ← Fin.sum_univ_def]
  exact sum_orbit D p₀ (fun q ↦ par (seg I (A.contains (wp T q) == pos) (ent D q)))

/-- The two segments at a position have the parity `z` of its vertex. -/
theorem par_seg_add (q : T.Pos) :
    par (seg I true (ent D q)) + par (seg I false (ent D q)) = z (presI I) (wp T q) := by
  have hne := fin3_ne_dep _ _ (D.arr_ne q)
  rw [z_three (presI I) (wp T q) hne, fin3_kap]
  simp only [seg_ent, ite_true, Bool.false_eq_true, ite_false, par, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  show _ = tauI I (wp T q) (κP T q) + tauI I (wp T q) (-(D.arr q + κP T q)) +
    tauI I (wp T q) (D.arr q)
  abel

theorem sgn_pathEdges (l : List (ℕ × F₂)) (y : ℕ) : sgn (pathEdges l y : SGraph ℕ) = par l := by
  induction l with
  | nil => simp [par]
  | cons p l ih =>
    rw [pathEdges_cons, ← Multiset.cons_coe, sgn_cons, ih]
    simp [par]

theorem sgn_cycEdges (l : List (ℕ × F₂)) : sgn (cycEdges l : SGraph ℕ) = par l := by
  cases l with
  | nil => simp [par, cycEdges]
  | cons p l => exact sgn_pathEdges _ _

/-! ### The choice of `A` -/

theorem walkT_head : walkT D p₀ = ent D p₀ :: (List.range T.n).map fun i ↦ ent D (D.σ^[i + 1] p₀) := by
  unfold walkT
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

include hcub hP hM0 in
/-- **The choice of `A`** (§6): `A = {z_a, z_b}` if `L_1` is even, else one more vertex; then
`L_1(A)` is even. -/
theorem chooseA_spec (hz : ∀ v ∈ zs.toFinset, z (presI I) v = 1) (hZ3 : 3 ≤ zs.toFinset.card)
    {za zb : ℕ} (hza : wp T p₀ = za) (hzb : zb ∈ zs.toFinset) (hab : za ≠ zb) :
    let A := chooseA I (walkT D p₀) za zb
    A.Nodup ∧ (∀ x ∈ A, x ∈ zs.toFinset) ∧ za ∈ A ∧ zb ∈ A ∧
      (A.length = 2 ∨ A.length = 3) ∧ par (Lof I (walkT D p₀) A false) = 0 ∧
      (A = [za, zb] ∨ ∃ zc, A = [za, zb, zc]) := by
  intro A
  have hzaZ : za ∈ zs.toFinset := hza ▸ wp_mem T p₀
  by_cases h0 : par (Lof I (walkT D p₀) [za, zb] false) = 0
  · have hA : A = [za, zb] := ite_eq_left h0
    rw [hA]
    refine ⟨by simp [hab], ?_, by simp, by simp, Or.inl rfl, h0, Or.inl rfl⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · -- a third vertex
    obtain ⟨qc, hqc⟩ : ∃ q, wp T q ≠ za ∧ wp T q ≠ zb := by
      by_contra hall
      push Not at hall
      have hsub : zs.toFinset ⊆ {za, zb} := fun x hx ↦ by
        obtain ⟨q, rfl⟩ := wp_surj T hx
        by_cases h : wp T q = za
        · simp [h]
        · simp [hall q h]
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      omega
    have hfind : ∃ e, (walkT D p₀).find? (fun e ↦ e.z != za && e.z != zb) = some e := by
      apply Option.isSome_iff_exists.mp
      rw [List.find?_isSome]
      exact ⟨ent D qc, (mem_walkT D p₀).mpr ⟨qc, rfl⟩, by simp [ent, hqc.1, hqc.2]⟩
    obtain ⟨e, he⟩ := hfind
    have heW := List.mem_of_find?_eq_some he
    have hep := List.find?_some he
    obtain ⟨q', rfl⟩ := (mem_walkT D p₀).mp heW
    simp only [ent, bne_iff_ne, ne_eq, Bool.and_eq_true] at hep
    have hA : A = [za, zb, wp T q'] := by
      show chooseA I (walkT D p₀) za zb = _
      rw [chooseA, ite_eq_right h0, he]
      rfl
    rw [hA]
    refine ⟨by simp [hab, Ne.symm hep.1, Ne.symm hep.2], ?_, by simp, by simp, Or.inr rfl, ?_,
      Or.inr ⟨_, rfl⟩⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hzaZ
      · exact hzb
      · exact wp_mem T q'
    · rw [par_Lof] at h0 ⊢
      have hd : ∀ q, par (seg I ([za, zb, wp T q'].contains (wp T q) == false) (ent D q)) =
          par (seg I ([za, zb].contains (wp T q) == false) (ent D q)) +
            if q = q' then 1 else 0 := by
        intro q
        by_cases hq : q = q'
        · subst hq
          rw [ite_eq_left rfl]
          have h1 : [za, zb, wp T q].contains (wp T q) = true := by simp
          have h2 : [za, zb].contains (wp T q) = false := by simpa using hep
          rw [h1, h2]
          have := par_seg_add D q
          rw [hz _ (wp_mem T q)] at this
          show par (seg I false (ent D q)) = par (seg I true (ent D q)) + 1
          linear_combination (norm := f2norm) this.symm
        · rw [ite_eq_right hq, add_zero]
          have hne : wp T q ≠ wp T q' := fun h ↦ hq (wp_injective T h)
          congr 3
          simp [hne]
      rw [Finset.sum_congr rfl fun q _ ↦ hd q, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      have := F₂_eq_add_one_of_ne _ _ h0
      rw [zero_add] at this
      rw [this]; rfl

/-! ### The head of `L_2` -/

/-- `L_2(A)` starts at `z_a = wp p₀` with its two steps `x_c`, `x_{e_a}`. -/
theorem Lof_true_head (A : List ℕ) (hA : wp T p₀ ∈ A) :
    ∃ σa σk R, Lof I (walkT D p₀) A true = (nA D p₀, σa) :: (nK (I := I) p₀, σk) :: R := by
  unfold Lof
  rw [walkT_head, List.flatMap_cons]
  have : (A.contains (ent D p₀).z == true) = true := by simp [ent, hA]
  rw [this, seg_ent, ite_eq_left rfl]
  exact ⟨_, _, _, rfl⟩

end L

end GraphPuzzles.EvenCycles.Algo.StepCap
