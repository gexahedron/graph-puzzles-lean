module

public import GraphPuzzles.EvenCycles.AlgoStepCap4
public import GraphPuzzles.EvenCycles.AlgoStepCap7
public import GraphPuzzles.EvenCycles.BridgePath5

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 8: what the plan computes

The pair search finds two attachment darts separated by every bridge of `O` (`findPair_spec`,
from `BridgePath5.attach_pair`); the walk of the plan is the Euler tour of `Z` (`pW_eq`); the
set `A` is that of §6 (`pA_spec`); `L_2(A)`, rotated, starts at the active name `x_{e_a}`
(`pL2r_eq`), and its cuts at the active names are the two or three arcs of §6 (`arcs2`,
`arcs3`), whose inner names are names `x_c`, not in `H_O`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Frame

open scoped BigOperators

section Pair

variable {I : Inst} (hF : FrameOK I) {zs : List ℕ}
  {hcub : (frameI I).Cubic} {hZv : zs.toFinset ⊆ (frameI I).vs}
  {hZc : (frameI I).ICyc zs.toFinset}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)

include hF in
/-- **The pair search succeeds** (§6, Lemma 5.1 and the choice of `e_a`, `e_b`). -/
theorem findPair_spec (h3 : (frameI I).ThreeEC)
    (hOc : (frameI I).RConn ((frameI I).vs \ zs.toFinset))
    (hno : ∀ X₁ X₂ X₃, (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X₁ →
      (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X₂ →
      (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X₃ →
      Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False) :
    ∃ pa pb : T.Pos, wp T pa = pza I zs ∧ wp T pb = pzb I zs ∧ pa ≠ pb ∧
      ∀ X, (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X →
        ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X) := by
  obtain ⟨da, db, hda, hdb, hdab, hma, hmb, hsep0⟩ := attach_pair hcub h3 hZv hZc hOc hno
  obtain ⟨qa, hqa⟩ := att_of_mem T hda hma
  obtain ⟨qb, hqb⟩ := att_of_mem T hdb hmb
  set f : ℕ × ℕ → Bool := fun p ↦
    p.1 != p.2 && sideOK I zs (attO I zs p.1).1 (attO I zs p.2).1 with hf
  have hfq : f (wp T qa, wp T qb) = true := by
    simp only [hf, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h ↦ hdab ?_, ?_⟩
    · rw [← hqa, ← hqb]; exact h
    · rw [attO_eq hF T, attO_eq hF T, sideOK_iff hF zs hOc]
      have ha : tA T qa = (frameI I).mate da := by rw [tA, hqa]
      have hb : tA T qb = (frameI I).mate db := by rw [tA, hqb]
      rw [ha, hb]
      exact hsep0
  have hmem : (wp T qa, wp T qb) ∈ zs.flatMap fun a ↦ zs.map fun b ↦ (a, b) := by
    rw [List.mem_flatMap]
    exact ⟨wp T qa, List.mem_toFinset.mp (wp_mem T qa),
      List.mem_map.mpr ⟨wp T qb, List.mem_toFinset.mp (wp_mem T qb), rfl⟩⟩
  obtain ⟨pr, hpr⟩ : ∃ pr, (zs.flatMap fun a ↦ zs.map fun b ↦ (a, b)).find? f = some pr :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmem, hfq⟩)
  have hprf := List.find?_some hpr
  have hprm := List.mem_of_find?_eq_some hpr
  have hfp : findPair I zs = pr := by
    unfold findPair
    rw [← hf, hpr]
    rfl
  rw [List.mem_flatMap] at hprm
  obtain ⟨a, ha, hab⟩ := hprm
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hab
  simp only [hf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hprf
  obtain ⟨pa, rfl⟩ := wp_surj T (List.mem_toFinset.mpr ha)
  obtain ⟨pb, rfl⟩ := wp_surj T (List.mem_toFinset.mpr hb)
  refine ⟨pa, pb, by rw [pza, hfp], by rw [pzb, hfp], fun h ↦ hprf.1 (by rw [h]), ?_⟩
  have := (sideOK_iff hF zs hOc _ _).mp hprf.2
  rwa [attO_eq hF T, attO_eq hF T] at this

end Pair

section Plan

variable {I : Inst} (hF : FrameOK I) {zs : List ℕ} (hnd : zs.Nodup)
  {hcub : (frameI I).Cubic} {hZv : zs.toFinset ⊆ (frameI I).vs}
  {hZc : (frameI I).ICyc zs.toFinset}
  {T : (circOf hcub hZv hZc).restricted.EulerTour}
  (hP : WF (frameI I) (presI I))
  (hM0 : ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = false)
  (D : TourDir T) {p₀ pb : T.Pos} (hpa : wp T p₀ = pza I zs) (hpb : wp T pb = pzb I zs)
  (hD : D.arr p₀ = κP T p₀ + 1)

include hF hnd hpa hD in
theorem pW_eq : pW I zs = walkT D p₀ := by
  unfold pW; rw [← hpa]; exact walk_eq hF hnd p₀ D hD

include hF hpa in
theorem pda_eq : pda I zs = tA T p₀ := by unfold pda; rw [← hpa]; exact attO_eq hF T p₀

include hF hpb in
theorem pdb_eq : pdb I zs = tA T pb := by unfold pdb; rw [← hpb]; exact attO_eq hF T pb

include hF hnd hpa hpb hD in
theorem pA_eq : pA I zs = chooseA I (walkT D p₀) (wp T p₀) (wp T pb) := by
  unfold pA; rw [pW_eq hF hnd D hpa hD, ← hpa, ← hpb]

include hF hnd hP hM0 hpa hpb hD in
/-- **The set `A`** of §6. -/
theorem pA_spec (hab : p₀ ≠ pb) (hz : ∀ v ∈ zs.toFinset, z (presI I) v = 1)
    (hZ3 : 3 ≤ zs.toFinset.card) :
    (pA I zs).Nodup ∧ (∀ x ∈ pA I zs, x ∈ zs.toFinset) ∧ wp T p₀ ∈ pA I zs ∧
      wp T pb ∈ pA I zs ∧ ((pA I zs).length = 2 ∨ (pA I zs).length = 3) ∧
      par (Lof I (walkT D p₀) (pA I zs) false) = 0 ∧
      (pA I zs = [wp T p₀, wp T pb] ∨ ∃ zc, pA I zs = [wp T p₀, wp T pb, zc]) := by
  rw [pA_eq hF hnd D hpa hpb hD]
  exact chooseA_spec hP hM0 D p₀ hz hZ3 rfl (wp_mem T pb) (fun h ↦ hab (wp_injective T h))

theorem nK_eq (q : T.Pos) : nK (I := I) q = nuI I (att T q) := rfl

include hF in
theorem xeOf_wp (q : T.Pos) : xeOf I zs (wp T q) = nK q := xeOf_eq hF T q

/-! ### `L_2`, rotated -/

include hF hnd hpa hD in
theorem pL2r_eq (hA : wp T p₀ ∈ pA I zs) :
    ∃ σa σk R, Lof I (walkT D p₀) (pA I zs) true = (nA D p₀, σa) :: (nK (I := I) p₀, σk) :: R ∧
      pL2r I zs = (nK p₀, σk) :: (R ++ [(nA D p₀, σa)]) := by
  obtain ⟨σa, σk, R, h⟩ := Lof_true_head D p₀ (pA I zs) hA
  refine ⟨σa, σk, R, h, ?_⟩
  unfold pL2r
  rw [pW_eq hF hnd D hpa hD, h]
  rfl

include hF hnd hP hM0 hpa hD in
theorem L2r_facts (hA : wp T p₀ ∈ pA I zs) :
    py0 I zs = nK p₀ ∧ ((pL2r I zs).map Prod.fst).Nodup ∧
      (∀ v, v ∈ (pL2r I zs).map Prod.fst ↔
        v ∈ (Lof I (walkT D p₀) (pA I zs) true).map Prod.fst) ∧
      (cycEdges (pL2r I zs) : SGraph ℕ) = cycEdges (Lof I (walkT D p₀) (pA I zs) true) ∧
      ∃ σk R', pL2r I zs = (nK p₀, σk) :: R' := by
  obtain ⟨σa, σk, R, h, h'⟩ := pL2r_eq hF hnd D hpa hD hA
  have hperm : (Lof I (walkT D p₀) (pA I zs) true).Perm (pL2r I zs) := by
    rw [h, h']
    exact List.perm_append_comm (l₁ := [(nA D p₀, σa)]) (l₂ := (nK p₀, σk) :: R)
  refine ⟨by rw [py0, h']; rfl, ?_, fun v ↦ ?_, ?_, ⟨σk, _, h'⟩⟩
  · exact (hperm.map Prod.fst).nodup_iff.mp (Lof_nodup hP hM0 D p₀ _ _)
  · exact (hperm.map Prod.fst).mem_iff.symm
  · rw [h, h']
    exact (Multiset.coe_eq_coe.mpr
      (cycEdges_append_perm [(nA D p₀, σa)] ((nK p₀, σk) :: R))).symm

include hF in
theorem mem_pys (hAZ : ∀ x ∈ pA I zs, x ∈ zs.toFinset) {y : ℕ} :
    y ∈ pys I zs ↔ ∃ q, wp T q ∈ pA I zs ∧ y = nK q := by
  unfold pys
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨q, rfl⟩ := wp_surj T (hAZ x hx)
    exact ⟨q, hx, xeOf_wp hF q⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨wp T q, hq, xeOf_wp hF q⟩

theorem active_mem {q : T.Pos} (hq : wp T q ∈ pA I zs) :
    nK q ∈ (Lof I (walkT D p₀) (pA I zs) true).map Prod.fst :=
  (mem_Lof_names D p₀ _ _).mpr (Or.inr ⟨q, by simp [hq], rfl⟩)

include hF hP hM0 in
/-- **The inner names of the arcs are not in `H_O`.** -/
theorem L2_fresh (hAZ : ∀ x ∈ pA I zs, x ∈ zs.toFinset) {v : ℕ}
    (hv : v ∈ (Lof I (walkT D p₀) (pA I zs) true).map Prod.fst) (hvy : v ∉ pys I zs) :
    ¬ VMem v (∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u) := by
  rcases (mem_Lof_names D p₀ _ _).mp hv with ⟨q, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [nA_eq hP hM0 D q]
    exact xc_not_vmem_HO T hP hM0 _
  · exfalso
    apply hvy
    refine (mem_pys hF hAZ).mpr ⟨q, ?_, rfl⟩
    simpa using hq

include hF hP hM0 in
theorem zOfName_eq (hAZ : ∀ x ∈ pA I zs, x ∈ zs.toFinset) {q : T.Pos} (hq : wp T q ∈ pA I zs) :
    zOfName I zs (nK q) = wp T q := by
  unfold zOfName
  obtain ⟨z', hz'⟩ : ∃ z', (pA I zs).find? (fun z ↦ xeOf I zs z == nK q) = some z' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨wp T q, hq, by rw [xeOf_wp hF]; simp⟩)
  have h1 := List.find?_some hz'
  have h2 := List.mem_of_find?_eq_some hz'
  rw [hz']
  obtain ⟨q', rfl⟩ := wp_surj T (hAZ _ h2)
  rw [xeOf_wp hF, beq_iff_eq] at h1
  rw [nK_inj hP hM0 h1]
  rfl

theorem card_Apos (hAnd : (pA I zs).Nodup) (hAZ : ∀ x ∈ pA I zs, x ∈ zs.toFinset) :
    (Finset.univ.filter fun q ↦ wp T q ∈ pA I zs).card = (pA I zs).length := by
  rw [← Finset.card_image_of_injective _ (wp_injective T), ← List.toFinset_card_of_nodup hAnd]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · intro hx
    obtain ⟨q, rfl⟩ := wp_surj T (hAZ x hx)
    exact ⟨q, hx, rfl⟩

/-! ### The arcs -/

theorem cycEdges_split3 (x y w : ℕ) (s t u : F₂) (m m' m'' : List (ℕ × F₂)) :
    (cycEdges ((x, s) :: m ++ (y, t) :: m' ++ (w, u) :: m'') : SGraph ℕ) =
      (pathEdges ((x, s) :: m) y : SGraph ℕ) + pathEdges ((y, t) :: m') w +
        pathEdges ((w, u) :: m'') x := by
  have : cycEdges ((x, s) :: m ++ (y, t) :: m' ++ (w, u) :: m'') =
      pathEdges ((x, s) :: m ++ ((y, t) :: m' ++ (w, u) :: m'')) x := by
    rw [← List.append_assoc]; rfl
  rw [this, pathEdges_append, pathEdges_append]
  simp only [firstOr_cons, firstOr_append, ← Multiset.coe_add, add_assoc]

theorem sgn_split2 {l : List (ℕ × F₂)} {a b : List (ℕ × F₂)} {ya yb : ℕ}
    (h : (cycEdges l : SGraph ℕ) = pathEdges a yb + pathEdges b ya) : par l = par a + par b := by
  have := congrArg sgn h
  rwa [sgn_cycEdges, sgn_add, sgn_pathEdges, sgn_pathEdges] at this

include hF hnd hP hM0 hpa hpb hD in
/-- **`|A| = 2`: the two arcs of `L_2`.** -/
theorem arcs2 (hab : p₀ ≠ pb) (hA2 : pA I zs = [wp T p₀, wp T pb]) :
    ∃ σ₀ σ₁ c r, (pc1 I zs).1 = (nK p₀, σ₀) :: c ∧ (pc1 I zs).2 = (nK pb, σ₁) :: r ∧
      py0 I zs = nK p₀ ∧ py1 I zs = nK pb ∧
      ((((nK p₀, σ₀) :: c) ++ (nK pb, σ₁) :: r).map Prod.fst).Nodup ∧
      (∀ v ∈ c.map Prod.fst ++ r.map Prod.fst,
        ¬ VMem v (∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u)) ∧
      (cycEdges (Lof I (walkT D p₀) (pA I zs) true) : SGraph ℕ) =
        pathEdges ((nK p₀, σ₀) :: c) (nK pb) + pathEdges ((nK pb, σ₁) :: r) (nK p₀) := by
  have hA0 : wp T p₀ ∈ pA I zs := by rw [hA2]; simp
  have hAb : wp T pb ∈ pA I zs := by rw [hA2]; simp
  have hAZ : ∀ x ∈ pA I zs, x ∈ zs.toFinset := by
    rw [hA2]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact wp_mem T _
  obtain ⟨hpy0, hnd2, hmem, hedge, σk, R', hL⟩ := L2r_facts hF hnd hP hM0 D hpa hD hA0
  have hys : pys I zs = [nK p₀, nK pb] := by
    unfold pys; rw [hA2]; simp [xeOf_wp hF]
  rw [hL] at hnd2 hmem hedge
  obtain ⟨σ₁, c, r, hcut, hfr, hsplit⟩ := cut_two (ys := pys I zs) hnd2 (by rw [hys]; simp)
    (fun h ↦ hab (nK_inj hP hM0 h).symm) ((hmem _).mpr (active_mem D hAb))
    (by rw [hys]; intro y hy; simpa using hy)
  have hpc : pc1 I zs = ((nK p₀, σk) :: c, (nK pb, σ₁) :: r) := by
    unfold pc1; rw [hL]; exact hcut
  refine ⟨σk, σ₁, c, r, by rw [hpc], by rw [hpc], hpy0, by rw [py1, hpc]; rfl, ?_, ?_, ?_⟩
  · rw [← hsplit]; exact hnd2
  · intro v hv
    refine L2_fresh hF hP hM0 D hAZ ((hmem v).mp ?_) (hfr v hv)
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rcases List.mem_append.mp hv with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rw [← hedge, hsplit, cycEdges_split]

include hF hnd hP hM0 hpa hpb hD in
/-- **`|A| = 3`: the three arcs of `L_2`.** -/
theorem arcs3 (hab : p₀ ≠ pb) (hAnd : (pA I zs).Nodup) {zc : ℕ}
    (hA3 : pA I zs = [wp T p₀, wp T pb, zc]) (hzc : zc ∈ zs.toFinset) :
    ∃ q₁ q₂ σ₀ σ₁ σ₂ c₁ c₂ c₃,
      (pc1 I zs).1 = (nK p₀, σ₀) :: c₁ ∧ (pc2 I zs).1 = (nK q₁, σ₁) :: c₂ ∧
      (pc2 I zs).2 = (nK q₂, σ₂) :: c₃ ∧
      py0 I zs = nK p₀ ∧ py1 I zs = nK q₁ ∧ py2 I zs = nK q₂ ∧
      wp T q₁ ∈ pA I zs ∧ wp T q₂ ∈ pA I zs ∧ p₀ ≠ q₁ ∧ p₀ ≠ q₂ ∧ q₁ ≠ q₂ ∧
      ((((nK p₀, σ₀) :: c₁) ++ ((nK q₁, σ₁) :: c₂) ++ (nK q₂, σ₂) :: c₃).map Prod.fst).Nodup ∧
      (∀ v ∈ c₁.map Prod.fst ++ c₂.map Prod.fst ++ c₃.map Prod.fst,
        ¬ VMem v (∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u)) ∧
      (cycEdges (Lof I (walkT D p₀) (pA I zs) true) : SGraph ℕ) =
        pathEdges ((nK p₀, σ₀) :: c₁) (nK q₁) + pathEdges ((nK q₁, σ₁) :: c₂) (nK q₂) +
          pathEdges ((nK q₂, σ₂) :: c₃) (nK p₀) := by
  have hA0 : wp T p₀ ∈ pA I zs := by rw [hA3]; simp
  have hAb : wp T pb ∈ pA I zs := by rw [hA3]; simp
  have hAZ : ∀ x ∈ pA I zs, x ∈ zs.toFinset := by
    rw [hA3]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact wp_mem T _
    · exact wp_mem T _
    · exact hzc
  obtain ⟨pc, rfl⟩ := wp_surj T hzc
  have hAc : wp T pc ∈ pA I zs := by rw [hA3]; simp
  have hnd3 := hAnd
  rw [hA3] at hnd3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
  have h0c : p₀ ≠ pc := fun h ↦ hnd3.1.2 (by rw [h])
  have hbc : pb ≠ pc := fun h ↦ hnd3.2.1 (by rw [h])
  obtain ⟨hpy0, hnd2, hmem, hedge, σk, R', hL⟩ := L2r_facts hF hnd hP hM0 D hpa hD hA0
  have hys : pys I zs = [nK p₀, nK pb, nK pc] := by
    unfold pys; rw [hA3]; simp [xeOf_wp hF]
  rw [hL] at hnd2 hmem hedge
  have hKinj : ∀ {q q' : T.Pos}, q ≠ q' → nK (I := I) q ≠ nK q' := fun h e ↦
    h (nK_inj hP hM0 e)
  obtain ⟨y₁, y₂, σ₁, σ₂, c₁, c₂, c₃, hcut1, hcut2, hboth, hfr, hsplit⟩ :=
    cut_three (ys := pys I zs) hnd2 (yb := nK pb) (yc := nK pc) (by rw [hys]; simp)
      (by rw [hys]; simp) (hKinj (Ne.symm hab)) (hKinj (Ne.symm h0c)) (hKinj hbc)
      ((hmem _).mpr (active_mem D hAb)) ((hmem _).mpr (active_mem D hAc))
      (by rw [hys]; intro y hy; simpa using hy)
  have hpc1 : pc1 I zs = ((nK p₀, σk) :: c₁, (y₁, σ₁) :: (c₂ ++ (y₂, σ₂) :: c₃)) := by
    unfold pc1; rw [hL]; exact hcut1
  have hpc2 : pc2 I zs = ((y₁, σ₁) :: c₂, (y₂, σ₂) :: c₃) := by
    unfold pc2; rw [hpc1]; exact hcut2
  obtain ⟨q₁, q₂, rfl, rfl, hq₁, hq₂, h01, h02, h12⟩ : ∃ q₁ q₂ : T.Pos, y₁ = nK q₁ ∧
      y₂ = nK q₂ ∧ wp T q₁ ∈ pA I zs ∧ wp T q₂ ∈ pA I zs ∧ p₀ ≠ q₁ ∧ p₀ ≠ q₂ ∧ q₁ ≠ q₂ := by
    rcases hboth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨pb, pc, rfl, rfl, hAb, hAc, hab, h0c, hbc⟩
    · exact ⟨pc, pb, rfl, rfl, hAc, hAb, h0c, hab, Ne.symm hbc⟩
  refine ⟨q₁, q₂, σk, σ₁, σ₂, c₁, c₂, c₃, by rw [hpc1], by rw [hpc2], by rw [hpc2], hpy0,
    by rw [py1, hpc1]; rfl, by rw [py2, hpc2]; rfl, hq₁, hq₂, h01, h02, h12, ?_, ?_, ?_⟩
  · rw [← hsplit]; exact hnd2
  · intro v hv
    refine L2_fresh hF hP hM0 D hAZ ((hmem v).mp ?_) (hfr v hv)
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    simp only [List.mem_append] at hv
    rcases hv with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr h)
  · rw [← hedge, hsplit, cycEdges_split3]

end Plan

end GraphPuzzles.EvenCycles.Algo.StepCap
