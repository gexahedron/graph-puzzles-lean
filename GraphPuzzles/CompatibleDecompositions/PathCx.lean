module

public import GraphPuzzles.CompatibleDecompositions.Weights

@[expose] public section

/-!
# Local complexes of paths (Section 3.1)

For a list `L = [x₀, x₁, …]` of distinct positions, `pathCx L` is the local complex of the path
`x₀ x₁ ⋯`: the span of the wedges of the sets of positions with palettes that satisfy rules (i)
and (iii) of Definition 2.2 (runs of length `1` or `2`, complementary palettes on dimers).  It
is defined by the decomposition according to the role of the first position: a face avoids
`x₀`, contains it as a singleton (then `x₁` is unselected), or contains the dimer `{x₀, x₁}`
(then `x₂` is unselected):
`P(x₀ :: x₁ :: L) = P(x₁ :: L) + D_{x₀} ⊗ P(L) + B_{x₀x₁} ⊗ P(L.tail)`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Helpers about products -/

theorem mulB_congr {B B' : Finset α} (hBB' : B ⊆ B') {S T : Ch F α} (hS : SuppIn B S)
    (hT : SuppOff B' T) : mulB B' S T = mulB B S T := by
  funext m
  rw [mulB_apply, mulB_apply]
  by_cases h : ∃ i ∈ B', i ∉ B ∧ m i ≠ none
  · obtain ⟨i, hiB', hiB, hmi⟩ := h
    have h1 : S (restr B' m) = 0 := by
      by_contra h1
      have := hS _ h1 i hiB
      simp [restr, hiB', hmi] at this
    have h2 : T (restrN B m) = 0 := by
      by_contra h2
      have := hT _ h2 i hiB'
      simp [restrN, hiB, hmi] at this
    rw [h1, h2, zero_mul, mul_zero]
  · push Not at h
    have e1 : restr B' m = restr B m := by
      funext i
      by_cases hi : i ∈ B
      · simp [restr, hi, hBB' hi]
      · by_cases hi' : i ∈ B'
        · simp [restr, hi, hi', h i hi' hi]
        · simp [restr, hi, hi']
    have e2 : restrN B' m = restrN B m := by
      funext i
      by_cases hi : i ∈ B
      · simp [restrN, hi, hBB' hi]
      · by_cases hi' : i ∈ B'
        · simp [restrN, hi, hi', h i hi' hi]
        · simp [restrN, hi, hi']
    rw [e1, e2]

theorem mulB_one_left {B : Finset α} {T : Ch F α} (hT : SuppOff B T) : mulB B one T = T := by
  funext m
  rw [mulB_apply]
  simp only [one]
  split_ifs with h
  · rw [one_mul]
    congr 1
    funext i
    by_cases hi : i ∈ B
    · simp only [restrN, hi, ite_true]
      have := h i; simp only [restr, hi, ite_true] at this; exact this.symm
    · simp [restrN, hi]
  · rw [zero_mul]
    symm
    by_contra h'
    apply h
    intro i
    by_cases hi : i ∈ B
    · simp only [restr, hi, ite_true]; exact hT m h' i hi
    · simp [restr, hi]

theorem mulB_one_right {B : Finset α} {S : Ch F α} (hS : SuppIn B S) : mulB B S one = S := by
  funext m
  rw [mulB_apply]
  simp only [one]
  split_ifs with h
  · rw [mul_one]
    congr 1
    funext i
    by_cases hi : i ∈ B
    · simp [restr, hi]
    · simp only [restr, hi, ite_false]
      have := h i; simp only [restrN, hi, ite_false] at this; exact this.symm
  · rw [mul_zero]
    symm
    by_contra h'
    apply h
    intro i
    by_cases hi : i ∈ B
    · simp [restrN, hi]
    · simp only [restrN, hi, ite_false]; exact hS m h' i hi

theorem graded_of_le_dsp {Y : Submodule F (Ch F α)} {B : Finset α} (hY : Y ≤ dsp B) :
    Graded Y := by
  intro j T hT
  by_cases hj : j = B.card
  · subst hj; rw [(hY hT).isHom.hp_eq]; exact hT
  · rw [(hY hT).isHom.hp_of_ne hj]; exact zero_mem _

theorem graded_map₂ {B : Finset α} {W P : Submodule F (Ch F α)} (hW : W ≤ dsp B)
    (hP : Graded P) : Graded (map₂ (mulB B) W P) := by
  intro j T hT
  have : map₂ (mulB B) W P ≤ (map₂ (mulB B) W P).comap (hp j) := by
    rw [map₂_le]
    intro w hw t ht
    rw [mem_comap, hp_mulB' (hW hw).isHom]
    apply apply_mem_map₂ _ hw
    split_ifs
    · exact hP _ _ ht
    · exact zero_mem _
  exact this hT

theorem map₂_le_inSp {B S : Finset α} {W P : Submodule F (Ch F α)} (hP : P ≤ inSp S) :
    map₂ (mulB B) W P ≤ inSp (B ∪ S) := by
  rw [map₂_le]
  intro w _ t ht
  exact mulB_suppIn (hP ht)

theorem inSp_mono {S S' : Finset α} (h : S ⊆ S') : (inSp S : Submodule F (Ch F α)) ≤ inSp S' :=
  fun _ hT ↦ SuppIn.mono h hT

theorem inSp_le_offSp {S C : Finset α} (h : Disjoint C S) :
    (inSp S : Submodule F (Ch F α)) ≤ offSp C := fun _ hT ↦ SuppIn.suppOff h hT

theorem dsp_le_inSp (B : Finset α) : (dsp B : Submodule F (Ch F α)) ≤ inSp B :=
  fun _ hT ↦ IsDsp.suppIn hT

/-- The boundary of a chain of `D_x ⊗ D_y` splits into its parts in `D_x` and `D_y`. -/
theorem bd_dsp_pair (χ : Fnl F α) {x y : α} (hxy : x ≠ y) {w : Ch F α} (hw : IsDsp {x, y} w) :
    bd χ w = cut (fun m ↦ sel m = {x}) (bd χ w) + cut (fun m ↦ sel m = {y}) (bd χ w) := by
  funext m
  simp only [Pi.add_apply, cut_apply]
  by_cases h0 : bd χ w m = 0
  · simp [h0]
  · obtain ⟨i, hi, hsel⟩ := hw.bd_sel m h0
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have : sel m = {y} := by rw [hsel, Finset.erase_insert (by simpa using hxy)]
      rw [ite_eq_right (by rw [this]; exact fun h ↦ hxy (Finset.singleton_inj.mp h).symm), ite_eq_left this,
        zero_add]
    · have : sel m = {x} := by
        rw [hsel, Finset.erase_insert_of_ne hxy, Finset.erase_singleton, Finset.insert_empty]
      rw [ite_eq_left this, ite_eq_right (by rw [this]; exact fun h ↦ hxy (Finset.singleton_inj.mp h)),
        add_zero]

theorem bd_dsp_pair_mem (χ : Fnl F α) {x y : α} (_hxy : x ≠ y) {w : Ch F α}
    (_hw : IsDsp {x, y} w) :
    cut (fun m ↦ sel m = {x}) (bd χ w) ∈ dsp {x} ∧ cut (fun m ↦ sel m = {y}) (bd χ w) ∈ dsp {y} :=
  ⟨fun m hm ↦ by rw [cut_apply] at hm; split_ifs at hm with h; exacts [h, absurd rfl hm],
   fun m hm ↦ by rw [cut_apply] at hm; split_ifs at hm with h; exacts [h, absurd rfl hm]⟩

/-! ### Palettes at positions and dimer spaces -/

/-- The palette `p` as a vector of `D_x`. -/
def palAt (x : α) (p : Palette) : Ch F α := vecAt x (pc p)

/-- The dimer space `B_{xy} = span {p ⊗ p⋆}` in `D_x ⊗ D_y`. -/
def dimerSp (x y : α) : Submodule F (Ch F α) :=
  span F (Set.range fun p : Palette ↦ mulB {x} (palAt x p) (palAt y p.compl))

theorem palAt_isDsp (x : α) (p : Palette) : IsDsp {x} (palAt (F := F) x p) := vecAt_isDsp x _

theorem dimerSp_le {x y : α} (hxy : x ≠ y) : (dimerSp x y : Submodule F (Ch F α)) ≤ dsp {x, y} := by
  rw [dimerSp, span_le]
  rintro _ ⟨p, rfl⟩
  have := mulB_isDsp (palAt_isDsp (F := F) x p) (palAt_isDsp y p.compl)
    (Finset.disjoint_singleton.mpr hxy)
  rwa [Finset.singleton_union] at this

/-! ### Path complexes -/

/-- The local complex of the path with the positions of `L`, in this order. -/
def pathCx : List α → Submodule F (Ch F α)
  | [] => unitSp
  | [x] => pathCx [] ⊔ map₂ (mulB {x}) (dsp {x}) (pathCx [])
  | x :: y :: L => pathCx (y :: L) ⊔ map₂ (mulB {x}) (dsp {x}) (pathCx L) ⊔
      map₂ (mulB {x, y}) (dimerSp x y) (pathCx L.tail)
termination_by L => L.length
decreasing_by
  all_goals simp_wf
  omega

theorem pathCx_nil : (pathCx [] : Submodule F (Ch F α)) = unitSp := by rw [pathCx]

theorem pathCx_single (x : α) :
    (pathCx [x] : Submodule F (Ch F α)) = unitSp ⊔ map₂ (mulB {x}) (dsp {x}) unitSp := by
  rw [pathCx, pathCx_nil]

theorem pathCx_cons_cons (x y : α) (L : List α) :
    (pathCx (x :: y :: L) : Submodule F (Ch F α)) = pathCx (y :: L) ⊔
      map₂ (mulB {x}) (dsp {x}) (pathCx L) ⊔ map₂ (mulB {x, y}) (dimerSp x y) (pathCx L.tail) := by
  rw [pathCx]

theorem pathCx_tail_le (x : α) (L : List α) :
    (pathCx L : Submodule F (Ch F α)) ≤ pathCx (x :: L) := by
  cases L with
  | nil => rw [pathCx_single, pathCx_nil]; exact le_sup_left
  | cons y L => rw [pathCx_cons_cons]; exact le_sup_left.trans le_sup_left

theorem pathCx_single_le (x : α) (L : List α) :
    map₂ (mulB {x}) (dsp {x}) (pathCx L.tail) ≤ (pathCx (x :: L) : Submodule F (Ch F α)) := by
  cases L with
  | nil => rw [pathCx_single, List.tail_nil, pathCx_nil]; exact le_sup_right
  | cons y L => rw [pathCx_cons_cons, List.tail_cons]; exact le_sup_right.trans le_sup_left

theorem pathCx_dimer_le (x y : α) (L : List α) :
    map₂ (mulB {x, y}) (dimerSp x y) (pathCx L.tail) ≤
      (pathCx (x :: y :: L) : Submodule F (Ch F α)) := by
  rw [pathCx_cons_cons]; exact le_sup_right

theorem pathCx_tail_le_self (L : List α) :
    (pathCx L.tail : Submodule F (Ch F α)) ≤ pathCx L := by
  cases L with
  | nil => exact le_rfl
  | cons x L => exact pathCx_tail_le x L

theorem one_mem_pathCx : ∀ L : List α, (one : Ch F α) ∈ (pathCx L : Submodule F (Ch F α))
  | [] => by rw [pathCx_nil]; exact subset_span rfl
  | x :: L => pathCx_tail_le x L (one_mem_pathCx L)

theorem unitSp_le_pathCx (L : List α) : (unitSp : Submodule F (Ch F α)) ≤ pathCx L := by
  rw [unitSp, span_le, Set.singleton_subset_iff]; exact one_mem_pathCx L

theorem unitSp_le_inSp (S : Finset α) : (unitSp : Submodule F (Ch F α)) ≤ inSp S :=
  unitSp_le_dsp.trans ((dsp_le_inSp ∅).trans (inSp_mono (Finset.empty_subset _)))

theorem pathCx_le_inSp (L : List α) :
    (pathCx L : Submodule F (Ch F α)) ≤ inSp L.toFinset := by
  induction L using pathCx.induct with
  | case1 => rw [pathCx_nil]; exact unitSp_le_inSp _
  | case2 x =>
    rw [pathCx_single]
    refine sup_le (unitSp_le_inSp _) ((map₂_le_inSp (unitSp_le_inSp ∅)).trans (inSp_mono ?_))
    simp
  | case3 x y L ih1 ih2 ih3 =>
    rw [pathCx_cons_cons]
    refine sup_le (sup_le (ih1.trans (inSp_mono ?_)) ((map₂_le_inSp ih2).trans (inSp_mono ?_)))
      ((map₂_le_inSp ih3).trans (inSp_mono ?_))
    · intro z hz
      simp only [List.mem_toFinset, List.mem_cons] at hz ⊢; tauto
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_cons]
        at hz ⊢; tauto
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
        List.mem_cons] at hz ⊢
      rcases hz with (h | h) | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (List.mem_of_mem_tail h))]

theorem pathCx_graded (L : List α) (hL : L.Nodup) :
    Graded (pathCx L : Submodule F (Ch F α)) := by
  induction L using pathCx.induct with
  | case1 => rw [pathCx_nil]; exact graded_of_le_dsp unitSp_le_dsp
  | case2 x =>
    rw [pathCx_single]
    exact (graded_of_le_dsp unitSp_le_dsp).sup
      (graded_map₂ le_rfl (graded_of_le_dsp unitSp_le_dsp))
  | case3 x y L ih1 ih2 ih3 =>
    rw [pathCx_cons_cons]
    have hxy : x ≠ y := by
      intro h; subst h; simp at hL
    have h1 : (y :: L).Nodup := hL.of_cons
    have h2 : L.Nodup := h1.of_cons
    exact ((ih1 h1).sup (graded_map₂ le_rfl (ih2 h2))).sup
      (graded_map₂ (dimerSp_le hxy) (ih3 ((List.tail_sublist L).nodup h2)))

theorem pathCx_le_offSp {L : List α} {C : Finset α} (h : ∀ x ∈ C, x ∉ L) :
    (pathCx L : Submodule F (Ch F α)) ≤ offSp C :=
  (pathCx_le_inSp L).trans (inSp_le_offSp (Finset.disjoint_left.mpr
    (fun {a} ha ha' ↦ h a ha (List.mem_toFinset.mp ha'))))

/-- The coefficient vector of a chain of `D_x`. -/
def coeffAt (x : α) (w : Ch F α) : Fin 3 → F := fun a ↦ w (single x a)

theorem bd_isDsp_single (χ : Fnl F α) {x : α} {w : Ch F α} (hw : IsDsp {x} w) :
    bd χ w = ev (χ x) (coeffAt x w) • one := by
  conv_lhs => rw [eq_vecAt_of_isDsp hw]
  rw [bd_vecAt]; rfl

theorem bd_mulB_single (χ : Fnl F α) {x : α} {w T : Ch F α} (hw : IsDsp {x} w)
    (hT : SuppOff {x} T) :
    bd χ (mulB {x} w T) = ev (χ x) (coeffAt x w) • T + mulB {x} w (bd χ T) := by
  rw [bd_mulB χ hw.suppIn hT, bd_isDsp_single χ hw, map_smul, LinearMap.smul_apply,
    mulB_one_left hT]

/-- For a chain `w` of `D_x ⊗ D_y` and a chain `T` avoiding `x` and `y`, the boundary of
`w ⊗ T` consists of a part in `D_x ⊗ T`, a part in `D_y ⊗ T` and `w ⊗ ∂T`. -/
theorem bd_mulB_pair (χ : Fnl F α) {x y : α} (hxy : x ≠ y) {w T : Ch F α}
    (hw : IsDsp {x, y} w) (hT : SuppOff {x, y} T) :
    bd χ (mulB {x, y} w T) = mulB {x} (cut (fun m ↦ sel m = {x}) (bd χ w)) T +
      mulB {y} (cut (fun m ↦ sel m = {y}) (bd χ w)) T + mulB {x, y} w (bd χ T) := by
  have h := bd_dsp_pair_mem χ hxy hw
  rw [bd_mulB χ hw.suppIn hT]
  conv_lhs => rw [bd_dsp_pair χ hxy hw]
  rw [map_add, LinearMap.add_apply,
    mulB_congr (by simp) h.1.suppIn hT, mulB_congr (by simp) h.2.suppIn hT]

theorem map₂_le_comap_bd (χ : Fnl F α) {B : Finset α} {W P Y : Submodule F (Ch F α)}
    (h : ∀ w ∈ W, ∀ T ∈ P, bd χ (mulB B w T) ∈ Y) : map₂ (mulB B) W P ≤ Y.comap (bd χ) := by
  rw [map₂_le]; exact h

/-- Path complexes are subcomplexes. -/
theorem pathCx_subcx (χ : Fnl F α) (L : List α) (hL : L.Nodup) :
    IsSubcx χ (pathCx L : Submodule F (Ch F α)) := by
  have hu : IsSubcx χ (unitSp : Submodule F (Ch F α)) := by
    intro T hT; rw [(unitSp_le_dsp hT).isHom.bd_zero]; exact zero_mem _
  induction L using pathCx.induct with
  | case1 => rw [pathCx_nil]; exact hu
  | case2 x =>
    rw [pathCx_single]
    intro T hT
    refine (sup_le (fun T hT ↦ mem_comap.mpr (mem_sup_left (hu T hT)))
      (map₂_le_comap_bd χ (fun w hw t ht ↦ ?_))) hT
    have htoff : SuppOff {x} t := (unitSp_le_inSp ∅ ht).suppOff (Finset.disjoint_empty_right _)
    rw [bd_mulB_single χ hw htoff, (unitSp_le_dsp ht).isHom.bd_zero, map_zero, add_zero]
    exact mem_sup_left (smul_mem _ _ ht)
  | case3 x y L ih1 ih2 ih3 =>
    have hxy : x ≠ y := by
      intro h; subst h; simp at hL
    have h1 : (y :: L).Nodup := hL.of_cons
    have h2 : L.Nodup := h1.of_cons
    have h3 : L.tail.Nodup := (List.tail_sublist L).nodup h2
    have hxL : x ∉ L := fun h ↦ (List.nodup_cons.mp hL).1 (List.mem_cons_of_mem _ h)
    have hyL : y ∉ L := (List.nodup_cons.mp h1).1
    have hxLt : x ∉ L.tail := fun h ↦ hxL (List.mem_of_mem_tail h)
    have hyLt : y ∉ L.tail := fun h ↦ hyL (List.mem_of_mem_tail h)
    rw [pathCx_cons_cons]
    intro T hT
    refine (sup_le (sup_le (fun T hT ↦ mem_comap.mpr (mem_sup_left (mem_sup_left (ih1 h1 T hT))))
      (map₂_le_comap_bd χ (fun w hw t ht ↦ ?_))) (map₂_le_comap_bd χ (fun w hw t ht ↦ ?_))) hT
    · have htoff : SuppOff {x} t := pathCx_le_offSp (by simpa using hxL) ht
      rw [bd_mulB_single χ hw htoff]
      exact add_mem (mem_sup_left (mem_sup_left (smul_mem _ _ (pathCx_tail_le y L ht))))
        (mem_sup_left (mem_sup_right (apply_mem_map₂ _ hw (ih2 h2 _ ht))))
    · have htoff : SuppOff {x, y} t := pathCx_le_offSp (by simp [hxLt, hyLt]) ht
      have hwd := dimerSp_le hxy hw
      have h := bd_dsp_pair_mem χ hxy hwd
      rw [bd_mulB_pair χ hxy hwd htoff]
      refine add_mem (add_mem ?_ ?_) (mem_sup_right (apply_mem_map₂ _ hw (ih3 h3 _ ht)))
      · exact mem_sup_left (mem_sup_right
          (map₂_le_map₂_right (pathCx_tail_le_self L) (apply_mem_map₂ _ h.1 ht)))
      · exact mem_sup_left (mem_sup_left (pathCx_single_le y L (apply_mem_map₂ _ h.2 ht)))

end CompatibleDecompositions
end GraphPuzzles
