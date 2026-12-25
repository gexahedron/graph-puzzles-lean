module

public import GraphPuzzles.CompatibleDecompositions.EvenCycles

@[expose] public section

/-!
# Section 4 foundations: weights, the complexes `X'` and `𝒞_C`, kernel products, triples

* The *weight* `w_i` of (3.x) `eq:weight` is `twt (χ i)`: the number of classes of colours with
  equal potentials, minus one (the paper shows that this equals `3 - rk{p : χ_i(p) = 0}`).
  A position is *full* (`IsFull`) if `χ_i` is nonzero on all six palettes.
* `Cfg3OK adj V I p`: rule (i), runs of length at most three and at most one triple.  On a cycle
  of length at least five the last two conditions say that at most one selected position has two
  distinct selected neighbours (a *middle*).  `cfg3Sp adj V` is `X'`, and `oddSp adj V m` is the
  local complex `𝒞_C = X'_{≤ m+1}` of an odd cycle (Definition 2.2 (iv)).
* `vwedge I v = ⋀_{i ∈ I} v_i` for vectors `v_i ∈ D_i`, with the boundary formula `bd_vwedge`;
  the span `kerSp χ I` of the *kernel products* (all `v_i ∈ K_i = ker χ_i`).
* The triple spaces `B_{xyz} = span {p ⊗ p⋆ ⊗ p}` (`tripSp`), the dimer identity (2.2) in
  chains (`sum_dgen`), and the surjectivity of `ι_{χ_x} : B_{xyz} → B_{yz}` when `w_x ≥ 2`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F]

/-! ### Weights -/

open Classical in
/-- The weight `w = c - 1` of a functional, where `c` is the number of classes of colours with
equal potentials (`eq:weight`). -/
noncomputable def twt (c : Fin 3 → F) : ℕ := (univ.image (pot c)).card - 1

/-- A *full* position: the functional is nonzero on all six palettes. -/
def IsFull (c : Fin 3 → F) : Prop := ∀ p : Palette, ev c (pc p) ≠ 0

/-- The palette `{a, b}`. -/
def pal (a b : Fin 4) (h : a ≠ b) : Palette := ⟨{a, b}, card_pair h⟩

theorem ev_pal (c : Fin 3 → F) {a b : Fin 4} (h : a ≠ b) :
    ev c (pc (pal a b h)) = pot c a + pot c b := by
  rw [ev_pc, pal, sum_pair h]

theorem twt_le (c : Fin 3 → F) : twt c ≤ 3 := by
  classical
  unfold twt
  have : (univ.image (pot c)).card ≤ 4 := (card_image_le).trans (by simp)
  omega

theorem twt_eq_zero_of {c : Fin 3 → F} (h : c = 0) : twt c = 0 := by
  classical
  subst h
  unfold twt
  have : univ.image (pot (0 : Fin 3 → F)) ⊆ {0} := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := mem_image.mp hx
    simp [pot]
  have := card_le_card this
  simp at this
  omega

theorem twt_le_of_sub {c : Fin 3 → F} {S : Finset F} (hS : ∀ a, pot c a ∈ S) :
    twt c ≤ S.card - 1 := by
  classical
  unfold twt
  have : univ.image (pot c) ⊆ S := by
    intro x hx; obtain ⟨a, -, rfl⟩ := mem_image.mp hx; exact hS a
  have := card_le_card this
  omega

theorem twt_of_weak {c : Fin 3 → F} (h : IsWeak c) : twt c ≤ 1 := by
  classical
  obtain ⟨d, h1, -⟩ := h
  obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ≠ d := ⟨d + 1, by omega⟩
  have := twt_le_of_sub (c := c) (S := {pot c a, pot c d}) (fun x ↦ by
    by_cases hx : x = d
    · subst hx; simp
    · rw [h1 x a hx ha]; simp)
  have h2 : ({pot c a, pot c d} : Finset F).card ≤ 2 := card_le_two
  omega

theorem twt_le_wt (c : Fin 3 → F) : twt c ≤ wt c := by
  rcases trichotomy c with h | h | h
  · rw [twt_eq_zero_of h, h, wt_zero]
  · rw [wt_of_weak h]; exact twt_of_weak h
  · rw [wt_of_strong h]; exact twt_le c

theorem isStrong_of_two_le_twt {c : Fin 3 → F} (h : 2 ≤ twt c) : IsStrong c := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ ?_⟩
  · rw [twt_eq_zero_of h0] at h; omega
  · have := twt_of_weak hw; omega

/-- Three distinct colours and the fourth one. -/
theorem fin4_cover {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (x : Fin 4) : x = a ∨ x = b ∨ x = c ∨ x = d := by
  revert a b c d x; decide

theorem other_two (a b : Fin 4) (hab : a ≠ b) : ∃ x y : Fin 4, a ≠ x ∧ b ≠ x ∧ a ≠ y ∧ b ≠ y ∧
    x ≠ y ∧ ∀ z : Fin 4, z = a ∨ z = b ∨ z = x ∨ z = y := by
  revert a b; decide

/-- At a position of weight at least two, at most one palette is annihilated. -/
theorem ann_unique_of_two_le_twt [CharP F 2] {c : Fin 3 → F} (h : 2 ≤ twt c) {p q : Palette}
    (hp : ev c (pc p) = 0) (hq : ev c (pc q) = 0) : p = q := by
  classical
  by_contra hpq
  by_cases hqc : q = p.compl
  · obtain ⟨a, b, hab, hpab⟩ := palette_eq_pair p
    rw [ev_pc_eq_zero_iff c hab hpab] at hp
    obtain ⟨x, y, hxy, hqxy⟩ := palette_eq_pair q
    rw [ev_pc_eq_zero_iff c hxy hqxy] at hq
    have hcov : ∀ z : Fin 4, z = a ∨ z = b ∨ z = x ∨ z = y := by
      intro z
      have hz : z ∈ p.1 ∨ z ∈ q.1 := by
        rw [hqc, Palette.compl_val]; by_cases hz : z ∈ p.1 <;> simp [hz]
      rw [hpab, hqxy] at hz
      simp only [mem_insert, mem_singleton] at hz
      tauto
    have := twt_le_of_sub (c := c) (S := {pot c a, pot c x}) (fun z ↦ by
      rcases hcov z with rfl | rfl | rfl | rfl <;> simp [hp, hq])
    have h2 : ({pot c a, pot c x} : Finset F).card ≤ 2 := card_le_two
    omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, hpx, hqx⟩ := palette_pair_cases p q hpq hqc
    rw [ev_pc_eq_zero_iff c hxy hpx] at hp
    rw [ev_pc_eq_zero_iff c hxz hqx] at hq
    obtain ⟨d, hdx, hdy, hdz, hall⟩ := fourth_colour x y z hxy hxz hyz
    have := twt_le_of_sub (c := c) (S := {pot c x, pot c d}) (fun w ↦ by
      rcases hall w with rfl | rfl | rfl | rfl
      · simp
      · simp [hp]
      · simp [hq]
      · simp)
    have h2 : ({pot c x, pot c d} : Finset F).card ≤ 2 := card_le_two
    omega

/-- Full positions have pairwise distinct potentials. -/
theorem IsFull.pot_ne [CharP F 2] {c : Fin 3 → F} (h : IsFull c) {a b : Fin 4} (hab : a ≠ b) :
    pot c a ≠ pot c b := by
  intro he
  exact h (pal a b hab) ((ev_pc_eq_zero_iff c hab rfl).mpr he)

theorem isFull_of_twt [CharP F 2] {c : Fin 3 → F} (h : twt c = 3) : IsFull c := by
  classical
  intro p hp
  obtain ⟨a, b, hab, hpab⟩ := palette_eq_pair p
  rw [ev_pc_eq_zero_iff c hab hpab] at hp
  obtain ⟨x, y, -, -, -, -, -, hall⟩ := other_two a b hab
  have := twt_le_of_sub (c := c) (S := {pot c a, pot c x, pot c y}) (fun z ↦ by
    rcases hall z with rfl | rfl | rfl | rfl <;> simp [hp])
  have h2 : ({pot c a, pot c x, pot c y} : Finset F).card ≤ 3 := card_le_three
  omega

theorem twt_of_isFull [CharP F 2] {c : Fin 3 → F} (h : IsFull c) : twt c = 3 := by
  classical
  unfold twt
  rw [card_image_of_injective _ (fun a b he ↦ by
    by_contra hab; exact h.pot_ne hab he)]
  simp

theorem IsFull.isStrong [CharP F 2] {c : Fin 3 → F} (h : IsFull c) : IsStrong c :=
  isStrong_of_two_le_twt (by rw [twt_of_isFull h]; omega)

theorem isFull_iff_twt [CharP F 2] (c : Fin 3 → F) : IsFull c ↔ twt c = 3 :=
  ⟨twt_of_isFull, isFull_of_twt⟩

/-- A strong position that is not full: two colours `a, b` with equal potentials, and the
other two colours `c, d` have potentials different from that of `a`. -/
theorem IsStrong.not_full [CharP F 2] {c : Fin 3 → F} (hs : IsStrong c) (hf : ¬ IsFull c) :
    ∃ a b x y : Fin 4, a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y ∧
      pot c a = pot c b ∧ pot c a ≠ pot c x ∧ pot c a ≠ pot c y := by
  unfold IsFull at hf
  push Not at hf
  obtain ⟨p, hp⟩ := hf
  obtain ⟨a, b, hab, hpab⟩ := palette_eq_pair p
  rw [ev_pc_eq_zero_iff c hab hpab] at hp
  obtain ⟨x, y, hax, hbx, hay, hby, hxy, -⟩ := other_two a b hab
  refine ⟨a, b, x, y, hab, hax, hay, hbx, hby, hxy, hp, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact hs.no_triple hab hax hbx hp h
  · exact hs.no_triple hab hay hby hp h

/-! ### Wedges of vectors -/

section Wedges

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The wedge `⋀_{i ∈ I} v_i` of vectors `v_i ∈ D_i`. -/
def vwedge (I : Finset α) (v : α → Fin 3 → F) : Ch F α := fun m ↦
  if sel m = I then ∏ i ∈ I, (m i).elim 0 (v i) else 0

theorem wedge_eq_vwedge (I : Finset α) (p : α → Palette) :
    wedge (F := F) I p = vwedge I (fun i ↦ pc (p i)) := rfl

theorem vwedge_isDsp (I : Finset α) (v : α → Fin 3 → F) : IsDsp I (vwedge I v) := by
  intro m hm
  simp only [vwedge] at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

theorem vwedge_congr {I : Finset α} {v w : α → Fin 3 → F} (h : ∀ i ∈ I, v i = w i) :
    vwedge I v = vwedge I w := by
  funext m
  simp only [vwedge]
  split_ifs
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [h i hi]
  · rfl

theorem vwedge_empty (v : α → Fin 3 → F) : vwedge (F := F) ∅ v = one := by
  funext m
  simp only [vwedge, one, Finset.prod_empty, sel_eq_empty_iff]

theorem vwedge_singleton (x : α) (v : α → Fin 3 → F) : vwedge {x} v = vecAt x (v x) := by
  funext m
  simp only [vwedge, vecAt, Finset.prod_singleton]
  by_cases h : sel m = {x}
  · have hk : ∀ k, k ≠ x → m k = none := by
      intro k hk
      by_contra hk'
      have : k ∈ sel m := mem_sel.mpr hk'
      rw [h, Finset.mem_singleton] at this
      exact hk this
    rw [ite_eq_left h, ite_eq_left hk]
  · rw [ite_eq_right h]
    split_ifs with h'
    · have hx : m x = none := by
        by_contra hx
        apply h
        ext k
        simp only [mem_sel, Finset.mem_singleton]
        constructor
        · intro hk; by_contra hkx; exact hk (h' k hkx)
        · rintro rfl; exact hx
      rw [hx]; rfl
    · rfl

theorem mulB_vwedge {I J : Finset α} (hIJ : Disjoint I J) (v w : α → Fin 3 → F) :
    mulB I (vwedge I v) (vwedge J w) =
      vwedge (I ∪ J) (fun i ↦ if i ∈ I then v i else w i) := by
  funext m
  rw [mulB_apply]
  simp only [vwedge, sel_restr, sel_restrN]
  have key : ((sel m).filter (· ∈ I) = I ∧ (sel m).filter (· ∉ I) = J) ↔ sel m = I ∪ J := by
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h1, ← h2, Finset.filter_union_filter_not_eq]
    · intro h
      rw [h]
      refine ⟨?_, ?_⟩
      · ext i; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      · ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hi⟩
          · exact absurd h hi
          · exact h
        · intro h; exact ⟨Or.inr h, Finset.disjoint_right.mp hIJ h⟩
  by_cases h : sel m = I ∪ J
  · obtain ⟨h1, h2⟩ := key.mpr h
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h, Finset.prod_union hIJ]
    congr 1
    · apply Finset.prod_congr rfl; intro i hi; simp [restr, hi]
    · apply Finset.prod_congr rfl; intro i hi
      have hiI : i ∉ I := Finset.disjoint_right.mp hIJ hi
      simp [restrN, hiI]
  · rw [ite_eq_right h]
    by_cases h1 : (sel m).filter (· ∈ I) = I
    · have h2 : ¬ (sel m).filter (· ∉ I) = J := fun h2 ↦ h (key.mp ⟨h1, h2⟩)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem vwedge_insert {x : α} {I : Finset α} (hx : x ∉ I) (v : α → Fin 3 → F) :
    vwedge (insert x I) v = mulB {x} (vecAt x (v x)) (vwedge I v) := by
  rw [← vwedge_singleton, mulB_vwedge (disjoint_singleton_left.mpr hx)]
  refine (vwedge_congr fun i _ ↦ ?_).symm.trans (by rw [← insert_eq])
  split_ifs with h
  · rw [mem_singleton.mp h]
  · rfl

theorem vwedge_suppOff {I : Finset α} {x : α} (hx : x ∉ I) (v : α → Fin 3 → F) :
    SuppOff {x} (vwedge I v) :=
  (vwedge_isDsp I v).suppIn.suppOff (disjoint_singleton_left.mpr hx)

/-- The boundary of a wedge of vectors. -/
theorem bd_vwedge (χ : Fnl F α) (I : Finset α) (v : α → Fin 3 → F) :
    bd χ (vwedge I v) = ∑ t ∈ I, ev (χ t) (v t) • vwedge (I.erase t) v := by
  induction I using Finset.induction_on with
  | empty => rw [vwedge_empty, bd_one, sum_empty]
  | insert x I hx ih =>
    rw [vwedge_insert hx, bd_mulB χ (vecAt_isDsp x _).suppIn (vwedge_suppOff hx v), bd_vecAt,
      map_smul, LinearMap.smul_apply, mulB_one_left (vwedge_suppOff hx v), ih, map_sum,
      sum_insert hx, erase_insert hx]
    congr 1
    refine sum_congr rfl fun t ht ↦ ?_
    have htx : t ≠ x := fun e ↦ hx (e ▸ ht)
    rw [map_smul, erase_insert_of_ne htx.symm,
      vwedge_insert (fun h ↦ hx (mem_of_mem_erase h))]

theorem bd_wedge (χ : Fnl F α) (I : Finset α) (p : α → Palette) :
    bd χ (wedge I p) = ∑ t ∈ I, ev (χ t) (pc (p t)) • wedge (I.erase t) p :=
  bd_vwedge χ I _

/-- A span of wedges of a family closed under deleting positions is a subcomplex. -/
theorem span_wedge_subcx (χ : Fnl F α) {Φ : Finset α → (α → Palette) → Prop}
    (hΦ : ∀ I p, Φ I p → ∀ t ∈ I, Φ (I.erase t) p) :
    IsSubcx χ (span F {T | ∃ I p, Φ I p ∧ T = wedge I p}) := by
  intro T hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, p, h, rfl⟩ := hx
    rw [bd_wedge]
    exact sum_mem fun t ht ↦ smul_mem _ _ (subset_span ⟨_, p, hΦ I p h t ht, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ c hx

/-- A span of wedges is graded. -/
theorem span_wedge_graded (Φ : Finset α → (α → Palette) → Prop) :
    Graded (span F {T | ∃ I p, Φ I p ∧ T = wedge I p} : Submodule F (Ch F α)) := by
  intro j T hT
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, p, h, rfl⟩ := hx
    by_cases hj : j = I.card
    · subst hj; rw [(wedge_isDsp I p).isHom.hp_eq]; exact subset_span ⟨I, p, h, rfl⟩
    · rw [(wedge_isDsp I p).isHom.hp_of_ne hj]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ c hx

/-! ### Coordinate chains are wedges -/

theorem castSucc_ne_three (b : Fin 3) : b.castSucc ≠ 3 := by revert b; decide

/-- The palette `{a, 4}` for a coordinate `a`, and an arbitrary palette for `none`. -/
def palOf : Option (Fin 3) → Palette
  | some a => ⟨{a.castSucc, 3}, card_pair (by revert a; decide)⟩
  | none => ⟨{0, 3}, by decide⟩

theorem pc_palOf (a : Fin 3) : (pc (palOf (some a)) : Fin 3 → F) = Pi.single a 1 := by
  funext b
  simp only [pc, palOf, mem_insert, mem_singleton]
  by_cases hb : b = a
  · subst hb; simp
  · have h1 : b.castSucc ≠ a.castSucc := fun e ↦ hb (Fin.castSucc_injective _ e)
    have h2 : b.castSucc ≠ 3 := castSucc_ne_three b
    simp [h1, h2, hb]

/-- The coordinate chain at a multi-index. -/
def ptIdx (m : Idx α) : Ch F α := fun m' ↦ if m' = m then 1 else 0

theorem ptIdx_eq_wedge (m : Idx α) :
    (ptIdx m : Ch F α) = wedge (sel m) (fun i ↦ palOf (m i)) := by
  funext m'
  simp only [ptIdx, wedge]
  by_cases he : m' = m
  · subst he
    rw [ite_eq_left rfl, ite_eq_left rfl]
    symm
    refine Finset.prod_eq_one fun i hi ↦ ?_
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mem_sel.mp hi)
    rw [ha]
    simp [pc_palOf]
  · rw [ite_eq_right he]
    split_ifs with hs
    · symm
      obtain ⟨i, hi⟩ : ∃ i, m' i ≠ m i := by
        by_contra h; push Not at h; exact he (funext h)
      have hiS : i ∈ sel m := by
        by_contra h
        have h1 : m i = none := notMem_sel.mp h
        have h2 : m' i = none := notMem_sel.mp (hs ▸ h)
        exact hi (h2.trans h1.symm)
      refine Finset.prod_eq_zero hiS ?_
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mem_sel.mp hiS)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mem_sel.mp (hs ▸ hiS))
      rw [ha, hb]
      have hab : b ≠ a := fun e ↦ hi (by rw [ha, hb, e])
      simp [pc_palOf, hab]
    · rfl

theorem eq_sum_ptIdx (T : Ch F α) : T = ∑ m, T m • ptIdx m := by
  funext m'
  simp [Finset.sum_apply, ptIdx]

/-- `⨂_{i ∈ I} D_i` is spanned by the wedges of palettes on `I`. -/
theorem dsp_le_span_wedge (I : Finset α) :
    (dsp I : Submodule F (Ch F α)) ≤ span F {T | ∃ p, T = wedge I p} := by
  intro T hT
  rw [eq_sum_ptIdx T]
  refine sum_mem fun m _ ↦ ?_
  by_cases h0 : T m = 0
  · rw [h0, zero_smul]; exact zero_mem _
  · have hs : sel m = I := hT m h0
    refine smul_mem _ _ (subset_span ⟨fun i ↦ palOf (m i), ?_⟩)
    rw [ptIdx_eq_wedge, hs]

/-! ### Kernel products -/

/-- The span of the kernel products `⋀_{t ∈ I} k_t`, `k_t ∈ K_t = ker χ_t`. -/
def kerSp (χ : Fnl F α) (I : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ v : α → Fin 3 → F, (∀ t ∈ I, ev (χ t) (v t) = 0) ∧ T = vwedge I v}

theorem vwedge_mem_kerSp {χ : Fnl F α} {I : Finset α} {v : α → Fin 3 → F}
    (hv : ∀ t ∈ I, ev (χ t) (v t) = 0) : vwedge I v ∈ kerSp χ I :=
  subset_span ⟨v, hv, rfl⟩

theorem bd_kerSp {χ : Fnl F α} {I : Finset α} {T : Ch F α} (hT : T ∈ kerSp χ I) :
    bd χ T = 0 := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [bd_vwedge]
    exact sum_eq_zero fun t ht ↦ by rw [hv t ht, zero_smul]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

theorem kerSp_le_dsp (χ : Fnl F α) (I : Finset α) : kerSp χ I ≤ dsp I := by
  rw [kerSp, span_le]
  rintro _ ⟨v, -, rfl⟩
  exact vwedge_isDsp I v

theorem mulB_vecAt_mem_kerSp {χ : Fnl F α} {I : Finset α} {x : α} (hx : x ∉ I)
    {k : Fin 3 → F} (hk : ev (χ x) k = 0) {T : Ch F α} (hT : T ∈ kerSp χ I) :
    mulB {x} (vecAt x k) T ∈ kerSp χ (insert x I) := by
  induction hT using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    have : mulB {x} (vecAt x k) (vwedge I v) = vwedge (insert x I) (Function.update v x k) := by
      rw [vwedge_insert hx, Function.update_self, vwedge_congr (I := I)
        (fun i hi ↦ Function.update_of_ne (ne_of_mem_of_not_mem hi hx) k v)]
    rw [this]
    refine vwedge_mem_kerSp fun t ht ↦ ?_
    rcases mem_insert.mp ht with rfl | ht
    · rw [Function.update_self]; exact hk
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hx)]; exact hv t ht
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact smul_mem _ c hy

end Wedges

/-! ### Middles, and the configurations of `X'` -/

section Configs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `b` is a *middle* of `I`: it is selected and has two distinct selected neighbours. -/
def IsMid (adj : α → α → Prop) (I : Finset α) (b : α) : Prop :=
  b ∈ I ∧ ∃ a ∈ I, ∃ c ∈ I, a ≠ c ∧ adj a b ∧ adj b c

/-- The faces of `X'`: rule (i), runs of length at most three, at most one triple.  On a cycle
of length at least five the last two conditions say that at most one selected position is a
middle. -/
structure Cfg3OK (adj : α → α → Prop) (V I : Finset α) (p : α → Palette) : Prop where
  sub : I ⊆ V
  compl : ∀ i ∈ I, ∀ j ∈ I, adj i j → p j = (p i).compl
  mid : ∀ b b', IsMid adj I b → IsMid adj I b' → b = b'

/-- The complex `X'` of an odd cycle. -/
def cfg3Sp (adj : α → α → Prop) (V : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ I p, Cfg3OK adj V I p ∧ T = wedge I p}

/-- The local complex `𝒞_C = X'_{≤ m+1}` of an odd cycle of length `2m+1`
(Definition 2.2 (iv)). -/
def oddSp (adj : α → α → Prop) (V : Finset α) (m : ℕ) : Submodule F (Ch F α) :=
  span F {T | ∃ I p, Cfg3OK adj V I p ∧ I.card ≤ m + 1 ∧ T = wedge I p}

variable {adj : α → α → Prop} {V I J : Finset α} {p : α → Palette}

theorem IsMid.mono {b : α} (h : IsMid adj I b) (hIJ : I ⊆ J) : IsMid adj J b := by
  obtain ⟨hb, a, ha, c, hc, hac, h1, h2⟩ := h
  exact ⟨hIJ hb, a, hIJ ha, c, hIJ hc, hac, h1, h2⟩

theorem Cfg3OK.subset (h : Cfg3OK adj V I p) (hJ : J ⊆ I) : Cfg3OK adj V J p :=
  ⟨hJ.trans h.sub, fun i hi j hj ↦ h.compl i (hJ hi) j (hJ hj),
    fun b b' hb hb' ↦ h.mid b b' (hb.mono hJ) (hb'.mono hJ)⟩

theorem CfgOK.not_isMid (h : CfgOK adj V I p) (b : α) : ¬ IsMid adj I b := by
  rintro ⟨hb, a, ha, c, hc, hac, h1, h2⟩
  exact hac (h.run2 a ha b hb c hc h1 h2)

theorem CfgOK.cfg3 (h : CfgOK adj V I p) : Cfg3OK adj V I p :=
  ⟨h.sub, h.compl, fun b _ hb ↦ absurd hb (h.not_isMid b)⟩

theorem Cfg3OK.cfgOK (h : Cfg3OK adj V I p) (hn : ∀ b, ¬ IsMid adj I b) : CfgOK adj V I p :=
  ⟨h.sub, h.compl, fun a ha b hb c hc h1 h2 ↦ by
    by_contra hac; exact hn b ⟨hb, a, ha, c, hc, hac, h1, h2⟩⟩

theorem wedge_mem_cfg3Sp (h : Cfg3OK adj V I p) :
    wedge I p ∈ (cfg3Sp adj V : Submodule F (Ch F α)) :=
  subset_span ⟨I, p, h, rfl⟩

theorem cfgSp_le_cfg3Sp : (cfgSp adj V : Submodule F (Ch F α)) ≤ cfg3Sp adj V := by
  rw [cfgSp, span_le]; rintro _ ⟨I, p, h, rfl⟩; exact wedge_mem_cfg3Sp h.cfg3

theorem oddSp_le_cfg3Sp (m : ℕ) : (oddSp adj V m : Submodule F (Ch F α)) ≤ cfg3Sp adj V := by
  rw [oddSp, span_le]; rintro _ ⟨I, p, h, -, rfl⟩; exact wedge_mem_cfg3Sp h

theorem cfgSp_subcx (χ : Fnl F α) : IsSubcx χ (cfgSp adj V : Submodule F (Ch F α)) := by
  unfold cfgSp
  exact span_wedge_subcx (Φ := fun I p ↦ CfgOK adj V I p) χ
    fun _ _ h t _ ↦ h.subset (erase_subset t _)

theorem cfgSp_graded : Graded (cfgSp adj V : Submodule F (Ch F α)) := by
  unfold cfgSp; exact span_wedge_graded (fun I p ↦ CfgOK adj V I p)

theorem cfg3Sp_subcx (χ : Fnl F α) : IsSubcx χ (cfg3Sp adj V : Submodule F (Ch F α)) := by
  unfold cfg3Sp
  exact span_wedge_subcx (Φ := fun I p ↦ Cfg3OK adj V I p) χ
    fun _ _ h t _ ↦ h.subset (erase_subset t _)

theorem cfg3Sp_graded : Graded (cfg3Sp adj V : Submodule F (Ch F α)) := by
  unfold cfg3Sp; exact span_wedge_graded (fun I p ↦ Cfg3OK adj V I p)

theorem oddSp_eq (m : ℕ) : (oddSp adj V m : Submodule F (Ch F α)) =
    span F {T | ∃ I p, (Cfg3OK adj V I p ∧ I.card ≤ m + 1) ∧ T = wedge I p} := by
  unfold oddSp; simp only [and_assoc]

theorem oddSp_subcx (χ : Fnl F α) (m : ℕ) : IsSubcx χ (oddSp adj V m : Submodule F (Ch F α)) := by
  rw [oddSp_eq]
  exact span_wedge_subcx (Φ := fun I p ↦ Cfg3OK adj V I p ∧ I.card ≤ m + 1) χ fun _ _ h t _ ↦
    ⟨h.1.subset (erase_subset t _), (card_le_card (erase_subset t _)).trans h.2⟩

theorem oddSp_graded (m : ℕ) : Graded (oddSp adj V m : Submodule F (Ch F α)) := by
  rw [oddSp_eq]; exact span_wedge_graded (fun I p ↦ Cfg3OK adj V I p ∧ I.card ≤ m + 1)

/-- The degree-`k` part of `X'` lies in `𝒞_C` when `k ≤ m + 1`. -/
theorem hp_mem_oddSp {m k : ℕ} (hk : k ≤ m + 1) {T : Ch F α}
    (hT : T ∈ (cfg3Sp adj V : Submodule F (Ch F α))) : hp k T ∈ (oddSp adj V m : Submodule F (Ch F α)) := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, p, hI, rfl⟩ := hx
    by_cases hIk : I.card = k
    · have hh : IsHom k (wedge (F := F) I p) := hIk ▸ (wedge_isDsp I p).isHom
      rw [hh.hp_eq]
      exact subset_span ⟨I, p, hI, hIk ▸ hk, rfl⟩
    · rw [(wedge_isDsp I p).isHom.hp_of_ne (Ne.symm hIk)]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ c hx

/-- The truncation `𝒞_C = X'_{≤ m+1}` does not change homology in degrees `≤ m`. -/
theorem exactRel_oddSp_of {χ : Fnl F α} {m j : ℕ} (hj : j ≤ m)
    (h : ExactRel χ (cfg3Sp adj V) ⊥ j) : ExactRel χ (oddSp adj V m) ⊥ j := by
  intro z hz hzj hbz
  obtain ⟨y, hy, hzy⟩ := h z (oddSp_le_cfg3Sp m hz) hzj hbz
  rw [mem_bot, sub_eq_zero] at hzy
  refine ⟨hp (j + 1) y, hp_mem_oddSp (by omega) hy, ?_⟩
  rw [bd_hp, ← hzy, hzj.hp_eq, sub_self]; exact zero_mem _

theorem exactRel_cfg3Sp_of {χ : Fnl F α} {m j : ℕ} (hj : j ≤ m)
    (h : ExactRel χ (oddSp adj V m) ⊥ j) : ExactRel χ (cfg3Sp adj V) ⊥ j := by
  intro z hz hzj hbz
  have hz' : z ∈ (oddSp adj V m : Submodule F (Ch F α)) := by
    rw [← hzj.hp_eq]; exact hp_mem_oddSp (by omega) hz
  obtain ⟨y, hy, hzy⟩ := h z hz' hzj hbz
  exact ⟨y, oddSp_le_cfg3Sp m hy, hzy⟩

end Configs

/-! ### Triples -/

section Triples

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The generator `p ⊗ p⋆ ⊗ p` of `B_{xyz}`. -/
def tgen (x y z : α) (p : Palette) : Ch F α := mulB {x} (palAt x p) (dgen y z p.compl)

/-- The triple space `B_{xyz}`. -/
def tripSp (x y z : α) : Submodule F (Ch F α) := span F (Set.range (tgen x y z))

theorem dgen_isDsp {y z : α} (hyz : y ≠ z) (p : Palette) :
    IsDsp {y, z} (dgen (F := F) y z p) := dimerSp_le hyz (subset_span ⟨p, rfl⟩)

theorem tgen_isDsp {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (p : Palette) :
    IsDsp {x, y, z} (tgen (F := F) x y z p) := by
  have := mulB_isDsp (palAt_isDsp (F := F) x p) (dgen_isDsp hyz p.compl)
    (by simp [hxy, hxz])
  rwa [singleton_union] at this

theorem tripSp_le {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (tripSp x y z : Submodule F (Ch F α)) ≤ dsp {x, y, z} := by
  rw [tripSp, span_le]; rintro _ ⟨p, rfl⟩; exact tgen_isDsp hxy hxz hyz p

theorem tgen_eq_wedge {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (r : Palette)
    (q : α → Palette) (hx : q x = r) (hy : q y = r.compl) (hz : q z = r) :
    tgen (F := F) x y z r = wedge {x, y, z} q := by
  rw [tgen, dgen_eq_wedge hyz r.compl q hy (by rw [hz, Palette.compl_compl]), ← hx,
    ← wedge_singleton x q, mulB_wedge (by simp [hxy, hxz])]
  refine wedge_congr fun i hi ↦ ?_
  split_ifs with h
  · rfl
  · rfl

theorem secCut_mulB_eq_zero {B C D : Finset α} {b : α} (hb : b ∈ B) (hbC : b ∈ C)
    (hbD : b ∉ D) {w : Ch F α} (hw : IsDsp B w) (T : Ch F α) :
    secCut C D (mulB B w T) = 0 := by
  funext m
  rw [cut_apply, Pi.zero_apply]
  split_ifs with h
  · by_contra h0
    rw [mulB_apply] at h0
    have hs := hw _ (left_ne_zero_of_mul h0)
    rw [sel_restr] at hs
    have hb' : b ∈ (sel m).filter (· ∈ B) := by rw [hs]; exact hb
    have : b ∈ sel m := (Finset.mem_filter.mp hb').1
    exact hbD (h ▸ Finset.mem_inter.mpr ⟨this, hbC⟩)
  · rfl

/-- The contraction `ι_{χ_x} : B_{xyz} → B_{yz}` on a generator. -/
theorem ctr_tgen (χ : Fnl F α) {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : Palette) :
    ctr χ {x, y, z} {y, z} (tgen x y z p) = ev (χ x) (pc p) • dgen y z p.compl := by
  have hoff : SuppOff {x} (dgen (F := F) y z p.compl) :=
    (dgen_isDsp hyz _).suppIn.suppOff (by simp [hxy, hxz])
  rw [ctr_apply, tgen, bd_mulB_single χ (palAt_isDsp x p) hoff, map_add, map_smul,
    secCut_mulB_eq_zero (mem_singleton_self x) (by simp) (by simp [hxy, hxz])
      (palAt_isDsp x p), add_zero, secCut_isDsp (dgen_isDsp hyz _), ite_eq_left, palAt,
    coeffAt_vecAt]
  ext w; simp only [mem_inter, mem_insert, mem_singleton]; tauto

theorem card_filter_pal_even (a b : Fin 3) :
    ((univ : Finset Palette).filter fun p ↦
      a.castSucc ∈ p.1 ∧ b.castSucc ∈ (Palette.compl p).1).card % 2 = 0 := by
  revert a b; decide

theorem sum_pc_mul_pc_compl [CharP F 2] (a b : Fin 3) :
    ∑ p : Palette, (pc p : Fin 3 → F) a * pc p.compl b = 0 := by
  have : ∀ p : Palette, (pc p : Fin 3 → F) a * pc p.compl b =
      if a.castSucc ∈ p.1 ∧ b.castSucc ∈ (Palette.compl p).1 then 1 else 0 := by
    intro p; simp only [pc]; split_ifs <;> simp_all
  rw [sum_congr rfl (fun p _ ↦ this p), Finset.sum_boole, CharP.natCast_eq_natCast_mod F 2,
    card_filter_pal_even]
  simp

/-- The dimer identity (2.2) for chains: `∑_p p ⊗ p⋆ = 0`. -/
theorem sum_dgen [CharP F 2] {x y : α} (hxy : x ≠ y) :
    ∑ p : Palette, dgen (F := F) x y p = 0 := by
  have hv : ∀ p : Palette, dgen (F := F) x y p =
      vwedge {x, y} (fun i ↦ if i = x then pc p else pc p.compl) := by
    intro p
    have e1 : (vecAt x (pc p) : Ch F α) =
        vwedge {x} (fun i ↦ if i = x then pc p else pc p.compl) := by
      rw [vwedge_singleton]; simp
    have e2 : (vecAt y (pc p.compl) : Ch F α) =
        vwedge {y} (fun i ↦ if i = x then pc p else pc p.compl) := by
      rw [vwedge_singleton]; simp [Ne.symm hxy]
    rw [dgen, palAt, palAt, e1, e2, mulB_vwedge (disjoint_singleton.mpr hxy), ← insert_eq]
    refine vwedge_congr fun i _ ↦ ?_
    by_cases hi : i = x
    · subst hi; simp
    · simp [hi]
  simp_rw [hv]
  funext m
  simp only [Finset.sum_apply, Pi.zero_apply, vwedge]
  by_cases hs : sel m = {x, y}
  · simp only [ite_eq_left hs, prod_pair hxy, ite_eq_right (Ne.symm hxy)]
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mem_sel.mp (hs ▸ (by simp) : x ∈ sel m))
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mem_sel.mp (hs ▸ (by simp) : y ∈ sel m))
    rw [ha, hb]
    exact sum_pc_mul_pc_compl a b
  · simp [ite_eq_right hs]

/-- `ι_{χ_x} : B_{xyz} → B_{yz}` is onto when `w_x ≥ 2` (Step 5 of Lemma 4.2). -/
theorem tripSp_map_ctr [CharP F 2] (χ : Fnl F α) {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (h : 2 ≤ twt (χ x)) :
    (tripSp x y z).map (ctr χ {x, y, z} {y, z}) = (dimerSp y z : Submodule F (Ch F α)) := by
  rw [tripSp, map_span]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, ctr_tgen χ hxy hxz hyz]
    exact smul_mem _ _ (subset_span ⟨_, rfl⟩)
  · rw [dimerSp, span_le]
    have hgen : ∀ q : Palette, ev (χ x) (pc q.compl) ≠ 0 →
        dgen (F := F) y z q ∈ span F (ctr χ {x, y, z} {y, z} '' Set.range (tgen x y z)) := by
      intro q hq
      have : dgen (F := F) y z q =
          (ev (χ x) (pc q.compl))⁻¹ • ctr χ {x, y, z} {y, z} (tgen x y z q.compl) := by
        rw [ctr_tgen χ hxy hxz hyz, Palette.compl_compl, smul_smul, inv_mul_cancel₀ hq,
          one_smul]
      rw [this]
      exact smul_mem _ _ (subset_span ⟨_, ⟨q.compl, rfl⟩, rfl⟩)
    rintro _ ⟨q, rfl⟩
    by_cases hq : ev (χ x) (pc q.compl) = 0
    · have hsum := sum_dgen (F := F) hyz
      rw [← Finset.add_sum_erase _ _ (mem_univ q), add_eq_zero_iff_eq_neg] at hsum
      change dgen y z q ∈ _
      rw [hsum]
      refine neg_mem (sum_mem fun q' hq' ↦ hgen q' fun h0 ↦ ?_)
      have hc := ann_unique_of_two_le_twt h hq h0
      have : q' = q := by rw [← Palette.compl_compl q', ← hc, Palette.compl_compl]
      exact (mem_erase.mp hq').1 this
    · exact hgen q hq

end Triples

end CompatibleDecompositions
end GraphPuzzles
