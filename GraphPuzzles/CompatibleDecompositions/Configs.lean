module

public import GraphPuzzles.CompatibleDecompositions.Wedges
public import GraphPuzzles.CompatibleDecompositions.Paths

@[expose] public section

/-!
# Configurations and their spans

A *configuration* for a symmetric adjacency relation `adj` on a set `V` of positions is a set
`I ⊆ V` with palettes `p` such that adjacent selected positions carry complementary palettes
(rule (i) of Definition 2.2) and every run has length one or two.  `cfgSp adj V` is the span of
their wedges.  For a path, the configurations are exactly the faces of Section 3, and
`pathCx_eq_cfgSp` identifies `cfgSp` with the recursively defined `pathCx`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Consecutive positions of a list -/

/-- Consecutive positions of a list, in either order. -/
def adjL : List α → α → α → Prop
  | x :: y :: L, a, b => (a = x ∧ b = y ∨ a = y ∧ b = x) ∨ adjL (y :: L) a b
  | _, _, _ => False

theorem adjL_nil (a b : α) : ¬ adjL [] a b := by simp [adjL]

theorem adjL_single (x a b : α) : ¬ adjL [x] a b := by simp [adjL]

theorem adjL_cons_cons {x y : α} {L : List α} {a b : α} :
    adjL (x :: y :: L) a b ↔ (a = x ∧ b = y ∨ a = y ∧ b = x) ∨ adjL (y :: L) a b := by
  rw [adjL]

theorem adjL_symm : ∀ {L : List α} {a b : α}, adjL L a b → adjL L b a
  | [], _, _, h => absurd h (adjL_nil _ _)
  | [_], _, _, h => absurd h (adjL_single _ _ _)
  | _ :: _ :: _, _, _, h => by
    rw [adjL_cons_cons] at h ⊢
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (adjL_symm h)

theorem adjL_mem : ∀ {L : List α} {a b : α}, adjL L a b → a ∈ L ∧ b ∈ L
  | [], _, _, h => absurd h (adjL_nil _ _)
  | [_], _, _, h => absurd h (adjL_single _ _ _)
  | _ :: _ :: _, _, _, h => by
    rw [adjL_cons_cons] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
    · simp
    · simp
    · obtain ⟨h1, h2⟩ := adjL_mem h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem adjL_cons_of {x : α} {L : List α} {a b : α} (h : adjL L a b) : adjL (x :: L) a b := by
  cases L with
  | nil => exact absurd h (adjL_nil _ _)
  | cons y L => exact adjL_cons_cons.mpr (Or.inr h)

theorem adjL_of_tail {L : List α} {a b : α} (h : adjL L.tail a b) : adjL L a b := by
  cases L with
  | nil => exact h
  | cons x L => exact adjL_cons_of h

theorem adjL_of_cons {x : α} {L : List α} {a b : α} (h : adjL (x :: L) a b) (ha : a ≠ x)
    (hb : b ≠ x) : adjL L a b := by
  cases L with
  | nil => exact absurd h (adjL_single _ _ _)
  | cons y L =>
    rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨_, h2⟩) | h
    · exact absurd h1 ha
    · exact absurd h2 hb
    · exact h

theorem adjL_irrefl : ∀ {L : List α}, L.Nodup → ∀ a : α, ¬ adjL L a a
  | [], _, a => adjL_nil a a
  | [x], _, a => adjL_single x a a
  | x :: y :: L, hL, a => by
    intro h
    have hxy : x ≠ y := (nodup_facts hL).1
    rcases adjL_cons_cons.mp h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
    · exact hxy (h1.symm.trans h2)
    · exact hxy (h2.symm.trans h1)
    · exact adjL_irrefl hL.of_cons a h

theorem adjL_head {x : α} {L : List α} (hL : (x :: L).Nodup) {b : α}
    (h : adjL (x :: L) x b) : ∃ N, L = b :: N := by
  cases L with
  | nil => exact absurd h (adjL_single _ _ _)
  | cons y L =>
    rcases adjL_cons_cons.mp h with (⟨_, rfl⟩ | ⟨h1, _⟩) | h
    · exact ⟨L, rfl⟩
    · exact absurd (by rw [h1]; exact List.mem_cons_self) (List.nodup_cons.mp hL).1
    · exact absurd (adjL_mem h).1 (List.nodup_cons.mp hL).1

theorem adjL_tail_of {x : α} {M : List α} (h : (x :: M).Nodup) {a b : α} (ha : a ∈ M.tail)
    (hb : b ∈ M.tail) (hab : adjL (x :: M) a b) : adjL M.tail a b := by
  cases M with
  | nil => exact absurd ha List.not_mem_nil
  | cons y N =>
    obtain ⟨-, hxN, hyN, -, -, -, -, -⟩ := nodup_facts h
    simp only [List.tail_cons] at ha hb ⊢
    have h1 := adjL_of_cons hab (fun e ↦ hxN (e ▸ ha)) (fun e ↦ hxN (e ▸ hb))
    exact adjL_of_cons h1 (fun e ↦ hyN (e ▸ ha)) (fun e ↦ hyN (e ▸ hb))

/-! ### Configurations -/

/-- A configuration for the adjacency `adj` on `V`: selected positions `I ⊆ V` with palettes
`p`, complementary on adjacent selected positions, with runs of length one or two. -/
structure CfgOK (adj : α → α → Prop) (V I : Finset α) (p : α → Palette) : Prop where
  sub : I ⊆ V
  compl : ∀ i ∈ I, ∀ j ∈ I, adj i j → p j = (p i).compl
  run2 : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, adj a b → adj b c → a = c

/-- The span of the wedges of all configurations. -/
def cfgSp (adj : α → α → Prop) (V : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ I p, CfgOK adj V I p ∧ T = wedge I p}

variable {adj adj' : α → α → Prop} {V W I J : Finset α} {p q : α → Palette}

theorem wedge_mem_cfgSp (h : CfgOK adj V I p) :
    wedge I p ∈ (cfgSp adj V : Submodule F (Ch F α)) :=
  subset_span ⟨I, p, h, rfl⟩

theorem CfgOK.mono (h : CfgOK adj V I p) (hV : I ⊆ W)
    (hadj : ∀ a ∈ I, ∀ b ∈ I, adj' a b → adj a b) : CfgOK adj' W I p where
  sub := hV
  compl i hi j hj hij := h.compl i hi j hj (hadj i hi j hj hij)
  run2 a ha b hb c hc hab hbc :=
    h.run2 a ha b hb c hc (hadj a ha b hb hab) (hadj b hb c hc hbc)

theorem CfgOK.subset (h : CfgOK adj V I p) (hJ : J ⊆ I) : CfgOK adj V J p :=
  ⟨hJ.trans h.sub, fun i hi j hj ↦ h.compl i (hJ hi) j (hJ hj),
    fun a ha b hb c hc ↦ h.run2 a (hJ ha) b (hJ hb) c (hJ hc)⟩

theorem cfgSp_le_of (h : ∀ I p, CfgOK adj V I p → CfgOK adj' W I p) :
    (cfgSp adj V : Submodule F (Ch F α)) ≤ cfgSp adj' W := by
  rw [cfgSp, span_le]; rintro _ ⟨I, p, hI, rfl⟩; exact wedge_mem_cfgSp (h I p hI)

theorem cfgSp_mono (hVW : V ⊆ W) : (cfgSp adj V : Submodule F (Ch F α)) ≤ cfgSp adj W :=
  cfgSp_le_of fun _ _ h ↦ h.mono (h.sub.trans hVW) fun _ _ _ _ h ↦ h

theorem cfgSp_congr (h : ∀ u ∈ V, ∀ v ∈ V, adj u v ↔ adj' u v) :
    (cfgSp adj V : Submodule F (Ch F α)) = cfgSp adj' V :=
  le_antisymm
    (cfgSp_le_of fun _ _ hI ↦ hI.mono hI.sub fun a ha b hb hab ↦
      (h a (hI.sub ha) b (hI.sub hb)).mpr hab)
    (cfgSp_le_of fun _ _ hI ↦ hI.mono hI.sub fun a ha b hb hab ↦
      (h a (hI.sub ha) b (hI.sub hb)).mp hab)

theorem cfgOK_empty (adj : α → α → Prop) (V : Finset α) (p : α → Palette) :
    CfgOK adj V ∅ p :=
  ⟨empty_subset _, by simp, by simp⟩

theorem unitSp_le_cfgSp : (unitSp : Submodule F (Ch F α)) ≤ cfgSp adj V := by
  rw [unitSp, span_le, Set.singleton_subset_iff]
  have := wedge_mem_cfgSp (F := F) (cfgOK_empty adj V (fun _ ↦ ⟨{0, 3}, by decide⟩))
  rwa [wedge_empty] at this

theorem CfgOK.union (hsymm : ∀ a b, adj a b → adj b a) (hI : CfgOK adj V I p)
    (hJ : CfgOK adj V J q) (hd : Disjoint I J) (hIJ : ∀ a ∈ I, ∀ b ∈ J, ¬ adj a b) :
    CfgOK adj V (I ∪ J) (fun i ↦ if i ∈ I then p i else q i) := by
  have hIJ' : ∀ a ∈ J, ∀ b ∈ I, ¬ adj a b := fun a ha b hb h ↦ hIJ b hb a ha (hsymm a b h)
  refine ⟨union_subset hI.sub hJ.sub, ?_, ?_⟩
  · intro i hi j hj hij
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · simp only [ite_eq_left hi, ite_eq_left hj]; exact hI.compl i hi j hj hij
    · exact absurd hij (hIJ i hi j hj)
    · exact absurd hij (hIJ' i hi j hj)
    · simp only [ite_eq_right (disjoint_right.mp hd hi), ite_eq_right (disjoint_right.mp hd hj)]
      exact hJ.compl i hi j hj hij
  · intro a ha b hb c hc hab hbc
    rcases mem_union.mp hb with hb | hb
    · have ha' : a ∈ I := by
        rcases mem_union.mp ha with ha | ha
        · exact ha
        · exact absurd hab (hIJ' a ha b hb)
      have hc' : c ∈ I := by
        rcases mem_union.mp hc with hc | hc
        · exact hc
        · exact absurd hbc (hIJ b hb c hc)
      exact hI.run2 a ha' b hb c hc' hab hbc
    · have ha' : a ∈ J := by
        rcases mem_union.mp ha with ha | ha
        · exact absurd hab (hIJ a ha b hb)
        · exact ha
      have hc' : c ∈ J := by
        rcases mem_union.mp hc with hc | hc
        · exact absurd hbc (hIJ' b hb c hc)
        · exact hc
      exact hJ.run2 a ha' b hb c hc' hab hbc

theorem cfgOK_single {x : α} (hirr : ¬ adj x x) (hx : x ∈ V) (q : α → Palette) :
    CfgOK adj V {x} q :=
  ⟨singleton_subset_iff.mpr hx,
    fun i hi j hj h ↦ by
      rw [mem_singleton.mp hi, mem_singleton.mp hj] at h; exact absurd h hirr,
    fun a ha _ _ c hc _ _ ↦ by rw [mem_singleton.mp ha, mem_singleton.mp hc]⟩

theorem cfgOK_pair {x y : α} (hx : x ∈ V) (hy : y ∈ V) (hirx : ¬ adj x x)
    (hiry : ¬ adj y y) (hq : q y = (q x).compl) : CfgOK adj V {x, y} q := by
  refine ⟨by simp [insert_subset_iff, hx, hy], ?_, ?_⟩
  · intro i hi j hj h
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd h hirx
    · exact hq
    · rw [hq, Palette.compl_compl]
    · exact absurd h hiry
  · intro a ha b hb c hc hab hbc
    simp only [mem_insert, mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | rfl | exact absurd hab hirx | exact absurd hab hiry | exact absurd hbc hirx |
        exact absurd hbc hiry

/-! ### Splitting a wedge -/

theorem wedge_split_single {x : α} (hx : x ∈ I) (p : α → Palette) :
    wedge (F := F) I p = mulB {x} (wedge {x} p) (wedge (I.erase x) p) := by
  rw [mulB_wedge (disjoint_singleton_left.mpr (notMem_erase x I))]
  simp only [ite_self]
  rw [← insert_eq, insert_erase hx]

theorem wedge_split_pair {x y : α} (hx : x ∈ I) (hy : y ∈ I) (p : α → Palette) :
    wedge (F := F) I p = mulB {x, y} (wedge {x, y} p) (wedge ((I.erase x).erase y) p) := by
  have hd : Disjoint ({x, y} : Finset α) ((I.erase x).erase y) := by
    rw [disjoint_left]
    intro a ha h
    simp only [mem_insert, mem_singleton] at ha
    simp only [mem_erase] at h
    rcases ha with rfl | rfl
    · exact h.2.1 rfl
    · exact h.1 rfl
  rw [mulB_wedge hd]
  simp only [ite_self]
  congr 1
  ext i
  simp only [mem_union, mem_insert, mem_singleton, mem_erase]
  constructor
  · intro h
    by_cases h1 : i = x
    · exact Or.inl (Or.inl h1)
    by_cases h2 : i = y
    · exact Or.inl (Or.inr h2)
    exact Or.inr ⟨h2, h1, h⟩
  · rintro ((rfl | rfl) | ⟨-, -, h⟩)
    · exact hx
    · exact hy
    · exact h

/-! ### Products with a singleton or a dimer -/

theorem map₂_single_le_cfgSp (hsymm : ∀ a b, adj a b → adj b a) {x : α} (hx : x ∈ V)
    (hirr : ¬ adj x x) (hW : W ⊆ V) (hxW : x ∉ W) (hna : ∀ v ∈ W, ¬ adj x v) :
    map₂ (mulB {x}) (dsp {x}) (cfgSp adj W) ≤ (cfgSp adj V : Submodule F (Ch F α)) := by
  rw [dsp_eq_span_wedge, cfgSp, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨q, rfl⟩, _, ⟨I, p, hI, rfl⟩, rfl⟩
  have hd : Disjoint {x} I := disjoint_singleton_left.mpr fun h ↦ hxW (hI.sub h)
  show mulB {x} (wedge {x} q) (wedge I p) ∈ _
  rw [mulB_wedge hd]
  exact wedge_mem_cfgSp ((cfgOK_single hirr hx q).union hsymm
    (hI.mono (hI.sub.trans hW) fun _ _ _ _ h ↦ h) hd
    fun a ha b hb ↦ by rw [mem_singleton.mp ha]; exact hna b (hI.sub hb))

theorem map₂_dimer_le_cfgSp (hsymm : ∀ a b, adj a b → adj b a) {x y : α} (hxy : x ≠ y)
    (hx : x ∈ V) (hy : y ∈ V) (hirx : ¬ adj x x) (hiry : ¬ adj y y) (hW : W ⊆ V)
    (hxW : x ∉ W) (hyW : y ∉ W) (hna : ∀ v ∈ W, ¬ adj x v ∧ ¬ adj y v) :
    map₂ (mulB {x, y}) (dimerSp x y) (cfgSp adj W) ≤ (cfgSp adj V : Submodule F (Ch F α)) := by
  rw [dimerSp_eq, cfgSp, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨r, rfl⟩, _, ⟨I, p, hI, rfl⟩, rfl⟩
  obtain ⟨q, hqx, hqy⟩ : ∃ q : α → Palette, q x = r ∧ q y = r.compl :=
    ⟨fun i ↦ if i = x then r else r.compl, ite_eq_left rfl, ite_eq_right hxy.symm⟩
  show mulB {x, y} (dgen x y r) (wedge I p) ∈ _
  rw [dgen_eq_wedge hxy r q hqx hqy]
  have hd : Disjoint ({x, y} : Finset α) I := by
    rw [disjoint_left]
    intro a ha h
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hxW (hI.sub h)
    · exact hyW (hI.sub h)
  rw [mulB_wedge hd]
  refine wedge_mem_cfgSp ((cfgOK_pair hx hy hirx hiry (by rw [hqx, hqy])).union hsymm
    (hI.mono (hI.sub.trans hW) fun _ _ _ _ h ↦ h) hd ?_)
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact (hna b (hI.sub hb)).1
  · exact (hna b (hI.sub hb)).2

/-! ### Paths -/

theorem adjL_symm' (L : List α) : ∀ a b, adjL L a b → adjL L b a := fun _ _ h ↦ adjL_symm h

theorem wedge_mem_pathCx : ∀ (L : List α), L.Nodup → ∀ (I : Finset α) (p : α → Palette),
    CfgOK (adjL L) L.toFinset I p → wedge I p ∈ (pathCx L : Submodule F (Ch F α))
  | [], _, I, p, h => by
    have : I = ∅ := subset_empty.mp (by simpa using h.sub)
    subst this; rw [wedge_empty]; exact one_mem_pathCx []
  | [x], _, I, p, h => by
    by_cases hx : x ∈ I
    · have hI' : I.erase x = ∅ := by
        ext a
        simp only [mem_erase, notMem_empty, iff_false, not_and]
        intro hax haI
        have := h.sub haI
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_singleton] at this
        exact hax this
      rw [wedge_split_single hx, hI', wedge_empty]
      have := pathCx_single_le (F := F) x []
        (apply_mem_map₂ _ (wedge_isDsp {x} p) (one_mem_pathCx []))
      exact this
    · have : I = ∅ := by
        ext a
        simp only [notMem_empty, iff_false]
        intro haI
        have := h.sub haI
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_singleton] at this
        exact hx (this ▸ haI)
      subst this; rw [wedge_empty]; exact one_mem_pathCx _
  | x :: y :: N, hL, I, p, h => by
    obtain ⟨hxy, hxN, hyN, hxNt, hyNt, hyN', hN, hNt⟩ := nodup_facts hL
    have hadj : adjL (x :: y :: N) x y := adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    by_cases hx : x ∈ I
    · by_cases hy : y ∈ I
      · have hz : ∀ z ∈ I, z ∈ N → z ∈ N.tail := by
          intro z hz hzN
          cases N with
          | nil => exact absurd hzN List.not_mem_nil
          | cons w N' =>
            rcases List.mem_cons.mp hzN with rfl | h'
            · exfalso
              have hyz : adjL (x :: y :: z :: N') y z :=
                adjL_cons_of (adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
              have := h.run2 x hx y hy z hz hadj hyz
              exact hxN (this ▸ List.mem_cons_self)
            · exact h'
        have hI'sub : (I.erase x).erase y ⊆ N.tail.toFinset := by
          intro a ha
          simp only [mem_erase] at ha
          obtain ⟨hay, hax, haI⟩ := ha
          have := h.sub haI
          simp only [List.mem_toFinset, List.mem_cons] at this
          rcases this with rfl | rfl | haN
          · exact absurd rfl hax
          · exact absurd rfl hay
          · exact List.mem_toFinset.mpr (hz a haI haN)
        have hI' : CfgOK (adjL N.tail) N.tail.toFinset ((I.erase x).erase y) p :=
          (h.subset (fun a ha ↦ by simp only [mem_erase] at ha; exact ha.2.2)).mono hI'sub
            fun a _ b _ hab ↦ adjL_cons_of (adjL_cons_of (adjL_of_tail hab))
        rw [wedge_split_pair hx hy, ← dgen_eq_wedge hxy (p x) p rfl (h.compl x hx y hy hadj)]
        exact pathCx_dimer_le x y N (apply_mem_map₂ _ (subset_span ⟨p x, rfl⟩)
          (wedge_mem_pathCx N.tail hNt _ p hI'))
      · have hI'sub : I.erase x ⊆ N.toFinset := by
          intro a ha
          simp only [mem_erase] at ha
          have := h.sub ha.2
          simp only [List.mem_toFinset, List.mem_cons] at this
          rcases this with rfl | rfl | haN
          · exact absurd rfl ha.1
          · exact absurd ha.2 hy
          · exact List.mem_toFinset.mpr haN
        have hI' : CfgOK (adjL N) N.toFinset (I.erase x) p :=
          (h.subset (erase_subset x I)).mono hI'sub fun a _ b _ hab ↦
            adjL_cons_of (adjL_cons_of hab)
        rw [wedge_split_single hx]
        exact pathCx_single_le x (y :: N) (apply_mem_map₂ _ (wedge_isDsp {x} p)
          (wedge_mem_pathCx N hN _ p hI'))
    · have hsub : I ⊆ (y :: N).toFinset := by
        intro a ha
        have := h.sub ha
        simp only [List.mem_toFinset, List.mem_cons] at this ⊢
        rcases this with rfl | h'
        · exact absurd ha hx
        · exact h'
      exact pathCx_tail_le x (y :: N) (wedge_mem_pathCx (y :: N) hyN' I p
        (h.mono hsub fun a _ b _ hab ↦ adjL_cons_of hab))
termination_by L => L.length
decreasing_by
  all_goals simp_wf
  omega

theorem pathCx_le_cfgSp : ∀ (L : List α), L.Nodup →
    (pathCx L : Submodule F (Ch F α)) ≤ cfgSp (adjL L) L.toFinset
  | [], _ => by rw [pathCx_nil]; exact unitSp_le_cfgSp
  | [x], _ => by
    rw [pathCx_single]
    refine sup_le unitSp_le_cfgSp ?_
    refine (map₂_le_map₂_right (unitSp_le_cfgSp (adj := adjL [x]) (V := ∅))).trans ?_
    exact map₂_single_le_cfgSp (adjL_symm' _) (by simp) (adjL_single x x x) (empty_subset _)
      (notMem_empty x) (by simp)
  | x :: y :: N, hL => by
    obtain ⟨hxy, hxN, hyN, hxNt, hyNt, hyN', hN, hNt⟩ := nodup_facts hL
    have hx0 : ∀ v, adjL (x :: y :: N) x v → v = y := by
      intro v hv
      obtain ⟨N', hN'⟩ := adjL_head hL hv
      exact (List.cons_eq_cons.mp hN').1.symm
    have hNtN : ∀ v ∈ N.tail, v ∈ N := fun v hv ↦ List.mem_of_mem_tail hv
    rw [pathCx_cons_cons]
    refine sup_le (sup_le ?_ ?_) ?_
    · refine (pathCx_le_cfgSp (y :: N) hyN').trans (cfgSp_le_of fun I p hI ↦ ?_)
      refine hI.mono (hI.sub.trans ?_) fun a ha b hb hab ↦ adjL_of_cons hab ?_ ?_
      · intro v; simp only [List.mem_toFinset, List.mem_cons]; tauto
      · intro e; have := hI.sub ha; rw [e] at this
        exact (List.nodup_cons.mp hL).1 (List.mem_toFinset.mp this)
      · intro e; have := hI.sub hb; rw [e] at this
        exact (List.nodup_cons.mp hL).1 (List.mem_toFinset.mp this)
    · refine (map₂_le_map₂_right ((pathCx_le_cfgSp N hN).trans
        (cfgSp_le_of (adj' := adjL (x :: y :: N)) fun I p hI ↦ hI.mono hI.sub
          fun a ha b hb hab ↦ adjL_tail_of hL (by simpa using hI.sub ha)
            (by simpa using hI.sub hb) hab))).trans ?_
      refine map₂_single_le_cfgSp (adjL_symm' _) (by simp)
        (adjL_irrefl hL x) (fun v hv ↦ by simp only [List.mem_toFinset] at hv ⊢; simp [hv])
        (by simpa using hxN) fun v hv hxv ↦ ?_
      rw [hx0 v hxv] at hv; exact hyN (List.mem_toFinset.mp hv)
    · refine (map₂_le_map₂_right ((pathCx_le_cfgSp N.tail hNt).trans
        (cfgSp_le_of (adj' := adjL (x :: y :: N)) fun I p hI ↦ hI.mono hI.sub
          fun a ha b hb hab ↦ ?_))).trans ?_
      · have ha' : a ∈ N.tail := by simpa using hI.sub ha
        have hb' : b ∈ N.tail := by simpa using hI.sub hb
        exact adjL_tail_of hyN' ha' hb'
          (adjL_cons_of (adjL_tail_of hL (hNtN a ha') (hNtN b hb') hab))
      refine map₂_dimer_le_cfgSp (adjL_symm' _) hxy (by simp) (by simp) (adjL_irrefl hL x)
        (adjL_irrefl hL y)
        (fun v hv ↦ by simp only [List.mem_toFinset] at hv ⊢; simp [hNtN v hv])
        (by simpa using hxNt) (by simpa using hyNt) fun v hv ↦ ⟨fun hxv ↦ ?_, fun hyv ↦ ?_⟩
      · rw [hx0 v hxv] at hv; exact hyNt (List.mem_toFinset.mp hv)
      · have hv' : v ∈ N.tail := List.mem_toFinset.mp hv
        have hvx : v ≠ x := fun e ↦ hxNt (e ▸ hv')
        obtain ⟨N', hN'⟩ := adjL_head hyN' (adjL_of_cons hyv hxy.symm hvx)
        subst hN'
        exact (List.nodup_cons.mp hN).1 hv'
termination_by L => L.length
decreasing_by
  all_goals simp_wf
  omega

/-- The path complex is the span of the wedges of the faces of the path. -/
theorem pathCx_eq_cfgSp (L : List α) (hL : L.Nodup) :
    (pathCx L : Submodule F (Ch F α)) = cfgSp (adjL L) L.toFinset :=
  le_antisymm (pathCx_le_cfgSp L hL) (by
    rw [cfgSp, span_le]; rintro _ ⟨I, p, hI, rfl⟩; exact wedge_mem_pathCx L hL I p hI)

end CompatibleDecompositions
end GraphPuzzles
