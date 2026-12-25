module

public import GraphPuzzles.CompatibleDecompositions.OddCycle

@[expose] public section

/-!
# Tools for the Claim in Step 5 of Lemma 4.2

* configurations of `P'` on a path (`Cfg3OK` for `adjL L`): restriction, unions, the faces
  `{1} ∪ J` and `{1,2,3} ∪ J`;
* the subcomplex `A = (D_2 ⊗ P_{≥4})[1] ⊕ (B_{12} ⊗ P_{≥4})[2]` over `S_2 = P_{1} ⊗ P_{≥3}` and
  its bound `6 μ ≥ W̃(P_{≥4}) + 12` (`bound_A2`), as in Case 1 of Proposition 3.3;
* the boundary of a triple block `B_{123} ⊗ P_{≥5}` (`mulB_tgen_bd`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule Module

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- Associativity of block products. -/
theorem mulB_mulB (B C : Finset α) (S S' T : Ch F α) :
    mulB (B ∪ C) (mulB B S S') T = mulB B S (mulB C S' T) := by
  funext m
  simp only [mulB_apply, mul_assoc]
  have h1 : restr B (restr (B ∪ C) m) = restr B m := by
    funext i; by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;> simp [restr, hb, hc]
  have h2 : restrN B (restr (B ∪ C) m) = restr C (restrN B m) := by
    funext i; by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;> simp [restr, restrN, hb, hc]
  have h3 : restrN (B ∪ C) m = restrN C (restrN B m) := by
    funext i; by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;> simp [restrN, hb, hc]
  rw [h1, h2, h3]

/-! ### Configurations of `X'` -/

section Cfg3

variable {adj adj' : α → α → Prop} {V W I J : Finset α} {p q : α → Palette} {b : α}

theorem IsMid.mono_adj (h : IsMid adj J b) (hJ : J ⊆ W)
    (hadj : ∀ u ∈ W, ∀ v ∈ W, adj u v → adj' u v) : IsMid adj' J b := by
  obtain ⟨hb, a, ha, c, hc, hac, h1, h2⟩ := h
  exact ⟨hb, a, ha, c, hc, hac, hadj a (hJ ha) b (hJ hb) h1, hadj b (hJ hb) c (hJ hc) h2⟩

theorem Cfg3OK.mono' (h : Cfg3OK adj' W J q) (hW : W ⊆ V)
    (hadj : ∀ u ∈ W, ∀ v ∈ W, adj u v → adj' u v) : Cfg3OK adj V J q :=
  ⟨h.sub.trans hW, fun u hu v hv huv ↦ h.compl u hu v hv (hadj u (h.sub hu) v (h.sub hv) huv),
    fun b b' hb hb' ↦ h.mid b b' (hb.mono_adj h.sub hadj) (hb'.mono_adj h.sub hadj)⟩

theorem not_isMid_single {x : α} : ¬ IsMid adj {x} b := by
  rintro ⟨-, a, ha, c, hc, hac, -, -⟩
  exact hac ((mem_singleton.mp ha).trans (mem_singleton.mp hc).symm)

theorem cfg3OK_single {x : α} (hirr : ¬ adj x x) (hx : x ∈ V) (q : α → Palette) :
    Cfg3OK adj V {x} q := by
  refine ⟨singleton_subset_iff.mpr hx, fun u hu v hv h ↦ ?_, fun b b' hb ↦ absurd hb
    not_isMid_single⟩
  rw [mem_singleton.mp hu, mem_singleton.mp hv] at h
  exact absurd h hirr

theorem IsMid.of_union (hna : ∀ a ∈ I, ∀ c ∈ J, ¬ adj a c ∧ ¬ adj c a)
    (h : IsMid adj (I ∪ J) b) : (b ∈ I ∧ IsMid adj I b) ∨ (b ∈ J ∧ IsMid adj J b) := by
  obtain ⟨hb, a, ha, c, hc, hac, h1, h2⟩ := h
  rcases mem_union.mp hb with hbI | hbJ
  · refine Or.inl ⟨hbI, hbI, a, ?_, c, ?_, hac, h1, h2⟩
    · rcases mem_union.mp ha with h | h
      · exact h
      · exact absurd h1 (hna b hbI a h).2
    · rcases mem_union.mp hc with h | h
      · exact h
      · exact absurd h2 (hna b hbI c h).1
  · refine Or.inr ⟨hbJ, hbJ, a, ?_, c, ?_, hac, h1, h2⟩
    · rcases mem_union.mp ha with h | h
      · exact absurd h1 (hna a h b hbJ).1
      · exact h
    · rcases mem_union.mp hc with h | h
      · exact absurd h2 (hna c h b hbJ).2
      · exact h

theorem Cfg3OK.union (hI : Cfg3OK adj V I p) (hJ : Cfg3OK adj V J q) (hd : Disjoint I J)
    (hna : ∀ a ∈ I, ∀ c ∈ J, ¬ adj a c ∧ ¬ adj c a)
    (hmid : (∀ b, ¬ IsMid adj I b) ∨ (∀ b, ¬ IsMid adj J b)) :
    Cfg3OK adj V (I ∪ J) (fun i ↦ if i ∈ I then p i else q i) := by
  refine ⟨union_subset hI.sub hJ.sub, fun u hu v hv h ↦ ?_, fun b b' hb hb' ↦ ?_⟩
  · rcases mem_union.mp hu with huI | huJ <;> rcases mem_union.mp hv with hvI | hvJ
    · simp only [ite_eq_left huI, ite_eq_left hvI]; exact hI.compl u huI v hvI h
    · exact absurd h (hna u huI v hvJ).1
    · exact absurd h (hna v hvI u huJ).2
    · have huI : u ∉ I := fun h ↦ disjoint_left.mp hd h huJ
      have hvI : v ∉ I := fun h ↦ disjoint_left.mp hd h hvJ
      simp only [ite_eq_right huI, ite_eq_right hvI]; exact hJ.compl u huJ v hvJ h
  · rcases hb.of_union hna with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
      rcases hb'.of_union hna with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hI.mid b b' h1 h2
    · rcases hmid with h | h
      · exact absurd h1 (h b)
      · exact absurd h2 (h b')
    · rcases hmid with h | h
      · exact absurd h2 (h b')
      · exact absurd h1 (h b)
    · exact hJ.mid b b' h1 h2

end Cfg3

/-! ### Paths -/

section PathAdj

theorem adjL_cons_iff_of_ne {x : α} {L : List α} {u v : α} (hu : u ≠ x) (hv : v ≠ x) :
    adjL (x :: L) u v ↔ adjL L u v :=
  ⟨fun h ↦ adjL_of_cons h hu hv, adjL_cons_of⟩

theorem adjL_head_iff {x y : α} {L : List α} (hL : (x :: y :: L).Nodup) {v : α} :
    adjL (x :: y :: L) x v ↔ v = y := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := adjL_head hL h
    exact (List.cons.inj hN).1.symm
  · rintro rfl; exact adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))

theorem adjL_path4 {x1 x2 x3 x4 : α} {R : List α} {u v : α} :
    adjL (x1 :: x2 :: x3 :: x4 :: R) u v ↔ (u = x1 ∧ v = x2 ∨ u = x2 ∧ v = x1) ∨
      (u = x2 ∧ v = x3 ∨ u = x3 ∧ v = x2) ∨ (u = x3 ∧ v = x4 ∨ u = x4 ∧ v = x3) ∨
        adjL (x4 :: R) u v := by
  simp only [adjL_cons_cons, or_assoc]

/-- `P_{L'} ⊆ P'_{L'}` and the faces `{1} ∪ J`. -/
theorem map₂_single_le_cfg3Sp {x1 x2 : α} {L' : List α} (hL : (x1 :: x2 :: L').Nodup) :
    map₂ (mulB {x1}) (dsp {x1}) (cfg3Sp (adjL L') L'.toFinset) ≤
      (cfg3Sp (adjL (x1 :: x2 :: L')) (x1 :: x2 :: L').toFinset : Submodule F (Ch F α)) := by
  obtain ⟨hx12, hx1L, hx2L, -, -, -, -, -⟩ := nodup_facts hL
  rw [dsp_eq_span_wedge, cfg3Sp, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨q, rfl⟩, _, ⟨J, p, hJ, rfl⟩, rfl⟩
  have hJL : ∀ {u}, u ∈ J → u ∈ L' := fun hu ↦ List.mem_toFinset.mp (hJ.sub hu)
  have hd : Disjoint {x1} J := disjoint_singleton_left.mpr fun h ↦ hx1L (hJL h)
  show mulB {x1} (wedge {x1} q) (wedge J p) ∈ _
  rw [mulB_wedge hd]
  refine wedge_mem_cfg3Sp ((cfg3OK_single (adjL_irrefl hL x1) (by simp) q).union
    (hJ.mono' ?_ ?_) hd ?_ (Or.inl fun b ↦ not_isMid_single))
  · intro u hu
    simp only [List.mem_toFinset, List.mem_cons] at hu ⊢
    exact Or.inr (Or.inr hu)
  · intro u hu v hv h
    have hu' := List.mem_toFinset.mp hu
    have hv' := List.mem_toFinset.mp hv
    have n1 : ∀ {w}, w ∈ L' → w ≠ x1 := fun hw e ↦ hx1L (e ▸ hw)
    have n2 : ∀ {w}, w ∈ L' → w ≠ x2 := fun hw e ↦ hx2L (e ▸ hw)
    exact (adjL_cons_iff_of_ne (n2 hu') (n2 hv')).mp
      ((adjL_cons_iff_of_ne (n1 hu') (n1 hv')).mp h)
  · intro a ha c hc
    rw [mem_singleton.mp ha]
    have hc' := hJL hc
    refine ⟨fun h ↦ hx2L ?_, fun h ↦ hx2L ?_⟩
    · rw [← (adjL_head_iff hL).mp h]; exact hc'
    · rw [← (adjL_head_iff hL).mp (adjL_symm h)]; exact hc'

theorem pathCx_le_cfg3Sp (L : List α) (hL : L.Nodup) :
    (pathCx L : Submodule F (Ch F α)) ≤ cfg3Sp (adjL L) L.toFinset := by
  rw [pathCx_eq_cfgSp L hL]; exact cfgSp_le_cfg3Sp

/-- The faces `{1, 2, 3} ∪ J` with `J` a face of the path `5, 6, …`. -/
theorem map₂_trip_le_cfg3Sp {x1 x2 x3 x4 : α} {R : List α}
    (hL : (x1 :: x2 :: x3 :: x4 :: R).Nodup) :
    map₂ (mulB {x1, x2, x3}) (tripSp x1 x2 x3) (pathCx R) ≤
      (cfg3Sp (adjL (x1 :: x2 :: x3 :: x4 :: R)) (x1 :: x2 :: x3 :: x4 :: R).toFinset :
        Submodule F (Ch F α)) := by
  have hR : R.Nodup := ((((hL.of_cons).of_cons).of_cons).of_cons)
  have hL' := hL
  simp only [List.nodup_cons, List.mem_cons, not_or] at hL'
  obtain ⟨⟨h12, h13, h14, h1R⟩, ⟨h23, h24, h2R⟩, ⟨h34, h3R⟩, h4R, -⟩ := hL'
  rw [tripSp, pathCx_eq_cfgSp R hR, cfgSp, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨r, rfl⟩, _, ⟨J, q, hJ, rfl⟩, rfl⟩
  have hJR : ∀ {u}, u ∈ J → u ∈ R := fun hu ↦ List.mem_toFinset.mp (hJ.sub hu)
  set Q : α → Palette := fun u ↦ if u = x2 then r.compl else r with hQ
  have hQ1 : Q x1 = r := ite_eq_right h12
  have hQ2 : Q x2 = r.compl := ite_eq_left rfl
  have hQ3 : Q x3 = r := ite_eq_right (Ne.symm h23)
  have hd : Disjoint ({x1, x2, x3} : Finset α) J := by
    rw [disjoint_left]
    intro u hu huJ
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact h1R (hJR huJ)
    · exact h2R (hJR huJ)
    · exact h3R (hJR huJ)
  show mulB {x1, x2, x3} (tgen x1 x2 x3 r) (wedge J q) ∈ _
  rw [tgen_eq_wedge h12 h13 h23 r Q hQ1 hQ2 hQ3, mulB_wedge hd]
  -- `u ∈ {x1, x2, x3}` is adjacent to no position of `R`
  have hfar : ∀ u, (u = x1 ∨ u = x2 ∨ u = x3) → ∀ v ∈ R,
      ¬ adjL (x1 :: x2 :: x3 :: x4 :: R) u v ∧ ¬ adjL (x1 :: x2 :: x3 :: x4 :: R) v u := by
    intro u hu v hv
    have hv1 : v ≠ x1 := fun e ↦ h1R (e ▸ hv)
    have hv2 : v ≠ x2 := fun e ↦ h2R (e ▸ hv)
    have hv3 : v ≠ x3 := fun e ↦ h3R (e ▸ hv)
    have hv4 : v ≠ x4 := fun e ↦ h4R (e ▸ hv)
    have hu4 : u ∉ x4 :: R := by
      simp only [List.mem_cons, not_or]
      rcases hu with rfl | rfl | rfl
      · exact ⟨h14, h1R⟩
      · exact ⟨h24, h2R⟩
      · exact ⟨h34, h3R⟩
    constructor
    · intro h
      rw [adjL_path4] at h
      rcases h with (⟨-, e⟩ | ⟨-, e⟩) | (⟨-, e⟩ | ⟨-, e⟩) | (⟨-, e⟩ | ⟨-, e⟩) | h
      all_goals first
        | exact hv1 e | exact hv2 e | exact hv3 e | exact hv4 e
        | exact hu4 (adjL_mem h).1
    · intro h
      rw [adjL_path4] at h
      rcases h with (⟨e, -⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩) | h
      all_goals first
        | exact hv1 e | exact hv2 e | exact hv3 e | exact hv4 e
        | exact hu4 (adjL_mem h).2
  have hT : Cfg3OK (adjL (x1 :: x2 :: x3 :: x4 :: R)) (x1 :: x2 :: x3 :: x4 :: R).toFinset
      {x1, x2, x3} Q := by
    have mem3 : ∀ {u}, u ∈ ({x1, x2, x3} : Finset α) → u = x1 ∨ u = x2 ∨ u = x3 := by
      intro u hu; simpa only [mem_insert, mem_singleton] using hu
    have not4 : ∀ {u}, u ∈ ({x1, x2, x3} : Finset α) → u ∉ x4 :: R := by
      intro u hu
      simp only [List.mem_cons, not_or]
      rcases mem3 hu with rfl | rfl | rfl
      · exact ⟨h14, h1R⟩
      · exact ⟨h24, h2R⟩
      · exact ⟨h34, h3R⟩
    refine ⟨fun u hu ↦ ?_, fun u hu v hv h ↦ ?_, fun b b' hb hb' ↦ ?_⟩
    · rcases mem3 hu with rfl | rfl | rfl <;> simp
    · rw [adjL_path4] at h
      rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
      · rw [hQ1, hQ2]
      · rw [hQ1, hQ2, Palette.compl_compl]
      · rw [hQ2, hQ3, Palette.compl_compl]
      · rw [hQ2, hQ3]
      · exact absurd List.mem_cons_self (not4 hv)
      · exact absurd List.mem_cons_self (not4 hu)
      · exact absurd (adjL_mem h).1 (not4 hu)
    · -- the only middle is `x2`
      have h3n : x3 ∉ x4 :: R := by simp only [List.mem_cons, not_or]; exact ⟨h34, h3R⟩
      have nb1 : ∀ v, (adjL (x1 :: x2 :: x3 :: x4 :: R) x1 v ∨
          adjL (x1 :: x2 :: x3 :: x4 :: R) v x1) → v = x2 := by
        rintro v (h | h)
        · exact (adjL_head_iff hL).mp h
        · exact (adjL_head_iff hL).mp (adjL_symm h)
      have nb3 : ∀ v, (adjL (x1 :: x2 :: x3 :: x4 :: R) x3 v ∨
          adjL (x1 :: x2 :: x3 :: x4 :: R) v x3) → v = x2 ∨ v = x4 := by
        rintro v (h | h) <;> rw [adjL_path4] at h
        · rcases h with (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩) | h
          all_goals first
            | exact absurd e1.symm h13 | exact absurd e1.symm h23 | exact Or.inl e2
            | exact Or.inr e2 | exact absurd e1 h34 | exact absurd (adjL_mem h).1 h3n
        · rcases h with (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩) | h
          all_goals first
            | exact absurd e2.symm h23 | exact absurd e2.symm h13 | exact Or.inl e1
            | exact absurd e2 h34 | exact Or.inr e1 | exact absurd (adjL_mem h).2 h3n
      have key : ∀ {c}, IsMid (adjL (x1 :: x2 :: x3 :: x4 :: R)) {x1, x2, x3} c → c = x2 := by
        rintro c ⟨hc, a, ha, d, hd', had, h1, h2⟩
        have na : a ≠ x4 := fun e ↦ not4 ha (e ▸ List.mem_cons_self)
        have nd : d ≠ x4 := fun e ↦ not4 hd' (e ▸ List.mem_cons_self)
        rcases mem3 hc with e | e | e
        · rw [e] at h1 h2
          exact absurd ((nb1 a (Or.inr h1)).trans (nb1 d (Or.inl h2)).symm) had
        · exact e
        · rw [e] at h1 h2
          have ha2 := (nb3 a (Or.inr h1)).resolve_right na
          have hd2 := (nb3 d (Or.inl h2)).resolve_right nd
          exact absurd (ha2.trans hd2.symm) had
      exact (key hb).trans (key hb').symm
  refine wedge_mem_cfg3Sp (hT.union ((CfgOK.cfg3 hJ).mono' ?_ ?_) hd ?_ (Or.inr ?_))
  · intro u hu
    simp only [List.mem_toFinset, List.mem_cons] at hu ⊢
    exact Or.inr (Or.inr (Or.inr (Or.inr hu)))
  · intro u hu v hv h
    have hu' := List.mem_toFinset.mp hu
    have hv' := List.mem_toFinset.mp hv
    have n : ∀ {w} (y : α), y ∉ R → w ∈ R → w ≠ y := fun y hy hw e ↦ hy (e ▸ hw)
    exact (adjL_cons_iff_of_ne (n x4 h4R hu') (n x4 h4R hv')).mp
      ((adjL_cons_iff_of_ne (n x3 h3R hu') (n x3 h3R hv')).mp
      ((adjL_cons_iff_of_ne (n x2 h2R hu') (n x2 h2R hv')).mp
      ((adjL_cons_iff_of_ne (n x1 h1R hu') (n x1 h1R hv')).mp h)))
  · intro a ha c hc
    have := hfar a (by simpa only [mem_insert, mem_singleton] using ha) c (hJR hc)
    exact this
  · intro b hb
    have hb' := hb.mono_adj (adj' := adjL R) (W := R.toFinset) hJ.sub fun u hu v hv h ↦ by
      have hu' := List.mem_toFinset.mp hu
      have hv' := List.mem_toFinset.mp hv
      have n : ∀ {w} (y : α), y ∉ R → w ∈ R → w ≠ y := fun y hy hw e ↦ hy (e ▸ hw)
      exact (adjL_cons_iff_of_ne (n x4 h4R hu') (n x4 h4R hv')).mp
        ((adjL_cons_iff_of_ne (n x3 h3R hu') (n x3 h3R hv')).mp
        ((adjL_cons_iff_of_ne (n x2 h2R hu') (n x2 h2R hv')).mp
        ((adjL_cons_iff_of_ne (n x1 h1R hu') (n x1 h1R hv')).mp h)))
    exact hJ.not_isMid b hb'

end PathAdj

/-! ### The subcomplexes `S_2 ⊆ A` and the bound for `A / S_2` -/

/-- `S_2 = P_{1} ⊗ P_{≥3}` for the path `x1 :: x2 :: L'`. -/
def sTwo (x1 : α) (L' : List α) : Submodule F (Ch F α) :=
  pathCx L' ⊔ map₂ (mulB {x1}) (dsp {x1}) (pathCx L')

/-- `S_2 + A`: the faces that do not contain the dimer `{2, 3}`. -/
def aTwo (x1 x2 : α) (L' : List α) : Submodule F (Ch F α) :=
  sTwo x1 L' ⊔ map₂ (mulB {x2}) (dsp {x2}) (pathCx L'.tail) ⊔
    map₂ (mulB {x1, x2}) (dimerSp x1 x2) (pathCx L'.tail)

section Blocks

variable [CharP F 2] (χ : Fnl F α)

theorem sTwo_le_pathCx (x1 x2 : α) (L' : List α) :
    (sTwo x1 L' : Submodule F (Ch F α)) ≤ pathCx (x1 :: x2 :: L') := by
  rw [sTwo, pathCx_cons_cons]
  exact sup_le ((pathCx_tail_le x2 L').trans (le_sup_left.trans le_sup_left))
    (le_sup_right.trans le_sup_left)

theorem aTwo_le_pathCx (x1 x2 : α) (L' : List α) :
    (aTwo x1 x2 L' : Submodule F (Ch F α)) ≤ pathCx (x1 :: x2 :: L') := by
  refine sup_le (sup_le (sTwo_le_pathCx x1 x2 L') ?_) ?_
  · rw [pathCx_cons_cons]
    exact (pathCx_single_le x2 L').trans (le_sup_left.trans le_sup_left)
  · rw [pathCx_cons_cons]; exact le_sup_right

theorem pathCx_pair_eq (x1 x2 : α) :
    (pathCx [x1, x2] : Submodule F (Ch F α)) = aTwo x1 x2 [] := by
  rw [aTwo, sTwo, pathCx_cons_cons, pathCx_single, List.tail_nil, pathCx_nil]
  simp only [sup_assoc, sup_comm, sup_left_comm]

theorem pathCx_four_eq (x1 x2 x3 x4 : α) (R : List α) :
    (pathCx (x1 :: x2 :: x3 :: x4 :: R) : Submodule F (Ch F α)) =
      aTwo x1 x2 (x3 :: x4 :: R) ⊔ map₂ (mulB {x2, x3}) (dimerSp x2 x3) (pathCx R) := by
  rw [aTwo, sTwo, pathCx_cons_cons x1 x2, pathCx_cons_cons x2 x3, List.tail_cons, List.tail_cons]
  simp only [sup_assoc, sup_comm, sup_left_comm]

theorem sTwo_graded (x1 : α) {L' : List α} (hL' : L'.Nodup) :
    Graded (sTwo x1 L' : Submodule F (Ch F α)) :=
  (pathCx_graded L' hL').sup (graded_map₂ le_rfl (pathCx_graded L' hL'))

theorem aTwo_graded (x1 x2 : α) {L' : List α} (hx12 : x1 ≠ x2) (hL' : L'.Nodup) :
    Graded (aTwo x1 x2 L' : Submodule F (Ch F α)) :=
  graded_sup3 (sTwo_graded x1 hL') (graded_map₂ le_rfl (pathCx_graded _ ((List.tail_sublist L').nodup hL')))
    (graded_map₂ (dimerSp_le hx12) (pathCx_graded _ ((List.tail_sublist L').nodup hL')))

/-- `6 μ(A) ≥ W̃(P_{≥4}) + 12` relative to `S_2`, for `x1` strong (Case 1 of Prop. 3.3). -/
theorem bound_A2 {x1 x2 : α} {L' : List α} (hL : (x1 :: x2 :: L').Nodup)
    (h1 : IsStrong (χ x1)) :
    Bound χ (aTwo x1 x2 L') (sTwo x1 L') (wsum χ L'.tail + 12) := by
  obtain ⟨hx12, hx1L, hx2L, hx1t, hx2t, -, hL', hLt⟩ := nodup_facts hL
  rw [aTwo]
  set PR : Submodule F (Ch F α) := pathCx L' with hPR
  set P3 : Submodule F (Ch F α) := pathCx L'.tail with hP3
  set S1 : Submodule F (Ch F α) := sTwo x1 L' with hS1
  have hS1eq : S1 = PR ⊔ map₂ (mulB {x1}) (dsp {x1}) PR := rfl
  have hPRoff1 : PR ≤ offSp {x1} := pathCx_le_offSp (by simpa using hx1L)
  have hPRoff2 : PR ≤ offSp {x2} := pathCx_le_offSp (by simpa using hx2L)
  have hS1off2 : S1 ≤ offSp {x2} := by
    rw [hS1eq]
    exact sup_le hPRoff2 (map₂_dsp_le_offSp le_rfl (by simpa using hx12.symm) hPRoff2)
  have hP3off : P3 ≤ offSp {x1, x2} := pathCx_le_offSp (by simp [hx1t, hx2t])
  have hP3off1 : P3 ≤ offSp {x1} := hP3off.trans (offSp_mono (by simp))
  have hP3off2 : P3 ≤ offSp {x2} := hP3off.trans (offSp_mono (by simp))
  have hP3le : P3 ≤ PR := pathCx_tail_le_self L'
  have hPRg : Graded PR := pathCx_graded _ hL'
  have hP3g : Graded P3 := pathCx_graded _ hLt
  have hPRc : IsSubcx χ PR := pathCx_subcx χ _ hL'
  have hP3c : IsSubcx χ P3 := pathCx_subcx χ _ hLt
  have hS1g : Graded S1 := sTwo_graded x1 hL'
  have hS1c : IsSubcx χ S1 := by
    rw [hS1eq]
    exact isSubcx_block le_rfl hPRoff1 hPRc hPRc fun w hw T hT ↦
      mem_sup_left (by rw [mulB_single_bd χ hw (hPRoff1 hT)]; exact smul_mem _ _ hT)
  have hcard12 : ({x1, x2} : Finset α).card = 2 := card_pair hx12
  have hcard' : ({x1, x2} : Finset α).card = ({x2} : Finset α).card + 1 := by
    rw [hcard12, card_singleton]
  have hzero : ∀ {B : Finset α} (M : Submodule F (Ch F α)) (w T : Ch F α),
      T ∈ (⊥ : Submodule F (Ch F α)) → mulB B w T ∈ M :=
    fun _ w T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _
  have hU2 : ∀ w ∈ (dsp {x2} : Submodule F (Ch F α)), ∀ T ∈ P3, mulB {x2} (bd χ w) T ∈ S1 :=
    fun w hw T hT ↦ by
      rw [mulB_single_bd χ hw (hP3off2 hT), hS1eq]
      exact mem_sup_left (smul_mem _ _ (hP3le hT))
  have hpair : ∀ w ∈ (dsp {x1, x2} : Submodule F (Ch F α)), ∀ T ∈ P3,
      mulB {x1, x2} (bd χ w) T = mulB {x1} (ctr χ {x1, x2} {x1} w) T +
        mulB {x2} (ctr χ {x1, x2} {x2} w) T :=
    fun w hw T hT ↦ mulB_pair_bd χ hx12 hw (hP3off hT)
  have h12_1 : ∀ w ∈ (dsp {x1, x2} : Submodule F (Ch F α)), ∀ T ∈ P3,
      mulB {x1} (ctr χ {x1, x2} {x1} w) T ∈ S1 :=
    fun w hw T hT ↦ by
      rw [hS1eq]; exact mem_sup_right (apply_mem_map₂ _ (ctr_pair_mem χ hw) (hP3le hT))
  have hD2off1 : map₂ (mulB {x2}) (dsp {x2}) P3 ≤ offSp {x1} :=
    map₂_dsp_le_offSp le_rfl (by simpa using hx12) hP3off1
  set f0 := ctr χ {x1, x2} {x2} with hf0
  have hsurj := dimerSp_map_ctr_right χ hx12 h1
  obtain ⟨L0, hL0B, hsup0, hdK0, hdL0, hmap0⟩ := exists_split f0 (dimerSp x1 x2)
  set K0 := dimerSp x1 x2 ⊓ LinearMap.ker f0 with hK0
  have hL0d : L0 ≤ dsp {x1, x2} := hL0B.trans (dimerSp_le hx12)
  have hK0d : K0 ≤ dsp {x1, x2} := inf_le_left.trans (dimerSp_le hx12)
  have hfL0 : L0.map f0 = dsp {x2} := hmap0.trans hsurj
  have hA2a : ∀ w ∈ L0, ∀ T ∈ P3, mulB {x1, x2} (bd χ w) T - mulB {x2} (f0 w) T ∈ S1 := by
    intro w hw T hT
    rw [hpair w (hL0d hw) T hT, add_sub_cancel_right]
    exact h12_1 w (hL0d hw) T hT
  have hcone := bound_coneSpC (χ := χ) (C := {x1, x2}) (B1 := {x2}) (B2 := {x1, x2})
    (by simp) subset_rfl hcard' (W1 := dsp {x2}) (W2 := L0) (W1' := ⊥) (W2' := ⊥) le_rfl
    hL0d bot_le bot_le disjoint_bot_right disjoint_bot_right f0 hdL0 hfL0 (P1 := P3)
    (P2 := P3) (A := S1) hP3off le_rfl hP3g hP3g hS1g hS1c hU2 hA2a
    (le_comap_secCut_of_offSp (by simp) hS1off2)
    (le_comap_secCut_of_offSp (by simp) hS1off2)
    (bound_self χ P3 (wsum χ L'.tail + 12))
  have hA1g : Graded (S1 ⊔ map₂ (mulB {x2}) (dsp {x2}) P3 ⊔ map₂ (mulB {x1, x2}) L0 P3) :=
    graded_sup3 hS1g (graded_map₂ le_rfl hP3g) (graded_map₂ hL0d hP3g)
  have hA1c : IsSubcx χ (S1 ⊔ map₂ (mulB {x2}) (dsp {x2}) P3 ⊔ map₂ (mulB {x1, x2}) L0 P3) :=
    isSubcx_cone (by simp) le_rfl hL0d hP3off le_rfl hS1c hP3c hP3c f0
      (fun w hw ↦ hfL0 ▸ mem_map_of_mem hw) hU2 hA2a
  have hK0bd : ∀ w ∈ K0, ∀ T ∈ P3, mulB {x1, x2} (bd χ w) T ∈
      S1 ⊔ map₂ (mulB {x2}) (dsp {x2}) P3 ⊔ map₂ (mulB {x1, x2}) L0 P3 := by
    intro w hw T hT
    rw [hpair w (hK0d hw) T hT, show f0 w = 0 from LinearMap.mem_ker.mp (mem_inf.mp hw).2,
      map_zero, LinearMap.zero_apply, add_zero]
    exact mem_sup_left (mem_sup_left (h12_1 w (hK0d hw) T hT))
  have hblockK := bound_blockSpC (χ := χ) (C := {x1, x2}) (B := {x1, x2}) subset_rfl
    (W := K0) (W' := L0) hK0d (hL0d.trans (dsp_le_inSp _)) hdK0 (P := P3) (P' := ⊥)
    hP3off bot_le hP3g hA1g hA1c hK0bd (fun w _ T hT ↦ hzero _ w T hT)
    (sup_le (sup_le (le_comap_secCut_of_offSp (by simp) hS1off2)
      (le_comap_secCut_of_offSp (by simp) hD2off1))
      (map₂_le_comap_secCut hL0d (hP3off.trans (offSp_mono Finset.sdiff_subset))
        fun _ ↦ le_sup_of_le_left (map₂_le_map₂ le_rfl le_top))) (prop_paths χ L'.tail hLt).1
  simp only [card_singleton, mul_one, hcard12] at hcone hblockK
  have hB := Bound.trans (le_sup_left.trans le_sup_left) hA1g
    (hA1g.sup (graded_map₂ hK0d hP3g)) le_sup_left
    (hcone.mono (c' := wsum χ L'.tail + 12) (by omega))
    (hblockK.mono (c' := wsum χ L'.tail + 12) (by omega))
  have heq : S1 ⊔ map₂ (mulB {x2}) (dsp {x2}) P3 ⊔ map₂ (mulB {x1, x2}) L0 P3 ⊔
      map₂ (mulB {x1, x2}) K0 P3 =
      S1 ⊔ map₂ (mulB {x2}) (dsp {x2}) P3 ⊔ map₂ (mulB {x1, x2}) (dimerSp x1 x2) P3 := by
    rw [← hsup0, map₂_sup_left]
    simp only [sup_assoc, sup_comm]
  rw [heq] at hB
  exact hB

/-- The boundary of a triple block. -/
theorem mulB_bd_tgen {x1 x2 x3 : α} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (p : Palette) {T : Ch F α} (hT : SuppOff {x1, x2, x3} T) :
    mulB {x1, x2, x3} (bd χ (tgen x1 x2 x3 p)) T =
      ev (χ x1) (pc p) • mulB {x2, x3} (dgen x2 x3 p.compl) T +
        ev (χ x2) (pc p.compl) • mulB {x1} (palAt x1 p) (mulB {x3} (palAt x3 p) T) +
        ev (χ x3) (pc p) • mulB {x1, x2} (dgen x1 x2 p) T := by
  have hoff : SuppOff {x1} (dgen (F := F) x2 x3 p.compl) :=
    (dgen_isDsp h23 _).suppIn.suppOff (by simp [h12, h13])
  have hb : bd χ (tgen x1 x2 x3 p) = ev (χ x1) (pc p) • dgen x2 x3 p.compl +
      (ev (χ x2) (pc p.compl) • mulB {x1} (palAt x1 p) (palAt x3 p) +
        ev (χ x3) (pc p) • mulB {x1} (palAt x1 p) (palAt x2 p.compl)) := by
    rw [tgen, bd_mulB_single χ (palAt_isDsp x1 p) hoff, palAt, coeffAt_vecAt, ← palAt,
      bd_dgen χ h23, Palette.compl_compl, map_add, map_smul, map_smul]
  rw [hb, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
    map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  have e1 : mulB {x1, x2, x3} (dgen x2 x3 p.compl) T = mulB {x2, x3} (dgen x2 x3 p.compl) T :=
    mulB_congr (by intro u; simp only [mem_insert, mem_singleton]; tauto)
      (dgen_isDsp h23 _).suppIn hT
  have e2 : mulB {x1, x2, x3} (mulB {x1} (palAt x1 p) (palAt x3 p)) T =
      mulB {x1} (palAt x1 p) (mulB {x3} (palAt x3 p) T) := by
    have hsub : ({x1} ∪ {x3} : Finset α) ⊆ {x1, x2, x3} := by
      intro u; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [mulB_congr hsub (mulB_isDsp (palAt_isDsp x1 p) (palAt_isDsp x3 p)
        (by simpa using h13)).suppIn hT, mulB_mulB]
  have e3 : mulB {x1, x2, x3} (mulB {x1} (palAt x1 p) (palAt x2 p.compl)) T =
      mulB {x1, x2} (dgen x1 x2 p) T :=
    mulB_congr (by intro u; simp only [mem_insert, mem_singleton]; tauto)
      (dgen_isDsp h12 p).suppIn hT
  rw [e1, e2, e3]
  abel

/-- Step 5 (`B_{23}`-part): a cycle of `P` is homologous in `P'` to a chain of `S_2 + A`. -/
theorem claim_stepA {x1 x2 x3 x4 : α} {R : List α} (hL : (x1 :: x2 :: x3 :: x4 :: R).Nodup)
    (h1 : 2 ≤ twt (χ x1)) {z : Ch F α} (hz : z ∈ pathCx (x1 :: x2 :: x3 :: x4 :: R))
    (hzc : bd χ z = 0) :
    ∃ β ∈ (map₂ (mulB {x1, x2, x3}) (tripSp x1 x2 x3) (pathCx R) : Submodule F (Ch F α)),
      z - bd χ β ∈ aTwo x1 x2 (x3 :: x4 :: R) := by
  classical
  have hR : R.Nodup := ((((hL.of_cons).of_cons).of_cons).of_cons)
  have hL' := hL
  simp only [List.nodup_cons, List.mem_cons, not_or] at hL'
  obtain ⟨⟨h12, h13, h14, h1R⟩, ⟨h23, h24, h2R⟩, ⟨h34, h3R⟩, h4R, -⟩ := hL'
  set C3 : Finset α := {x1, x2, x3} with hC3
  have hRoff : (pathCx R : Submodule F (Ch F α)) ≤ offSp C3 :=
    pathCx_le_offSp (by simp [hC3, h1R, h2R, h3R])
  have hRoff23 : (pathCx R : Submodule F (Ch F α)) ≤ offSp {x2, x3} :=
    hRoff.trans (offSp_mono (by intro u; simp [hC3]; tauto))
  rw [pathCx_four_eq] at hz
  obtain ⟨a, ha, π, hπ, rfl⟩ := mem_sup.mp hz
  -- a basis of `B_{23}`
  let bB := Basis.ofVectorSpace F (dimerSp (F := F) x2 x3)
  have : Fintype (Basis.ofVectorSpaceIndex F (dimerSp (F := F) x2 x3)) :=
    FiniteDimensional.fintypeBasisIndex bB
  have hspan := span_range_subtype_basis bB
  have hli : LinearIndependent F fun k ↦ (bB k : Ch F α) :=
    bB.linearIndependent.map' (dimerSp x2 x3).subtype (Submodule.ker_subtype _)
  have hmem : ∀ k, (bB k : Ch F α) ∈ dimerSp x2 x3 := fun k ↦ (bB k).2
  have hdsp : ∀ k, IsDsp {x2, x3} (bB k : Ch F α) := fun k ↦ dimerSp_le h23 (hmem k)
  rw [← hspan, mem_map₂_span_iff] at hπ
  obtain ⟨γ, hγ, rfl⟩ := hπ
  -- the `γ_ν` are cycles
  have hcut : secCut C3 {x2, x3} (bd χ (a + ∑ k, mulB {x2, x3} (bB k : Ch F α) (γ k))) =
      ∑ k, mulB {x2, x3} (bB k : Ch F α) (bd χ (γ k)) := by
    rw [map_add, map_add, map_sum, map_sum]
    have ha0 : secCut C3 {x2, x3} (bd χ a) = 0 := by
      rw [aTwo, sTwo] at ha
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := mem_sup.mp ha
      obtain ⟨a3, ha3, a4, ha4, rfl⟩ := mem_sup.mp ha1
      have hoff2 : (sTwo x1 (x3 :: x4 :: R) : Submodule F (Ch F α)) ≤ offSp {x2} := by
        refine sup_le (pathCx_le_offSp (by simp [h23, h24, h2R])) ?_
        exact map₂_dsp_le_offSp le_rfl (by simpa using (Ne.symm h12))
          (pathCx_le_offSp (by simp [h23, h24, h2R]))
      have hoff3a : map₂ (mulB {x2}) (dsp {x2}) (pathCx (x3 :: x4 :: R).tail) ≤
          (offSp {x3} : Submodule F (Ch F α)) :=
        map₂_dsp_le_offSp le_rfl (by simpa using (Ne.symm h23))
          (pathCx_le_offSp (by simp [h34, h3R]))
      have hoff3b : map₂ (mulB {x1, x2}) (dimerSp x1 x2) (pathCx (x3 :: x4 :: R).tail) ≤
          (offSp {x3} : Submodule F (Ch F α)) :=
        map₂_dsp_le_offSp (dimerSp_le h12) (by simp [(Ne.symm h13), (Ne.symm h23)])
          (pathCx_le_offSp (by simp [h34, h3R]))
      rw [map_add, map_add, map_add, map_add,
        secCut_of_suppOff (by simp) (hoff2 ha3).bd_supp,
        secCut_of_suppOff (by simp) (hoff3a ha4).bd_supp,
        secCut_of_suppOff (by simp) (hoff3b ha2).bd_supp, add_zero, add_zero]
    rw [ha0, zero_add]
    have hne2 : ({x2} : Finset α) ≠ {x2, x3} := by
      intro e
      have : x3 ∈ ({x2} : Finset α) := by rw [e]; simp
      exact h23 (mem_singleton.mp this).symm
    have hne3 : ({x3} : Finset α) ≠ {x2, x3} := by
      intro e
      have : x2 ∈ ({x3} : Finset α) := by rw [e]; simp
      exact h23 (mem_singleton.mp this)
    refine sum_congr rfl fun k _ ↦ ?_
    have hγo := hRoff (hγ k)
    rw [bd_mulB χ (hdsp k).suppIn (hRoff23 (hγ k)), map_add,
      bd_pair_eq χ h23 (hdsp k), map_add, LinearMap.add_apply, map_add,
      mulB_congr (B := {x2}) (by simp) (ctr_pair_mem χ (hdsp k)).suppIn (hRoff23 (hγ k)),
      mulB_congr (B := {x3}) (by simp) (ctr_pair_mem χ (hdsp k)).suppIn (hRoff23 (hγ k)),
      secCut_mulB_ne (by simp [hC3]) hne2 (ctr_pair_mem χ (hdsp k)) hγo,
      secCut_mulB_ne (by simp [hC3]) hne3 (ctr_pair_mem χ (hdsp k)) hγo,
      secCut_mulB (hdsp k) (hγo.bd_supp.mono sdiff_subset), ite_eq_left, zero_add, zero_add]
    ext u; simp only [mem_inter, hC3, mem_insert, mem_singleton]; tauto
  rw [hzc, map_zero] at hcut
  have hγc : ∀ k, bd χ (γ k) = 0 :=
    extract_bot hli (fun k ↦ (hdsp k).suppIn) (fun k ↦ (hRoff23 (hγ k)).bd_supp) hcut.symm
  -- lifting to `B_{123}`
  have hlift : ∀ k, ∃ u ∈ (tripSp x1 x2 x3 : Submodule F (Ch F α)),
      ctr χ C3 {x2, x3} u = bB k := by
    intro k
    have : (bB k : Ch F α) ∈ (tripSp x1 x2 x3).map (ctr χ C3 {x2, x3}) := by
      rw [hC3, tripSp_map_ctr χ h12 h13 h23 h1]; exact hmem k
    obtain ⟨u, hu, e⟩ := Submodule.mem_map.mp this
    exact ⟨u, hu, e⟩
  choose u hu hue using hlift
  refine ⟨∑ k, mulB C3 (u k) (γ k), sum_mem fun k _ ↦ apply_mem_map₂ _ (hu k) (hγ k), ?_⟩
  -- the boundary of `β` is `π` modulo `S_2 + A`
  have hdiff : ∀ w ∈ (tripSp x1 x2 x3 : Submodule F (Ch F α)), ∀ T ∈ (pathCx R :
      Submodule F (Ch F α)), mulB C3 (bd χ w) T - mulB {x2, x3} (ctr χ C3 {x2, x3} w) T ∈
        aTwo x1 x2 (x3 :: x4 :: R) := by
    intro w hw T hT
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, rfl⟩ := hw
      rw [mulB_bd_tgen χ h12 h13 h23 p (hRoff hT), ctr_tgen χ h12 h13 h23, map_smul,
        LinearMap.smul_apply, add_assoc, add_sub_cancel_left]
      refine add_mem (smul_mem _ _ ?_) (smul_mem _ _ ?_)
      · refine mem_sup_left (mem_sup_left (mem_sup_right (apply_mem_map₂ _ (palAt_isDsp x1 p)
          ?_)))
        exact pathCx_single_le x3 (x4 :: R) (apply_mem_map₂ _ (palAt_isDsp x3 p) hT)
      · exact mem_sup_right (apply_mem_map₂ _ (subset_span ⟨p, rfl⟩) (pathCx_tail_le x4 R hT))
    | zero => simp only [map_zero, LinearMap.zero_apply, sub_zero]; exact zero_mem _
    | add w w' _ _ h h' =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply]
      convert add_mem h h' using 1; abel
    | smul c w _ h =>
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
        ← smul_sub]
      exact smul_mem _ c h
  have hbd : bd χ (∑ k, mulB C3 (u k) (γ k)) = ∑ k, mulB C3 (bd χ (u k)) (γ k) := by
    rw [map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hud : IsDsp C3 (u k) := tripSp_le h12 h13 h23 (hu k)
    rw [bd_mulB χ hud.suppIn (hRoff (hγ k)), hγc k, map_zero, add_zero]
  rw [hbd]
  have : a + ∑ k, mulB {x2, x3} (bB k : Ch F α) (γ k) - ∑ k, mulB C3 (bd χ (u k)) (γ k) =
      a - ∑ k, (mulB C3 (bd χ (u k)) (γ k) - mulB {x2, x3} (ctr χ C3 {x2, x3} (u k)) (γ k)) := by
    simp only [hue, sum_sub_distrib]; abel
  rw [this]
  exact sub_mem ha (sum_mem fun k _ ↦ hdiff _ (hu k) _ (hγ k))

end Blocks

end CompatibleDecompositions
end GraphPuzzles
