module

public import GraphPuzzles.CompatibleDecompositions.OddCycle

@[expose] public section

/-!
# Step 1 of Lemma 4.2: from `X` to `X'`

`X'/X` is the direct sum over the triples `{x-1, x, x+1}` of the complexes
`(B_{x-1,x,x+1} ⊗ P_{C - {x-2, …, x+2}})[3]`.  We filter `X'` by the set `S` of positions allowed
as middles (`midSp`), so that `midSp ∅ = X` and `midSp V = X'`, and adding one middle `x` adds
the block `B_{b x a} ⊗ P_R` (`midSp_insert`).  The block lemma and (3.1) give
`6 μ ≥ 18 + W̃(R) ≥ W̃_C + 3` for each step, hence `6 μ(X'/X) ≥ W̃_C + 3` (`bound_cfg3_cfg`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The faces of `X'` whose middles lie in `S`. -/
def midSp (adj : α → α → Prop) (V S : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ I p, (Cfg3OK adj V I p ∧ ∀ u, IsMid adj I u → u ∈ S) ∧ T = wedge I p}

section MidSp

variable {adj : α → α → Prop} {V S S' : Finset α}

theorem wedge_mem_midSp {I : Finset α} {p : α → Palette} (h : Cfg3OK adj V I p)
    (hS : ∀ u, IsMid adj I u → u ∈ S) : wedge I p ∈ (midSp adj V S : Submodule F (Ch F α)) :=
  subset_span ⟨I, p, ⟨h, hS⟩, rfl⟩

theorem midSp_subcx (χ : Fnl F α) : IsSubcx χ (midSp adj V S : Submodule F (Ch F α)) := by
  unfold midSp
  exact span_wedge_subcx (Φ := fun I p ↦ Cfg3OK adj V I p ∧ ∀ u, IsMid adj I u → u ∈ S) χ
    fun I p h t _ ↦ ⟨h.1.subset (erase_subset t I),
      fun u hu ↦ h.2 u (hu.mono (erase_subset t I))⟩

theorem midSp_graded : Graded (midSp adj V S : Submodule F (Ch F α)) := by
  unfold midSp
  exact span_wedge_graded (fun I p ↦ Cfg3OK adj V I p ∧ ∀ u, IsMid adj I u → u ∈ S)

theorem midSp_mono (h : S ⊆ S') :
    (midSp adj V S : Submodule F (Ch F α)) ≤ midSp adj V S' := by
  rw [midSp, span_le]
  rintro _ ⟨I, p, ⟨h1, h2⟩, rfl⟩
  exact wedge_mem_midSp h1 fun u hu ↦ h (h2 u hu)

theorem midSp_empty : (midSp adj V ∅ : Submodule F (Ch F α)) = cfgSp adj V := by
  apply le_antisymm
  · rw [midSp, span_le]
    rintro _ ⟨I, p, ⟨h1, h2⟩, rfl⟩
    exact wedge_mem_cfgSp (h1.cfgOK fun u hu ↦ absurd (h2 u hu) (notMem_empty u))
  · rw [cfgSp, span_le]
    rintro _ ⟨I, p, h, rfl⟩
    exact wedge_mem_midSp h.cfg3 fun u hu ↦ absurd hu (h.not_isMid u)

theorem midSp_of_subset (h : V ⊆ S) : (midSp adj V S : Submodule F (Ch F α)) = cfg3Sp adj V := by
  apply le_antisymm
  · rw [midSp, span_le]
    rintro _ ⟨I, p, ⟨h1, -⟩, rfl⟩
    exact wedge_mem_cfg3Sp h1
  · rw [cfg3Sp, span_le]
    rintro _ ⟨I, p, h1, rfl⟩
    exact wedge_mem_midSp h1 fun u hu ↦ h (h1.sub hu.1)

end MidSp

/-! ### One triple -/

section Triple

variable {adj : α → α → Prop} {V : Finset α} {x a b c d : α} {R : List α}
  (hF : TriFrame adj V x a b c d R)
include hF

theorem TriFrame.mem_V_of_R {u : α} (hu : u ∈ R) : u ∈ V :=
  (hF.memV u).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu)))))

theorem TriFrame.x_mem : x ∈ V := (hF.memV x).mpr (Or.inl rfl)
theorem TriFrame.a_mem : a ∈ V := (hF.memV a).mpr (Or.inr (Or.inl rfl))
theorem TriFrame.b_mem : b ∈ V := (hF.memV b).mpr (Or.inr (Or.inr (Or.inl rfl)))

theorem TriFrame.ne_of_R {u : α} (hu : u ∈ R) : u ≠ x ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d :=
  ⟨fun e ↦ hF.xR (e ▸ hu), fun e ↦ hF.aR (e ▸ hu), fun e ↦ hF.bR (e ▸ hu),
    fun e ↦ hF.cR (e ▸ hu), fun e ↦ hF.dR (e ▸ hu)⟩

/-- A position of `R` is adjacent to none of `b, x, a`. -/
theorem TriFrame.not_adj_R {u : α} (hu : u ∈ R) {v : α} (hv : v = b ∨ v = x ∨ v = a) :
    ¬ adj u v ∧ ¬ adj v u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF.ne_of_R hu
  have huV := hF.mem_V_of_R hu
  rcases hv with rfl | rfl | rfl
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hF.nbr_b u huV (Or.inr h) with e | e <;> contradiction
    · rcases hF.nbr_b u huV (Or.inl h) with e | e <;> contradiction
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hF.nbr_x u huV (Or.inr h) with e | e <;> contradiction
    · rcases hF.nbr_x u huV (Or.inl h) with e | e <;> contradiction
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hF.nbr_a u huV (Or.inr h) with e | e <;> contradiction
    · rcases hF.nbr_a u huV (Or.inl h) with e | e <;> contradiction

/-- `x` is a middle of `I` exactly when `b, x, a ∈ I`. -/
theorem TriFrame.isMid_x_iff {I : Finset α} (hI : I ⊆ V) :
    IsMid adj I x ↔ (x ∈ I ∧ a ∈ I ∧ b ∈ I) := by
  constructor
  · rintro ⟨hx, u, hu, w, hw, huw, h1, h2⟩
    rcases hF.nbr_x u (hI hu) (Or.inr h1) with rfl | rfl <;>
      rcases hF.nbr_x w (hI hw) (Or.inl h2) with rfl | rfl
    · exact absurd rfl huw
    · exact ⟨hx, hu, hw⟩
    · exact ⟨hx, hw, hu⟩
    · exact absurd rfl huw
  · rintro ⟨hx, ha, hb⟩
    exact ⟨hx, b, hb, a, ha, hF.nab.symm, hF.adj_bx, hF.adj_xa⟩

/-- The palettes of the faces `{b, x, a} ∪ J`. -/
def triPal (b x a : α) (r : Palette) (q : α → Palette) : α → Palette := fun u ↦
  if u = b ∨ u = a then r else if u = x then r.compl else q u

theorem TriFrame.triPal_b (r : Palette) (q : α → Palette) : triPal b x a r q b = r := by
  simp [triPal]

theorem TriFrame.triPal_a (r : Palette) (q : α → Palette) : triPal b x a r q a = r := by
  simp [triPal]

theorem TriFrame.triPal_x (r : Palette) (q : α → Palette) : triPal b x a r q x = r.compl := by
  simp [triPal, hF.nxb, hF.nxa]

theorem TriFrame.triPal_R (r : Palette) (q : α → Palette) {u : α} (hu : u ∈ R) :
    triPal b x a r q u = q u := by
  obtain ⟨h1, h2, h3, -, -⟩ := hF.ne_of_R hu
  simp [triPal, h1, h2, h3]

/-- The faces `{b, x, a} ∪ J`, for a face `J` of the path `R`, lie in `X'`, and `x` is their only
middle. -/
theorem TriFrame.tri_cfg {J : Finset α} {q : α → Palette} (hJ : CfgOK (adjL R) R.toFinset J q)
    (r : Palette) :
    Cfg3OK adj V ({b, x, a} ∪ J) (triPal b x a r q) ∧
      ∀ u, IsMid adj ({b, x, a} ∪ J) u → u = x := by
  have hJR : ∀ {u}, u ∈ J → u ∈ R := fun hu ↦ List.mem_toFinset.mp (hJ.sub hu)
  have mem3 : ∀ {u}, u ∈ ({b, x, a} ∪ J : Finset α) → u = b ∨ u = x ∨ u = a ∨ u ∈ J := by
    intro u hu
    simp only [mem_union, mem_insert, mem_singleton] at hu
    tauto
  have hsub : {b, x, a} ∪ J ⊆ V := by
    intro u hu
    rcases mem3 hu with rfl | rfl | rfl | hu
    · exact hF.b_mem
    · exact hF.x_mem
    · exact hF.a_mem
    · exact hF.mem_V_of_R (hJR hu)
  -- adjacency inside `{b, x, a} ∪ J`
  have hadjJ : ∀ {u v}, u ∈ J → v ∈ J → adj u v → adjL R u v := fun hu hv h ↦
    (hF.adjR _ (hJR hu) _ (hJR hv)).mp h
  have hmid : ∀ u, IsMid adj ({b, x, a} ∪ J) u → u = x := by
    rintro u ⟨hu, v, hv, w, hw, hvw, h1, h2⟩
    rcases mem3 hu with hub | hux | hua | huJ
    · -- `b`: its neighbours are `x` and `d`, and `d` is not selected
      rw [hub] at h1 h2
      have hd : ∀ {y}, y ∈ ({b, x, a} ∪ J : Finset α) → (adj b y ∨ adj y b) → y = x := by
        intro y hy h
        rcases hF.nbr_b y (hsub hy) h with e | e
        · exact e
        · rw [e] at hy
          rcases mem3 hy with e | e | e | e
          · exact absurd e hF.nbd.symm
          · exact absurd e hF.nxd.symm
          · exact absurd e hF.nad.symm
          · exact absurd (hJR e) hF.dR
      exact absurd ((hd hv (Or.inr h1)).trans (hd hw (Or.inl h2)).symm) hvw
    · exact hux
    · rw [hua] at h1 h2
      have hc : ∀ {y}, y ∈ ({b, x, a} ∪ J : Finset α) → (adj a y ∨ adj y a) → y = x := by
        intro y hy h
        rcases hF.nbr_a y (hsub hy) h with e | e
        · exact e
        · rw [e] at hy
          rcases mem3 hy with e | e | e | e
          · exact absurd e hF.nbc.symm
          · exact absurd e hF.nxc.symm
          · exact absurd e hF.nac.symm
          · exact absurd (hJR e) hF.cR
      exact absurd ((hc hv (Or.inr h1)).trans (hc hw (Or.inl h2)).symm) hvw
    · have inJ : ∀ {y}, y ∈ ({b, x, a} ∪ J : Finset α) → (adj u y ∨ adj y u) → y ∈ J := by
        intro y hy h
        rcases mem3 hy with e | e | e | e
        · exact absurd h (not_or.mpr (hF.not_adj_R (hJR huJ) (Or.inl e)))
        · exact absurd h (not_or.mpr (hF.not_adj_R (hJR huJ) (Or.inr (Or.inl e))))
        · exact absurd h (not_or.mpr (hF.not_adj_R (hJR huJ) (Or.inr (Or.inr e))))
        · exact e
      have hvJ := inJ hv (Or.inr h1)
      have hwJ := inJ hw (Or.inl h2)
      exact absurd (hJ.run2 v hvJ u huJ w hwJ (hadjJ hvJ huJ h1) (hadjJ huJ hwJ h2)) hvw
  refine ⟨⟨hsub, fun u hu v hv h ↦ ?_, fun u w hu hw ↦ (hmid u hu).trans (hmid w hw).symm⟩,
    hmid⟩
  have hQ : ∀ {u v}, (u = b ∨ u = x ∨ u = a) → (v = b ∨ v = x ∨ v = a) → adj u v →
      triPal b x a r q v = (triPal b x a r q u).compl := by
    intro u v hu hv h
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at h ⊢
    · rcases hF.nbr_b b hF.b_mem (Or.inl h) with e | e
      · exact absurd e.symm hF.nxb
      · exact absurd e hF.nbd
    · rw [hF.triPal_x, hF.triPal_b]
    · rcases hF.nbr_b a hF.a_mem (Or.inl h) with e | e
      · exact absurd e.symm hF.nxa
      · exact absurd e hF.nad
    · rw [hF.triPal_b, hF.triPal_x, Palette.compl_compl]
    · rcases hF.nbr_x x hF.x_mem (Or.inl h) with e | e
      · exact absurd e hF.nxa
      · exact absurd e hF.nxb
    · rw [hF.triPal_a, hF.triPal_x, Palette.compl_compl]
    · rcases hF.nbr_a b hF.b_mem (Or.inl h) with e | e
      · exact absurd e.symm hF.nxb
      · exact absurd e hF.nbc
    · rw [hF.triPal_x, hF.triPal_a]
    · rcases hF.nbr_a a hF.a_mem (Or.inl h) with e | e
      · exact absurd e.symm hF.nxa
      · exact absurd e hF.nac
  rcases mem3 hu with hu' | hu' | hu' | huJ
  · rcases mem3 hv with hv' | hv' | hv' | hvJ
    · exact hQ (Or.inl hu') (Or.inl hv') h
    · exact hQ (Or.inl hu') (Or.inr (Or.inl hv')) h
    · exact hQ (Or.inl hu') (Or.inr (Or.inr hv')) h
    · exact absurd h (hF.not_adj_R (hJR hvJ) (Or.inl hu')).2
  · rcases mem3 hv with hv' | hv' | hv' | hvJ
    · exact hQ (Or.inr (Or.inl hu')) (Or.inl hv') h
    · exact hQ (Or.inr (Or.inl hu')) (Or.inr (Or.inl hv')) h
    · exact hQ (Or.inr (Or.inl hu')) (Or.inr (Or.inr hv')) h
    · exact absurd h (hF.not_adj_R (hJR hvJ) (Or.inr (Or.inl hu'))).2
  · rcases mem3 hv with hv' | hv' | hv' | hvJ
    · exact hQ (Or.inr (Or.inr hu')) (Or.inl hv') h
    · exact hQ (Or.inr (Or.inr hu')) (Or.inr (Or.inl hv')) h
    · exact hQ (Or.inr (Or.inr hu')) (Or.inr (Or.inr hv')) h
    · exact absurd h (hF.not_adj_R (hJR hvJ) (Or.inr (Or.inr hu'))).2
  · rcases mem3 hv with hv' | hv' | hv' | hvJ
    · exact absurd h (hF.not_adj_R (hJR huJ) (Or.inl hv')).1
    · exact absurd h (hF.not_adj_R (hJR huJ) (Or.inr (Or.inl hv'))).1
    · exact absurd h (hF.not_adj_R (hJR huJ) (Or.inr (Or.inr hv'))).1
    · rw [hF.triPal_R _ _ (hJR huJ), hF.triPal_R _ _ (hJR hvJ)]
      exact hJ.compl u huJ v hvJ (hadjJ huJ hvJ h)

theorem TriFrame.disj {J : Finset α} (hJ : J ⊆ R.toFinset) : Disjoint ({b, x, a} : Finset α) J := by
  rw [disjoint_left]
  intro u hu huJ
  have := List.mem_toFinset.mp (hJ huJ)
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact hF.bR this
  · exact hF.xR this
  · exact hF.aR this

/-- `B_{bxa} ⊗ P_R` in terms of wedges. -/
theorem TriFrame.mulB_tgen_wedge {J : Finset α} {q : α → Palette}
    (hJ : CfgOK (adjL R) R.toFinset J q) (r : Palette) :
    mulB {b, x, a} (tgen b x a r) (wedge J q) =
      (wedge ({b, x, a} ∪ J) (triPal b x a r q) : Ch F α) := by
  rw [tgen_eq_wedge hF.nxb.symm hF.nab.symm hF.nxa r (triPal b x a r q) (hF.triPal_b r q)
    (hF.triPal_x r q) (hF.triPal_a r q),
    wedge_congr (I := J) (q := triPal b x a r q) fun u hu ↦
      (hF.triPal_R r q (List.mem_toFinset.mp (hJ.sub hu))).symm,
    mulB_wedge (hF.disj hJ.sub)]
  exact wedge_congr fun u _ ↦ by split_ifs <;> rfl

theorem TriFrame.map₂_le_midSp {S : Finset α} :
    map₂ (mulB {b, x, a}) (tripSp b x a) (pathCx R) ≤
      (midSp adj V (insert x S) : Submodule F (Ch F α)) := by
  rw [tripSp, pathCx_eq_cfgSp R hF.nodup, cfgSp, map₂_span_span, span_le]
  rintro _ ⟨_, ⟨r, rfl⟩, _, ⟨J, q, hJ, rfl⟩, rfl⟩
  obtain ⟨h1, h2⟩ := hF.tri_cfg hJ r
  show mulB {b, x, a} (tgen b x a r) (wedge J q) ∈ _
  rw [hF.mulB_tgen_wedge hJ r]
  exact wedge_mem_midSp h1 fun u hu ↦ by rw [h2 u hu]; exact mem_insert_self x S

/-- The boundary of the block `B_{bxa} ⊗ P_R` has no middle. -/
theorem TriFrame.mulB_bd_mem (χ : Fnl F α) {S : Finset α} {w T : Ch F α}
    (hw : w ∈ (tripSp b x a : Submodule F (Ch F α))) (hT : T ∈ (pathCx R : Submodule F (Ch F α))) :
    mulB {b, x, a} (bd χ w) T ∈ (midSp adj V S : Submodule F (Ch F α)) := by
  rw [pathCx_eq_cfgSp R hF.nodup, cfgSp] at hT
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r, rfl⟩ := hw
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨J, q, hJ, rfl⟩ := hT
      obtain ⟨h1, h2⟩ := hF.tri_cfg hJ r
      set Q := triPal b x a r q
      have hdisj := hF.disj hJ.sub
      rw [tgen_eq_wedge hF.nxb.symm hF.nab.symm hF.nxa r Q (hF.triPal_b r q) (hF.triPal_x r q)
        (hF.triPal_a r q), bd_wedge, map_sum, LinearMap.sum_apply]
      refine sum_mem fun t ht ↦ ?_
      rw [map_smul, LinearMap.smul_apply]
      refine smul_mem _ _ ?_
      have hoff : SuppOff {b, x, a} (wedge (F := F) J q) :=
        (wedge_isDsp J q).suppIn.suppOff hdisj
      rw [mulB_congr (erase_subset t _) (wedge_isDsp _ Q).suppIn hoff,
        wedge_congr (I := J) (q := Q) fun u hu ↦
          (hF.triPal_R r q (List.mem_toFinset.mp (hJ.sub hu))).symm,
        mulB_wedge (disjoint_of_subset_left (erase_subset t _) hdisj)]
      rw [wedge_congr (q := Q) fun u _ ↦ by split_ifs <;> rfl]
      have hsub : ({b, x, a} : Finset α).erase t ∪ J ⊆ {b, x, a} ∪ J :=
        union_subset_union (erase_subset t _) subset_rfl
      refine wedge_mem_midSp (h1.subset hsub) fun u hu ↦ ?_
      exfalso
      have hux := h2 u (hu.mono hsub)
      rw [hux] at hu
      have hsubV : ({b, x, a} : Finset α).erase t ∪ J ⊆ V := hsub.trans h1.sub
      obtain ⟨hx, ha, hb⟩ := (hF.isMid_x_iff hsubV).mp hu
      have htJ : t ∉ J := fun h ↦ disjoint_left.mp hdisj ht h
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with e | e | e <;> rw [e] at htJ
      · rcases mem_union.mp hb with h | h
        · rw [e] at h; exact notMem_erase _ _ h
        · exact htJ h
      · rcases mem_union.mp hx with h | h
        · rw [e] at h; exact notMem_erase _ _ h
        · exact htJ h
      · rcases mem_union.mp ha with h | h
        · rw [e] at h; exact notMem_erase _ _ h
        · exact htJ h
    | zero => rw [map_zero]; exact zero_mem _
    | add T T' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul s T _ h => rw [map_smul]; exact smul_mem _ s h
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add w w' _ _ h h' => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem h h'
  | smul s w _ h => rw [map_smul, map_smul, LinearMap.smul_apply]; exact smul_mem _ s h

/-- Adding the middle `x`. -/
theorem TriFrame.midSp_insert {S : Finset α} :
    (midSp adj V (insert x S) : Submodule F (Ch F α)) =
      midSp adj V S ⊔ map₂ (mulB {b, x, a}) (tripSp b x a) (pathCx R) := by
  apply le_antisymm
  · rw [midSp, span_le]
    rintro _ ⟨I, p, ⟨h1, h2⟩, rfl⟩
    by_cases hx : IsMid adj I x
    · obtain ⟨hxI, haI, hbI⟩ := (hF.isMid_x_iff h1.sub).mp hx
      have hcI : c ∉ I := fun hc ↦ hF.nxa (h1.mid _ _ hx
        ⟨haI, x, hxI, c, hc, hF.nxc, hF.adj_xa, hF.adj_ac⟩)
      have hdI : d ∉ I := fun hd ↦ hF.nxb (h1.mid _ _ hx
        ⟨hbI, x, hxI, d, hd, hF.nxd, hF.adj_xb, hF.adj_bd⟩)
      have hT : ({b, x, a} : Finset α) ⊆ I := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      set J := I \ {b, x, a} with hJdef
      have hJR : ∀ u ∈ J, u ∈ R := by
        intro u hu
        rw [mem_sdiff] at hu
        simp only [mem_insert, mem_singleton, not_or] at hu
        rcases (hF.memV u).mp (h1.sub hu.1) with e | e | e | e | e | e
        · exact absurd e hu.2.2.1
        · exact absurd e hu.2.2.2
        · exact absurd e hu.2.1
        · exact absurd (e ▸ hu.1) hcI
        · exact absurd (e ▸ hu.1) hdI
        · exact e
      have hJsub : J ⊆ I := sdiff_subset
      have hJ : CfgOK (adjL R) R.toFinset J p := by
        refine ⟨fun u hu ↦ List.mem_toFinset.mpr (hJR u hu), fun u hu v hv h ↦ ?_,
          fun u hu v hv w hw h1' h2' ↦ ?_⟩
        · exact h1.compl u (hJsub hu) v (hJsub hv)
            ((hF.adjR _ (hJR u hu) _ (hJR v hv)).mpr h)
        · by_contra huw
          have hvx := h1.mid _ _ ⟨hJsub hv, u, hJsub hu, w, hJsub hw, huw,
            (hF.adjR _ (hJR u hu) _ (hJR v hv)).mpr h1',
            (hF.adjR _ (hJR v hv) _ (hJR w hw)).mpr h2'⟩ hx
          exact hF.xR (hvx ▸ hJR v hv)
      have hpx : p x = (p b).compl := h1.compl b hbI x hxI hF.adj_bx
      have hpa : p a = p b := by
        rw [h1.compl x hxI a haI hF.adj_xa, hpx, Palette.compl_compl]
      have hI : I = {b, x, a} ∪ J := (union_sdiff_of_subset hT).symm
      have : wedge (F := F) I p = mulB {b, x, a} (tgen b x a (p b)) (wedge J p) := by
        rw [tgen_eq_wedge hF.nxb.symm hF.nab.symm hF.nxa (p b) p rfl hpx hpa,
          mulB_wedge (disjoint_sdiff), ← hI]
        exact wedge_congr fun u _ ↦ by split_ifs <;> rfl
      rw [SetLike.mem_coe, this]
      exact mem_sup_right (apply_mem_map₂ _ (subset_span ⟨p b, rfl⟩)
        (wedge_mem_pathCx R hF.nodup J p hJ))
    · refine mem_sup_left (wedge_mem_midSp h1 fun u hu ↦ ?_)
      rcases mem_insert.mp (h2 u hu) with rfl | h
      · exact absurd hu hx
      · exact h
  · exact sup_le (midSp_mono (subset_insert x S)) hF.map₂_le_midSp

/-- `secCut_{bxa}` vanishes on the faces without the middle `x`. -/
theorem TriFrame.secCut_midSp {S : Finset α} (hxS : x ∉ S) {T : Ch F α}
    (hT : T ∈ (midSp adj V S : Submodule F (Ch F α))) : secCut {b, x, a} {b, x, a} T = 0 := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨I, p, ⟨h1, h2⟩, rfl⟩ := hT
    rw [secCut_isDsp (wedge_isDsp I p), ite_eq_right]
    intro hI
    have hsub : ({b, x, a} : Finset α) ⊆ I := hI ▸ inter_subset_left
    exact hxS (h2 x ((hF.isMid_x_iff h1.sub).mpr ⟨hsub (by simp), hsub (by simp),
      hsub (by simp)⟩))
  | zero => rw [map_zero]
  | add T T' _ _ h h' => rw [map_add, h, h', add_zero]
  | smul s T _ h => rw [map_smul, h, smul_zero]

theorem TriFrame.wsum_eq (χ : Fnl F α) :
    ∑ i ∈ V, wt (χ i) = wt (χ x) + wt (χ a) + wt (χ b) + wt (χ c) + wt (χ d) + wsum χ R := by
  have hV : V = insert x (insert a (insert b (insert c (insert d R.toFinset)))) := by
    ext u; rw [hF.memV u]; simp
  rw [hV, sum_insert (by simp [hF.nxa, hF.nxb, hF.nxc, hF.nxd, hF.xR]),
    sum_insert (by simp [hF.nab, hF.nac, hF.nad, hF.aR]),
    sum_insert (by simp [hF.nbc, hF.nbd, hF.bR]), sum_insert (by simp [hF.ncd, hF.cR]),
    sum_insert (by simp [hF.dR]), ← wsum_eq_sum χ R hF.nodup]
  ring

variable [CharP F 2]

/-- The step of the filtration that adds the middle `x`. -/
theorem TriFrame.bound_step (χ : Fnl F α) {S : Finset α} (hxS : x ∉ S) :
    Bound χ (midSp adj V (insert x S)) (midSp adj V S) (∑ i ∈ V, wt (χ i) + 3) := by
  rw [hF.midSp_insert]
  have hcard : ({b, x, a} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hF.nxb.symm, hF.nab.symm]),
      card_pair hF.nxa]
  have hb := bound_blockSp (χ := χ) (B := {b, x, a}) (W := tripSp b x a) (W' := ⊥)
    (tripSp_le hF.nxb.symm hF.nab.symm hF.nxa) bot_le disjoint_bot_right (P := pathCx R) (P' := ⊥)
    (A := midSp adj V S) (pathCx_le_offSp fun u hu ↦ by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hF.bR
      · exact hF.xR
      · exact hF.aR) bot_le
    (pathCx_graded R hF.nodup) midSp_graded (midSp_subcx χ)
    (fun w hw T hT ↦ hF.mulB_bd_mem χ hw hT)
    (fun w _ T hT ↦ by rw [(mem_bot F).mp hT, map_zero]; exact zero_mem _)
    (fun T hT ↦ by
      rw [mem_comap, hF.secCut_midSp hxS hT]; exact zero_mem _)
    (prop_paths χ R hF.nodup).1
  rw [hcard] at hb
  refine hb.mono ?_
  rw [hF.wsum_eq χ]
  have := wt_le (χ x); have := wt_le (χ a); have := wt_le (χ b); have := wt_le (χ c)
  have := wt_le (χ d)
  omega

end Triple

/-- **Step 1 of Lemma 4.2**: `6 μ(X'/X) ≥ W̃_C + 3`. -/
theorem bound_cfg3_cfg [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {V : Finset α} {m : ℕ}
    (C : OddCyc adj V m) (hm : 2 ≤ m) :
    Bound χ (cfg3Sp adj V) (cfgSp adj V) (∑ i ∈ V, wt (χ i) + 3) := by
  have key : ∀ S : Finset α, S ⊆ V →
      Bound χ (midSp adj V S) (cfgSp adj V) (∑ i ∈ V, wt (χ i) + 3) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rw [midSp_empty]; exact bound_self χ _ _
    | insert x S hxS ih =>
      intro hsub
      have hS : S ⊆ V := (subset_insert x S).trans hsub
      obtain ⟨g, rfl⟩ := C.surj x (hsub (mem_insert_self x S))
      have hF := C.triFrame hm g
      rw [C.pt_zero] at hF
      refine Bound.trans (B := midSp adj V S) ?_ midSp_graded midSp_graded
        (midSp_mono (subset_insert _ S)) (ih hS) (hF.bound_step χ hxS)
      rw [← midSp_empty]; exact midSp_mono (empty_subset S)
  rw [← midSp_of_subset (S := V) subset_rfl]
  exact key V subset_rfl

end CompatibleDecompositions
end GraphPuzzles
