module

public import GraphPuzzles.CompatibleDecompositions.Configs

@[expose] public section

/-!
# The complex of a cycle and its decomposition at a position

A cycle `C` of length `n ≥ 4` is listed as `s, a, M, b` (with `M ≠ []`): its adjacency is that of
consecutive entries of `s :: a :: M ++ [b, s]`.  `cyc_decomp` is the decomposition used in the
proof of Proposition 3.4: the complex `X` of the cycle is the sum of the complex `P` of the path
`C - s`, the piece `N_s = D_s ⊗ P(M)` and the two dimer pieces `B_{sa} ⊗ P(M - first)` and
`B_{sb} ⊗ P(M - last)`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### More about consecutive positions -/

theorem adjL_append_of : ∀ {L : List α} (R : List α) {u v : α}, adjL L u v → adjL (L ++ R) u v
  | [], _, _, _, h => absurd h (adjL_nil _ _)
  | [_], _, _, _, h => absurd h (adjL_single _ _ _)
  | _ :: _ :: _, R, _, _, h => by
    rcases adjL_cons_cons.mp h with h | h
    · exact adjL_cons_cons.mpr (Or.inl h)
    · exact adjL_cons_cons.mpr (Or.inr (adjL_append_of R h))

theorem adjL_of_append_single : ∀ {L : List α} {z u v : α}, adjL (L ++ [z]) u v → u ≠ z →
    v ≠ z → adjL L u v
  | [], _, _, _, h, _, _ => absurd h (adjL_single _ _ _)
  | [_], _, _, _, h, hu, hv => by
    rcases adjL_cons_cons.mp h with (⟨_, h2⟩ | ⟨h1, _⟩) | h
    · exact absurd h2 hv
    · exact absurd h1 hu
    · exact absurd h (adjL_single _ _ _)
  | _ :: _ :: _, _, _, _, h, hu, hv => by
    rcases adjL_cons_cons.mp h with h | h
    · exact adjL_cons_cons.mpr (Or.inl h)
    · exact adjL_cons_cons.mpr (Or.inr (adjL_of_append_single h hu hv))

theorem adjL_infix : ∀ (L : List α) {x y : α} (R : List α), adjL (L ++ x :: y :: R) x y
  | [], _, _, _ => adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  | _ :: L, _, _, R => adjL_cons_of (adjL_infix L R)

theorem adjL_append_pair_last : ∀ (L : List α) {y z v : α}, adjL (L ++ [y, z]) z v → z ∉ L →
    z ≠ y → v = y
  | [], _, _, _, h, _, hzy => by
    rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨_, h2⟩) | h
    · exact absurd h1 hzy
    · exact h2
    · exact absurd h (adjL_single _ _ _)
  | [x], _, _, _, h, hzL, hzy => by
    rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨h1, _⟩) | h
    · exact absurd (by rw [h1]; exact List.mem_singleton_self x) hzL
    · exact absurd h1 hzy
    · exact adjL_append_pair_last [] h (List.not_mem_nil) hzy
  | x :: w :: L, _, _, _, h, hzL, hzy => by
    rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨h1, _⟩) | h
    · exact absurd (by rw [h1]; exact List.mem_cons_self) hzL
    · exact absurd (by rw [h1]; simp) hzL
    · exact adjL_append_pair_last (w :: L) h (fun e ↦ hzL (List.mem_cons_of_mem _ e)) hzy

theorem adjL_mid : ∀ (L : List α) {y c z v : α}, adjL (L ++ [y, c, z]) c v → c ∉ L → c ≠ y →
    c ≠ z → v = y ∨ v = z
  | [], _, _, _, _, h, _, hcy, hcz => by
    rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨_, h2⟩) | h
    · exact absurd h1 hcy
    · exact Or.inl h2
    rcases adjL_cons_cons.mp h with (⟨_, h2⟩ | ⟨h1, _⟩) | h
    · exact Or.inr h2
    · exact absurd h1 hcz
    · exact absurd h (adjL_single _ _ _)
  | [x], _, _, _, _, h, hcL, hcy, hcz => by
    rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨h1, _⟩) | h
    · exact absurd (by rw [h1]; exact List.mem_singleton_self x) hcL
    · exact absurd h1 hcy
    · exact adjL_mid [] h (List.not_mem_nil) hcy hcz
  | x :: w :: L, _, _, _, _, h, hcL, hcy, hcz => by
    rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨h1, _⟩) | h
    · exact absurd (by rw [h1]; exact List.mem_cons_self) hcL
    · exact absurd (by rw [h1]; simp) hcL
    · exact adjL_mid (w :: L) h (fun e ↦ hcL (List.mem_cons_of_mem _ e)) hcy hcz

/-! ### Cycles -/

/-- `V` with the adjacency `adj` is a cycle of length at least four: every position `s` starts
a listing `s, a, M, b` of `V` around the cycle. -/
def IsCyc (adj : α → α → Prop) (V : Finset α) : Prop :=
  ∀ s ∈ V, ∃ a b : α, ∃ M : List α, M ≠ [] ∧ (s :: a :: (M ++ [b])).Nodup ∧
    (s :: a :: (M ++ [b])).toFinset = V ∧
    ∀ u ∈ V, ∀ v ∈ V, (adj u v ↔ adjL (s :: a :: (M ++ [b, s])) u v)

section Listing

variable {s a b : α} {M : List α}

theorem cyc_facts (h : (s :: a :: (M ++ [b])).Nodup) :
    s ≠ a ∧ s ≠ b ∧ a ≠ b ∧ s ∉ M ∧ a ∉ M ∧ b ∉ M ∧ M.Nodup ∧ (a :: (M ++ [b])).Nodup := by
  have h1 := List.nodup_cons.mp h
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_append.mp h2.2
  refine ⟨fun e ↦ h1.1 (by simp [e]), fun e ↦ h1.1 (by simp [e]), fun e ↦ h2.1 (by simp [e]),
    fun e ↦ h1.1 (by simp [e]), fun e ↦ h2.1 (by simp [e]), fun e ↦ ?_, h3.1, h1.2⟩
  exact h3.2.2 b e b (List.mem_singleton_self b) rfl

theorem cyc_eq_dropLast (hM : M ≠ []) :
    s :: a :: (M ++ [b, s]) = (s :: a :: M.dropLast) ++ [M.getLast hM, b, s] := by
  conv_lhs => rw [← List.dropLast_concat_getLast hM]
  simp

theorem mem_dropLast_of (hM : M ≠ []) {u : α} (hu : u ∈ M) (hne : u ≠ M.getLast hM) :
    u ∈ M.dropLast := by
  rw [← List.dropLast_concat_getLast hM] at hu
  rcases List.mem_append.mp hu with h | h
  · exact h
  · exact absurd (List.mem_singleton.mp h) hne

theorem getLast_notMem_dropLast (hM : M ≠ []) (hnd : M.Nodup) : M.getLast hM ∉ M.dropLast := by
  intro h
  have := List.dropLast_concat_getLast hM ▸ hnd
  exact (List.nodup_append.mp this).2.2 _ h _ (List.mem_singleton_self _) rfl

variable (hnd : (s :: a :: (M ++ [b])).Nodup) (hM : M ≠ [])
include hnd

theorem cyc_adj_s_a : adjL (s :: a :: (M ++ [b, s])) s a :=
  adjL_cons_cons.mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))

theorem cyc_adj_s_b : adjL (s :: a :: (M ++ [b, s])) s b :=
  adjL_symm (adjL_infix (s :: a :: M) [])

include hM in
theorem cyc_adj_a_head : adjL (s :: a :: (M ++ [b, s])) a (M.head hM) := by
  obtain ⟨m, M1, rfl⟩ := List.exists_cons_of_ne_nil hM
  exact adjL_infix [s] _

include hM in
theorem cyc_adj_b_last : adjL (s :: a :: (M ++ [b, s])) b (M.getLast hM) := by
  rw [cyc_eq_dropLast hM]
  exact adjL_symm (adjL_infix (s :: a :: M.dropLast) [s])

theorem cyc_nbr_s {v : α} (h : adjL (s :: a :: (M ++ [b, s])) s v) : v = a ∨ v = b := by
  obtain ⟨hsa, hsb, -, hsM, -, -, -, -⟩ := cyc_facts hnd
  rcases adjL_cons_cons.mp h with (⟨_, h2⟩ | ⟨h1, _⟩) | h
  · exact Or.inl h2
  · exact absurd h1 hsa
  · right
    exact adjL_append_pair_last (a :: M) h (by simp [hsa, hsM]) hsb

include hM in
theorem cyc_nbr_a {v : α} (h : adjL (s :: a :: (M ++ [b, s])) a v) : v = s ∨ v = M.head hM := by
  obtain ⟨hsa, hsb, hab, hsM, haM, hbM, -, -⟩ := cyc_facts hnd
  obtain ⟨m, M1, rfl⟩ := List.exists_cons_of_ne_nil hM
  rcases adjL_cons_cons.mp h with (⟨h1, _⟩ | ⟨_, h2⟩) | h
  · exact absurd h1.symm hsa
  · exact Or.inl h2
  rcases adjL_cons_cons.mp h with (⟨_, h2⟩ | ⟨h1, _⟩) | h
  · exact Or.inr h2
  · exact absurd (by rw [h1]; exact List.mem_cons_self) haM
  · have h' := (adjL_mem h).1
    simp only [List.append_eq, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at h' haM
    rcases h' with h' | h' | h' | h'
    · exact absurd (Or.inl h') haM
    · exact absurd (Or.inr h') haM
    · exact absurd h' hab
    · exact absurd h'.symm hsa

include hM in
theorem cyc_nbr_b {v : α} (h : adjL (s :: a :: (M ++ [b, s])) b v) :
    v = s ∨ v = M.getLast hM := by
  obtain ⟨hsa, hsb, hab, hsM, haM, hbM, -, -⟩ := cyc_facts hnd
  rw [cyc_eq_dropLast hM] at h
  have hbL : b ∉ s :: a :: M.dropLast := by
    simp only [List.mem_cons, not_or]
    exact ⟨hsb.symm, hab.symm, fun e ↦ hbM ((List.dropLast_sublist M).subset e)⟩
  rcases adjL_mid _ h hbL (fun e ↦ hbM (e ▸ List.getLast_mem hM)) hsb.symm with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- (C1) On `C - s` the cycle adjacency is that of the path `a, M, b`. -/
theorem cyc_adj_erase {u v : α} (hu : u ≠ s) (hv : v ≠ s) :
    adjL (s :: a :: (M ++ [b, s])) u v ↔ adjL (a :: (M ++ [b])) u v := by
  have he : s :: a :: (M ++ [b, s]) = s :: ((a :: (M ++ [b])) ++ [s]) := by simp
  rw [he]
  constructor
  · intro h; exact adjL_of_append_single (adjL_of_cons h hu hv) hu hv
  · intro h; exact adjL_cons_of (adjL_append_of _ h)

/-- (C2) On `M` the path adjacency of `a, M, b` is that of `M`. -/
theorem cyc_adj_mid {u v : α} (hu : u ∈ M) (hv : v ∈ M) :
    adjL (a :: (M ++ [b])) u v ↔ adjL M u v := by
  obtain ⟨-, -, -, -, haM, hbM, -, -⟩ := cyc_facts hnd
  have hua : u ≠ a := fun e ↦ haM (e ▸ hu)
  have hva : v ≠ a := fun e ↦ haM (e ▸ hv)
  have hub : u ≠ b := fun e ↦ hbM (e ▸ hu)
  have hvb : v ≠ b := fun e ↦ hbM (e ▸ hv)
  constructor
  · intro h; exact adjL_of_append_single (adjL_of_cons h hua hva) hub hvb
  · intro h; exact adjL_cons_of (adjL_append_of _ h)

omit hnd in
theorem adj_tail_iff (hnd : M.Nodup) {u v : α} (hu : u ∈ M.tail) (hv : v ∈ M.tail) :
    adjL M u v ↔ adjL M.tail u v := by
  cases M with
  | nil => exact absurd hu List.not_mem_nil
  | cons m M1 =>
    simp only [List.tail_cons] at hu hv ⊢
    have hm := (List.nodup_cons.mp hnd).1
    constructor
    · intro h; exact adjL_of_cons h (fun e ↦ hm (e ▸ hu)) (fun e ↦ hm (e ▸ hv))
    · exact adjL_cons_of

omit hnd in
theorem adj_dropLast_iff (hM : M ≠ []) (hnd : M.Nodup) {u v : α} (hu : u ∈ M.dropLast)
    (hv : v ∈ M.dropLast) : adjL M u v ↔ adjL M.dropLast u v := by
  have hl := getLast_notMem_dropLast hM hnd
  have hul : u ≠ M.getLast hM := fun e ↦ hl (e ▸ hu)
  have hvl : v ≠ M.getLast hM := fun e ↦ hl (e ▸ hv)
  conv_lhs => rw [← List.dropLast_concat_getLast hM]
  constructor
  · intro h; exact adjL_of_append_single h hul hvl
  · exact adjL_append_of _

theorem cyc_irrefl {u : α} (hu : u ∈ (s :: a :: (M ++ [b])).toFinset) :
    ¬ adjL (s :: a :: (M ++ [b, s])) u u := by
  obtain ⟨hsa, hsb, -, -, -, -, -, hK⟩ := cyc_facts hnd
  intro h
  by_cases hus : u = s
  · subst hus
    rcases cyc_nbr_s hnd h with e | e
    · exact hsa e
    · exact hsb e
  · exact adjL_irrefl hK u ((cyc_adj_erase hnd hus hus).mp h)

end Listing

/-! ### The decomposition at a position -/

theorem cyc_decomp {s a b : α} {M : List α} (hnd : (s :: a :: (M ++ [b])).Nodup) (hM : M ≠ []) :
    (cfgSp (adjL (s :: a :: (M ++ [b, s]))) (s :: a :: (M ++ [b])).toFinset :
        Submodule F (Ch F α)) =
      pathCx (a :: (M ++ [b])) ⊔ map₂ (mulB {s}) (dsp {s}) (pathCx M) ⊔
        map₂ (mulB {s, a}) (dimerSp s a) (pathCx M.tail) ⊔
        map₂ (mulB {s, b}) (dimerSp s b) (pathCx M.dropLast) := by
  obtain ⟨hsa, hsb, hab, hsM, haM, hbM, hMnd, hK⟩ := cyc_facts hnd
  set cl := s :: a :: (M ++ [b, s]) with hcl
  set V := (s :: a :: (M ++ [b])).toFinset with hV
  have hsymm : ∀ u v, adjL cl u v → adjL cl v u := adjL_symm' cl
  have hMt : M.tail.Nodup := (List.tail_sublist M).nodup hMnd
  have hMd : M.dropLast.Nodup := (List.dropLast_sublist M).nodup hMnd
  have mem_tail : ∀ {u}, u ∈ M.tail → u ∈ M := fun h ↦ List.mem_of_mem_tail h
  have mem_drop : ∀ {u}, u ∈ M.dropLast → u ∈ M := fun h ↦ (List.dropLast_sublist M).subset h
  have ne_s : ∀ {u}, u ∈ M → u ≠ s := fun h e ↦ hsM (e ▸ h)
  have ne_sK : ∀ {u}, u ∈ (a :: (M ++ [b])) → u ≠ s := by
    intro u hu e; subst e; simp [hsa, hsb, hsM] at hu
  have hP : (pathCx (a :: (M ++ [b])) : Submodule F (Ch F α)) =
      cfgSp (adjL cl) (a :: (M ++ [b])).toFinset := by
    rw [pathCx_eq_cfgSp _ hK]
    refine cfgSp_congr fun u hu v hv ↦ ?_
    rw [List.mem_toFinset] at hu hv
    exact (cyc_adj_erase hnd (ne_sK hu) (ne_sK hv)).symm
  have hN : (pathCx M : Submodule F (Ch F α)) = cfgSp (adjL cl) M.toFinset := by
    rw [pathCx_eq_cfgSp _ hMnd]
    refine cfgSp_congr fun u hu v hv ↦ ?_
    rw [List.mem_toFinset] at hu hv
    rw [cyc_adj_erase hnd (ne_s hu) (ne_s hv), cyc_adj_mid hnd hu hv]
  have hD1 : (pathCx M.tail : Submodule F (Ch F α)) = cfgSp (adjL cl) M.tail.toFinset := by
    rw [pathCx_eq_cfgSp _ hMt]
    refine cfgSp_congr fun u hu v hv ↦ ?_
    rw [List.mem_toFinset] at hu hv
    rw [cyc_adj_erase hnd (ne_s (mem_tail hu)) (ne_s (mem_tail hv)),
      cyc_adj_mid hnd (mem_tail hu) (mem_tail hv), adj_tail_iff hMnd hu hv]
  have hD2 : (pathCx M.dropLast : Submodule F (Ch F α)) =
      cfgSp (adjL cl) M.dropLast.toFinset := by
    rw [pathCx_eq_cfgSp _ hMd]
    refine cfgSp_congr fun u hu v hv ↦ ?_
    rw [List.mem_toFinset] at hu hv
    rw [cyc_adj_erase hnd (ne_s (mem_drop hu)) (ne_s (mem_drop hv)),
      cyc_adj_mid hnd (mem_drop hu) (mem_drop hv), adj_dropLast_iff hM hMnd hu hv]
  rw [hP, hN, hD1, hD2]
  have hirr : ∀ {u}, u ∈ V → ¬ adjL cl u u := fun hu ↦ cyc_irrefl hnd hu
  have hsV : s ∈ V := by simp [hV]
  have haV : a ∈ V := by simp [hV]
  have hbV : b ∈ V := by simp [hV]
  have hMV : M.toFinset ⊆ V := fun u hu ↦ by
    rw [List.mem_toFinset] at hu; simp [hV, hu]
  have hhead : M.head hM ∈ M := List.head_mem hM
  have hlast : M.getLast hM ∈ M := List.getLast_mem hM
  have hhead_t : M.head hM ∉ M.tail := by
    obtain ⟨m, M1, rfl⟩ := List.exists_cons_of_ne_nil hM
    exact (List.nodup_cons.mp hMnd).1
  have hlast_d : M.getLast hM ∉ M.dropLast := getLast_notMem_dropLast hM hMnd
  apply le_antisymm
  · rw [cfgSp, span_le]
    rintro _ ⟨I, p, hI, rfl⟩
    have hsub : ∀ {u}, u ∈ I → u = s ∨ u = a ∨ u ∈ M ∨ u = b := by
      intro u hu
      have := hI.sub hu
      simp only [hV, List.mem_toFinset, List.mem_cons, List.mem_append] at this
      tauto
    by_cases hs : s ∈ I
    · by_cases ha : a ∈ I
      · -- the dimer `{s, a}`
        have hb : b ∉ I := fun hb ↦ hab
          (hI.run2 a ha s hs b hb (hsymm _ _ (cyc_adj_s_a hnd)) (cyc_adj_s_b hnd))
        have hm : M.head hM ∉ I := fun hm ↦ hsM (by
          rw [hI.run2 s hs a ha _ hm (cyc_adj_s_a hnd) (cyc_adj_a_head hnd hM)]; exact hhead)
        have hrest : (I.erase s).erase a ⊆ M.tail.toFinset := by
          intro u hu
          simp only [mem_erase] at hu
          obtain ⟨hua, hus, huI⟩ := hu
          rcases hsub huI with h | h | h | h
          · exact absurd h hus
          · exact absurd h hua
          · rw [List.mem_toFinset]
            obtain ⟨m, M1, hM1⟩ := List.exists_cons_of_ne_nil hM
            have hmh : M.head hM = m := by simp [hM1]
            rw [hM1] at h ⊢
            rcases List.mem_cons.mp h with h | h
            · exact absurd (by rw [hmh, ← h]; exact huI) hm
            · exact h
          · exact absurd (h ▸ huI) hb
        have hw := wedge_split_pair (F := F) hs ha p
        rw [← dgen_eq_wedge hsa (p s) p rfl (hI.compl s hs a ha (cyc_adj_s_a hnd))] at hw
        rw [hw]
        refine mem_sup_left (mem_sup_right (apply_mem_map₂ _ (subset_span ⟨p s, rfl⟩) ?_))
        exact wedge_mem_cfgSp ((hI.subset (fun u hu ↦ by
          simp only [mem_erase] at hu; exact hu.2.2)).mono hrest fun _ _ _ _ h ↦ h)
      · by_cases hb : b ∈ I
        · -- the dimer `{s, b}`
          have hm : M.getLast hM ∉ I := fun hm ↦ hsM (by
            rw [hI.run2 s hs b hb _ hm (cyc_adj_s_b hnd) (cyc_adj_b_last hnd hM)]; exact hlast)
          have hrest : (I.erase s).erase b ⊆ M.dropLast.toFinset := by
            intro u hu
            simp only [mem_erase] at hu
            obtain ⟨hub, hus, huI⟩ := hu
            rcases hsub huI with h | h | h | h
            · exact absurd h hus
            · exact absurd (h ▸ huI) ha
            · exact List.mem_toFinset.mpr (mem_dropLast_of hM h fun e ↦ hm (e ▸ huI))
            · exact absurd h hub
          have hw := wedge_split_pair (F := F) hs hb p
          rw [← dgen_eq_wedge hsb (p s) p rfl (hI.compl s hs b hb (cyc_adj_s_b hnd))] at hw
          rw [hw]
          refine mem_sup_right (apply_mem_map₂ _ (subset_span ⟨p s, rfl⟩) ?_)
          exact wedge_mem_cfgSp ((hI.subset (fun u hu ↦ by
            simp only [mem_erase] at hu; exact hu.2.2)).mono hrest fun _ _ _ _ h ↦ h)
        · -- `s` is a singleton
          have hrest : I.erase s ⊆ M.toFinset := by
            intro u hu
            simp only [mem_erase] at hu
            rcases hsub hu.2 with h | h | h | h
            · exact absurd h hu.1
            · exact absurd (h ▸ hu.2) ha
            · exact List.mem_toFinset.mpr h
            · exact absurd (h ▸ hu.2) hb
          rw [wedge_split_single hs]
          refine mem_sup_left (mem_sup_left (mem_sup_right
            (apply_mem_map₂ _ (wedge_isDsp {s} p) ?_)))
          exact wedge_mem_cfgSp ((hI.subset (erase_subset s I)).mono hrest fun _ _ _ _ h ↦ h)
    · -- `s` is not selected
      have hrest : I ⊆ (a :: (M ++ [b])).toFinset := by
        intro u hu
        rcases hsub hu with h | h | h | h
        · exact absurd (h ▸ hu) hs
        · simp [h]
        · simp [h]
        · simp [h]
      exact mem_sup_left (mem_sup_left (mem_sup_left
        (wedge_mem_cfgSp (hI.mono hrest fun _ _ _ _ h ↦ h))))
  · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact cfgSp_mono fun u hu ↦ by
        rw [List.mem_toFinset] at hu; simp only [hV, List.mem_toFinset]; exact List.mem_cons_of_mem _ hu
    · refine map₂_single_le_cfgSp hsymm hsV (hirr hsV) hMV (by simpa using hsM) fun v hv hsv ↦ ?_
      rw [List.mem_toFinset] at hv
      rcases cyc_nbr_s hnd hsv with rfl | rfl
      · exact haM hv
      · exact hbM hv
    · refine map₂_dimer_le_cfgSp hsymm hsa hsV haV (hirr hsV) (hirr haV)
        (fun u hu ↦ hMV (List.mem_toFinset.mpr (mem_tail (List.mem_toFinset.mp hu))))
        (fun h ↦ hsM (mem_tail (List.mem_toFinset.mp h)))
        (fun h ↦ haM (mem_tail (List.mem_toFinset.mp h))) fun v hv ↦ ⟨fun hsv ↦ ?_, fun hav ↦ ?_⟩
      · rw [List.mem_toFinset] at hv
        rcases cyc_nbr_s hnd hsv with rfl | rfl
        · exact haM (mem_tail hv)
        · exact hbM (mem_tail hv)
      · rw [List.mem_toFinset] at hv
        rcases cyc_nbr_a hnd hM hav with rfl | rfl
        · exact hsM (mem_tail hv)
        · exact hhead_t hv
    · refine map₂_dimer_le_cfgSp hsymm hsb hsV hbV (hirr hsV) (hirr hbV)
        (fun u hu ↦ hMV (List.mem_toFinset.mpr (mem_drop (List.mem_toFinset.mp hu))))
        (fun h ↦ hsM (mem_drop (List.mem_toFinset.mp h)))
        (fun h ↦ hbM (mem_drop (List.mem_toFinset.mp h))) fun v hv ↦ ⟨fun hsv ↦ ?_, fun hbv ↦ ?_⟩
      · rw [List.mem_toFinset] at hv
        rcases cyc_nbr_s hnd hsv with rfl | rfl
        · exact haM (mem_drop hv)
        · exact hbM (mem_drop hv)
      · rw [List.mem_toFinset] at hv
        rcases cyc_nbr_b hnd hM hbv with rfl | rfl
        · exact hsM (mem_drop hv)
        · exact hlast_d hv

end CompatibleDecompositions
end GraphPuzzles
