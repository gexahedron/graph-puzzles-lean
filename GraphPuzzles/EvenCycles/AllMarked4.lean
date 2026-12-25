module

public import GraphPuzzles.EvenCycles.AllMarked3

@[expose] public section

/-!
# Lemma 4.1 (`lem:all-marked`)

Let `K` be a connected bridgeless cubic graph in which every edge is marked, and let `H` be a
signed marked line graph over `K` of parity `0`. By the cycle double cover theorem
(`LoopMultigraph.exists_ordinaryCycleDoubleCover`), `K` has a cycle double cover `L`. Every pair
of edges at a vertex lies in exactly one entry of `L`, so the lifted cycles (one for each entry)
partition `E(H)`. The two entries through an edge `e` take complementary paths through the mark
of `e` (roles `0` and `1`); exchanging the two edges of one digon of the mark (`β e = 1`)
changes the parities of both. The graph `Γ` on the entries of `L`, with one edge for each edge
of `K`, is connected, and a set `J` of edges of `Γ` with boundary equal to the set of odd lifted
cycles exists (the T-join lemma `LoopMultigraph.exists_boundary_eq`); exchanging along `J`
makes every lifted cycle even.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

/-- The parity as an additive map. -/
def sgnHom (α : Type*) : SGraph α →+ F₂ where
  toFun := sgn
  map_zero' := sgn_zero
  map_add' := sgn_add

theorem sgn_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → SGraph α) :
    sgn (∑ i ∈ s, f i) = ∑ i ∈ s, sgn (f i) :=
  map_sum (sgnHom α) f s

theorem card_filter_get {α : Type*} (p : α → Prop) [DecidablePred p] :
    ∀ L : List α, (Finset.univ.filter fun j : Fin L.length ↦ p (L.get j)).card =
      (L.filter fun a ↦ decide (p a)).length
  | [] => rfl
  | a :: L => by
    have ih := card_filter_get p L
    rw [Finset.card_filter] at ih ⊢
    show (∑ i : Fin (L.length + 1), if p ((a :: L).get i) then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ, Fin.val_zero,
      List.getElem_cons_zero] at ih ⊢
    simp only [List.filter_cons]
    by_cases h : p a <;> simp [h, Nat.add_comm] <;> simpa using ih

theorem fin3_two_two : ∀ D D' : Finset (Fin 3), D.card = 2 → D'.card = 2 → ∃ k, k ∈ D ∧ k ∈ D' := by
  decide

theorem fin3_two_succ : ∀ D : Finset (Fin 3), D.card = 2 → ∀ k : Fin 3, k + 1 ∈ D ∨ k + 2 ∈ D := by
  decide

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

open Frame

section Cover

variable (L : List F.toLMG.OrdinaryCircuit)

/-- The entries of the list containing the edge `e`. -/
noncomputable def idx (e : F.EK) : Finset (Fin L.length) := by
  classical
  exact Finset.univ.filter fun j ↦ e ∈ (L.get j).edges

theorem mem_idx {e : F.EK} {j : Fin L.length} : j ∈ idx L e ↔ e ∈ (L.get j).edges := by
  classical
  simp [idx]

/-- The entries through the vertex `w`. -/
noncomputable def idxV (w : F.VK) : Finset (Fin L.length) := by
  classical
  exact Finset.univ.filter fun j ↦ w ∈ F.toLMG.edgeSupport (L.get j).edges

theorem mem_idxV {w : F.VK} {j : Fin L.length} :
    j ∈ idxV L w ↔ w ∈ F.toLMG.edgeSupport (L.get j).edges := by
  classical
  simp [idxV]

variable {L} (hL : ∀ e : F.EK, (idx L e).card = 2)
include hL

theorem idx_nonempty (e : F.EK) : (idx L e).Nonempty :=
  Finset.card_pos.mp (by rw [hL e]; norm_num)

/-- The first entry through `e`. -/
noncomputable def jA (e : F.EK) : Fin L.length := (idx L e).min' (idx_nonempty hL e)

/-- The second entry through `e`. -/
noncomputable def jB (e : F.EK) : Fin L.length := (idx L e).max' (idx_nonempty hL e)

theorem jA_ne_jB (e : F.EK) : jA hL e ≠ jB hL e :=
  ne_of_lt (Finset.min'_lt_max'_of_card _ (by rw [hL e]; norm_num))

theorem idx_eq (e : F.EK) : idx L e = {jA hL e, jB hL e} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hL e, Finset.card_pair (jA_ne_jB hL e)])
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Finset.min'_mem _ _
  · exact Finset.max'_mem _ _

theorem mem_idx_iff {e : F.EK} {j : Fin L.length} : j ∈ idx L e ↔ j = jA hL e ∨ j = jB hL e := by
  rw [idx_eq hL e]; simp

theorem idx_eq_pair {e : F.EK} {j j' : Fin L.length} (hjj : j ≠ j') (hj : j ∈ idx L e)
    (hj' : j' ∈ idx L e) : idx L e = {j, j'} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hL e, Finset.card_pair hjj])
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

/-- The role of the entry `j` at the edge `e`. -/
noncomputable def role (j : Fin L.length) (e : F.EK) : F₂ := by
  classical
  exact if j = jA hL e then 0 else 1

variable (hcub : F.Cubic)

include hcub in
theorem card_idxV (w : F.VK) : (idxV L w).card = 3 := by
  classical
  have h1 : ∑ j : Fin L.length, (dartsIn (L.get j).edges w.1 w.2).card = 6 := by
    have hd : ∀ j, (dartsIn (L.get j).edges w.1 w.2).card = ∑ k : Fin 3,
        if (edgeOf (w.1, k) w.2).1 ∈ (L.get j).edges then 1 else 0 := by
      intro j; unfold dartsIn; rw [Finset.card_filter]
    simp only [hd]
    rw [Finset.sum_comm]
    have h2 : ∀ k : Fin 3, (∑ j : Fin L.length,
        if (edgeOf (w.1, k) w.2).1 ∈ (L.get j).edges then 1 else 0) = 2 := by
      intro k
      have h := hL (edgeOf (w.1, k) w.2).1
      rw [← Finset.card_filter]
      convert h using 2
      ext j; simp [mem_idx]
    rw [Finset.sum_congr rfl (fun k _ ↦ h2 k)]
    rfl
  have h2 : ∀ j : Fin L.length, (dartsIn (L.get j).edges w.1 w.2).card =
      if j ∈ idxV L w then 2 else 0 := by
    intro j
    split_ifs with h
    · exact card_dartsIn_supp hcub _ ((mem_idxV L).mp h)
    · rw [dartsIn_eq_empty _ (fun h' ↦ h ((mem_idxV L).mpr h'))]; rfl
  simp only [h2] at h1
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at h1
  have : (Finset.univ.filter fun j ↦ j ∈ idxV L w) = idxV L w := by ext; simp
  rw [this] at h1
  omega

include hcub hL in
theorem kC_injOn (w : F.VK) {j j' : Fin L.length} (hj : j ∈ idxV L w) (hj' : j' ∈ idxV L w)
    (h : kC (L.get j).edges w = kC (L.get j').edges w) : j = j' := by
  by_contra hjj
  set k := kC (L.get j).edges w
  have hc : (dartsIn (L.get j).edges w.1 w.2).card = 2 :=
    card_dartsIn_supp hcub _ ((mem_idxV L).mp hj)
  have hc' : (dartsIn (L.get j').edges w.1 w.2).card = 2 :=
    card_dartsIn_supp hcub _ ((mem_idxV L).mp hj')
  have hk := fin3_ne k
  have mem_j : ∀ i : Fin 3, i ≠ k → (edgeOf (w.1, i) w.2).1 ∈ (L.get j).edges := fun i hi ↦
    mem_dartsIn.mp (mem_dartsIn_of_ne_kC hc hi)
  have mem_j' : ∀ i : Fin 3, i ≠ k → (edgeOf (w.1, i) w.2).1 ∈ (L.get j').edges := fun i hi ↦
    mem_dartsIn.mp (mem_dartsIn_of_ne_kC hc' (h ▸ hi))
  have hidx : ∀ i : Fin 3, i ≠ k → idx L (edgeOf (w.1, i) w.2).1 = {j, j'} := fun i hi ↦
    idx_eq_pair hL hjj ((mem_idx L).mpr (mem_j i hi)) ((mem_idx L).mpr (mem_j' i hi))
  obtain ⟨j'', hj''⟩ := idx_nonempty hL (edgeOf (w.1, k) w.2).1
  have he0 := (mem_idx L).mp hj''
  have hw'' : w ∈ F.toLMG.edgeSupport (L.get j'').edges := by
    rw [LoopMultigraph.mem_edgeSupport_iff]
    exact ⟨_, he0, _, endAt_edgeOf (w.1, k) w.2⟩
  have hc'' := card_dartsIn_supp hcub _ hw''
  have hin : j'' ∈ ({j, j'} : Finset _) := by
    rcases fin3_two_succ _ hc'' k with h1 | h1
    · rw [← hidx (k + 1) hk.1]; exact (mem_idx L).mpr (mem_dartsIn.mp h1)
    · rw [← hidx (k + 2) hk.2.1]; exact (mem_idx L).mpr (mem_dartsIn.mp h1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hin
  rcases hin with rfl | rfl
  · exact kC_not_mem hc (mem_dartsIn.mpr he0)
  · exact kC_not_mem hc' (mem_dartsIn.mpr (h ▸ he0))

include hcub hL in
theorem tri_cover (w : F.VK) :
    ∑ j ∈ idxV L w, (P.triE w.1 (kC (L.get j).edges w) ::ₘ 0 : SGraph N) = tri P w.1 := by
  rw [← Finset.sum_image (f := fun k ↦ (P.triE w.1 k ::ₘ 0 : SGraph N))
    (fun j hj j' hj' h ↦ kC_injOn hL hcub w hj hj' h)]
  have : (idxV L w).image (fun j ↦ kC (L.get j).edges w) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun j hj j' hj' h ↦ kC_injOn hL hcub w hj hj' h),
      card_idxV hL hcub]
    rfl
  rw [this, Fin.sum_univ_three, tri_eq_triE]
  simp only [Multiset.cons_add, Multiset.zero_add]

end Cover

end Pres

end GraphPuzzles.EvenCycles
