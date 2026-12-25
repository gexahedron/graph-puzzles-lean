module

public import GraphPuzzles.PrimitiveSnark.CompletionGlueDefs
public import GraphPuzzles.PrimitiveSnark.CompletionHp

@[expose] public section

/-!
# Properties of `J⁺` and `M'` (proof of Proposition 3.2, last part)

* `J⁺` is not colourable: a colouring restricts to a colouring of `F` in which the two edges at
  `q` (both attached at `z`) have different colours, against Lemma 3.1.
* `J⁺` is simple: a digon of `J − g₁ − g₂` would be a digon of `J` without `z`; the edges of `F`
  form no digon with each other (`P` is simple) or with the other edges (each has an end in `F`).
* `J⁺` is `2`-edge-connected: a cut either splits `P − p`, which is `2`-edge-connected, or
  leaves `P − p` on one side, and then it comes from a cut of the bridgeless graph `J`.
* `M'` is a colourable `k`-pole on `8` or `9` vertices.
* The free ends of `G[X]` and of `M'` match vertex by vertex (`σ`), and the junction
  `attachPole (G.pole X) M' σ` is `J⁺`.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

set_option maxRecDepth 10000

namespace GlueData

variable {D : GlueData}

/-- `a` is the copy in `J⁺` of the edge `b` of `J − g₁ − g₂`. -/
def JT (D : GlueData) (a b : ℕ) : Prop :=
  (b ∈ D.EH ∧ a = tagL b) ∨ (b ∈ D.qEs ∧ a = tagR (b + 17))

theorem Jp_edge_cases {a : ℕ} (ha : a ∈ D.Jp.Es) : (∃ b, JT D a b) ∨ ∃ m ∈ pEs, a = tagR m := by
  rw [Jp_Es, mem_union] at ha
  rcases ha with ha | ha
  · obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact Or.inl ⟨e, Or.inl ⟨he, rfl⟩⟩
  · obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
    rcases mem_mEs.mp hm with hm | ⟨b, hb, rfl⟩
    · exact Or.inr ⟨m, hm, rfl⟩
    · exact Or.inl ⟨b, Or.inr ⟨hb, rfl⟩⟩

theorem JT.inj {a a' b : ℕ} (h₁ : JT D a b) (h₂ : JT D a' b) : a = a' := by
  rcases h₁ with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ <;> rcases h₂ with ⟨hb', rfl⟩ | ⟨hb', rfl⟩
  · rfl
  · exact absurd hb (mem_qEs.mp hb').2.1
  · exact absurd hb' (mem_qEs.mp hb).2.1
  · rfl

theorem pi_def (u : ℕ) : (if u = 1 then tagL D.z else tagR u) = if u = 1 then tagL D.z else tagR u :=
  rfl

/-- The vertices of `P − p` in `J⁺`: `q` becomes `z`. -/
def pi (D : GlueData) (u : ℕ) : ℕ := if u = 1 then tagL D.z else tagR u

section Hyp

variable (h : GlueHyp D)
include h

theorem JT.mem {a b : ℕ} (hab : JT D a b) : b ∈ D.J.Es := by
  rcases hab with ⟨hb, -⟩ | ⟨hb, -⟩
  · exact h.JE hb
  · exact qEs_sub hb

theorem JT.ends {a b : ℕ} (hab : JT D a b) (i : Fin 2) : D.Jp.ends a i = D.ι (D.J.ends b i) := by
  rcases hab with ⟨hb, rfl⟩ | ⟨hb, rfl⟩
  · exact jp_EH h hb i
  · exact jp_Q h hb i

theorem JT.EH_of_z {a b : ℕ} (hab : JT D a b) (hz : ∃ i, D.J.ends b i = D.z) : b ∈ D.EH := by
  rcases hab with ⟨hb, -⟩ | ⟨hb, -⟩
  · exact hb
  · obtain ⟨hbJ, hbH, h1, h2⟩ := mem_qEs.mp hb
    rcases h.atz b hbJ hbH hz with rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2

/-! ## `J⁺` is not colourable -/

omit h in
theorem Jp_halfEdge_P {m : ℕ} (hm : m ∈ pEs) {i : Fin 2} (hi : petersen.ends m i ∈ pVs) :
    (tagR m, i) ∈ D.Jp.halfEdgesIn D.Jp.Es (tagR (petersen.ends m i)) := by
  rw [mem_halfEdgesIn]
  exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inl hm))), jp_P hm hi⟩

theorem Jp_not_colourable (hP : ¬ petersen.Colourable) : ¬ D.Jp.Colourable := by
  rintro ⟨c, hc⟩
  have hc' : poleF.IsColouring (fun m ↦ c (tagR m)) := by
    refine ⟨fun m hm ↦ hc.1 _ ?_, ?_⟩
    · rw [poleF_Es'] at hm
      exact mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inl hm)))
    · intro v hv x₁ hx₁ x₂ hx₂ heq
      rw [poleF_Vs'] at hv
      rw [mem_halfEdgesIn, poleF_Es'] at hx₁ hx₂
      have e₁ : petersen.ends x₁.1 x₁.2 = v := hx₁.2
      have e₂ : petersen.ends x₂.1 x₂.2 = v := hx₂.2
      have k₁ := Jp_halfEdge_P (D := D) hx₁.1 (e₁ ▸ hv)
      have k₂ := Jp_halfEdge_P (D := D) hx₂.1 (e₂ ▸ hv)
      rw [e₁] at k₁
      rw [e₂] at k₂
      have := hc.2 (tagR v) (tagR_mem_Jp.mpr (mem_mVs.mpr (Or.inl hv))) _ k₁ _ k₂ heq
      obtain ⟨t1, t2⟩ := Prod.mk.inj this
      exact Prod.ext (tagR_inj.mp t1) t2
  have h16 : c (tagR 1) = c (tagR 6) := poleF_colour_eq hP hc'
  have k1 : (tagR 1, (0 : Fin 2)) ∈ D.Jp.halfEdgesIn D.Jp.Es (tagL D.z) :=
    mem_halfEdgesIn.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inl (by decide)))),
      jp_1⟩
  have k6 : (tagR 6, (0 : Fin 2)) ∈ D.Jp.halfEdgesIn D.Jp.Es (tagL D.z) :=
    mem_halfEdgesIn.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inl (by decide)))),
      jp_6⟩
  have := hc.2 (tagL D.z) (tagL_mem_Jp.mpr h.hz) _ k1 _ k6 h16
  have h' := tagR_inj.mp (congrArg Prod.fst this)
  omega

/-! ## `J⁺` is simple -/

theorem jp_pet_eq {m m' : ℕ} (hm : m ∈ pEs) (hm' : m' ∈ pEs) {i i' : Fin 2}
    (heq : D.jpEnds (tagR m) i = D.jpEnds (tagR m') i') :
    petersen.ends m i = petersen.ends m' i' := by
  rcases jp_pet_cases h hm i with ⟨p, e⟩ | ⟨p, e⟩ | ⟨p, -, e⟩ | ⟨p, -, e⟩ <;>
    rcases jp_pet_cases h hm' i' with ⟨p', e'⟩ | ⟨p', e'⟩ | ⟨p', -, e'⟩ | ⟨p', -, e'⟩ <;>
    rw [e, e'] at heq <;>
    first
    | exact tagR_inj.mp heq
    | exact p.trans p'.symm
    | exact absurd heq (tagL_ne_tagR _ _)
    | exact absurd heq.symm (tagL_ne_tagR _ _)
    | exact absurd heq (ι_ne_tagR h (w₁_mem h) p')
    | exact absurd heq (ι_ne_tagR h (w₂_mem h) p')
    | exact absurd heq.symm (ι_ne_tagR h (w₁_mem h) p)
    | exact absurd heq.symm (ι_ne_tagR h (w₂_mem h) p)
    | exact absurd ((tagL_z_eq h (w₁_mem h)).mp heq).symm (w₁_ne_z h)
    | exact absurd ((tagL_z_eq h (w₂_mem h)).mp heq).symm (w₂_ne_z h)
    | exact absurd ((tagL_z_eq h (w₁_mem h)).mp heq.symm).symm (w₁_ne_z h)
    | exact absurd ((tagL_z_eq h (w₂_mem h)).mp heq.symm).symm (w₂_ne_z h)

omit h in
theorem par_end_exists {Γ : FinGraph} {a a' : ℕ} (hp : Par Γ a a') (j : Fin 2) :
    ∃ i, Γ.ends a' j = Γ.ends a i := by
  rcases hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨j, by fin_cases j; exacts [h0.symm, h1.symm]⟩
  · fin_cases j
    · exact ⟨1, h1.symm⟩
    · exact ⟨0, h0.symm⟩

/-- An edge of `F` is never parallel to a copy of an edge of `J`. -/
theorem not_par_JT_P {a b m : ℕ} (hab : JT D a b) (hm : m ∈ pEs) : ¬ Par D.Jp a (tagR m) := by
  intro hp
  have hj : ∃ j, petersen.ends m j ∈ pVs := by
    rcases pet_some_end m hm with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨j, hj⟩ := hj
  obtain ⟨i, hi⟩ := par_end_exists hp j
  have e : D.Jp.ends (tagR m) j = tagR (petersen.ends m j) := jp_P hm hj
  rw [e, hab.ends h] at hi
  exact ι_ne_tagR h (h.Jcl _ (hab.mem h) i) hj hi.symm

theorem Jp_simple : IsSimple D.Jp := by
  constructor
  · intro a ha heq
    rcases Jp_edge_cases ha with ⟨b, hab⟩ | ⟨m, hm, rfl⟩
    · rw [hab.ends h, hab.ends h] at heq
      exact h.Jloop b (hab.mem h)
        (ι_inj h (h.Jcl _ (hab.mem h) 0) (h.Jcl _ (hab.mem h) 1) heq)
    · exact pet_loopless m hm (jp_pet_eq h hm hm heq)
  · intro a ha a' ha' hne hpar
    have hp : Par D.Jp a a' := hpar
    rcases Jp_edge_cases ha with ⟨b, hab⟩ | ⟨m, hm, rfl⟩ <;>
      rcases Jp_edge_cases ha' with ⟨b', hab'⟩ | ⟨m', hm', rfl⟩
    · -- two copies of edges of `J`
      have hb := hab.mem h
      have hb' := hab'.mem h
      have hbb : b ≠ b' := by
        rintro rfl
        exact hne (hab.inj hab')
      have ιi : ∀ i j, D.ι (D.J.ends b i) = D.ι (D.J.ends b' j) → D.J.ends b i = D.J.ends b' j :=
        fun i j e ↦ ι_inj h (h.Jcl _ hb i) (h.Jcl _ hb' j) e
      have hpJ : Par D.J b b' := by
        unfold Par at hp
        rw [hab.ends h, hab.ends h, hab'.ends h, hab'.ends h] at hp
        rcases hp with ⟨e0, e1⟩ | ⟨e0, e1⟩
        · exact Or.inl ⟨ιi _ _ e0, ιi _ _ e1⟩
        · exact Or.inr ⟨ιi _ _ e0, ιi _ _ e1⟩
      have hz := h.Jdig b hb b' hb' hbb hpJ
      have hz₁ : ∃ i, D.J.ends b i = D.z := by
        rcases hz with hz | hz
        · exact ⟨0, hz⟩
        · exact ⟨1, hz⟩
      have hz₂ : ∃ i, D.J.ends b' i = D.z := by
        obtain ⟨i, hi⟩ := hz₁
        obtain ⟨j, hj⟩ := par_end_exists hpJ.symm i
        exact ⟨j, hj.symm.trans hi⟩
      have hbH := hab.EH_of_z h hz₁
      have hbH' := hab'.EH_of_z h hz₂
      have hsub : ({b, b'} : Finset ℕ) ⊆ D.EH := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hbH
        · exact hbH'
      have hinc : ∀ e ∈ ({b, b'} : Finset ℕ), ∃ i, D.G.ends e i = D.z := by
        intro e he
        rw [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · obtain ⟨i, hi⟩ := hz₁
          exact ⟨i, (h.Jends _ hbH i).symm.trans hi⟩
        · obtain ⟨i, hi⟩ := hz₂
          exact ⟨i, (h.Jends _ hbH' i).symm.trans hi⟩
      have c1 := card_le_degIn_of_incident hinc
      have c2 : D.G.degIn {b, b'} D.z ≤ D.G.degIn D.EH D.z := degIn_mono hsub D.z
      rw [card_pair hbb] at c1
      have := h.hzdeg
      omega
    · exact not_par_JT_P h hab hm' hp
    · exact not_par_JT_P h hab' hm hp.symm
    · have hmm : m ≠ m' := fun e ↦ hne (e ▸ rfl)
      apply pet_simple m hm m' hm' hmm
      rcases hp with ⟨e0, e1⟩ | ⟨e0, e1⟩
      · exact Or.inl ⟨jp_pet_eq h hm hm' e0, jp_pet_eq h hm hm' e1⟩
      · exact Or.inr ⟨jp_pet_eq h hm hm' e0, jp_pet_eq h hm hm' e1⟩

/-! ## `J⁺` is `2`-edge-connected -/

theorem pi_mem {u : ℕ} (hu : u ∈ pmVs) : D.pi u ∈ D.Jp.Vs := by
  unfold pi
  rw [pmVs_eq, mem_insert] at hu
  split_ifs with h1
  · exact tagL_mem_Jp.mpr h.hz
  · rcases hu with rfl | hu
    · exact absurd rfl h1
    · exact tagR_mem_Jp.mpr (mem_mVs.mpr (Or.inl hu))

theorem jp_pm {m : ℕ} (hm : m ∈ pmEs) (i : Fin 2) :
    D.Jp.ends (tagR m) i = D.pi (petersen.ends m i) := by
  rw [Jp_ends]
  unfold pi
  rcases jp_pet_cases h (pmEs_sub hm) i with ⟨p, e⟩ | ⟨p, e⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · rw [e, ite_eq_right (by have := pVs_lt p; omega)]
  · rw [e, p, ite_eq_left rfl]
  · exact absurd hm (by decide)
  · exact absurd hm (by decide)

/-- A cut of `J⁺` that splits `P − p`. -/
theorem cut_split {Y : Finset ℕ} (h₁ : ∃ u ∈ pmVs, D.pi u ∈ Y) (h₂ : ∃ u ∈ pmVs, D.pi u ∉ Y) :
    2 ≤ (D.Jp.bd Y).card := by
  set S := pmVs.filter fun u ↦ D.pi u ∈ Y with hS
  have hSp : S ∈ pmVs.powerset := mem_powerset.mpr (filter_subset _ _)
  have hSne : S.Nonempty := by
    obtain ⟨u, hu, huY⟩ := h₁
    exact ⟨u, mem_filter.mpr ⟨hu, huY⟩⟩
  have hSV : S ≠ pmVs := by
    obtain ⟨u, hu, huY⟩ := h₂
    intro hSV
    have : u ∈ S := hSV ▸ hu
    exact huY (mem_filter.mp this).2
  have hcut := pm_two_cut S hSp hSne hSV
  refine hcut.trans (card_le_card_of_injOn tagR ?_ (tagR_injOn _))
  intro m hm
  rw [Finset.mem_coe, mem_filter] at hm
  rw [Finset.mem_coe, mem_bd]
  refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inl (pmEs_sub hm.1)))), ?_⟩
  rw [jp_pm h hm.1, jp_pm h hm.1]
  have k : ∀ i, petersen.ends m i ∈ S ↔ D.pi (petersen.ends m i) ∈ Y := by
    intro i
    rw [hS, mem_filter]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨pmEs_ends m hm.1 i, h'⟩⟩
  rw [← k, ← k]
  exact hm.2

omit h in
theorem cross_of_idx {Γ : FinGraph} {b : ℕ} {i : Fin 2} {u v : ℕ} (h1 : Γ.ends b i = u)
    (h2 : Γ.ends b (Fin.rev i) = v) (W : Finset ℕ) :
    ¬ (Γ.ends b 0 ∈ W ↔ Γ.ends b 1 ∈ W) ↔ ¬ (u ∈ W ↔ v ∈ W) :=
  crosses_of_ends h1 h2 W

/-- A cut of `J⁺` with `P − p` on one side comes from a cut of `J`. -/
theorem cut_side {Y : Finset ℕ} (hY : Y ⊆ D.Jp.Vs) (hne : Y.Nonempty)
    (hout : ∀ u ∈ pmVs, D.pi u ∉ Y) : 2 ≤ (D.Jp.bd Y).card := by
  set W := D.J.Vs.filter fun v ↦ D.ι v ∈ Y with hW
  have hWm : ∀ v ∈ D.J.Vs, (v ∈ W ↔ D.ι v ∈ Y) := by
    intro v hv
    rw [hW, mem_filter]
    exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hv, h'⟩⟩
  have hWJ : W ⊆ D.J.Vs := filter_subset _ _
  have hWne : W.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    have hy' := hY hy
    rw [Jp_Vs, mem_union] at hy'
    rcases hy' with hy' | hy'
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy'
      exact ⟨x, (hWm x (h.XJ hx)).mpr (by rw [ι_X hx]; exact hy)⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hy'
      rcases mem_mVs.mp hv with hv | ⟨ht, rfl⟩
      · have h1 : v ≠ 1 := by have := pVs_lt hv; omega
        have := hout v (by rw [pmVs_eq]; exact mem_insert_of_mem hv)
        unfold pi at this
        rw [ite_eq_right h1] at this
        exact absurd hy this
      · exact ⟨D.t, (hWm _ ht).mpr (by rw [ι_t h]; exact hy)⟩
  have hWV : W ≠ D.J.Vs := by
    intro hWV
    have hz : D.z ∈ W := hWV ▸ h.XJ h.hz
    have := (hWm _ (h.XJ h.hz)).mp hz
    rw [ι_X h.hz] at this
    have h1 := hout 1 (by decide)
    unfold pi at h1
    rw [ite_eq_left rfl] at h1
    exact h1 this
  have hJcut : 2 ≤ (D.J.bd W).card := by
    have h1 := h.Jbr W hWJ
    have h2 := (h.Jbd W hWJ hWne hWV).card_pos
    omega
  refine hJcut.trans (card_le_card_of_injOn
    (fun b ↦ if b ∈ D.EH then tagL b else if b = D.g₁ then tagR 4 else if b = D.g₂ then tagR 5
      else tagR (b + 17)) ?_ ?_)
  · intro b hb
    rw [Finset.mem_coe, mem_bd] at hb
    obtain ⟨hbJ, hcr⟩ := hb
    rw [Finset.mem_coe, mem_bd]
    have k : ∀ i, D.J.ends b i ∈ W ↔ D.ι (D.J.ends b i) ∈ Y :=
      fun i ↦ hWm _ (h.Jcl b hbJ i)
    dsimp only
    split_ifs with h1 h2 h3
    · refine ⟨mem_union_left _ (mem_image_of_mem _ h1), ?_⟩
      rw [Jp_ends, jp_EH h h1, jp_EH h h1, ← k, ← k]
      exact hcr
    · subst h2
      refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inl (by decide)))), ?_⟩
      obtain ⟨i, hz, hw⟩ := h.jg1.idx
      rw [cross_of_idx hz hw] at hcr
      have e0 : D.Jp.ends (tagR 4) 0 = D.pi 4 := by
        rw [Jp_ends, jp_P (by decide) (by decide)]; unfold pi; rw [ite_eq_right (by decide)]; rfl
      have e1 : D.Jp.ends (tagR 4) 1 = D.ι D.w₁ := jp_4 h
      rw [e0, e1]
      have hzW : D.z ∉ W := fun hz' ↦ hWV (by
        exfalso
        have := (hWm _ (h.XJ h.hz)).mp hz'
        rw [ι_X h.hz] at this
        have h1 := hout 1 (by decide)
        unfold pi at h1
        rw [ite_eq_left rfl] at h1
        exact h1 this)
      have h4 := hout 4 (by decide)
      rw [← hWm _ (w₁_mem h)]
      tauto
    · subst h3
      refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inl (by decide)))), ?_⟩
      obtain ⟨i, hz, hw⟩ := h.jg2.idx
      rw [cross_of_idx hz hw] at hcr
      have e0 : D.Jp.ends (tagR 5) 0 = D.ι D.w₂ := jp_5 h
      have e1 : D.Jp.ends (tagR 5) 1 = D.pi 5 := by
        rw [Jp_ends, jp_P (by decide) (by decide)]; unfold pi; rw [ite_eq_right (by decide)]; rfl
      rw [e0, e1]
      have hzW : D.z ∉ W := fun hz' ↦ hWV (by
        exfalso
        have := (hWm _ (h.XJ h.hz)).mp hz'
        rw [ι_X h.hz] at this
        have h1 := hout 1 (by decide)
        unfold pi at h1
        rw [ite_eq_left rfl] at h1
        exact h1 this)
      have h5 := hout 5 (by decide)
      rw [← hWm _ (w₂_mem h)]
      tauto
    · have hq : b ∈ D.qEs := mem_qEs.mpr ⟨hbJ, h1, h2, h3⟩
      refine ⟨mem_union_right _ (mem_image_of_mem _ (mem_mEs.mpr (Or.inr ⟨b, hq, rfl⟩))), ?_⟩
      rw [Jp_ends, jp_Q h hq, jp_Q h hq, ← k, ← k]
      exact hcr
  · intro b _ b' _ heq
    dsimp only at heq
    split_ifs at heq with h1 h2 h3 h1' h2' h3' h1' h2' h3' h1' h2' h3' <;>
      first
      | exact tagL_inj.mp heq
      | exact absurd heq (tagL_ne_tagR _ _)
      | exact absurd heq.symm (tagL_ne_tagR _ _)
      | exact (by assumption : b = D.g₁).trans (by assumption : b' = D.g₁).symm
      | exact (by assumption : b = D.g₂).trans (by assumption : b' = D.g₂).symm
      | (have := tagR_inj.mp heq; omega)

omit h in
theorem Jp_card : 2 < D.Jp.Vs.card := by
  have hsub : pVs.image tagR ⊆ D.Jp.Vs := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact tagR_mem_Jp.mpr (mem_mVs.mpr (Or.inl hv))
  have h8 : (pVs.image tagR).card = 8 := by
    rw [card_image_of_injOn (tagR_injOn _)]; rfl
  have := card_le_card hsub
  omega

theorem Jp_twoConnected : TwoConnected D.Jp := by
  apply twoConnected_of_cuts (Jp_closed h) (Jp_cubic h) Jp_card
  intro Y hY hne hYV
  by_cases hsplit : (∃ u ∈ pmVs, D.pi u ∈ Y) ∧ (∃ u ∈ pmVs, D.pi u ∉ Y)
  · exact cut_split h hsplit.1 hsplit.2
  · by_cases hin : ∃ u ∈ pmVs, D.pi u ∈ Y
    · have hall : ∀ u ∈ pmVs, D.pi u ∈ Y := by
        intro u hu
        by_contra hu'
        exact hsplit ⟨hin, u, hu, hu'⟩
      rw [← bd_compl (Jp_closed h)]
      apply cut_side h sdiff_subset
      · obtain ⟨y, hy, hyY⟩ : ∃ y ∈ D.Jp.Vs, y ∉ Y := by
          by_contra hc
          push Not at hc
          exact hYV (Subset.antisymm hY hc)
        exact ⟨y, mem_sdiff.mpr ⟨hy, hyY⟩⟩
      · intro u hu hu'
        exact (mem_sdiff.mp hu').2 (hall u hu)
    · push Not at hin
      exact cut_side h hY hne hin

/-! ## `M'` -/

omit h in
theorem mem_halfEdgesIn_M' {v : ℕ} {x : ℕ × Fin 2} :
    x ∈ D.M'.halfEdgesIn D.M'.Es v ↔ x.1 ∈ D.mEs ∧ D.mEnds x.1 x.2 = v := mem_halfEdgesIn

omit h in
theorem mEnds_pet_of_pVs {m : ℕ} (hm : m ∈ pEs) {i : Fin 2} {v : ℕ} (hv : v ∈ pVs)
    (he : D.mEnds m i = v) : petersen.ends m i = v := by
  have := pEs_lt hm
  have hv' := pVs_lt hv
  unfold mEnds at he
  rw [ite_eq_left (by omega)] at he
  split_ifs at he with h1 h2
  · exact he
  · omega
  · omega

omit h in
theorem mEnds_ten {m : ℕ} (hm : m ∈ pEs) {i : Fin 2} (he : D.mEnds m i = 10) : m = 4 ∨ m = 5 := by
  have := pEs_lt hm
  unfold mEnds at he
  rw [ite_eq_left (by omega)] at he
  split_ifs at he with h1 h2
  · exact absurd (he ▸ h1) ten_not_pVs
  · rcases h2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h

/-- The colouring of `M'`: that of `F`, with the two edges at `t` coloured `A` and `B`. -/
def kap (D : GlueData) (m : ℕ) : Color :=
  if m ∈ pEs then colF m else if m = D.ε₁ + 17 then colA else if m = D.ε₂ + 17 then colB else colC

omit h in
theorem kap_ne_zero (m : ℕ) : D.kap m ≠ 0 := by
  unfold kap
  split_ifs
  · exact colF_ne_zero m
  all_goals decide

omit h in
theorem kap_Q {b : ℕ} : D.kap (b + 17) = if b = D.ε₁ then colA else if b = D.ε₂ then colB else colC := by
  unfold kap
  rw [ite_eq_right (fun h' ↦ by have := pEs_lt h'; omega)]
  simp only [Nat.add_right_cancel_iff]

theorem M'_colourable : D.M'.Colourable := by
  refine ⟨D.kap, fun m _ ↦ kap_ne_zero m, ?_⟩
  intro v hv x₁ hx₁ x₂ hx₂ heq
  rcases mem_mVs.mp hv with hv | ⟨ht, rfl⟩
  · -- a vertex of `F`
    have key : ∀ x ∈ D.M'.halfEdgesIn D.M'.Es v,
        x ∈ poleF.halfEdgesIn poleF.Es v ∧ D.kap x.1 = colF x.1 := by
      intro x hx
      rw [mem_halfEdgesIn_M'] at hx
      rcases mem_mEs.mp hx.1 with hm | ⟨b, -, hb⟩
      · refine ⟨?_, by unfold kap; rw [ite_eq_left hm]⟩
        rw [mem_halfEdgesIn, poleF_Es']
        exact ⟨hm, mEnds_pet_of_pVs hm hv hx.2⟩
      · have h2 := hx.2
        rw [hb, mEnds_Q] at h2
        have := pVs_lt hv
        split_ifs at h2 <;> omega
    obtain ⟨k₁, c₁⟩ := key x₁ hx₁
    obtain ⟨k₂, c₂⟩ := key x₂ hx₂
    exact poleF_halfEdges v (poleF_Vs' ▸ hv) x₁ k₁ x₂ k₂ (c₁ ▸ c₂ ▸ heq)
  · -- the vertex `t`
    obtain ⟨e1q, e2q, e12, e1t, e2t⟩ := h.heps ht
    have hS : (D.M'.halfEdgesIn D.M'.Es 10).card = 3 :=
      M'_cubic h 10 (mem_mVs.mpr (Or.inr ⟨ht, rfl⟩))
    have a₁ : (D.ε₁ + 17, (0 : Fin 2)) ∈ D.M'.halfEdgesIn D.M'.Es 10 := by
      rw [mem_halfEdgesIn_M']
      exact ⟨mem_mEs.mpr (Or.inr ⟨_, e1q, rfl⟩), by rw [mEnds_Q, ite_eq_left e1t]⟩
    have a₂ : (D.ε₂ + 17, (0 : Fin 2)) ∈ D.M'.halfEdgesIn D.M'.Es 10 := by
      rw [mem_halfEdgesIn_M']
      exact ⟨mem_mEs.mpr (Or.inr ⟨_, e2q, rfl⟩), by rw [mEnds_Q, ite_eq_left e2t]⟩
    have a12 : (D.ε₁ + 17, (0 : Fin 2)) ≠ (D.ε₂ + 17, 0) := by
      intro e
      have := congrArg Prod.fst e
      exact e12 (by simpa using this)
    -- the colour of a half-edge at `t`
    have col : ∀ x ∈ D.M'.halfEdgesIn D.M'.Es 10,
        (D.kap x.1 = colA → x = (D.ε₁ + 17, 0)) ∧ (D.kap x.1 = colB → x = (D.ε₂ + 17, 0)) := by
      intro x hx
      rw [mem_halfEdgesIn_M'] at hx
      rcases mem_mEs.mp hx.1 with hm | ⟨b, hb, hbx⟩
      · have h45 := mEnds_ten hm hx.2
        have hk : D.kap x.1 = colC := by
          unfold kap; rw [ite_eq_left hm]
          rcases h45 with h' | h' <;> rw [h'] <;> rfl
        rw [hk]
        exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide)⟩
      · have h2 := hx.2
        rw [hbx, mEnds_Q] at h2
        have hbt : D.J.ends b x.2 = D.t := by
          by_contra hc; rw [ite_eq_right hc] at h2; omega
        rw [hbx, kap_Q]
        have hidx : ∀ {ε : ℕ}, b = ε → D.J.ends ε 0 = D.t → x.2 = 0 := by
          intro ε hε hεt
          subst hε
          by_contra hx0
          have hx1 : x.2 = 1 := by omega
          rw [hx1] at hbt
          exact h.Jloop b (qEs_sub hb) (hεt.trans hbt.symm)
        refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
        · have hb1 : b = D.ε₁ := by
            by_contra hc; rw [ite_eq_right hc] at hA; split_ifs at hA <;> exact absurd hA (by decide)
          exact Prod.ext (by rw [hbx, hb1]) (hidx hb1 e1t)
        · have hb2 : b = D.ε₂ := by
            by_contra hc
            by_cases h1 : b = D.ε₁
            · rw [ite_eq_left h1] at hB; exact absurd hB (by decide)
            · rw [ite_eq_right h1, ite_eq_right hc] at hB; exact absurd hB (by decide)
          exact Prod.ext (by rw [hbx, hb2]) (hidx hb2 e2t)
    have kA : D.kap (D.ε₁ + 17) = colA := by rw [kap_Q, ite_eq_left rfl]
    have kB : D.kap (D.ε₂ + 17) = colB := by rw [kap_Q, ite_eq_right e12.symm, ite_eq_left rfl]
    by_cases hA : D.kap x₁.1 = colA
    · rw [(col x₁ hx₁).1 hA, (col x₂ hx₂).1 (heq ▸ hA)]
    · by_cases hB : D.kap x₁.1 = colB
      · rw [(col x₁ hx₁).2 hB, (col x₂ hx₂).2 (heq ▸ hB)]
      · obtain ⟨w, -, -, -, hSw⟩ := third_of_card_three hS a₁ a₂ a12
        have n1 : x₁ ≠ (D.ε₁ + 17, 0) := fun e ↦ hA (e ▸ kA)
        have n2 : x₁ ≠ (D.ε₂ + 17, 0) := fun e ↦ hB (e ▸ kB)
        have n1' : x₂ ≠ (D.ε₁ + 17, 0) := fun e ↦ hA (heq ▸ e ▸ kA)
        have n2' : x₂ ≠ (D.ε₂ + 17, 0) := fun e ↦ hB (heq ▸ e ▸ kB)
        rw [hSw, mem_insert, mem_insert, mem_singleton] at hx₁ hx₂
        rcases hx₁ with e | e | e
        · exact absurd e n1
        · exact absurd e n2
        rcases hx₂ with e' | e' | e'
        · exact absurd e' n1'
        · exact absurd e' n2'
        exact e.trans e'.symm

omit h in
theorem M'_card : D.M'.Vs.card = 8 + if D.t ∈ D.J.Vs then 1 else 0 := by
  show D.mVs.card = _
  unfold mVs
  split_ifs <;> rfl

end Hyp

/-! ## Matching the free ends -/

theorem pole_Es_filter (G : FinGraph) (X : Finset ℕ) :
    (G.pole X).Es.filter (fun e ↦ ∀ i, (G.pole X).ends e i ∈ (G.pole X).Vs) = G.edgesIn X := by
  ext e
  rw [mem_filter]
  show (e ∈ G.edgesIn X ∪ G.bd X ∧ ∀ i, G.ends e i ∈ X) ↔ e ∈ G.edgesIn X
  constructor
  · rintro ⟨he, hX⟩
    rcases mem_union.mp he with he | he
    · exact he
    · exact mem_edgesIn.mpr ⟨(mem_bd.mp he).1, hX⟩
  · intro he
    exact ⟨mem_union_left _ he, (mem_edgesIn.mp he).2⟩

section Hyp

variable (h : GlueHyp D)
include h

theorem exists_sigma : ∃ σ : freeEnds (D.G.pole D.X) ≃ freeEnds D.M',
    ∀ x : freeEnds D.M', D.G.ends (σ.symm x).1.1 (Fin.rev (σ.symm x).1.2) = D.tgt x.1.1 x.1.2 := by
  classical
  have hfib : ∀ c : ℕ,
      Fintype.card {y : freeEnds (D.G.pole D.X) // D.G.ends y.1.1 (Fin.rev y.1.2) = c} =
        Fintype.card {x : freeEnds D.M' // D.tgt x.1.1 x.1.2 = c} := by
    intro c
    rw [card_fibre_subtype (freeEnds (D.G.pole D.X)) (fun y ↦ D.G.ends y.1 (Fin.rev y.2) = c),
      card_fibre_subtype (freeEnds D.M') (fun x ↦ D.tgt x.1 x.2 = c),
      card_freeEnds_pole_fibre]
    by_cases hc : c ∈ D.X
    · rw [ite_eq_left hc, card_freeEnds_M'_fibre h hc, degIn_bd_eq h.Gcub h.hX hc]
      rfl
    · rw [ite_eq_right hc]
      symm
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxc
      exact hc (hxc ▸ tgt_mem h hx)
  let e : ∀ c : ℕ, {y : freeEnds (D.G.pole D.X) // D.G.ends y.1.1 (Fin.rev y.1.2) = c} ≃
      {x : freeEnds D.M' // D.tgt x.1.1 x.1.2 = c} := fun c ↦ Fintype.equivOfCardEq (hfib c)
  refine ⟨Equiv.ofFiberEquiv e, fun x ↦ ?_⟩
  have := Equiv.ofFiberEquiv_map e ((Equiv.ofFiberEquiv e).symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

omit h in
theorem sameOn_attach {σ : freeEnds (D.G.pole D.X) ≃ freeEnds D.M'}
    (hσ : ∀ x : freeEnds D.M',
      D.G.ends (σ.symm x).1.1 (Fin.rev (σ.symm x).1.2) = D.tgt x.1.1 x.1.2) :
    SameOn D.Jp (attachPole (D.G.pole D.X) D.M' σ) := by
  refine ⟨rfl, ?_, ?_⟩
  · show _ = (_ : Finset ℕ) ∪ _
    rw [pole_Es_filter]
    rfl
  · intro a ha i
    show D.jpEnds a i = (attachPole (D.G.pole D.X) D.M' σ).ends a i
    unfold jpEnds attachPole
    dsimp only
    by_cases h0 : a % 2 = 0
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : D.mEnds (a / 2) i ∈ D.mVs
      · rw [ite_eq_left h1, ite_eq_left (show D.M'.ends (a / 2) i ∈ D.M'.Vs from h1)]; rfl
      · rw [ite_eq_right h1, ite_eq_right (show D.M'.ends (a / 2) i ∉ D.M'.Vs from h1)]
        have hf : (a / 2, i) ∈ freeEnds D.M' := by
          rcases mem_union.mp ha with ha | ha
          · obtain ⟨e, -, rfl⟩ := mem_image.mp ha
            exact absurd (tagL_mod e) h0
          · obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
            rw [tagR_div] at h1 ⊢
            exact mem_freeEnds_M'.mpr ⟨hm, h1⟩
        rw [dite_eq_left hf]
        have := hσ ⟨(a / 2, i), hf⟩
        rw [← this]
        rfl

end Hyp

end GlueData

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
