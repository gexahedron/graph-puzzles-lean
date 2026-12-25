module

public import GraphPuzzles.CompatibleDecompositions.CycleBounds

@[expose] public section

/-!
# Proposition 3.4 (ii) for the local complex of an even cycle

On an even cycle the local complex `𝒞_C` omits the faces of the pattern `110110⋯`
(Definition 2.2 (iii)).  Such a face selects two thirds of the positions (`pat110_card`), so
`X / 𝒞_C` is concentrated in degree `2n/3`, and the bound for `X` passes to `𝒞_C`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The excluded cyclic pattern `110110⋯`: every selected position has a selected neighbour,
and both neighbours of every unselected position are selected. -/
def Pat110 (adj : α → α → Prop) (V I : Finset α) : Prop :=
  (∀ i ∈ I, ∃ j ∈ I, adj i j) ∧ ∀ g ∈ V, g ∉ I → ∀ h ∈ V, adj g h → h ∈ I

/-- The local complex `𝒞_C` of an even cycle `C`. -/
def evenSp (adj : α → α → Prop) (V : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ I p, CfgOK adj V I p ∧ ¬ Pat110 adj V I ∧ T = wedge I p}

variable {adj : α → α → Prop} {V : Finset α}

theorem evenSp_le : (evenSp adj V : Submodule F (Ch F α)) ≤ cfgSp adj V := by
  rw [evenSp, span_le]; rintro _ ⟨I, p, h, -, rfl⟩; exact wedge_mem_cfgSp h

/-! ### Neighbours on a cycle -/

theorem IsCyc.nbrs (hC : IsCyc adj V) {v : α} (hv : v ∈ V) :
    ∃ a b, a ≠ b ∧ a ∈ V ∧ b ∈ V ∧ ∀ u ∈ V, (adj v u ↔ u = a ∨ u = b) := by
  obtain ⟨a, b, M, hM, hnd, hV, hadj⟩ := hC v hv
  obtain ⟨-, -, hab, -, -, -, -, -⟩ := cyc_facts hnd
  refine ⟨a, b, hab, by rw [← hV]; simp, by rw [← hV]; simp, fun u hu ↦ ?_⟩
  rw [hadj v hv u hu]
  constructor
  · exact cyc_nbr_s hnd
  · rintro (rfl | rfl)
    · exact cyc_adj_s_a hnd
    · exact cyc_adj_s_b hnd

theorem IsCyc.symm (hC : IsCyc adj V) {u v : α} (hu : u ∈ V) (hv : v ∈ V) (h : adj u v) :
    adj v u := by
  obtain ⟨a, b, M, hM, hnd, hV, hadj⟩ := hC u hu
  exact (hadj v hv u hu).mpr (adjL_symm ((hadj u hu v hv).mp h))

/-- A face of the pattern `110110⋯` selects two thirds of the positions. -/
theorem pat110_card (hC : IsCyc adj V) {I : Finset α} {p : α → Palette}
    (hI : CfgOK adj V I p) (hpat : Pat110 adj V I) : 3 * I.card = 2 * V.card := by
  classical
  have key1 : ∀ i ∈ I, ((V \ I).filter (adj i)).card = 1 := by
    intro i hi
    obtain ⟨a, b, hab, haV, hbV, hn⟩ := hC.nbrs (hI.sub hi)
    obtain ⟨j, hj, hij⟩ := hpat.1 i hi
    have hjab := (hn j (hI.sub hj)).mp hij
    -- `j` is one neighbour; the other one is not selected
    have hother : ∀ {c d : α}, c ≠ d → c ∈ I → adj i c → adj i d → d ∈ V → d ∉ I := by
      intro c d hcd hc hic hid hdV hd
      exact hcd (hI.run2 c hc i hi d hd (hC.symm (hI.sub hi) (hI.sub hc) hic) hid)
    rcases hjab with rfl | rfl
    · have hb : b ∉ I := hother hab hj hij ((hn b hbV).mpr (Or.inr rfl)) hbV
      rw [card_eq_one]
      refine ⟨b, ?_⟩
      ext u
      simp only [mem_filter, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨⟨huV, huI⟩, hiu⟩
        rcases (hn u huV).mp hiu with rfl | rfl
        · exact absurd hj huI
        · rfl
      · rintro rfl; exact ⟨⟨hbV, hb⟩, (hn _ hbV).mpr (Or.inr rfl)⟩
    · have ha : a ∉ I := hother (Ne.symm hab) hj hij ((hn a haV).mpr (Or.inl rfl)) haV
      rw [card_eq_one]
      refine ⟨a, ?_⟩
      ext u
      simp only [mem_filter, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨⟨huV, huI⟩, hiu⟩
        rcases (hn u huV).mp hiu with rfl | rfl
        · rfl
        · exact absurd hj huI
      · rintro rfl; exact ⟨⟨haV, ha⟩, (hn _ haV).mpr (Or.inl rfl)⟩
  have key2 : ∀ g ∈ V \ I, (I.filter (adj g)).card = 2 := by
    intro g hg
    obtain ⟨hgV, hgI⟩ := mem_sdiff.mp hg
    obtain ⟨a, b, hab, haV, hbV, hn⟩ := hC.nbrs hgV
    have haI := hpat.2 g hgV hgI a haV ((hn a haV).mpr (Or.inl rfl))
    have hbI := hpat.2 g hgV hgI b hbV ((hn b hbV).mpr (Or.inr rfl))
    rw [← card_pair hab]
    congr 1
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨huI, hgu⟩; exact (hn u (hI.sub huI)).mp hgu
    · rintro (rfl | rfl)
      · exact ⟨haI, (hn _ haV).mpr (Or.inl rfl)⟩
      · exact ⟨hbI, (hn _ hbV).mpr (Or.inr rfl)⟩
  have hcount : ∑ i ∈ I, ((V \ I).filter (adj i)).card =
      ∑ g ∈ V \ I, (I.filter (adj g)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g hg ↦ sum_congr rfl fun i hi ↦ ?_
    have hgV := (mem_sdiff.mp hg).1
    have hiV := hI.sub hi
    by_cases h : adj i g
    · rw [ite_eq_left h, ite_eq_left (hC.symm hiV hgV h)]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hC.symm hgV hiV h')]
  rw [sum_congr rfl key1, sum_congr rfl key2, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    card_sdiff_of_subset hI.sub] at hcount
  have := card_le_card hI.sub
  omega

/-- The degree-`k` part of `X` lies in `𝒞_C` when `3k ≠ 2n`. -/
theorem hp_mem_evenSp (hC : IsCyc adj V) {k : ℕ} (hk : 3 * k ≠ 2 * V.card) {T : Ch F α}
    (hT : T ∈ (cfgSp adj V : Submodule F (Ch F α))) : hp k T ∈ (evenSp adj V : Submodule F (Ch F α)) := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, p, hI, rfl⟩ := hx
    by_cases hIk : I.card = k
    · have hh : IsHom k (wedge (F := F) I p) := hIk ▸ (wedge_isDsp I p).isHom
      rw [hh.hp_eq]
      exact subset_span ⟨I, p, hI, fun hpat ↦ hk (hIk ▸ pat110_card hC hI hpat), rfl⟩
    · rw [(wedge_isDsp I p).isHom.hp_of_ne (Ne.symm hIk)]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ c hx

variable [CharP F 2] (χ : Fnl F α)

/-- **Proposition 3.4 (ii)** (`prop:even-cycles`): on an even cycle `C`,
`6μ(𝒞_C) ≥ W̃_C`. -/
theorem prop_cycles_ii (hC : IsCyc adj V) (hn : Even V.card) :
    Bound χ (evenSp adj V) ⊥ (∑ i ∈ V, wt (χ i)) := by
  have hX := prop_cycles_ii_X χ hC hn
  have hWle : ∑ i ∈ V, wt (χ i) ≤ 3 * V.card := by
    calc ∑ i ∈ V, wt (χ i) ≤ ∑ _i ∈ V, 3 := sum_le_sum fun i _ ↦ wt_le _
      _ = 3 * V.card := by rw [sum_const, smul_eq_mul, mul_comm]
  intro j hj z hz hzj hbz
  obtain ⟨y, hy, hzy⟩ := hX j hj z (evenSp_le hz) hzj hbz
  rw [mem_bot, sub_eq_zero] at hzy
  refine ⟨hp (j + 1) y, hp_mem_evenSp hC ?_ hy, ?_⟩
  · obtain ⟨k, hk⟩ := hn; omega
  · rw [bd_hp, ← hzy, hzj.hp_eq, sub_self]; exact zero_mem _

end CompatibleDecompositions
end GraphPuzzles
