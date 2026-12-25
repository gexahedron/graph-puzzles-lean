module

public import GraphPuzzles.PrimitiveSnark.CompletionDigons
public import GraphPuzzles.PrimitiveSnark.CompletionBasic
public import GraphPuzzles.PrimitiveSnark.CompletionPetersenFacts

@[expose] public section

/-!
# The graph `J⁺` and the multipole `M'` (proof of Proposition 3.2, last part)

`J` is a bridgeless closure of `H'` in which every digon contains `z`; `g₁ = zw₁` and `g₂ = zw₂`
are the added edges at `z`.  The paper's `J⁺` is obtained from `J − g₁ − g₂` and
`P − {p, q}` by adding `zq₁, zq₂, w₁p₁, w₂p₂`.  Here it is written directly with the labels of
the junction `attachPole (G.pole X) M' σ`:

* vertices: `tagL x` for `x ∈ X`, `tagR v` for `v ∈ {2, …, 9}` (the vertices of `F`), and
  `tagR 10` for the vertex `t` of `H'` if there is one;
* edges: `tagL e` for the edges `e` of `H = G[X]`, `tagR m` for the edges `m = 1, …, 14` of `F`
  (`1, 6` become `zq₁, zq₂`, and `4, 5` become `p₁w₁, p₂w₂`), and `tagR (b + 17)` for the other
  edges `b` of `J` (the edges at `t` and the added edges other than `g₁, g₂`).

`M'` is the multipole on the vertices `2, …, 9` (and `10`) whose edges are the `tagR`-edges; an
end at a vertex of `X` is free, and `tgt` records that vertex.  `GlueHyp` lists what is used about
`J`.  This file computes the ends and degrees of `J⁺` (`Jp`).
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

set_option maxRecDepth 10000

/-! ## Tags -/

theorem tagL_mod (a : ℕ) : tagL a % 2 = 0 := by unfold tagL; omega
theorem tagR_mod (a : ℕ) : tagR a % 2 = 1 := by unfold tagR; omega
theorem tagL_div (a : ℕ) : tagL a / 2 = a := by unfold tagL; omega
theorem tagR_div (a : ℕ) : tagR a / 2 = a := by unfold tagR; omega
theorem tagL_ne_tagR (a b : ℕ) : tagL a ≠ tagR b := by unfold tagL tagR; omega
theorem tagL_inj {a b : ℕ} : tagL a = tagL b ↔ a = b := by unfold tagL; omega
theorem tagR_inj {a b : ℕ} : tagR a = tagR b ↔ a = b := by unfold tagR; omega

theorem tagL_injOn (S : Finset ℕ) : Set.InjOn tagL S := fun _ _ _ _ h ↦ tagL_inj.mp h
theorem tagR_injOn (S : Finset ℕ) : Set.InjOn tagR S := fun _ _ _ _ h ↦ tagR_inj.mp h

theorem pEs_lt {m : ℕ} (hm : m ∈ pEs) : m < 15 := by
  simp only [pEs, mem_insert, mem_singleton] at hm; omega

theorem pVs_lt {v : ℕ} (hv : v ∈ pVs) : 2 ≤ v ∧ v < 10 := by
  simp only [pVs, mem_insert, mem_singleton] at hv; omega

/-! ## The data -/

/-- The data of the gluing step. -/
structure GlueData where
  G : FinGraph
  J : FinGraph
  X : Finset ℕ
  z : ℕ
  t : ℕ
  g₁ : ℕ
  g₂ : ℕ
  w₁ : ℕ
  w₂ : ℕ
  ε₁ : ℕ
  ε₂ : ℕ

namespace GlueData

variable (D : GlueData)

/-- The edges of `H = G[X]`. -/
def EH : Finset ℕ := D.G.edgesIn D.X

/-- The edges of `J` other than those of `H` and `g₁, g₂`. -/
def qEs : Finset ℕ := (D.J.Es \ D.EH) \ {D.g₁, D.g₂}

/-- The vertices of `M'`. -/
def mVs : Finset ℕ := pVs ∪ (if D.t ∈ D.J.Vs then {10} else ∅)

/-- The edges of `M'`. -/
def mEs : Finset ℕ := pEs ∪ D.qEs.image (· + 17)

/-- The ends of the edges of `M'` (`0` marks a free end). -/
def mEnds (m : ℕ) (i : Fin 2) : ℕ :=
  if m < 17 then
    (if petersen.ends m i ∈ pVs then petersen.ends m i
      else if (m = 4 ∧ D.w₁ = D.t) ∨ (m = 5 ∧ D.w₂ = D.t) then 10 else 0)
  else if D.J.ends (m - 17) i = D.t then 10 else 0

/-- The multipole `M'`. -/
def M' : FinGraph := ⟨D.mVs, D.mEs, D.mEnds⟩

/-- The vertex of `X` at which a free end of `M'` is attached. -/
def tgt (m : ℕ) (i : Fin 2) : ℕ :=
  if m < 17 then (if petersen.ends m i = 1 then D.z else if m = 4 then D.w₁ else D.w₂)
  else D.J.ends (m - 17) i

/-- The vertex of `J⁺` corresponding to a vertex of `J`. -/
def ι (v : ℕ) : ℕ := if v ∈ D.X then tagL v else tagR 10

/-- The ends of the edges of `J⁺`. -/
def jpEnds (a : ℕ) (i : Fin 2) : ℕ :=
  if a % 2 = 0 then tagL (D.G.ends (a / 2) i)
  else if D.mEnds (a / 2) i ∈ D.mVs then tagR (D.mEnds (a / 2) i) else tagL (D.tgt (a / 2) i)

/-- The graph `J⁺`. -/
def Jp : FinGraph :=
  ⟨D.X.image tagL ∪ D.mVs.image tagR, D.EH.image tagL ∪ D.mEs.image tagR, D.jpEnds⟩

end GlueData

open GlueData

/-- What is used about `J`. -/
structure GlueHyp (D : GlueData) : Prop where
  Gcub : D.G.IsCubic
  hX : D.X ⊆ D.G.Vs
  tX : D.t ∉ D.X
  XJ : D.X ⊆ D.J.Vs
  JV : ∀ v ∈ D.J.Vs, v ∈ D.X ∨ v = D.t
  JE : D.EH ⊆ D.J.Es
  Jends : ∀ e ∈ D.EH, ∀ i, D.J.ends e i = D.G.ends e i
  Jcl : D.J.IsClosed
  Jcub : D.J.IsCubic
  Jloop : ∀ e ∈ D.J.Es, D.J.ends e 0 ≠ D.J.ends e 1
  Jbr : Bridgeless D.J
  Jbd : ∀ W ⊆ D.J.Vs, W.Nonempty → W ≠ D.J.Vs → (D.J.bd W).Nonempty
  Jdig : DigonZ D.J D.z
  hz : D.z ∈ D.X
  hzdeg : D.G.degIn D.EH D.z = 1
  g12 : D.g₁ ≠ D.g₂
  g1E : D.g₁ ∈ D.J.Es
  g2E : D.g₂ ∈ D.J.Es
  g1H : D.g₁ ∉ D.EH
  g2H : D.g₂ ∉ D.EH
  jg1 : Joins D.J D.g₁ D.z D.w₁
  jg2 : Joins D.J D.g₂ D.z D.w₂
  atz : ∀ e ∈ D.J.Es, e ∉ D.EH → (∃ i, D.J.ends e i = D.z) → e = D.g₁ ∨ e = D.g₂
  heps : D.t ∈ D.J.Vs → D.ε₁ ∈ D.qEs ∧ D.ε₂ ∈ D.qEs ∧ D.ε₁ ≠ D.ε₂ ∧
    D.J.ends D.ε₁ 0 = D.t ∧ D.J.ends D.ε₂ 0 = D.t

namespace GlueData

variable {D : GlueData}

/-! ## Membership -/

theorem mem_mVs {v : ℕ} : v ∈ D.mVs ↔ v ∈ pVs ∨ (D.t ∈ D.J.Vs ∧ v = 10) := by
  unfold mVs
  split_ifs with h <;> simp [h, or_comm]

theorem ten_not_pVs : (10 : ℕ) ∉ pVs := by decide

theorem zero_not_mVs : (0 : ℕ) ∉ D.mVs := by
  rw [mem_mVs]; simp [pVs]

theorem mem_qEs {b : ℕ} : b ∈ D.qEs ↔ b ∈ D.J.Es ∧ b ∉ D.EH ∧ b ≠ D.g₁ ∧ b ≠ D.g₂ := by
  unfold qEs
  simp [and_assoc]

theorem mem_mEs {m : ℕ} : m ∈ D.mEs ↔ m ∈ pEs ∨ ∃ b ∈ D.qEs, m = b + 17 := by
  unfold mEs
  simp only [mem_union, mem_image]
  constructor
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, rfl⟩

theorem Jp_Vs : D.Jp.Vs = D.X.image tagL ∪ D.mVs.image tagR := rfl
theorem Jp_Es : D.Jp.Es = D.EH.image tagL ∪ D.mEs.image tagR := rfl
theorem Jp_ends : D.Jp.ends = D.jpEnds := rfl

theorem tagL_mem_Jp {x : ℕ} : tagL x ∈ D.Jp.Vs ↔ x ∈ D.X := by
  rw [Jp_Vs, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨y, hy, h⟩ | ⟨y, -, h⟩)
    · rwa [← tagL_inj.mp h]
    · exact absurd h.symm (tagL_ne_tagR _ _)
  · intro h; exact Or.inl ⟨x, h, rfl⟩

theorem tagR_mem_Jp {v : ℕ} : tagR v ∈ D.Jp.Vs ↔ v ∈ D.mVs := by
  rw [Jp_Vs, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨y, -, h⟩ | ⟨y, hy, h⟩)
    · exact absurd h (tagL_ne_tagR _ _)
    · rwa [← tagR_inj.mp h]
  · intro h; exact Or.inr ⟨v, h, rfl⟩

/-! ## Ends -/

theorem jp_L (e : ℕ) (i : Fin 2) : D.jpEnds (tagL e) i = tagL (D.G.ends e i) := by
  unfold jpEnds; rw [ite_eq_left (tagL_mod e), tagL_div]

theorem jp_R (m : ℕ) (i : Fin 2) : D.jpEnds (tagR m) i =
    if D.mEnds m i ∈ D.mVs then tagR (D.mEnds m i) else tagL (D.tgt m i) := by
  unfold jpEnds; rw [ite_eq_right (by rw [tagR_mod]; omega), tagR_div]

theorem jp_R_tagR {m : ℕ} {i : Fin 2} {v : ℕ} (hv : v ∈ D.mVs) :
    D.jpEnds (tagR m) i = tagR v ↔ D.mEnds m i = v := by
  rw [jp_R]
  split_ifs with h
  · exact tagR_inj
  · exact ⟨fun h' ↦ absurd h' (tagL_ne_tagR _ _), fun h' ↦ absurd (h' ▸ hv) h⟩

theorem jp_R_tagL {m : ℕ} {i : Fin 2} {c : ℕ} :
    D.jpEnds (tagR m) i = tagL c ↔ D.mEnds m i ∉ D.mVs ∧ D.tgt m i = c := by
  rw [jp_R]
  split_ifs with h
  · exact ⟨fun h' ↦ absurd h'.symm (tagL_ne_tagR _ _), fun h' ↦ absurd h h'.1⟩
  · rw [tagL_inj]; exact ⟨fun h' ↦ ⟨h, h'⟩, fun h' ↦ h'.2⟩

theorem mEnds_P {m : ℕ} (hm : m ∈ pEs) {i : Fin 2} (hi : petersen.ends m i ∈ pVs) :
    D.mEnds m i = petersen.ends m i := by
  have := pEs_lt hm
  unfold mEnds; rw [ite_eq_left (by omega), ite_eq_left hi]

theorem mEnds_1_0 : D.mEnds 1 0 = 0 := by unfold mEnds; simp [pet_ends_1_0, pVs]
theorem mEnds_6_0 : D.mEnds 6 0 = 0 := by unfold mEnds; simp [pet_ends_6_0, pVs]
theorem mEnds_4_1 : D.mEnds 4 1 = if D.w₁ = D.t then 10 else 0 := by
  unfold mEnds; simp [pet_ends_4_1, pVs]
theorem mEnds_5_0 : D.mEnds 5 0 = if D.w₂ = D.t then 10 else 0 := by
  unfold mEnds; simp [pet_ends_5_0, pVs]
theorem tgt_1_0 : D.tgt 1 0 = D.z := by unfold tgt; simp [pet_ends_1_0]
theorem tgt_6_0 : D.tgt 6 0 = D.z := by unfold tgt; simp [pet_ends_6_0]
theorem tgt_4_1 : D.tgt 4 1 = D.w₁ := by unfold tgt; simp [pet_ends_4_1]
theorem tgt_5_0 : D.tgt 5 0 = D.w₂ := by unfold tgt; simp [pet_ends_5_0]

theorem mEnds_Q {b : ℕ} (i : Fin 2) :
    D.mEnds (b + 17) i = if D.J.ends b i = D.t then 10 else 0 := by
  unfold mEnds; rw [ite_eq_right (by omega), Nat.add_sub_cancel]

theorem tgt_Q {b : ℕ} (i : Fin 2) : D.tgt (b + 17) i = D.J.ends b i := by
  unfold tgt; rw [ite_eq_right (by omega), Nat.add_sub_cancel]

theorem jp_P {m : ℕ} (hm : m ∈ pEs) {i : Fin 2} (hi : petersen.ends m i ∈ pVs) :
    D.jpEnds (tagR m) i = tagR (petersen.ends m i) := by
  rw [jp_R, mEnds_P hm hi, ite_eq_left (mem_mVs.mpr (Or.inl hi))]

theorem jp_1 : D.jpEnds (tagR 1) 0 = tagL D.z := by
  rw [jp_R, mEnds_1_0, ite_eq_right zero_not_mVs, tgt_1_0]

theorem jp_6 : D.jpEnds (tagR 6) 0 = tagL D.z := by
  rw [jp_R, mEnds_6_0, ite_eq_right zero_not_mVs, tgt_6_0]

theorem ι_X {v : ℕ} (hv : v ∈ D.X) : D.ι v = tagL v := ite_eq_left hv

theorem qEs_sub {b : ℕ} (hb : b ∈ D.qEs) : b ∈ D.J.Es := (mem_qEs.mp hb).1


theorem Jp_Es_split : D.Jp.Es =
    (D.EH.image tagL ∪ pEs.image tagR) ∪ D.qEs.image (fun b ↦ tagR (b + 17)) := by
  rw [Jp_Es, mEs, image_union, image_image, union_assoc]
  rfl

theorem Jp_disj1 : Disjoint (D.EH.image tagL) (pEs.image tagR) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨e, -, rfl⟩ := mem_image.mp ha
  obtain ⟨m, -, hm⟩ := mem_image.mp ha'
  exact tagL_ne_tagR _ _ hm.symm

theorem Jp_disj2 : Disjoint (D.EH.image tagL ∪ pEs.image tagR)
    (D.qEs.image (fun b ↦ tagR (b + 17))) := by
  rw [Finset.disjoint_left]
  intro a ha ha'
  obtain ⟨b, -, rfl⟩ := mem_image.mp ha'
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨e, -, he⟩ := mem_image.mp ha
    exact tagL_ne_tagR _ _ he
  · obtain ⟨m, hm, he⟩ := mem_image.mp ha
    have := pEs_lt hm
    rw [tagR_inj] at he
    omega

theorem Jp_deg_split (u : ℕ) : D.Jp.deg u = D.Jp.degIn (D.EH.image tagL) u +
    D.Jp.degIn (pEs.image tagR) u + D.Jp.degIn (D.qEs.image (fun b ↦ tagR (b + 17))) u := by
  unfold deg
  rw [Jp_Es_split, degIn_union_of_disjoint Jp_disj2, degIn_union_of_disjoint Jp_disj1]

theorem Jp_deg_tagR_eq {v : ℕ} (hv : v ∈ D.mVs) : D.Jp.deg (tagR v) = D.M'.deg v := by
  unfold deg
  rw [Jp_Es, degIn_union_of_disjoint]
  · have h1 : D.Jp.degIn (D.EH.image tagL) (tagR v) = 0 := by
      rw [degIn_eq_zero_iff]
      intro a ha i
      obtain ⟨e, -, rfl⟩ := mem_image.mp ha
      rw [Jp_ends, jp_L]
      exact tagL_ne_tagR _ _
    rw [h1, zero_add]
    apply degIn_image_iff (tagR_injOn _)
    intro m _ i
    rw [Jp_ends]
    exact jp_R_tagR hv
  · rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨e, -, rfl⟩ := mem_image.mp ha
    obtain ⟨m, -, hm⟩ := mem_image.mp ha'
    exact tagL_ne_tagR _ _ hm.symm

theorem mem_freeEnds_M' {x : ℕ × Fin 2} :
    x ∈ freeEnds D.M' ↔ x.1 ∈ D.mEs ∧ D.mEnds x.1 x.2 ∉ D.mVs := by
  unfold freeEnds halfEdges
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  rfl


section Hyp

variable (h : GlueHyp D)
include h

theorem ι_t : D.ι D.t = tagR 10 := ite_eq_right h.tX

theorem ι_inj {v v' : ℕ} (hv : v ∈ D.J.Vs) (hv' : v' ∈ D.J.Vs) (heq : D.ι v = D.ι v') :
    v = v' := by
  rcases h.JV v hv with hX | rfl <;> rcases h.JV v' hv' with hX' | rfl
  · rw [ι_X hX, ι_X hX'] at heq; exact tagL_inj.mp heq
  · rw [ι_X hX, ι_t h] at heq; exact absurd heq (tagL_ne_tagR _ _)
  · rw [ι_X hX', ι_t h] at heq; exact absurd heq.symm (tagL_ne_tagR _ _)
  · rfl

theorem ι_inj_iff {v v' : ℕ} (hv : v ∈ D.J.Vs) (hv' : v' ∈ D.J.Vs) : D.ι v = D.ι v' ↔ v = v' :=
  ⟨ι_inj h hv hv', fun h' ↦ h' ▸ rfl⟩

theorem ι_ne_tagR {v : ℕ} (hv : v ∈ D.J.Vs) {u : ℕ} (hu : u ∈ pVs) : D.ι v ≠ tagR u := by
  rcases h.JV v hv with hX | rfl
  · rw [ι_X hX]; exact tagL_ne_tagR _ _
  · rw [ι_t h]; intro h'; rw [tagR_inj] at h'; subst h'; exact ten_not_pVs hu

theorem ι_mem {v : ℕ} (hv : v ∈ D.J.Vs) : D.ι v ∈ D.Jp.Vs := by
  rcases h.JV v hv with hX | rfl
  · rw [ι_X hX]; exact tagL_mem_Jp.mpr hX
  · rw [ι_t h]; exact tagR_mem_Jp.mpr (mem_mVs.mpr (Or.inr ⟨hv, rfl⟩))

theorem tagL_z_eq {v : ℕ} (hv : v ∈ D.J.Vs) : tagL D.z = D.ι v ↔ D.z = v := by
  rw [← ι_X h.hz]; exact ι_inj_iff h (h.XJ h.hz) hv

theorem w₁_mem : D.w₁ ∈ D.J.Vs := by
  obtain ⟨i, -, hi⟩ := h.jg1.idx
  exact hi ▸ h.Jcl _ h.g1E _

theorem w₂_mem : D.w₂ ∈ D.J.Vs := by
  obtain ⟨i, -, hi⟩ := h.jg2.idx
  exact hi ▸ h.Jcl _ h.g2E _

theorem w₁_ne_z : D.w₁ ≠ D.z := by
  obtain ⟨i, hz, hw⟩ := h.jg1.idx
  rw [← hz, ← hw]
  exact ends_rev_ne (h.Jloop _ h.g1E) i

theorem w₂_ne_z : D.w₂ ≠ D.z := by
  obtain ⟨i, hz, hw⟩ := h.jg2.idx
  rw [← hz, ← hw]
  exact ends_rev_ne (h.Jloop _ h.g2E) i

theorem jp_4 : D.jpEnds (tagR 4) 1 = D.ι D.w₁ := by
  rw [jp_R, mEnds_4_1]
  by_cases hw : D.w₁ = D.t
  · rw [ite_eq_left hw, ite_eq_left (mem_mVs.mpr (Or.inr ⟨hw ▸ w₁_mem h, rfl⟩)), hw, ι_t h]
  · rw [ite_eq_right hw, ite_eq_right zero_not_mVs, tgt_4_1]
    rcases h.JV _ (w₁_mem h) with hX | ht
    · rw [ι_X hX]
    · exact absurd ht hw

theorem jp_5 : D.jpEnds (tagR 5) 0 = D.ι D.w₂ := by
  rw [jp_R, mEnds_5_0]
  by_cases hw : D.w₂ = D.t
  · rw [ite_eq_left hw, ite_eq_left (mem_mVs.mpr (Or.inr ⟨hw ▸ w₂_mem h, rfl⟩)), hw, ι_t h]
  · rw [ite_eq_right hw, ite_eq_right zero_not_mVs, tgt_5_0]
    rcases h.JV _ (w₂_mem h) with hX | ht
    · rw [ι_X hX]
    · exact absurd ht hw

theorem jp_EH {e : ℕ} (he : e ∈ D.EH) (i : Fin 2) :
    D.jpEnds (tagL e) i = D.ι (D.J.ends e i) := by
  rw [jp_L, h.Jends e he i, ι_X ((mem_edgesIn.mp he).2 i)]

theorem jp_Q {b : ℕ} (hb : b ∈ D.qEs) (i : Fin 2) :
    D.jpEnds (tagR (b + 17)) i = D.ι (D.J.ends b i) := by
  have hv := h.Jcl b (qEs_sub hb) i
  rw [jp_R, mEnds_Q, tgt_Q]
  by_cases ht : D.J.ends b i = D.t
  · rw [ite_eq_left ht, ite_eq_left (mem_mVs.mpr (Or.inr ⟨ht ▸ hv, rfl⟩)), ht, ι_t h]
  · rw [ite_eq_right ht, ite_eq_right zero_not_mVs]
    rcases h.JV _ hv with hX | ht'
    · rw [ι_X hX]
    · exact absurd ht' ht

/-- The ends of the edges of `F` in `J⁺`. -/
theorem jp_pet_cases {m : ℕ} (hm : m ∈ pEs) (i : Fin 2) :
    (petersen.ends m i ∈ pVs ∧ D.jpEnds (tagR m) i = tagR (petersen.ends m i)) ∨
      (petersen.ends m i = 1 ∧ D.jpEnds (tagR m) i = tagL D.z) ∨
      (petersen.ends m i = 0 ∧ m = 4 ∧ D.jpEnds (tagR m) i = D.ι D.w₁) ∨
      (petersen.ends m i = 0 ∧ m = 5 ∧ D.jpEnds (tagR m) i = D.ι D.w₂) := by
  rcases pet_cases m hm i with hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨hp, jp_P hm hp⟩
  · exact Or.inr (Or.inl ⟨rfl, jp_1⟩)
  · exact Or.inr (Or.inl ⟨rfl, jp_6⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, jp_4 h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, jp_5 h⟩))

/-! ## `J⁺` is closed -/

theorem Jp_closed : D.Jp.IsClosed := by
  intro a ha i
  rw [Jp_ends]
  rcases mem_union.mp ha with ha | ha
  · obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    rw [jp_EH h he]
    exact ι_mem h (h.Jcl e (h.JE he) i)
  · obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
    rcases mem_mEs.mp hm with hm | ⟨b, hb, rfl⟩
    · rcases jp_pet_cases h hm i with ⟨hp, he⟩ | ⟨-, he⟩ | ⟨-, -, he⟩ | ⟨-, -, he⟩ <;> rw [he]
      · exact tagR_mem_Jp.mpr (mem_mVs.mpr (Or.inl hp))
      · exact tagL_mem_Jp.mpr h.hz
      · exact ι_mem h (w₁_mem h)
      · exact ι_mem h (w₂_mem h)
    · rw [jp_Q h hb]
      exact ι_mem h (h.Jcl b (qEs_sub hb) i)

/-! ## Degrees -/

theorem J_Es_split : D.J.Es = (D.EH ∪ {D.g₁, D.g₂}) ∪ D.qEs := by
  ext e
  simp only [mem_union, mem_insert, mem_singleton, mem_qEs]
  constructor
  · intro he
    by_cases h1 : e ∈ D.EH
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : e = D.g₁
      · exact Or.inl (Or.inr (Or.inl h2))
      · by_cases h3 : e = D.g₂
        · exact Or.inl (Or.inr (Or.inr h3))
        · exact Or.inr ⟨he, h1, h2, h3⟩
  · rintro ((h1 | rfl | rfl) | h1)
    · exact h.JE h1
    · exact h.g1E
    · exact h.g2E
    · exact h1.1

theorem J_deg (v : ℕ) : D.J.deg v =
    D.J.degIn D.EH v + D.J.degIn {D.g₁, D.g₂} v + D.J.degIn D.qEs v := by
  unfold deg
  have d1 : Disjoint D.EH {D.g₁, D.g₂} := by
    rw [Finset.disjoint_left]
    intro e he he'
    rw [mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact h.g1H he
    · exact h.g2H he
  have d2 : Disjoint (D.EH ∪ {D.g₁, D.g₂}) D.qEs := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨-, h1, h2, h3⟩ := mem_qEs.mp he'
    rcases mem_union.mp he with he | he
    · exact h1 he
    · rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact h2 rfl
      · exact h3 rfl
  rw [J_Es_split h, degIn_union_of_disjoint d2, degIn_union_of_disjoint d1]

/-- The part of `F` contributes at `ι v` what `g₁, g₂` contribute at `v` in `J`. -/
theorem Jp_degIn_pet {v : ℕ} (hv : v ∈ D.J.Vs) :
    D.Jp.degIn (pEs.image tagR) (D.ι v) = D.J.degIn {D.g₁, D.g₂} v := by
  rw [degIn_eq_sum, Finset.sum_image (tagR_injOn _), degIn_pair _ h.g12, h.jg1.cnt,
    h.jg2.cnt, pEs_eq]
  obtain ⟨n1, n4, n5, n6⟩ := not_mem_pRest
  rw [Finset.sum_insert n1, Finset.sum_insert n4, Finset.sum_insert n5, Finset.sum_insert n6]
  have z0 : ∀ m ∈ pEs, ∀ i, petersen.ends m i ∈ pVs →
      (if D.Jp.ends (tagR m) i = D.ι v then 1 else 0 : ℕ) = 0 := by
    intro m hm i hi
    rw [Jp_ends, jp_P hm hi]
    exact ite_eq_right (fun h' ↦ ι_ne_tagR h hv hi h'.symm)
  have hrest : ∑ m ∈ pRest, ((if D.Jp.ends (tagR m) 0 = D.ι v then 1 else 0) +
      (if D.Jp.ends (tagR m) 1 = D.ι v then 1 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm' : m ∈ pEs := by rw [pEs_eq]; simp [hm]
    rw [z0 m hm' 0 (pet_rest m hm 0), z0 m hm' 1 (pet_rest m hm 1)]
    rfl
  have e1 : (if tagL D.z = D.ι v then 1 else 0 : ℕ) = if D.z = v then 1 else 0 := by
    by_cases hzv : D.z = v
    · rw [ite_eq_left ((tagL_z_eq h hv).mpr hzv), ite_eq_left hzv]
    · rw [ite_eq_right (fun h' ↦ hzv ((tagL_z_eq h hv).mp h')), ite_eq_right hzv]
  have f1 : (if D.Jp.ends (tagR 1) 0 = D.ι v then 1 else 0 : ℕ) = if D.z = v then 1 else 0 := by
    rw [Jp_ends, jp_1]; exact e1
  have f6 : (if D.Jp.ends (tagR 6) 0 = D.ι v then 1 else 0 : ℕ) = if D.z = v then 1 else 0 := by
    rw [Jp_ends, jp_6]; exact e1
  have f4 : (if D.Jp.ends (tagR 4) 1 = D.ι v then 1 else 0 : ℕ) =
      if D.w₁ = v then 1 else 0 := by
    rw [Jp_ends, jp_4 h]; simp only [ι_inj_iff h (w₁_mem h) hv]
  have f5 : (if D.Jp.ends (tagR 5) 0 = D.ι v then 1 else 0 : ℕ) =
      if D.w₂ = v then 1 else 0 := by
    rw [Jp_ends, jp_5 h]; simp only [ι_inj_iff h (w₂_mem h) hv]
  rw [hrest, f1, f6, f4, f5, z0 1 (by decide) 1 (by decide), z0 6 (by decide) 1 (by decide),
    z0 4 (by decide) 0 (by decide), z0 5 (by decide) 1 (by decide)]
  omega

/-- `deg_{J⁺}(ι v) = deg_J(v)`. -/
theorem Jp_deg_ι {v : ℕ} (hv : v ∈ D.J.Vs) : D.Jp.deg (D.ι v) = D.J.deg v := by
  rw [Jp_deg_split, J_deg h, Jp_degIn_pet h hv]
  have h1 : D.Jp.degIn (D.EH.image tagL) (D.ι v) = D.J.degIn D.EH v := by
    apply degIn_image_iff (tagL_injOn _)
    intro e he i
    rw [Jp_ends, jp_EH h he]
    exact ι_inj_iff h (h.Jcl e (h.JE he) i) hv
  have h3 : D.Jp.degIn (D.qEs.image (fun b ↦ tagR (b + 17))) (D.ι v) = D.J.degIn D.qEs v := by
    apply degIn_image_iff (fun _ _ _ _ h' ↦ by have := tagR_inj.mp h'; omega)
    intro b hb i
    rw [Jp_ends, jp_Q h hb]
    exact ι_inj_iff h (h.Jcl b (qEs_sub hb) i) hv
  rw [h1, h3]

/-- At a vertex of `F` the degree is the Petersen degree. -/
theorem Jp_deg_pet {v : ℕ} (hv : v ∈ pVs) : D.Jp.deg (tagR v) = 3 := by
  rw [Jp_deg_split]
  have h1 : D.Jp.degIn (D.EH.image tagL) (tagR v) = 0 := by
    rw [degIn_eq_zero_iff]
    intro a ha i
    obtain ⟨e, -, rfl⟩ := mem_image.mp ha
    rw [Jp_ends, jp_L]
    exact tagL_ne_tagR _ _
  have h3 : D.Jp.degIn (D.qEs.image (fun b ↦ tagR (b + 17))) (tagR v) = 0 := by
    rw [degIn_eq_zero_iff]
    intro a ha i
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    rw [Jp_ends, jp_Q h hb]
    exact ι_ne_tagR h (h.Jcl b (qEs_sub hb) i) hv
  have h2 : D.Jp.degIn (pEs.image tagR) (tagR v) = petersen.degIn pEs v := by
    apply degIn_image_iff (tagR_injOn _)
    intro m hm i
    rw [Jp_ends]
    have hv' := pVs_lt hv
    rcases jp_pet_cases h hm i with ⟨-, he⟩ | ⟨hp, he⟩ | ⟨hp, -, he⟩ | ⟨hp, -, he⟩ <;> rw [he]
    · exact tagR_inj
    · rw [hp]; exact ⟨fun h' ↦ absurd h' (tagL_ne_tagR _ _), fun h' ↦ by omega⟩
    · rw [hp]; exact ⟨fun h' ↦ absurd h' (ι_ne_tagR h (w₁_mem h) hv), fun h' ↦ by omega⟩
    · rw [hp]; exact ⟨fun h' ↦ absurd h' (ι_ne_tagR h (w₂_mem h) hv), fun h' ↦ by omega⟩
  rw [h1, h2, h3, pet_degIn v hv]

theorem Jp_cubic : D.Jp.IsCubic := by
  intro u hu
  rw [Jp_Vs, mem_union] at hu
  rcases hu with hu | hu
  · obtain ⟨c, hc, rfl⟩ := mem_image.mp hu
    rw [← ι_X hc, Jp_deg_ι h (h.XJ hc)]
    exact h.Jcub c (h.XJ hc)
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    rcases mem_mVs.mp hv with hv | ⟨ht, rfl⟩
    · exact Jp_deg_pet h hv
    · rw [← ι_t h, Jp_deg_ι h ht]
      exact h.Jcub _ ht

/-! ## `M'` -/

theorem M'_cubic : D.M'.IsCubic := by
  intro v hv
  rw [← Jp_deg_tagR_eq hv]
  exact Jp_cubic h (tagR v) (tagR_mem_Jp.mpr hv)

/-- A free end of `M'` is attached at a vertex of `X`. -/
theorem tgt_mem {x : ℕ × Fin 2} (hx : x ∈ freeEnds D.M') : D.tgt x.1 x.2 ∈ D.X := by
  rw [mem_freeEnds_M'] at hx
  have ha : tagR x.1 ∈ D.Jp.Es := mem_union_right _ (mem_image_of_mem _ hx.1)
  have := Jp_closed h _ ha x.2
  rw [Jp_ends, jp_R, ite_eq_right hx.2] at this
  exact tagL_mem_Jp.mp this

/-- The free ends of `M'` attached at `c ∈ X` are the half-edges of `J⁺` at `tagL c` on
`tagR`-edges. -/
theorem card_freeEnds_M'_fibre {c : ℕ} (hc : c ∈ D.X) :
    ((freeEnds D.M').filter fun x ↦ D.tgt x.1 x.2 = c).card = 3 - D.G.degIn D.EH c := by
  have hdeg := Jp_cubic h (tagL c) (tagL_mem_Jp.mpr hc)
  unfold deg at hdeg
  rw [Jp_Es, degIn_union_of_disjoint] at hdeg
  · have h1 : D.Jp.degIn (D.EH.image tagL) (tagL c) = D.G.degIn D.EH c := by
      apply degIn_image_iff (tagL_injOn _)
      intro e _ i
      rw [Jp_ends, jp_L]
      exact tagL_inj
    have h2 : D.Jp.degIn (D.mEs.image tagR) (tagL c) =
        ((freeEnds D.M').filter fun x ↦ D.tgt x.1 x.2 = c).card := by
      unfold degIn
      symm
      apply Finset.card_nbij' (fun x ↦ (tagR x.1, x.2)) (fun y ↦ (y.1 / 2, y.2))
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter, mem_freeEnds_M'] at hx
        rw [Finset.mem_coe, mem_halfEdgesIn]
        refine ⟨mem_image_of_mem _ hx.1.1, ?_⟩
        show D.jpEnds (tagR x.1) x.2 = tagL c
        exact jp_R_tagL.mpr ⟨hx.1.2, hx.2⟩
      · rintro ⟨a, j⟩ hy
        rw [Finset.mem_coe, mem_halfEdgesIn] at hy
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hy.1
        rw [Finset.mem_coe, Finset.mem_filter, mem_freeEnds_M']
        have hy2 : D.jpEnds (tagR m) j = tagL c := hy.2
        dsimp only
        rw [tagR_div]
        exact ⟨⟨hm, (jp_R_tagL.mp hy2).1⟩, (jp_R_tagL.mp hy2).2⟩
      · intro x _; simp [tagR_div]
      · rintro ⟨a, j⟩ hy
        rw [Finset.mem_coe, mem_halfEdgesIn] at hy
        obtain ⟨m, -, rfl⟩ := mem_image.mp hy.1
        dsimp only
        rw [tagR_div]
    rw [h1, h2] at hdeg
    omega
  · rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨e, -, rfl⟩ := mem_image.mp ha
    obtain ⟨m, -, hm⟩ := mem_image.mp ha'
    exact tagL_ne_tagR _ _ hm.symm

end Hyp

end GlueData

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
