module

public import GraphPuzzles.PrimitiveSnark.CompletionClosure

@[expose] public section

/-!
# Lemma 3.5: a bridgeless closure whose digons contain `z`

Among the bridgeless closures of `H'` (with a fixed set `A` of added edge labels) take one with
the fewest pairs of parallel edges.  If a digon `{a, b}` avoids `z`, one of its edges, `e`, is
added, some added edge `g` joins `z` to `d ∉ {a, b}`, and with `R = J − e − g` one of
`J₁ = R + az + bd` and `J₂ = R + ad + bz` is a bridgeless closure with fewer parallel pairs
(`digon_step`).  All arguments are in cut form: `ρ(Y)` is the number of edges of `R` leaving `Y`,
and a bridge of `R` is a set `Y` with `ρ(Y) = 1`.

The two cases of the paper:
* *`f` is a bridge of `R` separating `z` from `d`*: there is `Y₀` with `ρ(Y₀) = 1`, `f` leaving
  `Y₀`, and `z`, `d` on different sides; the new edges of `J*` both leave `Y₀`.  A set `Y` with
  `ρ(Y) = 1` and `f` leaving `Y` splits the vertices as `Y₀` does (`same_sep`, the symmetric
  difference of `Y` and `Y₀` is left by no edge of the connected graph `R`).
* otherwise both `J₁` and `J₂` are bridgeless, and `a' ≠ b'` lets us pick one without new
  parallel edges.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

/-! ## Parallel edges -/

/-- Two edges with the same (unordered) ends. -/
def Par (Γ : FinGraph) (e f : ℕ) : Prop :=
  (Γ.ends e 0 = Γ.ends f 0 ∧ Γ.ends e 1 = Γ.ends f 1) ∨
    (Γ.ends e 0 = Γ.ends f 1 ∧ Γ.ends e 1 = Γ.ends f 0)

instance (Γ : FinGraph) (e f : ℕ) : Decidable (Par Γ e f) := by unfold Par; infer_instance

theorem Par.symm {Γ : FinGraph} {e f : ℕ} (h : Par Γ e f) : Par Γ f e := by
  unfold Par at h ⊢; tauto

/-- The ordered pairs of distinct parallel edges. -/
def parPairs (Γ : FinGraph) : Finset (ℕ × ℕ) :=
  (Γ.Es ×ˢ Γ.Es).filter fun p ↦ p.1 ≠ p.2 ∧ Par Γ p.1 p.2

/-- Every digon contains `z`. -/
def DigonZ (Γ : FinGraph) (z : ℕ) : Prop :=
  ∀ e ∈ Γ.Es, ∀ f ∈ Γ.Es, e ≠ f → Par Γ e f → Γ.ends e 0 = z ∨ Γ.ends e 1 = z

/-! ## Finsets with few elements -/

theorem third_of_card_three {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.card = 3) {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : ∃ w ∈ S, w ≠ x ∧ w ≠ y ∧ S = {x, y, w} := by
  have hsub : ({x, y} : Finset α) ⊆ S := by
    intro t ht; rw [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
  have hc : (S \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hS, Finset.card_pair hxy]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have hwS : w ∈ S \ {x, y} := by rw [hw]; exact mem_singleton_self w
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hwS
  refine ⟨w, hwS.1, hwS.2.1, hwS.2.2, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rw [mem_insert, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hwS.1
  · rw [hS, Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hwS.2.1]),
      Finset.card_pair (Ne.symm hwS.2.2)]

theorem eq_or_eq_of_card_le_two {α : Type*} [DecidableEq α] {S : Finset α} (hS : S.card ≤ 2)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : ∀ w ∈ S, w = x ∨ w = y := by
  intro w hw
  by_contra h
  push Not at h
  have : 3 ≤ S.card := by
    have hsub : ({x, y, w} : Finset α) ⊆ S := by
      intro t ht
      rw [mem_insert, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm h.1]),
      Finset.card_pair (Ne.symm h.2)] at this
  omega

theorem eq_of_card_le_one {α : Type*} {S : Finset α} (hS : S.card ≤ 1) {x : α} (hx : x ∈ S) :
    ∀ w ∈ S, w = x := fun w hw ↦ Finset.card_le_one.mp hS w hw x hx

/-! ## Basic facts on closures -/

variable {H : FinGraph} {A : Finset ℕ} {en : ℕ → Fin 2 → ℕ} {z : ℕ}

theorem clos_ends_mem (hH : CloseHyp H z) (hdisj : Disjoint H.Es A) (hcl : IsClosure H A en) :
    ∀ x ∈ (clos H A en).Es, ∀ i, (clos H A en).ends x i ∈ H.Vs := by
  intro x hx i
  rcases mem_union.mp hx with h | h
  · rw [clos_ends_H hdisj h]; exact hH.closed x h i
  · rw [clos_ends_A h]; exact hcl.mem x h i

theorem clos_noloop (hH : CloseHyp H z) (hdisj : Disjoint H.Es A) (hcl : IsClosure H A en) :
    ∀ x ∈ (clos H A en).Es, (clos H A en).ends x 0 ≠ (clos H A en).ends x 1 := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · rw [clos_ends_H hdisj h, clos_ends_H hdisj h]; exact hH.simple.1 x h
  · rw [clos_ends_A h, clos_ends_A h]; exact hcl.noloop x h

theorem clos_bd_nonempty (hH : CloseHyp H z) (hdisj : Disjoint H.Es A) {Y : Finset ℕ}
    (hY : Y ⊆ H.Vs) (hne : Y.Nonempty) (hYV : Y ≠ H.Vs) : ((clos H A en).bd Y).Nonempty := by
  obtain ⟨e, he⟩ := bd_nonempty_of_conn hH.conn hY hne hYV
  refine ⟨e, ?_⟩
  rw [mem_bd] at he ⊢
  refine ⟨mem_union_left _ he.1, ?_⟩
  rw [clos_ends_H hdisj he.1, clos_ends_H hdisj he.1]; exact he.2

theorem clos_halfEdges_A (v : ℕ) :
    (clos H A en).halfEdgesIn A v = (A ×ˢ (univ : Finset (Fin 2))).filter fun h ↦ en h.1 h.2 = v := by
  unfold halfEdgesIn
  apply Finset.filter_congr
  intro h hh
  rw [mem_product] at hh
  rw [clos_ends_A hh.1]

theorem clos_Adeg (hdisj : Disjoint H.Es A) (hcl : IsClosure H A en) {v : ℕ} (hv : v ∈ H.Vs) :
    ((clos H A en).halfEdgesIn A v).card + H.deg v = 3 := by
  have := hcl.cubic v hv
  rw [degIn_add_A hdisj] at this
  rw [clos_halfEdges_A]
  omega

theorem clos_halfEdges_H (hdisj : Disjoint H.Es A) (v : ℕ) :
    (clos H A en).halfEdgesIn H.Es v = H.halfEdgesIn H.Es v := by
  unfold halfEdgesIn
  apply Finset.filter_congr
  intro h hh
  rw [mem_product] at hh
  rw [clos_ends_H hdisj hh.1]

theorem clos_halfEdges_union (v : ℕ) :
    (clos H A en).halfEdgesIn (clos H A en).Es v =
      (clos H A en).halfEdgesIn H.Es v ∪ (clos H A en).halfEdgesIn A v := by
  ext h
  simp only [mem_halfEdgesIn, clos_Es, mem_union]
  tauto

/-! ## Cut counts with two distinguished edges -/

theorem card_bd_two {Γ : FinGraph} {e g : ℕ} (he : e ∈ Γ.Es) (hg : g ∈ Γ.Es) (heg : e ≠ g)
    (Y : Finset ℕ) :
    (Γ.bd Y).card = ((Γ.Es \ {e, g}).filter (Crosses Γ Y)).card +
      (if Crosses Γ Y e then 1 else 0) + (if Crosses Γ Y g then 1 else 0) := by
  have hsub : ({e, g} : Finset ℕ) ⊆ Γ.Es := by
    intro t ht; rw [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
  have hbd : Γ.bd Y = Γ.Es.filter (Crosses Γ Y) := rfl
  rw [hbd, Finset.card_filter, Finset.card_filter, ← Finset.sum_sdiff hsub,
    Finset.sum_pair heg]
  ring

/-- Swapping the ends of the two added edges `e` and `g`. -/
def swapEnds (en : ℕ → Fin 2 → ℕ) (e g u₁ v₁ u₂ v₂ : ℕ) : ℕ → Fin 2 → ℕ :=
  fun x i ↦ if x = e then (if i = 0 then u₁ else v₁) else if x = g then (if i = 0 then u₂ else v₂)
    else en x i

theorem swap_ends_other {e g u₁ v₁ u₂ v₂ x : ℕ} (hxe : x ≠ e) (hxg : x ≠ g) (i : Fin 2) :
    (clos H A (swapEnds en e g u₁ v₁ u₂ v₂)).ends x i = (clos H A en).ends x i := by
  show (if x ∈ A then _ else _) = (if x ∈ A then _ else _)
  simp [swapEnds, hxe, hxg]

theorem swap_ends_e {e g u₁ v₁ u₂ v₂ : ℕ} (he : e ∈ A) (i : Fin 2) :
    (clos H A (swapEnds en e g u₁ v₁ u₂ v₂)).ends e i = if i = 0 then u₁ else v₁ := by
  rw [clos_ends_A he]; simp [swapEnds]

theorem swap_ends_g {e g u₁ v₁ u₂ v₂ : ℕ} (hg : g ∈ A) (heg : e ≠ g) (i : Fin 2) :
    (clos H A (swapEnds en e g u₁ v₁ u₂ v₂)).ends g i = if i = 0 then u₂ else v₂ := by
  rw [clos_ends_A hg]; simp [swapEnds, Ne.symm heg]

theorem filter_R_eq {e g u₁ v₁ u₂ v₂ : ℕ} (Y : Finset ℕ) :
    (((clos H A (swapEnds en e g u₁ v₁ u₂ v₂)).Es \ {e, g}).filter
        (Crosses (clos H A (swapEnds en e g u₁ v₁ u₂ v₂)) Y)) =
      (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)) := by
  apply Finset.filter_congr
  intro x hx
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
  unfold Crosses
  rw [swap_ends_other hx.2.1 hx.2.2, swap_ends_other hx.2.1 hx.2.2]

/-! ## The exchange step -/

/-- An added edge of a digon avoiding `z` (one of the two parallel edges, as `H` is simple). -/
theorem choose_added (hdisj : Disjoint H.Es A) (hH : CloseHyp H z) {e₀ f₀ : ℕ}
    (he₀ : e₀ ∈ (clos H A en).Es) (hf₀ : f₀ ∈ (clos H A en).Es) (hne : e₀ ≠ f₀)
    (hpar : Par (clos H A en) e₀ f₀)
    (hz : ¬ ((clos H A en).ends e₀ 0 = z ∨ (clos H A en).ends e₀ 1 = z)) :
    ∃ e ∈ A, ∃ f ∈ (clos H A en).Es, e ≠ f ∧ Par (clos H A en) e f ∧
      (clos H A en).ends e 0 ≠ z ∧ (clos H A en).ends e 1 ≠ z := by
  push Not at hz
  by_cases hA : e₀ ∈ A
  · exact ⟨e₀, hA, f₀, hf₀, hne, hpar, hz⟩
  · have he₀H : e₀ ∈ H.Es := (mem_union.mp he₀).resolve_right hA
    by_cases hfA : f₀ ∈ A
    · refine ⟨f₀, hfA, e₀, he₀, Ne.symm hne, hpar.symm, ?_⟩
      unfold Par at hpar
      rcases hpar with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [← h0, ← h1]; exact hz
      · rw [← h0, ← h1]; exact ⟨hz.2, hz.1⟩
    · exfalso
      have hf₀H : f₀ ∈ H.Es := (mem_union.mp hf₀).resolve_right hfA
      apply hH.simple.2 e₀ he₀H f₀ hf₀H hne
      unfold Par at hpar
      rwa [clos_ends_H hdisj he₀H, clos_ends_H hdisj he₀H, clos_ends_H hdisj hf₀H,
        clos_ends_H hdisj hf₀H] at hpar

/-- The three half-edges at a vertex of the closure, given two of them. -/
theorem three_half_edges (hcl : IsClosure H A en) {v : ℕ} (hv : v ∈ H.Vs) {x y : ℕ × Fin 2}
    (hx : x ∈ (clos H A en).halfEdgesIn (clos H A en).Es v)
    (hy : y ∈ (clos H A en).halfEdgesIn (clos H A en).Es v) (hxy : x ≠ y) :
    ∃ w ∈ (clos H A en).halfEdgesIn (clos H A en).Es v, w ≠ x ∧ w ≠ y ∧
      (clos H A en).halfEdgesIn (clos H A en).Es v = {x, y, w} :=
  third_of_card_three (hcl.cubic v hv) hx hy hxy

section Ends

variable {Γ : FinGraph} {x : ℕ}

theorem fin2_rev_ne (i : Fin 2) : Fin.rev i ≠ i := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> decide

theorem same_idx (hloop : Γ.ends x 0 ≠ Γ.ends x 1) {i j : Fin 2} {v : ℕ} (hi : Γ.ends x i = v)
    (hj : Γ.ends x j = v) : i = j := by
  rcases fin2_eq_or_rev i j with h | h
  · exact h.symm
  · exfalso
    subst h
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · exact hloop (hi.trans hj.symm)
    · exact hloop (hj.trans hi.symm)

theorem ends_rev_ne (hloop : Γ.ends x 0 ≠ Γ.ends x 1) (i : Fin 2) :
    Γ.ends x (Fin.rev i) ≠ Γ.ends x i := by
  intro h
  have := same_idx hloop h rfl
  exact fin2_rev_ne i this

theorem ends_cases {i : Fin 2} {u v : ℕ} (h1 : Γ.ends x i = u) (h2 : Γ.ends x (Fin.rev i) = v)
    (j : Fin 2) : Γ.ends x j = u ∨ Γ.ends x j = v := by
  rcases fin2_eq_or_rev i j with h | h
  · subst h; exact Or.inl h1
  · subst h; exact Or.inr h2

theorem crosses_of_ends {i : Fin 2} {u v : ℕ} (h1 : Γ.ends x i = u)
    (h2 : Γ.ends x (Fin.rev i) = v) (Y : Finset ℕ) : Crosses Γ Y x ↔ ¬ (u ∈ Y ↔ v ∈ Y) := by
  unfold Crosses
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [h1]; rw [show Fin.rev (0 : Fin 2) = 1 from rfl] at h2; rw [h2]
  · rw [h1]; rw [show Fin.rev (1 : Fin 2) = 0 from rfl] at h2; rw [h2]; tauto

theorem par_iff_ends {Γ' : FinGraph} {y : ℕ} {i : Fin 2} {u v : ℕ} (h1 : Γ.ends x i = u)
    (h2 : Γ.ends x (Fin.rev i) = v) :
    ((Γ.ends x 0 = Γ'.ends y 0 ∧ Γ.ends x 1 = Γ'.ends y 1) ∨
      (Γ.ends x 0 = Γ'.ends y 1 ∧ Γ.ends x 1 = Γ'.ends y 0)) ↔
    ((Γ'.ends y 0 = u ∧ Γ'.ends y 1 = v) ∨ (Γ'.ends y 0 = v ∧ Γ'.ends y 1 = u)) := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [h1]; rw [show Fin.rev (0 : Fin 2) = 1 from rfl] at h2; rw [h2]
    constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp_all
  · rw [h1]; rw [show Fin.rev (1 : Fin 2) = 0 from rfl] at h2; rw [h2]
    constructor <;> rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp_all

end Ends

/-- Sets left by the same edges of a connected edge set `R` split the vertices alike. -/
theorem same_sep {Γ : FinGraph} {V R : Finset ℕ} (hR : ∀ r ∈ R, ∀ i, Γ.ends r i ∈ V)
    (hconn : ∀ W ⊆ V, W.Nonempty → W ≠ V → ∃ r ∈ R, Crosses Γ W r) {Y Y₀ : Finset ℕ}
    (hsame : ∀ r ∈ R, (Crosses Γ Y r ↔ Crosses Γ Y₀ r)) {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    ((u ∈ Y ↔ v ∈ Y) ↔ (u ∈ Y₀ ↔ v ∈ Y₀)) := by
  set W := V.filter fun w ↦ ¬ (w ∈ Y ↔ w ∈ Y₀) with hW
  by_cases hW0 : W = ∅
  · have hu' : u ∉ W := by rw [hW0]; simp
    have hv' : v ∉ W := by rw [hW0]; simp
    simp only [hW, mem_filter, hu, hv, true_and, not_not] at hu' hv'
    tauto
  by_cases hWV : W = V
  · have hu' : u ∈ W := hWV ▸ hu
    have hv' : v ∈ W := hWV ▸ hv
    simp only [hW, mem_filter] at hu' hv'
    tauto
  exfalso
  obtain ⟨r, hr, hcr⟩ := hconn W (filter_subset _ _) (Finset.ne_empty_iff_nonempty.mp hW0) hWV
  have h := hsame r hr
  have h0 := hR r hr 0
  have h1 := hR r hr 1
  unfold Crosses at hcr h
  simp only [hW, mem_filter, h0, h1, true_and] at hcr
  tauto

theorem four_le_card {α : Type*} [DecidableEq α] {S : Finset α} {x₁ x₂ x₃ x₄ : α}
    (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (h₃ : x₃ ∈ S) (h₄ : x₄ ∈ S) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : 4 ≤ S.card := by
  have hsub : ({x₁, x₂, x₃, x₄} : Finset α) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34] at this

/-- The added edge `g` at `z` whose other end avoids the digon `{a, b}`. -/
theorem exists_g (hH : CloseHyp H z) (hdisj : Disjoint H.Es A) (hcl : IsClosure H A en)
    {e f a b : ℕ} (heA : e ∈ A) (hf : f ∈ (clos H A en).Es) (hef : e ≠ f)
    (hea : (clos H A en).ends e 0 = a) (heb : (clos H A en).ends e 1 = b) {ia : Fin 2}
    (hfa : (clos H A en).ends f ia = a) (hfb : (clos H A en).ends f (Fin.rev ia) = b)
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ g ∈ A, ∃ ig : Fin 2, (clos H A en).ends g ig = z ∧
      (clos H A en).ends g (Fin.rev ig) ≠ a ∧ (clos H A en).ends g (Fin.rev ig) ≠ b := by
  set J := clos H A en with hJ
  have hJloop := clos_noloop hH hdisj hcl
  have hJmem := clos_ends_mem hH hdisj hcl
  have he : e ∈ J.Es := mem_union_right _ heA
  have haV : a ∈ H.Vs := hea ▸ hJmem e he 0
  have hbV : b ∈ H.Vs := heb ▸ hJmem e he 1
  have hAz : (J.halfEdgesIn A z).card = 2 := by
    have h3 : (J.halfEdgesIn A z).card + H.deg z = 3 := clos_Adeg hdisj hcl hH.hz
    rw [hH.deg_z] at h3; omega
  obtain ⟨⟨g₁, i₁⟩, ⟨g₂, i₂⟩, hp12, hAzset⟩ := Finset.card_eq_two.mp hAz
  have hm₁ : (g₁, i₁) ∈ J.halfEdgesIn A z := by rw [hAzset]; simp
  have hm₂ : (g₂, i₂) ∈ J.halfEdgesIn A z := by rw [hAzset]; simp
  obtain ⟨hg₁A, hg₁z⟩ := mem_halfEdgesIn.mp hm₁
  obtain ⟨hg₂A, hg₂z⟩ := mem_halfEdgesIn.mp hm₂
  simp only at hg₁z hg₂z hg₁A hg₂A
  have hg₁ : g₁ ∈ J.Es := mem_union_right _ hg₁A
  have hg₂ : g₂ ∈ J.Es := mem_union_right _ hg₂A
  have hg12 : g₁ ≠ g₂ := by
    rintro rfl
    have := same_idx (hJloop g₁ hg₁) hg₁z hg₂z
    exact hp12 (by rw [this])
  have hnot_e : ∀ g i, J.ends g i = z → g ≠ e := by
    rintro g i hgz rfl
    rcases ends_cases hea heb i with h | h
    · exact hza (hgz.symm.trans h)
    · exact hzb (hgz.symm.trans h)
  have hnot_f : ∀ g i, J.ends g i = z → g ≠ f := by
    rintro g i hgz rfl
    rcases ends_cases hfa hfb i with h | h
    · exact hza (hgz.symm.trans h)
    · exact hzb (hgz.symm.trans h)
  by_contra hall
  push Not at hall
  have hd₁ : J.ends g₁ (Fin.rev i₁) = a ∨ J.ends g₁ (Fin.rev i₁) = b := by
    by_cases h : J.ends g₁ (Fin.rev i₁) = a
    · exact Or.inl h
    · exact Or.inr (hall g₁ hg₁A i₁ hg₁z h)
  have hd₂ : J.ends g₂ (Fin.rev i₂) = a ∨ J.ends g₂ (Fin.rev i₂) = b := by
    by_cases h : J.ends g₂ (Fin.rev i₂) = a
    · exact Or.inl h
    · exact Or.inr (hall g₂ hg₂A i₂ hg₂z h)
  -- the added half-edges at `a` and `b`
  set T := J.halfEdgesIn A a ∪ J.halfEdgesIn A b with hT
  have hTdisj : Disjoint (J.halfEdgesIn A a) (J.halfEdgesIn A b) := by
    rw [Finset.disjoint_left]
    intro h h₁ h₂
    exact hab ((mem_halfEdgesIn.mp h₁).2.symm.trans (mem_halfEdgesIn.mp h₂).2)
  have hTcard : T.card + H.deg a + H.deg b = 6 := by
    rw [hT, Finset.card_union_of_disjoint hTdisj]
    have h1 : (J.halfEdgesIn A a).card + H.deg a = 3 := clos_Adeg hdisj hcl haV
    have h2 : (J.halfEdgesIn A b).card + H.deg b = 3 := clos_Adeg hdisj hcl hbV
    omega
  have hmemT : ∀ g i, g ∈ A → (J.ends g i = a ∨ J.ends g i = b) → (g, i) ∈ T := by
    intro g i hg h
    rw [hT, mem_union]
    rcases h with h | h
    · exact Or.inl (mem_halfEdgesIn.mpr ⟨hg, h⟩)
    · exact Or.inr (mem_halfEdgesIn.mpr ⟨hg, h⟩)
  have h4 : 4 ≤ T.card := by
    refine four_le_card (x₁ := (e, 0)) (x₂ := (e, 1)) (x₃ := (g₁, Fin.rev i₁))
      (x₄ := (g₂, Fin.rev i₂)) (hmemT e 0 heA (Or.inl hea)) (hmemT e 1 heA (Or.inr heb))
      (hmemT g₁ _ hg₁A hd₁) (hmemT g₂ _ hg₂A hd₂) (by simp) ?_ ?_ ?_ ?_ ?_
    · intro h; exact hnot_e g₁ i₁ hg₁z (congrArg Prod.fst h).symm
    · intro h; exact hnot_e g₂ i₂ hg₂z (congrArg Prod.fst h).symm
    · intro h; exact hnot_e g₁ i₁ hg₁z (congrArg Prod.fst h).symm
    · intro h; exact hnot_e g₂ i₂ hg₂z (congrArg Prod.fst h).symm
    · intro h; exact hg12 (congrArg Prod.fst h)
  have hda := hH.deg_pos a haV
  have hdb := hH.deg_pos b hbV
  by_cases hfA : f ∈ A
  · -- six added half-edges at `a` and `b`
    have hmf₁ := hmemT f ia hfA (Or.inl hfa)
    have hmf₂ := hmemT f (Fin.rev ia) hfA (Or.inr hfb)
    have hsub : ({(e, 0), (e, 1), (g₁, Fin.rev i₁), (g₂, Fin.rev i₂), (f, ia), (f, Fin.rev ia)} :
        Finset (ℕ × Fin 2)) ⊆ T := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmemT e 0 heA (Or.inl hea)
      · exact hmemT e 1 heA (Or.inr heb)
      · exact hmemT g₁ _ hg₁A hd₁
      · exact hmemT g₂ _ hg₂A hd₂
      · exact hmf₁
      · exact hmf₂
    have := Finset.card_le_card hsub
    have hne1 := hnot_e g₁ i₁ hg₁z
    have hne2 := hnot_e g₂ i₂ hg₂z
    have hnf1 := hnot_f g₁ i₁ hg₁z
    have hnf2 := hnot_f g₂ i₂ hg₂z
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne1, Ne.symm hne2, hef]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hne1, Ne.symm hne2, hef]),
      Finset.card_insert_of_notMem (by simp [hg12, hnf1]),
      Finset.card_insert_of_notMem (by simp [hnf2]),
      Finset.card_pair (by simp [Ne.symm (fin2_rev_ne ia)])] at this
    omega
  · -- `a` and `b` are leaves of `H` forming a component
    have hfH : f ∈ H.Es := (mem_union.mp hf).resolve_right hfA
    have hda1 : H.deg a = 1 := by omega
    have hdb1 : H.deg b = 1 := by omega
    have hfaH : H.ends f ia = a := by rw [← clos_ends_H hdisj hfH]; exact hfa
    have hfbH : H.ends f (Fin.rev ia) = b := by rw [← clos_ends_H hdisj hfH]; exact hfb
    have honly : ∀ v ∈ ({a, b} : Finset ℕ), ∀ x ∈ H.halfEdgesIn H.Es v, x.1 = f := by
      intro v hv x hx
      rw [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · have h1 : (H.halfEdgesIn H.Es v).card ≤ 1 := by unfold deg degIn at hda1; omega
        rw [eq_of_card_le_one h1
          (mem_halfEdgesIn.mpr ⟨hfH, hfaH⟩ : (f, ia) ∈ H.halfEdgesIn H.Es v) x hx]
      · have h1 : (H.halfEdgesIn H.Es v).card ≤ 1 := by unfold deg degIn at hdb1; omega
        rw [eq_of_card_le_one h1
          (mem_halfEdgesIn.mpr ⟨hfH, hfbH⟩ : (f, Fin.rev ia) ∈ H.halfEdgesIn H.Es v) x hx]
    have hbd : H.bd {a, b} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨i, hi, hi'⟩ := bd_side hx
      have hx1 := honly _ hi (x, i) (mem_halfEdgesIn.mpr ⟨(mem_bd.mp hx).1, rfl⟩)
      simp only at hx1
      subst hx1
      apply hi'
      rcases ends_cases hfaH hfbH (Fin.rev i) with h | h <;> rw [h] <;> simp
    have hsub : ({a, b} : Finset ℕ) ⊆ H.Vs := by
      intro t ht; rw [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    have := bd_nonempty_of_conn hH.conn hsub (insert_nonempty a {b}) (fun h ↦ by
      have hz := hH.hz; rw [← h, mem_insert, mem_singleton] at hz
      rcases hz with h | h; exacts [hza h, hzb h])
    rw [hbd] at this
    exact Finset.not_nonempty_empty this

/-! ## Edges joining two given vertices -/

/-- The edge `r` joins `u` and `v`. -/
def Joins (Γ : FinGraph) (r u v : ℕ) : Prop :=
  (Γ.ends r 0 = u ∧ Γ.ends r 1 = v) ∨ (Γ.ends r 0 = v ∧ Γ.ends r 1 = u)

section Joins

variable {Γ Γ' : FinGraph} {r u v w : ℕ}

theorem joins_of_idx {i : Fin 2} (h1 : Γ.ends r i = u) (h2 : Γ.ends r (Fin.rev i) = v) :
    Joins Γ r u v := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩

theorem Joins.symm (h : Joins Γ r u v) : Joins Γ r v u := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1⟩

theorem Joins.idx (h : Joins Γ r u v) : ∃ i, Γ.ends r i = u ∧ Γ.ends r (Fin.rev i) = v := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨0, h0, h1⟩
  · exact ⟨1, h1, h0⟩

theorem Joins.ends_cases (h : Joins Γ r u v) (j : Fin 2) : Γ.ends r j = u ∨ Γ.ends r j = v := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hj with rfl | rfl
  · exact Or.inl h0
  · exact Or.inr h1
  · exact Or.inr h0
  · exact Or.inl h1

theorem Joins.crosses (h : Joins Γ r u v) (Y : Finset ℕ) :
    Crosses Γ Y r ↔ ¬ (u ∈ Y ↔ v ∈ Y) := by
  unfold Crosses
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exact not_congr Iff.comm

theorem Joins.unique (h : Joins Γ r u v) (h' : Joins Γ r u w) : v = w := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h' with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;> omega

theorem Joins.congr (h : ∀ i, Γ'.ends r i = Γ.ends r i) : Joins Γ' r u v ↔ Joins Γ r u v := by
  unfold Joins; rw [h, h]

theorem Joins.cnt (h : Joins Γ r u v) (w : ℕ) :
    ((if Γ.ends r 0 = w then 1 else 0) + (if Γ.ends r 1 = w then 1 else 0) : ℕ) =
      (if u = w then 1 else 0) + (if v = w then 1 else 0) := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1]; exact add_comm _ _

theorem par_iff_joins {e f : ℕ} : Par Γ e f ↔ Joins Γ f (Γ.ends e 0) (Γ.ends e 1) := by
  unfold Par Joins
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl ⟨h0.symm, h1.symm⟩
    · exact Or.inr ⟨h1.symm, h0.symm⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl ⟨h0.symm, h1.symm⟩
    · exact Or.inr ⟨h1.symm, h0.symm⟩

end Joins

theorem iff_of_not_iff_not {p q s : Prop} (h1 : ¬ (p ↔ q)) (h2 : ¬ (p ↔ s)) : (q ↔ s) := by
  tauto

theorem triv_iff {V Y : Finset ℕ} (hY : Y ⊆ V) (hnt : ¬ (Y.Nonempty ∧ Y ≠ V)) {u v : ℕ}
    (hu : u ∈ V) (hv : v ∈ V) : (u ∈ Y ↔ v ∈ Y) := by
  by_cases hne : Y.Nonempty
  · have : Y = V := by
      by_contra h
      exact hnt ⟨hne, h⟩
    subst this
    exact ⟨fun _ ↦ hv, fun _ ↦ hu⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

theorem filter_crosses_triv {Γ : FinGraph} {V Y R : Finset ℕ}
    (hR : ∀ r ∈ R, ∀ i, Γ.ends r i ∈ V) (hY : Y ⊆ V) (hnt : ¬ (Y.Nonempty ∧ Y ≠ V)) :
    (R.filter (Crosses Γ Y)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr hcr
  exact hcr (triv_iff hY hnt (hR r hr 0) (hR r hr 1))

/-- The exchange: replacing the added edges `e = ab`, `g` by `ax`, `by` (same multiset of ends)
gives a bridgeless closure with fewer parallel pairs, provided no set with one `R`-edge leaving
it separates neither new edge, and no edge of `R` is parallel to a new edge. -/
theorem exchange_closure (hH : CloseHyp H z) (hdisj : Disjoint H.Es A) (hcl : IsClosure H A en)
    {e g f a b x y : ℕ} (heA : e ∈ A) (hgA : g ∈ A) (hge : g ≠ e)
    (hf : f ∈ (clos H A en).Es) (hfe : f ≠ e) (hfg : f ≠ g) (hpar : Par (clos H A en) e f)
    (haV : a ∈ H.Vs) (hbV : b ∈ H.Vs) (hxV : x ∈ H.Vs) (hyV : y ∈ H.Vs)
    (hab : a ≠ b) (hxa : x ≠ a) (hya : y ≠ a) (hyb : y ≠ b)
    (hmulti : ∀ w, ((if (clos H A en).ends e 0 = w then 1 else 0) + (if (clos H A en).ends e 1 = w then 1 else 0) +
        ((if (clos H A en).ends g 0 = w then 1 else 0) + (if (clos H A en).ends g 1 = w then 1 else 0)) : ℕ) =
        (if a = w then 1 else 0) + (if x = w then 1 else 0) +
          ((if b = w then 1 else 0) + (if y = w then 1 else 0)))
    (hRconn : ∀ Y ⊆ H.Vs, Y.Nonempty → Y ≠ H.Vs →
        1 ≤ (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card)
    (hbr' : ∀ Y ⊆ H.Vs, (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card = 1 →
        (a ∈ Y ↔ x ∈ Y) → (b ∈ Y ↔ y ∈ Y) → False)
    (hpar' : ∀ r ∈ (clos H A en).Es \ {e, g}, ¬ Joins (clos H A en) r a x ∧ ¬ Joins (clos H A en) r b y) :
    ∃ en', IsClosure H A en' ∧ Bridgeless (clos H A en') ∧
      (parPairs (clos H A en')).card < (parPairs (clos H A en)).card := by
  have hJmem := clos_ends_mem hH hdisj hcl
  have he0 : (clos H A (swapEnds en e g a x b y)).ends e 0 = a := by rw [swap_ends_e heA]; simp
  have he1 : (clos H A (swapEnds en e g a x b y)).ends e 1 = x := by rw [swap_ends_e heA]; simp
  have hg0 : (clos H A (swapEnds en e g a x b y)).ends g 0 = b := by rw [swap_ends_g hgA (Ne.symm hge)]; simp
  have hg1 : (clos H A (swapEnds en e g a x b y)).ends g 1 = y := by rw [swap_ends_g hgA (Ne.symm hge)]; simp
  have hJo : ∀ r, r ≠ e → r ≠ g → ∀ i, (clos H A (swapEnds en e g a x b y)).ends r i = (clos H A en).ends r i :=
    fun r h1 h2 i ↦ swap_ends_other h1 h2 i
  have hJe' : Joins (clos H A (swapEnds en e g a x b y)) e a x := Or.inl ⟨he0, he1⟩
  have hJg' : Joins (clos H A (swapEnds en e g a x b y)) g b y := Or.inl ⟨hg0, hg1⟩
  have heJ : e ∈ (clos H A en).Es := mem_union_right _ heA
  have hgJ : g ∈ (clos H A en).Es := mem_union_right _ hgA
  have hsub : ({e, g} : Finset ℕ) ⊆ (clos H A en).Es := by
    intro t ht
    rw [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact heJ
    · exact hgJ
  have hRmem : ∀ r ∈ (clos H A en).Es \ {e, g}, ∀ i, (clos H A en).ends r i ∈ H.Vs :=
    fun r hr i ↦ hJmem r (mem_sdiff.mp hr).1 i
  have hcard' : ∀ Y, ((clos H A (swapEnds en e g a x b y)).bd Y).card = (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card +
      (if Crosses (clos H A (swapEnds en e g a x b y)) Y e then 1 else 0) + (if Crosses (clos H A (swapEnds en e g a x b y)) Y g then 1 else 0) := by
    intro Y
    rw [card_bd_two (Γ := (clos H A (swapEnds en e g a x b y))) heJ hgJ (Ne.symm hge) Y, filter_R_eq]
  refine ⟨swapEnds en e g a x b y, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- ends in `H.Vs`
    intro a₀ ha₀ i
    rw [← clos_ends_A (H := H) (en := swapEnds en e g a x b y) ha₀ i]
    by_cases h1 : a₀ = e
    · rw [h1, swap_ends_e heA]; split_ifs <;> assumption
    · by_cases h2 : a₀ = g
      · rw [h2, swap_ends_g hgA (Ne.symm hge)]; split_ifs <;> assumption
      · rw [hJo a₀ h1 h2, clos_ends_A ha₀]; exact hcl.mem a₀ ha₀ i
  · -- no loops
    intro a₀ ha₀
    rw [← clos_ends_A (H := H) (en := swapEnds en e g a x b y) ha₀ 0,
      ← clos_ends_A (H := H) (en := swapEnds en e g a x b y) ha₀ 1]
    by_cases h1 : a₀ = e
    · rw [h1, he0, he1]; exact Ne.symm hxa
    · by_cases h2 : a₀ = g
      · rw [h2, hg0, hg1]; exact Ne.symm hyb
      · rw [hJo a₀ h1 h2, hJo a₀ h1 h2, clos_ends_A ha₀, clos_ends_A ha₀]
        exact hcl.noloop a₀ ha₀
  · -- cubic
    intro v hv
    have hJv : (clos H A en).deg v = 3 := hcl.cubic v hv
    show (clos H A (swapEnds en e g a x b y)).degIn (clos H A en).Es v = 3
    unfold deg at hJv
    rw [degIn_eq_sum, ← Finset.sum_sdiff hsub, Finset.sum_pair (Ne.symm hge)] at hJv
    rw [degIn_eq_sum, ← Finset.sum_sdiff hsub, Finset.sum_pair (Ne.symm hge)]
    have hRsum : ∑ r ∈ (clos H A en).Es \ {e, g}, ((if (clos H A (swapEnds en e g a x b y)).ends r 0 = v then 1 else 0) +
        (if (clos H A (swapEnds en e g a x b y)).ends r 1 = v then 1 else 0)) =
        ∑ r ∈ (clos H A en).Es \ {e, g}, ((if (clos H A en).ends r 0 = v then 1 else 0) +
        (if (clos H A en).ends r 1 = v then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hr
      rw [hJo r hr.2.1 hr.2.2, hJo r hr.2.1 hr.2.2]
    rw [hRsum, hJe'.cnt v, hJg'.cnt v]
    have := hmulti v
    omega
  · -- bridgeless
    intro Y hY hY1
    have hY' : Y ⊆ H.Vs := hY
    rw [hcard'] at hY1
    have hc1 := hJe'.crosses Y
    have hc2 := hJg'.crosses Y
    by_cases hnt : Y.Nonempty ∧ Y ≠ H.Vs
    · have h1 := hRconn Y hY' hnt.1 hnt.2
      by_cases c1 : Crosses (clos H A (swapEnds en e g a x b y)) Y e <;> by_cases c2 : Crosses (clos H A (swapEnds en e g a x b y)) Y g
      · rw [ite_eq_left c1, ite_eq_left c2] at hY1; omega
      · rw [ite_eq_left c1, ite_eq_right c2] at hY1; omega
      · rw [ite_eq_right c1, ite_eq_left c2] at hY1; omega
      · rw [ite_eq_right c1, ite_eq_right c2] at hY1
        exact hbr' Y hY' (by omega) (not_not.mp fun h ↦ c1 (hc1.mpr h))
          (not_not.mp fun h ↦ c2 (hc2.mpr h))
    · have hρ := filter_crosses_triv hRmem hY' hnt
      have t1 : ¬ Crosses (clos H A (swapEnds en e g a x b y)) Y e := fun h ↦ (hc1.mp h) (triv_iff hY' hnt haV hxV)
      have t2 : ¬ Crosses (clos H A (swapEnds en e g a x b y)) Y g := fun h ↦ (hc2.mp h) (triv_iff hY' hnt hbV hyV)
      rw [hρ, ite_eq_right t1, ite_eq_right t2] at hY1
      omega
  · -- fewer parallel pairs
    have hnoeg : ¬ Par (clos H A (swapEnds en e g a x b y)) e g := by
      rw [par_iff_joins, he0, he1]
      intro h
      unfold Joins at h
      rw [hg0, hg1] at h
      rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hab h1.symm
      · exact hya h2
    have hnoR : ∀ r ∈ (clos H A en).Es \ {e, g}, ¬ Par (clos H A (swapEnds en e g a x b y)) e r ∧ ¬ Par (clos H A (swapEnds en e g a x b y)) g r := by
      intro r hr
      have hr' := hr
      rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hr'
      have hcg : ∀ i, (clos H A (swapEnds en e g a x b y)).ends r i = (clos H A en).ends r i := hJo r hr'.2.1 hr'.2.2
      rw [par_iff_joins, par_iff_joins, he0, he1, hg0, hg1, Joins.congr hcg, Joins.congr hcg]
      exact hpar' r hr
    have hRof : ∀ u ∈ (clos H A en).Es, u ≠ e → u ≠ g → u ∈ (clos H A en).Es \ {e, g} := by
      intro u hu h1 h2
      rw [mem_sdiff, mem_insert, mem_singleton, not_or]
      exact ⟨hu, h1, h2⟩
    have key : ∀ u w, u ∈ (clos H A en).Es → w ∈ (clos H A en).Es → u ≠ w → Par (clos H A (swapEnds en e g a x b y)) u w → u ∈ (clos H A en).Es \ {e, g} := by
      intro u w hu hw huw hpw
      refine hRof u hu ?_ ?_
      · rintro rfl
        by_cases hwg : w = g
        · rw [hwg] at hpw; exact hnoeg hpw
        · exact (hnoR w (hRof w hw (Ne.symm huw) hwg)).1 hpw
      · rintro rfl
        by_cases hwe : w = e
        · rw [hwe] at hpw; exact hnoeg hpw.symm
        · exact (hnoR w (hRof w hw hwe (Ne.symm huw))).2 hpw
    have hsubP : parPairs (clos H A (swapEnds en e g a x b y)) ⊆ (parPairs (clos H A en)).erase (e, f) := by
      intro p hp
      rw [parPairs, mem_filter, mem_product] at hp
      obtain ⟨⟨h1, h2⟩, hne, hpp⟩ := hp
      have hp1 := key _ _ h1 h2 hne hpp
      have hp2 := key _ _ h2 h1 (Ne.symm hne) hpp.symm
      rw [mem_erase]
      refine ⟨fun h ↦ ?_, ?_⟩
      · rw [h] at hp1
        rw [mem_sdiff, mem_insert] at hp1
        exact hp1.2 (Or.inl rfl)
      · rw [parPairs, mem_filter, mem_product]
        refine ⟨⟨h1, h2⟩, hne, ?_⟩
        rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hp1 hp2
        unfold Par at hpp ⊢
        rw [hJo _ hp1.2.1 hp1.2.2, hJo _ hp1.2.1 hp1.2.2, hJo _ hp2.2.1 hp2.2.2,
          hJo _ hp2.2.1 hp2.2.2] at hpp
        exact hpp
    have hmem : (e, f) ∈ parPairs (clos H A en) := by
      rw [parPairs, mem_filter, mem_product]
      exact ⟨⟨heJ, hf⟩, Ne.symm hfe, hpar⟩
    calc (parPairs (clos H A (swapEnds en e g a x b y))).card ≤ ((parPairs (clos H A en)).erase (e, f)).card := Finset.card_le_card hsubP
      _ < (parPairs (clos H A en)).card := Finset.card_erase_lt_of_mem hmem

/-- The further neighbours `a'`, `b'` of a digon `{a, b}` are distinct (the closure is
bridgeless), and they are the only other neighbours of `a` and `b`. -/
theorem digon_neighbours (hH : CloseHyp H z) (hdisj : Disjoint H.Es A) (hcl : IsClosure H A en)
    (hbr : Bridgeless (clos H A en)) {e f a b : ℕ} (he : e ∈ (clos H A en).Es) (hf : f ∈ (clos H A en).Es) (hef : e ≠ f)
    (hJe : Joins (clos H A en) e a b) (hJf : Joins (clos H A en) f a b) (haV : a ∈ H.Vs) (hbV : b ∈ H.Vs)
    (hab : a ≠ b) :
    ∃ a' b', a' ≠ b' ∧ (∀ r ∈ (clos H A en).Es, r ≠ e → ∀ x, Joins (clos H A en) r a x → x ≠ b → x = a') ∧
      (∀ r ∈ (clos H A en).Es, r ≠ e → ∀ y, Joins (clos H A en) r b y → y ≠ a → y = b') := by
  have hJmem := clos_ends_mem hH hdisj hcl
  have hJloop := clos_noloop hH hdisj hcl
  obtain ⟨i₁, hea, heb⟩ := hJe.idx
  obtain ⟨ia, hfa, hfb⟩ := hJf.idx
  have hea' : (e, i₁) ∈ (clos H A en).halfEdgesIn (clos H A en).Es a := mem_halfEdgesIn.mpr ⟨he, hea⟩
  have heb' : (e, Fin.rev i₁) ∈ (clos H A en).halfEdgesIn (clos H A en).Es b := mem_halfEdgesIn.mpr ⟨he, heb⟩
  have hfa' : (f, ia) ∈ (clos H A en).halfEdgesIn (clos H A en).Es a := mem_halfEdgesIn.mpr ⟨hf, hfa⟩
  have hfb' : (f, Fin.rev ia) ∈ (clos H A en).halfEdgesIn (clos H A en).Es b := mem_halfEdgesIn.mpr ⟨hf, hfb⟩
  obtain ⟨⟨pa, ja⟩, hha, hpa1, hpa2, hsetA⟩ :=
    three_half_edges hcl haV hea' hfa' (fun h ↦ hef (congrArg Prod.fst h))
  obtain ⟨⟨pb, jb⟩, hhb, hpb1, hpb2, hsetB⟩ :=
    three_half_edges hcl hbV heb' hfb' (fun h ↦ hef (congrArg Prod.fst h))
  obtain ⟨hpaE, hpa⟩ := mem_halfEdgesIn.mp hha
  obtain ⟨hpbE, hpb⟩ := mem_halfEdgesIn.mp hhb
  simp only at hpa hpb hpaE hpbE
  obtain ⟨a', ha'⟩ : ∃ a', (clos H A en).ends pa (Fin.rev ja) = a' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', (clos H A en).ends pb (Fin.rev jb) = b' := ⟨_, rfl⟩
  have hnbA : ∀ r ∈ (clos H A en).Es, r ≠ e → ∀ x, Joins (clos H A en) r a x → x ≠ b → x = a' := by
    intro r hr hre x hj hxb
    obtain ⟨i, hi, hi'⟩ := hj.idx
    have hmem : (r, i) ∈ (clos H A en).halfEdgesIn (clos H A en).Es a := mem_halfEdgesIn.mpr ⟨hr, hi⟩
    rw [hsetA, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd (congrArg Prod.fst h) hre
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2] at hi'
      exact absurd (hi'.symm.trans hfb) hxb
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2] at hi'
      exact hi'.symm.trans ha'
  have hnbB : ∀ r ∈ (clos H A en).Es, r ≠ e → ∀ y, Joins (clos H A en) r b y → y ≠ a → y = b' := by
    intro r hr hre y hj hya
    obtain ⟨i, hi, hi'⟩ := hj.idx
    have hmem : (r, i) ∈ (clos H A en).halfEdgesIn (clos H A en).Es b := mem_halfEdgesIn.mpr ⟨hr, hi⟩
    rw [hsetB, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd (congrArg Prod.fst h) hre
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2, Fin.rev_rev] at hi'
      exact absurd (hi'.symm.trans hfa) hya
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2] at hi'
      exact hi'.symm.trans hb'
  refine ⟨a', b', ?_, hnbA, hnbB⟩
  have hpae : pa ≠ e := by
    intro h
    rw [h] at hpa
    exact hpa1 (by rw [h, same_idx (hJloop _ he) hpa hea])
  have hpaf : pa ≠ f := by
    intro h
    rw [h] at hpa
    exact hpa2 (by rw [h, same_idx (hJloop _ hf) hpa hfa])
  have hpbe : pb ≠ e := by
    intro h
    rw [h] at hpb
    exact hpb1 (by rw [h, same_idx (hJloop _ he) hpb heb])
  have hpbf : pb ≠ f := by
    intro h
    rw [h] at hpb
    exact hpb2 (by rw [h, same_idx (hJloop _ hf) hpb hfb])
  have ha'a : a' ≠ a := by rw [← ha', ← hpa]; exact ends_rev_ne (hJloop _ hpaE) ja
  have hb'b : b' ≠ b := by rw [← hb', ← hpb]; exact ends_rev_ne (hJloop _ hpbE) jb
  intro hc
  have ha'b : a' ≠ b := hc ▸ hb'b
  have hJpa : Joins (clos H A en) pa a a' := joins_of_idx hpa ha'
  have hJpb : Joins (clos H A en) pb b a' := joins_of_idx hpb (hb'.trans hc.symm)
  have hpab : pa ≠ pb := by
    intro h
    rw [← h] at hpb
    rcases hJpa.ends_cases jb with h' | h'
    · exact hab (h'.symm.trans hpb)
    · exact ha'b (h'.symm.trans hpb)
  have hYV : ({a, b, a'} : Finset ℕ) ⊆ H.Vs := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact haV
    · exact hbV
    · exact ha' ▸ hJmem _ hpaE _
  have hin : ∀ r ∈ (clos H A en).Es, ∀ u v, Joins (clos H A en) r u v → u ∈ ({a, b, a'} : Finset ℕ) →
      v ∈ ({a, b, a'} : Finset ℕ) → r ∈ (clos H A en).edgesIn {a, b, a'} := by
    intro r hr u v hj hu hv
    rw [mem_edgesIn]
    refine ⟨hr, fun j ↦ ?_⟩
    rcases hj.ends_cases j with h | h <;> rw [h] <;> assumption
  have h4 : 4 ≤ ((clos H A en).edgesIn {a, b, a'}).card :=
    four_le_card (hin e he a b hJe (by simp) (by simp)) (hin f hf a b hJf (by simp) (by simp))
      (hin pa hpaE a a' hJpa (by simp) (by simp)) (hin pb hpbE b a' hJpb (by simp) (by simp))
      hef (Ne.symm hpae) (Ne.symm hpbe) (Ne.symm hpaf) (Ne.symm hpbf) hpab
  have hcard : ({a, b, a'} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, Ne.symm ha'a]),
      Finset.card_pair (Ne.symm ha'b)]
  have h3 : 3 * ({a, b, a'} : Finset ℕ).card =
      2 * ((clos H A en).edgesIn {a, b, a'}).card + ((clos H A en).bd {a, b, a'}).card :=
    three_mul_card_eq hcl.cubic hYV
  rw [hcard] at h3
  exact hbr _ hYV (by omega)

/-- **Lemma 3.5 (the exchange step).** -/
theorem digon_step (hH : CloseHyp H z) (hdisj : Disjoint H.Es A) (hcl : IsClosure H A en)
    (hbr : Bridgeless (clos H A en)) {e₀ f₀ : ℕ} (he₀ : e₀ ∈ (clos H A en).Es) (hf₀ : f₀ ∈ (clos H A en).Es) (hne₀ : e₀ ≠ f₀)
    (hpar₀ : Par (clos H A en) e₀ f₀) (hz₀ : ¬ ((clos H A en).ends e₀ 0 = z ∨ (clos H A en).ends e₀ 1 = z)) :
    ∃ en', IsClosure H A en' ∧ Bridgeless (clos H A en') ∧
      (parPairs (clos H A en')).card < (parPairs (clos H A en)).card := by
  have hJmem := clos_ends_mem hH hdisj hcl
  have hJloop := clos_noloop hH hdisj hcl
  obtain ⟨e, heA, f, hf, hef, hpar, hez0, hez1⟩ := choose_added hdisj hH he₀ hf₀ hne₀ hpar₀ hz₀
  have he : e ∈ (clos H A en).Es := mem_union_right _ heA
  obtain ⟨a, hea⟩ : ∃ a, (clos H A en).ends e 0 = a := ⟨_, rfl⟩
  obtain ⟨b, heb⟩ : ∃ b, (clos H A en).ends e 1 = b := ⟨_, rfl⟩
  have hab : a ≠ b := by rw [← hea, ← heb]; exact hJloop e he
  have haV : a ∈ H.Vs := hea ▸ hJmem e he 0
  have hbV : b ∈ H.Vs := heb ▸ hJmem e he 1
  have hza : z ≠ a := fun h ↦ hez0 (hea.trans h.symm)
  have hzb : z ≠ b := fun h ↦ hez1 (heb.trans h.symm)
  have hJe : Joins (clos H A en) e a b := Or.inl ⟨hea, heb⟩
  have hJf : Joins (clos H A en) f a b := by rw [par_iff_joins, hea, heb] at hpar; exact hpar
  obtain ⟨ia, hfa, hfb⟩ := hJf.idx
  obtain ⟨g, hgA, ig, hgz, hda, hdb⟩ :=
    exists_g hH hdisj hcl heA hf hef hea heb hfa hfb hab hza hzb
  have hg : g ∈ (clos H A en).Es := mem_union_right _ hgA
  obtain ⟨d, hgd⟩ : ∃ d, (clos H A en).ends g (Fin.rev ig) = d := ⟨_, rfl⟩
  rw [hgd] at hda hdb
  have hJg : Joins (clos H A en) g z d := joins_of_idx hgz hgd
  have hzd : z ≠ d := by rw [← hgz, ← hgd]; exact (ends_rev_ne (hJloop g hg) ig).symm
  have hdV : d ∈ H.Vs := hgd ▸ hJmem g hg _
  have hge : g ≠ e := by
    intro h
    rw [h] at hgz
    rcases hJe.ends_cases ig with h' | h'
    · exact hza (hgz.symm.trans h')
    · exact hzb (hgz.symm.trans h')
  have hfg : f ≠ g := by
    intro h
    rw [← h] at hgz
    rcases hJf.ends_cases ig with h' | h'
    · exact hza (hgz.symm.trans h')
    · exact hzb (hgz.symm.trans h')
  -- the edge set `R = J − e − g`
  have hfR : f ∈ (clos H A en).Es \ {e, g} := by
    rw [mem_sdiff, mem_insert, mem_singleton, not_or]; exact ⟨hf, Ne.symm hef, hfg⟩
  have hRmem : ∀ r ∈ (clos H A en).Es \ {e, g}, ∀ i, (clos H A en).ends r i ∈ H.Vs :=
    fun r hr i ↦ hJmem r (mem_sdiff.mp hr).1 i
  have hRof : ∀ r ∈ (clos H A en).Es \ {e, g}, r ∈ (clos H A en).Es ∧ r ≠ e := by
    intro r hr
    rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hr
    exact ⟨hr.1, hr.2.1⟩
  have hcardJ : ∀ Y, ((clos H A en).bd Y).card = (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card +
      (if Crosses (clos H A en) Y e then 1 else 0) + (if Crosses (clos H A en) Y g then 1 else 0) :=
    fun Y ↦ card_bd_two he hg (Ne.symm hge) Y
  have hRconn : ∀ Y ⊆ H.Vs, Y.Nonempty → Y ≠ H.Vs →
      1 ≤ (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card := by
    intro Y hY hne hYV
    by_cases hce : Crosses (clos H A en) Y e
    · exact Finset.card_pos.mpr
        ⟨f, mem_filter.mpr ⟨hfR, (hJf.crosses Y).mpr ((hJe.crosses Y).mp hce)⟩⟩
    · have h1 := (clos_bd_nonempty (en := en) hH hdisj hY hne hYV).card_pos
      have h2 := hbr Y hY
      have h3 := hcardJ Y
      rw [ite_eq_right hce] at h3
      by_cases hcg : Crosses (clos H A en) Y g
      · rw [ite_eq_left hcg] at h3; omega
      · rw [ite_eq_right hcg] at h3; omega
  have hRconn' : ∀ W ⊆ H.Vs, W.Nonempty → W ≠ H.Vs → ∃ r ∈ (clos H A en).Es \ {e, g}, Crosses (clos H A en) W r := by
    intro W hW hne hWV
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (hRconn W hW hne hWV)
    exact ⟨r, (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩
  have hNF : ∀ Y ⊆ H.Vs, (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card = 1 →
      ¬ Crosses (clos H A en) Y f → (a ∈ Y ↔ b ∈ Y) ∧ ¬ (z ∈ Y ↔ d ∈ Y) := by
    intro Y hY hρ hcf
    have hab' : (a ∈ Y ↔ b ∈ Y) := not_not.mp fun h ↦ hcf ((hJf.crosses Y).mpr h)
    refine ⟨hab', fun hzd' ↦ hbr Y hY ?_⟩
    rw [hcardJ Y, hρ, ite_eq_right (fun h ↦ (hJe.crosses Y).mp h hab'),
      ite_eq_right (fun h ↦ (hJg.crosses Y).mp h hzd')]
  have hfilt : ∀ Y, (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card = 1 → Crosses (clos H A en) Y f →
      ((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y) = {f} := by
    intro Y hρ hcf
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hρ
    have : f ∈ ((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y) := mem_filter.mpr ⟨hfR, hcf⟩
    rw [hr, mem_singleton] at this
    rw [hr, this]
  have hmul : ∀ w, ((if (clos H A en).ends e 0 = w then 1 else 0) + (if (clos H A en).ends e 1 = w then 1 else 0) +
      ((if (clos H A en).ends g 0 = w then 1 else 0) + (if (clos H A en).ends g 1 = w then 1 else 0)) : ℕ) =
      (if a = w then 1 else 0) + (if b = w then 1 else 0) +
        ((if z = w then 1 else 0) + (if d = w then 1 else 0)) := by
    intro w; rw [hJe.cnt w, hJg.cnt w]
  obtain ⟨a', b', ha'b', hnbA, hnbB⟩ :=
    digon_neighbours hH hdisj hcl hbr he hf hef hJe hJf haV hbV hab
  by_cases hcase : ∃ Y₀ ⊆ H.Vs, (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y₀)).card = 1 ∧
      Crosses (clos H A en) Y₀ f ∧ ¬ (z ∈ Y₀ ↔ d ∈ Y₀)
  · -- `f` is a bridge of `R` separating `z` from `d`
    obtain ⟨Y₀, hY₀, hρ₀, hf₀', hzd₀⟩ := hcase
    have hab₀ : ¬ (a ∈ Y₀ ↔ b ∈ Y₀) := (hJf.crosses Y₀).mp hf₀'
    have hfilt₀ := hfilt Y₀ hρ₀ hf₀'
    have hsplit : ∀ Y ⊆ H.Vs, (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card = 1 →
        Crosses (clos H A en) Y f → ∀ u ∈ H.Vs, ∀ v ∈ H.Vs, ((u ∈ Y ↔ v ∈ Y) ↔ (u ∈ Y₀ ↔ v ∈ Y₀)) := by
      intro Y hY hρ hcf u hu v hv
      have hfY := hfilt Y hρ hcf
      have hsame : ∀ r ∈ (clos H A en).Es \ {e, g}, (Crosses (clos H A en) Y r ↔ Crosses (clos H A en) Y₀ r) := by
        intro r hr
        have h1 : Crosses (clos H A en) Y r ↔ r ∈ ((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y) := by
          rw [mem_filter]; exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
        have h2 : Crosses (clos H A en) Y₀ r ↔ r ∈ ((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y₀) := by
          rw [mem_filter]; exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
        rw [h1, h2, hfY, hfilt₀]
      exact same_sep hRmem hRconn' hsame hu hv
    have hnopar : ∀ r ∈ (clos H A en).Es \ {e, g}, ∀ u v, Joins (clos H A en) r u v → ¬ (u ∈ Y₀ ↔ v ∈ Y₀) →
        u = a ∨ u = b → v ≠ a → v ≠ b → False := by
      intro r hr u v hj hsep hu hva hvb
      have hrf : r ∈ ((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y₀) :=
        mem_filter.mpr ⟨hr, (hj.crosses Y₀).mpr hsep⟩
      rw [hfilt₀, mem_singleton] at hrf
      rw [hrf] at hj
      rcases hu with hu | hu <;> rw [hu] at hj
      · exact hvb (hj.unique hJf)
      · exact hva (hj.unique hJf.symm)
    by_cases had₀ : (a ∈ Y₀ ↔ d ∈ Y₀)
    · -- `J₁ = R + az + bd`
      have haz₀ : ¬ (a ∈ Y₀ ↔ z ∈ Y₀) := fun h ↦ hzd₀ (h.symm.trans had₀)
      have hbd₀ : ¬ (b ∈ Y₀ ↔ d ∈ Y₀) := fun h ↦ hab₀ (had₀.trans h.symm)
      refine exchange_closure hH hdisj hcl heA hgA hge hf (Ne.symm hef) hfg hpar haV hbV hH.hz hdV
        hab hza hda hdb (fun w ↦ by have := hmul w; omega) hRconn ?_ ?_
      · intro Y hY hρ haz hbd
        by_cases hcf : Crosses (clos H A en) Y f
        · exact haz₀ ((hsplit Y hY hρ hcf a haV z hH.hz).mp haz)
        · obtain ⟨hab', hzd'⟩ := hNF Y hY hρ hcf
          exact hzd' (haz.symm.trans (hab'.trans hbd))
      · intro r hr
        exact ⟨fun hj ↦ hnopar r hr a z hj haz₀ (Or.inl rfl) hza hzb,
          fun hj ↦ hnopar r hr b d hj hbd₀ (Or.inr rfl) hda hdb⟩
    · -- `J₂ = R + ad + bz`
      have hbd₀ : (b ∈ Y₀ ↔ d ∈ Y₀) := iff_of_not_iff_not hab₀ had₀
      have hbz₀ : ¬ (b ∈ Y₀ ↔ z ∈ Y₀) := fun h ↦ hzd₀ (h.symm.trans hbd₀)
      refine exchange_closure hH hdisj hcl heA hgA hge hf (Ne.symm hef) hfg hpar haV hbV hdV hH.hz
        hab hda hza hzb (fun w ↦ by have := hmul w; omega) hRconn ?_ ?_
      · intro Y hY hρ had hbz
        by_cases hcf : Crosses (clos H A en) Y f
        · exact had₀ ((hsplit Y hY hρ hcf a haV d hdV).mp had)
        · obtain ⟨hab', hzd'⟩ := hNF Y hY hρ hcf
          exact hzd' (hbz.symm.trans (hab'.symm.trans had))
      · intro r hr
        exact ⟨fun hj ↦ hnopar r hr a d hj had₀ (Or.inl rfl) hda hdb,
          fun hj ↦ hnopar r hr b z hj hbz₀ (Or.inr rfl) hza hzb⟩
  · -- both exchanges are bridgeless
    have hc2 : ∀ Y ⊆ H.Vs, (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card = 1 →
        Crosses (clos H A en) Y f → (z ∈ Y ↔ d ∈ Y) :=
      fun Y hY hρ hcf ↦ not_not.mp fun h ↦ hcase ⟨Y, hY, hρ, hcf, h⟩
    have hbrBoth : ∀ x y, (x = z ∧ y = d) ∨ (x = d ∧ y = z) → ∀ Y ⊆ H.Vs,
        (((clos H A en).Es \ {e, g}).filter (Crosses (clos H A en) Y)).card = 1 →
        (a ∈ Y ↔ x ∈ Y) → (b ∈ Y ↔ y ∈ Y) → False := by
      intro x y hxy Y hY hρ hax hby
      by_cases hcf : Crosses (clos H A en) Y f
      · have hzd' := hc2 Y hY hρ hcf
        have hab' : ¬ (a ∈ Y ↔ b ∈ Y) := (hJf.crosses Y).mp hcf
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx] at hax <;> rw [hy] at hby
        · exact hab' (hax.trans (hzd'.trans hby.symm))
        · exact hab' (hax.trans (hzd'.symm.trans hby.symm))
      · obtain ⟨hab', hzd'⟩ := hNF Y hY hρ hcf
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx] at hax <;> rw [hy] at hby
        · exact hzd' (hax.symm.trans (hab'.trans hby))
        · exact hzd' (hby.symm.trans (hab'.symm.trans hax))
    by_cases hbad : z = a' ∨ d = b'
    · refine exchange_closure hH hdisj hcl heA hgA hge hf (Ne.symm hef) hfg hpar haV hbV hdV hH.hz
        hab hda hza hzb (fun w ↦ by have := hmul w; omega) hRconn
        (hbrBoth d z (Or.inr ⟨rfl, rfl⟩)) ?_
      intro r hr
      obtain ⟨hrE, hre⟩ := hRof r hr
      refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · have h1 := hnbA r hrE hre d hj hdb
        rcases hbad with h' | h'
        · exact hzd (h'.trans h1.symm)
        · exact ha'b' (h1.symm.trans h')
      · have h1 := hnbB r hrE hre z hj hza
        rcases hbad with h' | h'
        · exact ha'b' (h'.symm.trans h1)
        · exact hzd (h1.trans h'.symm)
    · obtain ⟨hbad1, hbad2⟩ := not_or.mp hbad
      refine exchange_closure hH hdisj hcl heA hgA hge hf (Ne.symm hef) hfg hpar haV hbV hH.hz hdV
        hab hza hda hdb (fun w ↦ by have := hmul w; omega) hRconn
        (hbrBoth z d (Or.inl ⟨rfl, rfl⟩)) ?_
      intro r hr
      obtain ⟨hrE, hre⟩ := hRof r hr
      exact ⟨fun hj ↦ hbad1 (hnbA r hrE hre z hj hzb), fun hj ↦ hbad2 (hnbB r hrE hre d hj hda)⟩

/-- **Lemma 3.5.**  If `H` has a bridgeless closure, it has one in which every digon contains
`z`. -/
theorem exists_digon_closure (hH : CloseHyp H z) (hdisj : Disjoint H.Es A)
    (h : ∃ en, IsClosure H A en ∧ Bridgeless (clos H A en)) :
    ∃ en, IsClosure H A en ∧ Bridgeless (clos H A en) ∧ DigonZ (clos H A en) z := by
  obtain ⟨en₀, h₀⟩ := h
  suffices ∀ n, ∀ en, (parPairs (clos H A en)).card = n → IsClosure H A en →
      Bridgeless (clos H A en) →
      ∃ en, IsClosure H A en ∧ Bridgeless (clos H A en) ∧ DigonZ (clos H A en) z from
    this _ en₀ rfl h₀.1 h₀.2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro en hn hcl hbr
  by_cases hD : DigonZ (clos H A en) z
  · exact ⟨en, hcl, hbr, hD⟩
  · unfold DigonZ at hD
    push Not at hD
    obtain ⟨e₀, he₀, f₀, hf₀, hne, hpar, hz0, hz1⟩ := hD
    obtain ⟨en', hcl', hbr', hlt⟩ := digon_step hH hdisj hcl hbr he₀ hf₀ hne hpar
      (by rintro (h | h); exacts [hz0 h, hz1 h])
    exact ih _ (hn ▸ hlt) en' rfl hcl' hbr'

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
