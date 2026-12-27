module

public import GraphPuzzles.RemovableCircuits.WeightedBasic
public import GraphPuzzles.RemovableCircuits.WeightedPath

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The weighted statement: the faithful cover of `G - s`

For a heavy edge `s` of a minimal contra pair, a shortest path in the intersection graph of a
faithful cover of `G - s` uses all members. Hence the heavy edges form a perfect matching, and
the alternate colouring of the path gives the parity of the heavy edges in the cuts of the
light circuits.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Weighted

open LoopMultigraph
open scoped BigOperators

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {w : E → ℕ}

/-- The members of a list of circuits through a vertex. -/
def Through (L : List G.OrdinaryCircuit) (x : V) (i : Fin L.length) : Prop :=
  x ∈ G.edgeSupport (L.get i).edges

/-- Two members meet in a vertex. -/
def Meet (L : List G.OrdinaryCircuit) (i j : Fin L.length) : Prop :=
  ∃ x, Through L x i ∧ Through L x j

theorem cover_card {L : List G.OrdinaryCircuit} (hL : IsFaithfulCover G w L) (e : E) :
    (Finset.univ.filter fun i : Fin L.length ↦ e ∈ (L.get i).edges).card = w e := by
  rw [← hL e, filter_length]
  simp

theorem not_mem_s {s : E} {L : List G.OrdinaryCircuit}
    (hL : IsFaithfulCover G (Function.update w s 0) L) (i : Fin L.length) :
    s ∉ (L.get i).edges := by
  intro h
  have := cover_card hL s
  rw [Function.update_self, Finset.card_eq_zero] at this
  exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) (by rw [this]; simp)

/-- The members off a path between the ends of `s` would be removable. -/
theorem removable_of_off_path (hw : ∀ e, w e = 1 ∨ w e = 2) {s : E}
    {L : List G.OrdinaryCircuit} (hL : IsFaithfulCover G (Function.update w s 0) L)
    (i : Fin L.length) {m : ℕ} {p : ℕ → Fin L.length}
    (hp : IsPath (Meet L) (Through L (G.endAt s 0)) m p) (hB : Through L (G.endAt s 1) (p m))
    (hi : ∀ k ≤ m, p k ≠ i) : HasWeightedRemovableCircuit G w := by
  refine ⟨L.get i, ?_⟩
  have hkeep : ∀ j, j ≠ i → ∀ f ∈ (L.get j).edges,
      f ∉ (L.get i).edges.filter fun e ↦ w e = 1 := by
    intro j hj f hf hfi
    obtain ⟨hfi, hf1⟩ := Finset.mem_filter.mp hfi
    have hfs : f ≠ s := by rintro rfl; exact not_mem_s hL j hf
    have hc := cover_card hL f
    rw [Function.update_of_ne hfs, hf1, Finset.card_eq_one] at hc
    obtain ⟨k, hk⟩ := hc
    have h1 : i ∈ ({k} : Finset _) := hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
    have h2 : j ∈ ({k} : Finset _) := hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hf⟩
    rw [Finset.mem_singleton] at h1 h2
    exact hj (h2.trans h1.symm)
  rintro ⟨e, he⟩ c hc
  change c (G.endAt e 0) = c (G.endAt e 1)
  have hc' : ∀ f, f ∉ ((L.get i).edges.filter fun e ↦ w e = 1) → f ≠ e →
      c (G.endAt f 0) = c (G.endAt f 1) :=
    fun f hf hfe ↦ hc ⟨f, hf⟩ (fun h ↦ hfe (congrArg Subtype.val h))
  by_cases hes : e = s
  · subst hes
    have hconst : ∀ j, j ≠ i → ∀ x y, Through L x j → Through L y j → c x = c y := by
      intro j hj x y hx hy
      refine circuit_const (L.get j) c (fun f hf ↦ hc' f (hkeep j hj f hf) ?_) hx hy
      rintro rfl
      exact not_mem_s hL j hf
    have key : ∀ k ≤ m, ∀ x, Through L x (p k) → c x = c (G.endAt e 0) := by
      intro k
      induction k with
      | zero => exact fun h0 x hx ↦ hconst _ (hi 0 h0) _ _ hx hp.1
      | succ k ih =>
        intro hk x hx
        obtain ⟨y, hy, hy'⟩ := hp.2 k (by omega)
        rw [hconst _ (hi _ hk) x y hx hy', ih (by omega) y hy]
    exact (key m le_rfl _ hB).symm
  · obtain ⟨j, hj, hej⟩ : ∃ j, j ≠ i ∧ e ∈ (L.get j).edges := by
      have hcard := cover_card hL e
      rw [Function.update_of_ne hes] at hcard
      by_cases hei : e ∈ (L.get i).edges
      · have h2 : w e = 2 := (hw e).resolve_left fun h ↦
          he (Finset.mem_filter.mpr ⟨hei, h⟩)
        obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne (by rw [hcard, h2]; omega) i
        exact ⟨j, hne, (Finset.mem_filter.mp hj).2⟩
      · have : 0 < w e := by rcases hw e with h | h <;> omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard ▸ this)
        have hj' := (Finset.mem_filter.mp hj).2
        exact ⟨j, by rintro rfl; exact hei hj', hj'⟩
    exact even_no_single (L.get j).even hej c fun f hf hfe ↦ hc' f (hkeep j hj f hf) hfe

/-- The members of the cover of `G - s` form an induced path from one end of `s` to the other. -/
theorem cover_path (hb : G.IsBridgeless) (hw : ∀ e, w e = 1 ∨ w e = 2)
    (hR : ¬ HasWeightedRemovableCircuit G w) {s : E}
    {L : List G.OrdinaryCircuit} (hL : IsFaithfulCover G (Function.update w s 0) L)
    (hu : ∃ i, Through L (G.endAt s 0) i) :
    (∀ a i j, Through L (G.endAt s a) i → Through L (G.endAt s a) j → i = j) ∧
      ∃ col : Fin L.length → Bool, ∀ i j, i ≠ j → Meet L i j → col i ≠ col j := by
  classical
  have hsymm : ∀ i j, Meet L i j → Meet L j i := fun i j ⟨x, h, h'⟩ ↦ ⟨x, h', h⟩
  let P : V → Prop := fun x ↦
    ∃ m p, IsPath (Meet L) (Through L (G.endAt s 0)) m p ∧ Through L x (p m)
  have hstep : ∀ i x y, Through L x i → Through L y i → P x → P y := by
    rintro i x y hx hy ⟨m, p, hp, hpm⟩
    refine ⟨m + 1, fun k ↦ if k ≤ m then p k else i, ⟨by simpa using hp.1, fun k hk ↦ ?_⟩,
      by simpa using hy⟩
    rcases Nat.lt_or_ge k m with h | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hp.2 k h
    · have : k = m := by omega
      subst this
      have hmeet : Meet L (p k) i := ⟨x, hpm, hx⟩
      simpa using hmeet
  have hex : P (G.endAt s 1) := by
    have h := hb s (fun x ↦ decide (P x)) (by
      intro f hf
      have hcard := cover_card hL f
      rw [Function.update_of_ne hf] at hcard
      have : 0 < w f := by rcases hw f with h | h <;> omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard ▸ this)
      have hj' := (Finset.mem_filter.mp hj).2
      rw [decide_eq_decide]
      exact ⟨hstep j _ _ (mem_support hj' 0) (mem_support hj' 1),
        hstep j _ _ (mem_support hj' 1) (mem_support hj' 0)⟩)
    rw [decide_eq_decide] at h
    obtain ⟨i, hi⟩ := hu
    exact h.mp ⟨0, fun _ ↦ i, ⟨hi, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩, hi⟩
  obtain ⟨hA, hB, hcol⟩ := path_colour hsymm hex (by
    intro m p hp hB i
    by_contra hi
    push Not at hi
    exact hR (removable_of_off_path hw hL i hp hB hi))
  refine ⟨fun a ↦ ?_, hcol⟩
  fin_cases a
  · exact hA
  · exact hB

theorem end_inj (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {e : E} {i j : Fin 2}
    (h : G.endAt e i = G.endAt e j) : i = j := by
  have := hl e
  have h' := this.symm
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h this | exact absurd h h'

theorem inc_inj (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {x : V} {e : E} {i j : Fin 2}
    (hi : (e, i) ∈ inc G x) (hj : (e, j) ∈ inc G x) : i = j :=
  end_inj hl ((mem_inc.mp hi).trans (mem_inc.mp hj).symm)

/-- Some member of a cover of `G - s` passes through the first end of `s`. -/
theorem exists_through (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hw : ∀ e, w e = 1 ∨ w e = 2) {s : E} {L : List G.OrdinaryCircuit}
    (hL : IsFaithfulCover G (Function.update w s 0) L) : ∃ i, Through L (G.endAt s 0) i := by
  have hc : (inc G (G.endAt s 0)).card = 3 := (card_inc _).trans (h3 _)
  obtain ⟨⟨g, k⟩, hg, hn⟩ := Finset.exists_mem_ne (s := inc G (G.endAt s 0)) (by omega) (s, 0)
  have hgs : g ≠ s := by
    rintro rfl
    exact hn (congrArg (Prod.mk g) (inc_inj hl hg (mem_inc.mpr rfl)))
  have hcard := cover_card hL g
  rw [Function.update_of_ne hgs] at hcard
  have : 0 < w g := by rcases hw g with h | h <;> omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard ▸ this)
  have hj' := mem_support (G := G) (Finset.mem_filter.mp hj).2 k
  have hgx : G.endAt g k = G.endAt s 0 := mem_inc.mp hg
  rw [hgx] at hj'
  exact ⟨j, hj'⟩

/-- Weighted degrees in a cover. -/
theorem sum_degreeIn_cover {L : List G.OrdinaryCircuit} (hL : IsFaithfulCover G w L) (x : V) :
    ∑ i : Fin L.length, G.degreeIn (L.get i).edges x = ∑ h ∈ inc G x, w h.1 := by
  simp only [degreeIn_eq, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← cover_card hL h.1, Finset.card_filter]

/-- Every other edge at an end of a heavy edge is light. -/
theorem light_of_adjacent (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) {s e : E} (hs : w s = 2)
    (hne : e ≠ s) {a b : Fin 2} (h : G.endAt e b = G.endAt s a) : w e = 1 := by
  have hl := noLoop h3 hb
  obtain ⟨L, hL⟩ := hM.deletable s hs
  have hthird : ∀ (f : E) (b a : Fin 2), f ≠ s → G.endAt f b = G.endAt s a →
      ∃ g k, g ≠ s ∧ (g, k) ≠ (f, b) ∧ G.endAt g k = G.endAt s a := by
    intro f b a hf hfb
    have hc : (inc G (G.endAt s a)).card = 3 := (card_inc _).trans (h3 _)
    have hp : ({(s, a), (f, b)} : Finset (E × Fin 2)).card = 2 :=
      Finset.card_pair (fun h ↦ hf (congrArg Prod.fst h).symm)
    obtain ⟨⟨g, k⟩, hg, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {(s, a), (f, b)}) (t := inc G (G.endAt s a)) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    refine ⟨g, k, ?_, hn.2, mem_inc.mp hg⟩
    rintro rfl
    exact hn.1 (congrArg (Prod.mk g) (inc_inj hl hg (mem_inc.mpr rfl)))
  have hu := exists_through h3 hl hw hL
  obtain ⟨huniq, -⟩ := cover_path hb hw hM.noRemovable hL hu
  have hle : ∑ i : Fin L.length, G.degreeIn (L.get i).edges (G.endAt s a) ≤ 2 := by
    by_cases hx : ∃ i, Through L (G.endAt s a) i
    · obtain ⟨i, hi⟩ := hx
      rw [Finset.sum_eq_single i, (L.get i).twoRegular _ hi]
      · intro j _ hj
        by_contra h0
        exact hj (huniq a j i
          ((G.degreeIn_pos_iff_mem_edgeSupport _ _).mp (Nat.pos_of_ne_zero h0)) hi)
      · simp
    · push Not at hx
      rw [Finset.sum_eq_zero]
      · omega
      · intro j _
        by_contra h0
        exact hx j ((G.degreeIn_pos_iff_mem_edgeSupport _ _).mp (Nat.pos_of_ne_zero h0))
  rw [sum_degreeIn_cover hL] at hle
  obtain ⟨g, k, hgs, hge, hgx⟩ := hthird e b a hne h
  have hsub : ({(e, b), (g, k)} : Finset (E × Fin 2)) ⊆ inc G (G.endAt s a) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inc.mpr h
    · exact mem_inc.mpr hgx
  have h2 := (Finset.sum_le_sum_of_subset (f := fun z ↦ Function.update w s 0 z.1) hsub).trans hle
  rw [Finset.sum_pair hge.symm] at h2
  simp only [Function.update_of_ne hne, Function.update_of_ne hgs] at h2
  rcases hw e with h' | h' <;> rcases hw g with h'' | h'' <;> omega

/-- Every vertex is an end of a heavy edge. -/
theorem exists_heavy (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hE : IsEulerianWeight G w) (x : V) :
    ∃ e a, G.endAt e a = x ∧ w e = 2 := by
  by_contra hno
  push Not at hno
  have hl := noLoop h3 hb
  have hE' := hE {x}
  have himg : cutEdges G {x} = (inc G x).image Prod.fst := by
    ext e
    simp only [mem_cutEdges, Finset.mem_singleton, Finset.mem_image, mem_inc, Prod.exists,
      exists_and_right, exists_eq_right, Fin.exists_fin_two]
    have := hl e
    constructor
    · tauto
    · rintro (h | h) <;> simp_all [eq_comm]
  have hcard : (cutEdges G {x}).card = 3 := by
    rw [himg, Finset.card_image_of_injOn, card_inc, h3]
    rintro ⟨e, a⟩ ha ⟨f, b⟩ hb' hef
    simp only at hef
    subst hef
    exact congrArg (Prod.mk e) (inc_inj hl ha hb')
  rw [Finset.sum_congr rfl (g := fun _ ↦ 1)] at hE'
  · rw [Finset.sum_const, hcard] at hE'
    exact absurd hE' (by decide)
  · intro e he
    rw [himg, Finset.mem_image] at he
    obtain ⟨⟨f, a⟩, ha, rfl⟩ := he
    exact (hw f).resolve_right (hno f a (mem_inc.mp ha))

/-- The members of one colour use every heavy edge other than `s` once, so `M - s` meets every
cut without light edges evenly. -/
theorem even_heavy_cut (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) {s : E} (hs : w s = 2)
    {X : Finset V} (hX : ∀ e ∈ cutEdges G X, w e = 2) : Even ((cutEdges G X).erase s).card := by
  obtain ⟨L, hL⟩ := hM.deletable s hs
  have hu := exists_through h3 (noLoop h3 hb) hw hL
  obtain ⟨-, col, hcol⟩ := cover_path hb hw hM.noRemovable hL hu
  have hone : ∀ e ∈ cutEdges G X, (Finset.univ.filter fun i : Fin L.length ↦
      col i = true ∧ e ∈ (L.get i).edges).card = if e = s then 0 else 1 := by
    intro e he
    split_ifs with hes
    · subst hes
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ hi ↦ not_mem_s hL i hi.2
    · have hc := cover_card hL e
      rw [Function.update_of_ne hes, hX e he, Finset.card_eq_two] at hc
      obtain ⟨i, j, hij, hset⟩ := hc
      have hmem : ∀ k, e ∈ (L.get k).edges ↔ k = i ∨ k = j := by
        intro k
        have : k ∈ (Finset.univ.filter fun i : Fin L.length ↦ e ∈ (L.get i).edges) ↔
            k ∈ ({i, j} : Finset _) := by rw [hset]
        simpa using this
      have hne := hcol i j hij ⟨G.endAt e 0, mem_support ((hmem i).mpr (.inl rfl)) 0,
        mem_support ((hmem j).mpr (.inr rfl)) 0⟩
      rw [Finset.card_eq_one]
      cases hi : col i <;> cases hj : col j
      · exact absurd (hi.trans hj.symm) hne
      · refine ⟨j, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩
          · rw [hi] at h; exact absurd h (by decide)
          · rfl
        · rintro rfl; exact ⟨hj, .inr rfl⟩
      · refine ⟨i, ?_⟩
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩
          · rfl
          · rw [hj] at h; exact absurd h (by decide)
        · rintro rfl; exact ⟨hi, .inl rfl⟩
      · exact absurd (hi.trans hj.symm) hne
  have hcount : ((cutEdges G X).erase s).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ col i = true),
        ((L.get i).edges.filter fun e ↦ e ∈ cutEdges G X).card := by
    have h1 : ((cutEdges G X).erase s).card =
        ∑ e ∈ cutEdges G X, if e = s then 0 else 1 := by
      rw [← Finset.filter_ne', Finset.card_filter]
      exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e = s <;> simp [h]
    rw [h1, Finset.sum_congr rfl fun e he ↦ (hone e he).symm]
    simp only [← Finset.filter_filter, Finset.card_filter _ (_ : Finset (Fin L.length))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp [and_comm]
  rw [hcount]
  exact Finset.even_sum _ fun i _ ↦ even_cut (L.get i).even X

/-- The heavy edges cross a cut without light edges all together or not at all. -/
theorem heavy_cut_iff (h3 : ∀ v, G.degree v = 3) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) {s t : E} (hs : w s = 2)
    (ht : w t = 2) {X : Finset V} (hX : ∀ e ∈ cutEdges G X, w e = 2)
    (hsX : s ∈ cutEdges G X) : t ∈ cutEdges G X := by
  by_contra htX
  have h1 := even_heavy_cut h3 hb hw hM hs hX
  have h2 := even_heavy_cut h3 hb hw hM ht hX
  rw [Finset.erase_eq_of_notMem htX] at h2
  rw [Finset.card_erase_of_mem hsX] at h1
  have : 0 < (cutEdges G X).card := Finset.card_pos.mpr ⟨s, hsX⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  omega

end Weighted
end RemovableCircuits
end GraphPuzzles
