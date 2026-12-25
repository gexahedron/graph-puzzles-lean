module

public import GraphPuzzles.EvenCycles.AlgoStepCut2

@[expose] public section

/-!
# Lemma 3.1 step, part 3: cyclic decompositions without bridges in the parts

The existential proof of Lemma 3.1 (`TwoCut5.lemma_3_1`) takes a cyclic decomposition
`CycDec` along `2`-edge cuts with the largest number of parts; maximality is used only
through `CycDec.open_bridgeless`, whose proof refines a part with a bridge. The algorithm
refines as long as some part has a bridge. Here:

* `cycDec_two`: the decomposition `X, V ∖ X` from a cut `{a, b}` (`exists_cycDec` with the
  darts given);
* `cycDec_congr`: only the values below `m` matter;
* `refine_bridge`: a part with a bridge separating its two ends is refined
  (the case `a ∈ Y`, `b ∉ Y` of `open_bridgeless`);
* `bridge_cases`: a bridge of a part always separates its two ends, in one of the two
  orders (the other cases of `open_bridgeless` contradict bridgelessness of `F`);
* `sum_card_parts`: the sizes of the parts add up to `|V|`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame

open scoped BigOperators

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- **The decomposition of a `2`-edge cut**: `exists_cycDec` with the two darts given. -/
theorem cycDec_two {X : Finset V} (hX : X ⊆ F.vs) {d d' : Dart V} (hdd' : d ≠ d')
    (he : F.cut X = {d, d'}) :
    F.CycDec 2 (fun k ↦ if k = 0 then X else F.vs \ X) (fun k ↦ if k = 0 then d else F.mate d')
      (fun k ↦ if k = 0 then d' else F.mate d) := by
  have hd : d ∈ F.cut X := by rw [he]; simp
  have hd' : d' ∈ F.cut X := by rw [he]; simp
  rw [mem_cut] at hd hd'
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; split_ifs; exacts [hX, Finset.sdiff_subset]
  · intro k hk l hl hkl
    interval_cases k <;> interval_cases l <;> simp_all [Finset.disjoint_sdiff, Finset.sdiff_disjoint]
  · intro x hx
    by_cases hxX : x ∈ X
    · exact ⟨0, by omega, by simpa using hxX⟩
    · exact ⟨1, by omega, by simp [hx, hxX]⟩
  · intro k hk
    interval_cases k
    · simpa using hd.1
    · simp only [one_ne_zero, ite_false, Finset.mem_sdiff]
      exact ⟨F.mate_vs _ (hX hd'.1), hd'.2.2⟩
  · intro k hk
    interval_cases k
    · simpa using hd'.1
    · simp only [one_ne_zero, ite_false, Finset.mem_sdiff]
      exact ⟨F.mate_vs _ (hX hd.1), hd.2.2⟩
  · intro k hk
    interval_cases k
    · simpa using hdd'
    · simp only [one_ne_zero, ite_false]
      exact fun e ↦ hdd' (F.mate_injective e).symm
  · intro k hk
    interval_cases k
    · simpa using he
    · simp only [one_ne_zero, ite_false]
      rw [cut_compl hX, he, Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
  · intro k hk
    have : k = 0 := by omega
    subst this; simp
  · simp [F.mate_mate]

/-- Only the parts below `m` matter. -/
theorem cycDec_congr {m : ℕ} {X X' : ℕ → Finset V} {a a' b b' : ℕ → Dart V}
    (h : F.CycDec m X a b) (hX : ∀ k < m, X' k = X k) (ha : ∀ k < m, a' k = a k)
    (hb : ∀ k < m, b' k = b k) : F.CycDec m X' a' b' := by
  have hm := h.two_le
  refine ⟨hm, fun k hk ↦ ?_, fun k hk l hl hkl ↦ ?_, fun x hx ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [hX k hk]; exact h.sub k hk
  · rw [hX k hk, hX l hl]; exact h.disj k hk l hl hkl
  · obtain ⟨k, hk, hx⟩ := h.cover x hx; exact ⟨k, hk, by rw [hX k hk]; exact hx⟩
  · rw [hX k hk, ha k hk]; exact h.memA k hk
  · rw [hX k hk, hb k hk]; exact h.memB k hk
  · rw [ha k hk, hb k hk]; exact h.ab k hk
  · rw [hX k hk, ha k hk, hb k hk]; exact h.cut k hk
  · rw [hb k (by omega), ha (k + 1) hk]; exact h.link k hk
  · rw [hb (m - 1) (by omega), ha 0 (by omega)]; exact h.close

variable {m : ℕ} {X : ℕ → Finset V} {a b : ℕ → Dart V}

/-- The cut of a subset of a part, given its open cut. -/
theorem cut_of_openCut (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) {Y : Finset V}
    (hY : Y ⊆ X k) {g : Dart V} (hg : F.openCut Y (a k) (b k) = {g}) (d : Dart V) :
    d ∈ F.cut Y ↔ d = g ∨ (d = a k ∧ (a k).1 ∈ Y) ∨ (d = b k ∧ (b k).1 ∈ Y) := by
  constructor
  · intro hd
    by_cases hda : d = a k
    · subst hda; exact Or.inr (Or.inl ⟨rfl, ((mem_cut F).mp hd).1⟩)
    · by_cases hdb : d = b k
      · subst hdb; exact Or.inr (Or.inr ⟨rfl, ((mem_cut F).mp hd).1⟩)
      · have : d ∈ F.openCut Y (a k) (b k) := Finset.mem_filter.mpr ⟨hd, hda, hdb⟩
        rw [hg] at this; exact Or.inl (Finset.mem_singleton.mp this)
  · have hgm : g ∈ F.openCut Y (a k) (b k) := by rw [hg]; simp
    simp only [openCut, Finset.mem_filter] at hgm
    rintro (rfl | ⟨rfl, h'⟩ | ⟨rfl, h'⟩)
    · exact hgm.1
    · exact (mem_cut_of_sub hY (h.a_mem_cut hk)).mpr h'
    · exact (mem_cut_of_sub hY (h.b_mem_cut hk)).mpr h'

/-- The facts about the dart of a bridge of a part. -/
theorem bridge_facts (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) {Y : Finset V}
    (hY : Y ⊆ X k) {g : Dart V} (hg : F.openCut Y (a k) (b k) = {g}) :
    g.1 ∈ Y ∧ F.mate g ≠ g ∧ (F.mate g).1 ∈ X k ∧ (F.mate g).1 ∉ Y ∧ g ≠ a k ∧ g ≠ b k ∧
      F.mate g ≠ a k ∧ F.mate g ≠ b k := by
  have hgm : g ∈ F.openCut Y (a k) (b k) := by rw [hg]; simp
  simp only [openCut, Finset.mem_filter] at hgm
  obtain ⟨hgY, hga, hgb⟩ := hgm
  have hgYv : g.1 ∈ Y := ((mem_cut F).mp hgY).1
  have hgnd : F.mate g ≠ g := ((mem_cut F).mp hgY).2.1
  have hgX : (F.mate g).1 ∈ X k := by
    by_contra hc
    have : g ∈ F.cut (X k) := (mem_cut F).mpr ⟨hY hgYv, hgnd, hc⟩
    rw [h.cut k hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  have hgY' : (F.mate g).1 ∉ Y := ((mem_cut F).mp hgY).2.2
  have hmga : F.mate g ≠ a k := by
    intro e; rw [F.mate_eq_iff] at e
    exact ((mem_cut F).mp (h.a_mem_cut hk)).2.2 (e ▸ hY hgYv)
  have hmgb : F.mate g ≠ b k := by
    intro e; rw [F.mate_eq_iff] at e
    exact ((mem_cut F).mp (h.b_mem_cut hk)).2.2 (e ▸ hY hgYv)
  exact ⟨hgYv, hgnd, hgX, hgY', hga, hgb, hmga, hmgb⟩

/-- The cut of the rest of the part. -/
theorem cut_rest (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) {Y : Finset V}
    (hY : Y ⊆ X k) {g : Dart V} (hg : F.openCut Y (a k) (b k) = {g}) (d : Dart V) :
    d ∈ F.cut (X k \ Y) ↔ d = F.mate g ∨ (d = a k ∧ (a k).1 ∉ Y) ∨ (d = b k ∧ (b k).1 ∉ Y) := by
  obtain ⟨hgYv, -, hgX, -, -, -, -, -⟩ := bridge_facts h hk hY hg
  have hgY : g ∈ F.cut Y := (cut_of_openCut h hk hY hg g).mpr (Or.inl rfl)
  rw [cut_diff hY]
  constructor
  · rintro (⟨hdX, hdY⟩ | ⟨hmY, hdX⟩)
    · rw [h.cut k hk] at hdX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdX
      rcases hdX with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, hdY⟩)
      · exact Or.inr (Or.inr ⟨rfl, hdY⟩)
    · rcases (cut_of_openCut h hk hY hg _).mp hmY with he | ⟨he, -⟩ | ⟨he, -⟩
      · left; rw [← he, F.mate_mate]
      · rw [F.mate_eq_iff] at he
        exact absurd (he ▸ hdX) ((mem_cut F).mp (h.a_mem_cut hk)).2.2
      · rw [F.mate_eq_iff] at he
        exact absurd (he ▸ hdX) ((mem_cut F).mp (h.b_mem_cut hk)).2.2
  · rintro (rfl | ⟨rfl, h'⟩ | ⟨rfl, h'⟩)
    · right; rw [F.mate_mate]; exact ⟨hgY, hgX⟩
    · left; exact ⟨h.a_mem_cut hk, h'⟩
    · left; exact ⟨h.b_mem_cut hk, h'⟩

/-- **Refining a part along a bridge separating its two ends** (proof of
`CycDec.open_bridgeless`, case `a ∈ Y`, `b ∉ Y`). -/
theorem refine_bridge (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) {Y : Finset V}
    (hY : Y ⊆ X k) {g : Dart V} (hg : F.openCut Y (a k) (b k) = {g}) (haY : (a k).1 ∈ Y)
    (hbY : (b k).1 ∉ Y) :
    F.CycDec (m + 1) (ins k X Y (X k \ Y)) (ins k a (a k) (F.mate g)) (ins k b g (b k)) := by
  obtain ⟨hgYv, -, hgX, hgY', hga, -, -, hmgb⟩ := bridge_facts h hk hY hg
  have hc₁ : F.cut Y = {a k, g} := by
    ext d; rw [cut_of_openCut h hk hY hg]; simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hc₂ : F.cut (X k \ Y) = {F.mate g, b k} := by
    ext d; rw [cut_rest h hk hY hg]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact h.refine hk hY rfl hc₁ hc₂ haY hgYv (Finset.mem_sdiff.mpr ⟨hgX, hgY'⟩)
    (Finset.mem_sdiff.mpr ⟨h.memB k hk, hbY⟩) (Ne.symm hga) hmgb

/-- **A bridge of a part separates its two ends** (the other cases of `open_bridgeless`
contradict bridgelessness of `F`): either `a ∈ Y`, `b ∉ Y`, or the rest of the part has the
bridge `mate g` and contains `a` but not `b`. -/
theorem bridge_cases (h : F.CycDec m X a b) (hbr : F.Bridgeless) {k : ℕ} (hk : k < m)
    {Y : Finset V} (hY : Y ⊆ X k) {g : Dart V} (hg : F.openCut Y (a k) (b k) = {g}) :
    ((a k).1 ∈ Y ∧ (b k).1 ∉ Y) ∨
      (F.openCut (X k \ Y) (a k) (b k) = {F.mate g} ∧ (a k).1 ∈ X k \ Y ∧ (b k).1 ∉ X k \ Y) := by
  obtain ⟨hgYv, hgnd, hgX, hgY', hga, hgb, hmga, hmgb⟩ := bridge_facts h hk hY hg
  have hYv : Y ⊆ F.vs := hY.trans (h.sub k hk)
  have hZv : X k \ Y ⊆ F.vs := Finset.sdiff_subset.trans (h.sub k hk)
  by_cases haY : (a k).1 ∈ Y <;> by_cases hbY : (b k).1 ∈ Y
  · exfalso
    have : F.cut (X k \ Y) = {F.mate g} := by
      ext d; rw [cut_rest h hk hY hg, Finset.mem_singleton]; tauto
    have := hbr _ hZv
    rw [‹F.cut (X k \ Y) = _›, Finset.card_singleton] at this
    exact this rfl
  · exact Or.inl ⟨haY, hbY⟩
  · right
    refine ⟨?_, Finset.mem_sdiff.mpr ⟨h.memA k hk, haY⟩, fun hb ↦ (Finset.mem_sdiff.mp hb).2 hbY⟩
    · ext d
      simp only [openCut, Finset.mem_filter, Finset.mem_singleton]
      rw [cut_rest h hk hY hg]
      constructor
      · rintro ⟨h1 | ⟨rfl, -⟩ | ⟨rfl, -⟩, h2, h3⟩
        · exact h1
        · exact absurd rfl h2
        · exact absurd rfl h3
      · rintro rfl; exact ⟨Or.inl rfl, hmga, hmgb⟩
  · exfalso
    have : F.cut Y = {g} := by
      ext d; rw [cut_of_openCut h hk hY hg, Finset.mem_singleton]; tauto
    have := hbr _ hYv
    rw [‹F.cut Y = _›, Finset.card_singleton] at this
    exact this rfl

/-- The sizes of the parts add up to `|V|`. -/
theorem sum_card_parts (h : F.CycDec m X a b) :
    ∑ k ∈ Finset.range m, (X k).card = F.vs.card := by
  have hvs : F.vs = (Finset.range m).biUnion X := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hx; exact h.cover x hx
    · rintro ⟨k, hk, hx⟩; exact h.sub k hk hx
  rw [hvs, Finset.card_biUnion]
  intro k hk l hl hkl
  exact h.disj k (by simpa using hk) l (by simpa using hl) hkl

theorem card_part_lt (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) : (X k).card < F.vs.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.sub k hk, h.ne_vs hk⟩)

end GraphPuzzles.EvenCycles.Algo.StepCut
