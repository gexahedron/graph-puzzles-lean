module

public import GraphPuzzles.EvenCycles.TwoCut1

@[expose] public section

/-!
# Lemma 3.1: the parts of a maximal cyclic decomposition

For a part `X = X k` left by the darts `a = a k`, `b = b k`, the graph `B_k` (the part, with
`a` and `b` dangling) has the cuts `cut Y \ {a, b}` for `Y ⊆ X`. We show that the two darts
are at distinct vertices (`CycDec.ends_ne`), that `B_k` is connected (`CycDec.open_conn`) and,
for a decomposition with the largest number of parts, bridgeless (`CycDec.open_bridgeless`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

theorem cut_diff {X Y : Finset V} (_hYX : Y ⊆ X) {d : Dart V} :
    d ∈ F.cut (X \ Y) ↔ (d ∈ F.cut X ∧ d.1 ∉ Y) ∨ (F.mate d ∈ F.cut Y ∧ d.1 ∈ X) := by
  simp only [mem_cut, Finset.mem_sdiff, F.mate_mate]
  constructor
  · rintro ⟨⟨hdX, hdY⟩, hnd, hout⟩
    by_cases hmX : (F.mate d).1 ∈ X
    · right
      exact ⟨⟨by tauto, Ne.symm hnd, hdY⟩, hdX⟩
    · left; exact ⟨⟨hdX, hnd, hmX⟩, hdY⟩
  · rintro (⟨⟨hdX, hnd, hmX⟩, hdY⟩ | ⟨⟨hmY, hnd, hdY⟩, hdX⟩)
    · exact ⟨⟨hdX, hdY⟩, hnd, fun h ↦ hmX h.1⟩
    · refine ⟨⟨hdX, hdY⟩, fun h ↦ hnd (by rw [h]), fun h ↦ h.2 hmY⟩

/-- A dart leaving the part is in the cut of every subset containing its vertex. -/
theorem mem_cut_of_sub {X Y : Finset V} (hYX : Y ⊆ X) {d : Dart V} (hd : d ∈ F.cut X) :
    d ∈ F.cut Y ↔ d.1 ∈ Y := by
  rw [mem_cut] at hd ⊢
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hd.2.1, fun h' ↦ hd.2.2 (hYX h')⟩⟩

variable {m : ℕ} {X : ℕ → Finset V} {a b : ℕ → Dart V}

theorem CycDec.ne_vs (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) : X k ≠ F.vs := by
  intro he
  have hm := h.two_le
  obtain ⟨l, hl, hlk⟩ : ∃ l < m, l ≠ k := ⟨if k = 0 then 1 else 0, by split_ifs <;> omega,
    by split_ifs <;> omega⟩
  have hal := h.memA l hl
  have : (a l).1 ∈ X k := he ▸ h.sub l hl hal
  exact Finset.disjoint_left.mp (h.disj l hl k hk hlk) hal this

theorem CycDec.a_mem_cut (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) : a k ∈ F.cut (X k) := by
  rw [h.cut k hk]; simp

theorem CycDec.b_mem_cut (h : F.CycDec m X a b) {k : ℕ} (hk : k < m) : b k ∈ F.cut (X k) := by
  rw [h.cut k hk]; simp

/-- **The two edges leaving a part have distinct ends in it.** -/
theorem CycDec.ends_ne (h : F.CycDec m X a b) (hcub : F.Cubic) (hbr : F.Bridgeless) {k : ℕ}
    (hk : k < m) : (a k).1 ≠ (b k).1 := by
  intro hx
  set x := (a k).1 with hxdef
  have hxX : x ∈ X k := h.memA k hk
  have hxv : x ∈ F.vs := h.sub k hk hxX
  have h2 : (a k).2 ≠ (b k).2 := fun e ↦ h.ab k hk (Prod.ext hx e)
  obtain ⟨i, hia, hib, -⟩ := Pres.fin3_third _ _ h2
  set d₃ : Dart V := (x, i)
  have hd₃a : d₃ ≠ a k := fun e ↦ hia (by rw [← e])
  have hd₃b : d₃ ≠ b k := fun e ↦ hib (by rw [← e])
  have hnd : F.mate d₃ ≠ d₃ := hcub d₃ hxv
  have hm₃X : (F.mate d₃).1 ∈ X k := by
    by_contra hc
    have : d₃ ∈ F.cut (X k) := (mem_cut F).mpr ⟨hxX, hnd, hc⟩
    rw [h.cut k hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  have hm₃x : (F.mate d₃).1 ≠ x := F.loopless d₃ hxv hnd
  -- the cut of `X k` minus `x` is the single dart `mate d₃`
  have hcut : F.cut ((X k).erase x) = {F.mate d₃} := by
    ext d
    simp only [mem_cut, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdx, hdX⟩, hnd', hout⟩
      by_cases hmX : (F.mate d).1 ∈ X k
      · have hmx : (F.mate d).1 = x := by tauto
        by_cases hj : (F.mate d).2 = i
        · have he : F.mate d = d₃ := Prod.ext hmx hj
          exact F.mate_eq_iff.mp he
        exfalso
        have : (F.mate d).2 = (a k).2 ∨ (F.mate d).2 = (b k).2 := by
          by_contra hc
          push Not at hc
          exact hj (Pres.fin3_pigeon _ _ _ _ h2 hc.1 hc.2 hia hib)
        rcases this with h' | h'
        · have : F.mate d = a k := Prod.ext hmx h'
          rw [F.mate_eq_iff] at this
          have hout' := ((mem_cut F).mp (h.a_mem_cut hk)).2.2
          rw [← this] at hout'; exact hout' hdX
        · have : F.mate d = b k := Prod.ext (hmx.trans hx) h'
          rw [F.mate_eq_iff] at this
          have hout' := ((mem_cut F).mp (h.b_mem_cut hk)).2.2
          rw [← this] at hout'; exact hout' hdX
      · exfalso
        have : d ∈ F.cut (X k) := (mem_cut F).mpr ⟨hdX, hnd', hmX⟩
        rw [h.cut k hk] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hdx rfl
        · exact hdx hx.symm
    · rintro rfl
      refine ⟨⟨hm₃x, hm₃X⟩, ?_, ?_⟩
      · rw [F.mate_mate]; exact Ne.symm hnd
      · rw [F.mate_mate]; intro h'; exact h'.1 rfl
  have := hbr ((X k).erase x) ((Finset.erase_subset x _).trans (h.sub k hk))
  rw [hcut, Finset.card_singleton] at this
  exact this rfl

/-- The cut of `Y ⊆ X k` in the part `B_k`, whose two darts `a k, b k` are dangling. -/
def openCut (F : Frame V) (Y : Finset V) (a b : Dart V) : Finset (Dart V) :=
  (F.cut Y).filter fun d ↦ d ≠ a ∧ d ≠ b

/-- **The parts are connected.** -/
theorem CycDec.open_conn (h : F.CycDec m X a b) (hcon : F.Connected) (hbr : F.Bridgeless)
    {k : ℕ} (hk : k < m) {Y : Finset V} (hY : Y ⊆ X k) (hne : Y.Nonempty) (hYX : Y ≠ X k) :
    (F.openCut Y (a k) (b k)).Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  have hsub : F.cut Y ⊆ {a k, b k} := by
    intro d hd
    by_contra hd'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
    have : d ∈ F.openCut Y (a k) (b k) := Finset.mem_filter.mpr ⟨hd, hd'⟩
    rw [hc] at this; exact Finset.notMem_empty _ this
  have hYv : Y ⊆ F.vs := hY.trans (h.sub k hk)
  have hYne : Y ≠ F.vs := fun e ↦ h.ne_vs hk (Finset.Subset.antisymm (h.sub k hk) (e ▸ hY))
  have h1 := hbr Y hYv
  have h0 := hcon.2 Y hYv hne hYne
  have hcard : (F.cut Y).card = 2 := by
    have := Finset.card_le_card hsub
    have h2 : ({a k, b k} : Finset (Dart V)).card = 2 := Finset.card_pair (h.ab k hk)
    have := h0.card_pos
    omega
  have heq : F.cut Y = {a k, b k} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair (h.ab k hk)])
  have haY : (a k).1 ∈ Y := ((mem_cut F).mp (heq ▸ (by simp : a k ∈ ({a k, b k} : Finset _)))).1
  have hbY : (b k).1 ∈ Y := ((mem_cut F).mp (heq ▸ (by simp : b k ∈ ({a k, b k} : Finset _)))).1
  -- the rest of the part would be cut off
  have hZ : F.cut (X k \ Y) = ∅ := by
    ext d
    simp only [Finset.notMem_empty, iff_false]
    intro hd
    rcases (cut_diff hY).mp hd with ⟨hdX, hdY⟩ | ⟨hmY, hdX⟩
    · rw [h.cut k hk] at hdX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdX
      rcases hdX with rfl | rfl
      · exact hdY haY
      · exact hdY hbY
    · rw [heq] at hmY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmY
      rcases hmY with he | he
      · rw [F.mate_eq_iff] at he
        exact ((mem_cut F).mp (h.a_mem_cut hk)).2.2 (he ▸ hdX)
      · rw [F.mate_eq_iff] at he
        exact ((mem_cut F).mp (h.b_mem_cut hk)).2.2 (he ▸ hdX)
  have hZne : (X k \ Y).Nonempty := Finset.sdiff_nonempty.mpr fun h' ↦
    hYX (Finset.Subset.antisymm hY h')
  have hZv : X k \ Y ⊆ F.vs := Finset.sdiff_subset.trans (h.sub k hk)
  have hZvne : X k \ Y ≠ F.vs := by
    intro e
    obtain ⟨y, hy⟩ := hne
    have : y ∈ X k \ Y := e ▸ hYv hy
    exact (Finset.mem_sdiff.mp this).2 hy
  have := hcon.2 _ hZv hZne hZvne
  rw [hZ] at this
  exact Finset.not_nonempty_empty this

/-- **The parts of a maximal cyclic decomposition are bridgeless.** -/
theorem CycDec.open_bridgeless (h : F.CycDec m X a b) (hbr : F.Bridgeless)
    (hmax : ∀ m' X' a' b', F.CycDec m' X' a' b' → m' ≤ m) {k : ℕ} (hk : k < m)
    {Y : Finset V} (hY : Y ⊆ X k) : (F.openCut Y (a k) (b k)).card ≠ 1 := by
  intro h1
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
  have hgm : g ∈ F.openCut Y (a k) (b k) := by rw [hg]; simp
  simp only [openCut, Finset.mem_filter] at hgm
  obtain ⟨hgY, hga, hgb⟩ := hgm
  have hcutY : ∀ d, d ∈ F.cut Y ↔ d = g ∨ (d = a k ∧ (a k).1 ∈ Y) ∨ (d = b k ∧ (b k).1 ∈ Y) := by
    intro d
    constructor
    · intro hd
      by_cases hda : d = a k
      · subst hda; exact Or.inr (Or.inl ⟨rfl, ((mem_cut F).mp hd).1⟩)
      · by_cases hdb : d = b k
        · subst hdb; exact Or.inr (Or.inr ⟨rfl, ((mem_cut F).mp hd).1⟩)
        · have : d ∈ F.openCut Y (a k) (b k) := Finset.mem_filter.mpr ⟨hd, hda, hdb⟩
          rw [hg] at this; exact Or.inl (Finset.mem_singleton.mp this)
    · rintro (rfl | ⟨rfl, h'⟩ | ⟨rfl, h'⟩)
      · exact hgY
      · exact (mem_cut_of_sub hY (h.a_mem_cut hk)).mpr h'
      · exact (mem_cut_of_sub hY (h.b_mem_cut hk)).mpr h'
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
  have hYv : Y ⊆ F.vs := hY.trans (h.sub k hk)
  have hZv : X k \ Y ⊆ F.vs := Finset.sdiff_subset.trans (h.sub k hk)
  -- the cut of the other side
  have hcutZ : ∀ d, d ∈ F.cut (X k \ Y) ↔ d = F.mate g ∨ (d = a k ∧ (a k).1 ∉ Y) ∨
      (d = b k ∧ (b k).1 ∉ Y) := by
    intro d
    rw [cut_diff hY]
    constructor
    · rintro (⟨hdX, hdY⟩ | ⟨hmY, hdX⟩)
      · rw [h.cut k hk] at hdX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdX
        rcases hdX with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, hdY⟩)
        · exact Or.inr (Or.inr ⟨rfl, hdY⟩)
      · rcases (hcutY _).mp hmY with he | ⟨he, -⟩ | ⟨he, -⟩
        · left; rw [← he, F.mate_mate]
        · rw [F.mate_eq_iff] at he
          exact absurd (he ▸ hdX) ((mem_cut F).mp (h.a_mem_cut hk)).2.2
        · rw [F.mate_eq_iff] at he
          exact absurd (he ▸ hdX) ((mem_cut F).mp (h.b_mem_cut hk)).2.2
    · rintro (rfl | ⟨rfl, h'⟩ | ⟨rfl, h'⟩)
      · right; rw [F.mate_mate]; exact ⟨hgY, hgX⟩
      · left; exact ⟨h.a_mem_cut hk, h'⟩
      · left; exact ⟨h.b_mem_cut hk, h'⟩
  by_cases haY : (a k).1 ∈ Y <;> by_cases hbY : (b k).1 ∈ Y
  · -- both ends inside: the rest of the part hangs on one edge
    have : F.cut (X k \ Y) = {F.mate g} := by
      ext d; rw [hcutZ, Finset.mem_singleton]; tauto
    have := hbr _ hZv
    rw [‹F.cut (X k \ Y) = _›, Finset.card_singleton] at this
    exact this rfl
  · -- refine: `Y ∋ a k`, `X k \ Y ∋ b k`
    have hc₁ : F.cut Y = {a k, g} := by
      ext d; rw [hcutY]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hc₂ : F.cut (X k \ Y) = {F.mate g, b k} := by
      ext d; rw [hcutZ]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have := hmax _ _ _ _ (h.refine hk hY rfl hc₁ hc₂ haY hgYv (Finset.mem_sdiff.mpr ⟨hgX, hgY'⟩)
      (Finset.mem_sdiff.mpr ⟨h.memB k hk, hbY⟩) (Ne.symm hga) hmgb)
    omega
  · -- refine: `X k \ Y ∋ a k`, `Y ∋ b k`
    have hc₁ : F.cut (X k \ Y) = {a k, F.mate g} := by
      ext d; rw [hcutZ]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hc₂ : F.cut Y = {F.mate (F.mate g), b k} := by
      rw [F.mate_mate]
      ext d; rw [hcutY]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hYeq : Y = X k \ (X k \ Y) := (Finset.sdiff_sdiff_eq_self hY).symm
    have := hmax _ _ _ _ (h.refine hk Finset.sdiff_subset hYeq hc₁ hc₂
      (Finset.mem_sdiff.mpr ⟨h.memA k hk, haY⟩) (Finset.mem_sdiff.mpr ⟨hgX, hgY'⟩)
      (by rw [F.mate_mate]; exact hgYv) hbY (Ne.symm hmga) (by rw [F.mate_mate]; exact hgb))
    omega
  · -- no end inside: a bridge
    have : F.cut Y = {g} := by
      ext d; rw [hcutY, Finset.mem_singleton]; tauto
    have := hbr _ hYv
    rw [‹F.cut Y = _›, Finset.card_singleton] at this
    exact this rfl

end Frame

end GraphPuzzles.EvenCycles
