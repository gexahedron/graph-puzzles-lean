module

public import GraphPuzzles.EvenCycles.AlgoCycle9

@[expose] public section

/-!
# Lemma 7.1, part 10: the algorithm and its correctness

The algorithm of the proof of Lemma 7.1 (paper, §7), on a frame with vertex set
`{0, …, n-1}` given by adjacency bit vectors (`AdjEnc`):

* `B = ({0}, ∅)` and `C` a cycle of `G - 0` found by depth-first search (`indCycV`);
* step (i): `loop1V` (part 5);
* steps (ii)–(iv): `step2V`. It computes the bridges of `O = G - V(C)` and the leaves of the
  bridge-block tree; if there are at most two leaves (`Θ` is a path) it returns `C`; else if a
  leaf `{x}` avoids `B` it replaces `C` by `C'` (step (iii), back to (ii), `innerV`); else it
  replaces `B` by `B' = G - V(Π(ℓ*))` and `C` by a cycle of `ℓ*` (step (iv), back to (i),
  `outerV`).

`B` is stored as the bit vector `W` of its vertex set; the proof of Lemma 5.1 only uses the
vertex set of `B` (connected and bridgeless: `TEC`). Fuel: `n + 1` for every loop, with the
measures `|V(R)|` (step (i)), `|V(C)|` (steps (ii)–(iii)) and `|V(B)|` (the outer loop).

`indCycV_spec`: the output is an induced cycle with the conclusion of Lemma 5.1
(`Frame.Concl51`, exactly the statement of `Frame.lemma_5_1`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V]

/-- **The conclusion of Lemma 5.1** for the vertex set `Z` of a cycle: `C` is induced,
`G - V(C)` is nonempty and connected, and its bridge-block tree is a path (no three pairwise
disjoint sides of bridges). This is the body of `Frame.lemma_5_1`. -/
def Concl51 (F : Frame V) (Z : Finset V) : Prop :=
  Z ⊆ F.vs ∧ F.ICyc Z ∧ (F.vs \ Z).Nonempty ∧ F.RConn (F.vs \ Z) ∧
    ∀ X₁ X₂ X₃, F.IsSide (F.vs \ Z) X₁ → F.IsSide (F.vs \ Z) X₂ → F.IsSide (F.vs \ Z) X₃ →
      Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False

end Frame

namespace Algo

open Frame

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

/-! ### The programs -/

/-- **Steps (ii)–(iv)**: `inl C` (return `C`), `inr (inl C')` (step (iii), back to (ii)),
`inr (inr (W', C'))` (step (iv), back to (i)). -/
def step2V (n : ℕ) (adj : List ℕ) (W : ℕ) (c : List ℕ) : List ℕ ⊕ (List ℕ ⊕ (ℕ × List ℕ)) :=
  match tripleV (leavesV (famV n adj (outV n c))) with
  | none => .inl c
  | some _ =>
    match singleV W (leavesV (famV n adj (outV n c))) with
    | some l => .inr (.inl (cutV adj c l.log2))
    | none =>
      match chooseV n W ((famV n adj (outV n c)).filter (noTwoV (famV n adj (outV n c))))
          (leavesV (famV n adj (outV n c))) with
      | some (l, P) => .inr (.inr (sd (2 ^ n - 1) P, dfsV adj n l l.log2))
      | none => .inl c

/-- Steps (ii)–(iii) repeated, with fuel. -/
def innerV (n : ℕ) (adj : List ℕ) (W : ℕ) : ℕ → List ℕ → List ℕ ⊕ (ℕ × List ℕ)
  | 0, c => .inl c
  | f + 1, c =>
    match step2V n adj W c with
    | .inl c' => .inl c'
    | .inr (.inl c') => innerV n adj W f c'
    | .inr (.inr p) => .inr p

/-- The main loop, with fuel: step (i), then steps (ii)–(iv). -/
def outerV (n : ℕ) (adj : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, c => c
  | f + 1, W, c =>
    match innerV n adj W (n + 1) (loop1V n adj (n + 1) c) with
    | .inl c' => c'
    | .inr (W', c') => outerV n adj f W' c'

/-- **The algorithm of Lemma 7.1**: `B = ({0}, ∅)`, `C` a cycle of `G - 0` found by depth-first
search from `1`, then the main loop. -/
def indCycV (n : ℕ) (adj : List ℕ) : List ℕ :=
  outerV n adj (n + 1) 1 (dfsV adj n (sd (2 ^ n - 1) 1) 1)

/-! ### Steps (ii)–(iv) -/

section Step2

variable (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) {W : ℕ} (hW0 : 0 ∈ dec n W)
  (hWt : F.TEC (dec n W)) {c : List ℕ} (hcW : ∀ y ∈ c, y < n ∧ y ∉ dec n W) (hc : CycL F c)
  (hZ : F.ICyc c.toFinset) (hO : F.RConn (F.vs \ c.toFinset))
include he hs h3 hW0 hWt hcW hc hZ hO

theorem rconn_outV : F.RConn (dec n (outV n c)) := by rwa [dec_outV he hW0 hcW]

theorem leaves_lt {l : ℕ} (hl : l ∈ leavesV (famV n adj (outV n c))) : l < 2 ^ n :=
  famV_lt he hs (List.mem_of_mem_filter hl)

/-- No three distinct leaves: no three pairwise disjoint sides. -/
theorem no_three (h : tripleV (leavesV (famV n adj (outV n c))) = none) :
    ∀ X₁ X₂ X₃, F.IsSide (F.vs \ c.toFinset) X₁ → F.IsSide (F.vs \ c.toFinset) X₂ →
      F.IsSide (F.vs \ c.toFinset) X₃ → Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ →
      False := by
  have hOc := rconn_outV he hs h3 hW0 hWt hcW hc hZ hO
  intro X₁ X₂ X₃ h1 h2 h3' d12 d13 d23
  rw [← dec_outV he hW0 hcW] at h1 h2 h3'
  obtain ⟨ℓ₁, s1, hl1, m1⟩ := exists_leaf h1
  obtain ⟨ℓ₂, s2, hl2, m2⟩ := exists_leaf h2
  obtain ⟨ℓ₃, s3, hl3, m3⟩ := exists_leaf h3'
  obtain ⟨a, ha, rfl⟩ := leaf_leavesV he hs hOc ⟨hl1, m1⟩
  obtain ⟨b, hb, rfl⟩ := leaf_leavesV he hs hOc ⟨hl2, m2⟩
  obtain ⟨c', hc', rfl⟩ := leaf_leavesV he hs hOc ⟨hl3, m3⟩
  have ne : ∀ {X Y : Finset ℕ} {x y : ℕ}, Disjoint X Y → dec n x ⊆ X → dec n y ⊆ Y →
      (dec n x).Nonempty → x ≠ y := by
    rintro X Y x y hXY hx hy ⟨z, hz⟩ rfl
    exact Finset.disjoint_left.mp hXY (hx hz) (hy hz)
  exact tripleV_none h ha hb hc' (ne d12 s1 s2 hl1.2.1) (ne d13 s1 s3 hl1.2.1)
    (ne d23 s2 s3 hl2.2.1)

/-- Three distinct leaves are pairwise disjoint. -/
theorem three_leaves {a b c' : ℕ} (h : tripleV (leavesV (famV n adj (outV n c))) = some (a, b, c')) :
    a ∈ leavesV (famV n adj (outV n c)) ∧ b ∈ leavesV (famV n adj (outV n c)) ∧
      c' ∈ leavesV (famV n adj (outV n c)) ∧ Disjoint (dec n a) (dec n b) ∧
      Disjoint (dec n a) (dec n c') ∧ Disjoint (dec n b) (dec n c') := by
  have hOc := rconn_outV he hs h3 hW0 hWt hcW hc hZ hO
  obtain ⟨ha, hb, hc', hab, hac, hbc⟩ := tripleV_some h
  have lt := fun {x} (hx : x ∈ leavesV (famV n adj (outV n c))) =>
    leaves_lt he hs h3 hW0 hWt hcW hc hZ hO hx
  have dj : ∀ {x y}, x ∈ leavesV (famV n adj (outV n c)) → y ∈ leavesV (famV n adj (outV n c)) →
      x ≠ y → Disjoint (dec n x) (dec n y) := fun hx hy hxy =>
    leaf_disj hOc (leavesV_leaf he hs hOc hx) (leavesV_leaf he hs hOc hy)
      fun h => hxy (eq_of_dec_eq (lt hx) (lt hy) h)
  exact ⟨ha, hb, hc', dj ha hb hab, dj ha hc' hac, dj hb hc' hbc⟩

/-- **Steps (ii)–(iv)**, the three outcomes. -/
theorem step2V_spec :
    (∀ c', step2V n adj W c = .inl c' → c' = c ∧
      ∀ X₁ X₂ X₃, F.IsSide (F.vs \ c.toFinset) X₁ → F.IsSide (F.vs \ c.toFinset) X₂ →
        F.IsSide (F.vs \ c.toFinset) X₃ → Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ →
        False) ∧
    (∀ c', step2V n adj W c = .inr (.inl c') → CycL F c' ∧ (∀ y ∈ c', y < n ∧ y ∉ dec n W) ∧
      F.ICyc c'.toFinset ∧ F.RConn (F.vs \ c'.toFinset) ∧ c'.length < c.length) ∧
    (∀ W' c', step2V n adj W c = .inr (.inr (W', c')) → 0 ∈ dec n W' ∧ F.TEC (dec n W') ∧
      (dec n W).card < (dec n W').card ∧ CycL F c' ∧ (∀ y ∈ c', y < n ∧ y ∉ dec n W')) := by
  classical
  have hcub := he.cub
  have hOc := rconn_outV he hs h3 hW0 hWt hcW hc hZ hO
  have hOd := dec_outV he hW0 hcW (adj := adj)
  set fam := famV n adj (outV n c) with hfam
  set L := leavesV fam with hL
  have hZv : c.toFinset ⊆ F.vs := fun y hy => (mem_vs he).mpr (hcW y (List.mem_toFinset.mp hy)).1
  have hWO : dec n W ⊆ dec n (outV n c) := by
    intro y hy
    rw [hOd, Finset.mem_sdiff, mem_vs he, List.mem_toFinset]
    exact ⟨(mem_dec.mp hy).1, fun h => (hcW y h).2 hy⟩
  have hLlt : ∀ y ∈ L, y < 2 ^ n := fun y hy => leaves_lt he hs h3 hW0 hWt hcW hc hZ hO hy
  unfold step2V
  rw [← hfam, ← hL]
  split
  · next hnone =>
    refine ⟨fun c' h => ⟨(Sum.inl.inj h).symm, no_three he hs h3 hW0 hWt hcW hc hZ hO hnone⟩,
      fun c' h => absurd h (by simp), fun W' c' h => absurd h (by simp)⟩
  · next tr htr =>
    obtain ⟨a, b, c₃⟩ := tr
    obtain ⟨ha, hb, hc₃, dab, dac, dbc⟩ := three_leaves he hs h3 hW0 hWt hcW hc hZ hO htr
    have la := leavesV_leaf he hs hOc ha
    have lb := leavesV_leaf he hs hOc hb
    have lc := leavesV_leaf he hs hOc hc₃
    rw [hOd] at la lb lc
    have h6 : 6 ≤ c.length := by
      rw [← List.toFinset_card_of_nodup hc.1]
      exact six_le_card hcub h3 hZv hZ la.1 lb.1 lc.1 dab dac dbc
    split
    · next l hl =>
      obtain ⟨hlL, -, hdl, hxW⟩ := singleV_some hl hLlt
      have hll := leavesV_leaf he hs hOc hlL
      rw [hOd, hdl] at hll
      obtain ⟨k1, k2, k3, k4, k5, -⟩ := cutV_spec he hs hcW hc hZ hO hll.1 hxW h6
      refine ⟨fun c' h => absurd h (by simp), fun c' h => ?_, fun W' c' h => absurd h (by simp)⟩
      simp only [Sum.inr.injEq, Sum.inl.injEq] at h
      subst h
      exact ⟨k1, k2, k3, k4, k5⟩
    · next hnone1 =>
      split
      · next l P hch =>
        refine ⟨fun c' h => absurd h (by simp), fun c' h => absurd h (by simp), fun W' c' h => ?_⟩
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlL, hPf, hlP, hPW⟩ := chooseV_some he hs hOc hch
        have hPs := famV_side he hs hPf
        have hPlt := famV_lt he hs hPf
        have hll := leavesV_leaf he hs hOc hlL
        have hlt := hLlt l hlL
        -- the leaf has at least two vertices
        have hbig : 2 ≤ (dec n l).card := by
          by_contra hsmall
          obtain ⟨x, hx⟩ := hll.1.2.1
          have hlx : dec n l = {x} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hx, fun y hy => Finset.card_le_one.mp (by omega) y hy x hx⟩
          have hxW := singleV_none hnone1 hLlt hlL hlx
          exact Finset.disjoint_left.mp hPW (hlP hx) hxW
        have hmd := leaf_md2 hOc hll hbig
        have hl0 : l ≠ 0 := by
          intro h; rw [h, dec_zero] at hbig; simp at hbig
        obtain ⟨hcy, hcin⟩ := dfsV_spec he hs hmd.2 (testBit_log2_mem hlt hl0)
        have hdW' : dec n (sd (2 ^ n - 1) P) = F.vs \ dec n P := by
          rw [dec_sd, dec_full, he.vs]
        rw [hOd] at hPs
        refine ⟨?_, ?_, ?_, hcy, fun y hy => ?_⟩
        · rw [hdW', Finset.mem_sdiff, mem_vs he]
          exact ⟨(mem_dec.mp hW0).1, fun h => Finset.disjoint_left.mp hPW h hW0⟩
        · rw [hdW']; exact tec_compl_side hcub h3 hZv hZ hPs
        · rw [hdW']
          have hsub : dec n W ∪ c.toFinset ⊆ F.vs \ dec n P := by
            intro y hy
            rcases Finset.mem_union.mp hy with hy | hy
            · exact Finset.mem_sdiff.mpr ⟨(mem_vs he).mpr (mem_dec.mp hy).1,
                fun h => Finset.disjoint_left.mp hPW h hy⟩
            · exact Finset.mem_sdiff.mpr ⟨hZv hy, fun h =>
                (Finset.mem_sdiff.mp (hPs.1 h)).2 hy⟩
          have hdisj : Disjoint (dec n W) c.toFinset := Finset.disjoint_left.mpr fun y hy h =>
            (hcW y (List.mem_toFinset.mp h)).2 hy
          have := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at this
          have := hZ.1.card_pos
          omega
        · have hyl := hcin y hy
          refine ⟨(mem_dec.mp hyl).1, ?_⟩
          rw [hdW', Finset.mem_sdiff, not_and, not_not]
          exact fun _ => hlP hyl
      · next hnone2 =>
        exfalso
        have hWne : (dec n W).Nonempty := ⟨0, hW0⟩
        exact chooseV_ne_none he hs hOc hWt hWne hWO ha hb hc₃ dab dac dbc hnone2

end Step2

/-! ### The loops -/

theorem length_le_of_cycL {c : List ℕ} (hc : CycL F c) (hcn : ∀ y ∈ c, y < n) : c.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hc.1]
  calc c.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun y hy => Finset.mem_range.mpr (hcn y (List.mem_toFinset.mp hy))
    _ = n := Finset.card_range n

/-- **Steps (ii)–(iii)**, the loop. -/
theorem innerV_spec (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) {W : ℕ}
    (hW0 : 0 ∈ dec n W) (hWt : F.TEC (dec n W)) :
    ∀ (f : ℕ) (c : List ℕ), (∀ y ∈ c, y < n ∧ y ∉ dec n W) → CycL F c → F.ICyc c.toFinset →
      F.RConn (F.vs \ c.toFinset) → c.length ≤ f →
      (∀ c', innerV n adj W f c = .inl c' → CycL F c' ∧ (∀ y ∈ c', y < n ∧ y ∉ dec n W) ∧
        F.Concl51 c'.toFinset) ∧
      (∀ W' c', innerV n adj W f c = .inr (W', c') → 0 ∈ dec n W' ∧ F.TEC (dec n W') ∧
        (dec n W).card < (dec n W').card ∧ CycL F c' ∧ (∀ y ∈ c', y < n ∧ y ∉ dec n W'))
  | 0, c, _, hc, _, _, hf => by have := hc.2.1; omega
  | f + 1, c, hcW, hc, hZ, hO, hf => by
    obtain ⟨s1, s2, s3⟩ := step2V_spec he hs h3 hW0 hWt hcW hc hZ hO
    unfold innerV
    split
    · next c' h =>
      obtain ⟨rfl, hno⟩ := s1 c' h
      refine ⟨fun c'' h' => ?_, fun W' c'' h' => absurd h' (by simp)⟩
      simp only [Sum.inl.injEq] at h'
      subst h'
      refine ⟨hc, hcW, fun y hy => (mem_vs he).mpr (hcW y (List.mem_toFinset.mp hy)).1, hZ,
        ⟨0, ?_⟩, hO, hno⟩
      rw [Finset.mem_sdiff, mem_vs he, List.mem_toFinset]
      exact ⟨(mem_dec.mp hW0).1, fun h => (hcW 0 h).2 hW0⟩
    · next c' h =>
      obtain ⟨k1, k2, k3, k4, k5⟩ := s2 c' h
      exact innerV_spec he hs h3 hW0 hWt f c' k2 k1 k3 k4 (by omega)
    · next p h =>
      obtain ⟨W', c'⟩ := p
      refine ⟨fun c'' h' => absurd h' (by simp), fun W'' c'' h' => ?_⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact s3 W' c' h

/-- **The main loop.** -/
theorem outerV_spec (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) :
    ∀ (f W : ℕ) (c : List ℕ), 0 ∈ dec n W → F.TEC (dec n W) → CycL F c →
      (∀ y ∈ c, y < n ∧ y ∉ dec n W) → n + 1 ≤ f + (dec n W).card →
      F.Concl51 (outerV n adj f W c).toFinset
  | 0, W, c, _, _, _, _, hf => by have := card_dec_le (n := n) W; omega
  | f + 1, W, c, hW0, hWt, hc, hcW, hf => by
    obtain ⟨c1, c1W, c1Z, c1O⟩ := loop1V_spec he hs h3 hW0 hWt (n + 1) c hc hcW (by omega)
    have hlen := length_le_of_cycL c1 fun y hy => (c1W y hy).1
    obtain ⟨i1, i2⟩ := innerV_spec he hs h3 hW0 hWt (n + 1) _ c1W c1 c1Z c1O (by omega)
    unfold outerV
    split
    · next c' h => exact (i1 c' h).2.2
    · next W' c' h =>
      obtain ⟨k1, k2, k3, k4, k5⟩ := i2 W' c' h
      exact outerV_spec he hs h3 f W' c' k1 k2 k4 k5 (by omega)

/-- **Correctness of the algorithm of Lemma 7.1** (core form). -/
theorem indCycV_spec (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) (hn : 2 ≤ n) :
    F.Concl51 (indCycV n adj).toFinset := by
  have hcub := he.cub
  have h0 : (0 : ℕ) ∈ dec n 1 := by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, dec_single (by omega)]; exact Finset.mem_singleton_self 0
  have hd1 : dec n 1 = {0} := by rw [show (1 : ℕ) = 2 ^ 0 from rfl, dec_single (by omega)]
  have hA : dec n (sd (2 ^ n - 1) 1) = F.vs \ {0} := by rw [dec_sd, dec_full, hd1, he.vs]
  have h0v : (0 : ℕ) ∈ F.vs := (mem_vs he).mpr (by omega)
  have hmd : ∀ y ∈ dec n (sd (2 ^ n - 1) 1), 2 ≤ F.dg (dec n (sd (2 ^ n - 1) 1)) y := by
    intro y hy
    rw [hA] at hy ⊢
    have hyv := (Finset.mem_sdiff.mp hy).1
    have := dg_compl (Finset.singleton_subset_iff.mpr h0v) hyv
    have := dg_singleton_le hs (u := 0) hyv
    omega
  have h1 : (1 : ℕ) ∈ dec n (sd (2 ^ n - 1) 1) := by
    rw [hA, Finset.mem_sdiff, mem_vs he, Finset.mem_singleton]; omega
  obtain ⟨hcy, hcin⟩ := dfsV_spec he hs hmd h1
  refine outerV_spec he hs h3 (n + 1) 1 _ h0 (by rw [hd1]; exact tec_singleton 0) hcy ?_
    (by omega)
  intro y hy
  have := hcin y hy
  rw [hA, Finset.mem_sdiff, mem_vs he, Finset.mem_singleton] at this
  rw [hd1, Finset.mem_singleton]
  exact this

end Algo

end GraphPuzzles.EvenCycles
