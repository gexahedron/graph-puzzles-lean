module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The three edge ends at a vertex under a signed pair

The table of the values of `F` and `U` at the three edge ends of a vertex (`local_table`), from which
all local assertions of Lemma 13.1 of *Graph Puzzles IV.9* are read off, and some identities for
weights.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JLocal

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The edge ends at `v`. -/
def ends (G : LoopMultigraph V E) (v : V) : Finset (E × Fin 2) :=
  Finset.univ.filter fun h ↦ G.endAt h.1 h.2 = v

omit [DecidableEq E] in
theorem card_ends (G : LoopMultigraph V E) (v : V) : (ends G v).card = G.degree v := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Fintype.card_subtype]
  rfl

theorem degreeIn_eq (G : LoopMultigraph V E) (S : Finset E) (v : V) :
    G.degreeIn S v = ((ends G v).filter fun h ↦ h.1 ∈ S).card := by
  unfold LoopMultigraph.degreeIn ends
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
  exact and_comm

omit [DecidableEq E] in
theorem sum_ends (G : LoopMultigraph V E) (v : V) (A B : E → ℤ) :
    ∑ e, ((if G.endAt e 0 = v then A e else 0) + (if G.endAt e 1 = v then B e else 0)) =
      ∑ h ∈ ends G v, if h.2 = 0 then A h.1 else B h.1 := by
  unfold ends
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp

/-- The value of an assignment at an edge end, in the direction leaving the vertex. -/
def val (w : E → ℤ) (h : E × Fin 2) : ℤ := if h.2 = 0 then w h.1 else -w h.1

/-- The sign of a colour: `1` for black, `-1` for white. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

omit [DecidableEq E] in
theorem div_ends (G : LoopMultigraph V E) (w : E → ℤ) (v : V) :
    divergence G w v = ∑ h ∈ ends G v, val w h := by
  unfold val
  rw [← sum_ends G v w fun e ↦ -w e]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

/-- A graph with a matching `M` and a bipartition of the graph without `M` has no loops. -/
theorem loopless {G : LoopMultigraph V E} {M : Finset E} {c : V → Bool} (hM : IsMatching G M)
    (hc : IsBipartition G M c) (e : E) : G.endAt e 0 ≠ G.endAt e 1 := by
  intro h
  by_cases he : e ∈ M
  · have h1 := hM (G.endAt e 0)
    rw [degreeIn_eq] at h1
    have := Finset.card_le_one.mp h1 (e, 0) (by simp [ends, he]) (e, 1) (by simp [ends, he, ← h])
    simp at this
  · exact hc e he (congrArg c h)

omit [DecidableEq V] [DecidableEq E] in
theorem colour_other {G : LoopMultigraph V E} {M : Finset E} {c : V → Bool}
    (hc : IsBipartition G M c) {e : E} (he : e ∉ M) :
    c (G.endAt e 0) = !c (G.endAt e 1) := by
  have := hc e he
  revert this
  cases c (G.endAt e 0) <;> cases c (G.endAt e 1) <;> simp

/-- The table at a vertex: the values of `(F, U)` at the three edge ends are `(0, s)`, `(a, t)`,
`(-a, -s)`, where `a = ± 1`, `s` is the sign of the colour, and `t` is `-s` at a hole and `0` at
the other vertices. -/
theorem local_table {G : LoopMultigraph V E} (hd : ∀ v, G.degree v = 3) {M L : Finset E}
    {c : V → Bool} {F U : E → ℤ} (h : IsSignedPair G M L c F U) (v : V) :
    ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ ∀ φ : ℤ → ℤ → ℤ,
      ∑ e, ((if G.endAt e 0 = v then φ (F e) (U e) else 0) +
        (if G.endAt e 1 = v then φ (-F e) (-U e) else 0)) =
      φ 0 (sgn (c v)) + φ a (if v ∈ missed G M then -sgn (c v) else 0) +
        φ (-a) (-sgn (c v)) := by
  obtain ⟨hM, -, hc, hML, hL, hF0, hF1, hFd, hU0, hUL, hUR⟩ := h
  have hφ : ∀ φ : ℤ → ℤ → ℤ, ∑ e, ((if G.endAt e 0 = v then φ (F e) (U e) else 0) +
        (if G.endAt e 1 = v then φ (-F e) (-U e) else 0)) =
      ∑ h ∈ ends G v, φ (val F h) (val U h) := by
    intro φ
    rw [sum_ends G v (fun e ↦ φ (F e) (U e)) fun e ↦ φ (-F e) (-U e)]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    unfold val
    split_ifs <;> rfl
  have mem : ∀ h, h ∈ ends G v ↔ G.endAt h.1 h.2 = v := fun h ↦ by simp [ends]
  have vL : ∀ h ∈ ends G v, h.1 ∈ L → val F h = 0 ∧ val U h = sgn (c v) := by
    rintro ⟨e, i⟩ h1 h2
    have h3 := (mem _).mp h1
    have h4 := colour_other hc (Finset.disjoint_right.mp hML h2)
    dsimp only at h2 h3
    subst h3
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simp [val, hF0 e h2, hUL e h2, sgn]
    · simp only [val, hF0 e h2, hUL e h2, sgn, h4, one_ne_zero, ↓reduceIte]
      cases c (G.endAt e 1) <;> simp
  have vM : ∀ h : E × Fin 2, h.1 ∈ M → val U h = 0 := by
    intro h h2
    simp [val, hU0 _ h2]
  have vR : ∀ h ∈ ends G v, h.1 ∉ M → h.1 ∉ L → val U h = -sgn (c v) := by
    rintro ⟨e, i⟩ h1 h2 h5
    have h3 := (mem _).mp h1
    have h4 := colour_other hc h2
    dsimp only at h2 h3 h5
    subst h3
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · simp only [val, hUR e h2 h5, sgn, ↓reduceIte]
      cases c (G.endAt e 0) <;> simp
    · simp only [val, hUR e h2 h5, sgn, h4, one_ne_zero, ↓reduceIte]
      cases c (G.endAt e 1) <;> simp
  have vF : ∀ h : E × Fin 2, h.1 ∉ L → val F h = 1 ∨ val F h = -1 := by
    intro h h2
    unfold val
    rcases hF1 _ h2 with h3 | h3 <;> rw [h3] <;> split_ifs <;> simp
  have hL1 := hL v
  rw [degreeIn_eq, Finset.card_eq_one] at hL1
  obtain ⟨h1, hh1⟩ := hL1
  have m1 : h1 ∈ ends G v ∧ h1.1 ∈ L := 
    Finset.mem_filter.mp (hh1.symm ▸ Finset.mem_singleton_self h1 :
      h1 ∈ (ends G v).filter fun h ↦ h.1 ∈ L)
  have hcard : ((ends G v).erase h1).card = 2 := by
    rw [Finset.card_erase_of_mem m1.1, card_ends, hd]
  obtain ⟨h2, h3, h23, he⟩ := Finset.card_eq_two.mp hcard
  have m2 : h2 ∈ (ends G v).erase h1 := by rw [he]; simp
  have m3 : h3 ∈ (ends G v).erase h1 := by rw [he]; simp
  have nL : ∀ h ∈ (ends G v).erase h1, h.1 ∉ L := by
    intro h hh hl
    have : h ∈ (ends G v).filter fun h ↦ h.1 ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hh, hl⟩
    rw [hh1, Finset.mem_singleton] at this
    exact Finset.ne_of_mem_erase hh this
  have l2 := nL _ m2
  have l3 := nL _ m3
  replace m2 := Finset.mem_of_mem_erase m2
  replace m3 := Finset.mem_of_mem_erase m3
  have hsum : ∀ ψ : E × Fin 2 → ℤ, ∑ h ∈ ends G v, ψ h = ψ h1 + (ψ h2 + ψ h3) := by
    intro ψ
    rw [← Finset.add_sum_erase _ _ m1.1, he, Finset.sum_pair h23]
  have hF := hFd v
  rw [div_ends, hsum, (vL _ m1.1 m1.2).1] at hF
  have key : ∀ x y : E × Fin 2, val F x + val F y = 0 → x.1 ∉ L →
      (∀ φ : ℤ → ℤ → ℤ, ∑ h ∈ ends G v, φ (val F h) (val U h) =
        φ (val F h1) (val U h1) + (φ (val F x) (val U x) + φ (val F y) (val U y))) →
      val U x = (if v ∈ missed G M then -sgn (c v) else 0) → val U y = -sgn (c v) →
      ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ ∀ φ : ℤ → ℤ → ℤ,
        ∑ e, ((if G.endAt e 0 = v then φ (F e) (U e) else 0) +
          (if G.endAt e 1 = v then φ (-F e) (-U e) else 0)) =
        φ 0 (sgn (c v)) + φ a (if v ∈ missed G M then -sgn (c v) else 0) +
          φ (-a) (-sgn (c v)) := by
    intro x y hxy hx hs ux uy
    refine ⟨val F x, vF x hx, fun φ ↦ ?_⟩
    rw [hφ, hs, (vL _ m1.1 m1.2).1, (vL _ m1.1 m1.2).2, ux, uy,
      show val F y = -val F x by linarith]
    ring
  by_cases hv : v ∈ missed G M
  · have h0 : ∀ h ∈ ends G v, h.1 ∉ M := by
      intro h hh hm
      have := (Finset.mem_filter.mp hv).2
      rw [degreeIn_eq, Finset.card_eq_zero] at this
      have h' : h ∈ (ends G v).filter fun h ↦ h.1 ∈ M := Finset.mem_filter.mpr ⟨hh, hm⟩
      rw [this] at h'
      simp at h'
    refine key h2 h3 (by linarith) l2 (fun φ ↦ hsum _) ?_ (vR _ m3 (h0 _ m3) l3)
    simp only [hv, ↓reduceIte]
    exact vR _ m2 (h0 _ m2) l2
  · have h1' : G.degreeIn M v = 1 := by
      have a := hM v
      have b : G.degreeIn M v ≠ 0 := fun h ↦ hv (by simp [missed, h])
      omega
    rw [degreeIn_eq, Finset.card_eq_one] at h1'
    obtain ⟨m, hm⟩ := h1'
    have mm : m ∈ ends G v ∧ m.1 ∈ M := 
      Finset.mem_filter.mp (hm.symm ▸ Finset.mem_singleton_self m :
        m ∈ (ends G v).filter fun h ↦ h.1 ∈ M)
    have uniq : ∀ h ∈ ends G v, h.1 ∈ M → h = m := by
      intro h a b
      have : h ∈ (ends G v).filter fun h ↦ h.1 ∈ M := Finset.mem_filter.mpr ⟨a, b⟩
      rwa [hm, Finset.mem_singleton] at this
    have hm' : m = h2 ∨ m = h3 := by
      have : m ∈ (ends G v).erase h1 := Finset.mem_erase.mpr
        ⟨fun h ↦ Finset.disjoint_left.mp hML mm.2 (h ▸ m1.2), mm.1⟩
      rw [he] at this
      simpa using this
    rcases hm' with rfl | rfl
    · refine key m h3 (by linarith) l2 (fun φ ↦ hsum _) ?_
        (vR _ m3 (fun h ↦ h23 (uniq _ m3 h).symm) l3)
      simp only [hv, ↓reduceIte]
      exact vM _ mm.2
    · refine key m h2 (by linarith) l3 (fun φ ↦ ?_) ?_
        (vR _ m2 (fun h ↦ h23 (uniq _ m2 h)) l2)
      · rw [hsum]; ring
      · simp only [hv, ↓reduceIte]
        exact vM _ mm.2

/-! ### Weights -/

omit [DecidableEq E] in
theorem outWeight_neg (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) :
    outWeight G (fun e ↦ -w e) Xᶜ = outWeight G w X := by
  unfold outWeight
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1]

omit [DecidableEq E] in
/-- The weight leaving a vertex, as a sum over the edge ends at the vertex. -/
theorem outWeight_single {G : LoopMultigraph V E} (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (w : E → ℤ) (v : V) :
    outWeight G w {v} = ∑ e, ((if G.endAt e 0 = v then max (w e) 0 else 0) +
      (if G.endAt e 1 = v then max (-w e) 0 else 0)) := by
  unfold outWeight
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h := hl e
  by_cases h0 : G.endAt e 0 = v
  · have h1 : G.endAt e 1 ≠ v := fun h1 ↦ h (h0.trans h1.symm)
    simp [h0, h1]
  · simp [h0]

omit [DecidableEq E] in
/-- The two weights across a cut add up to the total weight of its edges. -/
theorem outWeight_add (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) :
    outWeight G w X + outWeight G w Xᶜ = ∑ e ∈ Finset.univ.filter (Crosses G X), |w e| := by
  have hm : ∀ x : ℤ, max x 0 + max (-x) 0 = |x| := fun x ↦ by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
  rw [Finset.sum_filter]
  unfold outWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := hm (w e)
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X
  · simp [Crosses, h0, h1]
  · simp only [Crosses, h0, h1, Finset.mem_compl, not_true_eq_false, not_false_eq_true, and_true,
      and_false, or_false, ↓reduceIte]
    linarith
  · simp only [Crosses, h0, h1, Finset.mem_compl, not_true_eq_false, not_false_eq_true, and_true,
      and_false, or_true, ↓reduceIte]
    linarith
  · simp [Crosses, h0, h1]

omit [DecidableEq E] in
/-- The divergences of an assignment add up to zero. -/
theorem sum_div (G : LoopMultigraph V E) (w : E → ℤ) : ∑ v, divergence G w v = 0 := by
  unfold divergence
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  simp

/-- If each vertex of `X` sends out weight at least two and at most one unit leaves `X`, then `X`
contains a cycle: every vertex of `X` has an arc to another vertex of `X`. -/
theorem hasCycle_of_out {G : LoopMultigraph V E} (w : E → ℤ) (X : Finset V) (hX : X.Nonempty)
    (h2 : ∀ v, 2 ≤ outWeight G w {v}) (h1 : outWeight G w X ≤ 1) : HasCycle G X := by
  have key : ∀ x ∈ X, ∃ e, Inside G X e ∧ tail G (orientationOf w) e = x := by
    intro x hx
    by_contra hno
    push Not at hno
    have : outWeight G w {x} ≤ outWeight G w X := by
      unfold outWeight
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have he := hno e
      simp only [Finset.mem_singleton]
      have p0 := le_max_right (w e) 0
      have p1 := le_max_right (-w e) 0
      refine add_le_add ?_ ?_
      · by_cases a : G.endAt e 0 = x ∧ G.endAt e 1 ≠ x
        · by_cases b : G.endAt e 1 ∈ X
          · have hn : ¬ 0 < w e := fun hp ↦ he ⟨a.1 ▸ hx, b⟩ (by
              simp only [tail, orientationOf, not_lt.mpr hp.le, ↓reduceIte, a.1])
            rw [max_eq_right (not_lt.mp hn)]
            simp
          · simp [a, b, hx]
        · simp only [a, ↓reduceIte]
          split_ifs <;> simp
      · by_cases a : G.endAt e 1 = x ∧ G.endAt e 0 ≠ x
        · by_cases b : G.endAt e 0 ∈ X
          · have hn : ¬ w e < 0 := fun hp ↦ he ⟨b, a.1 ▸ hx⟩ (by
              simp only [tail, orientationOf, hp, ↓reduceIte, a.1])
            rw [max_eq_right (by linarith)]
            simp
          · simp [a, b, hx]
        · simp only [a, ↓reduceIte]
          split_ifs <;> simp
    linarith [h2 x]
  have : Nonempty E := let ⟨x, hx⟩ := hX; let ⟨e, _⟩ := key x hx; ⟨e⟩
  choose! g hg using key
  refine Forest.pigeonStatement V E G Finset.univ X hX ?_
  unfold insideCard
  refine Finset.card_le_card_of_injOn g (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
  · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg x hx).1⟩)
  · rw [← (hg x hx).2, ← (hg y hy).2, hxy]

end JLocal
end FrankPermutation
end GraphPuzzles
