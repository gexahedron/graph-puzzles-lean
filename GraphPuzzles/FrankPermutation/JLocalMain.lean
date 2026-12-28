module

public import GraphPuzzles.FrankPermutation.JLocalBasic

@[expose] public section

/-!
# From a matching to two orientations

The construction of a signed pair, Lemma 13.1 and Lemma 13.2 of *Graph Puzzles IV.9*.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JLocal

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow

universe u v

/-- The construction of a signed pair at the beginning of Section 13.1. -/
theorem signedPairStatement (hD : DirectionStatement.{u, v}) : SignedPairStatement.{u, v} := by
  intro V E _ _ _ _ G hd M L c hM hcard hc hML hL
  obtain ⟨F, ⟨h0, h1⟩, -, h2⟩ := hD V E G Lᶜ
  refine ⟨F, fun e ↦ if e ∈ M then 0 else if e ∈ L then (if c (G.endAt e 0) then 1 else -1)
    else (if c (G.endAt e 0) then -1 else 1), hM, hcard, hc, hML, hL, fun e he ↦ h0 e (by simp [he]),
    fun e he ↦ h1 e (by simp [he]), fun v ↦ h2 v ?_, fun e he ↦ by simp [he], fun e he ↦ ?_,
    fun e he he' ↦ by simp [he, he']⟩
  · have a : G.degreeIn L v + G.degreeIn Lᶜ v = 3 := by
      rw [← hd v, ← card_ends, degreeIn_eq, degreeIn_eq]
      simp only [Finset.mem_compl]
      exact Finset.card_filter_add_card_filter_not _
    have b : G.degreeIn L v = 1 := hL v
    omega
  · simp [he, Finset.disjoint_right.mp hML he]

section Pair

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {M L : Finset E} {c : V → Bool} {F U : E → ℤ}

omit [DecidableEq E] in
/-- Exactly two vertices are missed. -/
theorem card_missed (hM : IsMatching G M) (hcard : 2 * M.card + 2 = Fintype.card V) :
    (missed G M).card = 2 := by
  have h1 : ∑ v, G.degreeIn M v = 2 * M.card := by
    have := Finset.card_eq_sum_card_fiberwise (s := M ×ˢ (Finset.univ : Finset (Fin 2)))
      (t := (Finset.univ : Finset V)) (f := fun h ↦ G.endAt h.1 h.2) fun _ _ ↦ by simp
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at this
    exact this.symm
  have h2 : (missed G M).card + ∑ v, G.degreeIn M v = Fintype.card V := by
    unfold missed
    rw [Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have := hM v
    split_ifs <;> omega
  omega

omit [DecidableEq E] in
/-- The divergence of a combination of `F` and `U`, from the table. -/
theorem div_table {v : V} {a s t : ℤ}
    (h : ∀ φ : ℤ → ℤ → ℤ, ∑ e, ((if G.endAt e 0 = v then φ (F e) (U e) else 0) +
      (if G.endAt e 1 = v then φ (-F e) (-U e) else 0)) = φ 0 s + φ a t + φ (-a) (-s))
    (ψ : ℤ → ℤ → ℤ) (hψ : ∀ x y, ψ (-x) (-y) = -ψ x y) :
    divergence G (fun e ↦ ψ (F e) (U e)) v = ψ 0 s + ψ a t + ψ (-a) (-s) := by
  rw [← h]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hψ]
  split_ifs <;> ring

omit [DecidableEq E] in
/-- The two weights at a vertex, from the table. -/
theorem weight_table (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {v : V} {a s t : ℤ}
    (h : ∀ φ : ℤ → ℤ → ℤ, ∑ e, ((if G.endAt e 0 = v then φ (F e) (U e) else 0) +
      (if G.endAt e 1 = v then φ (-F e) (-U e) else 0)) = φ 0 s + φ a t + φ (-a) (-s))
    (ψ : ℤ → ℤ → ℤ) (hψ : ∀ x y, ψ (-x) (-y) = -ψ x y) :
    outWeight G (fun e ↦ ψ (F e) (U e)) {v} =
        max (ψ 0 s) 0 + max (ψ a t) 0 + max (ψ (-a) (-s)) 0 ∧
      outWeight G (fun e ↦ ψ (F e) (U e)) {v}ᶜ =
        max (-ψ 0 s) 0 + max (-ψ a t) 0 + max (-ψ (-a) (-s)) 0 := by
  constructor
  · rw [outWeight_single hl, ← h fun x y ↦ max (ψ x y) 0]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hψ]
  · have := outWeight_neg G (fun e ↦ -ψ (F e) (U e)) {v}
    simp only [neg_neg] at this
    rw [this, outWeight_single hl, ← h fun x y ↦ max (-ψ x y) 0]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hψ]

/-- Lemma 13.1(i). -/
theorem weights_ge (hd : ∀ v, G.degree v = 3) (h : IsSignedPair G M L c F U) (v : V) :
    2 ≤ outWeight G (fOf F U) {v} ∧ 2 ≤ outWeight G (fOf F U) {v}ᶜ ∧
      2 ≤ outWeight G (gOf F U) {v} ∧ 2 ≤ outWeight G (gOf F U) {v}ᶜ := by
  obtain ⟨a, ha, ht⟩ := local_table hd h v
  have hl := loopless h.1 h.2.2.1
  obtain ⟨f1, f2⟩ := weight_table hl ht (fun x y ↦ x + 2 * y) fun x y ↦ by ring
  obtain ⟨g1, g2⟩ := weight_table hl ht (fun x y ↦ 2 * x - y) fun x y ↦ by ring
  change outWeight G (fOf F U) _ = _ at f1 f2
  change outWeight G (gOf F U) _ = _ at g1 g2
  rw [f1, f2, g1, g2]
  rcases ha with rfl | rfl <;> cases c v <;> by_cases hm : v ∈ missed G M <;>
    simp only [hm, sgn, ↓reduceIte, Bool.false_eq_true] <;> decide

/-- The divergences of `f` and `g` in terms of the colours. -/
theorem div_fg (hd : ∀ v, G.degree v = 3) (h : IsSignedPair G M L c F U) (v : V) :
    divergence G (fOf F U) v = (if v ∈ missed G M then -2 * sgn (c v) else 0) ∧
      divergence G (gOf F U) v = (if v ∈ missed G M then sgn (c v) else 0) := by
  obtain ⟨a, -, ht⟩ := local_table hd h v
  have f1 := div_table ht (fun x y ↦ x + 2 * y) fun x y ↦ by ring
  have g1 := div_table ht (fun x y ↦ 2 * x - y) fun x y ↦ by ring
  change divergence G (fOf F U) _ = _ at f1
  change divergence G (gOf F U) _ = _ at g1
  rw [f1, g1]
  constructor <;> split_ifs <;> ring

/-- The two holes, one of each colour. -/
theorem holes (hd : ∀ v, G.degree v = 3) (h : IsSignedPair G M L c F U) :
    ∃ b w, missed G M = {b, w} ∧ c b = true ∧ c w = false := by
  obtain ⟨x, y, hxy, hm⟩ := Finset.card_eq_two.mp (card_missed h.1 h.2.1)
  have h0 := sum_div G (gOf F U)
  rw [Finset.sum_congr rfl fun v _ ↦ (div_fg hd h v).2, Finset.sum_ite_mem, Finset.univ_inter, hm,
    Finset.sum_pair hxy] at h0
  cases hx : c x <;> cases hy : c y
  · simp [hx, hy, sgn] at h0
  · exact ⟨y, x, by rw [hm, Finset.pair_comm], hy, hx⟩
  · exact ⟨x, y, hm, hx, hy⟩
  · simp [hx, hy, sgn] at h0

/-- Lemma 13.1(ii). -/
theorem holes_div (hd : ∀ v, G.degree v = 3) (h : IsSignedPair G M L c F U) :
    ∃ b w, missed G M = {b, w} ∧ c b = true ∧ c w = false ∧
      (∀ v, divergence G (fOf F U) v = if v = b then -2 else if v = w then 2 else 0) ∧
      ∀ v, divergence G (gOf F U) v = if v = b then 1 else if v = w then -1 else 0 := by
  obtain ⟨b, w, hm, hb, hw⟩ := holes hd h
  refine ⟨b, w, hm, hb, hw, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [(div_fg hd h v).1, hm]
    by_cases h1 : v = b
    · simp [h1, hb, sgn]
    · by_cases h2 : v = w
      · subst h2; simp [h1, hw, sgn]
      · simp [h1, h2]
  · rw [(div_fg hd h v).2, hm]
    by_cases h1 : v = b
    · simp [h1, hb, sgn]
    · by_cases h2 : v = w
      · subst h2; simp [h1, hw, sgn]
      · simp [h1, h2]

/-- The possible values of `F` and `U` on an edge. -/
theorem values (h : IsSignedPair G M L c F U) (e : E) :
    (e ∈ L ∧ F e = 0 ∧ (U e = 1 ∨ U e = -1)) ∨
      (e ∉ L ∧ e ∈ M ∧ (F e = 1 ∨ F e = -1) ∧ U e = 0) ∨
      (e ∉ L ∧ e ∉ M ∧ (F e = 1 ∨ F e = -1) ∧ (U e = 1 ∨ U e = -1)) := by
  obtain ⟨-, -, -, -, -, hF0, hF1, -, hU0, hUL, hUR⟩ := h
  by_cases h1 : e ∈ L
  · refine .inl ⟨h1, hF0 e h1, ?_⟩
    rw [hUL e h1]
    split_ifs <;> simp
  · by_cases h2 : e ∈ M
    · exact .inr (.inl ⟨h1, h2, hF1 e h1, hU0 e h2⟩)
    · refine .inr (.inr ⟨h1, h2, hF1 e h1, ?_⟩)
      rw [hUR e h2 h1]
      split_ifs <;> simp

theorem fg_ne (h : IsSignedPair G M L c F U) (e : E) : fOf F U e ≠ 0 ∧ gOf F U e ≠ 0 := by
  unfold fOf gOf
  rcases values h e with ⟨-, h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩ <;> omega

/-- Every edge has weight one in `f` or in `g`. -/
theorem fg_one (h : IsSignedPair G M L c F U) (e : E) : |fOf F U e| = 1 ∨ |gOf F U e| = 1 := by
  unfold fOf gOf
  rcases values h e with ⟨-, h1, h2 | h2⟩ | ⟨-, -, h1 | h1, h2⟩ | ⟨-, -, h1 | h1, h2 | h2⟩ <;>
    rw [h1, h2] <;> decide

/-- The outdegrees in the orientation of `g`. -/
theorem outDegree_g (hd : ∀ v, G.degree v = 3) (h : IsSignedPair G M L c F U) (v : V) :
    outDegree G (orientationOf (gOf F U)) v = if c v then 1 else 2 := by
  obtain ⟨a, ha, ht⟩ := local_table hd h v
  have h1 : (outDegree G (orientationOf (gOf F U)) v : ℤ) =
      ∑ e, ((if G.endAt e 0 = v then (if 0 < 2 * F e - U e then 1 else 0) else 0) +
        (if G.endAt e 1 = v then (if 0 < 2 * -F e - -U e then 1 else 0) else 0)) := by
    unfold outDegree
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hne := (fg_ne h e).2
    unfold gOf at hne
    simp only [tail, orientationOf, gOf]
    by_cases hs : 2 * F e - U e < 0
    · have a1 : ¬ 0 < 2 * F e - U e := by omega
      have a2 : 0 < 2 * -F e - -U e := by omega
      simp only [hs, a1, a2, ↓reduceIte, ite_self, zero_add]
    · have a1 : 0 < 2 * F e - U e := by omega
      have a2 : ¬ 0 < 2 * -F e - -U e := by omega
      simp only [hs, a1, a2, ↓reduceIte, ite_self, add_zero]
  rw [ht fun x y ↦ if 0 < 2 * x - y then 1 else 0] at h1
  zify
  rw [h1]
  rcases ha with rfl | rfl <;> cases c v <;> by_cases hm : v ∈ missed G M <;>
    simp only [hm, sgn, ↓reduceIte, Bool.false_eq_true] <;> decide

/-- The colour classes form a 2-bisection. -/
theorem twoBisection (hd : ∀ v, G.degree v = 3) (h : IsSignedPair G M L c F U) :
    IsTwoBisection G c := by
  constructor
  · have h0 := sum_div G fun e ↦ (fun x y : ℤ ↦ y * (1 - x * x)) (F e) (U e)
    have h1 : ∀ v, divergence G (fun e ↦ (fun x y : ℤ ↦ y * (1 - x * x)) (F e) (U e)) v =
        sgn (c v) := by
      intro v
      obtain ⟨a, ha, ht⟩ := local_table hd h v
      rw [div_table ht (fun x y : ℤ ↦ y * (1 - x * x)) fun x y ↦ by ring]
      rcases ha with rfl | rfl <;> ring
    rw [Finset.sum_congr rfl fun v _ ↦ h1 v] at h0
    have h2 : ∀ v, sgn (c v) = (if c v = true then 1 else 0) - (if c v = false then 1 else 0) := by
      intro v
      cases c v <;> simp [sgn]
    rw [Finset.sum_congr rfl fun v _ ↦ h2 v, Finset.sum_sub_distrib, Finset.sum_boole,
      Finset.sum_boole] at h0
    exact_mod_cast sub_eq_zero.mp h0
  · intro v
    refine le_trans ?_ (h.1 v)
    rw [degreeIn_eq, Finset.card_filter]
    unfold ends sameColourDegree
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases he : e ∈ M
    · simp only [he, ↓reduceIte]
      refine add_le_add ?_ ?_ <;> split_ifs <;> simp_all
    · have := h.2.2.1 e he
      have a1 : ¬ (G.endAt e 0 = v ∧ c (G.endAt e 1) = c v) := fun ⟨x, y⟩ ↦ this (by rw [y, x])
      have a2 : ¬ (G.endAt e 1 = v ∧ c (G.endAt e 0) = c v) := fun ⟨x, y⟩ ↦ this (by rw [y, x])
      simp [a1, a2]

omit [DecidableEq E] in
/-- A cut with positive weight leaving it has an exit. -/
theorem exists_exit {w : E → ℤ} {X : Finset V} (h : 0 < outWeight G w X) :
    ∃ e, IsExit G (orientationOf w) X e := by
  by_contra hno
  push Not at hno
  refine h.ne' (Finset.sum_eq_zero fun e _ ↦ ?_)
  have he := hno e
  unfold IsExit tail head orientationOf at he
  by_cases hs : w e < 0
  · simp only [hs, ↓reduceIte, show Fin.rev (1 : Fin 2) = 0 from rfl] at he
    simp only [he, ↓reduceIte, max_eq_right hs.le, ite_self, add_zero]
  · simp only [hs, ↓reduceIte, show Fin.rev (0 : Fin 2) = 1 from rfl] at he
    simp only [he, ↓reduceIte, max_eq_right (show -w e ≤ 0 by omega), ite_self, add_zero]

/-- Under the cut condition the orientation is strong and every edge of weight one is
deletable. -/
theorem strong_of_cut (hS : StrongExitStatement.{u, v}) (hO : OutWeightStatement.{u, v})
    {w : E → ℤ} (h0 : ∀ e, w e ≠ 0) (h : Frank.CutCondition G w) :
    IsStrong G (orientationOf w) ∧ ∀ e, |w e| = 1 → IsDeletable G (orientationOf w) e := by
  obtain ⟨h1, h2⟩ := hS V E G (orientationOf w)
  refine ⟨h1.mpr fun X a b ↦ exists_exit (by linarith [h X a b]), fun e he ↦ (h2 e).mpr
    fun X a b ↦ ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨e', he'⟩ := exists_exit (G := G) (w := w) (X := X) (by linarith [h X a b])
  have hu : ∀ e', IsExit G (orientationOf w) X e' → e' = e := fun e' hx ↦
    by_contra fun hne ↦ hno e' hne hx
  obtain rfl := hu e' he'
  have := ((hO V E G w X).2.2.2 h0 e' ⟨he', hu⟩).1
  linarith [h X a b]

end Pair

/-- Lemma 13.1. -/
theorem jointLocalStatement (hS : StrongExitStatement.{u, v}) (hO : OutWeightStatement.{u, v}) :
    JointLocalStatement.{u, v} := by
  intro V E _ _ _ _ G hd M L c F U h
  refine ⟨weights_ge hd h, holes_div hd h, ⟨outDegree_g hd h, twoBisection hd h, fun e he ↦
    by_contra fun hM ↦ h.2.2.1 e hM he⟩, fun hf hg ↦ ?_⟩
  obtain ⟨f1, f2⟩ := strong_of_cut hS hO (fun e ↦ (fg_ne h e).1) hf
  obtain ⟨g1, g2⟩ := strong_of_cut hS hO (fun e ↦ (fg_ne h e).2) hg
  exact ⟨f1, g1, fun e ↦ (fg_one h e).imp (f2 e) (g2 e)⟩

/-- A cut across which one of the directions has weight at most one is cyclic. -/
theorem cyclic_of_low {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} {w : E → ℤ}
    (h2 : ∀ v, 2 ≤ outWeight G w {v} ∧ 2 ≤ outWeight G w {v}ᶜ) {X : Finset V} (hX : X.Nonempty)
    (hX' : X ≠ Finset.univ) (h1 : outWeight G w X ≤ 1) : IsCyclicCut G X := by
  refine ⟨hasCycle_of_out w X hX (fun v ↦ (h2 v).1) h1,
    hasCycle_of_out (fun e ↦ -w e) Xᶜ ?_ (fun v ↦ ?_) (by rwa [outWeight_neg])⟩
  · rwa [← Finset.ne_empty_iff_nonempty, Ne, Finset.compl_eq_empty_iff]
  · have := outWeight_neg G w {v}ᶜ
    rw [compl_compl] at this
    rw [this]
    exact (h2 v).2

/-- Lemma 13.2. -/
theorem jointCutsStatement (hO : OutWeightStatement.{u, v}) : JointCutsStatement.{u, v} := by
  intro V E _ _ _ _ G hd hcyc M L c F U h hno
  have hw := weights_ge hd h
  obtain ⟨b, w, hm, hb, hw', df, dg⟩ := holes_div hd h
  have hbw : b ≠ w := fun e ↦ by rw [e, hw'] at hb; simp at hb
  have hsum : ∀ (X : Finset V) (p q : ℤ),
      ∑ v ∈ X, (if v = b then p else if v = w then q else 0) =
        (if b ∈ X then p else 0) + (if w ∈ X then q else 0) := by
    intro X p q
    rw [← Finset.sum_ite_eq' X b fun _ ↦ p, ← Finset.sum_ite_eq' X w fun _ ↦ q,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h1 : v = b
    · subst h1; simp [hbw]
    · simp [h1]
  have hg : Frank.CutCondition G (gOf F U) := by
    intro X hX hX'
    by_contra hlt
    have h4 := hcyc X (cyclic_of_low (fun v ↦ (hw v).2.2) hX hX' (by omega))
    obtain ⟨-, h5, h6, -⟩ := hO V E G (gOf F U) X
    have h7 := h6 fun e ↦ (fg_ne h e).2
    rw [Finset.sum_congr rfl fun v _ ↦ dg v, hsum] at h5
    split_ifs at h5 <;> omega
  have hf : ¬ Frank.CutCondition G (fOf F U) := fun hf ↦ hno ⟨hf, hg⟩
  unfold Frank.CutCondition at hf
  push Not at hf
  obtain ⟨X, hX, hX', hlt⟩ := hf
  have hc := cyclic_of_low (fun v ↦ ⟨(hw v).1, (hw v).2.1⟩) hX hX' (by omega)
  have h4 := hcyc X hc
  obtain ⟨-, h5, h6, -⟩ := hO V E G (fOf F U) X
  have h7 := h6 fun e ↦ (fg_ne h e).1
  rw [Finset.sum_congr rfl fun v _ ↦ df v, hsum] at h5
  have h8 : b ∈ X ∧ w ∉ X := by
    by_cases h1 : b ∈ X <;> by_cases h2 : w ∈ X <;> simp only [h1, h2, ↓reduceIte] at h5
    · omega
    · exact ⟨h1, h2⟩
    · omega
    · omega
  simp only [h8, ↓reduceIte] at h5
  have h9 : cutCard G X = 4 := by omega
  have hadd := outWeight_add G (fOf F U) X
  have hone : ∀ e, Crosses G X e → |fOf F U e| = 1 := by
    have hge : ∀ e ∈ Finset.univ.filter (Crosses G X), (1 : ℤ) ≤ |fOf F U e| := fun e _ ↦
      Int.one_le_abs (fg_ne h e).1
    have heq : ∑ e ∈ Finset.univ.filter (Crosses G X), (1 : ℤ) =
        ∑ e ∈ Finset.univ.filter (Crosses G X), |fOf F U e| := by
      rw [← hadd, Finset.sum_const, nsmul_eq_mul, mul_one]
      change (cutCard G X : ℤ) = _
      omega
    intro e he
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp heq e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)).symm
  refine ⟨X, hc, h9, ?_, fun e he ↦ ⟨hone e he, ?_⟩⟩
  · rw [hm, Finset.card_eq_one]
    refine ⟨b, ?_⟩
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h1⟩
      · rfl
      · exact absurd h1 h8.2
    · rintro rfl
      exact ⟨.inl rfl, h8.1⟩
  · have h1 := hone e he
    unfold fOf at h1
    rcases values h e with ⟨-, h2, h3 | h3⟩ | ⟨h2, h3, -⟩ | ⟨h2, h3, h4 | h4, h5 | h5⟩
    · simp [h2, h3] at h1
    · simp [h2, h3] at h1
    · exact ⟨h2, .inl h3⟩
    · simp [h4, h5] at h1
    · exact ⟨h2, .inr ⟨h3, by rw [h4, h5]; rfl⟩⟩
    · exact ⟨h2, .inr ⟨h3, by rw [h4, h5]⟩⟩
    · simp [h4, h5] at h1

end JLocal
end FrankPermutation
end GraphPuzzles
