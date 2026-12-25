module

public import GraphPuzzles.SixPoles.KempeDecomp
public import GraphPuzzles.SixPoles.SixMinimal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Remark 3.1: the linear system of a colour set

For a colour set `X`, let `S₃ · X` be the set of colour vectors whose type lies in `X`.  Assign a
real number `λ_Q ≥ 0` to each set `Q = Q_{1,2}(x, M)` (`Qset c₃ x m`, interchanging the colours
`1` and `2` on the pairs of subsets of the matching `M`) contained in `S₃ · X`, and require that
the sums `n(v) = ∑_{Q ∋ v} λ_Q` (`nSum`) satisfy `n(κ v) = n(v)` for every colour permutation
`κ` (`IsSol`).

* `pole_solution`: if `P` is an ordered cubic `6`-pole with `Col(P) ⊆ X`, then
  `λ_Q = ∑_{Q(O) = Q} |O| / |Q(O)| = ∑_{Q(O) = Q} 2 ^ c(O)` (sum over the Kempe classes `O` of
  Lemma 2.2 for the colours `1, 2`) is a solution, and `n(v)` is the count of the type of `v`.
* `zero_only`: the system has only the zero solution for `E₁₃, E₁₄, E₁₅, E₁₆, E₂₈` (an integer
  Gordan certificate: weights `w` on colour vectors with zero sum on each type and positive sum
  on each admissible `Q`).
* `nonzero_E`, `nonzero_A`: it has a nonzero solution for each of the other `33` members of the
  family `𝓕` of KMN13 (explicit integer solutions).
* `uncolourable_of_system`: hence a `6`-pole with `Col(P)` inside one of the five sets is
  uncolourable (a second proof of the five obstructions).

All finite checks are Boolean functions evaluated by the kernel (`decide +kernel`).
-/

namespace GraphPuzzles
namespace SixPoles

open Finset Pole

/-! ### Membership in `Q(x, M)` as a Boolean -/

/-- `v ∈ Q_{1,2}(x, M)`: at each position `v` agrees with `x`, or `x` has colour `1` or `2`
there and `v` the other one, and the two positions of each pair of `M` agree on whether `v`
differs from `x`. -/
def qmemB (x : Word 6) (m : Fin 6 → Fin 6) (v : Word 6) : Bool :=
  (List.finRange 6).all fun i ↦
    (decide (v i = x i) || (decide (x i ≠ 0) && decide (x i ≠ c₃) && decide (v i = x i + c₃))) &&
    (decide (v i = x i) == decide (v (m i) = x (m i)))

theorem add_c3_ne : ∀ a : Color, a + c₃ ≠ a := by decide

theorem qmem_iff {x : Word 6} {m : Fin 6 → Fin 6} (hm : ∀ i, m (m i) = i)
    (hc : ∀ i, m i = i ↔ (x i = 0 ∨ x i = c₃)) {v : Word 6} :
    v ∈ Qset c₃ x m ↔ qmemB x m v = true := by
  simp only [qmemB, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, decide_eq_decide]
  have e1 : ∀ i, (x i ≠ 0 ∧ x i ≠ c₃) ↔ m i ≠ i := by
    intro i
    exact (not_congr (hc i)).trans not_or |>.symm
  have e2 : ∀ i, (x (m i) ≠ 0 ∧ x (m i) ≠ c₃) ↔ m i ≠ i := by
    intro i; rw [e1 (m i), hm i]; exact ne_comm
  constructor
  · intro hv
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hv
    have hA' : ∀ i ∈ A, m i ∈ A := (Finset.mem_filter.mp hA).2
    have key : ∀ i, swapAt c₃ A x i = x i ↔ ¬ (i ∈ A ∧ x i ≠ 0 ∧ x i ≠ c₃) := by
      intro i; unfold swapAt; split_ifs with h
      · exact ⟨fun h' ↦ absurd h' (add_c3_ne _), fun h' ↦ absurd h h'⟩
      · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    intro i
    refine ⟨?_, ?_⟩
    · unfold swapAt; split_ifs with h
      · exact Or.inr ⟨⟨h.2.1, h.2.2⟩, rfl⟩
      · exact Or.inl rfl
    · rw [key, key]
      have hmA : i ∈ A ↔ m i ∈ A := ⟨hA' i, fun h ↦ hm i ▸ hA' _ h⟩
      have h12 := (e1 i).trans (e2 i).symm
      exact not_congr (and_congr hmA h12)
  · intro h
    refine Finset.mem_image.mpr ⟨Finset.univ.filter fun i ↦ v i ≠ x i, ?_, ?_⟩
    · rw [closedSets, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun h' ↦ hi ((h i).2.mpr h')
    · funext i
      unfold swapAt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (h i).1 with h1 | ⟨⟨h2, h3⟩, h4⟩
      · rw [ite_eq_right (fun h' ↦ h'.1 h1)]; exact h1.symm
      · rw [ite_eq_left ⟨by rw [h4]; exact add_c3_ne _, h2, h3⟩]; exact h4.symm

/-! ### Enumerating `Q(x, M)` -/

/-- Interchange the colours `1, 2` at the positions where `f` is true. -/
def flipW (f : Fin 6 → Bool) (x : Word 6) : Word 6 := fun i ↦ if f i then x i + c₃ else x i

/-- All `64` subsets of positions, as Boolean functions. -/
def bitsList : List (Fin 6 → Bool) := (List.range 64).map fun n i ↦ n.testBit i.val

theorem mem_bitsList (f : Fin 6 → Bool) : f ∈ bitsList := by
  have key : ∀ a b c d e g : Bool, ![a, b, c, d, e, g] ∈ bitsList := by decide
  have hf : f = ![f 0, f 1, f 2, f 3, f 4, f 5] := by funext j; fin_cases j <;> rfl
  rw [hf]; exact key _ _ _ _ _ _

theorem swapAt_eq_flipW (A : Finset (Fin 6)) (x : Word 6) :
    swapAt c₃ A x = flipW (fun i ↦ decide (i ∈ A ∧ x i ≠ 0 ∧ x i ≠ c₃)) x := by
  funext i; unfold swapAt flipW; split_ifs with h1 h2 h2 <;> simp_all

/-- Admissibility as a Boolean. -/
def admB (v : Word 6) : Bool :=
  (List.finRange 6).all (fun i ↦ decide (v i ≠ 0)) && decide (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0)

theorem admB_iff {v : Word 6} : admB v = true ↔ Admissible v := by
  simp only [admB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Admissible, Fin.sum_univ_six]

/-- The set `S₃ · X` for `X = ofMask n`, as a Boolean. -/
def inXB (n : ℕ) (v : Word 6) : Bool := admB v && n.testBit (typ v).val

theorem inXB_iff {n : ℕ} {v : Word 6} : inXB n v = true ↔ Admissible v ∧ typ v ∈ ofMask n := by
  rw [inXB, Bool.and_eq_true, admB_iff, Rule.mem_ofMask]

/-- `Q(x, M) ⊆ S₃ · X`, as a Boolean. -/
def subB (n : ℕ) (x : Word 6) (m : Fin 6 → Fin 6) : Bool :=
  bitsList.all fun f ↦ !qmemB x m (flipW f x) || inXB n (flipW f x)

/-- The pairing `m` fixes exactly the positions of colour `3`, as a Boolean. -/
def fixB (m : Fin 6 → Fin 6) (x : Word 6) : Bool :=
  (List.finRange 6).all fun i ↦ decide (m i = i) == decide (x i = c₃)

theorem compat_of_fix {x : Word 6} {m : Fin 6 → Fin 6} (hx : ∀ i, x i ≠ 0)
    (hf : ∀ i, m i = i ↔ x i = c₃) : ∀ i, m i = i ↔ (x i = 0 ∨ x i = c₃) := by
  intro i; rw [hf i]; have := hx i; tauto

theorem fixB_iff {x : Word 6} {m : Fin 6 → Fin 6} : fixB m x = true ↔ ∀ i, m i = i ↔ x i = c₃ := by
  simp only [fixB, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
    decide_eq_decide]

theorem sub_of_subB {n : ℕ} {x : Word 6} {m : Fin 6 → Fin 6} (hm : ∀ i, m (m i) = i)
    (hc : ∀ i, m i = i ↔ (x i = 0 ∨ x i = c₃)) (h : subB n x m = true) :
    ∀ v ∈ Qset c₃ x m, Admissible v ∧ typ v ∈ ofMask n := by
  intro v hv
  have hq := (qmem_iff hm hc).mp hv
  obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hv
  rw [swapAt_eq_flipW] at hq ⊢
  simp only [subB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h _ (mem_bitsList _) with h' | h'
  · rw [hq] at h'; exact absurd h' (by decide)
  · exact inXB_iff.mp h'

theorem subB_of_sub {n : ℕ} {x : Word 6} {m : Fin 6 → Fin 6} (hm : ∀ i, m (m i) = i)
    (hc : ∀ i, m i = i ↔ (x i = 0 ∨ x i = c₃))
    (h : ∀ v ∈ Qset c₃ x m, Admissible v ∧ typ v ∈ ofMask n) : subB n x m = true := by
  simp only [subB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  intro f _
  cases hq : qmemB x m (flipW f x)
  · exact Or.inl rfl
  · exact Or.inr (inXB_iff.mpr (h _ ((qmem_iff hm hc).mpr hq)))

/-! ### The linear system -/

/-- `Q` is a set `Q_{1,2}(x, M)` contained in `S₃ · X`. -/
def AdmQ (X : ColourSet) (Q : Finset (Word 6)) : Prop :=
  ∃ (x : Word 6) (m : Fin 6 → Fin 6), (∀ i, m (m i) = i) ∧ (∀ i, m i = i ↔ x i = c₃) ∧
    Qset c₃ x m = Q ∧ ∀ v ∈ Q, Admissible v ∧ typ v ∈ X

/-- The sums `n(v) = ∑_{Q ∋ v} λ_Q`. -/
noncomputable def nSum (lam : Finset (Word 6) → ℝ) (v : Word 6) : ℝ :=
  ∑ Q, if v ∈ Q then lam Q else 0

/-- `λ` is a solution of the linear system of `X`. -/
def IsSol (X : ColourSet) (lam : Finset (Word 6) → ℝ) : Prop :=
  (∀ Q, 0 ≤ lam Q) ∧ (∀ Q, lam Q ≠ 0 → AdmQ X Q) ∧ ∀ (s : Fin 6) (v : Word 6),
    nSum lam (act s v) = nSum lam v

/-! ### A pole gives a solution -/

section Pole

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {H : LoopMultigraph V E} (P : Pole H 6)

open Classical in
/-- The Kempe classes of `P` for the colours `1, 2`. -/
noncomputable def kclasses : Finset (Finset (E → Color)) := P.colourings.image (P.kclass c₃)

open Classical in
/-- The solution of a pole: `λ_Q = ∑_{Q(O) = Q} |O| / |Q(O)|`. -/
noncomputable def poleLam (Q : Finset (Word 6)) : ℝ :=
  ∑ O ∈ (kclasses P).filter (fun O ↦ O.image P.bd = Q), (O.card : ℝ) / (O.image P.bd).card

variable {P}

open Classical in
/-- Each Kempe class `O` induces every vector of `Q(O)` exactly `|O| / |Q(O)| = 2 ^ c(O)`
times. -/
theorem kclass_fiber (hl : P.AllLive) {g : E → Color} (hg : P.IsColouring g) :
    ∃ c : ℕ, ((P.kclass c₃ g).card : ℝ) / ((P.kclass c₃ g).image P.bd).card = 2 ^ c ∧
      ∀ y, (((P.kclass c₃ g).filter fun g' ↦ P.bd g' = y).card : ℝ) =
        if y ∈ (P.kclass c₃ g).image P.bd then
          ((P.kclass c₃ g).card : ℝ) / ((P.kclass c₃ g).image P.bd).card else 0 := by
  obtain ⟨x, m, c, -, -, -, himg, hcnt⟩ := (kempe_decomp hl c₃_ne_zero).2.2 g hg
  have hcard : (P.kclass c₃ g).card = ((P.kclass c₃ g).image P.bd).card * 2 ^ c := by
    rw [Finset.card_eq_sum_card_image P.bd, himg, Finset.sum_const_nat (fun y hy ↦ hcnt y hy)]
  have hpos : 0 < ((P.kclass c₃ g).image P.bd).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ ((kempe_decomp hl c₃_ne_zero).1 g hg).1⟩
  have hq : ((P.kclass c₃ g).card : ℝ) / ((P.kclass c₃ g).image P.bd).card = 2 ^ c := by
    rw [hcard]; push_cast; field_simp
  refine ⟨c, hq, fun y ↦ ?_⟩
  split_ifs with hy
  · rw [hq, hcnt y (himg ▸ hy)]; norm_num
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr fun g' hg' hbd ↦ hy ?_
    exact hbd ▸ Finset.mem_image_of_mem _ hg'

open Classical in
theorem N_eq_sum_classes (hl : P.AllLive) (v : Word 6) :
    (P.N v : ℝ) = ∑ O ∈ kclasses P, ((O.filter fun g ↦ P.bd g = v).card : ℝ) := by
  have K := kempe_decomp (P := P) hl c₃_ne_zero
  have hU : P.colourings.filter (fun g ↦ P.bd g = v) =
      (kclasses P).biUnion fun O ↦ O.filter fun g ↦ P.bd g = v := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_biUnion, kclasses, Finset.mem_image, mem_colourings]
    constructor
    · rintro ⟨hg, hbd⟩
      exact ⟨_, ⟨g, hg, rfl⟩, (K.1 g hg).1, hbd⟩
    · rintro ⟨_, ⟨g₀, hg₀, rfl⟩, hg, hbd⟩
      exact ⟨(K.1 g₀ hg₀).2 g hg, hbd⟩
  have hD : (kclasses P : Set (Finset (E → Color))).PairwiseDisjoint
      fun O ↦ O.filter fun g ↦ P.bd g = v := by
    intro O₁ h₁ O₂ h₂ hne
    simp only [Finset.coe_image, kclasses, Set.mem_image, Finset.mem_coe, mem_colourings] at h₁ h₂
    obtain ⟨g₁, hg₁, rfl⟩ := h₁
    obtain ⟨g₂, hg₂, rfl⟩ := h₂
    refine Finset.disjoint_left.mpr fun g ha hb ↦ hne ?_
    rw [← K.2.1 g₁ hg₁ g (Finset.mem_filter.mp ha).1, K.2.1 g₂ hg₂ g (Finset.mem_filter.mp hb).1]
  rw [N, hU, Finset.card_biUnion hD]
  push_cast; rfl

open Classical in
theorem nSum_poleLam (hl : P.AllLive) (v : Word 6) : nSum (poleLam P) v = P.N v := by
  rw [N_eq_sum_classes hl]
  unfold nSum poleLam
  have h1 : ∀ Q : Finset (Word 6), (if v ∈ Q then ∑ O ∈ (kclasses P).filter
      (fun O ↦ O.image P.bd = Q), (O.card : ℝ) / (O.image P.bd).card else 0) =
      ∑ O ∈ (kclasses P).filter (fun O ↦ O.image P.bd = Q),
        (if v ∈ O.image P.bd then (O.card : ℝ) / (O.image P.bd).card else 0) := by
    intro Q
    split_ifs with hv
    · refine Finset.sum_congr rfl fun O hO ↦ ?_
      rw [(Finset.mem_filter.mp hO).2, ite_eq_left hv]
    · refine (Finset.sum_eq_zero fun O hO ↦ ?_).symm
      rw [(Finset.mem_filter.mp hO).2, ite_eq_right hv]
  simp_rw [h1]
  rw [Finset.sum_fiberwise (kclasses P) (fun O ↦ O.image P.bd)
    (fun O ↦ if v ∈ O.image P.bd then (O.card : ℝ) / (O.image P.bd).card else 0)]
  refine Finset.sum_congr rfl fun O hO ↦ ?_
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hO
  rw [(kclass_fiber hl (mem_colourings.mp hg)).choose_spec.2 v]

/-- **Remark 3.1, first part.** For an ordered cubic `6`-pole with `Col(P) ⊆ X`, the numbers
`λ_Q = ∑_{Q(O) = Q} 2 ^ c(O)` form a solution of the linear system of `X`, and `n(v)` is the
count of the type of `v`. -/
theorem pole_solution (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) :
    IsSol X (poleLam P) ∧ (∀ v, nSum (poleLam P) v = P.N v) ∧
      ∀ v, Admissible v → nSum (poleLam P) v = P.count (typ v) := by
  classical
  have K := kempe_decomp (P := P) hl c₃_ne_zero
  refine ⟨⟨fun Q ↦ ?_, fun Q hQ ↦ ?_, fun s v ↦ ?_⟩, nSum_poleLam hl, fun v hv ↦ ?_⟩
  · exact Finset.sum_nonneg fun O _ ↦ by positivity
  · obtain ⟨O, hO, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
    obtain ⟨hO', hQe⟩ := Finset.mem_filter.mp hO
    subst hQe
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hO'
    have hg' := mem_colourings.mp hg
    obtain ⟨x, m, c, -, hm, hfix, himg, -⟩ := K.2.2 g hg'
    refine ⟨x, m, hm, hfix, himg.symm, fun v hv ↦ ?_⟩
    obtain ⟨g', hg'', rfl⟩ := Finset.mem_image.mp hv
    have hc := (K.1 g hg').2 g' hg''
    exact ⟨admissible_bd hl hc, hX (typ_mem_Col hc)⟩
  · rw [nSum_poleLam hl, nSum_poleLam hl, N_act]
  · rw [nSum_poleLam hl, N_eq_count hv]

end Pole

/-! ### Only the zero solution: Gordan certificates -/

theorem sum_regroup {α : Type*} (L : List (α × ℤ)) (key : α → Fin 31) (g : Fin 31 → ℝ) :
    (L.map fun p ↦ (p.2 : ℝ) * g (key p.1)).sum =
      ∑ t, g t * (((L.filter fun p ↦ key p.1 = t).map (·.2)).sum : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have : ∀ t, g t * ((((p :: L).filter fun p ↦ key p.1 = t).map (·.2)).sum : ℤ) =
        (if key p.1 = t then g t * p.2 else 0) +
          g t * (((L.filter fun p ↦ key p.1 = t).map (·.2)).sum : ℤ) := by
      intro t
      by_cases h : key p.1 = t
      · rw [List.filter_cons, ite_eq_left (by simpa using h), List.map_cons, List.sum_cons, ite_eq_left h]
        push_cast; ring
      · rw [List.filter_cons, ite_eq_right (by simpa using h), ite_eq_right h, zero_add]
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    ring

theorem sum_nSum (L : List (Word 6 × ℤ)) (lam : Finset (Word 6) → ℝ) :
    (L.map fun p ↦ (p.2 : ℝ) * nSum lam p.1).sum =
      ∑ Q, lam Q * (((L.filter fun p ↦ p.1 ∈ Q).map (·.2)).sum : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih, nSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases h : p.1 ∈ Q
    · rw [ite_eq_left h, List.filter_cons, ite_eq_left (by simpa using h), List.map_cons, List.sum_cons]
      push_cast; ring
    · rw [ite_eq_right h, List.filter_cons, ite_eq_right (by simpa using h), mul_zero, zero_add]

/-- The Gordan check: for every `x ∈ S₃ · X` (as `act s (typeWord t)`) and every pairing `m`
of `x` with `Q(x, m) ⊆ S₃ · X`, the weights of `Q(x, m)` have positive sum. -/
def gposB (n : ℕ) (L : List (Word 6 × ℤ)) (t : Fin 31) : Bool :=
  !n.testBit t.val || (List.finRange 6).all fun s ↦
    invList.all fun m ↦ !fixB m (act s (typeWord t)) ||
      decide (0 < ((L.filter fun p ↦ qmemB (act s (typeWord t)) m p.1).map (·.2)).sum) ||
      !subB n (act s (typeWord t)) m

/-- The weights vanish on each type and are carried by admissible vectors. -/
def gorbB (L : List (Word 6 × ℤ)) : Bool :=
  L.all (fun p ↦ admB p.1) &&
    (List.finRange 31).all fun t ↦ ((L.filter fun p ↦ typ p.1 = t).map (·.2)).sum == 0

/-- The Gordan check for the types with `a ≤ t < b` (the kernel checks are split into ranges of
types to bound their memory use). -/
def gposR (n : ℕ) (L : List (Word 6 × ℤ)) (a b : ℕ) : Bool :=
  (List.finRange 31).all fun t ↦ !(decide (a ≤ t.val) && decide (t.val < b)) || gposB n L t

theorem gpos_of_ranges {n : ℕ} {L : List (Word 6 × ℤ)} (h1 : gposR n L 0 8 = true)
    (h2 : gposR n L 8 16 = true) (h3 : gposR n L 16 24 = true) (h4 : gposR n L 24 31 = true) :
    ((List.finRange 31).all fun t ↦ gposB n L t) = true := by
  simp only [gposR, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt] at h1 h2 h3 h4
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  intro t
  have := t.isLt
  rcases h1 t with (ha | ha) | ha
  · omega
  · rcases h2 t with (hb | hb) | hb
    · omega
    · rcases h3 t with (hc | hc) | hc
      · omega
      · rcases h4 t with (hd | hd) | hd
        · omega
        · omega
        · exact hd
      · exact hc
    · exact hb
  · exact ha

theorem zero_of_cert {n : ℕ} {L : List (Word 6 × ℤ)} (hL : gorbB L = true)
    (hp' : ((List.finRange 31).all fun t ↦ gposB n L t) = true) {lam : Finset (Word 6) → ℝ}
    (hs : IsSol (ofMask n) lam) : lam = 0 := by
  have hp : ∀ t, gposB n L t = true := by
    simpa only [List.all_eq_true, List.mem_finRange, true_implies] using hp'
  obtain ⟨hnn, hsupp, hinv⟩ := hs
  simp only [gorbB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at hL
  obtain ⟨hadm, horb⟩ := hL
  -- positivity on admissible sets
  have hpos : ∀ Q, AdmQ (ofMask n) Q → 0 < ((L.filter fun p ↦ p.1 ∈ Q).map (·.2)).sum := by
    rintro Q ⟨x, m, hm, hfix, rfl, hsub⟩
    have hx : x ∈ Qset c₃ x m :=
      Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
        funext i; simp [swapAt]⟩
    obtain ⟨hxa, hxX⟩ := hsub x hx
    have hc := compat_of_fix hxa.1 hfix
    obtain ⟨s, hs⟩ := inOrbit_typ hxa
    have h := hp (typ x)
    simp only [gposB, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
      true_implies, decide_eq_true_eq] at h
    rcases h with h | h
    · rw [Rule.mem_ofMask] at hxX; rw [hxX] at h; exact absurd h (by decide)
    have h' := h s m (mem_invList m hm)
    rw [hs] at h'
    rcases h' with (h' | h') | h'
    · rw [fixB_iff.mpr hfix] at h'; exact absurd h' (by decide)
    · have e : (L.filter fun p ↦ decide (p.1 ∈ Qset c₃ x m)) = L.filter fun p ↦ qmemB x m p.1 :=
        List.filter_congr fun p _ ↦ by rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact qmem_iff hm hc
      rw [e]; exact h'
    · rw [subB_of_sub hm hc hsub] at h'; exact absurd h' (by decide)
  -- the weighted sum of the `n(v)` vanishes
  have hS : (L.map fun p ↦ (p.2 : ℝ) * nSum lam p.1).sum = 0 := by
    have : (L.map fun p ↦ (p.2 : ℝ) * nSum lam p.1) =
        L.map fun p ↦ (p.2 : ℝ) * (fun t ↦ nSum lam (typeWord t)) (typ p.1) := by
      refine List.map_congr_left fun p hp ↦ ?_
      obtain ⟨s, hs⟩ := inOrbit_typ (admB_iff.mp (hadm p hp))
      simp only
      conv_lhs => rw [← hs]
      rw [hinv]
    rw [this, sum_regroup L typ (fun t ↦ nSum lam (typeWord t))]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [horb t]; simp
  rw [sum_nSum] at hS
  have hterm : ∀ Q ∈ (Finset.univ : Finset (Finset (Word 6))),
      0 ≤ lam Q * (((L.filter fun p ↦ p.1 ∈ Q).map (·.2)).sum : ℤ) := by
    intro Q _
    by_cases hQ : lam Q = 0
    · rw [hQ, zero_mul]
    · have := hpos Q (hsupp Q hQ)
      have : (0 : ℝ) < (((L.filter fun p ↦ p.1 ∈ Q).map (·.2)).sum : ℤ) := by exact_mod_cast this
      exact mul_nonneg (hnn Q) this.le
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hS
  funext Q
  by_contra hQ
  have h1 := hpos Q (hsupp Q hQ)
  have h2 : (0 : ℝ) < (((L.filter fun p ↦ p.1 ∈ Q).map (·.2)).sum : ℤ) := by exact_mod_cast h1
  have := h0 Q (Finset.mem_univ _)
  rcases mul_eq_zero.mp this with h | h
  · exact hQ h
  · exact h2.ne' h

/-! ### Nonzero solutions -/

/-- The candidate solution: weight `c` on `Q(x, m)` for each entry `(x, m, c)`. -/
noncomputable def lamOf (L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)) (Q : Finset (Word 6)) : ℝ :=
  ((L.filter fun p ↦ Qset c₃ p.1 p.2.1 = Q).map fun p ↦ (p.2.2 : ℝ)).sum

theorem nSum_lamOf (L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)) (v : Word 6) :
    nSum (lamOf L) v = ((L.filter fun p ↦ v ∈ Qset c₃ p.1 p.2.1).map fun p ↦ (p.2.2 : ℝ)).sum := by
  induction L with
  | nil => simp [nSum, lamOf]
  | cons p L ih =>
    have this : ∀ Q, lamOf (p :: L) Q = (if Qset c₃ p.1 p.2.1 = Q then (p.2.2 : ℝ) else 0) +
        lamOf L Q := by
      intro Q
      unfold lamOf
      by_cases h : Qset c₃ p.1 p.2.1 = Q
      · rw [List.filter_cons, ite_eq_left (by simpa using h), List.map_cons, List.sum_cons, ite_eq_left h]
      · rw [List.filter_cons, ite_eq_right (by simpa using h), ite_eq_right h, zero_add]
    have h2 : nSum (lamOf (p :: L)) v = (if v ∈ Qset c₃ p.1 p.2.1 then (p.2.2 : ℝ) else 0) +
        nSum (lamOf L) v := by
      unfold nSum
      have e : ∀ Q : Finset (Word 6), (if v ∈ Q then lamOf (p :: L) Q else 0) =
          (if Qset c₃ p.1 p.2.1 = Q then (if v ∈ Q then (p.2.2 : ℝ) else 0) else 0) +
            (if v ∈ Q then lamOf L Q else 0) := by
        intro Q; rw [this Q]; split_ifs <;> simp
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [h2, ih]
    by_cases h : v ∈ Qset c₃ p.1 p.2.1
    · rw [ite_eq_left h, List.filter_cons, ite_eq_left (by simpa using h), List.map_cons, List.sum_cons]
    · rw [ite_eq_right h, zero_add, List.filter_cons, ite_eq_right (by simpa using h)]

/-- The count `n(v)` of the candidate solution, as a natural number computed with `qmemB`. -/
def cntB (L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)) (v : Word 6) : ℕ :=
  ((L.filter fun p ↦ qmemB p.1 p.2.1 v).map (·.2.2)).sum

/-- The product of two colour permutations. -/
def pmul (s s' : Fin 6) : Fin 6 :=
  ((List.finRange 6).find? fun r ↦
    ([(0 : Color), c₁, c₂, c₃].all fun c ↦ cperm r c == cperm s (cperm s' c))).getD 0

theorem cperm_pmul : ∀ (s s' : Fin 6) (c : Color), cperm (pmul s s') c = cperm s (cperm s' c) := by
  decide +kernel

theorem act_act (s s' : Fin 6) (x : Word 6) : act s (act s' x) = act (pmul s s') x :=
  funext fun i ↦ (cperm_pmul s s' (x i)).symm

/-- The checks: every entry is an admissible `Q(x, m)` inside `S₃ · X`, the counts are invariant
under colour permutations, and the vector `x₀` has positive count. -/
def solB (n : ℕ) (L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)) (x₀ : Word 6) : Bool :=
  L.all (fun p ↦ ((List.finRange 6).all fun i ↦ p.2.1 (p.2.1 i) == i) && admB p.1 &&
    fixB p.2.1 p.1 && subB n p.1 p.2.1) &&
  ((List.finRange 31).all fun t ↦ !n.testBit t.val || (List.finRange 6).all fun s ↦
    cntB L (act s (typeWord t)) == cntB L (typeWord t)) &&
  decide (0 < cntB L x₀)

/-- The parts of `solB`, for separate kernel checks. -/
def solEntB (n : ℕ) (L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)) : Bool :=
  L.all (fun p ↦ ((List.finRange 6).all fun i ↦ p.2.1 (p.2.1 i) == i) && admB p.1 &&
    fixB p.2.1 p.1 && subB n p.1 p.2.1)

/-- The invariance part of `solB` for the types with `a ≤ t < b`. -/
def solInvR (n : ℕ) (L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)) (a b : ℕ) : Bool :=
  (List.finRange 31).all fun t ↦ !(decide (a ≤ t.val) && decide (t.val < b)) ||
    !n.testBit t.val || (List.finRange 6).all fun s ↦
      cntB L (act s (typeWord t)) == cntB L (typeWord t)

theorem solB_of_parts {n : ℕ} {L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)} {x₀ : Word 6}
    (he : solEntB n L = true) (h1 : solInvR n L 0 8 = true) (h2 : solInvR n L 8 16 = true)
    (h3 : solInvR n L 16 24 = true) (h4 : solInvR n L 24 31 = true)
    (hp : decide (0 < cntB L x₀) = true) : solB n L x₀ = true := by
  simp only [solB, Bool.and_eq_true]
  refine ⟨⟨he, ?_⟩, hp⟩
  simp only [solInvR, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt] at h1 h2 h3 h4
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true']
  intro t
  have ht := t.isLt
  have step : ∀ {a b : ℕ} {P Q : Prop}, ((t.val < a ∨ b ≤ t.val) ∨ P) ∨ Q → a ≤ t.val →
      t.val < b → P ∨ Q := by
    intro a b P Q h h1 h2
    rcases h with ((h | h) | h) | h
    · omega
    · omega
    · exact Or.inl h
    · exact Or.inr h
  rcases (show t.val < 8 ∨ (8 ≤ t.val ∧ t.val < 16) ∨ (16 ≤ t.val ∧ t.val < 24) ∨
      24 ≤ t.val by omega) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact step (h1 t) (Nat.zero_le _) h
  · exact step (h2 t) h h'
  · exact step (h3 t) h h'
  · exact step (h4 t) h ht

theorem sol_of_check {n : ℕ} {L : List (Word 6 × (Fin 6 → Fin 6) × ℕ)} {x₀ : Word 6}
    (h : solB n L x₀ = true) : IsSol (ofMask n) (lamOf L) ∧ lamOf L ≠ 0 := by
  simp only [solB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hent, hinv⟩, hpos⟩ := h
  have hent' : ∀ p ∈ L, (∀ i, p.2.1 (p.2.1 i) = i) ∧ (∀ i, p.2.1 i = i ↔ p.1 i = c₃) ∧
      (∀ i, p.2.1 i = i ↔ (p.1 i = 0 ∨ p.1 i = c₃)) := by
    intro p hp
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hent p hp
    have hf := fixB_iff.mp h3
    exact ⟨h1, hf, compat_of_fix (admB_iff.mp h2).1 hf⟩
  have hsub : ∀ p ∈ L, ∀ v ∈ Qset c₃ p.1 p.2.1, Admissible v ∧ typ v ∈ ofMask n := by
    intro p hp
    obtain ⟨h1, -, h3⟩ := hent' p hp
    exact sub_of_subB h1 h3 (hent p hp).2
  have hcnt : ∀ v, nSum (lamOf L) v = cntB L v := by
    intro v
    rw [nSum_lamOf, cntB]
    have e : (L.filter fun p ↦ decide (v ∈ Qset c₃ p.1 p.2.1)) =
        L.filter fun p ↦ qmemB p.1 p.2.1 v :=
      List.filter_congr fun p hp ↦ by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact qmem_iff (hent' p hp).1 (hent' p hp).2.2
    rw [e, Nat.cast_list_sum, List.map_map]
    rfl
  have hzero : ∀ v, ¬ (Admissible v ∧ typ v ∈ ofMask n) → cntB L v = 0 := by
    intro v hv
    unfold cntB
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro p hp hq
      exact hv (hsub p hp v ((qmem_iff (hent' p hp).1 (hent' p hp).2.2).mpr hq))
  refine ⟨⟨fun Q ↦ ?_, fun Q hQ ↦ ?_, fun s v ↦ ?_⟩, fun h0 ↦ ?_⟩
  · exact List.sum_nonneg fun a ha ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
      positivity
  · have : ∃ p ∈ L, Qset c₃ p.1 p.2.1 = Q := by
      by_contra hc
      push Not at hc
      apply hQ
      unfold lamOf
      rw [List.filter_eq_nil_iff.mpr fun p hp ↦ by simpa using hc p hp]
      rfl
    obtain ⟨p, hp, rfl⟩ := this
    exact ⟨p.1, p.2.1, (hent' p hp).1, (hent' p hp).2.1, rfl, hsub p hp⟩
  · rw [hcnt, hcnt]
    by_cases hv : Admissible v ∧ typ v ∈ ofMask n
    · obtain ⟨s', hs'⟩ := inOrbit_typ hv.1
      have ht := Rule.mem_ofMask.mp hv.2
      rw [← hs', act_act]
      have h1 := (hinv (typ v)).resolve_left (by rw [ht]; decide)
      rw [h1 (pmul s s'), h1 s']
    · have hv' : ¬ (Admissible (act s v) ∧ typ (act s v) ∈ ofMask n) := fun h ↦ hv (by
        have := admissible_act (s := permInv s) h.1
        rw [act_permInv] at this
        exact ⟨this, typ_act s v ▸ h.2⟩)
      rw [hzero _ hv, hzero _ hv']
  · have := hcnt x₀
    rw [h0] at this
    have h1 : nSum (0 : Finset (Word 6) → ℝ) x₀ = 0 := by simp [nSum]
    rw [h1] at this
    have : (0 : ℝ) < cntB L x₀ := by exact_mod_cast hpos
    linarith

end SixPoles
end GraphPuzzles
