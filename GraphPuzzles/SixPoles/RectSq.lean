module

public import GraphPuzzles.SixPoles.Counts

@[expose] public section

/-!
# Lemma rect-sq (i) as stated in the paper

`Counts.lean` proves `b_e = Σ q_C` for an explicit list of `4`-cycles checked by `bsumB`.  Here the
`4`-cycles of `K₆` are defined intrinsically (`IsFourCycle`, the Finset `fourCycles` of the `45`
of them), the `4`-cycles of the bichromatic graph `Γ` of `𝒳` are `cycOf 𝒳`, and Lemma rect-sq (i)
is proved for every pole and every colour set:

  if `A ∉ 𝒳 ⊇ Col(P)`, there are integers `q_C ≥ 0` indexed by the `4`-cycles `C` of `Γ` with
  `b_e = Σ_{C ∋ e} q_C` for every pair `e`; in particular `b_e = 0` for `e ∉ Γ`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

/-! ## Pairs and `4`-cycles of `K₆` -/

/-- The index of the pair `{i, j}` (junk `0` on the diagonal). -/
def pixT : Fin 6 → Fin 6 → Fin 15 :=
  ![![0, 0, 1, 2, 3, 4], ![0, 0, 5, 6, 7, 8], ![1, 5, 0, 9, 10, 11], ![2, 6, 9, 0, 12, 13],
    ![3, 7, 10, 12, 0, 14], ![4, 8, 11, 13, 14, 0]]

/-- `pixT i j` is the pair `{i, j}`. -/
theorem pr_pixT : ∀ i j : Fin 6, i ≠ j →
    ((pr (pixT i j)).1 = i ∧ (pr (pixT i j)).2 = j) ∨ ((pr (pixT i j)).1 = j ∧ (pr (pixT i j)).2 = i) := by
  decide

theorem pixT_comm : ∀ i j : Fin 6, pixT i j = pixT j i := by decide

/-- Four pairwise distinct positions. -/
def Distinct4T (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
    t.2.2.1 ≠ t.2.2.2

instance (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Decidable (Distinct4T t) := by
  unfold Distinct4T; infer_instance

/-- The edge set of the `4`-cycle `a b c d a`. -/
def quadEdges (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) : Finset (Fin 15) :=
  {pixT t.1 t.2.1, pixT t.2.1 t.2.2.1, pixT t.2.2.1 t.2.2.2, pixT t.2.2.2 t.1}

/-- A set of pairs is the edge set of a `4`-cycle of `K₆`. -/
def IsFourCycle (C : Finset (Fin 15)) : Prop :=
  ∃ a b c d : Fin 6, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    C = {pixT a b, pixT b c, pixT c d, pixT d a}

/-- The `4`-cycles of `K₆`, as sets of pairs. -/
def fourCycles : Finset (Finset (Fin 15)) :=
  (Finset.univ.filter Distinct4T).image quadEdges

theorem mem_fourCycles {C : Finset (Fin 15)} : C ∈ fourCycles ↔ IsFourCycle C := by
  simp only [fourCycles, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    IsFourCycle, Prod.exists, Distinct4T, quadEdges]
  constructor
  · rintro ⟨a, b, c, d, h, rfl⟩
    exact ⟨a, b, c, d, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, rfl⟩
    exact ⟨a, b, c, d, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩

/-- The `4`-cycles of the bichromatic graph `Γ` of `𝒳`: all four pairs `f` have `B_f ∈ 𝒳`. -/
def cycOf (X : ColourSet) : Finset (Finset (Fin 15)) :=
  fourCycles.filter fun C ↦ ∀ f ∈ C, tB f ∈ X

/-- Boolean membership in `quadEdges`. -/
def inQuad (a b c d : Fin 6) (f : Fin 15) : Bool :=
  f == pixT a b || f == pixT b c || f == pixT c d || f == pixT d a

theorem mem_quadEdges {a b c d : Fin 6} {f : Fin 15} :
    f ∈ quadEdges (a, b, c, d) ↔ inQuad a b c d f = true := by
  simp [quadEdges, inQuad, or_assoc]

/-- The Boolean check behind `cycE_eq`. -/
def cycEqB : Bool :=
  invList.all fun m ↦ !(fins.all fun i ↦ decide (m i ≠ i)) ||
    (List.finRange 15).all fun p ↦ decide (m (pr p).1 = (pr p).2) ||
      (decide (Distinct4T ((pr p).1, (pr p).2, m (pr p).1, m (pr p).2)) &&
        (List.finRange 15).all fun f ↦
          inCyc m p f == inQuad (pr p).1 (pr p).2 (m (pr p).1) (m (pr p).2) f)

theorem cycEqB_eq : cycEqB = true := by decide +kernel

/-- The Kempe `4`-cycle `cycE m p` of a fixed-point-free involution `m` with `pr p ∉ m` is the
`4`-cycle `a b (m a) (m b)` for `pr p = {a, b}`. -/
theorem cycE_eq {m : Fin 6 → Fin 6} (hm : m ∈ invList) (hfp : ∀ i, m i ≠ i) {p : Fin 15}
    (hp : m (pr p).1 ≠ (pr p).2) :
    cycE m p = quadEdges ((pr p).1, (pr p).2, m (pr p).1, m (pr p).2) ∧
      Distinct4T ((pr p).1, (pr p).2, m (pr p).1, m (pr p).2) := by
  have h := cycEqB_eq
  simp only [cycEqB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  rcases h m hm with h1 | h1
  · simp only [List.all_eq_false] at h1
    obtain ⟨i, _, hi⟩ := h1
    exact (hi (by simpa using hfp i)).elim
  rcases h1 p with h2 | ⟨h3, h4⟩
  · exact absurd h2 hp
  refine ⟨?_, h3⟩
  ext f
  rw [mem_cycE, mem_quadEdges, h4 f]

theorem cycE_mem_fourCycles {m : Fin 6 → Fin 6} (hm : m ∈ invList) (hfp : ∀ i, m i ≠ i)
    {p : Fin 15} (hp : m (pr p).1 ≠ (pr p).2) : cycE m p ∈ fourCycles := by
  obtain ⟨h1, h2⟩ := cycE_eq hm hfp hp
  rw [h1]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩

/-- The canonical edge of a nonempty set of pairs lies in it. -/
theorem crep_mem {C : Finset (Fin 15)} (hC : C.Nonempty) : Pole.crep C ∈ C := by
  obtain ⟨f, hf⟩ := hC
  unfold Pole.crep
  have hs : ((List.finRange 15).find? (· ∈ C)).isSome := by
    rw [List.find?_isSome]
    exact ⟨f, List.mem_finRange f, by simpa using hf⟩
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
  rw [hg, Option.getD_some]
  simpa using List.find?_some hg

theorem nonempty_of_mem_fourCycles {C : Finset (Fin 15)} (hC : C ∈ fourCycles) : C.Nonempty := by
  obtain ⟨a, b, -, -, -, -, -, -, -, -, rfl⟩ := mem_fourCycles.mp hC
  exact ⟨pixT a b, by simp⟩

namespace Pole

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {H : LoopMultigraph V E} {P : Pole H 6}

/-- `count_tB` for a finite set `S` of `4`-cycles through `pr p` containing every Kempe `4`-cycle
all of whose pairs index types of `X`. -/
theorem count_tB_finset (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (hA : tA ∉ X)
    (p : Fin 15) (S : Finset (Finset (Fin 15))) (hmem : ∀ C ∈ S, p ∈ C ∧ crep C ∈ C)
    (hcov : ∀ m ∈ invList, (∀ i, m i ≠ i) → m (pr p).1 ≠ (pr p).2 →
      (∀ f ∈ cycE m p, tB f ∈ X) → cycE m p ∈ S) :
    P.count (tB p) = ∑ C ∈ S, P.q C := by
  classical
  have h1 : P.count (tB p) = P.N (xB p) := by
    rw [N_eq_count (admissible_xB p), (xB_spec p).1]
  have hmaps : ∀ g ∈ P.colourings.filter (fun g ↦ P.bd g = xB p),
      cycE (P.pairing g c₃) p ∈ S := by
    intro g hg
    simp only [Finset.mem_filter, mem_colourings] at hg
    obtain ⟨hm, hfp, hpe⟩ := pairing_xB hX hA hg.1 hg.2
    refine hcov _ hm hfp hpe fun f hf ↦ ?_
    obtain ⟨-, hall⟩ := cyc_spec _ hm hfp p hpe
    obtain ⟨hcl, -, -⟩ := hall f hf
    have hbd := bd_switch hg.1 c₃_ne_zero hcl
    rw [hg.2, swapAt_sd] at hbd
    have := typ_mem_Col (hg.1.switch c₃_ne_zero (sd p f))
    rw [hbd, (xB_spec f).1] at this
    exact hX this
  rw [h1, N, Finset.card_eq_sum_card_fiberwise (fun g hg ↦ hmaps g hg)]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hC' := hmem C hC
  rw [Finset.filter_filter, q, ← R_eq hl hX hA hC'.1 hC'.2]
  rfl

/-- **Lemma rect-sq (i).** Let `Col(P) ⊆ 𝒳 = (α; Γ; I)` with `α = 0`.  There are nonnegative
integers `q_C`, indexed by the `4`-cycles `C` of `Γ` (`cycOf 𝒳`), such that
`b_e = Σ_{C ∋ e} q_C` for every pair `e`. -/
theorem rect_sq_i (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (hA : tA ∉ X) :
    ∃ q : Finset (Fin 15) → ℕ, ∀ p : Fin 15,
      P.count (tB p) = ∑ C ∈ (cycOf X).filter (fun C ↦ p ∈ C), q C := by
  refine ⟨P.q, fun p ↦ count_tB_finset hl hX hA p _ (fun C hC ↦ ?_) ?_⟩
  · simp only [cycOf, Finset.mem_filter] at hC
    exact ⟨hC.2, crep_mem (nonempty_of_mem_fourCycles hC.1.1)⟩
  · intro m hm hfp hp hXm
    simp only [cycOf, Finset.mem_filter]
    exact ⟨⟨cycE_mem_fourCycles hm hfp hp, hXm⟩, (cyc_spec m hm hfp p hp).1⟩

/-- **Lemma rect-sq (i), last assertion.** If `A ∉ 𝒳 ⊇ Col(P)`, then `b_e = 0` for `e ∉ Γ`. -/
theorem rect_sq_i_zero (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (hA : tA ∉ X)
    {p : Fin 15} (hp : tB p ∉ X) : P.count (tB p) = 0 := by
  obtain ⟨q, hq⟩ := rect_sq_i hl hX hA
  rw [hq p]
  refine Finset.sum_eq_zero fun C hC ↦ ?_
  simp only [cycOf, Finset.mem_filter] at hC
  exact absurd (hC.1.2 p hC.2) hp

end Pole
end SixPoles
end GraphPuzzles
