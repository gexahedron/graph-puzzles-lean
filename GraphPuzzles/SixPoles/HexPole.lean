module

public import GraphPuzzles.SixPoles.SmallPoles
public import GraphPuzzles.SixPoles.HexPartition

@[expose] public section

/-!
# The cycle `6`-pole `H₆` and Lemma hex-partition in full

`hexPole` is the cycle `6`-pole `H₆` of Fiol and Vilaltella: the six-cycle `v₁ … v₆` with one
dangling edge at each vertex, the free ends ordered as `v₁, …, v₆`.  Vertices `0, …, 5` of
`hexSpec` are `v₁, …, v₆`, edge `i < 6` is the cycle edge `vᵢ₊₁vᵢ₊₂` (indices mod `6`) and edge
`6 + i` is the dangling edge at `vᵢ₊₁`.

* `vec_hex`: a colour vector `x` is induced by a colouring of `H₆` iff the partial-sum criterion
  `capInd x` of the paper's proof holds.  So the criterion is equivalent to colourability of the
  constructed pole.
* `Col_hex`: `Col(H₆) = (1; E(C₆); {3, 7, 8, 15})`.
* `hex_partition_full`: Lemma hex-partition as stated, with the descriptions by cyclic distances
  and the split of `Ω` into `Col(H₆)`, `𝒦`, `𝓔*`, `𝒰`.
* `hexCol_eq_A7`: the remark after the lemma, `Col(H₆)` is an image of `𝒜₇` (KMN13, Table 2).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph PoleSpec

/-! ## The pole -/

/-- The cycle `6`-pole `H₆`. -/
abbrev hexSpec : KSpec 6 where
  nI := 6
  m := 12
  ends := ![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 5], ![5, 0],
    ![0, 6], ![1, 7], ![2, 8], ![3, 9], ![4, 10], ![5, 11]]

/-- The colouring certificate: the free colours are those of the edge `v₆v₁` and of the dangling
edges at `v₁, …, v₅`. -/
def hexCert : KCert hexSpec where
  K := 6
  free := [5, 6, 7, 8, 9, 10]
  mask := ![[true, true, false, false, false, false], [true, true, true, false, false, false],
    [true, true, true, true, false, false], [true, true, true, true, true, false],
    [true, true, true, true, true, true], [true, false, false, false, false, false],
    [false, true, false, false, false, false], [false, false, true, false, false, false],
    [false, false, false, true, false, false], [false, false, false, false, true, false],
    [false, false, false, false, false, true], [false, true, true, true, true, true]]
  steps := [((0, 0), (5, 1), (6, 0)), ((1, 0), (0, 1), (7, 0)), ((2, 0), (1, 1), (8, 0)),
    ((3, 0), (2, 1), (9, 0)), ((4, 0), (3, 1), (10, 0)), ((11, 0), (4, 1), (5, 0))]
  tE := ![(6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]

theorem hexDeg : hexSpec.degB = true := by decide +kernel

theorem hexWf : hexCert.wfB = true := by decide +kernel

theorem hexCov : hexCert.covB = true := by decide +kernel

/-- **The cycle `6`-pole `H₆`.** -/
def hexPole : Pole hexSpec.graph 6 := hexSpec.toPole hexDeg

theorem hexPole_allLive : hexPole.AllLive := KSpec.allLive hexDeg

/-! ## The partial-sum criterion -/

theorem hex_vec_capInd : ColCert.gridAll 6
    (fun cs ↦ !hexCert.validB cs || decide (capInd (hexCert.word cs) = true)) = true := by
  decide +kernel

/-- The check behind the converse: the colours `z, x₁, …, x₅` define a colouring. -/
def hexBackB (x : Word 6) : Bool :=
  cols.all fun z ↦ !capValid x z ||
    (hexCert.validB [z, x 0, x 1, x 2, x 3, x 4] && weq (hexCert.word [z, x 0, x 1, x 2, x 3, x 4]) x)

theorem hexBack_all : (cols.all fun a ↦ cols.all fun b ↦ cols.all fun c ↦ cols.all fun d ↦
    cols.all fun e ↦ cols.all fun f ↦ hexBackB (w6 a b c d e f)) = true := by
  decide +kernel

/-- **The criterion `capInd` is colourability of `H₆` with boundary `x`.** -/
theorem vec_hex (x : Word 6) :
    (∃ g, hexPole.IsColouring g ∧ hexPole.bd g = x) ↔ capInd x = true := by
  rw [hexPole, KCert.mem_vec_iff hexDeg hexWf hexCov]
  constructor
  · rintro ⟨cs, hlen, hval, rfl⟩
    have := (KCert.gridAll_iff 6 _).mp hex_vec_capInd cs hlen (KCert.free_ne_zero hexWf hlen hval)
    simpa [hval] using this
  · intro h
    obtain ⟨z, hz, hzv⟩ := List.any_eq_true.mp h
    obtain ⟨-, -, hx0, -⟩ := capValid_spec hzv
    have hb := forall_words hexBack_all hx0
    have := List.all_eq_true.mp hb z hz
    simp only [hzv, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    exact ⟨_, rfl, this.1, eq_of_weq this.2⟩

/-- **Lemma hex-partition, first assertion.** `Col(H₆) = (1; E(C₆); {3, 7, 8, 15})`. -/
theorem Col_hex : hexPole.Col = HexCol := by
  ext y
  constructor
  · intro hy
    obtain ⟨g, hg, rfl⟩ := hexPole.mem_Col.mp hy
    exact (hex_partition (hexPole.admissible_bd hexPole_allLive hg)).1.mp
      ((vec_hex _).mp ⟨g, hg, rfl⟩)
  · intro hy
    have h1 : capInd (typeWord y) = true := by
      rw [(hex_partition (admissible_typeWord y)).1, typ_typeWord]
      exact hy
    obtain ⟨g, hg, hbd⟩ := (vec_hex _).mpr h1
    refine hexPole.mem_Col.mpr ⟨g, hg, ?_⟩
    rw [hbd, typ_typeWord]

/-! ## Cyclic distances -/

/-- The cyclic distance `d(i, j) = min(|i - j|, 6 - |i - j|)` of two positions. -/
def cdist (i j : Fin 6) : ℕ :=
  min (if i.val ≤ j.val then j.val - i.val else i.val - j.val)
    (6 - if i.val ≤ j.val then j.val - i.val else i.val - j.val)

/-- The cyclic distance of the pair `pr p`. -/
def pdist (p : Fin 15) : ℕ := cdist (pr p).1 (pr p).2

/-- The distances of the matching `M_{q+1}`, in non-decreasing order. -/
def mdists (q : Fin 15) : List ℕ :=
  (([0, 1, 2, 3, 4, 5] : List (Fin 6)).filter fun i ↦ decide (i < mt q i)).map
    (fun i ↦ cdist i (mt q i)) |>.insertionSort (· ≤ ·)

-- Mathlib keeps the bodies of insertionSort and orderedInsert private. Expose the
-- same recursion to the kernel here, retaining insertionSort in the statement.
private def insertDist (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertDist a l

private theorem insertDist_eq (a : ℕ) (l : List ℕ) :
    l.orderedInsert (· ≤ ·) a = insertDist a l := by
  induction l with
  | nil => rw [List.orderedInsert_nil, insertDist]
  | cons b l ih => rw [List.orderedInsert_cons, insertDist, ih]

private theorem sortDist_eq : List.insertionSort (α := ℕ) (· ≤ ·) =
    fun l ↦ l.foldr insertDist [] := by
  funext l
  induction l with
  | nil => rw [List.insertionSort_nil, List.foldr_nil]
  | cons a l ih => rw [List.insertionSort_cons, insertDist_eq, ih, List.foldr_cons]

/-- `E(C₆)` is the set of pairs at cyclic distance `1`. -/
theorem hexEdges_eq : ({0, 5, 9, 12, 14, 4} : Finset (Fin 15)) =
    Finset.univ.filter fun p ↦ pdist p = 1 := by decide +kernel

/-- **Lemma hex-partition.** The colour set of `H₆` is `(1; E(C₆); {3, 7, 8, 15})`, namely `A`,
the six `B_e` with `d(e) = 1`, the `T_M` whose matchings have distances `(1, 1, 3)` (`T₃, T₇,
T₁₅`) or `(3, 3, 3)` (`T₈`), `11` types in all.  The remaining `20` types form three disjoint
sets: `𝒦 = {T₁, T₁₃} = {112233, 122331}`, the matchings with distances `(1, 1, 1)`;
`𝓔* = π₀(𝓔₁₃) = (0; \overline{C₆}; {5, 9, 11})` with `12` types, where `{5, 9, 11}` are the
matchings with distances `(2, 2, 3)`; and `𝒰`, the six matchings with distances `(1, 2, 2)`. -/
theorem hex_partition_full :
    hexPole.Col = triple true {0, 5, 9, 12, 14, 4} {2, 6, 7, 14} ∧
    hexPole.Col = {tA} ∪ (Finset.univ.filter fun p ↦ pdist p = 1).image tB ∪
      (Finset.univ.filter fun q ↦ mdists q = [1, 1, 3] ∨ mdists q = [3, 3, 3]).image tT ∧
    hexPole.Col.card = 11 ∧
    Kset = {tT 0, tT 12} ∧ Kset = {typ (wd 1 1 2 2 3 3), typ (wd 1 2 2 3 3 1)} ∧
    Kset = (Finset.univ.filter fun q ↦ mdists q = [1, 1, 1]).image tT ∧
    Estar = permSet piMap (Eset 13) ∧
    Estar = triple false (Finset.univ.filter fun p ↦ pdist p ≠ 1) {4, 8, 10} ∧
    ({4, 8, 10} : Finset (Fin 15)) = Finset.univ.filter (fun q ↦ mdists q = [2, 2, 3]) ∧
    Estar.card = 12 ∧
    Uset = (Finset.univ.filter fun q ↦ mdists q = [1, 2, 2]).image tT ∧ Uset.card = 6 ∧
    Disjoint hexPole.Col Kset ∧ Disjoint hexPole.Col Estar ∧ Disjoint hexPole.Col Uset ∧
    Disjoint Kset Estar ∧ Disjoint Kset Uset ∧ Disjoint Estar Uset ∧
    hexPole.Col ∪ Kset ∪ Estar ∪ Uset = Omega := by
  rw [Col_hex]
  unfold mdists
  rw [sortDist_eq]
  obtain ⟨d1, d2, d3, d4, d5, d6, hu⟩ := partition
  refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    rfl, by rw [estar_eq]; decide +kernel, by decide +kernel, by rw [estar_eq]; decide +kernel,
    by decide +kernel, by decide +kernel, d1, d2, d3, d4, d5, d6, hu⟩

/-- The remark after Lemma hex-partition: `Col(H₆)` is the entry `𝒜₇` of KMN13, Table 2, after
the reordering `x ↦ x ∘ (1, 5, 3, 4, 2, 6)` of the free ends. -/
theorem hexCol_eq_A7 : hexPole.Col = permSet ![0, 4, 2, 3, 1, 5] (Aset 7) := by
  rw [Col_hex]
  decide +kernel

end SixPoles
end GraphPuzzles
