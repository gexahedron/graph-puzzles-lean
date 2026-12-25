module

public import GraphPuzzles.SixPoles.Words

@[expose] public section

/-!
# Colour types of degree six

Section 2.1 of the paper.  Colours `1, 2, 3` of the paper are `c₁, c₂, c₃` of `Words.lean`.
The `31` admissible colour types of degree `6` are listed in the order of Table 1 of
Karabáš–Máčajová–Nedela (2013): entry `i` of `typeList` is bit `i` of a characteristic vector.
With this order the paper's mask formula (eq:mask-formula) reads

* bit `30` is the monochromatic type `A = 111111`;
* bit `29 - p` is the bichromatic type `B_e` of the pair `e = pr p` (`p = j - 1` for the pair
  `e_j` of the paper);
* bit `14 - q` is the trichromatic type `T_M` of the matching `M = M_{q+1}`.

The type of a colour vector is computed from its *equality pattern* (which positions carry equal
colours); two colour vectors with nonzero entries have the same pattern exactly when one is
obtained from the other by a permutation of the colours.  `typ x` is the bit of the type of
`x`, and `inOrbit_typ` shows `x ∈ [typeWord (typ x)]` for every admissible `x`.
-/

namespace GraphPuzzles
namespace SixPoles

/-! ## The table of colour types -/

/-- The paper's colour `j ∈ {1,2,3}`. -/
def dg : ℕ → Color
  | 1 => c₁
  | 2 => c₂
  | _ => c₃

/-- A colour vector written with the paper's digits. -/
def wd (a b c d e f : ℕ) : Word 6 := w6 (dg a) (dg b) (dg c) (dg d) (dg e) (dg f)

/-- The `31` colour types of degree `6` in the order of Table 1 of KMN13 (entry `i` is
bit `i`). -/
def typeList : List (Word 6) := [
  wd 1 2 3 3 2 1, wd 1 2 3 2 3 1, wd 1 2 2 3 3 1, wd 1 2 3 3 1 2, wd 1 2 3 2 1 3,
  wd 1 2 2 3 1 3, wd 1 2 3 1 3 2, wd 1 2 3 1 2 3, wd 1 2 2 1 3 3, wd 1 2 1 3 3 2,
  wd 1 2 1 3 2 3, wd 1 2 1 2 3 3, wd 1 1 2 3 3 2, wd 1 1 2 3 2 3, wd 1 1 2 2 3 3,
  wd 1 1 1 1 2 2, wd 1 1 1 2 1 2, wd 1 1 1 2 2 1, wd 1 1 2 1 1 2, wd 1 1 2 1 2 1,
  wd 1 1 2 2 1 1, wd 1 2 1 1 1 2, wd 1 2 1 1 2 1, wd 1 2 1 2 1 1, wd 1 2 2 1 1 1,
  wd 1 2 2 2 2 1, wd 1 2 2 2 1 2, wd 1 2 2 1 2 2, wd 1 2 1 2 2 2, wd 1 1 2 2 2 2,
  wd 1 1 1 1 1 1]

theorem typeList_length : typeList.length = 31 := rfl

/-- The colour type with bit number `i` (Table 1 of KMN13). -/
def typeWord (i : Fin 31) : Word 6 := typeList.get (i.cast typeList_length.symm)

/-- A colour set of degree `6`: a set of colour types, given by their bit numbers. -/
abbrev ColourSet := Finset (Fin 31)

/-- The colour set with characteristic vector `n` (the decimal integers of KMN13, Table 2). -/
def ofMask (n : ℕ) : ColourSet := Finset.univ.filter fun i ↦ n.testBit i.val

/-- The characteristic vector of a colour set. -/
def toMask (S : ColourSet) : ℕ := ∑ i ∈ S, 2 ^ i.val

/-- The colour vector `x` lies in the `S₃`-orbit `[a]` of the colour type `a = typeWord t`. -/
def InOrbit (t : Fin 31) (x : Word 6) : Prop := ∃ s : Fin 6, act s (typeWord t) = x

/-! ## Equality patterns and the type of a colour vector -/

/-- The equality pattern: bit `k` records whether the `k`-th pair (lexicographic order) of
positions carries equal colours. -/
def pat (x : Word 6) : ℕ :=
  (if x 0 = x 1 then 1 else 0) + (if x 0 = x 2 then 2 else 0) + (if x 0 = x 3 then 4 else 0) +
  (if x 0 = x 4 then 8 else 0) + (if x 0 = x 5 then 16 else 0) + (if x 1 = x 2 then 32 else 0) +
  (if x 1 = x 3 then 64 else 0) + (if x 1 = x 4 then 128 else 0) +
  (if x 1 = x 5 then 256 else 0) + (if x 2 = x 3 then 512 else 0) +
  (if x 2 = x 4 then 1024 else 0) + (if x 2 = x 5 then 2048 else 0) +
  (if x 3 = x 4 then 4096 else 0) + (if x 3 = x 5 then 8192 else 0) +
  (if x 4 = x 5 then 16384 else 0)

/-- The equality patterns of the `31` colour types. -/
def patList : List ℕ := [656, 1104, 4144, 776, 2120, 8232, 1284, 2180, 16420, 4354, 8322,
  16450, 6145, 9217, 16897, 16999, 9387, 6451, 6349, 9557, 17305, 5902, 10902, 19546, 28732,
  5872, 11112, 19876, 29122, 32257, 32767]

theorem patList_eq : patList = typeList.map pat := by decide +kernel

/-- The bit number of the colour type of a colour vector (`30` for words of no type). -/
def typ (x : Word 6) : Fin 31 := ⟨min (patList.idxOf (pat x)) 30, by omega⟩

theorem pat_act (s : Fin 6) (x : Word 6) : pat (act s x) = pat x := by
  simp only [pat, act, (cperm_injective s).eq_iff]

theorem typ_act (s : Fin 6) (x : Word 6) : typ (act s x) = typ x := by
  simp only [typ, pat_act]

theorem typ_typeWord : ∀ t : Fin 31, typ (typeWord t) = t := by decide +kernel

theorem typ_eq_of_inOrbit {t : Fin 31} {x : Word 6} (h : InOrbit t x) : typ x = t := by
  obtain ⟨s, rfl⟩ := h
  rw [typ_act, typ_typeWord]

/-! ## Boolean helpers -/

/-- The six positions. -/
def fins : List (Fin 6) := [0, 1, 2, 3, 4, 5]

theorem mem_fins (i : Fin 6) : i ∈ fins := by revert i; decide

/-- The three colours. -/
def cols : List Color := [c₁, c₂, c₃]

theorem mem_cols : ∀ c : Color, c ≠ 0 → c ∈ cols := by decide

theorem ne_zero_of_mem_cols : ∀ c ∈ cols, c ≠ 0 := by decide

/-- Pointwise Boolean equality of words. -/
def weq (x y : Word 6) : Bool :=
  decide (x 0 = y 0) && decide (x 1 = y 1) && decide (x 2 = y 2) && decide (x 3 = y 3) &&
    decide (x 4 = y 4) && decide (x 5 = y 5)

theorem eq_of_weq {x y : Word 6} (h : weq x y = true) : x = y := by
  simp only [weq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  funext i
  fin_cases i <;> assumption

theorem weq_self (x : Word 6) : weq x x = true := by simp [weq]

/-- Boolean orbit test. -/
def inOrbitB (t : Fin 31) (x : Word 6) : Bool := fins.any fun s ↦ weq (act s (typeWord t)) x

theorem inOrbit_of_inOrbitB {t : Fin 31} {x : Word 6} (h : inOrbitB t x = true) :
    InOrbit t x := by
  obtain ⟨s, _, h⟩ := List.any_eq_true.mp h
  exact ⟨s, eq_of_weq h⟩

/-- A word is *admissible* if its entries are nonzero colours with sum `0` (Parity Lemma). -/
def Admissible (x : Word 6) : Prop := (∀ i, x i ≠ 0) ∧ ∑ i, x i = 0

theorem inOrbit_typB :
    (cols.all fun a ↦ cols.all fun b ↦ cols.all fun c ↦ cols.all fun d ↦ cols.all fun e ↦
      cols.all fun f ↦ !decide (a + b + c + d + e + f = 0) ||
        inOrbitB (typ (w6 a b c d e f)) (w6 a b c d e f)) = true := by
  decide +kernel

/-- Every admissible colour vector lies in the orbit of its computed type. -/
theorem inOrbit_typ {x : Word 6} (hx : Admissible x) : InOrbit (typ x) x := by
  have h := inOrbit_typB
  simp only [List.all_eq_true] at h
  have h' := h _ (mem_cols _ (hx.1 0)) _ (mem_cols _ (hx.1 1)) _ (mem_cols _ (hx.1 2))
    _ (mem_cols _ (hx.1 3)) _ (mem_cols _ (hx.1 4)) _ (mem_cols _ (hx.1 5))
  have hs := hx.2
  rw [Fin.sum_univ_six] at hs
  rw [hs] at h'
  simp only [decide_true, Bool.not_true, Bool.false_or] at h'
  rw [eq_w6 x]
  exact inOrbit_of_inOrbitB h'

theorem inOrbit_iff_typ {x : Word 6} (hx : Admissible x) {t : Fin 31} :
    InOrbit t x ↔ typ x = t :=
  ⟨typ_eq_of_inOrbit, fun h ↦ h ▸ inOrbit_typ hx⟩

theorem typeWord_ne_zero : ∀ (t : Fin 31) (i : Fin 6), typeWord t i ≠ 0 := by decide +kernel

theorem typeWord_sum : ∀ t : Fin 31, ∑ i, typeWord t i = 0 := by
  intro t
  rw [Fin.sum_univ_six]
  revert t
  decide +kernel

theorem admissible_typeWord (t : Fin 31) : Admissible (typeWord t) :=
  ⟨typeWord_ne_zero t, typeWord_sum t⟩

theorem cperm_add : ∀ (s : Fin 6) (a b : Color), cperm s (a + b) = cperm s a + cperm s b := by
  decide

theorem admissible_act {s : Fin 6} {x : Word 6} (hx : Admissible x) : Admissible (act s x) := by
  refine ⟨fun i ↦ cperm_ne_zero (hx.1 i), ?_⟩
  have hs := hx.2
  rw [Fin.sum_univ_six] at hs ⊢
  simp only [act, ← cperm_add, hs, cperm_zero]

/-- Distinct colour types lie in distinct orbits. -/
theorem eq_of_inOrbit_typeWord {t t' : Fin 31} (h : InOrbit t (typeWord t')) : t = t' := by
  rw [← typ_eq_of_inOrbit h, typ_typeWord]

/-! ## Pairs and perfect matchings of the six positions -/

/-- The `15` pairs of positions in lexicographic order: `pr p` is the pair `e_{p+1}` of the
paper (positions numbered from `0`). -/
def pr : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]

/-- The pair `{i, j}` of the paper's positions `1 ≤ i < j ≤ 6`, as an index. -/
def pidx (i j : ℕ) : Fin 15 :=
  ⟨min 14 (((List.finRange 15).map fun p ↦ ((pr p).1.val + 1, (pr p).2.val + 1)).idxOf (i, j)),
    by omega⟩

/-- The `15` perfect matchings `M_1, …, M_15` of the paper (lexicographic order), as fixed-point
free involutions: `mt q` is `M_{q+1}`. -/
def mt : Fin 15 → Fin 6 → Fin 6 :=
  ![![1, 0, 3, 2, 5, 4], ![1, 0, 4, 5, 2, 3], ![1, 0, 5, 4, 3, 2], ![2, 3, 0, 1, 5, 4],
    ![2, 4, 0, 5, 1, 3], ![2, 5, 0, 4, 3, 1], ![3, 2, 1, 0, 5, 4], ![3, 4, 5, 0, 1, 2],
    ![3, 5, 4, 0, 2, 1], ![4, 2, 1, 5, 0, 3], ![4, 3, 5, 1, 0, 2], ![4, 5, 3, 2, 0, 1],
    ![5, 2, 1, 4, 3, 0], ![5, 3, 4, 1, 2, 0], ![5, 4, 3, 2, 1, 0]]

/-- The pair `pr p` belongs to the matching `mt q`. -/
def pairIn (p q : Fin 15) : Bool := decide (mt q (pr p).1 = (pr p).2)

/-- The monochromatic type `A`. -/
def tA : Fin 31 := 30

/-- The bichromatic type `B_e` of the pair `e = pr p`. -/
def tB (p : Fin 15) : Fin 31 := ⟨29 - p.val, by omega⟩

/-- The trichromatic type `T_M` of the matching `M = mt q`. -/
def tT (q : Fin 15) : Fin 31 := ⟨14 - q.val, by omega⟩

/-- `typeWord tA` is `111111`. -/
theorem typeWord_tA : ∀ i, typeWord tA i = c₁ := by decide +kernel

/-- `typeWord (tB p)` is bichromatic: one colour occupies exactly the two positions of `pr p`
and a second colour the other four. -/
theorem typeWord_tB : ∀ (p : Fin 15) (i : Fin 6),
    typeWord (tB p) i = typeWord (tB p) (pr p).1 ↔ (i = (pr p).1 ∨ i = (pr p).2) := by
  decide +kernel

theorem typeWord_tB_other : ∀ (p : Fin 15) (i j : Fin 6), i ≠ (pr p).1 → i ≠ (pr p).2 →
    j ≠ (pr p).1 → j ≠ (pr p).2 → typeWord (tB p) i = typeWord (tB p) j := by
  decide +kernel

/-- `typeWord (tT q)` is trichromatic: positions `i ≠ j` carry the same colour exactly when
they form a pair of the matching `mt q`. -/
theorem typeWord_tT : ∀ (q : Fin 15) (i j : Fin 6), i ≠ j →
    (typeWord (tT q) i = typeWord (tT q) j ↔ mt q i = j) := by
  decide +kernel

/-- The colour set `(α; Γ; I)`: `α` says whether `A` belongs to it, `Γ` is the set of pairs `e`
with `B_e` in it (its bichromatic graph) and `I` the set of matchings `M` with `T_M` in it. -/
def triple (α : Bool) (Γ I : Finset (Fin 15)) : ColourSet :=
  (if α then {tA} else ∅) ∪ Γ.image tB ∪ I.image tT

/-- The paper's integer `ch(α; Γ; I)` (eq:mask-formula), with `j = p + 1` and `i = q + 1`. -/
def ch (α : Bool) (Γ I : Finset (Fin 15)) : ℕ :=
  (if α then 2 ^ 30 else 0) + ∑ p ∈ Γ, 2 ^ (29 - p.val) + ∑ q ∈ I, 2 ^ (14 - q.val)

/-- The four colour types in which some colour occupies precisely the pair `pr p`:
`L_e = {B_e} ∪ {T_M : e ∈ M}`. -/
def Le (p : Fin 15) : ColourSet :=
  insert (tB p) ((Finset.univ.filter fun q ↦ pairIn p q = true).image tT)

/-! ## Permutations of the free ends -/

/-- A permutation `π = (p₁, …, p₆)` sends `x₁ ⋯ x₆` to `x_{p₁} ⋯ x_{p₆}`, that is, `x ∘ π`
(positions numbered from `0`). Its action on colour sets is `π(𝒳) = {ν(πx) : x ∈ 𝒳}`. -/
def permSet (π : Fin 6 → Fin 6) (S : ColourSet) : ColourSet :=
  S.image fun t ↦ typ (typeWord t ∘ π)

end SixPoles
end GraphPuzzles
