module

public import GraphPuzzles.SixPoles.HexPole

@[expose] public section

/-!
# Lemma one-extra: the `4`-poles `H_f`, and four-poles in general

Colour types of degree `4`.  An admissible colour vector of length `4` has colour
multiplicities `4` or `2, 2`; its colour type is one of `1111, 1122, 1212, 1221`, numbered
`0, 1, 2, 3` (`typ4`).  `Col4 P` is the colour set of an ordered `4`-pole.

**Lemma one-extra.** Let `C = v₁ ⋯ v₆` be a six-cycle with exactly one extra edge `f` in
`G[V(C)]`.  Up to a symmetry of `C` (`chord_normal_form`), `f` is `v₁v₂` (parallel to a cycle
edge), `v₁v₃` or `v₁v₄`, and `H_f` is `G[V(C)]` with dangling edges at the four other vertices,
ordered increasingly.  The three `4`-poles are `hfPole 1`, `hfPole 2`, `hfPole 3` (explicit
graphs); `one_extra` computes their colour sets:

| `f` | free ends | `Col(H_f)` |
| --- | --- | --- |
| `v₁v₂` (parallel) | `v₃, v₄, v₅, v₆` | `{1111, 1122, 1221}` |
| `v₁v₃` | `v₂, v₄, v₅, v₆` | `{1111, 1122, 1221}` |
| `v₁v₄` | `v₂, v₃, v₅, v₆` | `{1111, 1122, 1212}` |

Also proved: the observation of Chladný and Škoviera (CS10, beginning of §3) used in the paper's
proof of Lemma inducedness, that a colourable cubic `4`-pole has at least two colour types
(`two_le_card_Col4`); the Lean proof of Lemma inducedness uses the finite check `chordOK_all`
instead.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph PoleSpec

/-! ## Colour types of degree four -/

/-- The colour type of a colour vector of length `4`: `0 = 1111`, `1 = 1122`, `2 = 1212`,
`3 = 1221`. -/
def typ4 (x : Word 4) : Fin 4 :=
  if x 0 = x 1 ∧ x 0 = x 2 ∧ x 0 = x 3 then 0 else if x 0 = x 1 then 1 else if x 0 = x 2 then 2
  else 3

/-- The representatives `1111, 1122, 1212, 1221`. -/
def typeWord4 : Fin 4 → Word 4 :=
  ![![c₁, c₁, c₁, c₁], ![c₁, c₁, c₂, c₂], ![c₁, c₂, c₁, c₂], ![c₁, c₂, c₂, c₁]]

/-- Pointwise Boolean equality of words of length `4`. -/
def weq4 (x y : Word 4) : Bool :=
  decide (x 0 = y 0) && decide (x 1 = y 1) && decide (x 2 = y 2) && decide (x 3 = y 3)

theorem eq_of_weq4 {x y : Word 4} (h : weq4 x y = true) : x = y := by
  simp only [weq4, Bool.and_eq_true, decide_eq_true_eq] at h
  funext i; fin_cases i
  exacts [h.1.1.1, h.1.1.2, h.1.2, h.2]

/-- The orbit check behind `typ4_spec`. -/
def orbit4B : Bool :=
  cols.all fun a ↦ cols.all fun b ↦ cols.all fun c ↦ cols.all fun d ↦
    !decide (a + b + c + d = 0) ||
      (List.finRange 6).any fun s ↦ weq4 (act s (typeWord4 (typ4 ![a, b, c, d]))) ![a, b, c, d]

theorem orbit4B_eq : orbit4B = true := by decide +kernel

/-- Every admissible colour vector of length `4` lies in the `S₃`-orbit of the representative
of its type, and the four representatives lie in distinct orbits: there are exactly four
admissible colour types of degree `4`. -/
theorem typ4_spec : (∀ x : Word 4, (∀ i, x i ≠ 0) → x 0 + x 1 + x 2 + x 3 = 0 →
      ∃ s : Fin 6, act s (typeWord4 (typ4 x)) = x) ∧
    (∀ t : Fin 4, typ4 (typeWord4 t) = t) ∧ ∀ (s : Fin 6) (x : Word 4), typ4 (act s x) = typ4 x := by
  refine ⟨fun x hx hs ↦ ?_, by decide, fun s x ↦ ?_⟩
  · have h := orbit4B_eq
    simp only [orbit4B, List.all_eq_true] at h
    have h' := h _ (mem_cols _ (hx 0)) _ (mem_cols _ (hx 1)) _ (mem_cols _ (hx 2))
      _ (mem_cols _ (hx 3))
    have hw : (![x 0, x 1, x 2, x 3] : Word 4) = x := by funext j; fin_cases j <;> rfl
    rw [hs, hw] at h'
    simp only [decide_true, Bool.not_true, Bool.false_or, List.any_eq_true] at h'
    obtain ⟨s, -, hs'⟩ := h'
    exact ⟨s, eq_of_weq4 hs'⟩
  · simp only [typ4, act, (cperm_injective s).eq_iff]

namespace Pole

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {H : LoopMultigraph V E}

open Classical in
/-- The colour set of an ordered `4`-pole. -/
noncomputable def Col4 (P : Pole H 4) : Finset (Fin 4) := P.colourings.image fun g ↦ typ4 (P.bd g)

theorem mem_Col4 {P : Pole H 4} {y : Fin 4} : y ∈ P.Col4 ↔ ∃ g, P.IsColouring g ∧ typ4 (P.bd g) = y := by
  classical
  simp [Col4, mem_colourings]

end Pole

/-! ## The three `4`-poles `H_f` -/

/-- The `4`-pole `H_f` for `f = v₁v₂` (`d = 1`, parallel), `v₁v₃` (`d = 2`), `v₁v₄` (`d = 3`).
Vertices `0, …, 5` are `v₁, …, v₆`; edges `0, …, 5` are the cycle edges `vᵢvᵢ₊₁`, edge `6` is
`f`, and edges `7, …, 10` are the dangling edges, in the order of the free ends. -/
abbrev hfSpec : ℕ → KSpec 4
  | 1 => ⟨6, 11, ![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 5], ![5, 0], ![0, 1],
      ![2, 6], ![3, 7], ![4, 8], ![5, 9]]⟩
  | 2 => ⟨6, 11, ![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 5], ![5, 0], ![0, 2],
      ![1, 6], ![3, 7], ![4, 8], ![5, 9]]⟩
  | _ => ⟨6, 11, ![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 5], ![5, 0], ![0, 3],
      ![1, 6], ![2, 7], ![4, 8], ![5, 9]]⟩

/-- Colouring certificate for `f = v₁v₂`: free colours on `e₁, f, e₇, e₈, e₉`. -/
def hfCert1 : KCert (hfSpec 1) where
  K := 5
  free := [0, 6, 7, 8, 9]
  mask := ![[true, false, false, false, false], [true, true, false, false, false],
    [true, true, true, false, false], [true, true, true, true, false],
    [true, true, true, true, true], [true, true, false, false, false],
    [false, true, false, false, false], [false, false, true, false, false],
    [false, false, false, true, false], [false, false, false, false, true],
    [false, false, true, true, true]]
  steps := [((5, 1), (0, 0), (6, 0)), ((1, 0), (0, 1), (6, 1)), ((2, 0), (1, 1), (7, 0)),
    ((3, 0), (2, 1), (8, 0)), ((4, 0), (3, 1), (9, 0)), ((10, 0), (4, 1), (5, 0))]
  tE := ![(7, 1), (8, 1), (9, 1), (10, 1)]

/-- Colouring certificate for `f = v₁v₃`: free colours on `e₁, f, e₂, e₈, e₉`. -/
def hfCert2 : KCert (hfSpec 2) where
  K := 5
  free := [0, 6, 1, 8, 9]
  mask := ![[true, false, false, false, false], [false, false, true, false, false],
    [false, true, true, false, false], [false, true, true, true, false],
    [false, true, true, true, true], [true, true, false, false, false],
    [false, true, false, false, false], [true, false, true, false, false],
    [false, false, false, true, false], [false, false, false, false, true],
    [true, false, true, true, true]]
  steps := [((5, 1), (0, 0), (6, 0)), ((7, 0), (0, 1), (1, 0)), ((2, 0), (1, 1), (6, 1)),
    ((3, 0), (2, 1), (8, 0)), ((4, 0), (3, 1), (9, 0)), ((10, 0), (4, 1), (5, 0))]
  tE := ![(7, 1), (8, 1), (9, 1), (10, 1)]

/-- Colouring certificate for `f = v₁v₄`: free colours on `e₁, f, e₂, e₈, e₉`. -/
def hfCert3 : KCert (hfSpec 3) where
  K := 5
  free := [0, 6, 1, 8, 9]
  mask := ![[true, false, false, false, false], [false, false, true, false, false],
    [false, false, true, true, false], [false, true, true, true, false],
    [false, true, true, true, true], [true, true, false, false, false],
    [false, true, false, false, false], [true, false, true, false, false],
    [false, false, false, true, false], [false, false, false, false, true],
    [true, false, true, true, true]]
  steps := [((5, 1), (0, 0), (6, 0)), ((7, 0), (0, 1), (1, 0)), ((2, 0), (1, 1), (8, 0)),
    ((3, 0), (2, 1), (6, 1)), ((4, 0), (3, 1), (9, 0)), ((10, 0), (4, 1), (5, 0))]
  tE := ![(7, 1), (8, 1), (9, 1), (10, 1)]

theorem hfDeg1 : (hfSpec 1).degB = true := by decide +kernel
theorem hfDeg2 : (hfSpec 2).degB = true := by decide +kernel
theorem hfDeg3 : (hfSpec 3).degB = true := by decide +kernel
theorem hfWf1 : hfCert1.wfB = true := by decide +kernel
theorem hfWf2 : hfCert2.wfB = true := by decide +kernel
theorem hfWf3 : hfCert3.wfB = true := by decide +kernel
theorem hfCov1 : hfCert1.covB = true := by decide +kernel
theorem hfCov2 : hfCert2.covB = true := by decide +kernel
theorem hfCov3 : hfCert3.covB = true := by decide +kernel

/-- The ordered `4`-pole `H_f` with `f = v₁v₂`, `v₁v₃` or `v₁v₄` for `d = 1, 2, 3`. -/
def hfPole1 : Pole (hfSpec 1).graph 4 := (hfSpec 1).toPole hfDeg1
/-- `H_f` for `f = v₁v₃`. -/
def hfPole2 : Pole (hfSpec 2).graph 4 := (hfSpec 2).toPole hfDeg2
/-- `H_f` for `f = v₁v₄`. -/
def hfPole3 : Pole (hfSpec 3).graph 4 := (hfSpec 3).toPole hfDeg3

/-- The colour set of an explicit pole from its certificate: every nowhere-zero choice of free
colours has a type in `T`, and every type of `T` is realised by a listed choice. -/
theorem col4_eq {S : KSpec 4} {C : KCert S} (h : S.degB = true) (hC : C.wfB = true)
    (hcov : C.covB = true) {T : Finset (Fin 4)}
    (h1 : ColCert.gridAll C.K (fun cs ↦ !C.validB cs || decide (typ4 (C.word cs) ∈ T)) = true)
    (wits : List (List Color))
    (h2 : (List.finRange 4).all (fun y ↦ !decide (y ∈ T) || wits.any fun cs ↦
      decide (cs.length = C.K) && C.validB cs && decide (typ4 (C.word cs) = y)) = true) :
    (S.toPole h).Col4 = T := by
  ext y
  constructor
  · intro hy
    obtain ⟨g, hg, rfl⟩ := Pole.mem_Col4.mp hy
    exact KCert.forall_vec (Q := fun x ↦ typ4 x ∈ T) h hC hcov h1 hg
  · intro hy
    have := List.all_eq_true.mp h2 y (List.mem_finRange y)
    simp only [hy, decide_true, Bool.not_true, Bool.false_or] at this
    obtain ⟨cs, -, hcs⟩ := List.any_eq_true.mp this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
    obtain ⟨⟨hlen, hval⟩, hty⟩ := hcs
    obtain ⟨g, hg, hbd⟩ := (KCert.mem_vec_iff h hC hcov _).mpr ⟨cs, hlen, hval, rfl⟩
    exact Pole.mem_Col4.mpr ⟨g, hg, by rw [hbd, hty]⟩

theorem hfCol1 : hfPole1.Col4 = {0, 1, 3} :=
  col4_eq hfDeg1 hfWf1 hfCov1 (by decide +kernel)
    [[c₁, c₂, c₁, c₁, c₁], [c₁, c₂, c₁, c₁, c₂], [c₁, c₂, c₁, c₃, c₃]] (by decide +kernel)

theorem hfCol2 : hfPole2.Col4 = {0, 1, 3} :=
  col4_eq hfDeg2 hfWf2 hfCov2 (by decide +kernel)
    [[c₁, c₂, c₃, c₂, c₂], [c₁, c₂, c₃, c₂, c₁], [c₁, c₂, c₃, c₃, c₃]] (by decide +kernel)

theorem hfCol3 : hfPole3.Col4 = {0, 1, 2} :=
  col4_eq hfDeg3 hfWf3 hfCov3 (by decide +kernel)
    [[c₁, c₂, c₃, c₂, c₂], [c₁, c₂, c₂, c₃, c₁], [c₁, c₂, c₂, c₁, c₃]] (by decide +kernel)

/-- The symmetries of the six-cycle `C₆` on the positions `0, …, 5` (rotations and
reflections). -/
def dihedral (r : Fin 6) (refl : Bool) (i : Fin 6) : Fin 6 := if refl then r - i else r + i

/-- **Lemma one-extra, normal form of the chord.** Every extra edge `f = vᵢvⱼ` of a six-cycle is
mapped by a symmetry of `C₆` to `v₁v_{1+d}` with `d = d(i, j) ∈ {1, 2, 3}`; it is parallel to an
edge of `C` exactly when `d = 1`. -/
theorem chord_normal_form : ∀ i j : Fin 6, i ≠ j → ∃ r refl,
    ((dihedral r refl i = 0 ∧ dihedral r refl j = cdist i j) ∨
      (dihedral r refl j = 0 ∧ dihedral r refl i = cdist i j)) ∧
    1 ≤ cdist i j ∧ cdist i j ≤ 3 ∧ (cdist i j = 1 ↔ (j = i + 1 ∨ i = j + 1)) := by
  decide

/-- **Lemma one-extra.** The colour sets of the three `4`-poles `H_f`:
`{1111, 1122, 1221}` for `f = v₁v₂` (parallel) and `f = v₁v₃`, and `{1111, 1122, 1212}` for
`f = v₁v₄`; in particular `|Col(H_f)| = 3` in all three cases. -/
theorem one_extra :
    hfPole1.Col4 = {typ4 ![c₁, c₁, c₁, c₁], typ4 ![c₁, c₁, c₂, c₂], typ4 ![c₁, c₂, c₂, c₁]} ∧
    hfPole2.Col4 = {typ4 ![c₁, c₁, c₁, c₁], typ4 ![c₁, c₁, c₂, c₂], typ4 ![c₁, c₂, c₂, c₁]} ∧
    hfPole3.Col4 = {typ4 ![c₁, c₁, c₁, c₁], typ4 ![c₁, c₁, c₂, c₂], typ4 ![c₁, c₂, c₁, c₂]} ∧
    hfPole1.Col4.card = 3 ∧ hfPole2.Col4.card = 3 ∧ hfPole3.Col4.card = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hfCol1, hfCol2, hfCol3] <;> decide

/-! ## Colourable `4`-poles have two colour types (CS10) -/

/-- The `10` involutions of `Fin 4`. -/
def inv4 : List (Fin 4 → Fin 4) :=
  [![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 1, 0, 3], ![3, 1, 2, 0], ![0, 2, 1, 3], ![0, 3, 2, 1],
    ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem mem_inv4 (m : Fin 4 → Fin 4) (hm : ∀ i, m (m i) = i) : m ∈ inv4 := by
  have key : ∀ a b c d : Fin 4, (∀ i, ![a, b, c, d] (![a, b, c, d] i) = i) →
      ![a, b, c, d] ∈ inv4 := by decide
  have hm' : m = ![m 0, m 1, m 2, m 3] := by funext j; fin_cases j <;> rfl
  rw [hm']
  exact key _ _ _ _ (hm' ▸ hm)

/-- The word check: for every admissible vector some colour `γ` has the property that, whatever
the `γ`-Kempe pairing, switching one Kempe chain changes the colour type. -/
def cs10B (x : Word 4) : Bool :=
  !decide (x 0 + x 1 + x 2 + x 3 = 0) || cols.any fun γ ↦ inv4.all fun m ↦
    !decide (Compat m γ x) || (List.finRange 4).any fun t ↦
      decide (m t ≠ t) && decide (typ4 (swapAt γ {t, m t} x) ≠ typ4 x)

theorem cs10B_eq : (cols.all fun a ↦ cols.all fun b ↦ cols.all fun c ↦ cols.all fun d ↦
    cs10B ![a, b, c, d]) = true := by decide +kernel

theorem cs10B_all {a b c d : Color} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    cs10B ![a, b, c, d] = true := by
  have h := cs10B_eq
  simp only [List.all_eq_true] at h
  exact h _ (mem_cols _ ha) _ (mem_cols _ hb) _ (mem_cols _ hc) _ (mem_cols _ hd)

/-- **Chladný–Škoviera (CS10, §3).** Every colourable ordered cubic `4`-pole (with four free
ends) has at least two colour types. -/
theorem two_le_card_Col4 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {H : LoopMultigraph V E} (P : Pole H 4) (hl : ∀ t, P.Live t) {g : E → Color}
    (hg : P.IsColouring g) : 2 ≤ P.Col4.card := by
  classical
  have hx : ∀ t, P.bd g t ≠ 0 := fun t ↦ by
    rw [P.bd_of_live (hl t)]; exact hg.1 _ (P.termHalf_mem (hl t))
  have hs : P.bd g 0 + P.bd g 1 + P.bd g 2 + P.bd g 3 = 0 := by
    have := hg.sum_bd; rwa [Fin.sum_univ_four] at this
  have hc := cs10B_all (hx 0) (hx 1) (hx 2) (hx 3)
  have hw : (![P.bd g 0, P.bd g 1, P.bd g 2, P.bd g 3] : Word 4) = P.bd g := by
    funext j; fin_cases j <;> rfl
  rw [hw] at hc
  simp only [cs10B, hs, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true] at hc
  obtain ⟨γ, hγc, hall⟩ := hc
  have hγ : γ ≠ 0 := ne_zero_of_mem_cols γ hγc
  have hm := List.all_eq_true.mp hall _ (mem_inv4 _ (Pole.pairing_involutive hg hγ))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with hm | ⟨t, -, ht, hne⟩
  · exact absurd (Pole.compat_pairing hg hγ) hm
  have hA : ∀ s ∈ ({t, P.pairing g γ t} : Finset (Fin 4)),
      P.pairing g γ s ∈ ({t, P.pairing g γ t} : Finset (Fin 4)) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · right; rfl
    · left; exact Pole.pairing_involutive hg hγ t
  have hbd := Pole.bd_switch hg hγ hA
  have h1 : typ4 (P.bd g) ∈ P.Col4 := Pole.mem_Col4.mpr ⟨g, hg, rfl⟩
  have h2 : typ4 (swapAt γ {t, P.pairing g γ t} (P.bd g)) ∈ P.Col4 :=
    Pole.mem_Col4.mpr ⟨_, hg.switch hγ _, by rw [hbd]⟩
  have := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
  rw [Finset.card_pair (Ne.symm hne)] at this
  exact this

end SixPoles
end GraphPuzzles
