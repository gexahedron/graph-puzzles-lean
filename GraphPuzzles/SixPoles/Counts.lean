module

public import GraphPuzzles.SixPoles.Types
public import GraphPuzzles.SixPoles.Colourings

@[expose] public section

/-!
# Colour sets and counts of colourings of `6`-poles

Section 2.2 of the paper.  For an ordered cubic `6`-pole `P` (all six terminals live):

* `P.Col` is the colour set `Col(P)`: the types of the boundary words of the colourings;
* `P.N x` is the number of colourings inducing the colour vector `x`, and
  `P.count y = P.N (typeWord y)` is the *count* of the type `y`; by colour symmetry
  `P.N x = P.count (typ x)` for every admissible `x`.

Lemma `rect-sq` is proved with the `{1,2}`-Kempe chains, that is, switches of the two colours
other than `c₃`.

* Part (ii) (`rule_one`, `rule_two`): on the colourings with colour `3` exactly on a pair `e`,
  switching the Kempe chain at the first free end outside `e` is an involution that preserves
  the Kempe pairing and changes the type inside `L_e`.  The colourings of a fixed type of
  `L_e` with colour `3` on `e` number `2·count`.
* Part (i) (`count_tB`): for the colourings inducing `x_e` (colour `2` on `e`, colour `1`
  elsewhere) the Kempe pairing has no fixed point and does not contain `e` (otherwise `A`
  would be realised), and the pairs of positions on the two chains through the ends of `e`
  form a `4`-cycle `C ∋ e`.  Switching along `e Δ f` for `f ∈ C` is a bijection between the
  colourings inducing `x_e` and those inducing `x_f` with the same `4`-cycle, so their number
  `q_C` does not depend on `e ∈ C`, and `b_e = Σ_{C ∋ e} q_C`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

/-! ## Words attached to a pair of positions -/

/-- Position `i` belongs to the pair `pr p`. -/
def onPair (p : Fin 15) (i : Fin 6) : Prop := i = (pr p).1 ∨ i = (pr p).2

instance (p : Fin 15) (i : Fin 6) : Decidable (onPair p i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Colour `3` occupies exactly the two positions of the pair `pr p`. -/
def C3On (p : Fin 15) (x : Word 6) : Prop := ∀ i, x i = c₃ ↔ onPair p i

/-- Boolean version of `C3On`. -/
def c3onB (p : Fin 15) (x : Word 6) : Bool := fins.all fun i ↦ decide (x i = c₃ ↔ onPair p i)

theorem c3onB_iff {p : Fin 15} {x : Word 6} : c3onB p x = true ↔ C3On p x := by
  simp only [c3onB, List.all_eq_true, decide_eq_true_eq, C3On]
  exact ⟨fun h i ↦ h i (mem_fins i), fun h i _ ↦ h i⟩

instance (p : Fin 15) (x : Word 6) : Decidable (C3On p x) :=
  decidable_of_iff _ c3onB_iff

/-- The first position outside the pair `pr p`. -/
def fo (p : Fin 15) : Fin 6 := if (pr p).1 ≠ 0 then 0 else if (pr p).2 ≠ 1 then 1 else 2

theorem fo_not (p : Fin 15) : ¬ onPair p (fo p) := by revert p; decide

/-- The colour vector of type `y ∈ L_e` with colour `3` on `e = pr p` and colour `1` at the
first position outside `e`. -/
def rep (p : Fin 15) (y : Fin 31) : Word 6 := fun i ↦
  if onPair p i then c₃ else if typeWord y i = typeWord y (fo p) then c₁ else c₂

/-- Interchange the colours `1` and `2`. -/
def kap (x : Word 6) : Word 6 := act 1 x

/-- The sum of the entries of a word. -/
def ssum (x : Word 6) : Color := x 0 + x 1 + x 2 + x 3 + x 4 + x 5

theorem ssum_eq (x : Word 6) : ssum x = ∑ i, x i := by rw [Fin.sum_univ_six]; rfl

/-- Boolean membership in `L_e`. -/
def inLeB (p : Fin 15) (y : Fin 31) : Bool :=
  decide (y = tB p) || (List.finRange 15).any fun q ↦ pairIn p q && decide (y = tT q)

theorem mem_Le_of_inLeB {p : Fin 15} {y : Fin 31} (h : inLeB p y = true) : y ∈ Le p := by
  simp only [inLeB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
    true_and, Bool.and_eq_true] at h
  simp only [Le, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rcases h with h | ⟨q, hq, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, hq, rfl⟩

/-- All words with nonzero entries satisfy a Boolean property checked on the `729` words. -/
theorem forall_words {Q : Word 6 → Bool}
    (h : (cols.all fun a ↦ cols.all fun b ↦ cols.all fun c ↦ cols.all fun d ↦ cols.all fun e ↦
      cols.all fun f ↦ Q (w6 a b c d e f)) = true) {x : Word 6} (hx : ∀ i, x i ≠ 0) :
    Q x = true := by
  simp only [List.all_eq_true] at h
  have h' := h _ (mem_cols _ (hx 0)) _ (mem_cols _ (hx 1)) _ (mem_cols _ (hx 2))
    _ (mem_cols _ (hx 3)) _ (mem_cols _ (hx 4)) _ (mem_cols _ (hx 5))
  rw [← eq_w6 x] at h'
  exact h'

/-- The word check behind Lemma rect-sq (ii): an admissible word with colour `3` exactly on `e`
has a type in `L_e` and is the representative `rep` of its type or its `1↔2` image. -/
def fc1B (x : Word 6) : Bool :=
  !decide (ssum x = 0) || (List.finRange 15).all fun p ↦ !c3onB p x ||
    (inLeB p (typ x) && (weq x (rep p (typ x)) || weq x (kap (rep p (typ x)))))

theorem fc1_all : (cols.all fun a ↦ cols.all fun b ↦ cols.all fun c ↦ cols.all fun d ↦
    cols.all fun e ↦ cols.all fun f ↦ fc1B (w6 a b c d e f)) = true := by
  decide +kernel

theorem fc1 {x : Word 6} (hx : Admissible x) {p : Fin 15} (hp : C3On p x) :
    typ x ∈ Le p ∧ (x = rep p (typ x) ∨ x = kap (rep p (typ x))) := by
  have h := forall_words fc1_all hx.1
  have hs : ssum x = 0 := by rw [ssum_eq]; exact hx.2
  have hp' : c3onB p x = true := c3onB_iff.mpr hp
  simp only [fc1B, hs, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.mem_finRange, forall_const] at h
  have h2 := h p
  simp only [hp', Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at h2
  obtain ⟨h3, h4⟩ := h2
  refine ⟨mem_Le_of_inLeB h3, ?_⟩
  rcases h4 with h4 | h4
  · exact Or.inl (eq_of_weq h4)
  · exact Or.inr (eq_of_weq h4)

/-- The representatives: colour `3` exactly on `e`, of type `y`, different from their `1↔2`
images, admissible. -/
theorem rep_spec : ∀ p : Fin 15, ∀ y ∈ Le p, C3On p (rep p y) ∧ typ (rep p y) = y ∧
    rep p y ≠ kap (rep p y) ∧ (∀ i, rep p y i ≠ 0) ∧ ssum (rep p y) = 0 := by
  decide +kernel

theorem admissible_rep {p : Fin 15} {y : Fin 31} (hy : y ∈ Le p) : Admissible (rep p y) :=
  ⟨(rep_spec p y hy).2.2.2.1, by rw [← ssum_eq]; exact (rep_spec p y hy).2.2.2.2⟩

theorem cperm_one_eq_c3 : ∀ c : Color, cperm 1 c = c₃ ↔ c = c₃ := by decide

theorem c3On_kap {p : Fin 15} {x : Word 6} (h : C3On p x) : C3On p (kap x) := by
  intro i
  rw [← h i]
  exact cperm_one_eq_c3 (x i)

/-- Kempe switches with respect to `c₃` do not move colour `3`. -/
theorem swapAt_c3_iff {A : Finset (Fin 6)} {x : Word 6} (i : Fin 6) :
    swapAt c₃ A x i = c₃ ↔ x i = c₃ := by
  have key : ∀ a : Color, a ≠ 0 → a ≠ c₃ → a + c₃ ≠ c₃ := by decide
  unfold swapAt
  split_ifs with h
  · exact ⟨fun h' ↦ absurd h' (key _ h.2.1 h.2.2), fun h' ↦ absurd h' h.2.2⟩
  · exact Iff.rfl

theorem c3On_swapAt {p : Fin 15} {A : Finset (Fin 6)} {x : Word 6} (h : C3On p x) :
    C3On p (swapAt c₃ A x) := by
  intro i
  rw [swapAt_c3_iff]
  exact h i

/-- Admissible words of the same type have the same equality pattern. -/
theorem eq_iff_of_typ_eq {x x' : Word 6} (hx : Admissible x) (hx' : Admissible x')
    (h : typ x = typ x') (i j : Fin 6) : x i = x j ↔ x' i = x' j := by
  obtain ⟨s, hs⟩ := inOrbit_typ hx
  obtain ⟨s', hs'⟩ := inOrbit_typ hx'
  rw [← h] at hs'
  rw [← hs, ← hs']
  simp only [act, (cperm_injective s).eq_iff, (cperm_injective s').eq_iff]

/-- A third position outside a pair and two further positions. -/
theorem exists_third : ∀ (p : Fin 15) (t t' : Fin 6), ¬ onPair p t → ¬ onPair p t' →
    ∃ w, ¬ onPair p w ∧ w ≠ t ∧ w ≠ t' := by
  decide

/-! ## The words `x_e`, `4`-cycles and symmetric differences -/

/-- The colour vector `x_e`: colour `2` on the pair `pr p`, colour `1` elsewhere. -/
def xB (p : Fin 15) : Word 6 := fun i ↦ if onPair p i then c₂ else c₁

/-- The vertices of the two Kempe chains through the positions of `pr p`. -/
def quad (m : Fin 6 → Fin 6) (p : Fin 15) (i : Fin 6) : Prop := onPair p i ∨ onPair p (m i)

instance (m : Fin 6 → Fin 6) (p : Fin 15) (i : Fin 6) : Decidable (quad m p i) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The `4`-cycle `C` determined by a Kempe pairing `m` and the pair `pr p`: the pairs joining
the two chains through the ends of `pr p`. -/
def cycE (m : Fin 6 → Fin 6) (p : Fin 15) : Finset (Fin 15) :=
  Finset.univ.filter fun f ↦ quad m p (pr f).1 ∧ quad m p (pr f).2 ∧ m (pr f).1 ≠ (pr f).2

/-- The symmetric difference of two pairs, as a set of positions. -/
def sd (p f : Fin 15) : Finset (Fin 6) :=
  Finset.univ.filter fun i ↦ ¬ (onPair p i ↔ onPair f i)

theorem sd_comm : ∀ p f : Fin 15, sd p f = sd f p := by decide

theorem xB_spec : ∀ p : Fin 15, typ (xB p) = tB p ∧ (∀ i, xB p i ≠ 0 ∧ xB p i ≠ c₃) ∧
    ssum (xB p) = 0 := by
  decide +kernel

theorem admissible_xB (p : Fin 15) : Admissible (xB p) :=
  ⟨fun i ↦ ((xB_spec p).2.1 i).1, by rw [← ssum_eq]; exact (xB_spec p).2.2⟩

/-- Switching `x_e` along `e Δ f` gives `x_f`. -/
theorem swapAt_sd : ∀ p f : Fin 15, swapAt c₃ (sd p f) (xB p) = xB f := by decide +kernel

/-- Switching `x_e` on `e` gives the monochromatic word. -/
theorem swapAt_pair : ∀ p : Fin 15, swapAt c₃ {(pr p).1, (pr p).2} (xB p) = typeWord tA := by
  decide +kernel

/-- Boolean membership in `cycE`. -/
def inCyc (m : Fin 6 → Fin 6) (p f : Fin 15) : Bool :=
  decide (quad m p (pr f).1) && decide (quad m p (pr f).2) && decide (m (pr f).1 ≠ (pr f).2)

theorem mem_cycE {m : Fin 6 → Fin 6} {p f : Fin 15} : f ∈ cycE m p ↔ inCyc m p f = true := by
  simp [cycE, inCyc, and_assoc]

/-- Boolean membership in `sd`. -/
def inSd (p f : Fin 15) (i : Fin 6) : Bool := !(decide (onPair p i) == decide (onPair f i))

theorem mem_sd {p f : Fin 15} {i : Fin 6} : i ∈ sd p f ↔ inSd p f i = true := by
  simp only [sd, Finset.mem_filter, Finset.mem_univ, true_and, inSd]
  by_cases h1 : onPair p i <;> by_cases h2 : onPair f i <;> simp [h1, h2]

/-- The Boolean check of the facts about Kempe pairings used in rect-sq (i). -/
def cycCheck : Bool :=
  invList.all fun m ↦ !(fins.all fun i ↦ decide (m i ≠ i)) ||
    (List.finRange 15).all fun p ↦ decide (m (pr p).1 = (pr p).2) ||
      (inCyc m p p && (List.finRange 15).all fun f ↦ !inCyc m p f ||
        ((fins.all fun i ↦ !inSd p f i || inSd p f (m i)) &&
          ((List.finRange 15).all fun g ↦ inCyc m f g == inCyc m p g) &&
          decide (m (pr f).1 ≠ (pr f).2)))

theorem cycCheck_eq : cycCheck = true := by decide +kernel

/-- The finite facts about fixed-point-free involutions behind rect-sq (i). -/
theorem cyc_spec : ∀ m ∈ invList, (∀ i, m i ≠ i) → ∀ p : Fin 15, m (pr p).1 ≠ (pr p).2 →
    p ∈ cycE m p ∧ ∀ f ∈ cycE m p, (∀ i ∈ sd p f, m i ∈ sd p f) ∧ cycE m f = cycE m p ∧
      m (pr f).1 ≠ (pr f).2 := by
  intro m hm hfp p hp
  have h := cycCheck_eq
  simp only [cycCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.and_eq_true, List.mem_finRange, true_implies] at h
  rcases h m hm with h1 | h1
  · simp only [List.all_eq_false] at h1
    obtain ⟨i, _, hi⟩ := h1
    exact (hi (by simpa using hfp i)).elim
  rcases h1 p with h2 | ⟨h3, h4⟩
  · exact absurd h2 hp
  refine ⟨mem_cycE.mpr h3, fun f hf ↦ ?_⟩
  rcases h4 f with h5 | ⟨⟨h6, h7⟩, h8⟩
  · exact absurd (mem_cycE.mp hf) (by simp [h5])
  refine ⟨fun i hi ↦ ?_, ?_, h8⟩
  · rcases h6 i (mem_fins i) with h9 | h9
    · exact absurd (mem_sd.mp hi) (by simp [h9])
    · exact mem_sd.mpr h9
  · ext g
    rw [mem_cycE, mem_cycE]
    have := h7 g
    simpa using this

/-! ## Counts of colourings -/

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace Pole

variable {H : LoopMultigraph V E} (P : Pole H 6)

/-- All six terminals carry an edge: `P` is a genuine ordered cubic `6`-pole. -/
def AllLive : Prop := ∀ t, P.Live t

open Classical in
/-- The colour set `Col(P)`. -/
noncomputable def Col : ColourSet := P.colourings.image fun g ↦ typ (P.bd g)

open Classical in
/-- The number of colourings inducing the colour vector `x`. -/
noncomputable def N (x : Word 6) : ℕ := (P.colourings.filter fun g ↦ P.bd g = x).card

/-- The count of a colour type. -/
noncomputable def count (y : Fin 31) : ℕ := P.N (typeWord y)

variable {P}

theorem mem_Col {y : Fin 31} : y ∈ P.Col ↔ ∃ g, P.IsColouring g ∧ typ (P.bd g) = y := by
  classical
  simp [Col, mem_colourings]

theorem typ_mem_Col {g : E → Color} (hg : P.IsColouring g) : typ (P.bd g) ∈ P.Col :=
  mem_Col.mpr ⟨g, hg, rfl⟩

theorem admissible_bd (hl : P.AllLive) {g : E → Color} (hg : P.IsColouring g) :
    Admissible (P.bd g) := by
  refine ⟨fun t ↦ ?_, hg.sum_bd⟩
  rw [P.bd_of_live (hl t)]
  exact hg.1 _ (P.termHalf_mem (hl t))

theorem cperm_cperm_permInv : ∀ (s : Fin 6) (x : Color), cperm s (cperm (permInv s) x) = x := by
  decide

/-- The counts are invariant under permutations of the colours. -/
theorem N_act (s : Fin 6) (x : Word 6) : P.N (act s x) = P.N x := by
  classical
  unfold N
  refine Finset.card_nbij' (fun g e ↦ cperm (permInv s) (g e)) (fun g e ↦ cperm s (g e))
    ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_colourings] at hg ⊢
    refine ⟨hg.1.permute _, ?_⟩
    rw [bd_cperm, hg.2, act_permInv]
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_colourings] at hg ⊢
    exact ⟨hg.1.permute _, by rw [bd_cperm, hg.2]⟩
  · intro g _
    funext e
    exact cperm_cperm_permInv s (g e)
  · intro g _
    funext e
    exact cperm_permInv s (g e)

theorem N_eq_count {x : Word 6} (hx : Admissible x) : P.N x = P.count (typ x) := by
  obtain ⟨s, hs⟩ := inOrbit_typ hx
  rw [count]
  conv_lhs => rw [← hs]
  rw [N_act]

theorem N_bd_pos {g : E → Color} (hg : P.IsColouring g) : 0 < P.N (P.bd g) := by
  classical
  unfold N
  exact Finset.card_pos.mpr ⟨g, by simp [mem_colourings, hg]⟩

theorem count_eq_zero_of_not_mem {y : Fin 31} (hy : y ∉ P.Col) : P.count y = 0 := by
  classical
  unfold count N
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun g hg ↦ hy ?_)
  simp only [Finset.mem_filter, mem_colourings] at hg
  rw [← typ_typeWord y, ← hg.2]
  exact typ_mem_Col hg.1

/-- If every type of `X ⊇ Col(P)` has count `0`, then `P` is uncolourable. -/
theorem not_isColouring_of_counts (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X)
    (hz : ∀ y ∈ X, P.count y = 0) (g : E → Color) : ¬ P.IsColouring g := by
  intro hg
  have h := N_bd_pos hg
  rw [N_eq_count (admissible_bd hl hg), hz _ (hX (typ_mem_Col hg))] at h
  exact lt_irrefl 0 h

/-! ## Lemma rect-sq (ii) -/

/-- The colourings with colour `3` exactly on the pair `pr p`. -/
noncomputable def W (P : Pole H 6) (p : Fin 15) : Finset (E → Color) :=
  P.colourings.filter fun g ↦ C3On p (P.bd g)

open Classical in
/-- The number of colourings of type `y` with colour `3` exactly on `pr p`. -/
noncomputable def nW (P : Pole H 6) (p : Fin 15) (y : Fin 31) : ℕ :=
  ((P.W p).filter fun g ↦ typ (P.bd g) = y).card

theorem nW_eq (hl : P.AllLive) {p : Fin 15} {y : Fin 31} (hy : y ∈ Le p) :
    P.nW p y = 2 * P.count y := by
  classical
  obtain ⟨hc3, htyp, hne, -, -⟩ := rep_spec p y hy
  have hsplit : ((P.W p).filter fun g ↦ typ (P.bd g) = y) =
      (P.colourings.filter fun g ↦ P.bd g = rep p y) ∪
        (P.colourings.filter fun g ↦ P.bd g = kap (rep p y)) := by
    ext g
    simp only [W, Finset.mem_filter, Finset.mem_union, mem_colourings]
    constructor
    · rintro ⟨⟨hg, hp⟩, hty⟩
      rcases (fc1 (admissible_bd hl hg) hp).2 with h | h
      · rw [hty] at h; exact Or.inl ⟨hg, h⟩
      · rw [hty] at h; exact Or.inr ⟨hg, h⟩
    · rintro (⟨hg, h⟩ | ⟨hg, h⟩)
      · exact ⟨⟨hg, h ▸ hc3⟩, h ▸ htyp⟩
      · refine ⟨⟨hg, h ▸ c3On_kap hc3⟩, ?_⟩
        rw [h, kap, typ_act, htyp]
  have hdisj : Disjoint (P.colourings.filter fun g ↦ P.bd g = rep p y)
      (P.colourings.filter fun g ↦ P.bd g = kap (rep p y)) := by
    refine Finset.disjoint_left.mpr fun g hg hg' ↦ hne ?_
    simp only [Finset.mem_filter] at hg hg'
    exact hg.2.symm.trans hg'.2
  unfold nW
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have h1 : (P.colourings.filter fun g ↦ P.bd g = rep p y).card = P.count y := by
    have := N_eq_count (P := P) (admissible_rep hy)
    rw [htyp] at this
    rw [← this]
    rfl
  have h2 : (P.colourings.filter fun g ↦ P.bd g = kap (rep p y)).card = P.count y := by
    have := N_eq_count (P := P) (admissible_rep hy)
    rw [htyp] at this
    rw [← this, ← N_act 1 (rep p y)]
    rfl
  rw [h1, h2]
  ring

/-- The switch along the Kempe chain at the first free end outside `pr p`. -/
noncomputable def phi (P : Pole H 6) (p : Fin 15) (g : E → Color) : E → Color :=
  P.switch g c₃ {fo p, P.pairing g c₃ (fo p)}

theorem phi_closed {g : E → Color} (hg : P.IsColouring g) (p : Fin 15) :
    ∀ s ∈ ({fo p, P.pairing g c₃ (fo p)} : Finset (Fin 6)),
      P.pairing g c₃ s ∈ ({fo p, P.pairing g c₃ (fo p)} : Finset (Fin 6)) := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl
  · right; rfl
  · left; exact Pole.pairing_involutive hg c₃_ne_zero _

theorem phi_isColouring {g : E → Color} (hg : P.IsColouring g) (p : Fin 15) :
    P.IsColouring (P.phi p g) :=
  hg.switch c₃_ne_zero _

theorem phi_phi {g : E → Color} (hg : P.IsColouring g) (p : Fin 15) :
    P.phi p (P.phi p g) = g := by
  unfold phi
  rw [pairing_switch hg c₃_ne_zero, switch_switch hg c₃_ne_zero]

theorem bd_phi {g : E → Color} (hg : P.IsColouring g) (p : Fin 15) :
    P.bd (P.phi p g) = swapAt c₃ {fo p, P.pairing g c₃ (fo p)} (P.bd g) :=
  bd_switch hg c₃_ne_zero (phi_closed hg p)

theorem colour_flip : ∀ a b : Color, a ≠ 0 → a ≠ c₃ → b ≠ 0 → b ≠ c₃ → (a + c₃ = b ↔ a ≠ b) := by
  decide

/-- The switch `phi` keeps colour `3` on `pr p` and changes the colour type. -/
theorem phi_spec (hl : P.AllLive) {p : Fin 15} {g : E → Color} (hg : P.IsColouring g)
    (hp : C3On p (P.bd g)) :
    C3On p (P.bd (P.phi p g)) ∧ typ (P.bd (P.phi p g)) ≠ typ (P.bd g) := by
  rw [bd_phi hg p]
  refine ⟨c3On_swapAt hp, fun hty ↦ ?_⟩
  have hadm := admissible_bd hl hg
  have hadm' := admissible_bd hl (phi_isColouring hg p)
  rw [bd_phi hg p] at hadm'
  have hcomp := compat_pairing hg c₃_ne_zero
  have hmm : P.pairing g c₃ (P.pairing g c₃ (fo p)) = fo p := pairing_involutive hg c₃_ne_zero _
  generalize P.pairing g c₃ = m at hty hadm' hcomp hmm
  generalize P.bd g = x at hty hadm hadm' hcomp hp
  have ht0 : x (fo p) ≠ c₃ := fun h ↦ fo_not p ((hp _).mp h)
  have hmt : m (fo p) ≠ fo p := by
    intro h
    rcases (hcomp (fo p)).mp h with h' | h'
    · exact hadm.1 _ h'
    · exact ht0 h'
  have ht1 : ¬ onPair p (m (fo p)) := by
    intro h
    have h3 : x (m (fo p)) = c₃ := (hp _).mpr h
    have := (hcomp (m (fo p))).mpr (Or.inr h3)
    rw [hmm] at this
    exact hmt this.symm
  obtain ⟨w, hw, hw0, hw1⟩ := exists_third p (fo p) (m (fo p)) (fo_not p) ht1
  have hw3 : x w ≠ c₃ := fun h ↦ hw ((hp _).mp h)
  have key := eq_iff_of_typ_eq hadm' hadm hty (fo p) w
  have hsw0 : swapAt c₃ {fo p, m (fo p)} x (fo p) = x (fo p) + c₃ := by
    unfold swapAt
    rw [ite_eq_left ⟨by simp, hadm.1 _, ht0⟩]
  have hsww : swapAt c₃ {fo p, m (fo p)} x w = x w := by
    unfold swapAt
    rw [ite_eq_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_and]
    rintro (h | h)
    · exact absurd h hw0
    · exact absurd h hw1
  rw [hsw0, hsww] at key
  have hf := colour_flip _ _ (hadm.1 (fo p)) ht0 (hadm.1 w) hw3
  rw [hf] at key
  by_cases h : x (fo p) = x w
  · exact (key.mpr h) h
  · exact h (key.mp h)

theorem phi_mem_W (hl : P.AllLive) {p : Fin 15} {g : E → Color} (hg : g ∈ P.W p) :
    P.phi p g ∈ P.W p := by
  simp only [W, Finset.mem_filter, mem_colourings] at hg ⊢
  exact ⟨phi_isColouring hg.1 p, (phi_spec hl hg.1 hg.2).1⟩

/-- **Lemma rect-sq (ii), first part.** If `L_e ∩ X = {y}` and `Col(P) ⊆ X`, then `y` has
count `0`. -/
theorem rule_one (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (p : Fin 15) (y : Fin 31)
    (h : Le p ∩ X = {y}) : P.count y = 0 := by
  classical
  have hy : y ∈ Le p := (Finset.mem_inter.mp (h ▸ Finset.mem_singleton_self y)).1
  have h0 : P.nW p y = 0 := by
    unfold nW
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun g hg ↦ ?_)
    simp only [Finset.mem_filter] at hg
    have hgW := hg.1
    have hgc : P.IsColouring g := by
      simp only [W, Finset.mem_filter, mem_colourings] at hgW; exact hgW.1
    have hgp : C3On p (P.bd g) := by
      simp only [W, Finset.mem_filter] at hgW; exact hgW.2
    obtain ⟨hc3', hne⟩ := phi_spec hl hgc hgp
    have hmem : typ (P.bd (P.phi p g)) ∈ Le p ∩ X :=
      Finset.mem_inter.mpr ⟨(fc1 (admissible_bd hl (phi_isColouring hgc p)) hc3').1,
        hX (typ_mem_Col (phi_isColouring hgc p))⟩
    rw [h, Finset.mem_singleton] at hmem
    exact hne (hmem.trans hg.2.symm)
  rw [nW_eq hl hy] at h0
  omega

/-- **Lemma rect-sq (ii), second part.** If `L_e ∩ X = {y, z}` and `Col(P) ⊆ X`, then `y`
and `z` have equal counts. -/
theorem rule_two (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (p : Fin 15)
    (y z : Fin 31) (h : Le p ∩ X = {y, z}) (hyz : y ≠ z) : P.count y = P.count z := by
  classical
  have hy : y ∈ Le p := (Finset.mem_inter.mp (h ▸ (by simp : y ∈ ({y, z} : Finset (Fin 31))))).1
  have hz : z ∈ Le p := (Finset.mem_inter.mp (h ▸ (by simp : z ∈ ({y, z} : Finset (Fin 31))))).1
  have hmove : ∀ a b : Fin 31, (a = y ∧ b = z) ∨ (a = z ∧ b = y) → ∀ g,
      g ∈ (P.W p).filter (fun g ↦ typ (P.bd g) = a) →
        P.phi p g ∈ (P.W p).filter (fun g ↦ typ (P.bd g) = b) := by
    intro a b hab g hg
    simp only [Finset.mem_filter] at hg ⊢
    have hgW := hg.1
    have hgc : P.IsColouring g := by
      simp only [W, Finset.mem_filter, mem_colourings] at hgW; exact hgW.1
    have hgp : C3On p (P.bd g) := by
      simp only [W, Finset.mem_filter] at hgW; exact hgW.2
    obtain ⟨hc3', hne⟩ := phi_spec hl hgc hgp
    refine ⟨phi_mem_W hl hgW, ?_⟩
    have hmem : typ (P.bd (P.phi p g)) ∈ Le p ∩ X :=
      Finset.mem_inter.mpr ⟨(fc1 (admissible_bd hl (phi_isColouring hgc p)) hc3').1,
        hX (typ_mem_Col (phi_isColouring hgc p))⟩
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [hg.2] at hne
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmem.resolve_left hne
    · exact hmem.resolve_right hne
  have hinv : ∀ a : Fin 31, ∀ g ∈ (P.W p).filter (fun g ↦ typ (P.bd g) = a),
      P.phi p (P.phi p g) = g := by
    intro a g hg
    simp only [Finset.mem_filter, W, mem_colourings] at hg
    exact phi_phi hg.1.1 p
  have hcard : P.nW p y = P.nW p z := by
    unfold nW
    exact Finset.card_nbij' (P.phi p) (P.phi p) (fun g hg ↦ hmove y z (Or.inl ⟨rfl, rfl⟩) g hg)
      (fun g hg ↦ hmove z y (Or.inr ⟨rfl, rfl⟩) g hg) (fun g hg ↦ hinv y g hg)
      (fun g hg ↦ hinv z g hg)
  rw [nW_eq hl hy, nW_eq hl hz] at hcard
  omega

/-! ## Lemma rect-sq (i) -/

open Classical in
/-- The number of colourings inducing `x_e` (`e = pr p`) whose Kempe pairing gives the
`4`-cycle `C`. -/
noncomputable def R (P : Pole H 6) (C : Finset (Fin 15)) (p : Fin 15) : ℕ :=
  (P.colourings.filter fun g ↦ P.bd g = xB p ∧ cycE (P.pairing g c₃) p = C).card

/-- A canonical edge of a `4`-cycle. -/
def crep (C : Finset (Fin 15)) : Fin 15 := ((List.finRange 15).find? (· ∈ C)).getD 0

/-- The integer `q_C`. -/
noncomputable def q (P : Pole H 6) (C : Finset (Fin 15)) : ℕ := P.R C (crep C)

/-- The Kempe pairing of a colouring inducing `x_e`: a fixed-point-free involution not
containing `e`, when `A ∉ X ⊇ Col(P)`. -/
theorem pairing_xB {X : ColourSet} (hX : P.Col ⊆ X) (hA : tA ∉ X)
    {p : Fin 15} {g : E → Color} (hg : P.IsColouring g) (hb : P.bd g = xB p) :
    P.pairing g c₃ ∈ invList ∧ (∀ i, P.pairing g c₃ i ≠ i) ∧
      P.pairing g c₃ (pr p).1 ≠ (pr p).2 := by
  have hinv := pairing_involutive hg c₃_ne_zero
  have hcomp := compat_pairing hg c₃_ne_zero
  have hfp : ∀ i, P.pairing g c₃ i ≠ i := by
    intro i h
    rcases (hcomp i).mp h with h' | h' <;> rw [hb] at h'
    · exact ((xB_spec p).2.1 i).1 h'
    · exact ((xB_spec p).2.1 i).2 h'
  refine ⟨mem_invList _ hinv, hfp, fun h ↦ hA ?_⟩
  have hcl : ∀ s ∈ ({(pr p).1, (pr p).2} : Finset (Fin 6)),
      P.pairing g c₃ s ∈ ({(pr p).1, (pr p).2} : Finset (Fin 6)) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · right; exact h
    · left; rw [← h]; exact hinv _
  have hbd := bd_switch hg c₃_ne_zero hcl
  rw [hb, swapAt_pair] at hbd
  have := typ_mem_Col (hg.switch c₃_ne_zero {(pr p).1, (pr p).2})
  rw [hbd, typ_typeWord] at this
  exact hX this

/-- The bijection behind `R C p = R C f`. -/
theorem R_maps (_hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (hA : tA ∉ X)
    {C : Finset (Fin 15)} {p f : Fin 15} (hf : f ∈ C) {g : E → Color} (hg : P.IsColouring g)
    (hb : P.bd g = xB p) (hc : cycE (P.pairing g c₃) p = C) :
    P.IsColouring (P.switch g c₃ (sd p f)) ∧ P.bd (P.switch g c₃ (sd p f)) = xB f ∧
      cycE (P.pairing (P.switch g c₃ (sd p f)) c₃) f = C := by
  obtain ⟨hm, hfp, hpe⟩ := pairing_xB hX hA hg hb
  obtain ⟨-, hall⟩ := cyc_spec _ hm hfp p hpe
  obtain ⟨hcl, hcyc, -⟩ := hall f (hc ▸ hf)
  refine ⟨hg.switch c₃_ne_zero _, ?_, ?_⟩
  · rw [bd_switch hg c₃_ne_zero hcl, hb, swapAt_sd]
  · rw [pairing_switch hg c₃_ne_zero, hcyc, hc]

theorem R_eq (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (hA : tA ∉ X)
    {C : Finset (Fin 15)} {p f : Fin 15} (hp : p ∈ C) (hf : f ∈ C) : P.R C p = P.R C f := by
  classical
  unfold R
  refine Finset.card_nbij' (fun g ↦ P.switch g c₃ (sd p f)) (fun g ↦ P.switch g c₃ (sd f p))
    ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_colourings] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := R_maps hl hX hA hf hg.1 hg.2.1 hg.2.2
    exact ⟨h1, h2, h3⟩
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_colourings] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := R_maps hl hX hA hp hg.1 hg.2.1 hg.2.2
    exact ⟨h1, h2, h3⟩
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_colourings] at hg
    simp only
    rw [sd_comm f p, switch_switch hg.1 c₃_ne_zero]
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_colourings] at hg
    simp only
    rw [sd_comm p f, switch_switch hg.1 c₃_ne_zero]

/-- The hypotheses of `count_tB`, a Boolean check for explicit data: `L` is a duplicate-free
list of `4`-cycles through `pr p`, each containing its canonical edge, and every `4`-cycle
through `pr p` all of whose pairs index types of `X` occurs in `L`. -/
def bsumB (X : ColourSet) (p : Fin 15) (L : List (Finset (Fin 15))) : Bool :=
  decide L.Nodup && (L.all fun C ↦ decide (p ∈ C) && decide (crep C ∈ C)) &&
    invList.all fun m ↦ !(fins.all fun i ↦ decide (m i ≠ i)) ||
      decide (m (pr p).1 = (pr p).2) ||
      !((List.finRange 15).all fun f ↦ !inCyc m p f || decide (tB f ∈ X)) ||
      decide (cycE m p ∈ L)

theorem bsumB_sound {X : ColourSet} {p : Fin 15} {L : List (Finset (Fin 15))}
    (h : bsumB X p L = true) :
    L.Nodup ∧ (∀ C ∈ L, p ∈ C ∧ crep C ∈ C) ∧
      ∀ m ∈ invList, (∀ i, m i ≠ i) → m (pr p).1 ≠ (pr p).2 → (∀ f ∈ cycE m p, tB f ∈ X) →
        cycE m p ∈ L := by
  simp only [bsumB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun m hm hfp hp hX ↦ ?_⟩
  rcases h3 m hm with ((h4 | h4) | h4) | h4
  · simp only [List.all_eq_false] at h4
    obtain ⟨i, _, hi⟩ := h4
    exact (hi (by simpa using hfp i)).elim
  · exact absurd h4 hp
  · simp only [List.all_eq_false] at h4
    obtain ⟨f, _, hf⟩ := h4
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hf
    exact absurd (hX f (mem_cycE.mpr (by simpa using hf.1))) hf.2
  · exact h4

/-- **Lemma rect-sq (i).** If `A ∉ X ⊇ Col(P)`, then `b_e = Σ_{C ∋ e} q_C`, the sum over the
`4`-cycles `C` of the bichromatic graph of `X` through `e`. -/
theorem count_tB (hl : P.AllLive) {X : ColourSet} (hX : P.Col ⊆ X) (hA : tA ∉ X)
    (p : Fin 15) (L : List (Finset (Fin 15))) (hL : bsumB X p L = true) :
    P.count (tB p) = (L.map P.q).sum := by
  classical
  obtain ⟨hnd, hmem, hcov⟩ := bsumB_sound hL
  have h1 : P.count (tB p) = P.N (xB p) := by
    rw [N_eq_count (admissible_xB p), (xB_spec p).1]
  have hmaps : ∀ g ∈ P.colourings.filter (fun g ↦ P.bd g = xB p),
      cycE (P.pairing g c₃) p ∈ L.toFinset := by
    intro g hg
    simp only [Finset.mem_filter, mem_colourings] at hg
    obtain ⟨hm, hfp, hpe⟩ := pairing_xB hX hA hg.1 hg.2
    refine List.mem_toFinset.mpr (hcov _ hm hfp hpe fun f hf ↦ ?_)
    obtain ⟨-, hall⟩ := cyc_spec _ hm hfp p hpe
    obtain ⟨hcl, -, -⟩ := hall f hf
    have hbd := bd_switch hg.1 c₃_ne_zero hcl
    rw [hg.2, swapAt_sd] at hbd
    have := typ_mem_Col (hg.1.switch c₃_ne_zero (sd p f))
    rw [hbd, (xB_spec f).1] at this
    exact hX this
  rw [h1, N, Finset.card_eq_sum_card_fiberwise (fun g hg ↦ hmaps g hg),
    ← List.sum_toFinset _ hnd]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hC' := hmem C (List.mem_toFinset.mp hC)
  rw [Finset.filter_filter, q, ← R_eq hl hX hA hC'.1 hC'.2]
  rfl

end Pole
end SixPoles
end GraphPuzzles
