module

public import GraphPuzzles.SixPoles.FiveSets
public import GraphPuzzles.SixPoles.HexSpec
public import GraphPuzzles.SixPoles.PermSets

@[expose] public section

/-!
# The colour types around an induced six-cycle

Lemmas hex-partition and elim-U0 of the paper, and the reordering step of Proposition
induced-core.

* `HexCol = (1; E(C₆); {3, 7, 8, 15})` is the colour set of the cycle `6`-pole `H₆`: an
  admissible colour vector is accepted by `H₆` (`capInd`, the partial-sum criterion of the
  paper's proof) exactly when its type lies in `HexCol` (`hex_partition`).
* The other `20` types split into `Kset = {T₁, T₁₃}` (the core words, `isK`),
  `Estar = π₀(E₁₃)` and `Uset`, the types of the six matchings with distances `(1,2,2)`.
* `elim_U0`: `Col(P) ⊆ Estar ∪ Uset` forces `Col(P) ⊆ Estar` (Lemma rect-sq (ii)).
* `not_isColouring_of_Estar`: no colourable pole has `Col(P) ⊆ Estar`; the pole read in the
  order `π₀⁻¹` would contradict the case `i = 13` of Theorem five-obstructions.

The partition statements are finite checks over the `729` words with nonzero entries.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

/-! ## The sets -/

/-- `Col(H₆) = (1; E(C₆); {3, 7, 8, 15})`; the cycle edges `12, 23, 34, 45, 56, 16` are the pair
indices `0, 5, 9, 12, 14, 4`, and `T_i` is `tT (i - 1)`. -/
def HexCol : ColourSet := triple true {0, 5, 9, 12, 14, 4} {2, 6, 7, 14}

/-- `𝒦 = {T₁, T₁₃}`, the types of the two matchings with distances `(1,1,1)`. -/
def Kset : ColourSet := triple false ∅ {0, 12}

/-- `𝒰 = {T₂, T₄, T₆, T₁₀, T₁₂, T₁₄}`, the types of the matchings with distances `(1,2,2)`. -/
def Uset : ColourSet := triple false ∅ {1, 3, 5, 9, 11, 13}

/-- `𝓔* = π₀(𝓔₁₃)`. -/
def Estar : ColourSet := permSet piMap (Eset 13)

/-- `𝓔* = (0; \overline{C₆}; {5, 9, 11})`. -/
theorem estar_eq : Estar = triple false {1, 2, 3, 6, 7, 8, 10, 11, 13} {4, 8, 10} := by
  decide +kernel

/-- The four sets partition `Ω`. -/
theorem partition :
    Disjoint HexCol Kset ∧ Disjoint HexCol Estar ∧ Disjoint HexCol Uset ∧
      Disjoint Kset Estar ∧ Disjoint Kset Uset ∧ Disjoint Estar Uset ∧
      HexCol ∪ Kset ∪ Estar ∪ Uset = Finset.univ := by
  decide +kernel

theorem mem_estar_or_uset {y : Fin 31} (h1 : y ∉ HexCol) (h2 : y ∉ Kset) : y ∈ Estar ∪ Uset := by
  have h := partition.2.2.2.2.2.2
  have hy : y ∈ HexCol ∪ Kset ∪ Estar ∪ Uset := h ▸ Finset.mem_univ y
  simp only [Finset.mem_union] at hy ⊢
  tauto

/-! ## Lemma hex-partition -/

/-- The word check of Lemma hex-partition. -/
def hexB (x : Word 6) : Bool :=
  !decide (ssum x = 0) ||
    (capInd x == decide (typ x ∈ HexCol)) && (isK x == decide (typ x ∈ Kset))

theorem hexB_all : (cols.all fun a ↦ cols.all fun b ↦ cols.all fun c ↦ cols.all fun d ↦
    cols.all fun e ↦ cols.all fun f ↦ hexB (w6 a b c d e f)) = true := by
  decide +kernel

/-- **Lemma hex-partition.** An admissible colour vector is induced by a colouring of the cycle
`6`-pole `H₆` (`capInd`) exactly when its type lies in `HexCol`, and it is a core word `aabbcc`
(in either phase) exactly when its type lies in `Kset`. -/
theorem hex_partition {x : Word 6} (hx : Admissible x) :
    (capInd x = true ↔ typ x ∈ HexCol) ∧ (isK x = true ↔ typ x ∈ Kset) := by
  have h := forall_words hexB_all hx.1
  have hs : ssum x = 0 := by rw [ssum_eq]; exact hx.2
  simp only [hexB, hs, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [h1]; exact decide_eq_true_iff
  · rw [h2]; exact decide_eq_true_iff

namespace Pole

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {H : LoopMultigraph V E} (P : Pole H 6)

theorem not_mem_Col_of_count (hl : P.AllLive) {y : Fin 31} (h : P.count y = 0) : y ∉ P.Col := by
  intro hy
  obtain ⟨g, hg, rfl⟩ := P.mem_Col.mp hy
  have := P.N_bd_pos hg
  rw [P.N_eq_count (P.admissible_bd hl hg), h] at this
  exact lt_irrefl 0 this

/-! ## Lemma elim-U0 -/

/-- For every type `T_M ∈ 𝒰` some pair `e` has `L_e ∩ (𝓔* ∪ 𝒰) = {T_M}` (the edge of `C₆`
in `M`). -/
def elimB : Bool :=
  (List.finRange 31).all fun y ↦ !decide (y ∈ Uset) ||
    (List.finRange 15).any fun p ↦ decide (Le p ∩ (Estar ∪ Uset) = {y})

theorem elimB_eq : elimB = true := by decide +kernel

/-- **Lemma elim-U0.** If `Col(P) ⊆ 𝓔* ∪ 𝒰`, then `Col(P) ⊆ 𝓔*`. -/
theorem elim_U0 (hl : P.AllLive) (h : P.Col ⊆ Estar ∪ Uset) : P.Col ⊆ Estar := by
  intro y hy
  rcases Finset.mem_union.mp (h hy) with hE | hU
  · exact hE
  · exfalso
    have hc := elimB_eq
    simp only [elimB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, true_and,
      decide_eq_true_eq] at hc
    rcases hc y with h1 | ⟨p, hp⟩
    · exact h1 hU
    · exact P.not_mem_Col_of_count hl (P.rule_one hl h p y hp) hy

/-- The permutation `π₀⁻¹` of the free ends. -/
def piInvPerm : Equiv.Perm (Fin 6) where
  toFun := ![0, 1, 5, 2, 4, 3]
  invFun := piMap
  left_inv := by decide
  right_inv := by decide

theorem permSet_piInv_estar : permSet piInvPerm Estar = Eset 13 := by decide +kernel

/-- No colourable ordered cubic `6`-pole has its colour set in `𝓔* = π₀(𝓔₁₃)`: the reordered
pole `P^{π₀⁻¹}` would be colourable with colour set in `𝓔₁₃`, contrary to Theorem
five-obstructions. -/
theorem not_isColouring_of_Estar (hl : P.AllLive) (h : P.Col ⊆ Estar) (g : E → Color) :
    ¬ P.IsColouring g := by
  have hsub : (P.reorderBy piInvPerm).Col ⊆ Eset 13 := by
    rw [P.Col_reorderBy hl, ← permSet_piInv_estar]
    exact Finset.image_subset_image h
  exact (P.reorderBy piInvPerm).five_obstructions (P.allLive_reorderBy hl piInvPerm)
    (Or.inl rfl) hsub g

end Pole
end SixPoles
end GraphPuzzles
