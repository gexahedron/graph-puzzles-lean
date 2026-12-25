module

public import GraphPuzzles.SixPoles.KMNProblems

@[expose] public section

/-!
# Lemma six-minimal

Each of the six colour sets `𝓔₉, 𝓔₁₀, 𝓔₁₂, 𝓔₂₃, 𝓔₂₂, 𝓔₂₁` is Kempe-closed and contains no
proper Kempe-closed subset.

The proof follows the paper.  For a Kempe-closed `𝒴 ⊆ 𝓔ᵢ`, Lemma prop-rules gives implications
`y ∈ 𝒴 → z ∈ 𝒴` (`Rule.sound`):

* `Rule.one p y z`: condition (i), when `L_e ∩ 𝓔ᵢ = {y, z}` (the tree edges of the paper);
* `Rule.sq p f`: condition (iii), when `A` cannot be used for `B_e` and every `4`-cycle through
  `e` inside the bichromatic graph passes through `f` (the blocks `U`, `V` of `4`-cycles);
* `Rule.toA p`: condition (iii), when no `4`-cycle through `e` lies in the bichromatic graph;
* `Rule.fromA f`: condition (ii), when every perfect matching of the bichromatic graph
  contains `f` (the block `U = {A, B₁₆, B₂₅, B₃₄}`).

`rules9`, …, `rules21` list the block implications and both directions of the spanning-tree
edges of the paper's table; kernel checks confirm each implication (`Rule.ok`) and that the
implications reach all of `𝓔ᵢ` from every element (`Rule.reachB`, on characteristic vectors).
-/

namespace GraphPuzzles
namespace SixPoles

/-- An implication between two types of a Kempe-closed subset of `X`. -/
inductive Rule
  | one (p : Fin 15) (y z : Fin 31)
  | sq (p f : Fin 15)
  | toA (p : Fin 15)
  | fromA (f : Fin 15)

namespace Rule

/-- The premise. -/
def src : Rule → Fin 31
  | one _ y _ => y
  | sq p _ => tB p
  | toA p => tB p
  | fromA _ => tA

/-- The conclusion. -/
def dst : Rule → Fin 31
  | one _ _ z => z
  | sq _ f => tB f
  | toA _ => tA
  | fromA f => tB f

/-- All pairs of the matching `q` give types of `X`. -/
def matchInB (X : ColourSet) (q : Fin 15) : Bool :=
  (List.finRange 15).all fun f ↦ !pairIn f q || decide (tB f ∈ X)

/-- All pairs of the `4`-cycle `(pr p).1 (pr p).2 a b` give types of `X`. -/
def sqInB (X : ColourSet) (p : Fin 15) (a b : Fin 6) : Bool :=
  decide (Distinct4 (pr p).1 (pr p).2 a b) &&
    decide (∀ f ∈ square (pr p).1 (pr p).2 a b, tB f ∈ X)

/-- The validity check of a rule for `X`. -/
def ok (X : ColourSet) : Rule → Bool
  | one p y z => decide (Le p ∩ X = {y, z})
  | sq p f =>
    (decide (tA ∉ X) || (List.finRange 15).all fun q ↦ !pairIn p q || !matchInB X q) &&
    (fins.all fun a ↦ fins.all fun b ↦ !sqInB X p a b ||
      decide (f ∈ square (pr p).1 (pr p).2 a b))
  | toA p => fins.all fun a ↦ fins.all fun b ↦ !sqInB X p a b
  | fromA f => (List.finRange 15).all fun q ↦ !matchInB X q || pairIn f q

theorem matchInB_of {X Y : ColourSet} (hYX : Y ⊆ X) {q : Fin 15}
    (h : ∀ f, pairIn f q = true → tB f ∈ Y) : matchInB X q = true := by
  simp only [matchInB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  intro f
  by_cases hf : pairIn f q = true
  · exact Or.inr (hYX (h f hf))
  · exact Or.inl (by simpa using hf)

theorem sqInB_of {X Y : ColourSet} (hYX : Y ⊆ X) {p : Fin 15} {a b : Fin 6}
    (hd : Distinct4 (pr p).1 (pr p).2 a b) (h : ∀ f ∈ square (pr p).1 (pr p).2 a b, tB f ∈ Y) :
    sqInB X p a b = true := by
  simp only [sqInB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hd, fun f hf ↦ hYX (h f hf)⟩

/-- **Soundness of the rules**: for a Kempe-closed `Y ⊆ X`, a valid rule transports membership. -/
theorem sound {X Y : ColourSet} (hY : KempeClosed Y) (hYX : Y ⊆ X) (r : Rule)
    (hr : r.ok X = true) (h : r.src ∈ Y) : r.dst ∈ Y := by
  cases r with
  | one p y z =>
    simp only [ok, decide_eq_true_eq] at hr
    simp only [src, dst] at h ⊢
    by_contra hz
    have hsub : Le p ∩ Y ⊆ {y} := by
      intro t ht
      have : t ∈ Le p ∩ X := Finset.inter_subset_inter_left hYX ht
      rw [hr, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd (Finset.mem_inter.mp ht).2 hz
    have hy : y ∈ Le p := by
      have : y ∈ Le p ∩ X := by rw [hr]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_inter.mp this).1
    have heq : Le p ∩ Y = {y} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hy, h⟩))
    exact hY.pr1 p (by rw [heq, Finset.card_singleton])
  | sq p f =>
    simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.not_eq_true'] at hr
    simp only [src, dst] at h ⊢
    obtain ⟨hA, hsq⟩ := hr
    rcases hY.pr3 p h with ⟨hAY, q, hpq, hq⟩ | ⟨a, b, hd, hab⟩
    · exfalso
      rcases hA with hA | hA
      · exact hA (hYX hAY)
      · rcases hA q with h1 | h1
        · rw [hpq] at h1; exact Bool.noConfusion h1
        · rw [matchInB_of hYX hq] at h1; exact Bool.noConfusion h1
    · rcases hsq a (mem_fins a) b (mem_fins b) with h1 | h1
      · rw [sqInB_of hYX hd hab] at h1; exact Bool.noConfusion h1
      · exact hab f h1
  | toA p =>
    simp only [ok, List.all_eq_true, Bool.not_eq_true'] at hr
    simp only [src, dst] at h ⊢
    rcases hY.pr3 p h with ⟨hAY, -⟩ | ⟨a, b, hd, hab⟩
    · exact hAY
    · have := hr a (mem_fins a) b (mem_fins b)
      rw [sqInB_of hYX hd hab] at this
      exact Bool.noConfusion this
  | fromA f =>
    simp only [ok, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true'] at hr
    simp only [src, dst] at h ⊢
    obtain ⟨q, hq⟩ := hY.pr2 h
    rcases hr q with h1 | h1
    · rw [matchInB_of hYX hq] at h1; exact Bool.noConfusion h1
    · exact hq f h1

/-- One round of applying the rules to the set with characteristic vector `m`; the bits are
added to `acc`. -/
def addM (m : ℕ) : List Rule → ℕ → ℕ
  | [], acc => acc
  | r :: rs, acc => addM m rs (if m.testBit r.src then acc ||| 2 ^ (r.dst : ℕ) else acc)

/-- One round of applying the rules. -/
def stepM (rules : List Rule) (m : ℕ) : ℕ := addM m rules m

/-- All types whose bit is set in `m` lie in `Y`. -/
def InM (Y : ColourSet) (m : ℕ) : Prop := ∀ t : Fin 31, m.testBit t = true → t ∈ Y

theorem addM_sound {X Y : ColourSet} (hY : KempeClosed Y) (hYX : Y ⊆ X) {m : ℕ}
    (hm : InM Y m) : ∀ (rs : List Rule), (∀ r ∈ rs, r.ok X = true) → ∀ acc, InM Y acc →
      InM Y (addM m rs acc)
  | [], _, _, hacc => hacc
  | r :: rs, hr, acc, hacc => by
    refine addM_sound hY hYX hm rs (fun r' hr' ↦ hr r' (List.mem_cons_of_mem _ hr')) _ ?_
    split_ifs with hs
    · intro t ht
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at ht
      rcases ht with ht | ht
      · exact hacc t ht
      · have : t = r.dst := Fin.ext (by simp at ht; exact ht.symm)
        rw [this]
        exact sound hY hYX r (hr r List.mem_cons_self) (hm _ hs)
    · exact hacc

theorem iterate_sound {X Y : ColourSet} (hY : KempeClosed Y) (hYX : Y ⊆ X) {rules : List Rule}
    (hr : ∀ r ∈ rules, r.ok X = true) (n : ℕ) {m : ℕ} (hm : InM Y m) :
    InM Y ((stepM rules)^[n] m) := by
  induction n generalizing m with
  | zero => exact hm
  | succ n ih => exact ih (addM_sound hY hYX hm rules hr m hm)

/-- The reachability check: from each element of the set with characteristic vector `m`, the
rules reach every element of it within `17` rounds. -/
def reachB (m : ℕ) (rules : List Rule) : Bool :=
  (List.finRange 31).all fun y ↦ !m.testBit y || decide (m &&& (stepM rules)^[17] (2 ^ (y : ℕ)) = m)

theorem mem_ofMask {m : ℕ} {t : Fin 31} : t ∈ ofMask m ↔ m.testBit t = true := by
  simp [ofMask]

/-- A set passing the checks has no Kempe-closed subset other than itself. -/
theorem eq_of_checks {m : ℕ} {rules : List Rule} (hok : ∀ r ∈ rules, r.ok (ofMask m) = true)
    (hreach : reachB m rules = true) {Y : ColourSet} (hY : KempeClosed Y) (hYX : Y ⊆ ofMask m) :
    Y = ofMask m := by
  obtain ⟨y, hy⟩ := hY.1
  refine Finset.Subset.antisymm hYX fun t ht ↦ ?_
  simp only [reachB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hreach
  have hmy : m.testBit y = true := mem_ofMask.mp (hYX hy)
  rcases hreach y with h1 | h1
  · rw [hmy] at h1; exact Bool.noConfusion h1
  · have hinit : InM Y (2 ^ (y : ℕ)) := by
      intro t ht
      rw [Nat.testBit_two_pow] at ht
      have : y = t := Fin.ext (by simpa using ht)
      exact this ▸ hy
    apply iterate_sound hY hYX hok 17 hinit t
    have hmt : m.testBit t = true := mem_ofMask.mp ht
    have := congrArg (fun n ↦ n.testBit t) h1
    simp only [Nat.testBit_and, hmt, Bool.true_and] at this
    exact this

end Rule

/-- The implications used for `𝓔_{9}`: the blocks `U`, `V` and the spanning tree of the
paper (both directions of every tree edge). -/
def rules9 : List Rule := [
  .sq 3 4, .sq 3 7, .sq 3 8, .sq 4 3, .sq 4 7, .sq 4 8, .sq 7 3, .sq 7 4, .sq 7 8, .sq 8 3,
  .sq 8 4, .sq 8 7, .sq 9 11, .sq 9 12, .sq 9 14, .sq 11 9, .sq 11 12, .sq 11 14, .sq 12 9,
  .sq 12 11, .sq 12 14, .sq 14 9, .sq 14 11, .sq 14 12, .one 0 13 12, .one 0 12 13,
  .one 11 12 18, .one 11 18 12, .one 14 8 15, .one 14 15 8, .one 8 6 21, .one 8 21 6,
  .one 3 5 26, .one 3 26 5, .one 4 0 25, .one 4 25 0, .one 9 0 20, .one 9 20 0]

/-- The implications used for `𝓔_{10}`: the blocks `U`, `V` and the spanning tree of the
paper (both directions of every tree edge). -/
def rules10 : List Rule := [
  .sq 3 4, .sq 3 7, .sq 3 8, .sq 4 3, .sq 4 7, .sq 4 8, .sq 7 3, .sq 7 4, .sq 7 8, .sq 8 3,
  .sq 8 4, .sq 8 7, .sq 9 11, .sq 9 12, .sq 9 14, .sq 11 9, .sq 11 12, .sq 11 14, .sq 12 9,
  .sq 12 11, .sq 12 14, .sq 14 9, .sq 14 11, .sq 14 12, .one 0 13 12, .one 0 12 13,
  .one 12 12 17, .one 12 17 12, .one 14 8 15, .one 14 15 8, .one 7 7 22, .one 7 22 7, .one 5 5 8,
  .one 5 8 5, .one 6 4 1, .one 6 1 4, .one 8 3 21, .one 8 21 3, .one 9 3 20, .one 9 20 3,
  .one 4 1 25, .one 4 25 1]

/-- The implications used for `𝓔_{12}`: the blocks `U`, `V` and the spanning tree of the
paper (both directions of every tree edge). -/
def rules12 : List Rule := [
  .sq 3 4, .sq 3 7, .sq 3 8, .sq 4 3, .sq 4 7, .sq 4 8, .sq 7 3, .sq 7 4, .sq 7 8, .sq 8 3,
  .sq 8 4, .sq 8 7, .sq 9 11, .sq 9 12, .sq 9 14, .sq 11 9, .sq 11 12, .sq 11 14, .sq 12 9,
  .sq 12 11, .sq 12 14, .sq 14 9, .sq 14 11, .sq 14 12, .one 9 14 20, .one 9 20 14, .one 0 13 14,
  .one 0 14 13, .one 1 11 9, .one 1 9 11, .one 8 9 21, .one 8 21 9, .one 12 9 17, .one 12 17 9,
  .one 2 8 7, .one 2 7 8, .one 7 7 22, .one 7 22 7, .one 3 5 26, .one 3 26 5, .one 4 1 25,
  .one 4 25 1]

/-- The implications used for `𝓔_{23}`: the blocks `U`, `V` and the spanning tree of the
paper (both directions of every tree edge). -/
def rules23 : List Rule := [
  .toA 4, .toA 7, .toA 9, .fromA 4, .fromA 7, .fromA 9, .sq 10 11, .sq 10 12, .sq 10 13,
  .sq 11 10, .sq 11 12, .sq 11 13, .sq 12 10, .sq 12 11, .sq 12 13, .sq 13 10, .sq 13 11,
  .sq 13 12, .one 9 14 20, .one 9 20 14, .one 0 12 14, .one 0 14 12, .one 14 11 14,
  .one 14 14 11, .one 8 9 6, .one 8 6 9, .one 7 7 22, .one 7 22 7, .one 2 7 6, .one 2 6 7,
  .one 10 6 19, .one 10 19 6, .one 13 5 16, .one 13 16 5, .one 3 4 5, .one 3 5 4, .one 4 2 25,
  .one 4 25 2]

/-- The implications used for `𝓔_{22}`: the blocks `U`, `V` and the spanning tree of the
paper (both directions of every tree edge). -/
def rules22 : List Rule := [
  .toA 4, .toA 7, .toA 9, .fromA 4, .fromA 7, .fromA 9, .sq 10 11, .sq 10 12, .sq 10 13,
  .sq 11 10, .sq 11 12, .sq 11 13, .sq 12 10, .sq 12 11, .sq 12 13, .sq 13 10, .sq 13 11,
  .sq 13 12, .one 9 14 20, .one 9 20 14, .one 12 12 17, .one 12 17 12, .one 14 8 14,
  .one 14 14 8, .one 7 7 22, .one 7 22 7, .one 13 5 16, .one 13 16 5, .one 6 4 1, .one 6 1 4,
  .one 4 1 25, .one 4 25 1, .one 10 1 19, .one 10 19 1]

/-- The implications used for `𝓔_{21}`: the blocks `U`, `V` and the spanning tree of the
paper (both directions of every tree edge). -/
def rules21 : List Rule := [
  .toA 4, .toA 7, .toA 9, .fromA 4, .fromA 7, .fromA 9, .sq 10 11, .sq 10 12, .sq 10 13,
  .sq 11 10, .sq 11 12, .sq 11 13, .sq 12 10, .sq 12 11, .sq 12 13, .sq 13 10, .sq 13 11,
  .sq 13 12, .one 1 11 9, .one 1 9 11, .one 12 9 17, .one 12 17 9, .one 2 8 7, .one 2 7 8,
  .one 7 7 22, .one 7 22 7, .one 11 7 18, .one 11 18 7, .one 13 5 16, .one 13 16 5, .one 9 3 20,
  .one 9 20 3, .one 4 1 25, .one 4 25 1]

/-! ## The six sets -/

/-- The six sets of part (iv) of Theorem catalogue-reduction. -/
def SixIdx (i : ℕ) : Prop := i = 9 ∨ i = 10 ∨ i = 12 ∨ i = 23 ∨ i = 22 ∨ i = 21

/-- The rule list for each of the six sets. -/
def sixRules : ℕ → List Rule
  | 9 => rules9 | 10 => rules10 | 12 => rules12 | 23 => rules23 | 22 => rules22
  | 21 => rules21 | _ => []

theorem ok_9 : ∀ r ∈ rules9, r.ok (Eset 9) = true := by decide +kernel
theorem reach_9 : Rule.reachB (eMask 9) rules9 = true := by decide +kernel

theorem ok_10 : ∀ r ∈ rules10, r.ok (Eset 10) = true := by decide +kernel
theorem reach_10 : Rule.reachB (eMask 10) rules10 = true := by decide +kernel

theorem ok_12 : ∀ r ∈ rules12, r.ok (Eset 12) = true := by decide +kernel
theorem reach_12 : Rule.reachB (eMask 12) rules12 = true := by decide +kernel

theorem ok_23 : ∀ r ∈ rules23, r.ok (Eset 23) = true := by decide +kernel
theorem reach_23 : Rule.reachB (eMask 23) rules23 = true := by decide +kernel

theorem ok_22 : ∀ r ∈ rules22, r.ok (Eset 22) = true := by decide +kernel
theorem reach_22 : Rule.reachB (eMask 22) rules22 = true := by decide +kernel

theorem ok_21 : ∀ r ∈ rules21, r.ok (Eset 21) = true := by decide +kernel
theorem reach_21 : Rule.reachB (eMask 21) rules21 = true := by decide +kernel

theorem checks_six {i : ℕ} (hi : SixIdx i) :
    (∀ r ∈ sixRules i, r.ok (Eset i) = true) ∧ Rule.reachB (eMask i) (sixRules i) = true := by
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨ok_9, reach_9⟩, ⟨ok_10, reach_10⟩, ⟨ok_12, reach_12⟩, ⟨ok_23, reach_23⟩,
    ⟨ok_22, reach_22⟩, ⟨ok_21, reach_21⟩]

/-- A Boolean check of condition (ii) of Lemma prop-rules. -/
def pr2B (X : ColourSet) : Bool :=
  !decide (tA ∈ X) || (List.finRange 15).any fun q ↦ Rule.matchInB X q

theorem pr2_of_pr2B {X : ColourSet} (h : pr2B X = true) : PR2 X := by
  intro hA
  simp only [pr2B, hA, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_finRange, true_and] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨q, fun f hf ↦ ?_⟩
  simp only [Rule.matchInB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hq
  rcases hq f with h1 | h1
  · rw [hf] at h1; exact Bool.noConfusion h1
  · exact h1

theorem pr1_six : PR1 (Eset 9) ∧ PR1 (Eset 10) ∧ PR1 (Eset 12) ∧ PR1 (Eset 23) ∧
    PR1 (Eset 22) ∧ PR1 (Eset 21) := by
  unfold PR1; decide +kernel

theorem rules_six : ∀ i ∈ [9, 10, 12, 23, 22, 21], (Eset i).Nonempty ∧ pr2B (Eset i) = true ∧
    pr3B (Eset i) = true := by
  decide +kernel

/-- **Lemma six-minimal.** Each of the six sets is Kempe-closed and contains no proper
Kempe-closed subset. -/
theorem six_minimal {i : ℕ} (hi : SixIdx i) :
    KempeClosed (Eset i) ∧ ∀ Y : ColourSet, Y ⊆ Eset i → KempeClosed Y → Y = Eset i := by
  refine ⟨?_, fun Y hY hK ↦ Rule.eq_of_checks (checks_six hi).1 (checks_six hi).2 hK hY⟩
  have hmem : i ∈ [9, 10, 12, 23, 22, 21] := by
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hne, h2, h3⟩ := rules_six i hmem
  have h1 : PR1 (Eset i) := by
    obtain ⟨p9, p10, p12, p23, p22, p21⟩ := pr1_six
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact kempeClosed_of_rules hne h1 (pr2_of_pr2B h2) (pr3_of_pr3B h3)

end SixPoles
end GraphPuzzles
