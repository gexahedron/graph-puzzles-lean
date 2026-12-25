module

public import GraphPuzzles.SixPoles.Catalogue

@[expose] public section

/-!
# Remark scope: what Theorem catalogue-reduction says about colour-open `6`-poles

The mathematical claims of the remark after Proposition exact-partners.

* `e25_minimal`: `𝓔₂₅` has no proper Kempe-closed subset (the computation after KMN13,
  Theorem 2).  The rule machinery of Lemma six-minimal reaches all of `𝓔₂₅` from every type other
  than `A`; from `A` a Kempe-closed subset contains the bichromatic types of a perfect matching.
* `scope_e15`: if `Col(P) ⊆ ψ(Ω \ 𝓔₁₅)` for a colourable `P`, then `Ω \ 𝓔₁₅ = τ⁻¹(𝓔₂₅)`,
  `Col(P) = ψ(Ω \ 𝓔₁₅)`, and no colourable `6`-pole is colour-disjoint from `P`.
* `scope_six`: if `Col(P) ⊆ ψ(Ω \ 𝓑)` for `𝓑` one of the six sets of Proposition exact-partners,
  then `Col(P) = ψ(Ω \ 𝓑)` and every colourable `Q` colour-disjoint from `P` has
  `Col(Q) = ψ(𝓑)`.
* `scope_undetermined`: for `𝓑 = 𝓐₁, 𝓐₃, 𝓐₄, 𝓐₅, 𝓐₉, 𝓔₄`, the set `Ω \ 𝓑` contains an image of
  the colour set of `A₁₄, A₁₃, A₁₂, A₁₀, A₁₁, A₁⁺` of KMN13, Table 3 (given by its characteristic
  vector `t3Mask`), which is an image of no member of `𝓕`, and an image of the realisable set
  `𝓐₂, 𝓐₁, 𝓐₁, 𝓐₁, 𝓐₃, 𝓐₁`; the two are not images of each other.  Images are told apart by
  the invariant `sig` (the type `A`, the number of types, and the numbers of edges and of
  triangles of the bichromatic graph), preserved by every permutation of the free ends
  (`sig_permSet`).
* `a2plus_closed`: the colour set of `A₂⁺` properly contains an image of `𝓔₉`, its complement is
  properly contained in an image `ζ` of `𝓔₂₃`, `ζ` has no proper Kempe-closed subset, and hence no
  Kempe-closed colour set is disjoint from `Col(A₂⁺)`.

The characteristic vectors of the poles `A₁₀, …, A₁₄, A₁⁺, A₂⁺` are data of KMN13, Table 3; their
realisability is quoted from KMN13 and is not used in any proof here.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

/-! ## A variant of the reachability check -/

namespace Rule

/-- Reachability from every type of the set other than `A`. -/
def reachNA (m : ℕ) (rules : List Rule) : Bool :=
  (List.finRange 31).all fun y ↦ decide (y = tA) || !m.testBit y ||
    decide (m &&& (stepM rules)^[17] (2 ^ (y : ℕ)) = m)

theorem exists_pairIn : ∀ q : Fin 15, ∃ f : Fin 15, pairIn f q = true := by decide

theorem tB_ne_tA : ∀ f : Fin 15, tB f ≠ tA := by decide

/-- A set passing the checks, from every type other than `A`, has no Kempe-closed subset other
than itself. -/
theorem eq_of_checksNA {m : ℕ} {rules : List Rule} (hok : ∀ r ∈ rules, r.ok (ofMask m) = true)
    (hreach : reachNA m rules = true) {Y : ColourSet} (hY : KempeClosed Y)
    (hYX : Y ⊆ ofMask m) : Y = ofMask m := by
  have hy : ∃ y ∈ Y, y ≠ tA := by
    obtain ⟨y, hy⟩ := hY.1
    by_cases h : y = tA
    · obtain ⟨q, hq⟩ := hY.pr2 (h ▸ hy)
      obtain ⟨f, hf⟩ := exists_pairIn q
      exact ⟨tB f, hq f hf, tB_ne_tA f⟩
    · exact ⟨y, hy, h⟩
  obtain ⟨y, hy, hyA⟩ := hy
  refine Finset.Subset.antisymm hYX fun t ht ↦ ?_
  simp only [reachNA, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hreach
  have hmy : m.testBit y = true := mem_ofMask.mp (hYX hy)
  rcases hreach y with (h1 | h1) | h1
  · exact absurd h1 hyA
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

/-! ## `𝓔₂₅` has no proper Kempe-closed subset -/

/-- The implications used for `𝓔₂₅`. -/
def rules25 : List Rule := [
  .one 2 7 8, .one 2 8 7, .one 3 5 26, .one 3 26 5, .one 4 0 25, .one 4 25 0, .one 5 5 8,
  .one 5 8 5, .one 6 11 23, .one 6 23 11, .one 7 0 7, .one 7 7 0, .one 8 9 21, .one 8 21 9,
  .one 9 0 20, .one 9 20 0, .one 10 13 19, .one 10 19 13, .one 11 7 12, .one 11 12 7,
  .one 12 9 12, .one 12 12 9, .one 13 5 13, .one 13 13 5, .one 14 8 11, .one 14 11 8, .toA 10]

theorem ok_25 : ∀ r ∈ rules25, r.ok (Eset 25) = true := by decide +kernel
theorem reach_25 : Rule.reachNA (eMask 25) rules25 = true := by decide +kernel

/-- **`𝓔₂₅` has no proper Kempe-closed subset** (the computation after KMN13, Theorem 2). -/
theorem e25_minimal {Y : ColourSet} (hY : Y ⊆ Eset 25) (hK : KempeClosed Y) : Y = Eset 25 :=
  Rule.eq_of_checksNA ok_25 reach_25 hK hY

/-! ## The cases `𝓑 = 𝓔₁₅` and `𝓑` one of the six sets -/

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {H : LoopMultigraph V E} {H' : LoopMultigraph V' E'}

theorem sdiff_sdiff_univ (S : ColourSet) : Finset.univ \ (Finset.univ \ S) = S := by
  ext t; simp

/-- `Ω \ 𝓔₁₅ = τ⁻¹(𝓔₂₅)`. -/
theorem compl_e15 : Finset.univ \ Eset 15 = permSet tau.symm (Eset 25) := by
  have h := congrArg (permSet tau.symm) e25_comp
  rw [permSet_symm_permSet, permSet_compl] at h
  rw [← h, sdiff_sdiff_univ]

/-- A colourable pole whose colour set lies in an image `κ(𝓩)` of a set `𝓩` without proper
Kempe-closed subsets has colour set `κ(𝓩)`. -/
theorem col_eq_of_minimal {Z : ColourSet}
    (hZ : ∀ Y : ColourSet, Y ⊆ Z → KempeClosed Y → Y = Z) {P : Pole H 6} (hl : P.AllLive)
    {g : E → Color} (hg : P.IsColouring g) (κ : Equiv.Perm (Fin 6)) (hsub : P.Col ⊆ permSet κ Z) :
    P.Col = permSet κ Z := by
  have h1 : (P.reorderBy κ.symm).Col ⊆ Z := by
    rw [P.Col_reorderBy hl, ← permSet_symm_permSet κ Z]
    exact permSet_mono _ hsub
  have h2 := hZ _ h1 ((P.reorderBy κ.symm).kempeClosed_Col (P.allLive_reorderBy hl κ.symm)
    ((P.isColouring_reorderBy κ.symm).mpr hg))
  rw [P.Col_reorderBy hl] at h2
  rw [← h2, permSet_permSet_symm]

/-- **Remark scope, `𝓑 = 𝓔₁₅`.** If `Col(P) ⊆ ψ(Ω \ 𝓔₁₅)` for a colourable `P`, then
`Col(P) = ψ(Ω \ 𝓔₁₅) = ψ(τ⁻¹(𝓔₂₅))` and no colourable `6`-pole is colour-disjoint from `P`. -/
theorem scope_e15 {P : Pole H 6} (hl : P.AllLive) {g : E → Color} (hg : P.IsColouring g)
    (ψ : Equiv.Perm (Fin 6)) (hsub : P.Col ⊆ permSet ψ (Finset.univ \ Eset 15)) :
    P.Col = permSet ψ (Finset.univ \ Eset 15) ∧
      P.Col = permSet (ψ.trans tau.symm) (Eset 25) ∧
      ∀ {Q : Pole H' 6}, Q.AllLive → ∀ {g' : E' → Color}, Q.IsColouring g' →
        ¬ ColourDisjoint P Q := by
  have heq : permSet ψ (Finset.univ \ Eset 15) = permSet (ψ.trans tau.symm) (Eset 25) := by
    rw [compl_e15, permSet_permSet]; rfl
  rw [heq] at hsub ⊢
  have hP := col_eq_of_minimal (fun Y hY hK ↦ e25_minimal hY hK) hl hg _ hsub
  refine ⟨hP, hP, fun {Q} hlQ {g'} hg' hd ↦ ?_⟩
  exact e25_not_disjoint hlQ hg' (ψ.trans tau.symm) (hP ▸ hd.symm)

/-- **Remark scope, the six sets.** If `Col(P) ⊆ ψ(Ω \ 𝓑)` for a colourable `P` and `𝓑` one of
`𝓔₉, 𝓔₁₀, 𝓔₁₂, 𝓔₂₁, 𝓔₂₂, 𝓔₂₃`, then `Col(P) = ψ(Ω \ 𝓑)`, and every colourable `Q`
colour-disjoint from `P` has `Col(Q) = ψ(𝓑)`. -/
theorem scope_six {i : ℕ} (hi : SixIdx i) {P : Pole H 6} (hl : P.AllLive) {g : E → Color}
    (hg : P.IsColouring g) (ψ : Equiv.Perm (Fin 6))
    (hsub : P.Col ⊆ permSet ψ (Finset.univ \ Eset i)) :
    P.Col = permSet ψ (Finset.univ \ Eset i) ∧
      ∀ {Q : Pole H' 6}, Q.AllLive → ∀ {g' : E' → Color}, Q.IsColouring g' →
        ColourDisjoint P Q → Q.Col = permSet ψ (Eset i) := by
  obtain ⟨κ, i', hi', hκ⟩ := compl_partner hi
  have heq : permSet ψ (Finset.univ \ Eset i) = permSet (ψ.trans κ) (Eset i') := by
    rw [hκ, permSet_permSet]; rfl
  have hP : P.Col = permSet ψ (Finset.univ \ Eset i) := by
    rw [heq] at hsub ⊢
    exact col_eq_of_minimal (fun Y hY hK ↦ (six_minimal hi').2 Y hY hK) hl hg _ hsub
  refine ⟨hP, fun {Q} hlQ {g'} hg' hd ↦ ?_⟩
  have hQ : Q.Col ⊆ permSet ψ (Eset i) := by
    have h1 : Q.Col ⊆ Finset.univ \ P.Col :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd.symm⟩
    rwa [hP, ← permSet_compl, sdiff_sdiff_univ] at h1
  exact col_eq_of_minimal (fun Y hY hK ↦ (six_minimal hi).2 Y hY hK) hlQ hg' ψ hQ

/-! ## An invariant of colour sets under permutations of the free ends -/

/-- The bichromatic word with colour `1` on the positions `a, b` and colour `2` elsewhere. -/
def bw (a b : Fin 6) : Word 6 := fun i ↦ if i = a ∨ i = b then c₁ else c₂

/-- The bichromatic type of the pair `{a, b}` (for `a ≠ b`), as a table. -/
def bt : Fin 6 → Fin 6 → Fin 31 :=
  ![![0, 29, 28, 27, 26, 25], ![29, 0, 24, 23, 22, 21], ![28, 24, 0, 20, 19, 18],
    ![27, 23, 20, 0, 17, 16], ![26, 22, 19, 17, 0, 15], ![25, 21, 18, 16, 15, 0]]

theorem bt_eq : ∀ a b : Fin 6, a ≠ b → typ (bw a b) = bt a b := by decide +kernel

theorem admissible_bw : ∀ a b : Fin 6, a ≠ b → Admissible (bw a b) := by
  intro a b h
  refine ⟨fun i ↦ ?_, ?_⟩
  · unfold bw; split_ifs <;> decide
  · revert a b; decide

theorem bw_comp (a b : Fin 6) (σ : Equiv.Perm (Fin 6)) :
    bw a b ∘ σ = bw (σ.symm a) (σ.symm b) := by
  funext i
  simp only [Function.comp, bw, ← Equiv.eq_symm_apply]

theorem permTyp_bt (σ : Equiv.Perm (Fin 6)) {a b : Fin 6} (h : a ≠ b) :
    permTyp σ (bt a b) = bt (σ.symm a) (σ.symm b) := by
  unfold permTyp
  rw [← bt_eq a b h, ← typ_comp (admissible_bw a b h), bw_comp,
    bt_eq _ _ (fun h' ↦ h (σ.symm.injective h'))]

theorem permTyp_tA (σ : Equiv.Perm (Fin 6)) : permTyp σ tA = tA := by
  unfold permTyp
  have : typeWord tA ∘ σ = typeWord tA := by funext i; simp [typeWord_tA]
  rw [this, typ_typeWord]

theorem permTyp_injective (σ : Equiv.Perm (Fin 6)) : Function.Injective (permTyp σ) :=
  Function.LeftInverse.injective (permTyp_symm σ)

theorem mem_permSet_iff (σ : Equiv.Perm (Fin 6)) (X : ColourSet) (t : Fin 31) :
    permTyp σ t ∈ permSet σ X ↔ t ∈ X := by
  change permTyp σ t ∈ X.image (permTyp σ) ↔ _
  exact (permTyp_injective σ).mem_finset_image

theorem bt_mem_permSet (σ : Equiv.Perm (Fin 6)) (X : ColourSet) {a b : Fin 6} (h : a ≠ b) :
    bt a b ∈ permSet σ X ↔ bt (σ a) (σ b) ∈ X := by
  have := mem_permSet_iff σ X (bt (σ a) (σ b))
  rwa [permTyp_bt σ (fun h' ↦ h (σ.injective h')), Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at this

theorem bt_mem_permSet' (σ : Equiv.Perm (Fin 6)) (X : ColourSet) {a b : Fin 6} (h : a ≠ b) :
    bt (σ.symm a) (σ.symm b) ∈ permSet σ X ↔ bt a b ∈ X := by
  rw [bt_mem_permSet σ X (fun h' ↦ h (σ.symm.injective h')), Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Ordered pairs of distinct positions whose bichromatic type lies in `X`. -/
def pairsOf (X : ColourSet) : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ bt p.1 p.2 ∈ X

/-- Ordered triples of distinct positions all of whose pairs have bichromatic types in `X`
(six times the number of triangles of the bichromatic graph). -/
def trisOf (X : ColourSet) : Finset (Fin 6 × Fin 6 × Fin 6) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
    bt p.1 p.2.1 ∈ X ∧ bt p.2.1 p.2.2 ∈ X ∧ bt p.1 p.2.2 ∈ X

/-- The invariant: whether `A` is in `X`, the number of types, twice the number of edges and six
times the number of triangles of the bichromatic graph. -/
def sig (X : ColourSet) : Bool × ℕ × ℕ × ℕ :=
  (decide (tA ∈ X), X.card, (pairsOf X).card, (trisOf X).card)

theorem card_filter_equiv {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α) (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun x ↦ p (e x)).card = (Finset.univ.filter p).card := by
  apply Finset.card_bij (fun x _ ↦ e x)
  · intro x hx; simpa using hx
  · intro x _ y _ h; exact e.injective h
  · intro y hy; exact ⟨e.symm y, by simpa using hy, by simp⟩

/-- **`sig` is invariant** under every permutation of the free ends. -/
theorem sig_permSet (σ : Equiv.Perm (Fin 6)) (X : ColourSet) : sig (permSet σ X) = sig X := by
  have hA : (tA ∈ permSet σ X) ↔ tA ∈ X := by
    have := mem_permSet_iff σ X tA
    rwa [permTyp_tA] at this
  have hcard : (permSet σ X).card = X.card :=
    Finset.card_image_of_injective _ (permTyp_injective σ)
  have hp : (pairsOf (permSet σ X)).card = (pairsOf X).card := by
    unfold pairsOf
    rw [← card_filter_equiv (σ.symm.prodCongr σ.symm)]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
      Prod.map_apply, ne_eq, σ.symm.injective.eq_iff]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, (bt_mem_permSet' σ X h).mp h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, (bt_mem_permSet' σ X h).mpr h'⟩
  have ht : (trisOf (permSet σ X)).card = (trisOf X).card := by
    unfold trisOf
    rw [← card_filter_equiv (σ.symm.prodCongr (σ.symm.prodCongr σ.symm))]
    congr 1
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
      Prod.map_apply, ne_eq, σ.symm.injective.eq_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, (bt_mem_permSet' σ X h1).mp h4, (bt_mem_permSet' σ X h2).mp h5,
        (bt_mem_permSet' σ X h3).mp h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨h1, h2, h3, (bt_mem_permSet' σ X h1).mpr h4, (bt_mem_permSet' σ X h2).mpr h5,
        (bt_mem_permSet' σ X h3).mpr h6⟩
  unfold sig
  rw [hcard, hp, ht]
  simp only [hA]

/-- Two colour sets with different invariants are not images of each other. -/
theorem not_image_of_sig {X Y : ColourSet} (h : sig X ≠ sig Y) (σ : Equiv.Perm (Fin 6)) :
    permSet σ X ≠ Y := by
  intro hXY; apply h; rw [← hXY, sig_permSet]

/-! ## The six undetermined cases -/

/-- The characteristic vectors of the colour sets of the `6`-poles `A₁₀, …, A₁₄, A₁⁺, A₂⁺` of
KMN13, Table 3 (indices `10, …, 14` and `101, 102` for `A₁⁺, A₂⁺`). -/
def t3Mask : ℕ → ℕ
  | 10 => 7846403 | 11 => 113014676 | 12 => 251396177 | 13 => 112987505 | 14 => 127384611
  | 101 => 258968226 | 102 => 117291537 | _ => 0

/-- The colour sets of KMN13, Table 3. -/
def T3set (j : ℕ) : ColourSet := ofMask (t3Mask j)

/-- The family `𝓕 = {𝓔₀, …, 𝓔₂₈, 𝓐₁, …, 𝓐₉}`. -/
def Fam : List ColourSet := (List.range 29).map Eset ++ (List.range' 1 9).map Aset

theorem sig_ne_of {Z X : ColourSet}
    (h : Z.card ≠ X.card ∨ (pairsOf Z).card ≠ (pairsOf X).card ∨
      (trisOf Z).card ≠ (trisOf X).card) : sig Z ≠ sig X := by
  intro he
  simp only [sig, Prod.mk.injEq] at he
  rcases h with h | h | h
  exacts [h he.2.1, h he.2.2.1, h he.2.2.2]

theorem cp_14 : (∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], (Eset i).card ≠ (T3set 14).card ∨
      (pairsOf (Eset i)).card ≠ (pairsOf (T3set 14)).card) ∧
    ∀ i ∈ List.range' 1 9, (Aset i).card ≠ (T3set 14).card ∨
      (pairsOf (Aset i)).card ≠ (pairsOf (T3set 14)).card := by
  decide +kernel
theorem tri_14_14 : (trisOf (Eset 14)).card ≠ (trisOf (T3set 14)).card := by decide +kernel
theorem tri_15_14 : (trisOf (Eset 15)).card ≠ (trisOf (T3set 14)).card := by decide +kernel
theorem tri_16_14 : (trisOf (Eset 16)).card ≠ (trisOf (T3set 14)).card := by decide +kernel
theorem cp_13 : (∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], (Eset i).card ≠ (T3set 13).card ∨
      (pairsOf (Eset i)).card ≠ (pairsOf (T3set 13)).card) ∧
    ∀ i ∈ List.range' 1 9, (Aset i).card ≠ (T3set 13).card ∨
      (pairsOf (Aset i)).card ≠ (pairsOf (T3set 13)).card := by
  decide +kernel
theorem cp_12 : (∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], (Eset i).card ≠ (T3set 12).card ∨
      (pairsOf (Eset i)).card ≠ (pairsOf (T3set 12)).card) ∧
    ∀ i ∈ List.range' 1 9, (Aset i).card ≠ (T3set 12).card ∨
      (pairsOf (Aset i)).card ≠ (pairsOf (T3set 12)).card := by
  decide +kernel
theorem tri_13_12 : (trisOf (Eset 13)).card ≠ (trisOf (T3set 12)).card := by decide +kernel
theorem cp_10 : (∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28], (Eset i).card ≠ (T3set 10).card ∨
      (pairsOf (Eset i)).card ≠ (pairsOf (T3set 10)).card) ∧
    ∀ i ∈ List.range' 1 9, (Aset i).card ≠ (T3set 10).card ∨
      (pairsOf (Aset i)).card ≠ (pairsOf (T3set 10)).card := by
  decide +kernel
theorem tri_20_10 : (trisOf (Eset 20)).card ≠ (trisOf (T3set 10)).card := by decide +kernel
theorem tri_24_10 : (trisOf (Eset 24)).card ≠ (trisOf (T3set 10)).card := by decide +kernel
theorem cp_11 : (∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], (Eset i).card ≠ (T3set 11).card ∨
      (pairsOf (Eset i)).card ≠ (pairsOf (T3set 11)).card) ∧
    ∀ i ∈ List.range' 1 9, (Aset i).card ≠ (T3set 11).card ∨
      (pairsOf (Aset i)).card ≠ (pairsOf (T3set 11)).card := by
  decide +kernel
theorem cp_101 : (∀ i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], (Eset i).card ≠ (T3set 101).card ∨
      (pairsOf (Eset i)).card ≠ (pairsOf (T3set 101)).card) ∧
    ∀ i ∈ List.range' 1 9, (Aset i).card ≠ (T3set 101).card ∨
      (pairsOf (Aset i)).card ≠ (pairsOf (T3set 101)).card := by
  decide +kernel

theorem sig_T3_notin : ∀ j ∈ [14, 13, 12, 10, 11, 101], ∀ Z ∈ Fam, sig Z ≠ sig (T3set j) := by
  have hE : ∀ {i j : ℕ}, ((Eset i).card ≠ (T3set j).card ∨
      (pairsOf (Eset i)).card ≠ (pairsOf (T3set j)).card) → sig (Eset i) ≠ sig (T3set j) :=
    fun h ↦ sig_ne_of (by tauto)
  have hA : ∀ {i j : ℕ}, ((Aset i).card ≠ (T3set j).card ∨
      (pairsOf (Aset i)).card ≠ (pairsOf (T3set j)).card) → sig (Aset i) ≠ sig (T3set j) :=
    fun h ↦ sig_ne_of (by tauto)
  have hT : ∀ {i j : ℕ}, (trisOf (Eset i)).card ≠ (trisOf (T3set j)).card →
      sig (Eset i) ≠ sig (T3set j) := fun h ↦ sig_ne_of (Or.inr (Or.inr h))
  intro j hj Z hZ
  simp only [Fam, List.mem_append, List.mem_map] at hZ
  rcases hZ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hi' : i < 29 := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases he : i = 14 ∨ i = 15 ∨ i = 16
      · rcases he with rfl | rfl | rfl
        exacts [hT tri_14_14, hT tri_15_14, hT tri_16_14]
      · exact hE (cp_14.1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    · exact hE (cp_13.1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    · by_cases he : i = 13
      · rcases he with rfl
        exacts [hT tri_13_12]
      · exact hE (cp_12.1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    · by_cases he : i = 20 ∨ i = 24
      · rcases he with rfl | rfl
        exacts [hT tri_20_10, hT tri_24_10]
      · exact hE (cp_10.1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    · exact hE (cp_11.1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    · exact hE (cp_101.1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA (cp_14.2 i hi)
    · exact hA (cp_13.2 i hi)
    · exact hA (cp_12.2 i hi)
    · exact hA (cp_10.2 i hi)
    · exact hA (cp_11.2 i hi)
    · exact hA (cp_101.2 i hi)

/-- The six cases: `(𝓑, the Table 3 set, the realisable set, the two permutations)`. -/
theorem undetermined_data :
    permSet ![0, 1, 2, 4, 5, 3] (T3set 14) ⊆ Finset.univ \ Aset 1 ∧
    permSet ![0, 1, 3, 4, 2, 5] (Aset 2) ⊆ Finset.univ \ Aset 1 ∧
    permSet ![2, 5, 0, 4, 1, 3] (T3set 13) ⊆ Finset.univ \ Aset 3 ∧
    permSet ![0, 1, 2, 3, 4, 5] (Aset 1) ⊆ Finset.univ \ Aset 3 ∧
    permSet ![0, 3, 1, 4, 2, 5] (T3set 12) ⊆ Finset.univ \ Aset 4 ∧
    permSet ![0, 1, 2, 3, 4, 5] (Aset 1) ⊆ Finset.univ \ Aset 4 ∧
    permSet ![3, 5, 1, 4, 0, 2] (T3set 10) ⊆ Finset.univ \ Aset 5 ∧
    permSet ![0, 1, 2, 3, 4, 5] (Aset 1) ⊆ Finset.univ \ Aset 5 ∧
    permSet ![0, 1, 5, 4, 3, 2] (T3set 11) ⊆ Finset.univ \ Aset 9 ∧
    permSet ![2, 4, 0, 5, 3, 1] (Aset 3) ⊆ Finset.univ \ Aset 9 ∧
    permSet ![4, 5, 0, 3, 2, 1] (T3set 101) ⊆ Finset.univ \ Eset 4 ∧
    permSet ![0, 1, 2, 3, 4, 5] (Aset 1) ⊆ Finset.univ \ Eset 4 := by
  decide +kernel

theorem card_T3 : (T3set 14).card = 16 ∧ (T3set 13).card = 14 ∧ (T3set 12).card = 12 ∧
    (T3set 10).card = 13 ∧ (T3set 11).card = 16 ∧ (T3set 101).card = 16 ∧ (Aset 1).card = 5 ∧
    (Aset 2).card = 6 ∧ (Aset 3).card = 6 := by
  decide +kernel

/-- Images of a colour set have its cardinality. -/
theorem card_permSet (σ : Equiv.Perm (Fin 6)) (X : ColourSet) : (permSet σ X).card = X.card :=
  Finset.card_image_of_injective _ (permTyp_injective σ)

/-- **Remark scope, the undetermined cases.** For `𝓑 = 𝓐₁, 𝓐₃, 𝓐₄, 𝓐₅, 𝓐₉, 𝓔₄` (`Bs`), the set
`Ω \ 𝓑` contains an image of the Table 3 set `𝓧` (of `A₁₄, A₁₃, A₁₂, A₁₀, A₁₁, A₁⁺`) and an image
of the realisable set `𝓨` (`𝓐₂, 𝓐₁, 𝓐₁, 𝓐₁, 𝓐₃, 𝓐₁`); `𝓧` and `𝓨` are not images of each other,
and `𝓧` is an image of no member of `𝓕`. -/
theorem scope_undetermined :
    ∀ c ∈ [(Aset 1, T3set 14, 2), (Aset 3, T3set 13, 1), (Aset 4, T3set 12, 1),
      (Aset 5, T3set 10, 1), (Aset 9, T3set 11, 3), (Eset 4, T3set 101, 1)],
    (∃ π₁ π₂ : Fin 6 → Fin 6, permSet π₁ c.2.1 ⊆ Finset.univ \ c.1 ∧
      permSet π₂ (Aset c.2.2) ⊆ Finset.univ \ c.1) ∧
    Realisable (Aset c.2.2) ∧
    (∀ σ : Equiv.Perm (Fin 6), permSet σ c.2.1 ≠ permSet σ (Aset c.2.2) ∧
      permSet σ (Aset c.2.2) ≠ c.2.1) ∧
    ∀ Z ∈ Fam, ∀ σ : Equiv.Perm (Fin 6), permSet σ Z ≠ c.2.1 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := undetermined_data
  obtain ⟨k14, k13, k12, k10, k11, k101, ka1, ka2, ka3⟩ := card_T3
  have hreal : ∀ j, AtomIdx j → Realisable (Aset j) := fun j hj ↦ realisable_atom hj
  have hnot : ∀ (X Y : ColourSet), X.card ≠ Y.card → ∀ σ : Equiv.Perm (Fin 6),
      permSet σ X ≠ permSet σ Y ∧ permSet σ Y ≠ X := by
    intro X Y h σ
    refine ⟨fun h' ↦ h ?_, fun h' ↦ h ?_⟩
    · have := congrArg Finset.card h'; rwa [card_permSet, card_permSet] at this
    · have := congrArg Finset.card h'; rw [card_permSet] at this; exact this.symm
  have hF : ∀ j ∈ [14, 13, 12, 10, 11, 101], ∀ Z ∈ Fam, ∀ σ : Equiv.Perm (Fin 6),
      permSet σ Z ≠ T3set j := fun j hj Z hZ σ ↦ not_image_of_sig (sig_T3_notin j hj Z hZ) σ
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨_, _, d1, d2⟩, hreal 2 (by simp [AtomIdx]), hnot _ _ (by dsimp only; omega),
      hF 14 (by simp)⟩
  · exact ⟨⟨_, _, d3, d4⟩, hreal 1 (by simp [AtomIdx]), hnot _ _ (by dsimp only; omega),
      hF 13 (by simp)⟩
  · exact ⟨⟨_, _, d5, d6⟩, hreal 1 (by simp [AtomIdx]), hnot _ _ (by dsimp only; omega),
      hF 12 (by simp)⟩
  · exact ⟨⟨_, _, d7, d8⟩, hreal 1 (by simp [AtomIdx]), hnot _ _ (by dsimp only; omega),
      hF 10 (by simp)⟩
  · exact ⟨⟨_, _, d9, d10⟩, hreal 3 (by simp [AtomIdx]), hnot _ _ (by dsimp only; omega),
      hF 11 (by simp)⟩
  · exact ⟨⟨_, _, d11, d12⟩, hreal 1 (by simp [AtomIdx]), hnot _ _ (by dsimp only; omega),
      hF 101 (by simp)⟩

/-! ## The colour-closed `6`-pole `A₂⁺` -/

/-- The image `ζ = (3, 4, 5, 6, 1, 2)(𝓔₂₃)`, with characteristic vector `2038842862`. -/
def zeta : ColourSet := ofMask 2038842862

/-- The implications used for `ζ`. -/
def rulesZ : List Rule := [
  .one 0 14 29, .one 0 29 14, .one 1 10 28, .one 1 28 10, .one 3 3 5, .one 3 5 3, .one 4 1 2,
  .one 4 2 1, .one 6 1 23, .one 6 23 1, .one 7 7 10, .one 7 10 7, .one 8 3 6, .one 8 6 3,
  .one 9 3 14, .one 9 14 3, .one 10 1 6, .one 10 6 1, .one 11 7 18, .one 11 18 7, .one 12 2 17,
  .one 12 17 2, .one 13 5 10, .one 13 10 5, .one 14 8 14, .one 14 14 8, .sq 2 6, .sq 5 6,
  .sq 6 2, .sq 6 5, .toA 12, .fromA 12]

theorem ok_zeta : ∀ r ∈ rulesZ, r.ok zeta = true := by decide +kernel
theorem reach_zeta : Rule.reachB 2038842862 rulesZ = true := by decide +kernel

theorem zeta_minimal {Y : ColourSet} (hY : Y ⊆ zeta) (hK : KempeClosed Y) : Y = zeta :=
  Rule.eq_of_checks ok_zeta reach_zeta hK hY

theorem a2plus_data :
    permSet ![0, 1, 3, 2, 4, 5] (Eset 9) ⊂ T3set 102 ∧
    zeta = permSet ![2, 3, 4, 5, 0, 1] (Eset 23) ∧
    zeta = Finset.univ \ permSet ![0, 1, 3, 2, 4, 5] (Eset 9) ∧
    Finset.univ \ T3set 102 ⊂ zeta := by
  decide +kernel

/-- **Remark scope, `A₂⁺`.** The colour set of `A₂⁺` properly contains an image of `𝓔₉`; its
complement is properly contained in the image `ζ` of `𝓔₂₃`; `ζ` has no proper Kempe-closed
subset; hence no Kempe-closed colour set is disjoint from `Col(A₂⁺)`, and no colourable
`6`-pole is colour-disjoint from a pole with colour set `Col(A₂⁺)`. -/
theorem a2plus_closed :
    (permSet ![0, 1, 3, 2, 4, 5] (Eset 9) ⊂ T3set 102 ∧
      zeta = permSet ![2, 3, 4, 5, 0, 1] (Eset 23) ∧ Finset.univ \ T3set 102 ⊂ zeta ∧
      ∀ Y, Y ⊆ zeta → KempeClosed Y → Y = zeta) ∧
    (∀ Y : ColourSet, KempeClosed Y → ¬ Disjoint Y (T3set 102)) ∧
    ∀ {P : Pole H 6}, P.Col = T3set 102 → ∀ {Q : Pole H' 6}, Q.AllLive →
      ∀ {g : E' → Color}, Q.IsColouring g → ¬ ColourDisjoint P Q := by
  obtain ⟨h1, h2, -, h4⟩ := a2plus_data
  have hY : ∀ Y : ColourSet, KempeClosed Y → ¬ Disjoint Y (T3set 102) := by
    intro Y hK hd
    have hsub : Y ⊆ Finset.univ \ T3set 102 :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd⟩
    have := zeta_minimal (hsub.trans h4.1) hK
    rw [this] at hsub
    exact h4.2 hsub
  refine ⟨⟨h1, h2, h4, fun Y hY hK ↦ zeta_minimal hY hK⟩, hY, fun {P} hP {Q} hlQ {g} hg hd ↦ ?_⟩
  exact hY _ (Q.kempeClosed_Col hlQ hg) (hP ▸ hd.symm)

end SixPoles
end GraphPuzzles
