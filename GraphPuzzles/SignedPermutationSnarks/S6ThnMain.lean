module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Jumps of ratio `1` extend over thin intervals

Lemma 6.10 of *Graph Puzzles V.8*: if a thin interval `I` of a minimal counterexample is a block
of the strip `T`, then every jump of ratio `1` extends over `T|I`. The proof is by induction on
`|I|`: the largest thin interval properly contained in `I` is replaced by one label of ratio `1`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Thn

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ## Blocks of a contracted strip -/

/-- The `α`-rank of an old label in `T /_τ J`, in both cases. -/
theorem rkA_contract_cases {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J)
    (τ : ℤˣ) {i : ι} (hi : i ∈ T.α) (hiJ : i ∉ J) :
    (T.rkA i < p ∧ (T.contract J r τ).rkA i = T.rkA i) ∨
      (p + J.card ≤ T.rkA i ∧ (T.contract J r τ).rkA i = T.rkA i - (J.card - 1)) := by
  rcases Nat.lt_or_ge (T.rkA i) p with h1 | h1
  · exact .inl ⟨h1, h.rkA_contract_of_lt hr τ hi h1⟩
  · have h2 : p + J.card ≤ T.rkA i := by
      by_contra h2
      exact hiJ (h.mem_iff_A.mpr ⟨hi, h1, by omega⟩)
    exact .inr ⟨h2, h.rkA_contract_of_le hr τ hi h2⟩

/-- The `β`-rank of an old label in `T /_τ J`, in both cases. -/
theorem rkB_contract_cases {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) {r : ι} (hr : r ∈ J)
    (τ : ℤˣ) {i : ι} (hi : i ∈ T.α) (hiJ : i ∉ J) :
    (T.rkB i < q ∧ (T.contract J r τ).rkB i = T.rkB i) ∨
      (q + J.card ≤ T.rkB i ∧ (T.contract J r τ).rkB i = T.rkB i - (J.card - 1)) := by
  rcases Nat.lt_or_ge (T.rkB i) q with h1 | h1
  · exact .inl ⟨h1, h.rkB_contract_of_lt hr τ hi h1⟩
  · have h2 : q + J.card ≤ T.rkB i := by
      by_contra h2
      exact hiJ (h.mem_iff_B.mpr ⟨hi, h1, by omega⟩)
    exact .inr ⟨h2, h.rkB_contract_of_le hr τ hi h2⟩

/-- A block of `T /_τ J` that does not contain the new label is a block of `T`. -/
theorem isBlock_of_contract_notMem {J L : Finset ι} {r : ι} {τ : ℤˣ} (hJ : T.IsBlock J)
    (hr : r ∈ J) (hL : (T.contract J r τ).IsBlock L) (hrL : r ∉ L) : T.IsBlock L := by
  obtain ⟨p, q, h⟩ := hJ
  obtain ⟨p', q', h'⟩ := hL
  have hold : ∀ i ∈ L, i ∈ T.α ∧ i ∉ J := fun i hi ↦
    ((h.mem_contract hr τ).mp (h'.mem_α hi)).resolve_left fun e ↦ hrL (e ▸ hi)
  have hrT : r ∈ (T.contract J r τ).α := (h.mem_contract hr τ).mpr (.inl rfl)
  have hA : ¬ (p' ≤ p ∧ p < p' + L.card) := fun hh ↦
    hrL (h'.mem_iff_A.mpr ⟨hrT, by rw [h.rkA_contract_self hr τ]; exact hh⟩)
  have hB : ¬ (q' ≤ q ∧ q < q' + L.card) := fun hh ↦
    hrL (h'.mem_iff_B.mpr ⟨hrT, by rw [h.rkB_contract_self hr τ]; exact hh⟩)
  have hJ0 := h.card_pos
  refine ⟨if p' ≤ p then p' else p' + (J.card - 1), if q' ≤ q then q' else q' + (J.card - 1),
    Strip.isBlockAt_of_bounds h'.nonempty (fun i hi ↦ T.mem_labels.mpr (hold i hi).1) ?_ ?_⟩
  · intro i hi
    have h1 := h'.le_rkA hi
    have h2 := h'.rkA_lt hi
    have h3 := rkA_contract_cases h hr τ (hold i hi).1 (hold i hi).2
    split_ifs <;> omega
  · intro i hi
    have h1 := h'.le_rkB hi
    have h2 := h'.rkB_lt hi
    have h3 := rkB_contract_cases h hr τ (hold i hi).1 (hold i hi).2
    split_ifs <;> omega

/-- The size of the union of `J` and a block of `T /_τ J` that contains the new label. -/
theorem card_union_of_contract {J L : Finset ι} {r : ι} {τ : ℤˣ} (hJ : T.IsBlock J)
    (hr : r ∈ J) (hL : (T.contract J r τ).IsBlock L) (hrL : r ∈ L) :
    (L ∪ J).card + 1 = L.card + J.card := by
  obtain ⟨p, q, h⟩ := hJ
  obtain ⟨p', q', h'⟩ := hL
  have h1 : L ∩ J = {r} := by
    ext i
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hiJ⟩
      exact ((h.mem_contract hr τ).mp (h'.mem_α hi)).resolve_right fun e ↦ e.2 hiJ
    · rintro rfl
      exact ⟨hrL, hr⟩
  have h2 := Finset.card_union_add_card_inter L J
  rw [h1, Finset.card_singleton] at h2
  exact h2

/-- If a block of `T /_τ J` contains the new label, then its union with `J` is a block of `T`. -/
theorem isBlock_of_contract_mem {J L : Finset ι} {r : ι} {τ : ℤˣ} (hJ : T.IsBlock J)
    (hr : r ∈ J) (hL : (T.contract J r τ).IsBlock L) (hrL : r ∈ L) : T.IsBlock (L ∪ J) := by
  have hc := card_union_of_contract hJ hr hL hrL
  obtain ⟨p, q, h⟩ := hJ
  obtain ⟨p', q', h'⟩ := hL
  have hold : ∀ i ∈ L, i ∉ J → i ∈ T.α := fun i hi hiJ ↦
    (((h.mem_contract hr τ).mp (h'.mem_α hi)).resolve_left fun e ↦ hiJ (e ▸ hr)).1
  have a1 := h'.le_rkA hrL
  have a2 := h'.rkA_lt hrL
  rw [h.rkA_contract_self hr τ] at a1 a2
  have b1 := h'.le_rkB hrL
  have b2 := h'.rkB_lt hrL
  rw [h.rkB_contract_self hr τ] at b1 b2
  have hJ0 := h.card_pos
  refine ⟨p', q', Strip.isBlockAt_of_bounds (h.nonempty.mono Finset.subset_union_right) ?_ ?_ ?_⟩
  · intro i hi
    by_cases hiJ : i ∈ J
    · exact h.subset hiJ
    · exact T.mem_labels.mpr (hold i ((Finset.mem_union.mp hi).resolve_right hiJ) hiJ)
  · intro i hi
    by_cases hiJ : i ∈ J
    · have h1 := h.le_rkA hiJ
      have h2 := h.rkA_lt hiJ
      omega
    · have hiL := (Finset.mem_union.mp hi).resolve_right hiJ
      have h1 := h'.le_rkA hiL
      have h2 := h'.rkA_lt hiL
      have h3 := rkA_contract_cases h hr τ (hold i hiL hiJ) hiJ
      omega
  · intro i hi
    by_cases hiJ : i ∈ J
    · have h1 := h.le_rkB hiJ
      have h2 := h.rkB_lt hiJ
      omega
    · have hiL := (Finset.mem_union.mp hi).resolve_right hiJ
      have h1 := h'.le_rkB hiL
      have h2 := h'.rkB_lt hiL
      have h3 := rkB_contract_cases h hr τ (hold i hiL hiJ) hiJ
      omega

/-! ## Blocks inside a thin interval -/

/-- In a minimal counterexample, a block with at least two labels that is contained in a thin
interval contains the label `s` of `𝒪` in this interval, and it is thin. -/
theorem thin_of_block (hInt : S6IntervalStatement) (hBasic : S6BasicStatement) (hT : T.S6MinCex)
    {I L : Finset ι} {s : ι} (hI : T.S6Thin I) (hs : I ∩ T.ratioClass 1 = {s}) (hLI : L ⊆ I)
    (hL : T.IsBlock L) (h2 : 2 ≤ L.card) : s ∈ L ∧ T.S6Thin L := by
  have hlt : L.card < T.len := (Finset.card_le_card hLI).trans_lt hI.1.1.2.1
  have hci := (hInt ι T).1 L hL hlt
  have hsL : s ∈ L := by
    by_contra hsL
    refine (hBasic ι T L hT hci).2 h2 fun i hi ↦ ?_
    have hiT := T.mem_labels.mp (hL.subset hi)
    refine (Strip.mem_ratioClass _).mpr ⟨hiT, (Int.units_eq_one_or (T.ρ i)).resolve_left fun h1 ↦ ?_⟩
    have : i ∈ I ∩ T.ratioClass 1 :=
      Finset.mem_inter.mpr ⟨hLI hi, (Strip.mem_ratioClass _).mpr ⟨hiT, h1⟩⟩
    rw [hs, Finset.mem_singleton] at this
    exact hsL (this ▸ hi)
  refine ⟨hsL, hci, h2, Finset.card_eq_one.mpr ⟨s, ?_⟩⟩
  have hsO : s ∈ I ∩ T.ratioClass 1 := by rw [hs]; exact Finset.mem_singleton_self s
  refine Finset.Subset.antisymm ?_ ?_
  · rw [← hs]
    exact Finset.inter_subset_inter_right hLI
  · exact Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨hsL, (Finset.mem_inter.mp hsO).2⟩)

/-! ## The lemma -/

/-- **Lemma 6.10.** -/
theorem s6ThinStatement (hInt : S6IntervalStatement) (hBasic : S6BasicStatement)
    (hNest : S6NestStatement) (hSingle : S6SingletonStatement) (hEasy : EasyAStatement)
    (hGlue : GlueStatement) : S6ThinStatement := by
  classical
  intro ι _ T I hT
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
  intro hI hIb
  subst hn
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hI.2.2
  obtain ⟨hIe, hI4⟩ := (hNest ι T hT).1 I hI
  have hsI' : s ∈ I ∩ T.ratioClass 1 := by rw [hs]; exact Finset.mem_singleton_self s
  obtain ⟨hsI, hsO⟩ := Finset.mem_inter.mp hsI'
  have hsρ : T.ρ s = 1 := ((Strip.mem_ratioClass _).mp hsO).2
  obtain ⟨pI, qI, hIat⟩ := hIb
  have hIb : T.IsBlock I := ⟨pI, qI, hIat⟩
  have hlen : (T.restrict I).len = I.card := hIat.len_restrict
  have hneg : ∀ i ∈ I, i ≠ s → T.ρ i = -1 := fun i hi his ↦
    (Int.units_eq_one_or (T.ρ i)).resolve_left fun h1 ↦ his <| by
      have : i ∈ I ∩ T.ratioClass 1 :=
        Finset.mem_inter.mpr ⟨hi, (Strip.mem_ratioClass _).mpr ⟨hIat.mem_α hi, h1⟩⟩
      rwa [hs, Finset.mem_singleton] at this
  by_cases hex : ((I.powerset).filter fun J ↦ T.IsBlock J ∧ 2 ≤ J.card ∧ J ≠ I).Nonempty
  · obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image _ Finset.card hex
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ
    obtain ⟨hJI, hJb, hJ2, hJne⟩ := hJ
    obtain ⟨hsJ, hJt⟩ := thin_of_block hInt hBasic hT hI hs hJI hJb hJ2
    have hJlt : J.card < I.card := Finset.card_lt_card (hJI.ssubset_of_ne hJne)
    obtain ⟨hJe, -⟩ := (hNest ι T hT).1 J hJt
    have hJS : (T.restrict I).IsBlock J := (hIat.isBlock_restrict_iff hJI).mpr hJb
    obtain ⟨p, q, hJat⟩ := hJS
    have hJS : (T.restrict I).IsBlock J := ⟨p, q, hJat⟩
    have hlen' := hJat.len_contract hsJ 1
    rw [hlen] at hlen'
    have hmem : ∀ i, i ∈ ((T.restrict I).contract J s 1).α → i ∈ I := fun i hi ↦ by
      rcases (hJat.mem_contract hsJ 1).mp hi with rfl | h
      · exact hsI
      · exact hIat.mem_restrict.mp h.1
    have hodd : Odd ((T.restrict I).contract J s 1).len := by
      rw [hlen']
      obtain ⟨a, ha⟩ := hIe
      obtain ⟨b, hb⟩ := hJe
      exact ⟨a - b, by omega⟩
    have hprim : ((T.restrict I).contract J s 1).IsPrimitive := by
      intro L hL
      by_contra hcon
      push Not at hcon
      obtain ⟨hL2, hLn⟩ := hcon
      have hLle := hL.card_le
      have hLI : L ⊆ I := fun i hi ↦ hmem i ((Strip.mem_labels _).mp (hL.subset hi))
      by_cases hsL : s ∈ L
      · have hc := card_union_of_contract hJS hsJ hL hsL
        have hb := isBlock_of_contract_mem hJS hsJ hL hsL
        have hsub : L ∪ J ⊆ I := Finset.union_subset hLI hJI
        have := hmax (L ∪ J) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,
          (hIat.isBlock_restrict_iff hsub).mp hb, by omega, fun e ↦ by rw [e] at hc; omega⟩)
        omega
      · have hb := isBlock_of_contract_notMem hJS hsJ hL hsL
        exact hsL (thin_of_block hInt hBasic hT hI hs hLI
          ((hIat.isBlock_restrict_iff hLI).mp hb) hL2).1
    have hclass : ((T.restrict I).contract J s 1).ratioClass 1 = {s} := by
      ext i
      rw [Strip.mem_ratioClass, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, h1⟩
        by_contra his
        rw [Strip.contract_ρ_of_ne _ _ his] at h1
        have h2 : T.ρ i = 1 := h1
        rw [hneg i (hmem i hi) his] at h2
        exact absurd h2 (by decide)
      · rintro rfl
        exact ⟨(hJat.mem_contract hsJ 1).mpr (.inl rfl), Strip.contract_ρ_self _ _ _ _⟩
    intro a a' b b' hj
    obtain ⟨x, y, hxy, hx0, hx1, hy0, hy1⟩ := hEasy ι _ 1 hodd (.inl hprim)
      (by rw [hclass, Finset.card_singleton]; exact odd_one) a a' b b' hj
    have hjs := hxy.isJump ((hJat.mem_contract hsJ 1).mpr (.inl rfl))
    rw [Strip.contract_ρ_self, hJat.rkA_contract_self hsJ 1, hJat.rkB_contract_self hsJ 1] at hjs
    have hext := ih J.card hJlt J rfl hJt hJb _ _ _ _ hjs
    rw [← T.restrict_restrict_of_subset hJI] at hext
    obtain ⟨x', y', hcs, e1, e2, e3, e4⟩ :=
      (hGlue ι (T.restrict I) J p q hJat).1 s 1 x y hsJ hxy hext
    exact ⟨x', y', hcs, e1.trans hx0, e2.trans hx1, e3.trans hy0, e4.trans hy1⟩
  · refine hSingle ι (T.restrict I) s ⟨⟨hIat.mem_restrict.mpr hsI, hsρ, fun i hi his ↦
      hneg i (hIat.mem_restrict.mp hi) his⟩, hlen ▸ hIe, hlen ▸ hI4, ?_⟩
    rw [hIat.isPrimitive_restrict_iff]
    intro K hKI hK
    by_contra hcon
    push Not at hcon
    exact hex ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hKI, hK, hcon.1, hcon.2⟩⟩

end S6Thn
end SignedPermutationSnarks
end GraphPuzzles
