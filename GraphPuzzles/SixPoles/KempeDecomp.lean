module

public import GraphPuzzles.SixPoles.KempeSets

@[expose] public section

/-!
# Lemma kempe-decomp

For a colouring `g` of an ordered cubic pole and a colour `γ`, the edges not coloured `γ` form
the Kempe chains of the two other colours.  Distinct Kempe paths are edge-disjoint
(`pathEdges_disjoint`), so switching along the paths of two closed sets of free ends composes
to the switch along their symmetric difference (`switch_switch_symmDiff`).

The classes of Lemma kempe-decomp are taken to be the sets of colourings obtained from one
colouring by switching along an arbitrary set of its Kempe *paths*.  Each vector of
`Q_{r,s}(x, M)` is then induced by exactly one colouring of the class, that is `c(O) = 0`;
the lemma asserts the existence of some `c(O) ≥ 0`, and the coarser classes of the paper
(which also switch along Kempe cycles) are not needed.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace Pole

variable {H : LoopMultigraph V E} {k : ℕ} {P : Pole H k} {S : Finset E}

/-- **Distinct Kempe paths are edge-disjoint**: an edge on the paths from `t` and `t'` forces
`t' = t` or `t'` to be the partner of `t`. -/
theorem pathEdges_disjoint (KS : P.KempeSet S) {t t' : Fin k} {e : E}
    (h : e ∈ P.pathEdges S t) (h' : e ∈ P.pathEdges S t') : t' = t ∨ t' = P.partner S t := by
  by_cases hs : P.SLive S t
  swap
  · unfold pathEdges at h
    rw [dite_eq_right hs] at h
    exact absurd h (Finset.notMem_empty _)
  obtain ⟨d₀, hd, hS⟩ := hs
  have h0 : H.vertex d₀ ∉ P.inner := by rw [hd]; exact P.term_not_inner t
  have hN := innerUpTo_len KS hS h0
  rw [pathEdges_eq KS hd hS] at h
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_range] at hn
  have key : ∀ j, j ≤ n → (P.seq S d₀ (n - j)).1 ∈ P.pathEdges S t' := by
    intro j
    induction j with
    | zero => intro _; simpa using h'
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
      rw [hm] at hprev
      rw [show n - (j + 1) = m by omega]
      have hin : P.InnerUpTo S d₀ (m + 1) := hN.mono (by omega)
      have hx : H.vertex (P.seq S d₀ (m + 1)) ∈ P.inner :=
        seq_vertex_inner KS hS h0 (by omega) (by omega)
      have hxS := seq_mem KS hS (m + 1) hin
      have hy := seq_vertex_succ KS hS hin
      have hyS : (rv (P.seq S d₀ m)).1 ∈ S := seq_mem KS hS m (hin.mono (by omega))
      have hne := seq_ne_rv_succ KS hS hin
      exact mem_pathEdges_of_inner (y := rv (P.seq S d₀ m)) KS hx hxS hy.symm hyS (Ne.symm hne)
        hprev
  have h0' := key n le_rfl
  rw [Nat.sub_self, seq_zero] at h0'
  rcases eq_or_eq_partner_of_mem KS hd h0' with h1 | h1
  · exact Or.inl h1.symm
  · right
    have hs' : P.SLive S t' := by
      by_contra hns
      unfold pathEdges at h'
      rw [dite_eq_right hns] at h'
      exact absurd h' (Finset.notMem_empty _)
    rw [h1, (partner_facts KS hs').2.1]

variable {g : E → Color} {γ : Color}

theorem swEdges_switch' (hg : P.IsColouring g) (hγ : γ ≠ 0) (A B : Finset (Fin k)) :
    P.swEdges (P.switch g γ A) γ B = P.swEdges g γ B := by
  unfold swEdges
  rw [kset_switch hg hγ]

/-- For a set `C` of free ends closed under the Kempe pairing, an edge on the path from `t₀`
is switched exactly when `t₀ ∈ C`. -/
theorem mem_swEdges_iff (hg : P.IsColouring g) (hγ : γ ≠ 0) {C : Finset (Fin k)}
    (hC : ∀ t ∈ C, P.pairing g γ t ∈ C) {t₀ : Fin k} {e : E}
    (he : e ∈ P.pathEdges (P.kset g γ) t₀) : e ∈ P.swEdges g γ C ↔ t₀ ∈ C := by
  have KS := hg.kempeSet hγ
  constructor
  · intro h
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp h
    rcases pathEdges_disjoint KS he het with rfl | rfl
    · exact ht
    · have hs : P.SLive (P.kset g γ) t₀ := by
        by_contra hns
        unfold pathEdges at he
        rw [dite_eq_right hns] at he
        exact absurd he (Finset.notMem_empty _)
      have := hC _ ht
      unfold pairing at this
      rwa [(partner_facts KS hs).2.1] at this
  · intro h
    exact Finset.mem_biUnion.mpr ⟨t₀, h, he⟩

theorem closed_symmDiff (hg : P.IsColouring g) (hγ : γ ≠ 0) {A B : Finset (Fin k)}
    (hA : ∀ t ∈ A, P.pairing g γ t ∈ A) (hB : ∀ t ∈ B, P.pairing g γ t ∈ B) :
    ∀ t ∈ symmDiff A B, P.pairing g γ t ∈ symmDiff A B := by
  have hinv := pairing_involutive hg hγ
  intro t ht
  rw [Finset.mem_symmDiff] at ht ⊢
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hA t h1, fun h ↦ h2 (hinv t ▸ hB _ h)⟩
  · exact Or.inr ⟨hB t h1, fun h ↦ h2 (hinv t ▸ hA _ h)⟩

/-- Switching along two closed sets of free ends composes to the switch along their symmetric
difference. -/
theorem switch_switch_symmDiff (hg : P.IsColouring g) (hγ : γ ≠ 0) {A B : Finset (Fin k)}
    (hA : ∀ t ∈ A, P.pairing g γ t ∈ A) (hB : ∀ t ∈ B, P.pairing g γ t ∈ B) :
    P.switch (P.switch g γ A) γ B = P.switch g γ (symmDiff A B) := by
  have hAB := closed_symmDiff hg hγ hA hB
  funext e
  have key : (e ∈ P.swEdges g γ (symmDiff A B)) ↔
      ¬ ((e ∈ P.swEdges g γ A) ↔ (e ∈ P.swEdges g γ B)) := by
    by_cases he : ∃ t₀, e ∈ P.pathEdges (P.kset g γ) t₀
    · obtain ⟨t₀, he⟩ := he
      rw [mem_swEdges_iff hg hγ hAB he, mem_swEdges_iff hg hγ hA he,
        mem_swEdges_iff hg hγ hB he, Finset.mem_symmDiff]
      tauto
    · have hn : ∀ C : Finset (Fin k), e ∉ P.swEdges g γ C := by
        intro C hC
        obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hC
        exact he ⟨t, ht⟩
      simp only [hn, not_true_eq_false]
  have hsw := swEdges_switch' hg hγ A B
  show (if e ∈ P.swEdges (P.switch g γ A) γ B then P.switch g γ A e + γ
    else P.switch g γ A e) = _
  rw [hsw]
  unfold switch
  by_cases h1 : e ∈ P.swEdges g γ A <;> by_cases h2 : e ∈ P.swEdges g γ B
  · have h3 : e ∉ P.swEdges g γ (symmDiff A B) := fun h ↦ (key.mp h) (iff_of_true h1 h2)
    simp only [h1, h2, h3, ite_true, ite_false, add_assoc, color_add_self, add_zero]
  · have h3 : e ∈ P.swEdges g γ (symmDiff A B) := key.mpr fun h ↦ h2 (h.mp h1)
    simp only [h1, h2, h3, ite_true, ite_false]
  · have h3 : e ∈ P.swEdges g γ (symmDiff A B) := key.mpr fun h ↦ h1 (h.mpr h2)
    simp only [h1, h2, h3, ite_true, ite_false]
  · have h3 : e ∉ P.swEdges g γ (symmDiff A B) := fun h ↦ (key.mp h) (iff_of_false h1 h2)
    simp only [h1, h2, h3, ite_false]

theorem switch_empty (g : E → Color) (γ : Color) : P.switch g γ ∅ = g := by
  funext e
  simp [switch, swEdges]

/-- Two closed sets with the same switched boundary give the same switched colouring. -/
theorem switch_eq_of_swapAt_eq (hg : P.IsColouring g) (hγ : γ ≠ 0) {A B : Finset (Fin k)}
    (h : swapAt γ A (P.bd g) = swapAt γ B (P.bd g)) : P.switch g γ A = P.switch g γ B := by
  have KS := hg.kempeSet hγ
  have hmoved : ∀ t, P.SLive (P.kset g γ) t → (t ∈ A ↔ t ∈ B) := by
    intro t ht
    obtain ⟨d, hd, hdS⟩ := ht
    have hdS' := Finset.mem_filter.mp hdS
    have hx : P.bd g t = g d.1 := P.bd_eq hd hdS'.1
    have h0 : P.bd g t ≠ 0 := by rw [hx]; exact hg.1 _ hdS'.1
    have hγ' : P.bd g t ≠ γ := by rw [hx]; exact hdS'.2
    have ht := congrFun h t
    have hne : P.bd g t + γ ≠ P.bd g t := by
      have key : ∀ a c : Color, c ≠ 0 → a + c ≠ a := by decide
      exact key _ _ hγ
    unfold swapAt at ht
    by_cases hA : t ∈ A <;> by_cases hB : t ∈ B
    · exact iff_of_true hA hB
    · rw [ite_eq_left ⟨hA, h0, hγ'⟩, ite_eq_right (fun h ↦ hB h.1)] at ht; exact absurd ht hne
    · rw [ite_eq_right (fun h ↦ hA h.1), ite_eq_left ⟨hB, h0, hγ'⟩] at ht; exact absurd ht.symm hne
    · exact iff_of_false hA hB
  have hsw : P.swEdges g γ A = P.swEdges g γ B := by
    ext e
    simp only [swEdges, Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, he⟩
      have hs : P.SLive (P.kset g γ) t := by
        by_contra hns
        unfold pathEdges at he
        rw [dite_eq_right hns] at he
        exact absurd he (Finset.notMem_empty _)
      exact ⟨t, (hmoved t hs).mp ht, he⟩
    · rintro ⟨t, ht, he⟩
      have hs : P.SLive (P.kset g γ) t := by
        by_contra hns
        unfold pathEdges at he
        rw [dite_eq_right hns] at he
        exact absurd he (Finset.notMem_empty _)
      exact ⟨t, (hmoved t hs).mpr ht, he⟩
  unfold switch
  rw [hsw]

/-- The set `Q(x, M)` of colour vectors obtained from `x` by interchanging the two colours
other than `γ` on the pairs of a subset of the matching `M` (given by the involution `m`;
subsets of `M` are the `m`-closed sets of positions). -/
def Qset (γ : Color) (x : Word k) (m : Fin k → Fin k) : Finset (Word k) :=
  (closedSets m).image fun A ↦ swapAt γ A x

/-- The Kempe class of a colouring: switches along sets of its Kempe paths. -/
noncomputable def kclass (P : Pole H k) (γ : Color) (g : E → Color) : Finset (E → Color) :=
  (closedSets (P.pairing g γ)).image fun A ↦ P.switch g γ A

/-- **Lemma kempe-decomp.** For a colour `γ` (the colour other than the pair `{r, s}`), the
colourings of an ordered cubic pole fall into classes `O` (`kclass`): each colouring lies in its
class, classes of members coincide, and for every class there are a colour vector `x` of a
colouring, a perfect matching `M` of the positions not coloured `γ` and `c(O) = 0` such that
the colourings of `O` induce exactly the vectors of `Q(x, M)`, each of them `2 ^ c(O)` times. -/
theorem kempe_decomp (hl : ∀ t, P.Live t) (hγ : γ ≠ 0) :
    (∀ g, P.IsColouring g → g ∈ P.kclass γ g ∧ ∀ g' ∈ P.kclass γ g, P.IsColouring g') ∧
    (∀ g, P.IsColouring g → ∀ g' ∈ P.kclass γ g, P.kclass γ g' = P.kclass γ g) ∧
    ∀ g, P.IsColouring g → ∃ (x : Word k) (m : Fin k → Fin k) (c : ℕ),
      x = P.bd g ∧ (∀ i, m (m i) = i) ∧ (∀ i, m i = i ↔ x i = γ) ∧
      (P.kclass γ g).image P.bd = Qset γ x m ∧
      ∀ y ∈ Qset γ x m, ((P.kclass γ g).filter fun g' ↦ P.bd g' = y).card = 2 ^ c := by
  refine ⟨fun g hg ↦ ⟨?_, ?_⟩, fun g hg g' hg' ↦ ?_, fun g hg ↦ ?_⟩
  · exact Finset.mem_image.mpr ⟨∅, mem_closedSets.mpr (by simp), switch_empty g γ⟩
  · intro g' hg'
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hg'
    exact hg.switch hγ A
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hg'
    have hA' := mem_closedSets.mp hA
    unfold kclass
    rw [pairing_switch hg hγ]
    ext g''
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨symmDiff A B, mem_closedSets.mpr
        (closed_symmDiff hg hγ hA' (mem_closedSets.mp hB)), ?_⟩
      rw [switch_switch_symmDiff hg hγ hA' (mem_closedSets.mp hB)]
    · rintro ⟨C, hC, rfl⟩
      refine ⟨symmDiff A C, mem_closedSets.mpr
        (closed_symmDiff hg hγ hA' (mem_closedSets.mp hC)), ?_⟩
      rw [switch_switch_symmDiff hg hγ hA' (mem_closedSets.mp ?_), symmDiff_symmDiff_cancel_left]
      exact mem_closedSets.mpr (closed_symmDiff hg hγ hA' (mem_closedSets.mp hC))
  · refine ⟨P.bd g, P.pairing g γ, 0, rfl, pairing_involutive hg hγ, fun i ↦ ?_, ?_, ?_⟩
    · rw [compat_pairing hg hγ i]
      have h0 : P.bd g i ≠ 0 := by
        rw [P.bd_of_live (hl i)]
        exact hg.1 _ (P.termHalf_mem (hl i))
      exact ⟨fun h ↦ h.resolve_left h0, Or.inr⟩
    · unfold kclass Qset
      rw [Finset.image_image]
      refine Finset.image_congr fun A hA ↦ ?_
      exact bd_switch hg hγ (mem_closedSets.mp hA)
    · intro y hy
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hy
      rw [pow_zero, Finset.card_eq_one]
      refine ⟨P.switch g γ A, ?_⟩
      ext g''
      simp only [kclass, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨B, hB, rfl⟩, hbd⟩
        rw [bd_switch hg hγ (mem_closedSets.mp hB)] at hbd
        exact switch_eq_of_swapAt_eq hg hγ hbd
      · rintro rfl
        exact ⟨⟨A, hA, rfl⟩, bd_switch hg hγ (mem_closedSets.mp hA)⟩

end Pole
end SixPoles
end GraphPuzzles
