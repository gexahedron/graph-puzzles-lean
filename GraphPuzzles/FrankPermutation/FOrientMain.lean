module

public import GraphPuzzles.FrankPermutation.FrankStatements
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.FactBasic
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Strong orientations: exits, deletable arcs, cyclic exits

* `strongExitStatement`: an orientation is strong iff every nonempty proper vertex set has an exit;
* `deletableStatement`: Lemma 2.1;
* `cyclicExitStatement`: Lemma 2.2;
* `lowerStatement`: Lemma 2.3.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FOrient

open LoopMultigraph Frank FiveFlowOddness SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- A walk from a vertex of `X` to a vertex outside `X` uses an exit of `X`. -/
theorem exit_of_reaches {G : LoopMultigraph V E} {o : Orientation E} {S : Set E} {X : Finset V}
    {a b : V} (h : Reaches G o S a b) (ha : a ∈ X) (hb : b ∉ X) :
    ∃ e, e ∉ S ∧ IsExit G o X e := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ X
    · obtain ⟨e, he, h1, h2⟩ := hcd
      exact ⟨e, he, by rw [h1]; exact hc, by rw [h2]; exact hb⟩
    · exact ih hc

/-- Strong connectivity by the edges outside `S`, in terms of exits. -/
theorem reaches_iff_exit (G : LoopMultigraph V E) (o : Orientation E) (S : Set E) :
    (∀ a b, Reaches G o S a b) ↔
      ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → ∃ e, e ∉ S ∧ IsExit G o X e := by
  classical
  constructor
  · rintro h X ⟨a, ha⟩ hX
    obtain ⟨b, hb⟩ : ∃ b, b ∉ X := by
      by_contra hcon
      push Not at hcon
      exact hX (Finset.eq_univ_iff_forall.2 hcon)
    exact exit_of_reaches (h a b) ha hb
  · intro h a b
    by_contra hab
    obtain ⟨e, he, h1, h2⟩ := h (Finset.univ.filter fun c ↦ Reaches G o S a c)
      ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      (fun hu ↦ hab (by simpa using Finset.eq_univ_iff_forall.1 hu b))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 (Relation.ReflTransGen.tail h1 ⟨e, he, rfl, rfl⟩)

theorem strongExitStatement : StrongExitStatement.{u, v} := by
  intro V E _ _ _ _ G o
  refine ⟨?_, fun e ↦ ?_⟩
  · have h := reaches_iff_exit G o ∅
    simp only [Set.mem_empty_iff_false, not_false_eq_true, true_and] at h
    exact h
  · have h := reaches_iff_exit G o {e}
    simp only [Set.mem_singleton_iff] at h
    exact h

theorem deletableStatement : DeletableStatement.{u, v} := by
  intro V E _ _ _ _ G o hs e
  obtain ⟨hstrong, hdel⟩ := strongExitStatement V E G o
  refine ⟨?_, fun h ↦ h _ _, fun h a b ↦ ?_⟩
  · rw [hdel e]
    constructor
    · rintro h ⟨X, hX, honly⟩
      obtain ⟨e', hne, he'⟩ := h X ⟨_, hX.1⟩ (fun hu ↦ hX.2 (by rw [hu]; exact Finset.mem_univ _))
      exact hne (honly e' he')
    · intro h X hX hX'
      by_contra hcon
      push Not at hcon
      obtain ⟨f, hf⟩ := hstrong.1 hs X hX hX'
      have hfe : ∀ e', IsExit G o X e' → e' = e := fun e' he' ↦ by
        by_contra hne
        exact hcon e' hne he'
      exact h ⟨X, hfe f hf ▸ hf, hfe⟩
  · have hab := hs a b
    unfold Reaches at hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      obtain ⟨f, -, h1, h2⟩ := hcd
      by_cases hfe : f = e
      · subst hfe
        rw [h1, h2] at h
        exact Relation.ReflTransGen.trans ih h
      · exact Relation.ReflTransGen.tail ih ⟨f, by simpa using hfe, h1, h2⟩

section Cycle

variable [DecidableEq V] [DecidableEq E]

/-- If the vertices of a nonempty set `X` are attached to different edges inside `X`, then `X`
contains a cycle. -/
theorem hasCycle_of_label (G : LoopMultigraph V E) (X : Finset V) (hX : X.Nonempty) (g : E → V)
    (h : ∀ y ∈ X, ∃ e, g e = y ∧ Inside G X e) : HasCycle G X := by
  refine Forest.pigeonStatement V E G Finset.univ X hX ?_
  unfold insideCard
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter (Inside G X)).image g) ?_)
    Finset.card_image_le
  intro y hy
  obtain ⟨e, he, hin⟩ := h y hy
  exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hin⟩, he⟩

omit [DecidableEq V] [DecidableEq E] in
/-- An edge is inside `X` if its tail and its head are in `X`. -/
theorem inside_of {G : LoopMultigraph V E} {o : Orientation E} {X : Finset V} {e : E}
    (h1 : tail G o e ∈ X) (h2 : head G o e ∈ X) : Inside G X e := by
  unfold tail at h1
  unfold head at h2
  obtain h | h : o e = 0 ∨ o e = 1 := by omega
  · rw [h] at h1 h2
    exact ⟨h1, h2⟩
  · rw [h] at h1 h2
    exact ⟨h2, h1⟩

end Cycle

theorem cyclicExitStatement : CyclicExitStatement.{u, v} := by
  intro V E _ _ _ _ G o hs e X hloc honly
  obtain ⟨⟨e₁, hne₁, ht₁⟩, e₂, hne₂, hh₂⟩ := hloc
  obtain ⟨⟨htX, hhX⟩, huniq⟩ := honly
  constructor
  · refine hasCycle_of_label G X ⟨_, htX⟩ (tail G o) fun y hy ↦ ?_
    have key : ∃ f, f ≠ e ∧ tail G o f = y := by
      by_cases hyu : y = tail G o e
      · exact ⟨e₁, hne₁, ht₁.trans hyu.symm⟩
      · obtain h | ⟨c, ⟨f, -, h1, -⟩, -⟩ := Relation.ReflTransGen.cases_head (hs y (tail G o e))
        · exact absurd h hyu
        · exact ⟨f, fun hfe ↦ hyu (by rw [← h1, hfe]), h1⟩
    obtain ⟨f, hfe, hf⟩ := key
    have hfX : tail G o f ∈ X := by rw [hf]; exact hy
    refine ⟨f, hf, inside_of hfX ?_⟩
    by_contra hcon
    exact hfe (huniq f ⟨hfX, hcon⟩)
  · refine hasCycle_of_label G Xᶜ ⟨_, Finset.mem_compl.2 hhX⟩ (head G o) fun y hy ↦ ?_
    have key : ∃ f, f ≠ e ∧ head G o f = y := by
      by_cases hyv : y = head G o e
      · exact ⟨e₂, hne₂, hh₂.trans hyv.symm⟩
      · obtain h | ⟨c, -, ⟨f, -, -, h2⟩⟩ := Relation.ReflTransGen.cases_tail (hs (head G o e) y)
        · exact absurd h hyv
        · exact ⟨f, fun hfe ↦ hyv (by rw [← h2, hfe]), h2⟩
    obtain ⟨f, hfe, hf⟩ := key
    have hfX : head G o f ∈ Xᶜ := by rw [hf]; exact hy
    refine ⟨f, hf, inside_of (o := o) (Finset.mem_compl.2 fun hcon ↦ ?_) hfX⟩
    exact hfe (huniq f ⟨hcon, Finset.mem_compl.1 hfX⟩)

theorem lowerStatement : LowerStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg hne o hs
  by_contra hcon
  push Not at hcon
  obtain ⟨v⟩ := hne
  have hcard : Fintype.card V ≠ 1 := by
    intro h1
    have h := FiveFlowOddness.Fact.sum_degree G
    simp only [hdeg, Finset.sum_const, Finset.card_univ, h1, smul_eq_mul] at h
    omega
  have hv : ({v} : Finset V) ≠ Finset.univ := by
    intro h
    exact hcard (by rw [← Finset.card_univ, ← h, Finset.card_singleton])
  have hv' : ({v} : Finset V)ᶜ.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    exact fun h ↦ hv ((Finset.compl_eq_empty_iff _).1 h)
  have hv'' : ({v} : Finset V)ᶜ ≠ Finset.univ := fun h ↦
    (Finset.mem_compl.1 (h ▸ Finset.mem_univ v)) (Finset.mem_singleton_self v)
  obtain ⟨hstrong, hdel⟩ := strongExitStatement V E G o
  obtain ⟨f₁, hf₁⟩ := hstrong.1 hs {v} ⟨v, Finset.mem_singleton_self v⟩ hv
  obtain ⟨f₂, hf, hf₂⟩ := (hdel f₁).1 (hcon f₁) {v} ⟨v, Finset.mem_singleton_self v⟩ hv
  obtain ⟨g₁, hg₁⟩ := hstrong.1 hs {v}ᶜ hv' hv''
  obtain ⟨g₂, hg, hg₂⟩ := (hdel g₁).1 (hcon g₁) {v}ᶜ hv' hv''
  simp only [IsExit, Finset.mem_compl, Finset.mem_singleton, not_not] at hf₁ hf₂ hg₁ hg₂
  have hfg : ∀ f g, tail G o f = v → tail G o g ≠ v → f ≠ g := fun f g h1 h2 h ↦ h2 (h ▸ h1)
  let s : Finset (HalfEdge E) :=
    {(f₁, o f₁), (f₂, o f₂), (g₁, Fin.rev (o g₁)), (g₂, Fin.rev (o g₂))}
  have hs4 : s.card = 4 := by
    refine Finset.card_eq_succ.2 ⟨_, _, ?_, rfl, Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
      exact ⟨fun h ↦ absurd h.symm hf, fun h ↦ absurd h (hfg _ _ hf₁.1 hg₁.1),
        fun h ↦ absurd h (hfg _ _ hf₁.1 hg₂.1)⟩
    · exact fun h ↦ hfg _ _ hf₂.1 hg₁.1 (congrArg Prod.fst h)
    · exact fun h ↦ hfg _ _ hf₂.1 hg₂.1 (congrArg Prod.fst h)
    · exact fun h ↦ hg (congrArg Prod.fst h).symm
  have hle : s.card ≤ G.degree v := by
    unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
    rw [Fintype.card_subtype]
    refine Finset.card_le_card fun h hh ↦ ?_
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hh
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases hh with rfl | rfl | rfl | rfl
    · exact hf₁.1
    · exact hf₂.1
    · exact hg₁.2
    · exact hg₂.2
  rw [hs4, hdeg v] at hle
  omega

end FOrient
end FrankPermutation
end GraphPuzzles
