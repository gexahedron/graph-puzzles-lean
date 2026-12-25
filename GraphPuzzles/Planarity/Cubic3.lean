module

public import GraphPuzzles.Planarity.Cubic

@[expose] public section

/-!
# 3-edge-connected cubic graphs are 3-connected

For cubic graphs vertex- and edge-connectivity agree.  If `{s, t}` separated `a` from `b`, let
`C`, `D` be the components of `a` and `b` in `G − {s, t}`, and `x_r`, `y_r` the numbers of edges
from `r ∈ {s, t}` to `C`, `D`.  The four cuts `∂C`, `∂D`, `∂(C + s)`, `∂(C + t)` have at least
three edges each, while `|∂C| ≤ x_s + x_t`, `|∂D| ≤ y_s + y_t`, `|∂(C + s)| ≤ x_t + 3 − x_s`,
`|∂(C + t)| ≤ x_s + 3 − x_t` and `x_r + y_r ≤ 3`; these inequalities are inconsistent.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- 3-edge-connected: deleting any two edges leaves `G` connected (colouring form, as
`IsConnected` and `IsBridgeless` in `GraphPuzzles/Graph`). -/
def IsThreeEdgeConnected (G : LoopMultigraph V E) : Prop :=
  ∀ e f : E, ∀ c : V → Bool, (∀ g, g ≠ e → g ≠ f → c (G.endAt g 0) = c (G.endAt g 1)) →
    ∀ u w, c u = c w

open Classical in
/-- The edges with exactly one end in `X`. -/
noncomputable def cutSet (G : LoopMultigraph V E) (X : V → Prop) : Finset E :=
  Finset.univ.filter fun e ↦ ¬ (X (G.endAt e 0) ↔ X (G.endAt e 1))

/-- A proper nonempty vertex set of a 3-edge-connected multigraph has at least three cut
edges. -/
theorem three_le_card_cutSet (h3 : IsThreeEdgeConnected G) (e₀ : E) (X : V → Prop) {a b : V}
    (ha : X a) (hb : ¬ X b) : 3 ≤ (cutSet G X).card := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨e, f, hef⟩ : ∃ e f, ∀ g ∈ cutSet G X, g = e ∨ g = f := by
    rcases Nat.lt_or_ge (cutSet G X).card 2 with h | h
    · rcases Nat.lt_or_ge (cutSet G X).card 1 with h' | h'
      · have : cutSet G X = ∅ := Finset.card_eq_zero.mp (by omega)
        exact ⟨e₀, e₀, fun g hg ↦ by rw [this] at hg; simp at hg⟩
      · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (show (cutSet G X).card = 1 by omega)
        exact ⟨e, e, fun g hg ↦ by rw [he] at hg; simp at hg; exact Or.inl hg⟩
    · obtain ⟨e, f, -, hef⟩ := Finset.card_eq_two.mp (show (cutSet G X).card = 2 by omega)
      exact ⟨e, f, fun g hg ↦ by rw [hef] at hg; simpa using hg⟩
  have := h3 e f (fun v ↦ decide (X v)) (fun g hge hgf ↦ by
    have hg : g ∉ cutSet G X := fun h ↦ (hef g h).elim hge hgf
    simp only [cutSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hg
    simp only [decide_eq_decide]
    exact hg) a b
  simp [ha, hb] at this

/-- Cut edges are counted by half-edges. -/
theorem card_cutSet_le (X : V → Prop) (A : Finset (HalfEdge E))
    (hA : ∀ e i, X (G.endAt e i) → ¬ X (G.endAt e (Fin.rev i)) → (e, i) ∈ A ∨ (e, Fin.rev i) ∈ A) :
    (cutSet G X).card ≤ A.card := by
  classical
  refine le_trans (Finset.card_le_card (t := A.image Prod.fst) fun e he ↦ ?_)
    Finset.card_image_le
  simp only [cutSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
  have key : ∃ i, X (G.endAt e i) ∧ ¬ X (G.endAt e (Fin.rev i)) := by
    by_cases h0 : X (G.endAt e 0)
    · exact ⟨0, h0, fun h1 ↦ he ⟨fun _ ↦ h1, fun _ ↦ h0⟩⟩
    · exact ⟨1, by tauto, h0⟩
  obtain ⟨i, hi, hi'⟩ := key
  rcases hA e i hi hi' with h | h
  · exact Finset.mem_image.mpr ⟨_, h, rfl⟩
  · exact Finset.mem_image.mpr ⟨_, h, rfl⟩

open Classical in
/-- Half-edges at `r` whose other end satisfies `X`. -/
noncomputable def dartsTo (G : LoopMultigraph V E) (r : V) (X : V → Prop) :
    Finset (HalfEdge E) :=
  Finset.univ.filter fun d ↦ G.vertex d = r ∧ X (G.vertex (endFlip E d))

theorem card_dartsTo_add_le (hcub : ∀ v, G.degree v = 3) (r : V) (X Y : V → Prop)
    (hXY : ∀ v, X v → ¬ Y v) : (dartsTo G r X).card + (dartsTo G r Y).card ≤ 3 := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · have h : (Finset.univ.filter fun d : HalfEdge E ↦ G.vertex d = r).card = 3 := by
      rw [← hcub r]
      unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
      rw [Fintype.card_subtype]
    rw [← h]
    refine Finset.card_le_card fun d hd ↦ ?_
    simp only [dartsTo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rcases hd with h | h
    · exact h.1
    · exact h.1
  · rw [Finset.disjoint_left]
    intro d hd hd'
    simp only [dartsTo, Finset.mem_filter, Finset.mem_univ, true_and] at hd hd'
    exact hXY _ hd.2 hd'.2

/-- **Cubic graphs.** A simple 3-edge-connected cubic multigraph is 3-connected. -/
theorem isThreeConnected_of_cubic [Nonempty V] (hcub : ∀ v, G.degree v = 3) (hs : IsSimple G)
    (h3 : IsThreeEdgeConnected G) : IsThreeConnected G := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨⟨d₀, -⟩⟩ : Nonempty (G.halfEdgesAt v₀) :=
    Fintype.card_pos_iff.mp (by rw [show Fintype.card _ = G.degree v₀ from rfl, hcub]; omega)
  set e₀ := d₀.1
  refine ⟨?_, fun s t a b ha hb ↦ ?_⟩
  · -- a vertex and its three neighbours
    have hinj : Function.Injective fun o : Option (G.halfEdgesAt v₀) ↦
        o.elim v₀ fun d ↦ G.vertex (endFlip E d.1) := by
      have hloop : ∀ d : G.halfEdgesAt v₀, G.vertex (endFlip E d.1) ≠ v₀ := by
        rintro ⟨⟨f, k⟩, hd⟩ h
        apply hs.1 f
        change G.endAt f k = v₀ at hd
        change G.endAt f (Fin.rev k) = v₀ at h
        fin_cases k
        · exact hd.trans h.symm
        · exact h.trans hd.symm
      rintro (_ | ⟨⟨f, k⟩, hd⟩) (_ | ⟨⟨f', k'⟩, hd'⟩) h
      · rfl
      · exact absurd h.symm (hloop _)
      · exact absurd h (hloop _)
      · change G.endAt f (Fin.rev k) = G.endAt f' (Fin.rev k') at h
        change G.endAt f k = v₀ at hd
        change G.endAt f' k' = v₀ at hd'
        have hff : f = f' := hs.2 f f' k k' (hd.trans hd'.symm) h
        subst hff
        have hkk : k = k' := by
          by_contra hkk
          have : k' = Fin.rev k := by
            revert hkk; generalize k = k; generalize k' = k'
            fin_cases k <;> fin_cases k' <;> simp
          subst this
          apply hs.1 f
          fin_cases k
          · exact hd.trans hd'.symm
          · exact hd'.trans hd.symm
        subst hkk
        rfl
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_option, show Fintype.card (G.halfEdgesAt v₀) = G.degree v₀ from rfl,
      hcub] at this
    omega
  · by_contra hab
    set T : V → Prop := fun x ↦ x = s ∨ x = t with hT
    set C : V → Prop := fun x ↦ ¬ T x ∧ EqvGen (AdjAvoid G T) a x with hC
    set D : V → Prop := fun x ↦ ¬ T x ∧ EqvGen (AdjAvoid G T) b x with hD
    have hCD : ∀ x, C x → ¬ D x := fun x hx hx' ↦
      hab (hx.2.trans _ _ _ (EqvGen.symm _ _ hx'.2))
    have hCa : C a := ⟨ha, EqvGen.refl _⟩
    have hDb : D b := ⟨hb, EqvGen.refl _⟩
    have hCb : ¬ C b := fun h ↦ hab h.2
    have hDa : ¬ D a := fun h ↦ hab (EqvGen.symm _ _ h.2)
    -- a component is closed under steps avoiding `T`
    have hstep : ∀ (c : V) (e : E) (i : Fin 2), ¬ T (G.endAt e i) →
        EqvGen (AdjAvoid G T) c (G.endAt e i) → ¬ T (G.endAt e (Fin.rev i)) →
        EqvGen (AdjAvoid G T) c (G.endAt e (Fin.rev i)) := by
      intro c e i h1 h2 h3'
      fin_cases i
      · exact h2.trans _ _ _ (EqvGen.rel _ _ ⟨e, ⟨h1, h3'⟩, rfl, rfl⟩)
      · exact h2.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ ⟨e, ⟨h3', h1⟩, rfl, rfl⟩))
    have hout : ∀ (c : V) (e : E) (i : Fin 2), ¬ T (G.endAt e i) →
        EqvGen (AdjAvoid G T) c (G.endAt e i) →
        ¬ (¬ T (G.endAt e (Fin.rev i)) ∧ EqvGen (AdjAvoid G T) c (G.endAt e (Fin.rev i))) →
        T (G.endAt e (Fin.rev i)) := by
      intro c e i h1 h2 h3'
      by_contra h4
      exact h3' ⟨h4, hstep c e i h1 h2 h4⟩
    have hflip : ∀ (e : E) (i : Fin 2), endFlip E (e, Fin.rev i) = (e, i) := by
      intro e i; simp
    have hmem : ∀ (r : V) (X : V → Prop) (e : E) (i : Fin 2), G.endAt e i = r →
        X (G.endAt e (Fin.rev i)) → (e, i) ∈ dartsTo G r X := by
      intro r X e i h1 h2
      simp only [dartsTo, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, h2⟩
    have hmem' : ∀ (r : V) (X : V → Prop) (e : E) (i : Fin 2), G.endAt e (Fin.rev i) = r →
        X (G.endAt e i) → (e, Fin.rev i) ∈ dartsTo G r X := by
      intro r X e i h1 h2
      simp only [dartsTo, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h1, ?_⟩
      rw [hflip]; exact h2
    -- the four cuts
    have cC := three_le_card_cutSet h3 e₀ C hCa hCb
    have cD := three_le_card_cutSet h3 e₀ D hDb hDa
    have cCs := three_le_card_cutSet h3 e₀ (fun x ↦ C x ∨ x = s) (Or.inl hCa)
      (by rintro (h | h); exact hCb h; exact hb (Or.inl h))
    have cCt := three_le_card_cutSet h3 e₀ (fun x ↦ C x ∨ x = t) (Or.inl hCa)
      (by rintro (h | h); exact hCb h; exact hb (Or.inr h))
    have bC : (cutSet G C).card ≤ (dartsTo G s C ∪ dartsTo G t C).card := by
      refine card_cutSet_le C _ fun e i h1 h2 ↦ Or.inr ?_
      rcases hout a e i h1.1 h1.2 h2 with h | h
      · exact Finset.mem_union_left _ (hmem' s C e i h h1)
      · exact Finset.mem_union_right _ (hmem' t C e i h h1)
    have bD : (cutSet G D).card ≤ (dartsTo G s D ∪ dartsTo G t D).card := by
      refine card_cutSet_le D _ fun e i h1 h2 ↦ Or.inr ?_
      rcases hout b e i h1.1 h1.2 h2 with h | h
      · exact Finset.mem_union_left _ (hmem' s D e i h h1)
      · exact Finset.mem_union_right _ (hmem' t D e i h h1)
    have bCs : (cutSet G fun x ↦ C x ∨ x = s).card ≤
        (dartsTo G t C ∪ dartsTo G s fun x ↦ ¬ (C x ∨ x = s)).card := by
      refine card_cutSet_le _ _ fun e i h1 h2 ↦ ?_
      rcases h1 with h1 | h1
      · refine Or.inr (Finset.mem_union_left _ (hmem' t C e i ?_ h1))
        rcases hout a e i h1.1 h1.2 (fun h ↦ h2 (Or.inl h)) with h | h
        · exact absurd (Or.inr h) h2
        · exact h
      · exact Or.inl (Finset.mem_union_right _ (hmem s _ e i h1 h2))
    have bCt : (cutSet G fun x ↦ C x ∨ x = t).card ≤
        (dartsTo G s C ∪ dartsTo G t fun x ↦ ¬ (C x ∨ x = t)).card := by
      refine card_cutSet_le _ _ fun e i h1 h2 ↦ ?_
      rcases h1 with h1 | h1
      · refine Or.inr (Finset.mem_union_left _ (hmem' s C e i ?_ h1))
        rcases hout a e i h1.1 h1.2 (fun h ↦ h2 (Or.inl h)) with h | h
        · exact h
        · exact absurd (Or.inr h) h2
      · exact Or.inl (Finset.mem_union_right _ (hmem t _ e i h1 h2))
    have u1 := Finset.card_union_le (dartsTo G s C) (dartsTo G t C)
    have u2 := Finset.card_union_le (dartsTo G s D) (dartsTo G t D)
    have u3 := Finset.card_union_le (dartsTo G t C) (dartsTo G s fun x ↦ ¬ (C x ∨ x = s))
    have u4 := Finset.card_union_le (dartsTo G s C) (dartsTo G t fun x ↦ ¬ (C x ∨ x = t))
    have k1 := card_dartsTo_add_le hcub s C D hCD
    have k2 := card_dartsTo_add_le hcub t C D hCD
    have k3 := card_dartsTo_add_le hcub s C (fun x ↦ ¬ (C x ∨ x = s)) fun x h h' ↦ h' (Or.inl h)
    have k4 := card_dartsTo_add_le hcub t C (fun x ↦ ¬ (C x ∨ x = t)) fun x h h' ↦ h' (Or.inl h)
    omega

end GraphPuzzles.Planarity
