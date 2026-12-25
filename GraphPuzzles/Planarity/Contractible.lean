module

public import GraphPuzzles.Planarity.Lift
public import GraphPuzzles.Planarity.Arrange

@[expose] public section

/-!
# Contractible edges

**Lemma** (Diestel, *Graph Theory*, Lemma 3.2.1; Thomassen 1980).  Every 3-connected graph with
more than four vertices has an edge `e` such that `G / e` is 3-connected.

Diestel's proof: otherwise every edge `xy` lies in a separating triple `{x, y, z}`; choose one
with a smallest component `C` of `G − {x, y, z}`, a neighbour `v` of `z` in `C`, and a separating
triple `{z, v, w}`; some component `D` of `G − {z, v, w}` avoids `x` and `y`, and `D ⊊ C`.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

theorem eqvGen_closed_iff {α : Type*} {r : α → α → Prop} (P : α → Prop)
    (hP : ∀ a b, r a b → (P a ↔ P b)) {a b : α} (h : EqvGen r a b) : P a ↔ P b := by
  induction h with
  | rel x y hxy => exact hP x y hxy
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

theorem eqvGen_avoid_not {T : V → Prop} {a b : V} (h : EqvGen (AdjAvoid G T) a b) (ha : ¬ T a) :
    ¬ T b :=
  (eqvGen_closed_iff (fun u ↦ ¬ T u) (fun _ _ huv ↦ iff_of_true huv.not_left huv.not_right) h).mp
    ha

theorem mergeVertex_val {e : E} {he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0)}
    (p : {x // x ≠ G.endAt e (Fin.rev 0)}) : mergeVertex he p.1 = p := by
  unfold mergeVertex; rw [dite_eq_right p.2]

/-- Paths of `G` avoiding `T` map to paths of `G / e` avoiding `T'`. -/
theorem eqvGen_contract {e : E} (he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0)) {T : V → Prop}
    {T' : {x // x ≠ G.endAt e (Fin.rev 0)} → Prop}
    (hT : ∀ g, ¬ T g → ¬ T' (mergeVertex he g)) {a b : V} (h : EqvGen (AdjAvoid G T) a b) :
    EqvGen (AdjAvoid (contract G e 0 he) T') (mergeVertex he a) (mergeVertex he b) := by
  refine eqvGen_map (mergeVertex he) (fun u u' huu' ↦ ?_) h
  obtain ⟨g, ⟨h0, h1⟩, rfl, rfl⟩ := huu'
  by_cases hg : g = e
  · subst hg
    have : mergeVertex he (G.endAt g 0) = mergeVertex he (G.endAt g 1) :=
      (mergeVertex_eq_iff he _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rw [this]
    exact EqvGen.refl _
  · exact EqvGen.rel _ _ ⟨⟨g, hg⟩, ⟨hT _ h0, hT _ h1⟩, rfl, rfl⟩

/-- The vertex set `{x, y, z}`. -/
def triple (G : LoopMultigraph V E) (e : E) (z : V) (u : V) : Prop :=
  u = G.endAt e 0 ∨ u = G.endAt e 1 ∨ u = z

/-- A separating triple: `e` is not a loop, `z` is not an end of `e`, and `c` is a vertex of
`G − {x, y, z}` not connected to some other vertex there. -/
def SepTriple (G : LoopMultigraph V E) (e : E) (z c : V) : Prop :=
  G.endAt e 0 ≠ G.endAt e 1 ∧ z ≠ G.endAt e 0 ∧ z ≠ G.endAt e 1 ∧ ¬ triple G e z c ∧
    ∃ d, ¬ triple G e z d ∧ ¬ EqvGen (AdjAvoid G (triple G e z)) c d

open Classical in
/-- The component of `c` in `G − {x, y, z}`. -/
noncomputable def tripleComp (G : LoopMultigraph V E) (e : E) (z c : V) : Finset V :=
  Finset.univ.filter fun u ↦ ¬ triple G e z u ∧ EqvGen (AdjAvoid G (triple G e z)) c u

theorem mem_tripleComp {e : E} {z c u : V} :
    u ∈ tripleComp G e z c ↔ ¬ triple G e z u ∧ EqvGen (AdjAvoid G (triple G e z)) c u := by
  classical
  simp [tripleComp]

/-- If `G / e` is not 3-connected (and `G` is), then `e` lies in a separating triple. -/
theorem exists_sepTriple (hG : IsThreeConnected G) (h4 : 4 < Fintype.card V) {e : E}
    (he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0))
    (hnot : ¬ IsThreeConnected (contract G e 0 he)) : ∃ z c, SepTriple G e z c := by
  classical
  have hcard : 3 < Fintype.card {z // z ≠ G.endAt e (Fin.rev 0)} := by
    have h1 := Fintype.card_subtype_compl (fun z : V ↦ z = G.endAt e (Fin.rev 0))
    simp only [Fintype.card_subtype_eq] at h1
    rw [show Fintype.card {z // z ≠ G.endAt e (Fin.rev 0)} = Fintype.card V - 1 from h1]
    omega
  unfold IsThreeConnected at hnot
  push Not at hnot
  obtain ⟨s, t, hst⟩ := hnot hcard
  unfold ConnectedAvoid at hst
  push Not at hst
  obtain ⟨a', b', ha', hb', hab'⟩ := hst
  replace ha' : ¬ (a' = s ∨ a' = t) := fun h ↦ h.elim ha'.1 ha'.2
  replace hb' : ¬ (b' = s ∨ b' = t) := fun h ↦ h.elim hb'.1 hb'.2
  set vM : {z // z ≠ G.endAt e (Fin.rev 0)} := ⟨G.endAt e 0, he⟩ with hvM
  have hmv : ∀ g, mergeVertex he g = vM ↔ g = G.endAt e 0 ∨ g = G.endAt e (Fin.rev 0) := by
    intro g
    unfold mergeVertex
    by_cases hg : g = G.endAt e (Fin.rev 0)
    · simp [hg, hvM]
    · rw [dite_eq_right hg, hvM]
      simp only [Subtype.mk.injEq]
      exact ⟨Or.inl, fun h ↦ h.resolve_right hg⟩
  have hmne : ∀ g (p : {z // z ≠ G.endAt e (Fin.rev 0)}), p ≠ vM → mergeVertex he g = p →
      g = p.1 := by
    intro g p hp h
    have : mergeVertex he g ≠ vM := h ▸ hp
    unfold mergeVertex at this h
    by_cases hg : g = G.endAt e (Fin.rev 0)
    · rw [dite_eq_left hg] at this; exact absurd rfl this
    · rw [dite_eq_right hg] at h; rw [← h]
  -- the merged vertex is one of `s`, `t`
  have hval : ∀ p : {z // z ≠ G.endAt e (Fin.rev 0)}, p ≠ vM →
      p.1 ≠ G.endAt e 0 ∧ p.1 ≠ G.endAt e (Fin.rev 0) := fun p hp ↦
    ⟨fun h ↦ hp (Subtype.ext h), p.2⟩
  by_cases hs : s = vM <;> by_cases ht : t = vM
  · -- `{x, y}` would separate `G`
    exfalso
    have ha1 := hval a' (by rintro rfl; exact ha' (Or.inl hs.symm))
    have hb1 := hval b' (by rintro rfl; exact hb' (Or.inl hs.symm))
    have := eqvGen_contract he (T' := fun z ↦ z = s ∨ z = t)
      (fun g hg h ↦ hg ((hmv g).mp (by rcases h with h | h <;> [rw [h, hs]; rw [h, ht]])))
      (hG.2 (G.endAt e 0) (G.endAt e (Fin.rev 0)) a'.1 b'.1 (by tauto) (by tauto))
    rw [mergeVertex_val, mergeVertex_val] at this
    exact hab' this
  · -- `z = t`
    have ht1 := hval t ht
    have ha1 := hval a' (by rintro rfl; exact ha' (Or.inl hs.symm))
    have hb1 := hval b' (by rintro rfl; exact hb' (Or.inl hs.symm))
    refine ⟨t.1, a'.1, he, ht1.1, ht1.2, ?_, b'.1, ?_, fun hc ↦ hab' ?_⟩
    · rintro (h | h | h)
      · exact ha1.1 h
      · exact ha1.2 h
      · exact ha' (Or.inr (Subtype.ext h))
    · rintro (h | h | h)
      · exact hb1.1 h
      · exact hb1.2 h
      · exact hb' (Or.inr (Subtype.ext h))
    · have := eqvGen_contract he (T' := fun z ↦ z = s ∨ z = t) (fun g hg h ↦ ?_) hc
      · rwa [mergeVertex_val, mergeVertex_val] at this
      · rcases h with h | h
        · rw [hs] at h
          rcases (hmv g).mp h with h' | h'
          · exact hg (Or.inl h')
          · exact hg (Or.inr (Or.inl h'))
        · exact hg (Or.inr (Or.inr (hmne g t ht h)))
  · -- `z = s`
    have hs1 := hval s hs
    have ha1 := hval a' (by rintro rfl; exact ha' (Or.inr ht.symm))
    have hb1 := hval b' (by rintro rfl; exact hb' (Or.inr ht.symm))
    refine ⟨s.1, a'.1, he, hs1.1, hs1.2, ?_, b'.1, ?_, fun hc ↦ hab' ?_⟩
    · rintro (h | h | h)
      · exact ha1.1 h
      · exact ha1.2 h
      · exact ha' (Or.inl (Subtype.ext h))
    · rintro (h | h | h)
      · exact hb1.1 h
      · exact hb1.2 h
      · exact hb' (Or.inl (Subtype.ext h))
    · have := eqvGen_contract he (T' := fun z ↦ z = s ∨ z = t) (fun g hg h ↦ ?_) hc
      · rwa [mergeVertex_val, mergeVertex_val] at this
      · rcases h with h | h
        · exact hg (Or.inr (Or.inr (hmne g s hs h)))
        · rw [ht] at h
          rcases (hmv g).mp h with h' | h'
          · exact hg (Or.inl h')
          · exact hg (Or.inr (Or.inl h'))
  · -- `s`, `t` are vertices of `G`
    exfalso
    have hs1 := hval s hs
    have ht1 := hval t ht
    have ha1 : a'.1 ≠ s.1 ∧ a'.1 ≠ t.1 := ⟨fun h ↦ ha' (Or.inl (Subtype.ext h)),
      fun h ↦ ha' (Or.inr (Subtype.ext h))⟩
    have hb1 : b'.1 ≠ s.1 ∧ b'.1 ≠ t.1 := ⟨fun h ↦ hb' (Or.inl (Subtype.ext h)),
      fun h ↦ hb' (Or.inr (Subtype.ext h))⟩
    have := eqvGen_contract he (T' := fun z ↦ z = s ∨ z = t) (fun g hg h ↦ ?_)
      (hG.2 s.1 t.1 a'.1 b'.1 (by tauto) (by tauto))
    · rw [mergeVertex_val, mergeVertex_val] at this
      exact hab' this
    · rcases h with h | h
      · exact hg (Or.inl (hmne g s hs h))
      · exact hg (Or.inr (hmne g t ht h))

open Classical in
/-- **Contractible edges** (Diestel, Lemma 3.2.1). -/
theorem exists_contractible (hG : IsThreeConnected G) (h4 : 4 < Fintype.card V) :
    ∃ e, ∃ he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0), IsThreeConnected (contract G e 0 he) := by
  by_contra hno
  push Not at hno
  have hsep : ∀ e, G.endAt e 0 ≠ G.endAt e 1 → ∃ z c, SepTriple G e z c :=
    fun e he ↦ exists_sepTriple hG h4 he (hno e he)
  -- some edge is not a loop
  obtain ⟨e₀, he₀⟩ : ∃ e, G.endAt e 0 ≠ G.endAt e 1 := by
    obtain ⟨u, w, t, huw, hut, hwt⟩ : ∃ u w t : V, u ≠ w ∧ u ≠ t ∧ w ≠ t := by
      have h3 : 2 < Fintype.card V := by omega
      obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨w, hw⟩ : ∃ w, w ≠ u := by
        by_contra h; push Not at h
        have := Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
        omega
      obtain ⟨t, htu, htw⟩ : ∃ t, t ≠ u ∧ t ≠ w := by
        by_contra hno'
        push Not at hno'
        have hsub : (Finset.univ : Finset V) ⊆ {u, w} := fun t _ ↦ by
          by_cases h : t = u
          · simp [h]
          · simp [hno' t h]
        have := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [Finset.card_univ] at this
        omega
      exact ⟨u, w, t, Ne.symm hw, Ne.symm htu, Ne.symm htw⟩
    obtain ⟨p, q, hpq, hne⟩ := exists_step_of_eqvGen
      (hG.2 t t u w (by tauto) (by tauto)) huw
    obtain ⟨f, -, rfl, rfl⟩ := hpq
    exact ⟨f, hne⟩
  obtain ⟨z₀, c₀, h₀⟩ := hsep e₀ he₀
  have hex : ∃ n, ∃ e z c, SepTriple G e z c ∧ (tripleComp G e z c).card = n :=
    ⟨_, e₀, z₀, c₀, h₀, rfl⟩
  obtain ⟨e, z, c, hsepC, hcard⟩ := Nat.find_spec hex
  have hmin := fun n hn ↦ Nat.find_min hex (m := n) hn
  set T := triple G e z with hT
  set C := tripleComp G e z c with hC
  obtain ⟨hexy, hzx, hzy, hcT, d₀, hd₀T, hcd₀⟩ := hsepC
  have hCclosed : ∀ u u', AdjAvoid G T u u' → (u ∈ C ↔ u' ∈ C) := by
    intro u u' huu'
    rw [hC, mem_tripleComp, mem_tripleComp]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨huu'.not_right, h.trans _ _ _ (EqvGen.rel _ _ huu')⟩,
      fun ⟨_, h⟩ ↦ ⟨huu'.not_left, h.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ huu'))⟩⟩
  have hcC : c ∈ C := by rw [hC, mem_tripleComp]; exact ⟨hcT, EqvGen.refl _⟩
  have hTz : T z := Or.inr (Or.inr rfl)
  have hTx : T (G.endAt e 0) := Or.inl rfl
  have hTy : T (G.endAt e 1) := Or.inr (Or.inl rfl)
  have hnotC : ∀ u, T u → u ∉ C := fun u hu h ↦ ((mem_tripleComp.mp h).1 hu)
  -- adjacency through an edge
  have adj_of : ∀ (S : V → Prop) (g : E) (p q : V), ¬ S p → ¬ S q →
      ((G.endAt g 0 = p ∧ G.endAt g 1 = q) ∨ (G.endAt g 0 = q ∧ G.endAt g 1 = p)) →
      AdjAvoid G S p q ∨ AdjAvoid G S q p := by
    rintro S g p q hp hq (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl ⟨g, ⟨h0 ▸ hp, h1 ▸ hq⟩, h0, h1⟩
    · exact Or.inr ⟨g, ⟨h0 ▸ hq, h1 ▸ hp⟩, h0, h1⟩
  -- `z` has a neighbour `v` in `C`
  obtain ⟨g, v, hvC, hgv⟩ : ∃ g v, v ∈ C ∧
      ((G.endAt g 0 = z ∧ G.endAt g 1 = v) ∨ (G.endAt g 0 = v ∧ G.endAt g 1 = z)) := by
    by_contra hnz
    push Not at hnz
    have hpath := hG.2 (G.endAt e 0) (G.endAt e 1) c z
      (fun h ↦ hcT (by rcases h with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]))
      (by rintro (h | h) <;> [exact hzx h; exact hzy h])
    have := (eqvGen_closed_iff (· ∈ C) (fun u u' huu' ↦ ?_) hpath).mp hcC
    · exact hnotC z hTz this
    · obtain ⟨f, ⟨h0, h1⟩, rfl, rfl⟩ := huu'
      by_cases hu : G.endAt f 0 = z
      · refine iff_of_false (hu ▸ hnotC z hTz) fun h ↦ ?_
        exact (hnz f _ h).1 hu rfl
      by_cases hu' : G.endAt f 1 = z
      · refine iff_of_false (fun h ↦ ?_) (hu' ▸ hnotC z hTz)
        exact (hnz f _ h).2 rfl hu'
      refine hCclosed _ _ ⟨f, ⟨?_, ?_⟩, rfl, rfl⟩
      · rintro (h | h | h)
        · exact h0 (Or.inl h)
        · exact h0 (Or.inr h)
        · exact hu h
      · rintro (h | h | h)
        · exact h1 (Or.inl h)
        · exact h1 (Or.inr h)
        · exact hu' h
  have hvT : ¬ T v := (mem_tripleComp.mp hvC).1
  have hzv : z ≠ v := fun h ↦ hvT (h ▸ hTz)
  have hg01 : G.endAt g 0 ≠ G.endAt g 1 := by
    rcases hgv with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]; exact hzv
    · rw [h0, h1]; exact Ne.symm hzv
  -- a separating triple `{z, v, w}`
  obtain ⟨w, c', -, hwg0, hwg1, hc'T, d', hd'T, hc'd'⟩ : ∃ w c', SepTriple G g w c' :=
    hsep g hg01
  set T' := triple G g w with hT'
  have hT'iff : ∀ u, T' u ↔ u = z ∨ u = v ∨ u = w := by
    intro u
    rw [hT', triple]
    rcases hgv with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> first | (rw [h0, h1]; done) | (rw [h0, h1]; tauto)
  have hwz : w ≠ z := by
    rcases hgv with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact h0 ▸ hwg0
    · exact h1 ▸ hwg1
  have hwv : w ≠ v := by
    rcases hgv with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact h1 ▸ hwg1
    · exact h0 ▸ hwg0
  -- a component `D` of `G − {z, v, w}` avoiding `x` and `y`
  obtain ⟨d, hdT, hdxy, d'', hd''T, hdd''⟩ : ∃ d, ¬ T' d ∧
      (∀ u, EqvGen (AdjAvoid G T') d u → u ≠ G.endAt e 0 ∧ u ≠ G.endAt e 1) ∧
      ∃ d'', ¬ T' d'' ∧ ¬ EqvGen (AdjAvoid G T') d d'' := by
    by_cases hc' : ∀ u, EqvGen (AdjAvoid G T') c' u → u ≠ G.endAt e 0 ∧ u ≠ G.endAt e 1
    · exact ⟨c', hc'T, hc', d', hd'T, hc'd'⟩
    by_cases hd' : ∀ u, EqvGen (AdjAvoid G T') d' u → u ≠ G.endAt e 0 ∧ u ≠ G.endAt e 1
    · exact ⟨d', hd'T, hd', c', hc'T, fun h ↦ hc'd' h.symm⟩
    exfalso
    push Not at hc' hd'
    obtain ⟨u₁, hu₁, hu₁xy⟩ := hc'
    obtain ⟨u₂, hu₂, hu₂xy⟩ := hd'
    replace hu₁xy : u₁ = G.endAt e 0 ∨ u₁ = G.endAt e 1 := by
      by_cases h : u₁ = G.endAt e 0
      · exact Or.inl h
      · exact Or.inr (hu₁xy h)
    replace hu₂xy : u₂ = G.endAt e 0 ∨ u₂ = G.endAt e 1 := by
      by_cases h : u₂ = G.endAt e 0
      · exact Or.inl h
      · exact Or.inr (hu₂xy h)
    have hxy : ∀ u₁ u₂, (u₁ = G.endAt e 0 ∨ u₁ = G.endAt e 1) →
        (u₂ = G.endAt e 0 ∨ u₂ = G.endAt e 1) → ¬ T' u₁ → ¬ T' u₂ →
        EqvGen (AdjAvoid G T') u₁ u₂ := by
      intro u₁ u₂ h1 h2 hn1 hn2
      have hx : ¬ T' (G.endAt e 0) ∧ ¬ T' (G.endAt e 1) → EqvGen (AdjAvoid G T')
          (G.endAt e 0) (G.endAt e 1) := fun ⟨h, h'⟩ ↦ EqvGen.rel _ _ ⟨e, ⟨h, h'⟩, rfl, rfl⟩
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact EqvGen.refl _
      · exact hx ⟨hn1, hn2⟩
      · exact (hx ⟨hn2, hn1⟩).symm
      · exact EqvGen.refl _
    by_cases hu₁₂ : u₁ = u₂
    · exact hc'd' (hu₁.trans _ _ _ (hu₁₂ ▸ hu₂.symm))
    · have := hxy u₁ u₂ hu₁xy (by
        rcases hu₁xy with h | h <;> rcases hu₂xy with h' | h'
        · exact absurd (h.trans h'.symm) hu₁₂
        · exact Or.inr h'
        · exact Or.inl h'
        · exact absurd (h.trans h'.symm) hu₁₂) (eqvGen_avoid_not hu₁ hc'T)
        (eqvGen_avoid_not hu₂ hd'T)
      exact hc'd' (hu₁.trans _ _ _ (this.trans _ _ _ hu₂.symm))
  set D := tripleComp G g w d with hD
  have hDclosed : ∀ u u', AdjAvoid G T' u u' → (u ∈ D ↔ u' ∈ D) := by
    intro u u' huu'
    rw [hD, mem_tripleComp, mem_tripleComp]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨huu'.not_right, h.trans _ _ _ (EqvGen.rel _ _ huu')⟩,
      fun ⟨_, h⟩ ↦ ⟨huu'.not_left, h.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ huu'))⟩⟩
  have hdD : d ∈ D := by rw [hD, mem_tripleComp]; exact ⟨hdT, EqvGen.refl _⟩
  have hvT' : T' v := (hT'iff v).mpr (Or.inr (Or.inl rfl))
  have hzT' : T' z := (hT'iff z).mpr (Or.inl rfl)
  have hvD : v ∉ D := fun h ↦ (mem_tripleComp.mp h).1 hvT'
  -- `v` has a neighbour `u` in `D`
  obtain ⟨h', u, huD, hhu⟩ : ∃ h' u, u ∈ D ∧
      ((G.endAt h' 0 = v ∧ G.endAt h' 1 = u) ∨ (G.endAt h' 0 = u ∧ G.endAt h' 1 = v)) := by
    by_contra hnv
    push Not at hnv
    have hpath := hG.2 z w d v
      (fun h ↦ hdT ((hT'iff d).mpr (by rcases h with h | h <;> tauto)))
      (by rintro (h | h) <;> [exact hzv.symm h; exact hwv.symm h])
    have := (eqvGen_closed_iff (· ∈ D) (fun u u' huu' ↦ ?_) hpath).mp hdD
    · exact hvD this
    · obtain ⟨f, ⟨h0, h1⟩, rfl, rfl⟩ := huu'
      by_cases hu : G.endAt f 0 = v
      · refine iff_of_false (hu ▸ hvD) fun h ↦ ?_
        exact (hnv f _ h).1 hu rfl
      by_cases hu' : G.endAt f 1 = v
      · refine iff_of_false (fun h ↦ ?_) (hu' ▸ hvD)
        exact (hnv f _ h).2 rfl hu'
      refine hDclosed _ _ ⟨f, ⟨?_, ?_⟩, rfl, rfl⟩
      · rw [hT'iff]; rintro (h | h | h)
        · exact h0 (Or.inl h)
        · exact hu h
        · exact h0 (Or.inr h)
      · rw [hT'iff]; rintro (h | h | h)
        · exact h1 (Or.inl h)
        · exact hu' h
        · exact h1 (Or.inr h)
  have huT' : ¬ T' u := (mem_tripleComp.mp huD).1
  have hDxy : ∀ u, u ∈ D → u ≠ G.endAt e 0 ∧ u ≠ G.endAt e 1 := fun u hu ↦
    hdxy u (mem_tripleComp.mp hu).2
  have hDT : ∀ u, u ∈ D → ¬ T u := by
    intro u hu
    obtain ⟨h1, h2⟩ := hDxy u hu
    have h3 : u ≠ z := fun h ↦ (mem_tripleComp.mp hu).1 (h ▸ hzT')
    rintro (h | h | h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
  -- `u ∈ C`
  have huC : u ∈ C := by
    rcases adj_of T h' v u hvT (hDT u huD) hhu with h | h
    · exact (hCclosed _ _ h).mp hvC
    · exact (hCclosed _ _ h).mpr hvC
  -- `D ⊆ C`
  have hDC : D ⊆ C := by
    intro u' hu'
    have hpath : EqvGen (AdjAvoid G T') u u' :=
      ((mem_tripleComp.mp huD).2.symm).trans _ _ _ (mem_tripleComp.mp hu').2
    have := (eqvGen_closed_iff (fun q ↦ q ∈ D → q ∈ C) (fun q q' hqq' ↦ ?_) hpath).mp
      (fun _ ↦ huC) hu'
    · exact this
    · by_cases hq : q ∈ D
      · have hq' : q' ∈ D := (hDclosed _ _ hqq').mp hq
        have hstep : AdjAvoid G T q q' := by
          obtain ⟨f, -, rfl, rfl⟩ := hqq'
          exact ⟨f, ⟨hDT _ hq, hDT _ hq'⟩, rfl, rfl⟩
        exact ⟨fun h _ ↦ (hCclosed _ _ hstep).mp (h hq), fun h _ ↦ (hCclosed _ _ hstep).mpr (h hq')⟩
      · have hq' : q' ∉ D := fun h ↦ hq ((hDclosed _ _ hqq').mpr h)
        exact iff_of_true (fun h ↦ absurd h hq) (fun h ↦ absurd h hq')
  have hlt : D.card < C.card :=
    Finset.card_lt_card ⟨hDC, fun h ↦ hvD (h hvC)⟩
  have hsepD : SepTriple G g w d := ⟨hg01, hwg0, hwg1, hdT, d'', hd''T, hdd''⟩
  exact hmin D.card (by rw [← hcard]; exact hlt) ⟨g, w, d, hsepD, rfl⟩

end GraphPuzzles.Planarity
