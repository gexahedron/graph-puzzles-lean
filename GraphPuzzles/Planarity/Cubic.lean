module

public import GraphPuzzles.Planarity.Sparse
public import GraphPuzzles.Planarity.Suppress

@[expose] public section

/-!
# Kuratowski for cubic graphs: the edge choice of gp5_4

gp5_4 (proof of Theorem `thm:golden`) takes a non-planar 3-edge-connected simple cubic graph
`G`, a subdivision `S ⊆ G` of `K₃,₃` (a `K₅` subdivision is impossible in a cubic graph), and,
unless `G = K₃,₃`, an edge `uv` outside `S`; then `G − uv` with `u`, `v` suppressed still
contains a subdivision of `K₃,₃`.

Here the same conclusion is reached with minors: a minor model has a sparse support (model edges
plus spanning trees of the branch sets, `Sparse.lean`); an edge outside it can be deleted.  If
the support is all of `E`, counting with `2|E| = 3|V|` gives `|V| ≤ 6` for `K₃,₃`, so `G ≅ K₃,₃`,
and `|V| ≤ 10` for `K₅`, so a branch set has exactly two vertices (a single vertex cannot carry
the four edges of a vertex of `K₅`); splitting it gives a `K₃,₃` model (Diestel, proof of
Lemma 4.4.2).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

universe u

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- A minor model of `K` in `G` with `|V(G)| ≤ |V(K)|` and `|E(G)| ≤ |E(K)|` is an isomorphism. -/
theorem MinorModel.nonempty_iso {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W]
    [DecidableEq F] {K : LoopMultigraph W F} (M : MinorModel K G)
    (hV : Fintype.card V ≤ Fintype.card W) (hE : Fintype.card E ≤ Fintype.card F) :
    Nonempty (EndpointIso K G) := by
  choose φ hφ using M.nonempty
  have hinj : Function.Injective φ := by
    intro w w' h
    have := hφ w
    rw [h, hφ w'] at this
    exact (Option.some.inj this).symm
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective φ hinj) hV⟩
  have hbijE : Function.Bijective M.edge := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨M.edge_injective, le_antisymm (Fintype.card_le_of_injective _ M.edge_injective) hE⟩
  refine ⟨⟨Equiv.ofBijective φ hbij, Equiv.ofBijective M.edge hbijE, M.endMap, fun f i ↦ ?_⟩⟩
  simp only [Equiv.ofBijective_apply]
  obtain ⟨w', hw'⟩ := hbij.2 (G.endAt (M.edge f) (M.endMap f i))
  have := M.edge_ends f i
  rw [← hw', hφ] at this
  rw [← hw', Option.some.inj this]

/-- The `K₃,₃` case: an edge can be deleted keeping the model, or `G ≅ K₃,₃`. -/
theorem exists_deleteEdge_or_iso_of_K33 (hcub : ∀ v, G.degree v = 3) (M : MinorModel K33 G) :
    (∃ g, ¬ IsPlanar (deleteEdge G g)) ∨ Nonempty (EndpointIso K33 G) := by
  obtain ⟨D, hD, hcard⟩ := M.exists_sparse_support
  by_cases hg : ∃ g, g ∉ D
  · obtain ⟨g, hg⟩ := hg
    exact Or.inl ⟨g, not_isPlanar_of_minor_K33 (M.deleteOfSupported hD hg)⟩
  · push Not at hg
    have hDE : D = Finset.univ := Finset.eq_univ_iff_forall.mpr hg
    have hW : Fintype.card (Bool × Fin 3) = 6 := by decide
    have hF : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
    rw [hDE, Finset.card_univ, hW, hF] at hcard
    have h2 := two_mul_card_edges hcub
    exact Or.inr (M.nonempty_iso (by rw [hW]; omega) (by rw [hF]; omega))

theorem fin2_rev_equiv (σ : Fin 2 ≃ Fin 2) (i : Fin 2) : Fin.rev (σ i) = σ (Fin.rev i) := by
  have hne : σ (Fin.rev i) ≠ σ i := fun h ↦ by
    have := σ.injective h
    fin_cases i <;> simp at this
  generalize σ i = x at hne ⊢
  generalize σ (Fin.rev i) = y at hne ⊢
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd rfl hne

section K5

variable (M : MinorModel K5 G)

/-- The half-edge of the model edge between the branch sets of `a` and `b`, at `a`'s side. -/
def k5Dart (a b : Fin 5) : HalfEdge E :=
  if h : a < b then (M.edge ⟨(a, b), h⟩, M.endMap ⟨(a, b), h⟩ 0)
  else if h' : b < a then (M.edge ⟨(b, a), h'⟩, M.endMap ⟨(b, a), h'⟩ 1)
  else (M.edge ⟨(0, 1), by decide⟩, 0)

variable {M}

theorem k5Dart_vertex {a b : Fin 5} (hab : a ≠ b) :
    M.branch (G.vertex (k5Dart M a b)) = some a := by
  unfold k5Dart
  split_ifs with h h'
  · exact M.edge_ends ⟨(a, b), h⟩ 0
  · exact M.edge_ends ⟨(b, a), h'⟩ 1
  · exact absurd (le_antisymm (not_lt.mp h') (not_lt.mp h)) hab

theorem k5Dart_flip {a b : Fin 5} (hab : a ≠ b) :
    M.branch (G.vertex (endFlip E (k5Dart M a b))) = some b := by
  unfold k5Dart
  split_ifs with h h'
  · change M.branch (G.endAt _ (Fin.rev (M.endMap _ 0))) = _
    rw [fin2_rev_equiv]
    exact M.edge_ends ⟨(a, b), h⟩ 1
  · change M.branch (G.endAt _ (Fin.rev (M.endMap _ 1))) = _
    rw [fin2_rev_equiv]
    exact M.edge_ends ⟨(b, a), h'⟩ 0
  · exact absurd (le_antisymm (not_lt.mp h') (not_lt.mp h)) hab

theorem eqvGen_adjIn_congr {S S' : V → Prop} (h : ∀ x, S x ↔ S' x) {a b : V}
    (hab : EqvGen (AdjIn G S') a b) : EqvGen (AdjIn G S) a b := by
  have : S = S' := funext fun x ↦ propext (h x)
  rw [this]; exact hab

/-- **Splitting a two-vertex branch set of a `K₅` model** in a cubic graph gives a `K₃,₃` model
(Diestel, proof of Lemma 4.4.2). -/
theorem nonempty_K33_of_K5 (hcub : ∀ v, G.degree v = 3) {p q : V} (hpq : p ≠ q)
    (hB : ∀ v, M.branch v = some 0 ↔ v = p ∨ v = q) : Nonempty (MinorModel K33 G) := by
  have hp0 : M.branch p = some 0 := (hB p).mpr (Or.inl rfl)
  have hq0 : M.branch q = some 0 := (hB q).mpr (Or.inr rfl)
  -- the edge inside the branch set
  obtain ⟨d₀, hd₀p, hd₀q, hd₀B⟩ : ∃ d₀ : HalfEdge E, G.vertex d₀ = p ∧
      G.vertex (endFlip E d₀) = q ∧ ∀ k, M.branch (G.endAt d₀.1 k) = some 0 := by
    obtain ⟨x, y, ⟨hx, hy, f, hf0, hf1⟩, hxy⟩ := exists_step_of_eqvGen (M.connected 0 p q hp0 hq0) hpq
    have hB' : ∀ k, M.branch (G.endAt f k) = some 0 := by
      intro k; fin_cases k
      · show M.branch (G.endAt f 0) = some 0
        rw [hf0]; exact hx
      · show M.branch (G.endAt f 1) = some 0
        rw [hf1]; exact hy
    rcases (hB x).mp hx with rfl | rfl
    · rcases (hB y).mp hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨(f, 0), hf0, hf1, hB'⟩
    · rcases (hB y).mp hy with rfl | rfl
      · exact ⟨(f, 1), hf1, hf0, hB'⟩
      · exact absurd rfl hxy
  -- the attachments of the four model edges at `0`
  set att : Fin 5 → HalfEdge E := fun j ↦ k5Dart M 0 j with hatt
  have hattv : ∀ j, j ≠ 0 → G.vertex (att j) = p ∨ G.vertex (att j) = q :=
    fun j hj ↦ (hB _).mp (k5Dart_vertex (Ne.symm hj))
  have hattf : ∀ j, j ≠ 0 → M.branch (G.vertex (endFlip E (att j))) = some j :=
    fun j hj ↦ k5Dart_flip (Ne.symm hj)
  have hattd : ∀ j, j ≠ 0 → (att j).1 ≠ d₀.1 := by
    intro j hj h
    have := hattf j hj
    change M.branch (G.endAt (att j).1 _) = _ at this
    rw [h, hd₀B] at this
    exact hj (Option.some.inj this).symm
  have hattinj : ∀ j j', j ≠ 0 → j' ≠ 0 → att j = att j' → j = j' := by
    intro j j' hj hj' h
    have h1 := hattf j hj
    rw [h, hattf j' hj'] at h1
    exact (Option.some.inj h1).symm
  -- at most two attachments at each of `p`, `q`
  have hcount : ∀ (r : V) (d : HalfEdge E), G.vertex d = r → d.1 = d₀.1 →
      (Finset.univ.filter fun j : Fin 5 ↦ j ≠ 0 ∧ G.vertex (att j) = r).card + 1 ≤ 3 := by
    intro r d hdr hd
    rw [← hcub r]
    have := Fintype.card_le_of_injective
      (fun o : Option (Finset.univ.filter fun j : Fin 5 ↦ j ≠ 0 ∧ G.vertex (att j) = r) ↦
        (o.elim ⟨d, hdr⟩ fun j ↦ ⟨att j.1, (Finset.mem_filter.mp j.2).2.2⟩ : G.halfEdgesAt r))
      (by
        rintro (_ | ⟨j, hj⟩) (_ | ⟨j', hj'⟩) h
        · rfl
        · exfalso
          have h' := congrArg (fun x : G.halfEdgesAt r ↦ x.1.1) h
          simp only [Option.elim] at h'
          exact hattd j' (Finset.mem_filter.mp hj').2.1 (h'.symm.trans hd)
        · exfalso
          have h' := congrArg (fun x : G.halfEdgesAt r ↦ x.1.1) h
          simp only [Option.elim] at h'
          exact hattd j (Finset.mem_filter.mp hj).2.1 (h'.trans hd)
        · have h' := congrArg (fun x : G.halfEdgesAt r ↦ x.1) h
          simp only [Option.elim] at h'
          have := hattinj j j' (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj').2.1 h'
          subst this
          rfl)
    rw [Fintype.card_option, Fintype.card_coe] at this
    exact this
  set Jp := Finset.univ.filter fun j : Fin 5 ↦ j ≠ 0 ∧ G.vertex (att j) = p with hJp
  set Jq := Finset.univ.filter fun j : Fin 5 ↦ j ≠ 0 ∧ G.vertex (att j) = q with hJq
  have hcp : Jp.card + 1 ≤ 3 := hcount p d₀ hd₀p rfl
  have hcq : Jq.card + 1 ≤ 3 := hcount q (endFlip E d₀) hd₀q rfl
  have hunion : Jp ∪ Jq = Finset.univ.filter fun j : Fin 5 ↦ j ≠ 0 := by
    ext j
    simp only [hJp, hJq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hj
      rcases hattv j hj with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
  have hdisj : Disjoint Jp Jq := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact hpq ((Finset.mem_filter.mp hj).2.2.symm.trans (Finset.mem_filter.mp hj').2.2)
  have h4 : (Finset.univ.filter fun j : Fin 5 ↦ j ≠ 0).card = 4 := by decide
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, h4] at hsum
  obtain ⟨a₁, a₂, h12, hJp2⟩ := Finset.card_eq_two.mp (show Jp.card = 2 by omega)
  obtain ⟨a₃, a₄, h34, hJq2⟩ := Finset.card_eq_two.mp (show Jq.card = 2 by omega)
  have mem_p : ∀ j, j ∈ Jp → j ≠ 0 ∧ G.vertex (att j) = p := fun j hj ↦
    (Finset.mem_filter.mp hj).2
  have mem_q : ∀ j, j ∈ Jq → j ≠ 0 ∧ G.vertex (att j) = q := fun j hj ↦
    (Finset.mem_filter.mp hj).2
  obtain ⟨h10, h1p⟩ := mem_p a₁ (by rw [hJp2]; simp)
  obtain ⟨h20, h2p⟩ := mem_p a₂ (by rw [hJp2]; simp)
  obtain ⟨h30, h3q⟩ := mem_q a₃ (by rw [hJq2]; simp)
  obtain ⟨h40, h4q⟩ := mem_q a₄ (by rw [hJq2]; simp)
  have h13 : a₁ ≠ a₃ := fun h ↦ hpq (h1p.symm.trans (h ▸ h3q))
  have h14 : a₁ ≠ a₄ := fun h ↦ hpq (h1p.symm.trans (h ▸ h4q))
  have h23 : a₂ ≠ a₃ := fun h ↦ hpq (h2p.symm.trans (h ▸ h3q))
  have h24 : a₂ ≠ a₄ := fun h ↦ hpq (h2p.symm.trans (h ▸ h4q))
  -- the `K₃,₃` model
  set τ : Fin 5 → Option (Bool × Fin 3) := fun j ↦
    if j = a₃ then some (false, 1) else if j = a₄ then some (false, 2)
    else if j = a₁ then some (true, 1) else if j = a₂ then some (true, 2) else none with hτ
  set br : V → Option (Bool × Fin 3) := fun v ↦
    if v = p then some (false, 0) else if v = q then some (true, 0) else (M.branch v).bind τ
    with hbr
  have hτ3 : τ a₃ = some (false, 1) := by simp [hτ]
  have hτ4 : τ a₄ = some (false, 2) := by simp [hτ, Ne.symm h34]
  have hτ1 : τ a₁ = some (true, 1) := by simp [hτ, h13, h14]
  have hτ2 : τ a₂ = some (true, 2) := by simp [hτ, h23, h24, Ne.symm h12]
  have hτinv : ∀ j w, τ j = some w → (j = a₃ ∧ w = (false, 1)) ∨ (j = a₄ ∧ w = (false, 2)) ∨
      (j = a₁ ∧ w = (true, 1)) ∨ (j = a₂ ∧ w = (true, 2)) := by
    intro j w h
    simp only [hτ] at h
    split_ifs at h with c1 c2 c3 c4
    · exact Or.inl ⟨c1, (Option.some.inj h).symm⟩
    · exact Or.inr (Or.inl ⟨c2, (Option.some.inj h).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c3, (Option.some.inj h).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨c4, (Option.some.inj h).symm⟩))
  have hbrj : ∀ v j, M.branch v = some j → j ≠ 0 → br v = τ j := by
    intro v j hv hj
    have hvp : v ≠ p := fun h ↦ hj (Option.some.inj (hv.symm.trans (h ▸ hp0)))
    have hvq : v ≠ q := fun h ↦ hj (Option.some.inj (hv.symm.trans (h ▸ hq0)))
    simp only [hbr, ite_eq_right hvp, ite_eq_right hvq, hv, Option.bind_some]
  have hpred : ∀ j w, j ≠ 0 → τ j = some w → w ≠ (false, 0) → w ≠ (true, 0) →
      ∀ v, br v = some w ↔ M.branch v = some j := by
    intro j w hj hjw hw0 hw0' v
    constructor
    · intro h
      simp only [hbr] at h
      split_ifs at h with c1 c2
      · exact absurd (Option.some.inj h).symm hw0
      · exact absurd (Option.some.inj h).symm hw0'
      · cases hb : M.branch v with
        | none => rw [hb] at h; exact absurd h (by simp)
        | some j' =>
          rw [hb, Option.bind_some] at h
          have hj' : j' = j := by
            rcases hτinv j' w h with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ <;>
            rcases hτinv j w hjw with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ <;>
            first
              | (rw [r1, s1]; done)
              | (exfalso; rw [r2] at s2; revert s2; decide)
          rw [hj']
    · intro h
      rw [hbrj v j h hj, hjw]
  have hp_br : ∀ v, br v = some (false, 0) ↔ v = p := by
    intro v
    constructor
    · intro h
      simp only [hbr] at h
      split_ifs at h with c1 c2
      · exact c1
      · simp at h
      · cases hb : M.branch v with
        | none => rw [hb] at h; simp at h
        | some j' =>
          rw [hb, Option.bind_some] at h
          rcases hτinv j' _ h with ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ <;> simp at r
    · rintro rfl; simp [hbr]
  have hq_br : ∀ v, br v = some (true, 0) ↔ v = q := by
    intro v
    constructor
    · intro h
      simp only [hbr] at h
      split_ifs at h with c1 c2
      · simp at h
      · exact c2
      · cases hb : M.branch v with
        | none => rw [hb] at h; simp at h
        | some j' =>
          rw [hb, Option.bind_some] at h
          rcases hτinv j' _ h with ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r⟩ <;> simp at r
    · rintro rfl; simp [hbr, Ne.symm hpq]
  have hP3 := hpred a₃ (false, 1) h30 hτ3 (by decide) (by decide)
  have hP4 := hpred a₄ (false, 2) h40 hτ4 (by decide) (by decide)
  have hP1 := hpred a₁ (true, 1) h10 hτ1 (by decide) (by decide)
  have hP2 := hpred a₂ (true, 2) h20 hτ2 (by decide) (by decide)
  -- edges
  let dartOf : ℕ → ℕ → HalfEdge E := fun i j ↦
    if i = 0 then (if j = 0 then d₀ else if j = 1 then att a₁ else att a₂)
    else if i = 1 then
      (if j = 0 then endFlip E (att a₃) else if j = 1 then k5Dart M a₃ a₁ else k5Dart M a₃ a₂)
    else (if j = 0 then endFlip E (att a₄) else if j = 1 then k5Dart M a₄ a₁ else k5Dart M a₄ a₂)
  have hflip_att : ∀ j, j ≠ 0 → M.branch (G.vertex (endFlip E (att j))) = some j := hattf
  have hv3 : br (G.vertex (endFlip E (att a₃))) = some (false, 1) := (hP3 _).mpr (hattf a₃ h30)
  have hv4 : br (G.vertex (endFlip E (att a₄))) = some (false, 2) := (hP4 _).mpr (hattf a₄ h40)
  have hv1 : br (G.vertex (endFlip E (att a₁))) = some (true, 1) := (hP1 _).mpr (hattf a₁ h10)
  have hv2 : br (G.vertex (endFlip E (att a₂))) = some (true, 2) := (hP2 _).mpr (hattf a₂ h20)
  have hbp : br p = some (false, 0) := (hp_br p).mpr rfl
  have hbq : br q = some (true, 0) := (hq_br q).mpr rfl
  have hk : ∀ a b w w', a ≠ b → (∀ v, br v = some w ↔ M.branch v = some a) →
      (∀ v, br v = some w' ↔ M.branch v = some b) →
      br (G.vertex (k5Dart M a b)) = some w ∧ br (G.vertex (endFlip E (k5Dart M a b))) = some w' :=
    fun a b w w' hab ha hb ↦ ⟨(ha _).mpr (k5Dart_vertex hab), (hb _).mpr (k5Dart_flip hab)⟩
  have k31 := hk a₃ a₁ _ _ (Ne.symm h13) hP3 hP1
  have k32 := hk a₃ a₂ _ _ (Ne.symm h23) hP3 hP2
  have k41 := hk a₄ a₁ _ _ (Ne.symm h14) hP4 hP1
  have k42 := hk a₄ a₂ _ _ (Ne.symm h24) hP4 hP2
  refine ⟨MinorModel.ofDarts K33 isSimple_K33 br ?_ ?_ (fun f ↦ dartOf f.1.val f.2.val) ?_ ?_⟩
  · rintro ⟨s, t⟩
    cases s <;> fin_cases t
    · exact ⟨p, hbp⟩
    · obtain ⟨v, hv⟩ := M.nonempty a₃; exact ⟨v, (hP3 v).mpr hv⟩
    · obtain ⟨v, hv⟩ := M.nonempty a₄; exact ⟨v, (hP4 v).mpr hv⟩
    · exact ⟨q, hbq⟩
    · obtain ⟨v, hv⟩ := M.nonempty a₁; exact ⟨v, (hP1 v).mpr hv⟩
    · obtain ⟨v, hv⟩ := M.nonempty a₂; exact ⟨v, (hP2 v).mpr hv⟩
  · rintro ⟨s, t⟩ a b ha hb
    cases s <;> fin_cases t
    · have ha' := (hp_br a).mp ha
      have hb' := (hp_br b).mp hb
      subst ha' hb'
      exact EqvGen.refl _
    · exact eqvGen_adjIn_congr hP3 (M.connected a₃ a b ((hP3 a).mp ha) ((hP3 b).mp hb))
    · exact eqvGen_adjIn_congr hP4 (M.connected a₄ a b ((hP4 a).mp ha) ((hP4 b).mp hb))
    · have ha' := (hq_br a).mp ha
      have hb' := (hq_br b).mp hb
      subst ha' hb'
      exact EqvGen.refl _
    · exact eqvGen_adjIn_congr hP1 (M.connected a₁ a b ((hP1 a).mp ha) ((hP1 b).mp hb))
    · exact eqvGen_adjIn_congr hP2 (M.connected a₂ a b ((hP2 a).mp ha) ((hP2 b).mp hb))
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [dartOf, K33] <;> norm_num [-endFlip_apply]
    · rw [hd₀p]; exact hbp
    · rw [h1p]; exact hbp
    · rw [h2p]; exact hbp
    · exact hv3
    · exact k31.1
    · exact k32.1
    · exact hv4
    · exact k41.1
    · exact k42.1
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [dartOf, K33] <;> norm_num [-endFlip_apply]
    · rw [hd₀q]; exact hbq
    · exact hv1
    · exact hv2
    · rw [h3q]; exact hbq
    · exact k31.2
    · exact k32.2
    · rw [h4q]; exact hbq
    · exact k41.2
    · exact k42.2

/-- The `K₅` case. -/
theorem exists_deleteEdge_or_iso_of_K5 (hcub : ∀ v, G.degree v = 3) (M : MinorModel K5 G) :
    (∃ g, ¬ IsPlanar (deleteEdge G g)) ∨ Nonempty (EndpointIso K33 G) := by
  classical
  obtain ⟨D, hD, hcard⟩ := M.exists_sparse_support
  by_cases hg : ∃ g, g ∉ D
  · obtain ⟨g, hg⟩ := hg
    exact Or.inl ⟨g, not_isPlanar_of_minor_K5 (M.deleteOfSupported hD hg)⟩
  push Not at hg
  have hDE : D = Finset.univ := Finset.eq_univ_iff_forall.mpr hg
  have hW : Fintype.card (Fin 5) = 5 := by decide
  have hF : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
  rw [hDE, Finset.card_univ, hW, hF] at hcard
  have h2 := two_mul_card_edges hcub
  have hV : Fintype.card V ≤ 10 := by omega
  -- every branch set has at least two vertices
  have hdeg : ∀ w : Fin 5, K5.degree w = 4 := by decide
  have hB2 : ∀ w, 2 ≤ (Finset.univ.filter fun x ↦ M.branch x = some w).card := by
    intro w
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp⟩ := M.nonempty w
    have hle : K5.degree w ≤ G.degree p := M.degree_le fun v hv ↦ by
      have := Finset.card_le_one.mp
        (show (Finset.univ.filter fun x ↦ M.branch x = some w).card ≤ 1 by omega) v
        (by simp [hv]) p (by simp [hp])
      exact this
    rw [hdeg, hcub] at hle
    omega
  have hsum := M.sum_card_le
  rw [Fin.sum_univ_five] at hsum
  have h0 : (Finset.univ.filter fun x ↦ M.branch x = some 0).card = 2 := by
    have := hB2 0; have := hB2 1; have := hB2 2; have := hB2 3; have := hB2 4
    omega
  obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp h0
  have hB : ∀ v, M.branch v = some 0 ↔ v = p ∨ v = q := by
    intro v
    have := congrArg (v ∈ ·) hpq'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, eq_iff_iff] at this
    exact this
  obtain ⟨M'⟩ := nonempty_K33_of_K5 hcub hpq hB
  exact exists_deleteEdge_or_iso_of_K33 hcub M'

end K5

/-- **The edge choice of gp5_4** (proof of Theorem `thm:golden`): a non-planar loopless
3-connected cubic multigraph `G` is `K₃,₃`, or has an edge `g` with `G − g` non-planar. -/
theorem exists_not_isPlanar_deleteEdge {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : IsThreeConnected G) (hG : ¬ IsPlanar G) :
    (∃ g, ¬ IsPlanar (deleteEdge G g)) ∨ Nonempty (EndpointIso K33 G) := by
  by_cases h33 : Nonempty (MinorModel K33 G)
  · obtain ⟨M⟩ := h33
    exact exists_deleteEdge_or_iso_of_K33 hcub M
  by_cases h5 : Nonempty (MinorModel K5 G)
  · obtain ⟨M⟩ := h5
    exact exists_deleteEdge_or_iso_of_K5 hcub M
  exact absurd (isPlanar_of_threeConnected_of_no_minor G hloop h3 (not_nonempty_iff.mp h33)
    (not_nonempty_iff.mp h5)) hG

end GraphPuzzles.Planarity
