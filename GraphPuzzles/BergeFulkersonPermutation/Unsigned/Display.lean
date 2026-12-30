module

public import GraphPuzzles.BergeFulkersonPermutation.CoverMain

@[expose] public section

/-!
# From a two-label trial to two single-spoke matchings

The cover obtained from a prescribed successful trial keeps both prescribed labels.
Transport to an arbitrary display preserves the choice of rim.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

open LoopMultigraph RemovableCircuits

universe u v

/-- Selection of a two-label trial on the first rim of the model. -/
def Selection : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n →
    ∃ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ ℓ < n ∧
      Succeeds π (twoMult π i ℓ)

section Model

variable {n : ℕ}

open Cover

/-- A model cover keeping the two specified single-spoke matchings in order. -/
def ModelAt (π : Equiv.Perm (Fin n)) (i : Fin n) (ℓ : ℕ) : Prop :=
  ∃ M : Fin 6 → Finset (PEdge n), (∀ k, (permGraph π).IsPerfectMatching (M k)) ∧
    (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧
      spokes (M 0) = {i} ∧ spokes (M 1) = {sh i ℓ}

/-- Put the two rows of the complementary sum before the four rows of the trial. -/
theorem modelAt_of_pair {π : Equiv.Perm (Fin n)} {i : Fin n} {ℓ : ℕ}
    (h4 : IsMatchingSum (permGraph π) 4 (twoMult π i ℓ)) {P Q : Finset (PEdge n)}
    (hP : (permGraph π).IsPerfectMatching P) (hQ : (permGraph π).IsPerfectMatching Q)
    (hPQ : ∀ e, ind P e + ind Q e = 2 - twoMult π i ℓ e)
    (hp : spokes P = {i}) (hq : spokes Q = {sh i ℓ}) : ModelAt π i ℓ := by
  obtain ⟨N, hN, hNm⟩ := h4
  refine ⟨![P, Q, N 0, N 1, N 2, N 3], ?_, ?_, hp, hq⟩
  · intro k
    fin_cases k
    · exact hP
    · exact hQ
    · exact hN 0
    · exact hN 1
    · exact hN 2
    · exact hN 3
  · intro e
    have h1 : ind (N 0) e + ind (N 1) e + ind (N 2) e + ind (N 3) e =
        twoMult π i ℓ e := by
      rw [← hNm e, Finset.card_filter, Fin.sum_univ_four]
      rfl
    have h2 := hPQ e
    have h3 := twoMult_le π i ℓ e
    refine (card_filter_six _ e).trans ?_
    change ind P e + ind Q e + ind (N 0) e + ind (N 1) e + ind (N 2) e + ind (N 3) e = 2
    omega

/-- Across the odd rim each of the two matchings has an odd number of spokes.
Together they use the two active spokes once each. -/
theorem modelAt_of_trial {π : Equiv.Perm (Fin n)} (hn : n % 2 = 1) {i : Fin n} {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hℓn : ℓ < n) (h : Succeeds π (twoMult π i ℓ)) : ModelAt π i ℓ := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_pair h.2
  have hne : i ≠ sh i ℓ := fun hi ↦ by
    have := (sh_inj i (by omega) hℓn).mp ((sh_zero i).trans hi)
    omega
  have hj (j : Fin n) : (j ∈ spokes P → j ∉ spokes Q) ∧
      ((j ∈ spokes P ∨ j ∈ spokes Q) ↔ (j = i ∨ j = sh i ℓ)) := by
    have := hPQ (.inr j)
    simp only [ind, twoMult] at this
    simp only [mem_spokes]
    split_ifs at this <;> simp_all
  have p := eq_singleton_of_odd hne (fun j hj' ↦ (hj j).2.mp (.inl hj')) (spokes_odd hP hn)
  have q := eq_singleton_of_odd hne (fun j hj' ↦ (hj j).2.mp (.inr hj')) (spokes_odd hQ hn)
  rcases p with ⟨hp, -⟩ | ⟨hp, -⟩ <;> rcases q with ⟨hq, -⟩ | ⟨hq, -⟩
  · exact absurd (by simp [hq]) ((hj i).1 (by simp [hp]))
  · exact modelAt_of_pair h.1 hP hQ hPQ hp hq
  · exact modelAt_of_pair h.1 hQ hP (fun e ↦ (Nat.add_comm _ _).trans (hPQ e)) hq hp
  · exact absurd (by simp [hq]) ((hj (sh i ℓ)).1 (by simp [hp]))

/-- The selected arc and the pair retained in the model. -/
def TwoModelStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n →
    ∃ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ ℓ < n ∧ ModelAt π i ℓ

theorem twoModel_of_selection (sel : Selection) : TwoModelStatement := by
  intro n π hn h3
  obtain ⟨i, ℓ, hℓ, hlt, h⟩ := sel n π hn h3
  exact ⟨i, ℓ, hℓ, hlt, modelAt_of_trial hn (by omega) hlt h⟩

/-- The selection also rules out simultaneous failure of the original trials. -/
theorem noAllFail_of_selection (sel : Selection) : NoAllFailStatement := by
  intro n π hn h3 fail
  obtain ⟨i, ℓ, hℓ, hlt, h⟩ := sel n π hn h3
  exact fail.1 i ℓ hℓ hlt h

theorem modelOdd_of_selection (sel : Selection) : ModelOddStatement := by
  intro n π hn h3
  obtain ⟨i, ℓ, hℓ, hlt, M, hM, hc, hp, hq⟩ := twoModel_of_selection sel n π hn h3
  exact ⟨M, hM, hc, .inl ⟨i, ℓ, hℓ, hlt, hp, hq⟩⟩

/-- The unprescribed cover for displays of either parity. -/
theorem display_of_selection (sel : Selection) : DisplayStatement.{u,v} := by
  intro V E _ _ _ _ G D h3 hl
  obtain ⟨n, π, f, hn, -⟩ := Bridge.bridgeStatement G D h3 hl
  refine hasCover_of_iso f.symm ?_
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact modelEvenStatement n π h hn
  · obtain ⟨M, hM, hc, -⟩ := modelOdd_of_selection sel n π h (by omega)
    exact ⟨M, hM, hc⟩

end Model

section Rims

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `v` is an end of the edge `e`. -/
def EndOf (G : LoopMultigraph V E) (e : E) (v : V) : Prop := ∃ i, G.endAt e i = v

/-- The vertices `w 0, …, w ℓ` are distinct and consecutive on the circuit `U`. -/
def IsArc (G : LoopMultigraph V E) (U : G.OrdinaryCircuit) (ℓ : ℕ) (w : Fin (ℓ + 1) → V) : Prop :=
  Function.Injective w ∧
    ∀ k : Fin ℓ, ∃ e ∈ U.edges, EndOf G e (w k.castSucc) ∧ EndOf G e (w k.succ)

/-- The corresponding spokes at the two ends of a short odd arc on the chosen rim. -/
def TwoSpokesOn (G : LoopMultigraph V E) (D : Display G) (U : G.OrdinaryCircuit)
    (P Q : Finset E) : Prop :=
  ∃ (ℓ : ℕ) (w : Fin (ℓ + 1) → V), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ IsArc G U ℓ w ∧
    ∀ e, e ∉ D.rim → ((e ∈ P ↔ EndOf G e (w 0)) ∧ (e ∈ Q ↔ EndOf G e (w (Fin.last ℓ))))

end Rims

/-- Two single-spoke matchings along either prescribed rim of an odd display. -/
def TwoDisplayStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), (∀ v, G.degree v = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → D.A.edges.card % 2 = 1 →
    ∀ U : G.OrdinaryCircuit, U = D.A ∨ U = D.B →
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧ TwoSpokesOn G D U (M 0) (M 1)

namespace Transport

/-! ### Exchanging the rims of the model -/

/-- The isomorphism exchanging the two rims of the model. -/
noncomputable def swapIso {n : ℕ} (π : Equiv.Perm (Fin n)) :
    EndpointIso (permGraph π) (permGraph π⁻¹) :=
  Bridge.isoOfJoins (fun p : Bool × Fin n ↦ (!p.1, p.2))
    (Function.Involutive.bijective fun p ↦ by simp)
    (Sum.map (fun p : Bool × Fin n ↦ (!p.1, p.2)) π)
    (Function.Bijective.sumMap (Function.Involutive.bijective fun p ↦ by simp) π.bijective)
    (by
      rintro (⟨b, i⟩ | i)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, by simp [permGraph]⟩)

theorem swapIso_vertex {n : ℕ} (π : Equiv.Perm (Fin n)) (b : Bool) (i : Fin n) :
    (swapIso π).vertexEquiv (b, i) = (!b, i) := rfl

theorem swapIso_rim {n : ℕ} (π : Equiv.Perm (Fin n)) (e : PEdge n) :
    (swapIso π).edgeEquiv e ∈ permRim n ↔ e ∈ permRim n := by
  have h : (swapIso π).edgeEquiv e = Sum.map (fun p : Bool × Fin n ↦ (!p.1, p.2)) π e := rfl
  rw [h]
  rcases e with p | i <;> simp [permRim]

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-! ### An isomorphism sending the rim `A` to the first rim of the model -/

omit [DecidableEq V] [DecidableEq E] in
theorem endOf_iso {n : ℕ} {π : Equiv.Perm (Fin n)} (f : EndpointIso G (permGraph π)) (e : E)
    (p : Bool × Fin n) :
    EndOf G e (f.vertexEquiv.symm p) ↔ EndOf (permGraph π) (f.edgeEquiv e) p := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨f.endEquiv e i, by rw [← f.map_endAt, hi, Equiv.apply_symm_apply]⟩
  · rintro ⟨i, hi⟩
    refine ⟨(f.endEquiv e).symm i, ?_⟩
    rw [Equiv.eq_symm_apply, f.map_endAt, Equiv.apply_symm_apply, hi]

/-- The rim edge of `G` that corresponds to the edge of the model leaving the position `p`. -/
theorem rimEdge (D : Display G) {n : ℕ} {π : Equiv.Perm (Fin n)}
    (f : EndpointIso G (permGraph π)) (hf : ∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ permRim n)
    (b : Bool) (i : Fin n) :
    ∃ e ∈ D.rim, EndOf G e (f.vertexEquiv.symm (b, i)) ∧
      EndOf G e (f.vertexEquiv.symm (b, sh i 1)) := by
  refine ⟨f.edgeEquiv.symm (.inl (b, i)), ?_, ?_, ?_⟩
  · rw [hf, Equiv.apply_symm_apply]
    simp [permRim]
  · rw [endOf_iso, Equiv.apply_symm_apply]
    exact ⟨0, rfl⟩
  · rw [endOf_iso, Equiv.apply_symm_apply, ← Cover.finRotate_eq_sh]
    exact ⟨1, rfl⟩

omit [DecidableEq E] in
theorem mem_of_endOf (C : G.OrdinaryCircuit) {e : E} (he : e ∈ C.edges) {x : V}
    (h : EndOf G e x) : x ∈ G.edgeSupport C.edges := by
  obtain ⟨i, rfl⟩ := h
  exact Bridge.end_mem C he i

/-- A rim edge with an end on `A` is an edge of `A`. -/
theorem mem_A (D : Display G) {e : E} (he : e ∈ D.rim) {x : V} (h : EndOf G e x)
    (hx : x ∈ G.edgeSupport D.A.edges) : e ∈ D.A.edges :=
  (Finset.mem_union.mp he).resolve_right fun hB ↦ D.disjoint _ hx (mem_of_endOf D.B hB h)

/-- A rim of the model with one vertex on `A` lies on `A`. -/
theorem rim_on_A (D : Display G) {n : ℕ} {π : Equiv.Perm (Fin n)}
    (f : EndpointIso G (permGraph π)) (hf : ∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ permRim n)
    {b : Bool} {i : Fin n} (hi : f.vertexEquiv.symm (b, i) ∈ G.edgeSupport D.A.edges) (j : Fin n) :
    f.vertexEquiv.symm (b, j) ∈ G.edgeSupport D.A.edges := by
  have key : ∀ k, f.vertexEquiv.symm (b, sh i k) ∈ G.edgeSupport D.A.edges := by
    intro k
    induction k with
    | zero => rwa [Cover.sh_zero]
    | succ k ih =>
      obtain ⟨e, he, h0, h1⟩ := rimEdge D f hf b (sh i k)
      rw [Cover.sh_sh] at h1
      exact mem_of_endOf D.A (mem_A D he h0 ih) h1
  rw [← Cover.sh_off i j]
  exact key _

/-- A display of a loopless cubic graph is isomorphic to a model, with the rim `A` on the first
rim of the model; both rims have `n` edges. -/
theorem exists_iso (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    ∃ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : EndpointIso G (permGraph π)), 2 ≤ n ∧
      D.A.edges.card = n ∧ D.B.edges.card = n ∧
      (∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ permRim n) ∧
      ∀ i, f.vertexEquiv.symm (false, i) ∈ G.edgeSupport D.A.edges := by
  have card : ∀ {C : G.OrdinaryCircuit} {P : E → Prop} {n : ℕ}, Bridge.Numbering G C P n →
      C.edges.card = n := by
    intro C P n N
    have h : Finset.univ.map ⟨N.e, N.e_inj⟩ = C.edges := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ N.e_mem i, N.e_surj x⟩
    rw [← h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨n, hn, ⟨NA⟩⟩ := Bridge.exists_numberingA D h3 hl
  obtain ⟨m, -, ⟨NB⟩⟩ := Bridge.exists_numberingB D h3 hl
  have hnm : n = m := by
    have h1 := Fintype.card_of_bijective NA.s_bij
    have h2 := Fintype.card_of_bijective NB.s_bij
    rw [Fintype.card_fin] at h1 h2
    exact h1.trans h2.symm
  subst hnm
  obtain ⟨π, f, hf⟩ := Bridge.exists_iso_of_numberings D NA NB
  have hx := NA.v_mem ⟨0, by omega⟩
  obtain ⟨⟨b, i⟩, hp⟩ := f.vertexEquiv.symm.surjective (NA.v ⟨0, by omega⟩)
  rw [← hp] at hx
  cases b
  · exact ⟨n, π, f, hn, card NA, card NB, hf, rim_on_A D f hf hx⟩
  · refine ⟨n, π⁻¹, Bridge.isoTrans f (swapIso π), hn, card NA, card NB, fun e ↦ ?_, fun j ↦ ?_⟩
    · exact (hf e).trans (swapIso_rim π _).symm
    · have h : (Bridge.isoTrans f (swapIso π)).vertexEquiv.symm (false, j) =
          f.vertexEquiv.symm (true, j) := by
        rw [Equiv.symm_apply_eq]
        change (false, j) = (swapIso π).vertexEquiv (f.vertexEquiv (f.vertexEquiv.symm (true, j)))
        rw [Equiv.apply_symm_apply]
        rfl
      rw [h]
      exact rim_on_A D f hf hx j

/-- Transport the selected labels to the first rim of a display. -/
theorem exists_cover_A (hMdl : TwoModelStatement) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hodd : D.A.edges.card % 2 = 1) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧
        TwoSpokesOn G D D.A (M 0) (M 1) := by
  obtain ⟨n, π, f, hn, hA, -, hf, hU⟩ := exists_iso D h3 hl
  rw [hA] at hodd
  obtain ⟨i, ℓ, hℓ, hlt, M, hM, hc, hp, hq⟩ := hMdl n π hodd (by omega)
  have mem : ∀ k e, e ∈ f.symm.mapEdges (M k) ↔ f.edgeEquiv e ∈ M k := by
    intro k e
    have := f.symm.mem_mapEdges (M k) (f.edgeEquiv e)
    rwa [show f.symm.edgeEquiv (f.edgeEquiv e) = e from f.edgeEquiv.symm_apply_apply e] at this
  refine ⟨fun k ↦ f.symm.mapEdges (M k), fun k w ↦ ?_, fun e ↦ ?_,
    ℓ, fun k ↦ f.vertexEquiv.symm (false, sh i k.val), hℓ, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := f.symm.vertexEquiv.surjective w
    rw [f.symm.degreeIn_mapEdges]
    exact hM k x
  · simp only [mem]
    exact hc _
  · intro j k h
    have h' := congrArg Prod.snd (f.vertexEquiv.symm.injective h)
    exact Fin.ext ((Cover.sh_inj i (by omega) (by omega)).mp h')
  · intro k
    obtain ⟨e, he, h0, h1⟩ := rimEdge D f hf false (sh i k.val)
    rw [Cover.sh_sh] at h1
    exact ⟨e, mem_A D he h0 (hU _), h0, h1⟩
  · intro e he
    rw [hf] at he
    rcases hj : f.edgeEquiv e with p | j
    · exact absurd (by rw [hj]; simp [permRim]) he
    · have hq' (t : Fin n) : EndOf G e (f.vertexEquiv.symm (false, t)) ↔ j = t := by
        rw [endOf_iso, hj]
        simp [EndOf, permGraph, Fin.exists_fin_two]
      rw [mem, mem, hj, ← Cover.mem_spokes, ← Cover.mem_spokes, hp, hq, hq', hq']
      simp [Cover.sh_zero]

end Transport

/-- Transport to either chosen rim. -/
theorem twoDisplay_of_selection (sel : Selection) : TwoDisplayStatement.{u,v} := by
  intro V E _ _ _ _ G D h3 hl hodd U hU
  have hMdl := twoModel_of_selection sel
  rcases hU with rfl | rfl
  · exact Transport.exists_cover_A hMdl D h3 hl hodd
  · obtain ⟨n, -, -, -, hA, hB, -⟩ := Transport.exists_iso D h3 hl
    obtain ⟨M, hM, hc, hS⟩ := Transport.exists_cover_A hMdl (Bridge.swapDisplay D) h3 hl
      (by change D.B.edges.card % 2 = 1; rw [hB, ← hA]; exact hodd)
    refine ⟨M, hM, hc, ?_⟩
    unfold TwoSpokesOn at hS ⊢
    rwa [Bridge.swapDisplay_rim] at hS

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
