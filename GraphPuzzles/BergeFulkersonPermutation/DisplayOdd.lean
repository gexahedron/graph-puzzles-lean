module

public import GraphPuzzles.BergeFulkersonPermutation.Main

@[expose] public section

/-!
# The spoke form for an arbitrary display

`modelOdd` gives, for the model `permGraph π` with rims of odd length, a Berge–Fulkerson cover
with two matchings whose spokes have a prescribed form along the first rim. Here the result is
transported to an arbitrary display of a loopless cubic graph, with either rim in the role of the
first rim (`displayOdd`).

A display is isomorphic to a model (`RemovableCircuits.Bridge.exists_iso_of_numberings`); each rim
of the model corresponds to one rim of the display, and the isomorphism `swapIso` from
`permGraph π` to `permGraph π⁻¹` exchanges the rims of the model when needed.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation

open LoopMultigraph RemovableCircuits

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `v` is an end of the edge `e`. -/
def EndOf (G : LoopMultigraph V E) (e : E) (v : V) : Prop := ∃ i, G.endAt e i = v

/-- The vertices `w 0, …, w ℓ` are distinct and consecutive on the circuit `U`. -/
def IsArc (G : LoopMultigraph V E) (U : G.OrdinaryCircuit) (ℓ : ℕ) (w : Fin (ℓ + 1) → V) : Prop :=
  Function.Injective w ∧
    ∀ k : Fin ℓ, ∃ e ∈ U.edges, EndOf G e (w k.castSucc) ∧ EndOf G e (w k.succ)

/-- The two forms of the theorem for the matchings `P`, `Q`, the display `D` and its rim `U`:
one spoke each, at the two ends of an arc of `U` of length 1, 3, 5 or 7; or four consecutive
vertices of `U`, the spoke at the first in `P` and the spokes at the other three in `Q`. -/
def SpokeFormOn (G : LoopMultigraph V E) (D : Display G) (U : G.OrdinaryCircuit)
    (P Q : Finset E) : Prop :=
  (∃ (ℓ : ℕ) (w : Fin (ℓ + 1) → V), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ IsArc G U ℓ w ∧
      ∀ e, e ∉ D.rim → ((e ∈ P ↔ EndOf G e (w 0)) ∧ (e ∈ Q ↔ EndOf G e (w (Fin.last ℓ))))) ∨
  (∃ w : Fin 4 → V, IsArc G U 3 w ∧
      ∀ e, e ∉ D.rim → ((e ∈ P ↔ EndOf G e (w 0)) ∧
        (e ∈ Q ↔ EndOf G e (w 1) ∨ EndOf G e (w 2) ∨ EndOf G e (w 3))))

end Defs

/-- Theorem 1.2: rims of odd length, either rim in the role of `U`. -/
def DisplayOddStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), (∀ v, G.degree v = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → D.A.edges.card % 2 = 1 →
    ∀ U : G.OrdinaryCircuit, U = D.A ∨ U = D.B →
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧ SpokeFormOn G D U (M 0) (M 1)

namespace DisplayOdd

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

/-! ### Transport of the cover -/

/-- The theorem with the rim `A` in the role of `U`. -/
theorem exists_cover_A (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hodd : D.A.edges.card % 2 = 1) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧
        SpokeFormOn G D D.A (M 0) (M 1) := by
  obtain ⟨n, π, f, hn, hA, -, hf, hU⟩ := exists_iso D h3 hl
  rw [hA] at hodd
  obtain ⟨M, hM, hc, hS⟩ := modelOdd n π hodd (by omega)
  have mem : ∀ k e, e ∈ f.symm.mapEdges (M k) ↔ f.edgeEquiv e ∈ M k := by
    intro k e
    have := f.symm.mem_mapEdges (M k) (f.edgeEquiv e)
    rwa [show f.symm.edgeEquiv (f.edgeEquiv e) = e from f.edgeEquiv.symm_apply_apply e] at this
  -- membership of a spoke and its end on `A`, in terms of its label
  have spoke : ∀ e, e ∉ D.rim → ∃ j : Fin n,
      (∀ k, e ∈ f.symm.mapEdges (M k) ↔ j ∈ spokes (M k)) ∧
        ∀ q, EndOf G e (f.vertexEquiv.symm (false, q)) ↔ j = q := by
    intro e he
    rw [hf] at he
    rcases hj : f.edgeEquiv e with p | j
    · exact absurd (by rw [hj]; simp [permRim]) he
    · refine ⟨j, fun k ↦ by rw [mem, hj, Cover.mem_spokes], fun q ↦ ?_⟩
      rw [endOf_iso, hj]
      simp [EndOf, permGraph, Fin.exists_fin_two]
  -- a map into the first rim moving by one step in a fixed direction is an arc
  have arc : ∀ (ℓ : ℕ) (i : Fin n) (a : Fin (ℓ + 1) → ℕ), (∀ k, a k < n) →
      Function.Injective a →
      (∀ k : Fin ℓ, a k.succ = a k.castSucc + 1 ∨ a k.castSucc = a k.succ + 1) →
      IsArc G D.A ℓ fun k ↦ f.vertexEquiv.symm (false, sh i (a k)) := by
    intro ℓ i a ha hinj hstep
    have edge : ∀ t, ∃ e ∈ D.A.edges, EndOf G e (f.vertexEquiv.symm (false, sh i t)) ∧
        EndOf G e (f.vertexEquiv.symm (false, sh i (t + 1))) := by
      intro t
      obtain ⟨e, he, h0, h1⟩ := rimEdge D f hf false (sh i t)
      rw [Cover.sh_sh] at h1
      exact ⟨e, mem_A D he h0 (hU _), h0, h1⟩
    refine ⟨fun k k' h ↦ ?_, fun k ↦ ?_⟩
    · have h' := congrArg Prod.snd (f.vertexEquiv.symm.injective h)
      exact hinj ((Cover.sh_inj i (ha k) (ha k')).mp h')
    · rcases hstep k with h | h
      · obtain ⟨e, he, h0, h1⟩ := edge (a k.castSucc)
        exact ⟨e, he, h0, by simpa only [h] using h1⟩
      · obtain ⟨e, he, h0, h1⟩ := edge (a k.succ)
        exact ⟨e, he, by simpa only [h] using h1, h0⟩
  refine ⟨fun k ↦ f.symm.mapEdges (M k), fun k w ↦ ?_, fun e ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.symm.vertexEquiv.surjective w
    rw [f.symm.degreeIn_mapEdges]
    exact hM k x
  · simp only [mem]
    exact hc _
  · rcases hS with ⟨i, ℓ, hℓ, hlt, h0, h1⟩ | ⟨i, h5, h0, h1⟩ | ⟨i, h5, h0, h1⟩
    · refine .inl ⟨ℓ, fun k ↦ f.vertexEquiv.symm (false, sh i k.val), hℓ,
        arc ℓ i (fun k ↦ k.val) (fun k ↦ by omega) Fin.val_injective (fun k ↦ .inl rfl),
        fun e he ↦ ?_⟩
      obtain ⟨j, hj, hq⟩ := spoke e he
      rw [hj, hj, hq, hq, h0, h1]
      simp [Cover.sh_zero]
    · refine .inr ⟨fun k ↦ f.vertexEquiv.symm (false, sh i k.val),
        arc 3 i (fun k ↦ k.val) (fun k ↦ by omega) Fin.val_injective (fun k ↦ .inl rfl),
        fun e he ↦ ?_⟩
      obtain ⟨j, hj, hq⟩ := spoke e he
      rw [hj, hj, hq, hq, hq, hq, h0, h1]
      simp [Cover.sh_zero]
    · refine .inr ⟨fun k ↦ f.vertexEquiv.symm (false, sh i (3 - k.val)),
        arc 3 i (fun k ↦ 3 - k.val) (fun k ↦ by omega) (fun k k' h ↦ by
          apply Fin.ext
          simp only at h
          omega) (fun k ↦ .inr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)),
        fun e he ↦ ?_⟩
      obtain ⟨j, hj, hq⟩ := spoke e he
      rw [hj, hj, hq, hq, hq, hq, h0, h1]
      simp only [Finset.mem_singleton, Finset.mem_insert]
      refine ⟨Iff.rfl, ?_⟩
      change _ ↔ j = sh i 2 ∨ j = sh i 1 ∨ j = sh i 0
      rw [Cover.sh_zero]
      tauto

end DisplayOdd

/-- **Theorem 1.2.** Rims of odd length: a Berge–Fulkerson cover with two matchings of the stated
spoke form along either rim. -/
theorem displayOdd : DisplayOddStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hl hodd U hU
  rcases hU with rfl | rfl
  · exact DisplayOdd.exists_cover_A D h3 hl hodd
  · obtain ⟨n, -, -, -, hA, hB, -⟩ := DisplayOdd.exists_iso D h3 hl
    obtain ⟨M, hM, hc, hS⟩ := DisplayOdd.exists_cover_A (Bridge.swapDisplay D) h3 hl
      (by change D.B.edges.card % 2 = 1; rw [hB, ← hA]; exact hodd)
    refine ⟨M, hM, hc, ?_⟩
    unfold SpokeFormOn at hS ⊢
    rwa [Bridge.swapDisplay_rim] at hS

end BergeFulkersonPermutation
end GraphPuzzles
