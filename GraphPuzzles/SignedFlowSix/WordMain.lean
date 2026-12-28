module

public import GraphPuzzles.SignedFlowSix.WordFrame

@[expose] public section

/-!
# The underlying graph of `R_w` determines the word `w` up to rotation and reflection

An isomorphism maps the entrance and the exit of every piece to the entrance and the exit of a
piece with the same letter, in this or in the opposite order (`map_piece`). The links then show
that the order is the same for all pieces and that the induced map on the indices of the pieces
commutes with the rotation or inverts it.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Word

open LoopMultigraph

variable {S T : SG}

theorem Joins.map (f : EndpointIso S.graph T.graph) {e : S.E} {u v : S.V} (h : Joins S e u v) :
    Joins T (f.edgeEquiv e) (f.vertexEquiv u) (f.vertexEquiv v) := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := h
  exact ⟨f.endEquiv e i, f.endEquiv e j, fun h ↦ hij ((f.endEquiv e).injective h),
    (f.map_endAt e i).symm, (f.map_endAt e j).symm⟩

theorem Adj.map (f : EndpointIso S.graph T.graph) {u v : S.V} (h : Adj S u v) :
    Adj T (f.vertexEquiv u) (f.vertexEquiv v) :=
  let ⟨_, h⟩ := h
  ⟨_, h.map f⟩

theorem Par.map (f : EndpointIso S.graph T.graph) {u v : S.V} (h : Par S u v) :
    Par T (f.vertexEquiv u) (f.vertexEquiv v) :=
  let ⟨_, _, hne, h, h'⟩ := h
  ⟨_, _, fun h ↦ hne (f.edgeEquiv.injective h), h.map f, h'.map f⟩

theorem IsCopy.map (f : EndpointIso S.graph T.graph) {t : Fin 8 → S.V} (h : IsCopy S t) :
    IsCopy T fun x ↦ f.vertexEquiv (t x) :=
  ⟨f.vertexEquiv.injective.comp h.inj, fun x y hxy ↦ (h.adj x y hxy).map f,
    fun x y hxy ↦ (h.par x y hxy).map f⟩

variable {k : ℕ} {w w' : Fin k → Bool}

/-- An isomorphism maps the terminals of a piece to the terminals of a piece with the same
letter; `o = true` says that the entrance goes to the entrance. -/
theorem map_piece (hk : 5 ≤ k) (f : EndpointIso (wordRing w).graph (wordRing w').graph)
    (i : Fin k) : ∃ (j : Fin k) (o : Bool), w i = w' j ∧
      code w' (f.vertexEquiv (ent w i)) = (j, if o then 0 else 2) ∧
      code w' (f.vertexEquiv (ext w i)) = (j, if o then 2 else 0) := by
  cases hi : w i with
  | true =>
    obtain ⟨t, ht, hc⟩ := exists_copy hk w i hi
    have h0 : t 0 = ent w i := code_injective w ((hc 0).trans (code_ent w i).symm)
    have h2 : t 2 = ext w i := code_injective w ((hc 2).trans (code_ext w i).symm)
    obtain ⟨j, hj, h | h, _⟩ := (ht.map f).std hk
    · exact ⟨j, true, hj.symm, h0 ▸ h.1, h2 ▸ h.2⟩
    · exact ⟨j, false, hj.symm, h0 ▸ h.1, h2 ▸ h.2⟩
  | false =>
    have hp : Par (wordRing w) (ent w i) (ext w i) := by
      rw [par_iff hk, code_ent, code_ext]
      exact ⟨rfl, (congrArg (dbl · 0 2) hi).trans (by decide)⟩
    obtain ⟨j, ⟨hj, h | h⟩ | ⟨hj, h⟩⟩ := par_cases ((par_iff hk w' _ _).mp (hp.map f))
    · exact ⟨j, true, hj.symm, h⟩
    · exact ⟨j, false, hj.symm, h⟩
    · exfalso
      obtain ⟨t, ht, hc⟩ := exists_copy hk w' j hj
      obtain ⟨_, _, _, hge⟩ := (ht.map f.symm).std hk
      have key : ∀ x : Fin 8, 4 ≤ x → code w' (f.vertexEquiv (ent w i)) ≠ (j, x) := by
        intro x hx h
        have h1 : f.vertexEquiv (ent w i) = t x := code_injective w' (h.trans (hc x).symm)
        have h2 : f.symm.vertexEquiv (t x) = ent w i := by
          rw [← h1]; exact f.vertexEquiv.symm_apply_apply _
        have h3 := hge x hx
        simp only [h2, code_ent] at h3
        exact absurd h3 (by decide)
      rcases h with h | h | h | h
      · exact key 4 (by decide) h.1
      · exact key 5 (by decide) h.1
      · exact key 6 (by decide) h.1
      · exact key 7 (by decide) h.1

/-- A function on `Fin k` that does not change under the rotation is constant. -/
theorem const_of_rot {o : Fin k → Bool} (h : ∀ i, o (finRotate k i) = o i) (i j : Fin k) :
    o i = o j := by
  have hk : 0 < k := i.pos
  have key : ∀ (n : ℕ) (hn : n < k), o ⟨n, hn⟩ = o ⟨0, hk⟩ := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro hn
      rw [← ih (by omega), ← h ⟨n, by omega⟩]
      congr 1
      apply Fin.ext
      rw [rot_val]
      exact (Nat.mod_eq_of_lt hn).symm
  rw [key i.val i.isLt, key j.val j.isLt]

theorem wordRecovery : WordRecoveryStatement := by
  intro k w w' hk _ _ ⟨g⟩
  choose σ o hw hs hf using map_piece hk g.symm
  have hinj : Function.Injective σ := by
    intro i j hij
    have key : ∀ u v, code w (g.symm.vertexEquiv u) = code w (g.symm.vertexEquiv v) → u = v :=
      fun u v h ↦ g.symm.vertexEquiv.injective (code_injective w h)
    by_cases h : o i = o j
    · exact congrArg Sigma.fst (key (ent w' i) (ent w' j) (by rw [hs, hs, hij, h]))
    · refine congrArg Sigma.fst (key (ent w' i) (ext w' j) ?_)
      rw [hs, hf, hij]
      cases h1 : o i <;> cases h2 : o j <;> simp_all
  have link : ∀ i, (o i = true ∧ o (finRotate k i) = true ∧ σ (finRotate k i) = finRotate k (σ i)) ∨
      (o i = false ∧ o (finRotate k i) = false ∧ σ i = finRotate k (σ (finRotate k i))) := by
    intro i
    have h1 : Adj (wordRing w') (ext w' i) (ent w' (finRotate k i)) := by
      rw [adj_iff, code_ent, code_ext]
      exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    have h2 := (adj_iff w _ _).mp (h1.map g.symm)
    rw [hs, hf] at h2
    rcases h2 with ⟨h, _⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · exact absurd (hinj h).symm (rot_ne hk i)
    · refine .inl ⟨?_, ?_, h''⟩
      · by_contra hc; simp [hc] at h
      · by_contra hc; simp [-finRotate_apply, hc] at h'
    · refine .inr ⟨?_, ?_, h''⟩
      · by_contra hc; simp [hc] at h
      · by_contra hc; simp [-finRotate_apply, hc] at h'
  have hrot : ∀ i, o (finRotate k i) = o i := by
    intro i
    rcases link i with ⟨h, h', _⟩ | ⟨h, h', _⟩ <;> rw [h, h']
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), ?_, hw⟩
  let z : Fin k := ⟨0, by omega⟩
  cases hz : o z with
  | true =>
    refine .inl fun i ↦ ?_
    rcases link i with ⟨_, _, h⟩ | ⟨h, _⟩
    · exact h
    · rw [const_of_rot hrot i z, hz] at h
      exact absurd h (by decide)
  | false =>
    refine .inr fun i ↦ ?_
    rcases link i with ⟨h, _⟩ | ⟨_, _, h⟩
    · rw [const_of_rot hrot i z, hz] at h
      exact absurd h (by decide)
    · exact ((Equiv.symm_apply_eq _).mpr h).symm

end Word
end SignedFlowSix
end GraphPuzzles
