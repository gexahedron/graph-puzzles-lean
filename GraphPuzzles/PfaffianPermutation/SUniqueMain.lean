module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.KotzigMain
public import GraphPuzzles.PfaffianPermutation.SignRows

@[expose] public section

/-!
# Unique perfect matchings (Section 4.1)

`uniqueStatement`: if no proper support contains `X`, the spokes are the only perfect matching of
the graph `restGraph π U` for every set `U` of labels disjoint from `X`. A perfect matching of
`restGraph π U` and the spokes outside `U` form a perfect matching of `permGraph π`, whose spokes
form a support that contains `X`.

`bridgeStatement`: by Kotzig's theorem one of these spokes is a bridge.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SUnique

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation Search

variable {n : ℕ}

/-- The other end of the spoke at a slot. -/
def oth (π : Equiv.Perm (Fin n)) : Bool × Fin n → Bool × Fin n
  | (false, x) => (true, π x)
  | (true, q) => (false, π.symm q)

theorem oth_oth (π : Equiv.Perm (Fin n)) (v : Bool × Fin n) : oth π (oth π v) = v := by
  rcases v with ⟨_ | _, q⟩ <;> simp [oth]

theorem oth_fst (π : Equiv.Perm (Fin n)) (v : Bool × Fin n) : (oth π v).1 ≠ v.1 := by
  rcases v with ⟨_ | _, q⟩ <;> simp [oth]

theorem spokeAt_oth (π : Equiv.Perm (Fin n)) (v : Bool × Fin n) :
    spokeAt π (oth π v) = spokeAt π v := by
  rcases v with ⟨_ | _, q⟩ <;> simp [oth, spokeAt]

theorem link_symm {a b : Fin n} (h : Link a b) : Link b a := Or.symm h

theorem spokeMate_eq (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (v : Bool × Fin n) :
    spokeMate π U v = if spokeAt π v ∈ U then oth π v else v := by
  rcases v with ⟨_ | _, q⟩ <;> rfl

/-- Adjacency in the remaining graph. -/
theorem adj_iff (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (v w : Bool × Fin n) :
    (restGraph π U).Adj v w ↔ spokeAt π v ∈ U ∧ spokeAt π w ∈ U ∧ v ≠ w ∧
      ((v.1 = w.1 ∧ Link v.2 w.2) ∨ w = oth π v) := by
  unfold restGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, (h | h | h) | (h | h | h)⟩
    · obtain ⟨x, hx, y, hy, hl, rfl, rfl⟩ := h
      exact ⟨hx, hy, hne, .inl ⟨rfl, hl⟩⟩
    · obtain ⟨x, hx, y, hy, hl, rfl, rfl⟩ := h
      exact ⟨by simpa [spokeAt] using hx, by simpa [spokeAt] using hy, hne, .inl ⟨rfl, hl⟩⟩
    · obtain ⟨x, hx, rfl, rfl⟩ := h
      exact ⟨hx, by simpa [spokeAt] using hx, hne, .inr rfl⟩
    · obtain ⟨x, hx, y, hy, hl, rfl, rfl⟩ := h
      exact ⟨hy, hx, hne, .inl ⟨rfl, link_symm hl⟩⟩
    · obtain ⟨x, hx, y, hy, hl, rfl, rfl⟩ := h
      exact ⟨by simpa [spokeAt] using hy, by simpa [spokeAt] using hx, hne,
        .inl ⟨rfl, link_symm hl⟩⟩
    · obtain ⟨x, hx, rfl, rfl⟩ := h
      exact ⟨by simpa [spokeAt] using hx, hx, hne, .inr (by simp [oth])⟩
  · rintro ⟨hv, hw, hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with ⟨h1, hl⟩ | rfl
    · rcases v with ⟨b, p⟩
      rcases w with ⟨b', q⟩
      obtain rfl : b = b' := h1
      cases b
      · exact .inl (.inl ⟨p, hv, q, hw, hl, rfl, rfl⟩)
      · refine .inl (.inr (.inl ⟨π.symm p, hv, π.symm q, hw, ?_, ?_, ?_⟩))
        · simpa using hl
        · simp
        · simp
    · rcases v with ⟨_ | _, q⟩
      · exact .inl (.inr (.inr ⟨q, hv, rfl, rfl⟩))
      · exact .inr (.inr (.inr ⟨π.symm q, hv, rfl, by simp⟩))

theorem adj_oth {π : Equiv.Perm (Fin n)} {U : Finset (Fin n)} {v : Bool × Fin n}
    (h : spokeAt π v ∈ U) : (restGraph π U).Adj v (oth π v) :=
  (adj_iff π U _ _).2 ⟨h, by rwa [spokeAt_oth], fun e ↦ oth_fst π v (congrArg Prod.fst e).symm,
    .inr rfl⟩

/-- The spokes with labels in `U` are a perfect matching. -/
theorem spokeMate_isMate (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    IsMateFunction (restGraph π U) (spokeMate π U) := by
  refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v w h ↦ ?_⟩
  · by_cases h : spokeAt π v ∈ U
    · simp only [spokeMate_eq, h, ↓reduceIte, spokeAt_oth, oth_oth]
    · simp only [spokeMate_eq, h, ↓reduceIte]
  · by_cases h : spokeAt π v ∈ U
    · simp only [spokeMate_eq, h, ↓reduceIte]
      exact adj_oth h
    · simp only [spokeMate_eq, h, ↓reduceIte, ne_eq, not_true_eq_false] at hv
  · have hU := ((adj_iff π U _ _).1 h).1
    simp only [spokeMate_eq, hU, ↓reduceIte]
    exact fun e ↦ oth_fst π v (congrArg Prod.fst e)

open scoped Classical in
/-- The edges of a perfect matching of the remaining graph and the spokes outside `U`. -/
noncomputable def edges (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (ν : Bool × Fin n → Bool × Fin n) :
    Finset (PEdge n) :=
  Finset.univ.filter fun e ↦
    Sum.elim (fun v : Bool × Fin n ↦ ν v = (v.1, finRotate n v.2))
      (fun x ↦ x ∉ U ∨ ν (false, x) = (true, π x)) e

theorem rot_ne (hn : 3 ≤ n) (q : Fin n) : finRotate n q ≠ q := by
  intro h
  have h1 := Sign.rot_val q
  rw [h] at h1
  split_ifs at h1 <;> omega

theorem rot_rot_ne (hn : 3 ≤ n) (q : Fin n) : finRotate n (finRotate n q) ≠ q := by
  intro h
  have h1 := Sign.rot_val q
  have h2 := Sign.rot_val (finRotate n q)
  rw [h] at h2
  split_ifs at h1 h2 <;> omega

/-- A mate function is not the identity exactly at the slots of the labels in `U`. -/
theorem mate_eq_self {π : Equiv.Perm (Fin n)} {U : Finset (Fin n)}
    {ν : Bool × Fin n → Bool × Fin n} (hν : IsMateFunction (restGraph π U) ν) {v : Bool × Fin n}
    (h : spokeAt π v ∉ U) : ν v = v := by
  by_contra hv
  exact h ((adj_iff π U _ _).1 (hν.2.1 v hv)).1

theorem edges_isPerfect (hn : 3 ≤ n) {π : Equiv.Perm (Fin n)} {U : Finset (Fin n)}
    {ν : Bool × Fin n → Bool × Fin n} (hν : IsMateFunction (restGraph π U) ν) :
    (permGraph π).IsPerfectMatching (edges π U ν) := by
  rintro ⟨b, q⟩
  have swap : ∀ v w, ν v = w ↔ ν w = v :=
    fun v w ↦ ⟨fun h ↦ h ▸ hν.1 v, fun h ↦ h ▸ hν.1 w⟩
  obtain ⟨r, hr⟩ : ∃ r, finRotate n r = q := ⟨(finRotate n).symm q, Equiv.apply_symm_apply _ _⟩
  have hr' : (finRotate n).symm q = r := by
    rw [← hr, Equiv.symm_apply_apply]
  have hrq : r ≠ q := fun h ↦ rot_ne hn r (by rw [hr, h])
  have hr2 : r ≠ finRotate n q := fun h ↦ rot_rot_ne hn r (by rw [hr, ← h])
  have e1 : (Sum.inl (b, q) : PEdge n) ∈ edges π U ν ↔ ν (b, q) = (b, finRotate n q) := by
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl]
  have e2 : (Sum.inl (b, r) : PEdge n) ∈ edges π U ν ↔ ν (b, q) = (b, r) := by
    rw [swap]
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl, hr]
  have e3 : (Sum.inr (spokeAt π (b, q)) : PEdge n) ∈ edges π U ν ↔
      spokeAt π (b, q) ∉ U ∨ ν (b, q) = oth π (b, q) := by
    cases b
    · simp [edges, spokeAt, oth]
    · rw [swap]
      simp [edges, spokeAt, oth]
  rw [Cover.degreeIn_perm, hr']
  simp only [Cover.ind, e1, e2, e3]
  by_cases hU : spokeAt π (b, q) ∈ U
  · have hne := hν.2.2 _ _ (adj_oth hU)
    have ho := oth_fst π (b, q)
    have h := ((adj_iff π U _ _).1 (hν.2.1 _ hne)).2.2.2
    rcases h with ⟨h1, h2 | h2⟩ | h
    · have h3 : ν (b, q) = (b, finRotate n q) := Prod.ext h1.symm h2.symm
      have h4 : (b, finRotate n q) ≠ oth π (b, q) := fun e ↦ ho (congrArg Prod.fst e).symm
      simp only [h3, h4, hU, hr2.symm, Prod.mk.injEq, true_and, not_true_eq_false, or_self,
        ↓reduceIte]
    · have h3 : ν (b, q) = (b, r) :=
        Prod.ext h1.symm ((finRotate n).injective (h2.trans hr.symm))
      have h4 : (b, r) ≠ oth π (b, q) := fun e ↦ ho (congrArg Prod.fst e).symm
      simp only [h3, h4, hU, hr2, Prod.mk.injEq, true_and, not_true_eq_false, or_self, ↓reduceIte]
    · have h4 : ∀ s, oth π (b, q) ≠ (b, s) := fun s e ↦ ho (by rw [e])
      simp [h, h4]
  · have h := mate_eq_self hν hU
    simp only [h, hU, (rot_ne hn q).symm, hrq.symm, Prod.mk.injEq, and_false, not_false_eq_true,
      true_or, ↓reduceIte]

/-- **Section 4.1.** If no proper support contains `X`, the spokes are the only perfect matching
of the graph that remains when the slots of the labels outside `U` are deleted. -/
theorem uniqueStatement : Search.UniqueStatement := by
  intro n π hn hn3 X U hX hXU
  refine ⟨spokeMate_isMate π U, fun ν hν ↦ ?_⟩
  have hS := hX _ (Sign.support_of_matching hn (edges_isPerfect hn3 hν)) fun x hx ↦ by
    rw [Cover.mem_spokes]
    simp [edges, Finset.disjoint_left.1 hXU hx]
  have key : ∀ x ∈ U, ν (false, x) = (true, π x) := by
    intro x hx
    have h := Finset.mem_univ x
    rw [← hS, Cover.mem_spokes] at h
    simpa [edges, hx] using h
  funext v
  rw [spokeMate_eq]
  split_ifs with h
  · rcases v with ⟨_ | _, q⟩
    · exact key q h
    · have h1 := key _ h
      have h2 := hν.1 (false, π.symm q)
      simp only [spokeAt] at h1
      rw [h1] at h2
      simpa [oth] using h2
  · exact mate_eq_self hν h

/-- **Section 4.1, the bridge.** Some spoke of `U` is the only edge between the two sides of a
partition of the slots. -/
theorem bridgeStatement : Search.BridgeStatement := by
  classical
  intro n π hn hn3 X U hX hXU hne
  obtain ⟨u, hu⟩ := hne
  obtain ⟨h1, h2⟩ := uniqueStatement n π hn hn3 X U hX hXU
  obtain ⟨v, hv, hb⟩ := Kotzig.kotzigStatement _ (restGraph π U) _ h1 h2
    ⟨(false, u), _, adj_oth (v := (false, u)) hu⟩
  have hvU : spokeAt π v ∈ U := by
    by_contra h
    exact hv (by simp only [spokeMate_eq, h, ↓reduceIte])
  obtain ⟨x, hx, hb⟩ : ∃ x ∈ U, ¬ ((restGraph π U).deleteEdges
      {s((false, x), (true, π x))}).Reachable (false, x) (true, π x) := by
    simp only [spokeMate_eq, hvU, ↓reduceIte] at hb
    rcases v with ⟨_ | _, q⟩
    · exact ⟨q, hvU, hb⟩
    · refine ⟨π.symm q, hvU, fun h ↦ hb ?_⟩
      rw [Equiv.apply_symm_apply, Sym2.eq_swap] at h
      exact h.symm
  have step : ∀ a b, (restGraph π U).Adj a b →
      s(a, b) ≠ s((false, x), (true, π x)) →
      decide (((restGraph π U).deleteEdges
        {s((false, x), (true, π x))}).Reachable (false, x) a) =
      decide (((restGraph π U).deleteEdges
        {s((false, x), (true, π x))}).Reachable (false, x) b) := by
    intro a b hab hs
    have hd : ((restGraph π U).deleteEdges {s((false, x), (true, π x))}).Adj a b :=
      SimpleGraph.deleteEdges_adj.2 ⟨hab, hs⟩
    have hr := hd.reachable
    exact decide_eq_decide.2 ⟨fun h ↦ h.trans hr, fun h ↦ h.trans hr.symm⟩
  refine ⟨x, hx, fun w ↦ decide (((restGraph π U).deleteEdges
    {s((false, x), (true, π x))}).Reachable (false, x) w), by simp, by simpa using hb,
    fun y hy hyx ↦ ?_, fun y hy z hz hl ↦ ?_, fun y hy z hz hl ↦ ?_⟩
  · exact step _ _ (adj_oth (v := (false, y)) hy) (by simp [hyx])
  · by_cases hyz : y = z
    · rw [hyz]
    · exact step _ _ ((adj_iff π U _ _).2 ⟨hy, hz, by simpa using hyz, .inl ⟨rfl, hl⟩⟩) (by simp)
  · by_cases hyz : y = z
    · rw [hyz]
    · exact step _ _ ((adj_iff π U _ _).2 ⟨by simpa [spokeAt] using hy,
        by simpa [spokeAt] using hz, by simpa using hyz, .inl ⟨rfl, hl⟩⟩) (by simp)

end SUnique
end PfaffianPermutation
end GraphPuzzles
