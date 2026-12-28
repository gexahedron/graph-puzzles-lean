module

public import GraphPuzzles.SignedFlowSix.Statements
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Stars, bridges and vertex deletion in signed cubic graphs

Auxiliary facts for Proposition 6.1 (i) of *Graph Puzzles V.7*: sums over the edge ends at a
vertex, a bridgeless cubic graph has no loops, a bipartite cubic graph is bridgeless, and a
connected bridgeless graph stays connected after the deletion of a cubic vertex.
-/

namespace GraphPuzzles.SignedFlowSix.ReplStruct

open LoopMultigraph

variable {S : SG}

theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  revert k
  decide

/-- The degree as a sum over edge ends. -/
theorem degree_eq (S : SG) (v : S.V) :
    S.graph.degree v = ∑ e, ∑ i, if S.graph.endAt e i = v then 1 else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun e i ↦ if S.graph.endAt e i = v then 1 else 0),
    ← Finset.card_filter]
  exact Fintype.card_subtype _

/-- A sum over the edge ends at the centre of a star. -/
theorem star_ends_sum {M : Type*} [AddCommMonoid M] {u : S.V} {a : Fin 3 → S.E × Fin 2}
    (ha : S.IsStar u a) (g : S.E → Fin 2 → M) :
    ∑ e, ∑ i, (if S.graph.endAt e i = u then g e i else 0) = ∑ j, g (a j).1 (a j).2 := by
  rw [← Fintype.sum_prod_type' (f := fun e i ↦ if S.graph.endAt e i = u then g e i else 0),
    ← Finset.sum_filter]
  have h : (Finset.univ.filter fun h : S.E × Fin 2 ↦ S.graph.endAt h.1 h.2 = u)
      = Finset.univ.image a := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨ha.all h, fun ⟨i, hi⟩ ↦ hi ▸ ha.atVertex i⟩
  rw [h, Finset.sum_image fun i _ j _ hij ↦ ha.inj hij]

/-- The two ends of a star edge. -/
theorem star_ends {u : S.V} {a : Fin 3 → S.E × Fin 2} (ha : S.IsStar u a) (j : Fin 3) (i : Fin 2) :
    (S.graph.endAt (a j).1 i = u ∧ i = (a j).2) ∨
      (S.graph.endAt (a j).1 i = S.otherEnd (a j) ∧ i = Fin.rev (a j).2) := by
  have h2 : i = (a j).2 ∨ i = Fin.rev (a j).2 := by
    generalize (a j).2 = k
    revert i k
    decide
  rcases h2 with h | h
  · exact Or.inl ⟨h ▸ ha.atVertex j, h⟩
  · exact Or.inr ⟨by rw [h]; rfl, h⟩

/-- Different members of a star belong to different edges. -/
theorem star_fst_inj {u : S.V} {a : Fin 3 → S.E × Fin 2} (ha : S.IsStar u a) :
    Function.Injective fun j ↦ (a j).1 := by
  intro j k hjk
  have hjk' : (a j).1 = (a k).1 := hjk
  rcases star_ends ha j (a k).2 with h | h
  · exact ha.inj (Prod.ext hjk' h.2.symm)
  · exact absurd (h.1.symm.trans (hjk' ▸ ha.atVertex k)) (ha.noLoop j)

/-- The edges of the star are those that meet its centre. -/
theorem star_edge_iff {u : S.V} {a : Fin 3 → S.E × Fin 2} (ha : S.IsStar u a) (e : S.E) :
    (¬ ∀ i, S.graph.endAt e i ≠ u) ↔ ∃ j, (a j).1 = e := by
  constructor
  · intro h
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := ha.all (e, i) hi
    exact ⟨j, by rw [hj]⟩
  · rintro ⟨j, rfl⟩ h
    exact h _ (ha.atVertex j)

/-- A sum over all edges, split into the edges that avoid the centre of a star and the star. -/
theorem star_edge_sum {M : Type*} [AddCommMonoid M] {u : S.V} {a : Fin 3 → S.E × Fin 2}
    (ha : S.IsStar u a) (f : S.E → M) :
    ∑ e, f e = (∑ e : {e : S.E // ∀ i, S.graph.endAt e i ≠ u}, f e.1) + ∑ j, f (a j).1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e ↦ ∀ i, S.graph.endAt e i ≠ u) f]
  congr 1
  · exact Finset.sum_subtype _ (by simp) f
  · have h : (Finset.univ.filter fun e ↦ ¬ ∀ i, S.graph.endAt e i ≠ u)
        = Finset.univ.image fun j ↦ (a j).1 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact star_edge_iff ha e
    rw [h, Finset.sum_image fun i _ j _ hij ↦ star_fst_inj ha hij]

/-- A bridgeless cubic graph has no loops. -/
theorem no_loop (hc : S.IsCubic) (hb : S.IsBridgeless) (e : S.E) :
    S.graph.endAt e 0 ≠ S.graph.endAt e 1 := by
  intro hl
  set v := S.graph.endAt e 0 with hv
  set k : S.E → ℕ := fun f ↦ ∑ i, if S.graph.endAt f i = v then 1 else 0 with hk
  have hsum : ∑ f, k f = 3 := (degree_eq S v).symm.trans (hc v)
  have hke : k e = 2 := by
    simp only [hk]
    rw [Fin.sum_univ_two, ite_eq_left hv.symm, ite_eq_left hl.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), hke] at hsum
  have h1 : ∑ f ∈ Finset.univ.erase e, k f = 1 := by omega
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ Finset.univ.erase e, k f ≠ 0 := by
    apply Finset.exists_ne_zero_of_sum_ne_zero
    omega
  rw [← Finset.add_sum_erase _ _ hf] at h1
  have hf1 : k f = 1 := by omega
  have hrest : ∑ g ∈ (Finset.univ.erase e).erase f, k g = 0 := by omega
  have hz : ∀ g, g ≠ e → g ≠ f → k g = 0 := fun g h1 h2 ↦
    Finset.sum_eq_zero_iff.mp hrest g (by simp [h1, h2])
  have hiff : ∀ g, k g ≠ 1 → (S.graph.endAt g 0 = v ↔ S.graph.endAt g 1 = v) := by
    intro g hg
    simp only [hk, Fin.sum_univ_two] at hg
    by_cases h0 : S.graph.endAt g 0 = v <;> by_cases h1 : S.graph.endAt g 1 = v <;>
      simp [h0, h1] at hg ⊢
  have hcol := hb f (fun w ↦ decide (w = v)) (fun g hg ↦ by
    have : k g ≠ 1 := by
      by_cases hge : g = e
      · rw [hge, hke]; decide
      · rw [hz g hge hg]; decide
    simpa using hiff g this)
  simp only [decide_eq_decide] at hcol
  simp only [hk, Fin.sum_univ_two] at hf1
  by_cases h0 : S.graph.endAt f 0 = v
  · simp [h0, hcol.mp h0] at hf1
  · simp [h0, mt hcol.mpr h0] at hf1

/-- In a cubic graph without loops, the numbered edge ends at a vertex form a star. -/
theorem exists_star (hc : S.IsCubic) (hl : ∀ e, S.graph.endAt e 0 ≠ S.graph.endAt e 1)
    {num : S.E × Fin 2 → Fin 3} (hn : S.IsNumbering num) (v : S.V) :
    ∃ a, S.IsStar v a ∧ ∀ i, num (a i) = i := by
  have hcard : Fintype.card (S.graph.halfEdgesAt v) = Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    exact hc v
  have hinj : Function.Injective fun h : S.graph.halfEdgesAt v ↦ num h.1 := by
    intro h h' he
    by_contra hne
    exact hn h.1 h'.1 (fun h2 ↦ hne (Subtype.ext h2)) (h.2.trans h'.2.symm) he
  have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2
  choose a ha using hsurj
  refine ⟨fun i ↦ (a i).1, ⟨?_, fun i ↦ (a i).2, ?_, ?_⟩, ha⟩
  · intro i j hij
    rw [← ha i, ← ha j]
    exact congrArg num hij
  · intro h hh
    exact ⟨num h, congrArg Subtype.val (hinj (a₁ := a (num h)) (a₂ := ⟨h, hh⟩) (ha _))⟩
  · intro i hi
    have h1 : S.graph.endAt (a i).1.1 (a i).1.2 = v := (a i).2
    have h2 : S.graph.endAt (a i).1.1 (Fin.rev (a i).1.2) = v := hi
    rcases fin2_cases (a i).1.2 with h | h
    · rw [h] at h1 h2
      exact hl _ (h1.trans h2.symm)
    · rw [h] at h1 h2
      exact hl _ (h2.trans h1.symm)

/-- A bipartite cubic graph is bridgeless. -/
theorem bridgeless_of_bipartite (hc : S.IsCubic) (hb : S.IsBipartite) : S.IsBridgeless := by
  obtain ⟨c, hc2⟩ := hb
  intro e d hd
  by_contra hne
  set s : S.V → ℤ := fun v ↦
    if d v = d (S.graph.endAt e 0) then (if c v then 1 else -1) else 0 with hs
  have key : ∑ v, s v * (S.graph.degree v : ℤ) = ∑ f, ∑ i, s (S.graph.endAt f i) := by
    simp_rw [degree_eq, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hother : ∀ f, f ≠ e → ∑ i, s (S.graph.endAt f i) = 0 := by
    intro f hf
    have h1 := hd f hf
    have h2 := hc2 f
    rw [Fin.sum_univ_two]
    simp only [hs, ← h1]
    by_cases hK : d (S.graph.endAt f 0) = d (S.graph.endAt e 0)
    · simp only [ite_eq_left hK]
      cases h3 : c (S.graph.endAt f 0) <;> cases h4 : c (S.graph.endAt f 1) <;>
        simp [h3, h4] at h2 ⊢
    · simp only [ite_eq_right hK, add_zero]
  rw [Finset.sum_eq_single e (fun f _ hf ↦ hother f hf) (by simp), Fin.sum_univ_two] at key
  have h1 : s (S.graph.endAt e 1) = 0 := by
    simp only [hs]
    exact ite_eq_right fun h ↦ hne h.symm
  have h0 : s (S.graph.endAt e 0) = 1 ∨ s (S.graph.endAt e 0) = -1 := by
    simp only [hs]
    cases c (S.graph.endAt e 0) <;> simp
  have h3 : ∑ v, s v * (S.graph.degree v : ℤ) = 3 * ∑ v, s v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hc v]
    push_cast
    ring
  rw [h3, h1] at key
  omega

/-- After the deletion of the centre of a star, a connected bridgeless graph is connected. -/
theorem delete_connected (hconn : S.IsConnected) (hb : S.IsBridgeless) {u : S.V}
    {a : Fin 3 → S.E × Fin 2} (ha : S.IsStar u a) (c : S.V → Bool)
    (hc : ∀ e, (∀ i, S.graph.endAt e i ≠ u) → c (S.graph.endAt e 0) = c (S.graph.endAt e 1))
    {x y : S.V} (hx : x ≠ u) (hy : y ≠ u) : c x = c y := by
  obtain ⟨K, i0, hK⟩ : ∃ K : Bool, ∃ i0 : Fin 3, ∀ i, i ≠ i0 → c (S.otherEnd (a i)) = K := by
    generalize (fun i ↦ c (S.otherEnd (a i))) = g
    have : ∀ g : Fin 3 → Bool, ∃ K : Bool, ∃ i0 : Fin 3, ∀ i, i ≠ i0 → g i = K := by decide
    exact this fun i ↦ c (S.otherEnd (a i))
  set d : S.V → Bool := Function.update c u K with hd
  have hdu : d u = K := by simp [hd]
  have hdn : ∀ w, w ≠ u → d w = c w := fun w hw ↦ by simp [hd, hw]
  have h1 : ∀ f, f ≠ (a i0).1 → d (S.graph.endAt f 0) = d (S.graph.endAt f 1) := by
    intro f hf
    by_cases hav : ∀ i, S.graph.endAt f i ≠ u
    · rw [hdn _ (hav 0), hdn _ (hav 1)]
      exact hc f hav
    · obtain ⟨j, rfl⟩ := (star_edge_iff ha f).mp hav
      have hj : j ≠ i0 := fun h ↦ hf (by rw [h])
      have hall : ∀ i, d (S.graph.endAt (a j).1 i) = K := by
        intro i
        rcases star_ends ha j i with h | h
        · rw [h.1, hdu]
        · rw [h.1, hdn _ (ha.noLoop j), hK j hj]
      rw [hall, hall]
  have h2 := hconn d fun f ↦ by
    by_cases hf : f = (a i0).1
    · rw [hf]
      exact hb _ d h1
    · exact h1 f hf
  rw [← hdn x hx, ← hdn y hy]
  exact h2 x y

end GraphPuzzles.SignedFlowSix.ReplStruct
