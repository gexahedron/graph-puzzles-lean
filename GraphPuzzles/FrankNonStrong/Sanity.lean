module

public import GraphPuzzles.FrankNonStrong.Claims
public import GraphPuzzles.FrankNonStrong.SanityPair
public import GraphPuzzles.Petersen.PetersenMatching
public import GraphPuzzles.FlowPolynomial.Petersen
public import GraphPuzzles.RemovableCircuits.PetersenPair

@[expose] public section

/-!
# Checks of the definitions

* `isSnark_iff_isProperSnark`: the snarks of `Defs.lean` are the proper snarks of `Bricks`.
* The Petersen graph is a snark; it is bicritical, critical and non-strong; it is hypohamiltonian,
  some circuit contains all its vertices but one, and it has a 2-factor that consists of two
  circuits. So the hypotheses of Theorem 1.2 and Corollary 1.3 other than "not the Petersen graph"
  hold for it.
* The Petersen graph has no Frank pair (`petersen_not_hasPair` in `SanityPair.lean`), so it has to
  be excluded in these results.

Nothing in the formalization depends on this file.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Sanity

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-- The definition of a snark in this paper agrees with `LoopMultigraph.IsProperSnark`. -/
theorem isSnark_iff_isProperSnark {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) : IsSnark G ↔ G.IsProperSnark :=
  Pre.isSnark_iff

/-! ### The Petersen graph is a snark -/

/-- Every edge set of the Petersen graph with all degrees even is empty or has at least five
edges: a search over the fifteen edges that stops at the first vertex of odd degree. -/
def evenCheck : Bool :=
  Pair.all fun b9 ↦
  Pair.all fun b12 ↦
  Pair.all fun b14 ↦
  Pair.imp (!(b9 ^^ b12 ^^ b14)) <|
  Pair.all fun b6 ↦
  Pair.all fun b11 ↦
  Pair.imp (!(b6 ^^ b11 ^^ b14)) <|
  Pair.all fun b3 ↦
  Pair.all fun b4 ↦
  Pair.imp (!(b3 ^^ b4 ^^ b9)) <|
  Pair.all fun b0 ↦
  Pair.all fun b1 ↦
  Pair.imp (!(b0 ^^ b1 ^^ b6)) <|
  Pair.all fun b5 ↦
  Pair.imp (!(b0 ^^ b4 ^^ b5)) <|
  Pair.all fun b7 ↦
  Pair.all fun b10 ↦
  Pair.imp (!(b7 ^^ b10 ^^ b12)) <|
  Pair.all fun b13 ↦
  Pair.imp (!(b5 ^^ b10 ^^ b13)) <|
  Pair.all fun b2 ↦
  Pair.imp (!(b1 ^^ b2 ^^ b7)) <|
  Pair.all fun b8 ↦
  Pair.imp (!(b2 ^^ b3 ^^ b8)) <|
  Pair.imp (!(b8 ^^ b11 ^^ b13)) <|
  (fun n ↦ n == 0 || Nat.ble 5 n) (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat +
    b5.toNat + b6.toNat + b7.toNat +
    b8.toNat + b9.toNat + b10.toNat + b11.toNat + b12.toNat + b13.toNat + b14.toNat)

set_option maxRecDepth 100000 in
theorem evenCheck_eq : evenCheck = true := by decide +kernel

/-- The three edges at a vertex. -/
def star : Fin 10 → Fin 3 → Fin 15 :=
  ![![0, 4, 5],
    ![0, 1, 6],
    ![1, 2, 7],
    ![2, 3, 8],
    ![3, 4, 9],
    ![5, 10, 13],
    ![6, 11, 14],
    ![7, 10, 12],
    ![8, 11, 13],
    ![9, 12, 14]]

theorem even_sets (b : Fin 15 → Bool)
    (hv : ∀ v, (!(b (star v 0) ^^ b (star v 1) ^^ b (star v 2))) = true) :
    (fun n ↦ n == 0 || Nat.ble 5 n) ((b 0).toNat + (b 1).toNat + (b 2).toNat + (b 3).toNat +
    (b 4).toNat + (b 5).toNat + (b 6).toNat + (b 7).toNat +
    (b 8).toNat + (b 9).toNat + (b 10).toNat + (b 11).toNat + (b 12).toNat + (b 13).toNat +
    (b 14).toNat) = true := by
  have h := evenCheck_eq
  replace h := Pair.of_all h (b 9)
  replace h := Pair.of_all h (b 12)
  replace h := Pair.of_all h (b 14)
  replace h := Pair.of_imp h (hv 9)
  replace h := Pair.of_all h (b 6)
  replace h := Pair.of_all h (b 11)
  replace h := Pair.of_imp h (hv 6)
  replace h := Pair.of_all h (b 3)
  replace h := Pair.of_all h (b 4)
  replace h := Pair.of_imp h (hv 4)
  replace h := Pair.of_all h (b 0)
  replace h := Pair.of_all h (b 1)
  replace h := Pair.of_imp h (hv 1)
  replace h := Pair.of_all h (b 5)
  replace h := Pair.of_imp h (hv 0)
  replace h := Pair.of_all h (b 7)
  replace h := Pair.of_all h (b 10)
  replace h := Pair.of_imp h (hv 7)
  replace h := Pair.of_all h (b 13)
  replace h := Pair.of_imp h (hv 5)
  replace h := Pair.of_all h (b 2)
  replace h := Pair.of_imp h (hv 2)
  replace h := Pair.of_all h (b 8)
  replace h := Pair.of_imp h (hv 3)
  replace h := Pair.of_imp h (hv 8)
  exact h

theorem degreeIn_star (F : Finset (Fin 15)) (v : Fin 10) : petersen.degreeIn F v =
    (decide (star v 0 ∈ F)).toNat + (decide (star v 1 ∈ F)).toNat +
      (decide (star v 2 ∈ F)).toNat := by
  have key : ∀ v e, (∑ i : Fin 2, if petersen.endAt e i = v then 1 else 0) =
      (if e = star v 0 then 1 else 0) + (if e = star v 1 then 1 else 0) +
        (if e = star v 2 then 1 else 0) := by decide +kernel
  rw [RemovableCircuits.Petersen.degreeIn_eq_three F v _ _ _ (key v)]
  simp only [Bool.toNat, Bool.cond_decide]

/-- The Petersen graph has girth at least five. -/
theorem petersen_girth : GirthAtLeast petersen 5 := by
  intro C
  have h := even_sets (fun e ↦ decide (e ∈ C.edges)) fun v ↦ by
    have hd := RemovableCircuits.Petersen.degreeIn_circuit C v
    rw [degreeIn_star] at hd
    revert hd
    generalize decide (star v 0 ∈ C.edges) = p
    generalize decide (star v 1 ∈ C.edges) = q
    generalize decide (star v 2 ∈ C.edges) = r
    revert p q r
    decide
  have hs : C.edges.card = ∑ e : Fin 15, (decide (e ∈ C.edges)).toNat := by
    simp [Bool.toNat]
  have h0 := C.nonempty.card_pos
  simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  simp only [Fin.sum_univ_castSucc, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add] at hs
  change C.edges.card = (decide (0 ∈ C.edges)).toNat + (decide (1 ∈ C.edges)).toNat +
    (decide (2 ∈ C.edges)).toNat + (decide (3 ∈ C.edges)).toNat + (decide (4 ∈
    C.edges)).toNat + (decide (5 ∈ C.edges)).toNat + (decide (6 ∈ C.edges)).toNat + (decide
    (7 ∈ C.edges)).toNat + (decide (8 ∈ C.edges)).toNat + (decide (9 ∈ C.edges)).toNat +
    (decide (10 ∈ C.edges)).toNat + (decide (11 ∈ C.edges)).toNat + (decide (12 ∈
    C.edges)).toNat + (decide (13 ∈ C.edges)).toNat + (decide (14 ∈ C.edges)).toNat at hs
  omega

set_option maxRecDepth 100000 in
/-- At least four edges leave a set of five vertices. -/
theorem five_cut : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    let b : Fin 10 → Bool := ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
    (Finset.univ.filter fun v ↦ b v = true).card = 5 →
      4 ≤ (Finset.univ.filter fun e : Fin 15 ↦
        b (petersen.endAt e 0) ≠ b (petersen.endAt e 1)).card := by
  decide +kernel

/-- The Petersen graph is cyclically 4-edge-connected. -/
theorem petersen_cyclic : NoCyclicCutBelow petersen 4 := by
  rintro X ⟨h1, h2⟩
  have c1 := Pre.girth_le petersen_girth h1
  have c2 := Pre.girth_le petersen_girth h2
  have hc := Finset.card_add_card_compl X
  rw [Fintype.card_fin] at hc
  have h := five_cut (decide (0 ∈ X)) (decide (1 ∈ X)) (decide (2 ∈ X)) (decide (3 ∈ X))
    (decide (4 ∈ X)) (decide (5 ∈ X)) (decide (6 ∈ X)) (decide (7 ∈ X)) (decide (8 ∈ X))
    (decide (9 ∈ X))
  have hb : ![decide (0 ∈ X), decide (1 ∈ X), decide (2 ∈ X), decide (3 ∈ X), decide (4 ∈ X),
      decide (5 ∈ X), decide (6 ∈ X), decide (7 ∈ X), decide (8 ∈ X), decide (9 ∈ X)] =
      fun v : Fin 10 ↦ decide (v ∈ X) := by
    funext v
    fin_cases v <;> rfl
  simp only [hb] at h
  have hX : (Finset.univ.filter fun v : Fin 10 ↦ decide (v ∈ X) = true) = X := by
    ext v
    simp
  rw [hX] at h
  refine (h (by omega)).trans (le_of_eq ?_)
  unfold cutCard
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Crosses, ne_eq, decide_eq_decide]
  tauto

/-- The Petersen graph is a snark. -/
theorem petersen_isSnark : IsSnark petersen where
  connected := petersen_isConnected
  simple := petersen_isSimple
  cubic := petersen_degree
  girth := petersen_girth
  cyclic := petersen_cyclic
  uncolourable := by
    rw [← Pre.properOff_iff petersen_isSimple.loopless]
    exact FlowPolynomial.petersen_not_colourable

/-! ### Critical and bicritical -/

/-- For each pair of vertices `u, v` a colouring of the edges with no end in `{u, v}`: the colour
of the edge `e` is the digit number `e` in base three. -/
def codes : Fin 10 → Fin 10 → ℕ :=
  ![
    ![0, 7455510, 5242239, 3034098, 2485170, 9603855, 96237, 11193804, 9649782, 1612557],
    ![7455510, 0, 8076672, 866295, 6510699, 4837671, 173043, 229905, 4942890, 310824],
    ![5242239, 8076672, 0, 11692998, 13293558, 932472, 105543, 401517, 572103, 421200],
    ![3034098, 866295, 11692998, 0, 828390, 5847393, 1122501, 6379320, 5906928, 238224],
    ![2485170, 6510699, 13293558, 828390, 0, 4795365, 3731268, 7979880, 537519, 3201285],
    ![9603855, 4837671, 932472, 5847393, 4795365, 0, 549129, 4797741, 572367, 19146],
    ![96237, 173043, 105543, 1122501, 3731268, 549129, 0, 13557, 536250, 70608],
    ![11193804, 229905, 401517, 6379320, 7979880, 4797741, 13557, 0, 4784862, 192162],
    ![9649782, 4942890, 572103, 5906928, 537519, 572367, 536250, 4784862, 0, 6267],
    ![1612557, 310824, 421200, 238224, 3201285, 19146, 70608, 192162, 6267, 0]]

/-- The colouring with the given code. -/
def colour (n : ℕ) (e : Fin 15) : Fin 3 := ⟨n / 3 ^ e.val % 3, Nat.mod_lt _ (by decide)⟩

/-- The codes give proper colourings of the graphs without two vertices. -/
theorem codes_ok : ∀ u v : Fin 10, u ≠ v → ∀ e f : Fin 15, e ≠ f →
    (∀ i, petersen.endAt e i ≠ u ∧ petersen.endAt e i ≠ v) →
    (∀ i, petersen.endAt f i ≠ u ∧ petersen.endAt f i ≠ v) →
    ∀ i j, petersen.endAt e i = petersen.endAt f j →
      colour (codes u v) e ≠ colour (codes u v) f := by
  decide +kernel

/-- Every pair of distinct vertices of the Petersen graph is non-removable. -/
theorem petersen_isBicriticalSnark : IsBicriticalSnark petersen := by
  intro u v huv
  have key : ∀ e : {e : Fin 15 // Inside petersen ({u, v} : Finset (Fin 10))ᶜ e}, ∀ i,
      petersen.endAt e.1 i ≠ u ∧ petersen.endAt e.1 i ≠ v := by
    rintro ⟨e, h0, h1⟩ i
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at h0 h1
    fin_cases i
    exacts [h0, h1]
  refine ⟨huv, fun e ↦ colour (codes u v) e.1, fun e f hef i j hij ↦ ?_⟩
  exact codes_ok u v huv e.1 f.1 (fun h ↦ hef (Subtype.ext h)) (key e) (key f) i j
    (congrArg Subtype.val hij)

/-- Every edge of the Petersen graph is critical. -/
theorem petersen_isCritical : IsCritical petersen := fun e ↦
  petersen_isBicriticalSnark _ _ (petersen_isSimple.loopless e)

/-- The Petersen graph is non-strong. -/
theorem petersen_isNonStrong : IsNonStrong petersen := ⟨0, petersen_isCritical 0⟩

/-! ### Circuits through all vertices but one -/

/-- The first edge of a circuit that omits the given vertex. -/
def firstEdge : Fin 10 → Fin 15 := ![1, 4, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The other edges of the circuit, in cyclic order. -/
def otherEdges : Fin 10 → List (Fin 15) :=
  ![[2, 3, 9, 12, 10, 13, 11, 6],
    [3, 2, 7, 12, 14, 11, 13, 5],
    [6, 11, 8, 3, 9, 12, 10, 5],
    [1, 7, 10, 13, 11, 14, 9, 4],
    [1, 2, 8, 11, 14, 12, 10, 5],
    [1, 7, 12, 14, 11, 8, 3, 4],
    [1, 2, 8, 13, 10, 12, 9, 4],
    [1, 2, 3, 9, 14, 11, 13, 5],
    [6, 14, 9, 3, 2, 7, 10, 5],
    [6, 11, 13, 10, 7, 2, 3, 4]]

/-- A circuit of the Petersen graph through all vertices except `w`. -/
def nearCircuit (w : Fin 10) : petersen.OrdinaryCircuit where
  edges := (firstEdge w :: otherEdges w).toFinset
  nonempty := ⟨firstEdge w, by simp⟩
  connected := RemovableCircuits.Petersen.edgeConnected_of_chain _ _ _
    (by revert w; decide +kernel)
  twoRegular := by revert w; decide +kernel

theorem petersen_hasCircuitOn (w : Fin 10) : HasCircuitOn petersen (Finset.univ.erase w) :=
  ⟨nearCircuit w, by revert w; decide +kernel⟩

/-- Some circuit of the Petersen graph contains all vertices but one. -/
theorem petersen_hasNearHamiltonCircuit : HasNearHamiltonCircuit petersen :=
  ⟨0, petersen_hasCircuitOn 0⟩

/-! ### No Hamilton circuit -/

/-- The edges outside a Hamilton circuit would form a perfect matching, hence the cut of a
pentagon, and the circuit would not be connected. -/
theorem petersen_not_hamiltonian : ¬ HasCircuitOn petersen Finset.univ := by
  rintro ⟨C, hC⟩
  have hN : petersen.IsPerfectMatching (Finset.univ \ C.edges) := by
    intro v
    have h1 := degreeIn_add_compl (H := petersen) C.edges v
    rw [petersen_degree, C.twoRegular v (hC ▸ Finset.mem_univ v)] at h1
    omega
  obtain ⟨i, hi⟩ := hN.eq_petersenMatching
  rw [← petersenMatchingShore_dangling] at hi
  have side : ∀ e ∈ C.edges, ∀ j k, petersen.endAt e j ∈ petersenMatchingShore i →
      petersen.endAt e k ∈ petersenMatchingShore i := by
    intro e he
    have h : e ∉ petersen.dangling (petersenMatchingShore i) := by
      rw [← hi]
      simp [he]
    simp only [dangling, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
    intro j k
    fin_cases j <;> fin_cases k
    exacts [id, h.1, h.2, id]
  obtain ⟨r, hr, hreach⟩ := C.connected
  have all : ∀ e ∈ C.edges, ∀ j k, petersen.endAt r j ∈ petersenMatchingShore i ↔
      petersen.endAt e k ∈ petersenMatchingShore i := by
    intro e he
    induction hreach e he with
    | refl => exact fun j k ↦ ⟨side r hr j k, side r hr k j⟩
    | tail _ h ih =>
      obtain ⟨hx, hy, a, b, hab⟩ := h
      intro j k
      rw [ih hx j a, hab]
      exact ⟨side _ hy b k, side _ hy k b⟩
  have ends : ∀ v, petersen.endAt r 0 ∈ petersenMatchingShore i ↔
      v ∈ petersenMatchingShore i := by
    intro v
    obtain ⟨e, he, k, rfl⟩ := petersen.mem_edgeSupport_iff.1 (hC ▸ Finset.mem_univ v)
    exact all e he 0 k
  have two : ∀ i, 0 ∈ petersenMatchingShore i ∧ ∃ v, v ∉ petersenMatchingShore i := by decide
  obtain ⟨h0, v, hv⟩ := two i
  exact hv ((ends v).1 ((ends 0).2 h0))

/-- The Petersen graph is hypohamiltonian. -/
theorem petersen_isHypohamiltonian : IsHypohamiltonian petersen :=
  ⟨petersen_not_hamiltonian, petersen_hasCircuitOn⟩

/-! ### A 2-factor that consists of two circuits -/

/-- The edges of the outer pentagon and of the inner pentagram. -/
def pentagons : Finset (Fin 15) := {0, 1, 2, 3, 4, 10, 11, 12, 13, 14}

theorem comp_pentagons (v : Fin 10) :
    comp petersen pentagons v = comp petersen pentagons (if v < 5 then 0 else 5) := by
  have adj : ∀ a b, (∃ e ∈ pentagons, (petersen.endAt e 0 = a ∧ petersen.endAt e 1 = b) ∨
      (petersen.endAt e 0 = b ∧ petersen.endAt e 1 = a)) → FAdj petersen pentagons a b :=
    fun _ _ h ↦ h
  have h1 : FConn petersen pentagons 0 1 := .single (adj 0 1 (by decide))
  have h2 : FConn petersen pentagons 0 2 := h1.tail (adj 1 2 (by decide))
  have h3 : FConn petersen pentagons 0 3 := h2.tail (adj 2 3 (by decide))
  have h4 : FConn petersen pentagons 0 4 := h3.tail (adj 3 4 (by decide))
  have h7 : FConn petersen pentagons 5 7 := .single (adj 5 7 (by decide))
  have h9 : FConn petersen pentagons 5 9 := h7.tail (adj 7 9 (by decide))
  have h6 : FConn petersen pentagons 5 6 := h9.tail (adj 9 6 (by decide))
  have h8 : FConn petersen pentagons 5 8 := h6.tail (adj 6 8 (by decide))
  refine Fact.comp_eq_of_mem (Fact.mem_comp.2 ?_)
  fin_cases v
  exacts [.refl, h1, h2, h3, h4, .refl, h6, h7, h8, h9]

/-- No edge of the two pentagons joins them. -/
theorem side_of_fconn {a b : Fin 10} (h : FConn petersen pentagons a b) : a < 5 ↔ b < 5 := by
  have key : ∀ e ∈ pentagons, petersen.endAt e 0 < 5 ↔ petersen.endAt e 1 < 5 := by decide
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    exacts [ih.trans (key e he), ih.trans (key e he).symm]

/-- The Petersen graph has a 2-factor that consists of two circuits. -/
theorem petersen_hasTwoCircuitFactor : HasTwoCircuitFactor petersen := by
  refine ⟨pentagons, by unfold IsTwoFactor; decide +kernel, ?_⟩
  have hne : comp petersen pentagons 0 ≠ comp petersen pentagons 5 := by
    intro h
    have h5 : (5 : Fin 10) ∈ comp petersen pentagons 0 := h ▸ Fact.self_mem_comp 5
    exact absurd ((side_of_fconn (Fact.mem_comp.1 h5)).1 (by decide)) (by decide)
  have hc : comps petersen pentagons =
      {comp petersen pentagons 0, comp petersen pentagons 5} := by
    ext K
    rw [Fact.mem_comps, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      rw [comp_pentagons a]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨5, rfl⟩]
  rw [hc, Finset.card_pair hne]

end Sanity
end FrankNonStrong
end GraphPuzzles
