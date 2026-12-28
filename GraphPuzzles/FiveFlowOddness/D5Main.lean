module

public import GraphPuzzles.FiveFlowOddness.D5Basic
public import GraphPuzzles.FiveFlowOddness.CountBMain
public import GraphPuzzles.FiveFlowOddness.Arith5Main

@[expose] public section

/-!
# A minimum counterexample has no cyclic cut of five edges

The numbers of flows on the two shores are written as functions of the values leaving `X`; these
two functions have linear forms and disjoint supports, and the arithmetic of five cut edges gives
one pair or two disjoint pairs separating them. The caps of `D5Basic` exclude this.
-/

namespace GraphPuzzles.FiveFlowOddness.D5

open LoopMultigraph SixFlow D5B

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X Y : Finset V}

omit [DecidableEq E] in
theorem outVal_outVal (y : E → ZMod 5) : outVal G X (outVal G X y) = y := by
  funext e
  unfold outVal
  split_ifs <;> simp

/-- The number of flows on the shore `Y` as a function of the values leaving `X`. -/
noncomputable def count (G : LoopMultigraph V E) (X Y : Finset V) (y : E → ZMod 5) : ℤ :=
  (shoreCount G Y (outVal G X y) : ℤ)

/-- `Y` is one of the two shores of `δ(X)`. -/
abbrev IsShore (X Y : Finset V) : Prop := Y = X ∨ Y = Xᶜ

omit [DecidableEq E] in
theorem ports_shore (h : IsShore X Y) : ports G Y = ports G X := by
  rcases h with rfl | rfl
  · rfl
  · exact ShoreFlow.ports_compl

/-- Being opposite is the same on both shores. -/
theorem opp_shore (h : IsShore X Y) (x : E → ZMod 5) {p q : E} (hp : p ∈ ports G X)
    (hq : q ∈ ports G X) :
    outVal G Y x p + outVal G Y x q = 0 ↔ outVal G X x p + outVal G X x q = 0 := by
  rcases h with rfl | rfl
  · rfl
  · have hb := (ShoreFlow.shoreBasicStatement V E G X).2.2.2.1
    rw [hb x p hp, hb x q hq, ← neg_add, neg_eq_zero]

omit [DecidableEq E] in
theorem tuple_shore (h : IsShore X Y) {y : E → ZMod 5} (hy : IsTuple (ports G X) y) :
    IsPortTuple G Y (outVal G X y) := by
  have hX : IsPortTuple G X (outVal G X y) := by
    refine ⟨fun e he ↦ ?_, by rw [outVal_outVal]; exact hy.2⟩
    unfold outVal
    split_ifs
    · exact hy.1 e he
    · exact neg_ne_zero.2 (hy.1 e he)
  rcases h with rfl | rfl
  · exact hX
  · exact D23.portTuple_compl hX

theorem tuple_of_realizes (h : IsShore X Y) {x : E → ZMod 5} (hx : Realizes G Y x) :
    IsTuple (ports G X) (outVal G X x) := by
  have hY := ShoreFlow.portTupleStatement V E G Y x hx
  have hX : IsPortTuple G X x := by
    rcases h with rfl | rfl
    · exact hY
    · simpa only [compl_compl] using D23.portTuple_compl hY
  exact ⟨fun e he ↦ D23.outVal_ne_zero hX he, hX.2⟩

theorem count_pos {y : E → ZMod 5} : 0 < count G X Y y ↔ Realizes G Y (outVal G X y) := by
  rw [← (ShoreFlow.shoreBasicStatement V E G Y).1]
  exact Int.natCast_pos

theorem count_pos' {x : E → ZMod 5} : 0 < count G X Y (outVal G X x) ↔ Realizes G Y x := by
  rw [count_pos, outVal_outVal]

theorem count_linear (h : IsShore X Y) (h5 : (ports G X).card ≤ 5) :
    HasLinearForm (ports G X) (count G X Y) := by
  obtain ⟨C, b, hb⟩ := CountB.linearFormStatement V E G Y (by rwa [ports_shore h])
  refine ⟨C, b, fun y hy ↦ ?_⟩
  unfold count
  rw [hb _ (tuple_shore h hy), ports_shore h]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun p hp ↦ ?_) fun _ _ ↦ rfl
  obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 hp
  rw [opp_shore h _ h1 h2, outVal_outVal]

/-- A realised pair in terms of the count. -/
theorem exists_of_pair (h : IsShore X Y) {p q : E} (hp : p ∈ ports G X) (hq : q ∈ ports G X)
    (hr : RealizesPair G Y p q) :
    ∃ y, IsTuple (ports G X) y ∧ 0 < count G X Y y ∧ y p + y q = 0 := by
  obtain ⟨x, hx, h0⟩ := hr
  exact ⟨outVal G X x, tuple_of_realizes h hx, count_pos'.2 hx, (opp_shore h x hp hq).1 h0⟩

/-- No matching of one or two pairs separates the shores. -/
theorem no_separation {A B : Finset V} (h : Shores G F A B) (hA : IsShore X A) (hB : IsShore X B)
    {a b c d : E} (ha : a ∈ ports G X) (hb : b ∈ ports G X) (hc : c ∈ ports G X)
    (hd : d ∈ ports G X) (hab : a ≠ b) (hcd : c ≠ d)
    (hm : (c = a ∧ d = b) ∨ (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b))
    (hit : Hits (ports G X) (count G X A) a b c d)
    (hav : Avoids (ports G X) (count G X B) a b c d) : False := by
  have hP := ports_shore (G := G) hA
  have hit' : ∀ x, Realizes G A x → outVal G A x a + outVal G A x b = 0 ∨
      outVal G A x c + outVal G A x d = 0 := fun x hx ↦ by
    rw [opp_shore hA x ha hb, opp_shore hA x hc hd]
    exact hit _ (tuple_of_realizes hA hx) (count_pos'.2 hx)
  have hno : ¬ RealizesPair G B a b := fun hr ↦ by
    obtain ⟨y, hy, hy1, hy2⟩ := exists_of_pair hB ha hb hr
    exact (hav y hy hy1).1 hy2
  have hno' : ¬ RealizesPair G B c d := fun hr ↦ by
    obtain ⟨y, hy, hy1, hy2⟩ := exists_of_pair hB hc hd hr
    exact (hav y hy hy1).2 hy2
  rw [← hP] at ha hb hc hd
  rcases hm with ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩
  · exact h.one_pair ha hb hab (fun x hx ↦ (hit' x hx).elim id id) hno
  · obtain ⟨m, hPm, hD⟩ := exists_fifth h.card ha hb hc hd hab hcd h1.symm h3.symm h2.symm h4.symm
    exact h.two_pairs hPm hD hit' hno hno'

/-- The two shores of a cyclic cut of five edges in a minimum counterexample. -/
theorem shores_of_cut (hG : MinCounter G) (hbelow : NoCyclicCutBelow G 5) (hX : IsCyclicCut G X)
    (hd : cutCard G X = 5) (hF : G.IsEvenEdgeSet F) (h4 : (oddComponents G F).card ≤ 4) :
    Shores G F X Xᶜ where
  left := ⟨hG, hbelow, hX, hd, hF, h4⟩
  right := ⟨hG, hbelow, (ShoreFlow.shoreBasicStatement V E G X).2.2.2.2.1.2 hX,
    by rw [Shore.cutCard_compl, hd], hF, h4⟩
  ports := ShoreFlow.ports_compl
  odd := (Fact.fullOddAddStatement V E G F X).trans h4

theorem no_cut (hG : MinCounter G) (hbelow : NoCyclicCutBelow G 5) (hX : IsCyclicCut G X)
    (hd : cutCard G X = 5) : False := by
  obtain ⟨F, hF, h4⟩ := hG.adm.factor
  have h := shores_of_cut hG hbelow hX hd hF h4
  have hA : IsShore X X := Or.inl rfl
  have hB : IsShore X Xᶜ := Or.inr rfl
  obtain ⟨T, hT, h3, hC⟩ := h.triangle
  obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 h3
  have m1 : t₁ ∈ ports G X := hT (by simp)
  have m2 : t₂ ∈ ports G X := hT (by simp)
  have m3 : t₃ ∈ ports G X := hT (by simp)
  have hpair : ∀ p ∈ ({t₁, t₂, t₃} : Finset E), ∀ q ∈ ({t₁, t₂, t₃} : Finset E), p ≠ q →
      (∃ y, IsTuple (ports G X) y ∧ 0 < count G X X y ∧ y p + y q = 0) ∧
        ∃ y, IsTuple (ports G X) y ∧ 0 < count G X Xᶜ y ∧ y p + y q = 0 :=
    fun p hp q hq hpq ↦ ⟨exists_of_pair hA (hT hp) (hT hq) (hC p hp q hq hpq).1,
      exists_of_pair hB (hT hp) (hT hq) (hC p hp q hq hpq).2⟩
  obtain ⟨a, b, c, d, ha, hb, hc, hd', hab, hcd, hm, hsep⟩ :=
    Arith5.arith5Statement E (ports G X) hd (count G X X) (count G X Xᶜ)
      (count_linear hA h.card.le) (count_linear hB h.card.le)
      (fun y _ ↦ ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩)
      (fun y _ ↦ by
        by_contra hne
        push Not at hne
        have p1 : 0 < count G X X y := lt_of_le_of_ne (Int.natCast_nonneg _) hne.1.symm
        have p2 : 0 < count G X Xᶜ y := lt_of_le_of_ne (Int.natCast_nonneg _) hne.2.symm
        exact hG.noFlow (ShoreFlow.glueStatement V E G X _ (count_pos.1 p1) (count_pos.1 p2)))
      ⟨t₁, t₂, t₃, m1, m2, m3, h12, h13, h23, by
        rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hpair _ (by simp) _ (by simp) h12
        · exact hpair _ (by simp) _ (by simp) h13
        · exact hpair _ (by simp) _ (by simp) h23⟩
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_separation h hA hB ha hb hc hd' hab hcd hm h1 h2
  · exact no_separation h.symm hB hA ha hb hc hd' hab hcd hm h1 h2

/-- A minimum counterexample without cyclic cuts of fewer than five edges has none of five
edges. -/
theorem cut5Statement : CutStatement.{u, v} 5 := by
  intro V E _ _ _ _ G hG hbelow X hX
  exact (hbelow X hX).lt_of_ne fun h ↦ no_cut hG hbelow hX h.symm

end GraphPuzzles.FiveFlowOddness.D5
