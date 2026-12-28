module

public import GraphPuzzles.FrankNonStrong.RimTransition
public import GraphPuzzles.FiveFlowOddness.ShoreMain

@[expose] public section

/-!
# Cuts and rims

Lemma 5.5 of *Graph Puzzles IV.10*; a rim with two edges in a cut meets the shore in consecutive
vertices; a set of consecutive vertices without inner anchors lies in one gap.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ}

/-- **Lemma 5.5.** -/
theorem ports_core (hB : SnarkBasicStatement.{u, v}) : PortsStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 A hA
  constructor
  · have h1 := Forest.cutCountStatement V E G hG.cubic A
    rw [hA.2] at h1
    rw [Nat.odd_iff]
    omega
  · intro e he f hf hne
    exact Shore.innerEnd_ne G hG.cubic ((hB V E G).2 hG).2.2.1 A (by rw [hA.2]; exact h5) hA.1
      he hf hne

/-- The number of edges of `F` in a cut has the parity of the sum of the degrees. -/
theorem cut_parity (F : Finset E) (A : Finset V) :
    (F.filter (Crosses G A)).card % 2 = (∑ v ∈ A, G.degreeIn F v) % 2 := by
  have h1 := Forest.sum_boundary G A F
  have h2 : ((∑ v ∈ A, G.degreeIn F v : ℕ) : ZMod 2) = ((F.filter (Crosses G A)).card : ZMod 2) := by
    rw [Nat.cast_sum, ← h1]
    exact Finset.sum_congr rfl fun v _ ↦ G.degreeIn_cast F v
  exact ((ZMod.natCast_eq_natCast_iff' _ _ 2).1 h2).symm

theorem edge_inj (c : Ctx G w C r n) {e : E} {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : G.Joins e (r i) (r (i + 1))) (h' : G.Joins e (r j) (r (j + 1))) : i = j := by
  rcases joins_pair h h' with h1 | h1
  · exact c.injLt hi hj h1.1
  · exfalso
    have h2 : r (i + 1) = r (j + 1 + 1) := (c.inj _ _).2 (Nat.ModEq.add_right 1 ((c.inj _ _).1 h1.1))
    exact c.next_two_ne j (h1.2.symm.trans h2)

/-- If at most two edges of the rim are in the cut of `A`, the vertices of `A` are consecutive. -/
theorem block_of_two (c : Ctx G w C r n) {A : Finset V} (hw : w ∉ A) (hA : A.Nonempty)
    (hout : ∃ x, x ≠ w ∧ x ∉ A) (h2 : (C.filter (Crosses G A)).card ≤ 2) :
    ∃ s, IsBlock (fun i ↦ r (s + i)) A := by
  classical
  obtain ⟨x, hxw, hxA⟩ := hout
  obtain ⟨a, haA⟩ := hA
  obtain ⟨i₀, -, rfl⟩ := c.surj hxw
  obtain ⟨d₀, -, hd₀⟩ := (c.shift i₀).surj (x := a) (fun h ↦ hw (h ▸ haA))
  have hex : ∃ d, r (i₀ + d) ∈ A := ⟨d₀, by rwa [hd₀]⟩
  obtain ⟨d, hd, hmin⟩ : ∃ d, r (i₀ + d) ∈ A ∧ ∀ d' < d, r (i₀ + d') ∉ A :=
    ⟨Nat.find hex, Nat.find_spec hex, fun d' h ↦ Nat.find_min hex h⟩
  have hd0 : d ≠ 0 := by rintro rfl; exact hxA hd
  -- the shifted reading
  have c' := c.shift (i₀ + (d - 1))
  refine ⟨i₀ + (d - 1), ?_⟩
  have h0 : r (i₀ + (d - 1) + 0) ∉ A := hmin (d - 1) (by omega)
  have h1 : r (i₀ + (d - 1) + 1) ∈ A := by
    rwa [show i₀ + (d - 1) + 1 = i₀ + d by omega]
  generalize i₀ + (d - 1) = s at *
  have hn := c.five
  have hex' : ∃ q, r (s + (q + 2)) ∉ A :=
    ⟨n - 2, by rw [show s + (n - 2 + 2) = s + 0 + n by omega, c.per]; exact h0⟩
  obtain ⟨q, hq, hqm⟩ : ∃ q, r (s + (q + 2)) ∉ A ∧ ∀ q' < q, r (s + (q' + 2)) ∈ A :=
    ⟨Nat.find hex', Nat.find_spec hex', fun d' h ↦ not_not.1 (Nat.find_min hex' h)⟩
  have hqn : q + 2 ≤ n := by
    by_contra hlt
    have h3 := hqm (n - 2) (by omega)
    rw [show s + (n - 2 + 2) = s + 0 + n by omega, c.per] at h3
    exact h0 h3
  have hin : ∀ i, 1 ≤ i → i ≤ q + 1 → r (s + i) ∈ A := by
    intro i hi hi'
    by_cases h : i = 1
    · rw [h]; exact h1
    · have := hqm (i - 2) (by omega)
      rwa [show i - 2 + 2 = i by omega] at this
  have hrest : ∀ j, q + 2 ≤ j → j < n → r (s + j) ∉ A := by
    intro j hj hjn hjA
    have hexj : ∃ j, q + 2 ≤ j ∧ r (s + j) ∈ A := ⟨j, hj, hjA⟩
    obtain ⟨j', ⟨hj1, hj2⟩, hjm⟩ : ∃ j', (q + 2 ≤ j' ∧ r (s + j') ∈ A) ∧
        ∀ i < j', ¬ (q + 2 ≤ i ∧ r (s + i) ∈ A) :=
      ⟨Nat.find hexj, Nat.find_spec hexj, fun d' h ↦ Nat.find_min hexj h⟩
    have hj3 : j' ≤ j := by
      by_contra hlt
      exact hjm j (by omega) ⟨hj, hjA⟩
    have hj4 : j' ≠ q + 2 := by rintro rfl; exact hq hj2
    have hj5 : r (s + (j' - 1)) ∉ A := fun h ↦ hjm (j' - 1) (by omega) ⟨by omega, h⟩
    obtain ⟨e₀, he₀, hj₀⟩ := c'.step 0
    obtain ⟨e₁, he₁, hj₁⟩ := c'.step (q + 1)
    obtain ⟨e₂, he₂, hj₂⟩ := c'.step (j' - 1)
    have hx0 : Crosses G A e₀ := (crosses_joins hj₀).2 ⟨fun h ↦ absurd h h0, fun h ↦ absurd h1 h⟩
    have hx1 : Crosses G A e₁ := (crosses_joins hj₁).2
      ⟨fun _ ↦ hq, fun _ ↦ hin (q + 1) (by omega) le_rfl⟩
    have hx2 : Crosses G A e₂ := (crosses_joins hj₂).2 ⟨fun h ↦ absurd h hj5, fun h ↦ by
      rw [show j' - 1 + 1 = j' by omega] at h; exact absurd hj2 h⟩
    have h01 : e₀ ≠ e₁ := fun h ↦ by
      subst h; have := edge_inj c' (by omega) (by omega) hj₀ hj₁; omega
    have h02 : e₀ ≠ e₂ := fun h ↦ by
      subst h; have := edge_inj c' (by omega) (by omega) hj₀ hj₂; omega
    have h12 : e₁ ≠ e₂ := fun h ↦ by
      subst h; have := edge_inj c' (by omega) (by omega) hj₁ hj₂; omega
    have h3 : ({e₀, e₁, e₂} : Finset E) ⊆ C.filter (Crosses G A) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp [*]
    have h4 := Finset.card_le_card h3
    rw [Finset.card_eq_three.2 ⟨e₀, e₁, e₂, h01, h02, h12, rfl⟩] at h4
    omega
  have himg : (Finset.Icc 1 (q + 1)).image (fun i ↦ r (s + i)) = A := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      exact hin i hi.1 hi.2
    · intro hx
      obtain ⟨i, hi, rfl⟩ := c'.surj (x := x) (fun h ↦ hw (h ▸ hx))
      refine ⟨i, ?_, rfl⟩
      rw [Finset.mem_Icc]
      by_contra hlt
      by_cases hi0 : i = 0
      · subst hi0; exact h0 hx
      · exact hrest i (by omega) hi hx
  have hcard : A.card = q + 1 := by
    rw [← himg, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : 1 ≤ i ∧ i ≤ q + 1 := by simpa using hi
    have hj' : 1 ≤ j ∧ j ≤ q + 1 := by simpa using hj
    exact c'.injLt (by omega) (by omega) hij
  unfold IsBlock
  rw [hcard, himg]

/-- Every vertex of a snark has a neighbour. -/
theorem exists_nbr (hG : IsSnark G) (w : V) : ∃ a, IsAnchor G w a := by
  have h1 : (Finset.univ.filter fun e ↦ AtVertex G e w).card = 3 := by
    rw [← degIn_eq hG.simple, ← hG.cubic w]
    exact Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = w) |>.symm
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega :
    0 < (Finset.univ.filter fun e ↦ AtVertex G e w).card)
  obtain ⟨a, ha⟩ := at_iff.1 (Finset.mem_filter.1 he).2
  exact ⟨a, e, ha⟩

/-- A reading that begins at an anchor. -/
theorem exists_anchor_shift (hGap : RimGapsStatement.{u, v}) (h5 : NoCyclicCutBelow G 5)
    (hP : ¬ HasPair G) (c : Ctx G w C r n) : ∃ t β γ, AnchorRanks G w n (fun i ↦ r (t + i)) β γ ∧
      Odd β ∧ Even γ ∧ 3 ≤ β ∧ 3 ≤ γ - β ∧ 3 ≤ n - γ := by
  obtain ⟨a, e, he⟩ := exists_nbr c.snark w
  obtain ⟨t, -, rfl⟩ := c.surj (joins_ne c.snark.simple he).symm
  exact ⟨t, gaps hGap h5 hP (c.shift t) ⟨e, he⟩⟩

/-- A stretch `r 0, …, r L` of a rim without anchors at the inner vertices lies in a gap. -/
theorem exists_gap (hGap : RimGapsStatement.{u, v}) (h5 : NoCyclicCutBelow G 5)
    (hP : ¬ HasPair G) (c : Ctx G w C r n) {L : ℕ}
    (hL : ∀ i, 0 < i → i < L → ¬ IsAnchor G w (r i)) :
    ∃ (ρ : ℕ → V) (b : ℕ) (γ : V) (s : ℕ), IsGap G w C (Finset.univ.erase w) ρ b γ ∧ s + L ≤ b ∧
      Ctx G w C ρ n ∧ ∀ i, ρ (s + i) = r i := by
  obtain ⟨t, β, γ, ⟨h1, h2, h3, h4⟩, -⟩ := exists_anchor_shift hGap h5 hP c
  have ct := c.shift t
  obtain ⟨x, hx, hx0⟩ := ct.surj (c.ne 0)
  have hxi : ∀ i, r (t + (x + i)) = r i := fun i ↦ by
    rw [c.inj] at hx0 ⊢
    have := Nat.ModEq.add_right i (hx0 : t + x ≡ 0 [MOD n])
    rwa [add_assoc, zero_add] at this
  have a0 : IsAnchor G w (r (t + 0)) := (h4 0 c.pos).2 (.inl rfl)
  have aβ : IsAnchor G w (r (t + β)) := (h4 β (by omega)).2 (.inr (.inl rfl))
  have aγ : IsAnchor G w (r (t + γ)) := (h4 γ h3).2 (.inr (.inr rfl))
  have an : IsAnchor G w (r (t + n)) := by rw [c.per]; simpa using a0
  have key : ∀ g g' z : ℕ, g ≤ x → x < g' → g' - g < n → g' ≤ n → IsAnchor G w (r (t + g)) →
      IsAnchor G w (r (t + g')) → (∀ i, g < i → i < g' → ¬ IsAnchor G w (r (t + i))) →
      IsAnchor G w (r (t + z)) → r (t + z) ≠ r (t + g) → r (t + z) ≠ r (t + g') →
      ∃ (ρ : ℕ → V) (b : ℕ) (γ : V) (s : ℕ), IsGap G w C (Finset.univ.erase w) ρ b γ ∧ s + L ≤ b ∧
      Ctx G w C ρ n ∧ ∀ i, ρ (s + i) = r i := by
    intro g g' z hg hg' hgn hgn' ha ha' hno hz hz1 hz2
    have cg := c.shift (t + g)
    refine ⟨fun i ↦ r (t + g + i), g' - g, r (t + z), x - g,
      ⟨cg.reading, by omega, by rw [c.ecard]; exact hgn, by simpa using ha, ?_, ?_, hz,
        by simpa using hz1, ?_⟩, ?_, cg, fun i ↦ ?_⟩
    · rwa [show t + g + (g' - g) = t + g' by omega]
    · intro i hi hi'
      rw [add_assoc]
      exact hno _ (by omega) (by omega)
    · rwa [show t + g + (g' - g) = t + g' by omega]
    · by_contra hlt
      refine hL (g' - x) (by omega) (by omega) ?_
      rw [← hxi, show x + (g' - x) = g' by omega]
      exact ha'
    · beta_reduce
      rw [← hxi i, show t + g + (x - g + i) = t + (x + i) by omega]
  have hne : ∀ i j, i < n → j < n → i ≠ j → r (t + i) ≠ r (t + j) := fun i j hi hj hij h ↦
    hij (ct.injLt hi hj h)
  by_cases hxβ : x < β
  · refine key 0 β γ (Nat.zero_le _) hxβ (by omega) (by omega) a0 aβ (fun i hi hi' ↦ ?_) aγ
      (hne _ _ h3 c.pos (by omega)) (hne _ _ h3 (by omega) (by omega))
    rw [h4 i (by omega)]; omega
  · by_cases hxγ : x < γ
    · refine key β γ 0 (by omega) hxγ (by omega) (by omega) aβ aγ (fun i hi hi' ↦ ?_) a0
        (hne _ _ c.pos (by omega) (by omega)) (hne _ _ c.pos h3 (by omega))
      rw [h4 i (by omega)]; omega
    · refine key γ n β (by omega) hx (by omega) le_rfl aγ an (fun i hi hi' ↦ ?_) aβ
        (hne _ _ (by omega) h3 (by omega)) ?_
      · rw [h4 i hi']; omega
      · rw [c.per]
        exact hne β 0 (by omega) c.pos (by omega)

end Rim
end FrankNonStrong
end GraphPuzzles
