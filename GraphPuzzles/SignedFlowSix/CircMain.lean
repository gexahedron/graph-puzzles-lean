module

public import GraphPuzzles.SignedFlowSix.CircPieces

@[expose] public section

/-!
# Section 4: the circular flow number of `G_n`

Lemma 4.1 (`separation`), Lemma 4.2 (`rows`) and Theorem 4.3 (`gapFamily`).
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Circ

/-- Lemma 4.1. -/
theorem separation : DigonStatement → FrameStatement → SeparationStatement := by
  intro hd hf δ d
  induction d with
  | zero =>
    intro x y φ _ _ _ _ _ _ hφ hb
    have := digon_separation hd hφ fun e ↦ (hb e).1
    simpa using this
  | succ d ih =>
    intro x y φ hδ hdδ _ _ _ _ hφ hb
    obtain ⟨-, hP, hQ, ex, el, eh, ey⟩ := (hf digon (piece d) x y φ).1 hφ
    have hD0 : 0 ≤ (d : ℝ) * δ := by positivity
    have hs : ((d + 1 : ℕ) : ℝ) * δ = d * δ + δ := by push_cast; ring
    rw [hs] at hdδ ⊢
    have b4 := hb (.inl 4)
    have b5 := hb (.inl 5)
    have b6 := hb (.inl 6)
    exact step hdδ hD0 (hb (.inl 0)).1 (hb (.inl 1)).1 (hb (.inl 2)).1 (hb (.inl 3)).1
      b4 b5 b6 (digon_separation hd hP fun e ↦ (hb (.inr (.inl e))).1)
      (ih _ _ _ hδ (by linarith) b5.1 b5.2 b6.1 b6.2 hQ fun e ↦ hb (.inr (.inr e)))
      ex el eh ey

/-- Lemma 4.2. -/
theorem rows : DigonStatement → FrameStatement → RowsStatement := by
  intro hd hf n d hn
  induction d with
  | zero =>
    intro _
    constructor
    · obtain ⟨φ, hφ, h0, h1⟩ := exists_digon_flow hd (x := n) (y := 3 * n - 2 * (0 : ℕ))
        (a := 2 * n) (b := -n) (by push_cast; ring) (by push_cast; ring)
      refine ⟨φ, hφ, fun e ↦ ?_⟩
      change Fin 2 at e
      change Good n (φ e 0)
      fin_cases e
      · exact good_pos (2 * n) (h0.trans (by push_cast; ring)) (by omega) (by omega)
      · exact good_neg n (h1.trans (by push_cast; ring)) (by omega) (by omega)
    · obtain ⟨φ, hφ, h0, h1⟩ := exists_digon_flow hd (x := 3 * n + 2)
        (y := n + 2 + 2 * (0 : ℕ)) (a := 2 * n + 2) (b := n) (by push_cast; ring)
        (by push_cast; ring)
      refine ⟨φ, hφ, fun e ↦ ?_⟩
      change Fin 2 at e
      change Good n (φ e 0)
      fin_cases e
      · exact good_pos (2 * n + 2) (h0.trans (by push_cast; ring)) (by omega) (by omega)
      · exact good_pos n (h1.trans (by push_cast; ring)) (by omega) (by omega)
  | succ d ih =>
    intro h
    obtain ⟨r₁, r₂⟩ := ih (by omega)
    constructor
    · refine row_step hd hf (a := -(n + 1)) (b := -(2 * n + 1))
        ![2 * n + 2, -(n + 2), n, 2 * n - 2 * (d + 1), -(3 * n + 2), n, 3 * n - 2 * d]
        ?_ ?_ r₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · change -((n : ℝ) + 1) = (-(3 * n + 2) + n) / 2; ring
      · change -(2 * (n : ℝ) + 1) = (-(3 * n + 2) - n) / 2; ring
      · exact good_neg (n + 1) (by push_cast; ring) (by omega) (by omega)
      · exact good_neg (2 * n + 1) (by push_cast; ring) (by omega) (by omega)
      · intro i
        fin_cases i
        · exact good_pos (2 * n + 2) (by simp) (by omega) (by omega)
        · exact good_neg (n + 2) (by simp) (by omega) (by omega)
        · exact good_pos n (by simp) (by omega) (by omega)
        · exact good_pos (2 * n - 2 * (d + 1)) (by simp) (by omega) (by omega)
        · exact good_neg (3 * n + 2) (by simp) (by omega) (by omega)
        · exact good_pos n (by simp) (by omega) (by omega)
        · exact good_pos (3 * n - 2 * d) (by simp) (by omega) (by omega)
      · change (n : ℝ) = 2 * n + 2 + -(n + 2); ring
      · change (n : ℝ) = -(2 * n + 2) - -(3 * n + 2); ring
      · change 2 * (n : ℝ) - 2 * (d + 1) = -(n + 2) + (3 * n - 2 * d); ring
      · change 3 * (n : ℝ) - 2 * ((d + 1 : ℕ) : ℝ) = n + (2 * n - 2 * (d + 1)); push_cast; ring
    · refine row_step hd hf (a := n + 1) (b := -(2 * n + 1))
        ![2 * n, n + 2, -n, 2 * n + 2 + 2 * (d + 1), -n, 3 * n + 2, n + 2 + 2 * d]
        ?_ ?_ r₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · change (n : ℝ) + 1 = (-n + (3 * n + 2)) / 2; ring
      · change -(2 * (n : ℝ) + 1) = (-n - (3 * n + 2)) / 2; ring
      · exact good_pos (n + 1) (by push_cast; ring) (by omega) (by omega)
      · exact good_neg (2 * n + 1) (by push_cast; ring) (by omega) (by omega)
      · intro i
        fin_cases i
        · exact good_pos (2 * n) (by simp) (by omega) (by omega)
        · exact good_pos (n + 2) (by simp) (by omega) (by omega)
        · exact good_neg n (by simp) (by omega) (by omega)
        · exact good_pos (2 * n + 2 + 2 * (d + 1)) (by simp) (by omega) (by omega)
        · exact good_neg n (by simp) (by omega) (by omega)
        · exact good_pos (3 * n + 2) (by simp) (by omega) (by omega)
        · exact good_pos (n + 2 + 2 * d) (by simp) (by omega) (by omega)
      · change 3 * (n : ℝ) + 2 = 2 * n + (n + 2); ring
      · change -(n : ℝ) = -(2 * n) - -n; ring
      · change 2 * (n : ℝ) + 2 + 2 * (d + 1) = n + 2 + (n + 2 + 2 * d); ring
      · change (n : ℝ) + 2 + 2 * ((d + 1 : ℕ) : ℝ) = -n + (2 * n + 2 + 2 * (d + 1))
        push_cast; ring

/-- The numbers `a` and `b` of `gapGraph n` add up to `n - 1`. -/
theorem halves {n : ℕ} (hn : 1 ≤ n) :
    (((n - 1) / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) + 1 = n := by
  have : (n - 1) / 2 + n / 2 + 1 = n := by omega
  exact_mod_cast this

/-- The counting of differences in the proof of Theorem 4.3. -/
theorem three_numbers {X Y Z A B δ : ℝ} (h : A + B + δ < 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : 1 ≤ X ∧ X ≤ 3 + δ) (hY : 1 ≤ Y ∧ Y ≤ 3 + δ) (hZ : 1 ≤ Z ∧ Z ≤ 3 + δ)
    (h₁ : 2 - A ≤ |X - Y|) (h₂ : 2 - B ≤ |Y - Z|) (h₃ : 2 ≤ |Z - X|) : False := by
  rcases le_abs'.1 h₁ with h₁ | h₁ <;> rcases le_abs'.1 h₂ with h₂ | h₂ <;>
    rcases le_abs'.1 h₃ with h₃ | h₃ <;> linarith [hX.1, hX.2, hY.1, hY.2, hZ.1, hZ.2]

/-- The lower bound of Theorem 4.3. -/
theorem lower (hr : RingFlowStatement) (hd : DigonStatement) (hf : FrameStatement) {n : ℕ}
    (hn : 1 ≤ n) {r : ℝ} (h : (gapGraph n).HasCircularFlow r) : 4 + 2 / (n : ℝ) ≤ r := by
  by_contra hlt
  push Not at hlt
  obtain ⟨-, φ, hφ, hb⟩ := h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have F := (hr 3 fun i ↦ piece (![(n - 1) / 2, n / 2, 0] i)).1 φ hφ
  have F0 := F 0
  have F1 := F 1
  have F2 := F 2
  rw [show (finRotate 3).symm 0 = 2 by decide] at F0
  rw [show (finRotate 3).symm 1 = 0 by decide] at F1
  rw [show (finRotate 3).symm 2 = 1 by decide] at F2
  have x0 := hb (.inr 0)
  have x1 := hb (.inr 1)
  have x2 := hb (.inr 2)
  have s2 := digon_separation hd F2 fun e ↦ (hb (.inl ⟨2, e⟩)).1
  have hr4 : 4 ≤ r := by
    rcases le_abs'.1 s2 with s | s <;> linarith [x1.1, x1.2, x2.1, x2.2]
  obtain ⟨δ, rfl⟩ : ∃ δ, r = 4 + δ := ⟨r - 4, by ring⟩
  have hδ : 0 ≤ δ := by linarith
  have e3 : 4 + δ - 1 = 3 + δ := by ring
  rw [e3] at x0 x1 x2
  have hnδ : (n : ℝ) * δ < 2 := by
    have : δ < 2 / (n : ℝ) := by linarith
    rwa [lt_div_iff₀ hn0, mul_comm] at this
  have hsum : (((n - 1) / 2 : ℕ) : ℝ) * δ + ((n / 2 : ℕ) : ℝ) * δ + δ < 2 := by
    rw [← halves hn] at hnδ
    linarith
  have hA : 0 ≤ (((n - 1) / 2 : ℕ) : ℝ) * δ := by positivity
  have hB : 0 ≤ ((n / 2 : ℕ) : ℝ) * δ := by positivity
  have s0 := separation hd hf δ ((n - 1) / 2) _ _ _ hδ (by linarith) x2.1 x2.2 x0.1 x0.2 F0
    fun e ↦ e3 ▸ hb (.inl ⟨0, e⟩)
  have s1 := separation hd hf δ (n / 2) _ _ _ hδ (by linarith) x0.1 x0.2 x1.1 x1.2 F1
    fun e ↦ e3 ▸ hb (.inl ⟨1, e⟩)
  exact three_numbers hsum hA hB x2 x0 x1 s0 s1 s2

/-- A flow divided by a number is a flow. -/
theorem isFlow_div {S : SG} {φ : S.E → Fin 2 → ℝ} (h : S.IsFlow φ) (c : ℝ) :
    S.IsFlow fun e i ↦ φ e i / c := by
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · rw [h.ends e]; ring
  · have := h.vertex v
    unfold SG.sumAt at this ⊢
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, this, zero_mul]

/-- The absolute values allowed before the division by `n`. -/
def range (n : ℕ) : Set ℝ := {t | (n : ℝ) ≤ t ∧ t ≤ 3 * n + 2}

theorem Good.mem {n : ℕ} {t : ℝ} (h : Good n t) : |t| ∈ range n := by
  obtain ⟨z, rfl, h₁, h₂⟩ := h
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- The upper bound of Theorem 4.3. -/
theorem upper (hr : RingFlowStatement) (hd : DigonStatement) (hf : FrameStatement)
    (hs : SymmetryStatement) {n : ℕ} (hn : 1 ≤ n) :
    (gapGraph n).HasCircularFlow (4 + 2 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hab := halves hn
  obtain ⟨⟨α, hα, gα⟩, -⟩ := rows hd hf n ((n - 1) / 2) hn (by omega)
  obtain ⟨-, β', hβ', gβ'⟩ := rows hd hf n (n / 2) hn (by omega)
  obtain ⟨β, hβ, gβ, -⟩ := hs _ _ _ _ hβ'
  have gβ := gβ (range n) fun e ↦ Good.mem (gβ' e)
  obtain ⟨γ, hγ, γ0, γ1⟩ := exists_digon_flow hd (x := 3 * n + 2) (y := n)
    (a := 2 * n + 1) (b := n + 1) (by ring) (by ring)
  let x : Fin 3 → ℝ := ![3 * n - 2 * ((n - 1) / 2 : ℕ), 3 * n + 2, n]
  have hx : ∀ i, |x i| ∈ range n := by
    intro i
    have ha : (0 : ℝ) ≤ ((n - 1) / 2 : ℕ) := by positivity
    have hb : (0 : ℝ) ≤ (n / 2 : ℕ) := by positivity
    have pos : ∀ t : ℝ, t ∈ range n → |t| ∈ range n := fun t ht ↦ by
      rwa [abs_of_nonneg (hn0.le.trans ht.1)]
    apply pos
    fin_cases i
    · change (n : ℝ) ≤ 3 * n - 2 * ((n - 1) / 2 : ℕ) ∧ 3 * (n : ℝ) - 2 * ((n - 1) / 2 : ℕ) ≤ _
      constructor
      · have : 2 * ((n - 1) / 2) ≤ n := by omega
        have : 2 * (((n - 1) / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        linarith
      · linarith
    · change (n : ℝ) ≤ 3 * n + 2 ∧ 3 * (n : ℝ) + 2 ≤ _
      constructor <;> linarith
    · change (n : ℝ) ≤ n ∧ (n : ℝ) ≤ _
      constructor <;> linarith
  have pieces : ∀ i : Fin 3, ∃ ψ : (piece (![(n - 1) / 2, n / 2, 0] i)).S.E → Fin 2 → ℝ,
      (piece (![(n - 1) / 2, n / 2, 0] i)).IsFlowFromTo (x ((finRotate 3).symm i)) (x i) ψ ∧
      ∀ e, |ψ e 0| ∈ range n := by
    intro i
    match i with
    | 0 =>
      rw [show (finRotate 3).symm 0 = 2 by decide]
      exact ⟨α, hα, fun e ↦ Good.mem (gα e)⟩
    | 1 =>
      rw [show (finRotate 3).symm 1 = 0 by decide]
      refine ⟨β, ?_, gβ⟩
      have e : x 0 = n + 2 + 2 * ((n / 2 : ℕ) : ℝ) := by
        change 3 * (n : ℝ) - 2 * ((n - 1) / 2 : ℕ) = _
        linarith
      rw [e]
      exact hβ
    | 2 =>
      rw [show (finRotate 3).symm 2 = 1 by decide]
      refine ⟨γ, hγ, fun e ↦ ?_⟩
      change Fin 2 at e
      fin_cases e
      · exact Good.mem (good_pos (2 * n + 1) (γ0.trans (by push_cast; ring)) (by omega) (by omega))
      · exact Good.mem (good_pos (n + 1) (γ1.trans (by push_cast; ring)) (by omega) (by omega))
  choose ψ hψ gψ using pieces
  have hF := (hr 3 fun i ↦ piece (![(n - 1) / 2, n / 2, 0] i)).2 x ψ hψ
  have gF : ∀ e, |ringFlow (fun i ↦ piece (![(n - 1) / 2, n / 2, 0] i)) x ψ e 0| ∈ range n := by
    rintro (⟨i, e⟩ | i)
    · exact gψ i e
    · exact hx i
  have h2 : 0 ≤ 2 / (n : ℝ) := by positivity
  refine ⟨by linarith, _, isFlow_div hF n, fun e ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := gF e
  change 1 ≤ |ringFlow _ x ψ e 0 / (n : ℝ)| ∧ |ringFlow _ x ψ e 0 / (n : ℝ)| ≤ _
  rw [abs_div, abs_of_pos hn0, le_div_iff₀ hn0, div_le_iff₀ hn0]
  refine ⟨by linarith, h₂.trans (le_of_eq ?_)⟩
  field_simp
  ring

/-- Theorem 4.3. -/
theorem gapFamily : RingFlowStatement → DigonStatement → FrameStatement → SymmetryStatement →
    RingStructureStatement → RingFlowNumberStatement → GapFamilyStatement := by
  intro hr hd hf hs hstr hnum n hn
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hstr 3 ![(n - 1) / 2, n / 2, 0] (by norm_num)
  have hu := upper hr hd hf hs hn
  refine ⟨h₁, h₂, h₃, h₄.trans ?_, (hnum 3 _ (by norm_num)).2 (by decide), ?_, hu⟩
  · rw [Fin.sum_univ_three]
    change 6 * ((n - 1) / 2) + 2 + (6 * (n / 2) + 2) + (6 * 0 + 2) = 6 * n
    omega
  · exact IsLeast.isGLB ⟨hu, fun r h ↦ lower hr hd hf hn h⟩

end Circ
end SignedFlowSix
end GraphPuzzles
