module

public import GraphPuzzles.FrankNonStrong.RepairTypes

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Large cyclic connectivity at a vertex: a bipartite subgraph

Lemma 5.19. `PairRule` is what the second repair gives for a pair of consecutive vertices of odd
type. Counting pairs for both directions shows that pairs of even type follow an anchor and pairs of
odd type precede one; then a non-alternating gap contains a circuit of length four.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- For the odd pair `r (m + 1)`, `r (m + 2)` there is an anchor `a₁ = r (m + t)` of odd rank with
respect to `r m`, and the mate of `r (m + 2)` is the second vertex after `a₁`. -/
def PairRule (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (n : ℕ) : Prop :=
  ∀ m, OddType G w C r (m + 1) → OddType G w C r (m + 2) →
    ∃ t < n, Odd t ∧ IsAnchor G w (r (m + t)) ∧ IsMate G w C (r (m + 2)) (r (m + t + 2))

theorem pairRule (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hRep : RepairStatement.{u, v}) (hHex : HexShoreStatement.{u, v}) (hG : IsSnark G)
    (h6' : NoCyclicCutBelow G 6) (h6 : GirthAtLeast G 6) (hP : ¬ HasPair G) {w : V}
    (hcut : ∀ X : Finset V, IsShore G X 6 → (∃ e ∈ ports G X, AtVertex G e w) →
      X.card = 6 ∨ Xᶜ.card = 6) {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}
    (hC : IsRim G w C) (hr : IsReading G C (Finset.univ.erase w) r)
    (F : Frame G w C r n ed ou) : PairRule G w C r n := by
  intro m h1 h2
  have h5 : NoCyclicCutBelow G 5 := fun X hX ↦ (h6' X hX).trans' (by omega)
  have hsh := shift_reading hR hG hC hr m
  obtain ⟨n', ed', ou', F'⟩ := exists_frame hB hR hG hC hsh
  have hnn : n' = n := by have := F'.card; rw [F.card] at this; omega
  subst hnn
  obtain ⟨d₁, -, -, m₁⟩ := F.exists_odd h1
  obtain ⟨d₂, -, -, m₂⟩ := F.exists_odd h2
  have e1 : r (1 + m) = r (m + 1) := by rw [add_comm]
  have e2 : r (2 + m) = r (m + 2) := by rw [add_comm]
  have hS : IsRepairSetting G w C (fun i ↦ r (i + m)) (r (m + 1 + d₁)) (r (m + 2 + d₂)) := by
    refine ⟨hC, hsh, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [e1]; exact F.mate_not_anchor m₁
    · simp only [e2]; exact F.mate_not_anchor m₂
    · exact (F.odd_shift (k := m + 1) fun d _ ↦ by congr 1; omega).mpr h1
    · exact (F.odd_shift (k := m + 2) fun d _ ↦ by congr 1; omega).mpr h2
    · simp only [e1]; exact m₁
    · simp only [e2]; exact m₂
  obtain ⟨-, i₁, S, hRS⟩ := hRep V E G hG h5 h6 hP w C _ _ _ hS
  have hc6 : cutCard G S = 6 := by
    have := h6' S hRS.cyclic
    rcases hRS.size with h | h <;> omega
  have hw := (hRS.six hc6).1
  have hport : ∃ e ∈ ports G S, AtVertex G e w := by
    obtain ⟨e, he⟩ := hRS.anchor
    refine ⟨e, ?_, joins_left he⟩
    unfold ports
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ e, ?_⟩
    have h := hRS.notMemA
    rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> unfold Crosses <;> rw [h3, h4]
    · exact .inl ⟨hw, h⟩
    · exact .inr ⟨h, hw⟩
  obtain ⟨-, h, -, -, -, ha, hq⟩ := hHex V E G hG h5 h6 hP w C _ _ _ hS i₁ S hRS hc6
    (hcut S ⟨hRS.cyclic, hc6⟩ hport)
  have hq' : r (m + 2 + d₂) = r (i₁ + m + 2) := by
    rw [hq]
    have := F'.add_congr ha 2
    rw [show i₁ + m + 2 = i₁ + 2 + m by omega, this]
  have hlt := hRS.lt
  rw [F.card_sub] at hlt
  refine ⟨i₁, hlt, hRS.odd, ?_, ?_⟩
  · rw [add_comm m]; exact hRS.anchor
  · rw [add_comm m i₁, ← hq']; exact m₂

section Count

open Classical in
/-- The number of odd pairs is at most the number of even pairs that follow an anchor. -/
theorem count_le {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}
    (F : Frame G w C r n ed ou) (hrule : PairRule G w C r n)
    (hend : ∀ k, IsAnchor G w (r k) → EvenType G w C r (k + 1)) :
    ((Finset.range n).filter fun m ↦ OddType G w C r (m + 1) ∧ OddType G w C r (m + 2)).card ≤
      ((Finset.range n).filter fun k ↦ (EvenType G w C r (k + 1) ∧ EvenType G w C r (k + 2)) ∧
        IsAnchor G w (r k)).card := by
  have h3 := F.three
  have hf : ∀ m, ∃ k, (OddType G w C r (m + 1) ∧ OddType G w C r (m + 2)) →
      k < n ∧ IsAnchor G w (r k) ∧ IsMate G w C (r (m + 2)) (r (k + 2)) := by
    intro m
    by_cases h : OddType G w C r (m + 1) ∧ OddType G w C r (m + 2)
    · obtain ⟨t, -, -, ha, hm⟩ := hrule m h.1 h.2
      have h1 : r (m + t) = r ((m + t) % n) := (F.inj _ _).mpr (Nat.mod_mod _ _).symm
      refine ⟨(m + t) % n, fun _ ↦ ⟨Nat.mod_lt _ (by omega), h1 ▸ ha, ?_⟩⟩
      rwa [← F.add_congr h1 2]
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose f hf using hf
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter] at hm ⊢
    obtain ⟨h1, h2, h4⟩ := hf m hm.2
    exact ⟨Finset.mem_range.mpr h1, ⟨hend _ h2, F.even_mate hm.2.2 h4⟩, h2⟩
  · intro m hm m' hm' he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm hm'
    obtain ⟨-, -, h1⟩ := hf m hm.2
    obtain ⟨-, -, h2⟩ := hf m' hm'.2
    rw [← he] at h2
    have h4 := (F.inj _ _).mp (F.mate_unique (mate_symm h1) (mate_symm h2))
    have h5 : m % n = m' % n := Nat.ModEq.add_right_cancel' 2 h4
    rwa [Nat.mod_eq_of_lt hm.1, Nat.mod_eq_of_lt hm'.1] at h5

end Count

/-- Every even pair follows an anchor, and every odd pair precedes an anchor. -/
theorem pairs_at_anchors {w : V} {C : Finset E} {r ρ : ℕ → V} {n : ℕ} {ed ed' : ℕ → E}
    {ou ou' : V → E} (F : Frame G w C r n ed ou) (F' : Frame G w C ρ n ed' ou')
    (hρ : ∀ i k, (i + k) % n = 0 → ρ i = r k)
    (h1 : PairRule G w C r n) (h1' : PairRule G w C ρ n)
    (h2 : ∀ k, IsAnchor G w (r k) → EvenType G w C r (k + 1))
    (h2' : ∀ k, IsAnchor G w (ρ k) → EvenType G w C ρ (k + 1)) :
    (∀ k, EvenType G w C r (k + 1) → EvenType G w C r (k + 2) → IsAnchor G w (r k)) ∧
      ∀ m, OddType G w C r (m + 1) → OddType G w C r (m + 2) → IsAnchor G w (r (m + 3)) := by
  classical
  have h3 := F.three
  -- the index of the reversed pair
  let g : ℕ → ℕ := fun k ↦ (3 * n - 3 - k) % n
  have hg : ∀ k < n, g k < n ∧ (g k + (k + 3)) % n = 0 := by
    intro k hk
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    simp only [g]
    rw [Nat.mod_add_mod, show 3 * n - 3 - k + (k + 3) = 3 * n by omega, Nat.mul_mod_left]
  have hginj : ∀ k < n, ∀ k' < n, g k = g k' → k = k' := by
    intro k hk k' hk' h
    have e1 := (hg k hk).2
    have e2 := (hg k' hk').2
    rw [h] at e1
    have e3 : (g k' + (k + 3)) ≡ (g k' + (k' + 3)) [MOD n] := e1.trans e2.symm
    have e4 : k % n = k' % n := Nat.ModEq.add_right_cancel' 3 (Nat.ModEq.add_left_cancel' _ e3)
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at e4
  have hrev : ∀ i k, (i + k) % n = 0 → ∀ d ≤ n, ρ (i + d) = r (k + (n - d)) := by
    intro i k h d hd
    refine hρ _ _ ?_
    rw [show i + d + (k + (n - d)) = i + k + n by omega, Nat.add_mod_right, h]
  have hrev' : ∀ i k, (i + k) % n = 0 → ∀ d ≤ n, r (i + d) = ρ (k + (n - d)) := by
    intro i k h d hd
    refine (hρ _ _ ?_).symm
    rw [show k + (n - d) + (i + d) = i + k + n by omega, Nat.add_mod_right, h]
  have c1 := count_le F h1 h2
  have c2 := count_le F' h1' h2'
  have c3 : ((Finset.range n).filter fun k ↦
      EvenType G w C r (k + 1) ∧ EvenType G w C r (k + 2)).card ≤ ((Finset.range n).filter fun m ↦
      OddType G w C ρ (m + 1) ∧ OddType G w C ρ (m + 2)).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
      obtain ⟨hk, e1, e2⟩ := hk
      obtain ⟨g1, g2⟩ := hg k hk
      exact ⟨g1, (F.rev_types (hrev _ _ (by rwa [show g k + 1 + (k + 2) = g k + (k + 3) by omega]))).2 e2,
        (F.rev_types (hrev _ _ (by rwa [show g k + 2 + (k + 1) = g k + (k + 3) by omega]))).2 e1⟩
    · intro k hk k' hk' h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
      exact hginj k hk.1 k' hk'.1 h
  have c4 : ((Finset.range n).filter fun k ↦
      (EvenType G w C ρ (k + 1) ∧ EvenType G w C ρ (k + 2)) ∧ IsAnchor G w (ρ k)).card ≤
      ((Finset.range n).filter fun m ↦ (OddType G w C r (m + 1) ∧ OddType G w C r (m + 2)) ∧
        IsAnchor G w (r (m + 3))).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
      obtain ⟨hk, ⟨e1, e2⟩, e3⟩ := hk
      obtain ⟨g1, g2⟩ := hg k hk
      refine ⟨g1, ⟨(F'.rev_types (hrev' _ _
          (by rwa [show g k + 1 + (k + 2) = g k + (k + 3) by omega]))).2 e2,
        (F'.rev_types (hrev' _ _
          (by rwa [show g k + 2 + (k + 1) = g k + (k + 3) by omega]))).2 e1⟩, ?_⟩
      rwa [← hρ k (g k + 3) (by rwa [show k + (g k + 3) = g k + (k + 3) by omega])]
    · intro k hk k' hk' h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk hk'
      exact hginj k hk.1 k' hk'.1 h
  have s1 : ((Finset.range n).filter fun k ↦ (EvenType G w C r (k + 1) ∧
      EvenType G w C r (k + 2)) ∧ IsAnchor G w (r k)) ⊆ (Finset.range n).filter fun k ↦
      EvenType G w C r (k + 1) ∧ EvenType G w C r (k + 2) := fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.1⟩
  have s2 : ((Finset.range n).filter fun m ↦ (OddType G w C r (m + 1) ∧
      OddType G w C r (m + 2)) ∧ IsAnchor G w (r (m + 3))) ⊆ (Finset.range n).filter fun m ↦
      OddType G w C r (m + 1) ∧ OddType G w C r (m + 2) := fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.1⟩
  have u1 := Finset.card_le_card s1
  have u2 := Finset.card_le_card s2
  have t1 := Finset.eq_of_subset_of_card_le s1 (by omega)
  have t2 := Finset.eq_of_subset_of_card_le s2 (by omega)
  have hmod : ∀ k d, r (k % n + d) = r (k + d) := fun k d ↦ (F.inj _ _).mpr (Nat.mod_add_mod _ _ _)
  constructor
  · intro k e1 e2
    have hk : k % n ∈ (Finset.range n).filter fun k ↦
        EvenType G w C r (k + 1) ∧ EvenType G w C r (k + 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        F.even_congr (hmod k 1).symm e1, F.even_congr (hmod k 2).symm e2⟩
    rw [← t1] at hk
    have := (Finset.mem_filter.mp hk).2.2
    rwa [← Nat.add_zero (k % n), hmod k 0] at this
  · intro k e1 e2
    have hk : k % n ∈ (Finset.range n).filter fun m ↦
        OddType G w C r (m + 1) ∧ OddType G w C r (m + 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        F.odd_congr (hmod k 1).symm e1, F.odd_congr (hmod k 2).symm e2⟩
    rw [← t2] at hk
    have := (Finset.mem_filter.mp hk).2.2
    rwa [hmod k 3] at this

end Repair
end FrankNonStrong
end GraphPuzzles
