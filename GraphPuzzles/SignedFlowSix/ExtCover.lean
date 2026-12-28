module

public import GraphPuzzles.SignedFlowSix.ExtBasic

@[expose] public section

/-!
# The circuits covering a ring of pieces (lane `ext`, Lemma 3.1 (ii) and Lemma 5.1)

`κ` assigns to every vertex the digon or the frame on which it lies.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Ext

open LoopMultigraph

/-- Every balanced vertex set (given by `p`, with the switching function `c`) which meets the
class of `v` is left by two edges inside this class. -/
def Circ (S : SG) {K : Type} (κ : S.V → K) : Prop :=
  ∀ p c : S.V → Bool,
    (∀ e, p (S.graph.endAt e 0) = true → p (S.graph.endAt e 1) = true →
      S.neg e = xor (c (S.graph.endAt e 0)) (c (S.graph.endAt e 1))) →
    ∀ v, p v = true → ∃ e e', e ≠ e' ∧
      (∀ i, κ (S.graph.endAt e i) = κ v) ∧ (∀ i, κ (S.graph.endAt e' i) = κ v) ∧
      p (S.graph.endAt e 0) ≠ p (S.graph.endAt e 1) ∧
      p (S.graph.endAt e' 0) ≠ p (S.graph.endAt e' 1)

/-- An edge at `v` joins two different classes. -/
def LinkAt (S : SG) {K : Type} (κ : S.V → K) (v : S.V) : Prop :=
  ∃ e i, S.graph.endAt e i = v ∧ κ (S.graph.endAt e 0) ≠ κ (S.graph.endAt e 1)

/-- The circuit cover of a two-terminal graph: only the entrance and the exit may lack a link. -/
def Cover (P : TT) : Prop :=
  ∃ (K : Type) (κ : P.S.V → K), Circ P.S κ ∧ ∀ v, v ≠ P.s → v ≠ P.f → LinkAt P.S κ v

theorem cover_digon : Cover digon := by
  refine ⟨Unit, fun _ ↦ (), ?_, ?_⟩
  · intro p c h v hv
    have h0 := h (0 : Fin 2)
    have h1 := h (1 : Fin 2)
    change p (0 : Fin 2) = true → p (1 : Fin 2) = true →
      false = xor (c (0 : Fin 2)) (c (1 : Fin 2)) at h0
    change p (0 : Fin 2) = true → p (1 : Fin 2) = true →
      true = xor (c (0 : Fin 2)) (c (1 : Fin 2)) at h1
    have hne : p (0 : Fin 2) ≠ p (1 : Fin 2) := by
      intro he
      have hall : p (0 : Fin 2) = true := by
        change Fin 2 at v
        fin_cases v
        · exact hv
        · exact he.trans hv
      have a0 := h0 hall (he ▸ hall)
      have a1 := h1 hall (he ▸ hall)
      exact Bool.false_ne_true (a0.trans a1.symm)
    exact ⟨(0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1), fun _ ↦ rfl, fun _ ↦ rfl, hne, hne⟩
  · intro v h0 h1
    change Fin 2 at v
    fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1

/-- The first end of an edge of the frame circuit. -/
def fa : Fin 4 → Fin 4 := ![0, 0, 1, 3]
/-- The second end of an edge of the frame circuit. -/
def fb : Fin 4 → Fin 4 := ![1, 3, 2, 2]

theorem two_of_four : ∀ P : Fin 4 → Bool, (∃ i, P i = true) → (∃ i, P i = false) →
    ∃ j j' : Fin 4, j ≠ j' ∧ P (fa j) ≠ P (fb j) ∧ P (fa j') ≠ P (fb j') := by decide

theorem four_odd : ∀ c : Fin 4 → Bool,
    ¬ ∀ j : Fin 4, decide (j = 0) = xor (c (fa j)) (c (fb j)) := by decide

/-- The vertex class in a frame. -/
def frameK {A B K L : Type} (κ : A → K) (μ : B → L) : Fin 4 ⊕ (A ⊕ B) → Unit ⊕ (K ⊕ L)
  | .inl _ => .inl ()
  | .inr (.inl v) => .inr (.inl (κ v))
  | .inr (.inr v) => .inr (.inr (μ v))

theorem cover_frame {P Q : TT} (hP : Cover P) (hQ : Cover Q) : Cover (frame P Q) := by
  obtain ⟨K, κ, hP1, hP2⟩ := hP
  obtain ⟨L, μ, hQ1, hQ2⟩ := hQ
  refine ⟨Unit ⊕ (K ⊕ L), frameK κ μ, ?_, ?_⟩
  · rintro p c h (v | v | v) hv
    · let fe : Fin 4 → Fin 7 ⊕ (P.S.E ⊕ Q.S.E) := fun j ↦ .inl (Fin.castLE (by omega) j)
      have e0 : ∀ j, (frame P Q).S.graph.endAt (fe j) 0 = Sum.inl (fa j) := by
        intro j; fin_cases j <;> rfl
      have e1 : ∀ j, (frame P Q).S.graph.endAt (fe j) 1 = Sum.inl (fb j) := by
        intro j; fin_cases j <;> rfl
      have en : ∀ j, (frame P Q).S.neg (fe j) = decide (j = 0) := by
        intro j; fin_cases j <;> rfl
      have hf : ∃ i : Fin 4, p (Sum.inl i) = false := by
        by_contra hall
        have hall : ∀ i : Fin 4, p (Sum.inl i) = true := fun i ↦ by
          cases hi : p (Sum.inl i)
          · exact absurd ⟨i, hi⟩ hall
          · rfl
        refine four_odd (fun i ↦ c (Sum.inl i)) fun j ↦ ?_
        have := h (fe j)
        rw [e0, e1, en] at this
        exact this (hall _) (hall _)
      obtain ⟨j, j', hj, a, b⟩ := two_of_four (fun i ↦ p (Sum.inl i)) ⟨v, hv⟩ hf
      refine ⟨fe j, fe j', ?_, ?_, ?_, ?_, ?_⟩
      · intro hh
        exact hj (Fin.castLE_injective _ (Sum.inl_injective hh))
      · exact Fin.forall_fin_two.2
          ⟨(congrArg (frameK κ μ) (e0 j)).trans rfl, (congrArg (frameK κ μ) (e1 j)).trans rfl⟩
      · exact Fin.forall_fin_two.2
          ⟨(congrArg (frameK κ μ) (e0 j')).trans rfl, (congrArg (frameK κ μ) (e1 j')).trans rfl⟩
      · rw [e0, e1]; exact a
      · rw [e0, e1]; exact b
    · obtain ⟨e, e', a1, a2, a3, a4, a5⟩ := hP1 (fun v ↦ p (.inr (.inl v)))
        (fun v ↦ c (.inr (.inl v))) (fun e ↦ h (.inr (.inl e))) v hv
      exact ⟨.inr (.inl e), .inr (.inl e'),
        fun hh ↦ a1 (Sum.inl_injective (Sum.inr_injective hh)),
        fun i ↦ congrArg (fun x ↦ Sum.inr (Sum.inl x)) (a2 i),
        fun i ↦ congrArg (fun x ↦ Sum.inr (Sum.inl x)) (a3 i), a4, a5⟩
    · obtain ⟨e, e', a1, a2, a3, a4, a5⟩ := hQ1 (fun v ↦ p (.inr (.inr v)))
        (fun v ↦ c (.inr (.inr v))) (fun e ↦ h (.inr (.inr e))) v hv
      exact ⟨.inr (.inr e), .inr (.inr e'),
        fun hh ↦ a1 (Sum.inr_injective (Sum.inr_injective hh)),
        fun i ↦ congrArg (fun x ↦ Sum.inr (Sum.inr x)) (a2 i),
        fun i ↦ congrArg (fun x ↦ Sum.inr (Sum.inr x)) (a3 i), a4, a5⟩
  · have n4 : frameK κ μ ((frame P Q).S.graph.endAt (.inl 4) 0) ≠
        frameK κ μ ((frame P Q).S.graph.endAt (.inl 4) 1) := by
      intro h; cases h
    have n5 : frameK κ μ ((frame P Q).S.graph.endAt (.inl 5) 0) ≠
        frameK κ μ ((frame P Q).S.graph.endAt (.inl 5) 1) := by
      intro h; cases h
    have n6 : frameK κ μ ((frame P Q).S.graph.endAt (.inl 6) 0) ≠
        frameK κ μ ((frame P Q).S.graph.endAt (.inl 6) 1) := by
      intro h; cases h
    rintro (v | v | v) hs hf
    · change Fin 4 at v
      fin_cases v
      · exact absurd rfl hs
      · exact ⟨.inl 4, 0, rfl, n4⟩
      · exact absurd rfl hf
      · exact ⟨.inl 6, 1, rfl, n6⟩
    · by_cases h1 : v = P.s
      · exact ⟨.inl 4, 1, h1 ▸ rfl, n4⟩
      by_cases h2 : v = P.f
      · exact ⟨.inl 5, 0, h2 ▸ rfl, n5⟩
      obtain ⟨e, i, a, b⟩ := hP2 v h1 h2
      exact ⟨.inr (.inl e), i, congrArg (fun x ↦ Sum.inr (Sum.inl x)) a,
        fun hh ↦ b (Sum.inl_injective (Sum.inr_injective hh))⟩
    · by_cases h1 : v = Q.s
      · exact ⟨.inl 5, 1, h1 ▸ rfl, n5⟩
      by_cases h2 : v = Q.f
      · exact ⟨.inl 6, 0, h2 ▸ rfl, n6⟩
      obtain ⟨e, i, a, b⟩ := hQ2 v h1 h2
      exact ⟨.inr (.inr e), i, congrArg (fun x ↦ Sum.inr (Sum.inr x)) a,
        fun hh ↦ b (Sum.inr_injective (Sum.inr_injective hh))⟩

theorem cover_piece : ∀ d, Cover (piece d)
  | 0 => cover_digon
  | d + 1 => cover_frame cover_digon (cover_piece d)

theorem finRotate_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  intro h
  have h1 := coe_finRotate i
  rw [h] at h1
  split at h1
  · rename_i h2
    rw [h2, Fin.val_last] at h1
    omega
  · omega

/-- The ring of covered two-terminal graphs: every vertex has a link. -/
theorem cover_ring {k : ℕ} (hk : 2 ≤ k) (P : Fin k → TT) (h : ∀ i, Cover (P i)) :
    ∃ (K : Type) (κ : (ring k P).V → K), Circ (ring k P) κ ∧ ∀ v, LinkAt (ring k P) κ v := by
  choose K κ h1 h2 using h
  refine ⟨Σ i, K i, fun v ↦ ⟨v.1, κ v.1 v.2⟩, ?_, ?_⟩
  · rintro p c hc ⟨i, v⟩ hv
    obtain ⟨e, e', a1, a2, a3, a4, a5⟩ := h1 i (fun v ↦ p ⟨i, v⟩)
      (fun v ↦ c ⟨i, v⟩) (fun e ↦ hc (.inl ⟨i, e⟩)) v hv
    exact ⟨.inl ⟨i, e⟩, .inl ⟨i, e'⟩,
      fun hh ↦ a1 (edge_inj P (Sum.inl_injective hh)),
      fun j ↦ congrArg (Sigma.mk i) (a2 j), fun j ↦ congrArg (Sigma.mk i) (a3 j), a4, a5⟩
  · have hl : ∀ i : Fin k, ((ring k P).graph.endAt (.inr i) 0).1 ≠
        ((ring k P).graph.endAt (.inr i) 1).1 := fun i ↦ (finRotate_ne hk i).symm
    rintro ⟨i, v⟩
    by_cases a : v = (P i).f
    · exact ⟨.inr i, 0, a ▸ rfl, fun hh ↦ hl i (congrArg (fun x : Σ i, K i ↦ x.1) hh)⟩
    by_cases b : v = (P i).s
    · obtain ⟨j, rfl⟩ := (finRotate k).surjective i
      exact ⟨.inr j, 1, b ▸ rfl, fun hh ↦ hl j (congrArg (fun x : Σ i, K i ↦ x.1) hh)⟩
    obtain ⟨e, j, c, d⟩ := h2 i v b a
    exact ⟨.inl ⟨i, e⟩, j, congrArg (Sigma.mk i) c, fun hh ↦ d (eq_of_heq (Sigma.mk.inj hh).2)⟩

theorem four_le_card {α : Type} [DecidableEq α] {B : Finset α} {a b c d : α} (ha : a ∈ B)
    (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) : 4 ≤ B.card := by
  have h : ({a, b, c, d} : Finset α) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h2 := Finset.card_le_card h
  rwa [Finset.card_insert_of_notMem (by simp [ab, ac, ad]),
    Finset.card_insert_of_notMem (by simp [bc, bd]),
    Finset.card_insert_of_notMem (by simp [cd]), Finset.card_singleton] at h2

theorem noSmall_of_cover {S : SG} {K : Type} {κ : S.V → K} (h1 : Circ S κ)
    (h2 : ∀ v, LinkAt S κ v) : NoSmallBalancedCut S := by
  intro X hX _ ⟨c, hc⟩
  have hb : ∀ e, (decide (S.graph.endAt e 0 ∈ X) ≠ decide (S.graph.endAt e 1 ∈ X)) →
      e ∈ S.boundary X := fun e he ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hh ↦ he (decide_eq_decide.2 hh)⟩
  have hC := h1 (fun v ↦ decide (v ∈ X)) c
    (fun e a b ↦ hc e (of_decide_eq_true a) (of_decide_eq_true b))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < X.card by omega)
  obtain ⟨e, e', a1, a2, a3, a4, a5⟩ := hC x (decide_eq_true hx)
  by_cases hall : ∀ y ∈ X, κ y = κ x
  · obtain ⟨m, i, b1, b2⟩ := h2 x
    obtain ⟨n, j, c1, c2⟩ := h2 y
    have key : ∀ m i, S.graph.endAt m i ∈ X → κ (S.graph.endAt m 0) ≠ κ (S.graph.endAt m 1) →
        m ∈ S.boundary X := by
      intro m i hm hne
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hh ↦ hne ?_⟩
      have h0 : S.graph.endAt m 0 ∈ X ∧ S.graph.endAt m 1 ∈ X := by
        fin_cases i
        · exact ⟨hm, hh.1 hm⟩
        · exact ⟨hh.2 hm, hm⟩
      exact (hall _ h0.1).trans (hall _ h0.2).symm
    have ne1 : ∀ e m, (∀ i, κ (S.graph.endAt e i) = κ x) →
        κ (S.graph.endAt m 0) ≠ κ (S.graph.endAt m 1) → e ≠ m := by
      rintro e _ he hne rfl
      exact hne ((he 0).trans (he 1).symm)
    refine four_le_card (hb e a4) (hb e' a5) (key m i (b1 ▸ hx) b2) (key n j (c1 ▸ hy) c2) a1
      (ne1 _ _ a2 b2) (ne1 _ _ a2 c2) (ne1 _ _ a3 b2) (ne1 _ _ a3 c2) ?_
    rintro rfl
    have hk : κ (S.graph.endAt m i) = κ (S.graph.endAt m j) := by
      rw [b1, c1]; exact (hall y hy).symm
    have hij : i ≠ j := by
      rintro rfl
      exact hxy (b1.symm.trans c1)
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact b2 hk
    · exact b2 hk.symm
    · exact hij rfl
  · push Not at hall
    obtain ⟨z, hz, hzx⟩ := hall
    obtain ⟨g, g', b1, b2, b3, b4, b5⟩ := hC z (decide_eq_true hz)
    have ne1 : ∀ e g, (∀ i, κ (S.graph.endAt e i) = κ x) →
        (∀ i, κ (S.graph.endAt g i) = κ z) → e ≠ g := by
      rintro e _ he hg rfl
      exact hzx ((hg 0).symm.trans (he 0))
    exact four_le_card (hb e a4) (hb e' a5) (hb g b4) (hb g' b5) a1 (ne1 _ _ a2 b2)
      (ne1 _ _ a2 b3) (ne1 _ _ a3 b2) (ne1 _ _ a3 b3) b1

theorem noSmall_pieceRing {k : ℕ} (d : Fin k → ℕ) (hk : 2 ≤ k) :
    NoSmallBalancedCut (pieceRing d) := by
  obtain ⟨K, κ, h1, h2⟩ := cover_ring hk (fun i ↦ piece (d i)) fun i ↦ cover_piece _
  exact noSmall_of_cover (S := pieceRing d) h1 h2

end Ext
end SignedFlowSix
end GraphPuzzles
