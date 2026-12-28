module

public import GraphPuzzles.FiveFlowOddness.SuppressComp

@[expose] public section

/-!
# Vertices of degree two

`suppressStatement`: the induction hypothesis for cubic graphs extends to graphs with vertices of
degree two and three. The vertices of degree two are suppressed one at a time.
-/

namespace GraphPuzzles.FiveFlowOddness.Suppress

open LoopMultigraph SixFlow

universe u v

/-- Suppression of a vertex of degree two keeps the hypotheses. -/
theorem admissible₂_supp {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} {w : V} {e₁ : E} {i₁ : Fin 2} {e₂ : E} {i₂ : Fin 2}
    (D : Deg2 G w e₁ i₁ e₂ i₂) (hw : G.degree w = 2) (hG : Admissible₂ G) :
    Admissible₂ (supp G D.y e₂) where
  bridgeless := bridgeless_supp D hG.bridgeless
  deg x := by rw [degree_supp D]; exact hG.deg x.1
  apart e := by
    -- an end `w` of a kept edge is replaced by the other end of `e₂`, which has degree three
    have hy : G.degree D.y.1 = 3 := by
      have h := hG.apart e₂
      have h' : G.degree (G.endAt e₂ i₂) = 3 ∨ G.degree (G.endAt e₂ (Fin.rev i₂)) = 3 := by
        revert h
        clear D
        fin_cases i₂
        · exact id
        · exact Or.symm
      rw [D.h₂, hw] at h'
      exact h'.resolve_left (by decide)
    have key : ∀ j, G.degree (G.endAt e.1 j) = 3 →
        (supp G D.y e₂).degree ((supp G D.y e₂).endAt e j) = 3 := by
      intro j hj
      rw [degree_supp D]
      by_cases h : G.endAt e.1 j = w
      · simpa only [supp, h, proj_self] using hy
      · simpa only [supp, proj_of_ne _ h] using hj
    exact (hG.apart e.1).imp (key 0) (key 1)
  factor := by
    obtain ⟨F, hF, h4⟩ := hG.factor
    exact ⟨suppF F e₂, even_supp D hF, (oddComps₃_supp_le D hw hF).trans h4⟩

/-- In a cubic graph `cubicCount` is the number of vertices. -/
theorem cubicCount_of_cubic {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    {G : LoopMultigraph V E} (h3 : ∀ x, G.degree x = 3) (K : Finset V) :
    cubicCount G K = K.card := by
  simp [cubicCount, h3]

/-- The induction hypothesis extends to graphs with vertices of degree two. -/
theorem suppressStatement : SuppressStatement.{u, v} := by
  intro n hn
  suffices H : ∀ (m : ℕ) (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
      [DecidableEq E] (G : LoopMultigraph V E), Fintype.card V = m →
      cubicCount G Finset.univ < n → Admissible₂ G → HasFiveFlow G from
    fun V E _ _ _ _ G hlt hG ↦ H _ V E G rfl hlt hG
  intro m
  induction m with
  | zero =>
    intro V E _ _ _ _ G hm hlt hG
    have := Fintype.card_eq_zero_iff.mp hm
    exact ⟨fun _ ↦ 1, fun x ↦ isEmptyElim x, fun _ ↦ show (1 : ZMod 5) ≠ 0 by decide⟩
  | succ m ih =>
    intro V E _ _ _ _ G hm hlt hG
    by_cases h2 : ∃ w, G.degree w = 2
    · obtain ⟨w, hw⟩ := h2
      obtain ⟨e₁, i₁, e₂, i₂, D⟩ := exists_deg2 G hG.apart hw
      refine flow_of_supp D (ih _ _ (supp G D.y e₂) ?_ ?_ (admissible₂_supp D hw hG))
      · rw [Fintype.card_subtype_compl, hm, Fintype.card_subtype_eq, Nat.add_sub_cancel]
      · have := cubicCount_restr D hw Finset.univ
        have hu : restr w (Finset.univ : Finset V) = Finset.univ := by simp [restr]
        rw [hu] at this
        omega
    · have h3 : ∀ x, G.degree x = 3 := fun x ↦ (hG.deg x).resolve_left fun h ↦ h2 ⟨x, h⟩
      refine hn V E G ?_ ⟨hG.bridgeless, h3, ?_⟩
      · rwa [cubicCount_of_cubic h3, Finset.card_univ] at hlt
      · obtain ⟨F, hF, h4⟩ := hG.factor
        refine ⟨F, hF, ?_⟩
        have : oddComponents G F = oddComps₃ G F := by
          simp only [oddComponents, oddComps₃, cubicCount_of_cubic h3]
        rwa [this]

end GraphPuzzles.FiveFlowOddness.Suppress
