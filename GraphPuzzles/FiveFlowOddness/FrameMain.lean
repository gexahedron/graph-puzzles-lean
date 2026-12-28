module

public import GraphPuzzles.FiveFlowOddness.FrameChoice
public import GraphPuzzles.FiveFlowOddness.FrameArc
public import GraphPuzzles.FiveFlowOddness.FrameTerminal

@[expose] public section

/-!
# Frames of an even subgraph

The contract theorems of the lane: `frameExistsStatement`, `frameAvoidStatement` and (in
`FrameTerminal`) `terminalStatement`.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Frame

open LoopMultigraph SixFlow

universe u v

/-- Base points on the orbits: if some point `y` with the property `P` lies on the orbit, the base
point is `s ^ 3 y` for such a `y`. -/
theorem exists_base {V : Type u} (s : Equiv.Perm V) (P : V → Prop) :
    ∃ c : V → V, (∀ a, s.SameCycle (c a) a) ∧ (∀ a b, s.SameCycle a b → c a = c b) ∧
      ∀ a b, P b → s.SameCycle a b → ∃ y, P y ∧ c a = (s ^ 3) y := by
  classical
  have hex : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid s), ∃ z : V,
      (Quotient.mk _ z = q) ∧
        ((∃ b, P b ∧ Quotient.mk _ b = q) → ∃ y, P y ∧ z = (s ^ 3) y) := by
    intro q
    by_cases h : ∃ b, P b ∧ Quotient.mk _ b = q
    · obtain ⟨b, hb, rfl⟩ := h
      exact ⟨(s ^ 3) b, Quotient.sound (show s.SameCycle _ _ from ⟨-3, by
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩),
        fun _ ↦ ⟨b, hb, rfl⟩⟩
    · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      exact ⟨z, rfl, fun h' ↦ (h h').elim⟩
  choose g hg1 hg2 using hex
  refine ⟨fun a ↦ g (Quotient.mk _ a), fun a ↦ Quotient.exact (hg1 _), fun a b hab ↦ ?_,
    fun a b hb hab ↦ hg2 _ ⟨b, hb, Quotient.sound (show s.SameCycle _ _ from hab.symm)⟩⟩
  exact congrArg g (Quotient.sound (show s.SameCycle _ _ from hab))

/-- A matching of consecutive pairs on the circuits of an even subgraph. -/
theorem frameExistsStatement : FrameExistsStatement.{u, v} := by
  intro V E _ _ _ _ G _ F hF
  obtain ⟨t, h, s, D⟩ := exists_dir F hF
  obtain ⟨c, hc1, hc2, -⟩ := exists_base s fun _ ↦ False
  obtain ⟨N, hN, -⟩ := exists_frame D hF c hc1 hc2
  exact ⟨N, hN⟩

/-- With girth at least six the missed vertices of the circuits and their neighbours on the
circuits can avoid the neighbours of the vertex outside the circuits. -/
theorem frameAvoidStatement : FrameAvoidStatement.{u, v} := by
  intro V E _ _ _ _ G _ _ hG F hF hiso
  obtain ⟨t, h, s, D⟩ := exists_dir F hF
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_base s
    fun y ↦ G.degreeIn F y = 2 ∧ ∃ x, G.degreeIn F x = 0 ∧ GAdj G x y
  obtain ⟨N, hN, hmiss⟩ := exists_frame D hF c hc1 hc2
  refine ⟨N, hN, fun x a b hx ha ha2 hb hxb ↦ ?_⟩
  have hab : b = a ∨ b = s a ∨ a = s b := hb.imp_right D.fadj
  have hcyc : s.SameCycle a b := by
    rcases hab with rfl | rfl | rfl
    · exact .refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have hb2 : G.degreeIn F b = 2 := by
    refine (hF b).resolve_left fun h0 ↦ ?_
    rcases hab with rfl | rfl | rfl
    · omega
    · have := D.deg_succ hF ha2; omega
    · rw [D.fix b h0] at ha2; omega
  obtain ⟨y, ⟨hy2, x', hx', hxy⟩, hcy⟩ := hc3 a b ⟨hb2, x, hx, hxb⟩ hcyc
  obtain rfl : x' = x := Finset.card_le_one.1 hiso x' (by simp [isolated, hx']) x
    (by simp [isolated, hx])
  have ha' : a = (s ^ 2) y := by
    rw [hmiss a ha, hcy, Equiv.Perm.inv_eq_iff_eq, pow_succ', Equiv.Perm.mul_apply]
  have hno := not_gadj_pow D hF hG hx hy2 hxy
  rcases hab with rfl | rfl | h1
  · exact hno 2 (by omega) (by omega) (ha' ▸ hxb)
  · refine hno 3 (by omega) (by omega) ?_
    rwa [pow_succ', Equiv.Perm.mul_apply, ← ha']
  · refine hno 1 (by omega) (by omega) ?_
    have h2 : b = s y := s.injective (by rw [← h1, ha', pow_two, Equiv.Perm.mul_apply])
    rwa [pow_one, ← h2]

end Frame
end FiveFlowOddness
end GraphPuzzles
