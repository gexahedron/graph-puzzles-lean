module

public import GraphPuzzles.AK18.Degrees
public import GraphPuzzles.AK18.Peel
public import GraphPuzzles.AK18.Penrose
public import GraphPuzzles.AK18.Mod5

@[expose] public section

/-!
# The factor 5 from a diagram

For a diagram whose planar states (`P`, `Q`, `I` at every crossing) are planar, with the
`I`-gadgets in `I`-form, of maximum degree `≤ 3`, and whose uncrossed graph has no
nowhere-zero `Z₂²`-flow, the value at `0` of the flow polynomial of the uncrossed graph is
divisible by `5` (AK18, proof of Theorem 1.2).
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial Function
open GraphPuzzles.Planarity hiding deleteEdge

set_option linter.unusedSectionVars false

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V] [DecidableEq E]
  [DecidableEq C]

/-- The hypotheses on a diagram. -/
structure DiagramHyp (K : LoopMultigraph V E) (port : C × Fin 4 → V) : Prop where
  deg : ∀ v, K.degree v + Fintype.card {ck // port ck = v} ≤ 3
  planar : ∀ κ : C → Cfg, Good κ → ∃ ρ : RotationSystem (cfg K port κ),
    IsPlanarMap ρ.rot (endFlip _) ∧ ∀ c, κ c = .I → IForm ρ.rot c

theorem intCast_eq_of_modEq {x y : ℤ} (h : x ≡ y [ZMOD 5]) : ((x : ℤ) : ZMod 5) = (y : ZMod 5) :=
  (ZMod.intCast_eq_intCast_iff x y 5).mpr h

/-- **AK18 Theorem 1.2 for a diagram.** -/
theorem five_dvd_of_diagram (K : LoopMultigraph V E) (port : C × Fin 4 → V)
    (hD : DiagramHyp K port) (hU : nzCount Kl (cfg K port (fun _ ↦ .U)) = 0) :
    (5 : ℤ) ∣ (flowPoly (cfg K port (fun _ ↦ .U))).eval 0 := by
  set a : (C → Cfg) → ZMod 5 := fun κ ↦ (((flowPoly (cfg K port κ)).eval 0 : ℤ) : ZMod 5)
  set b : (C → Cfg) → ZMod 5 := fun κ ↦ (((flowPoly (cfg K port κ)).eval 4 : ℤ) : ZMod 5)
  have hgold : ∀ κ, Good κ → a κ = 3 ^ expo K port κ * b κ ^ 2 := by
    intro κ hκ
    obtain ⟨ρ, hρ, -⟩ := hD.planar κ hκ
    exact golden_mod_five _ (degree_cfg_le_three K port κ hD.deg hκ)
      (isPlanar_iff_map.mpr ⟨ρ, hρ⟩)
  have hXa : ∀ κ c, a (update κ c .X) = a (update κ c .I) + a (update κ c .P) := by
    intro κ c
    simp only [a, flowPoly_X κ c, eval_add, Int.cast_add]
  have hXb : ∀ κ c, b (update κ c .X) = b (update κ c .I) + b (update κ c .P) := by
    intro κ c
    simp only [b, flowPoly_X κ c, eval_add, Int.cast_add]
  have ht : ∀ κ c, Good κ → κ c = .I → b κ = 2 * b (update κ c .Q) + b (update κ c .P) := by
    intro κ c hκ hc
    obtain ⟨ρ, hρ, hI⟩ := hD.planar κ hκ
    have := intCast_eq_of_modEq (tutte_site hc ρ hρ (hI c hc))
    simpa [b] using this
  have h45 : ∀ κ c, a (update κ c .P) + a (update κ c .X) + a (update κ c .Q) +
      a (update κ c .U) = 0 := by
    intro κ c
    have := congrArg (fun z : ℤ ↦ (z : ZMod 5)) (sum_four_eval_zero K port κ c)
    simpa [a] using this
  have hL := Finset.nodup_toList (Finset.univ : Finset C)
  have hall : ∀ c, c ∈ (Finset.univ : Finset C).toList := fun c ↦ by simp
  have hB := stB_all_eq_zero K port hU _ hL hall (fun _ ↦ .P)
  have h := a_U_eq_zero a b (expo K port) hgold hXa hXb ht (expo_I K port) (expo_Q K port) h45
    _ hL hall hB
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h

end GraphPuzzles.AK18
