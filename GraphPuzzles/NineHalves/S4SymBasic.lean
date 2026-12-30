module

public import GraphPuzzles.NineHalves.S4Defs
public import GraphPuzzles.NineHalves.S2SymBasic
public import GraphPuzzles.NineHalves.S2NumBasic

@[expose] public section

/-!
# Choices under the symmetries of frames

How `pathDist`, `pathSign`, `IsChoice`, `IsAdmissible`, `IsActive`, `choiceSigning` and
`choiceMatching` behave when a rim is reversed (`…_reverse`), when the names of the rims are
exchanged (`…_swap`) and when the labels are renamed (`…_relabel`).
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Sym

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### The two neighbours of a label -/

theorem adj_iff (c : Bool) (t y : Fin n) : F.Adj c t y ↔ y = F.succ c t ∨ y = F.pred c t :=
  or_congr eq_comm (S2Dist.succ_eq_iff F c)

theorem pathDist_succ (c : Bool) (t u : Fin n) :
    F.pathDist c t (F.succ c t) u = F.dist c u t := by
  simp [Frame.pathDist]

theorem pathDist_pred (hn : 3 ≤ n) (c : Bool) (t u : Fin n) :
    F.pathDist c t (F.pred c t) u = F.dist c t u := by
  simp [Frame.pathDist, S2Dist.succ_ne_pred F c hn t]

/-! ### Reversing a rim -/

theorem pathDist_reverse (hn : 3 ≤ n) (d : Bool) {c : Bool} {t y : Fin n} (h : F.Adj c t y)
    (u : Fin n) : (F.reverse d).pathDist c t y u = F.pathDist c t y u := by
  by_cases hc : c = d
  · subst hc
    rcases (adj_iff F c t y).1 h with rfl | rfl
    · rw [pathDist_succ, ← S2Sym.reverse_pred, pathDist_pred _ hn, S2Sym.reverse_dist]
    · rw [pathDist_pred F hn, ← S2Sym.reverse_succ, pathDist_succ, S2Sym.reverse_dist]
  · simp only [Frame.pathDist, S2Sym.reverse_succ_of_ne F hc, S2Sym.reverse_dist_of_ne F hc]

theorem isChoice_reverse (d : Bool) (x t y : Fin n) :
    (F.reverse d).IsChoice x t y ↔ F.IsChoice x t y :=
  and_congr (S2Sym.reverse_adj F d true t x) (S2Sym.reverse_adj F d false t y)

theorem isAdmissible_reverse (hn : 3 ≤ n) (d : Bool) {x t y : Fin n} (h : F.IsChoice x t y) :
    (F.reverse d).IsAdmissible x t y ↔ F.IsAdmissible x t y := by
  simp only [Frame.IsAdmissible, pathDist_reverse F hn d h.1, pathDist_reverse F hn d h.2]

/-! ### Renaming the labels -/

variable (ρ : Equiv.Perm (Fin n))

/-! ### The matching of a choice -/

theorem adj_symm {c : Bool} {a b : Fin n} (h : F.Adj c a b) : F.Adj c b a := Or.symm h

end S4Sym
end NineHalves
end GraphPuzzles
