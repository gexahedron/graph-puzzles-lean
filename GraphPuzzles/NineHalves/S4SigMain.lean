module

public import GraphPuzzles.NineHalves.S2BasMain
public import GraphPuzzles.NineHalves.S3LabBasic
public import GraphPuzzles.NineHalves.S4ParMain

@[expose] public section

/-!
# v1 Lemma 4.2 (`ac:signing`): the signing of a choice

* `acChoiceStatement`: a choice is a label path, its matching exposes `A_x` and `B_y`, and the
  signing of the choice is the unique signing with the stated signs at the ends of the two rim
  edges that alternates along all other rim edges;
* `acSigningStatement`: this signing and the matching form an alternating pair if and only if the
  choice is admissible.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S4Sig

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### Signs along a rim without one edge -/

theorem pathSign_eq_one_iff (c : Bool) (t y u : Fin n) :
    F.pathSign c t y u = 1 ↔ Even (F.pathDist c t y u) := by
  unfold Frame.pathSign
  split_ifs with h <;> simp [h]

theorem pathSign_cases (c : Bool) (t y u : Fin n) :
    F.pathSign c t y u = 1 ∨ F.pathSign c t y u = -1 := by
  unfold Frame.pathSign
  split_ifs <;> simp

theorem pathDist_self (c : Bool) (t y : Fin n) : F.pathDist c t y t = 0 := by
  unfold Frame.pathDist
  split_ifs <;> exact S2Dist.dist_self F c t

/-- The sign at the first end of the path is `1`. -/
theorem pathSign_left (c : Bool) (t y : Fin n) : F.pathSign c t y t = 1 := by
  rw [pathSign_eq_one_iff, pathDist_self]
  exact Even.zero

/-- The other end of the path has distance `n - 1`. -/
theorem pathDist_end (hn : 3 ≤ n) {c : Bool} {t y : Fin n} (h : F.Adj c t y) :
    F.pathDist c t y y = n - 1 := by
  rcases (S4Par.adj_iff F c t y).1 h with rfl | rfl
  · have h1 := S2Dist.dist_add_dist F c (S2Dist.succ_ne F c (by omega) t)
    have h2 := S2Dist.dist_self_succ F c (by omega) t
    rw [S4Par.pathDist_succ]
    omega
  · rw [S4Par.pathDist_pred F hn, ← S2Dist.fwd_pred F c t, S2Dist.dist_fwd F c t (by omega)]

/-- For odd `n` the sign at the other end of the path is `1`. -/
theorem pathSign_right (hn : 3 ≤ n) (hodd : Odd n) {c : Bool} {t y : Fin n}
    (h : F.Adj c t y) : F.pathSign c t y y = 1 := by
  rw [pathSign_eq_one_iff, pathDist_end F hn h]
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff]
  omega

/-- The distances of consecutive labels from the first end of the path differ by one. -/
theorem pathDist_step (hn : 3 ≤ n) {c : Bool} {t y : Fin n} (h : F.Adj c t y) {u : Fin n}
    (hu : u ≠ (F.rimEdge c t y).2) :
    F.pathDist c t y u = F.pathDist c t y (F.succ c u) + 1 ∨
      F.pathDist c t y (F.succ c u) = F.pathDist c t y u + 1 := by
  rcases (S4Par.adj_iff F c t y).1 h with rfl | rfl
  · simp only [Frame.rimEdge, ↓reduceIte] at hu
    left
    rw [S4Par.pathDist_succ, S4Par.pathDist_succ]
    have h1 := S2Dist.dist_add_cases F c u (F.succ c u) t
    have h2 := S2Dist.dist_self_succ F c (by omega) u
    have h3 := S2Dist.dist_lt F c (F.succ c u) t
    have h4 := S2Dist.dist_pos F c hu
    omega
  · simp only [Frame.rimEdge, S2Dist.succ_ne_pred F c hn t, ↓reduceIte] at hu
    right
    rw [S4Par.pathDist_pred F hn, S4Par.pathDist_pred F hn]
    exact S2Dist.dist_succ F c fun h1 ↦ hu ((S2Dist.succ_eq_iff F c).1 h1)

/-- The signs alternate along all edges of the rim except the removed one. -/
theorem pathSign_alt (hn : 3 ≤ n) {c : Bool} {t y : Fin n} (h : F.Adj c t y) {u : Fin n}
    (hu : u ≠ (F.rimEdge c t y).2) :
    F.pathSign c t y u = -F.pathSign c t y (F.succ c u) := by
  unfold Frame.pathSign
  rcases pathDist_step F hn h hu with h1 | h1 <;> simp only [h1, Nat.even_add_one] <;>
    split_ifs <;> rfl

/-- Two functions that alternate along the rim without the edge from `a` to its successor are equal
if they agree at that successor. -/
theorem eq_of_alt (c : Bool) (a : Fin n) {g h : Fin n → ℤ}
    (h0 : g (F.succ c a) = h (F.succ c a)) (hg : ∀ u, u ≠ a → g u = -g (F.succ c u))
    (hh : ∀ u, u ≠ a → h u = -h (F.succ c u)) (u : Fin n) : g u = h u := by
  have key : ∀ i, i < n → g (F.fwd c (F.succ c a) i) = h (F.fwd c (F.succ c a) i) := by
    intro i
    induction i with
    | zero => intro _; rwa [S2Dist.fwd_zero]
    | succ i ih =>
      intro hi
      have h1 : F.fwd c (F.succ c a) i ≠ a := fun h1 ↦ by
        have h2 : F.fwd c (F.succ c a) i = F.fwd c (F.succ c a) (n - 1) := by
          rw [S2Dist.fwd_pred, S2Dist.pred_succ, h1]
        have h3 := (S2Dist.fwd_inj F c _ (by omega) (by omega)).1 h2
        omega
      have h2 := hg _ h1
      have h3 := hh _ h1
      have h4 := ih (by omega)
      rw [S2Dist.succ_fwd] at h2 h3
      omega
  have h1 := key _ (S2Dist.dist_lt F c (F.succ c a) u)
  rwa [S2Dist.fwd_dist] at h1

/-! ### The signing of a choice -/

theorem choiceSigning_false (x t y u : Fin n) :
    F.choiceSigning x t y (false, u) = F.pathSign false t y u := by
  simp [Frame.choiceSigning]

theorem choiceSigning_true (x t y u : Fin n) :
    F.choiceSigning x t y (true, u) = -F.pathSign true t x u := by
  simp [Frame.choiceSigning]

theorem isSigning_choiceSigning (x t y : Fin n) : IsSigning (F.choiceSigning x t y) := by
  rintro ⟨c, u⟩
  cases c
  · rw [choiceSigning_false]
    exact pathSign_cases F false t y u
  · rw [choiceSigning_true]
    rcases pathSign_cases F true t x u with h | h <;> simp [h]

/-- The signs at the ends of the two rim edges of the choice. -/
theorem choiceSigning_ends (hn : 3 ≤ n) (hodd : Odd n) {x t y : Fin n} (h : F.IsChoice x t y) :
    F.choiceSigning x t y (false, t) = 1 ∧ F.choiceSigning x t y (false, y) = 1 ∧
      F.choiceSigning x t y (true, t) = -1 ∧ F.choiceSigning x t y (true, x) = -1 := by
  simp only [choiceSigning_false, choiceSigning_true, pathSign_left,
    pathSign_right F hn hodd h.1, pathSign_right F hn hodd h.2, and_self]

/-- The signing of the choice alternates along all rim edges except the two of the choice. -/
theorem choiceSigning_alt (hn : 3 ≤ n) {x t y : Fin n} (h : F.IsChoice x t y)
    (e : Bool × Fin n) (h1 : e ≠ F.rimEdge true x t) (h2 : e ≠ F.rimEdge false t y) :
    F.choiceSigning x t y (e.1, e.2) = -F.choiceSigning x t y (e.1, F.succ e.1 e.2) := by
  obtain ⟨c, u⟩ := e
  cases c
  · simp only [choiceSigning_false]
    exact pathSign_alt F hn h.2 fun h3 ↦ h2 (Prod.ext rfl h3)
  · simp only [choiceSigning_true]
    rw [S3Lab.rimEdge_comm F hn (S3Lab.adj_symm F h.1)] at h1
    rw [pathSign_alt F hn h.1 fun h3 ↦ h1 (Prod.ext rfl h3)]

/-- The signing of the choice is determined by its signs at the ends of the two rim edges and by the
alternation along the other rim edges. -/
theorem eq_choiceSigning (hn : 3 ≤ n) (hodd : Odd n) {x t y : Fin n} (h : F.IsChoice x t y)
    {s : Frame.Vertex n → ℤ}
    (h1 : s (false, t) = 1 ∧ s (false, y) = 1 ∧ s (true, t) = -1 ∧ s (true, x) = -1)
    (h2 : ∀ e : Bool × Fin n, e ≠ F.rimEdge true x t → e ≠ F.rimEdge false t y →
      s (e.1, e.2) = -s (e.1, F.succ e.1 e.2)) : s = F.choiceSigning x t y := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := choiceSigning_ends F hn hodd h
  have h3 := choiceSigning_alt F hn h
  funext ⟨c, u⟩
  cases c
  · refine eq_of_alt F false (F.rimEdge false t y).2 (g := fun u ↦ s (false, u))
      (h := fun u ↦ F.choiceSigning x t y (false, u)) ?_ ?_ ?_ u
    · rcases S3Lab.rimEdge_ends F h.2 with ⟨-, h4⟩ | ⟨-, h4⟩ <;> simp only [h4]
      · rw [a2, b2]
      · rw [a1, b1]
    · exact fun v hv ↦ h2 (false, v) (fun h4 ↦ Bool.false_ne_true (congrArg Prod.fst h4))
        fun h4 ↦ hv (congrArg Prod.snd h4)
    · exact fun v hv ↦ h3 (false, v) (fun h4 ↦ Bool.false_ne_true (congrArg Prod.fst h4))
        fun h4 ↦ hv (congrArg Prod.snd h4)
  · refine eq_of_alt F true (F.rimEdge true x t).2 (g := fun u ↦ s (true, u))
      (h := fun u ↦ F.choiceSigning x t y (true, u)) ?_ ?_ ?_ u
    · rcases S3Lab.rimEdge_ends F (S3Lab.adj_symm F h.1) with ⟨-, h4⟩ | ⟨-, h4⟩ <;>
        simp only [h4]
      · rw [a3, b3]
      · rw [a4, b4]
    · exact fun v hv ↦ h2 (true, v) (fun h4 ↦ hv (congrArg Prod.snd h4))
        fun h4 ↦ Bool.false_ne_true (congrArg Prod.fst h4).symm
    · exact fun v hv ↦ h3 (true, v) (fun h4 ↦ hv (congrArg Prod.snd h4))
        fun h4 ↦ Bool.false_ne_true (congrArg Prod.fst h4).symm

/-! ### The label path of a choice -/

/-- A choice with `x ≠ y` is a label path. -/
theorem isLabelPath_choice (hn : 2 ≤ n) {x t y : Fin n} (h : F.IsChoice x t y) (hxy : x ≠ y) :
    F.IsLabelPath true [x, t, y] := by
  have h1 : x ≠ t := S3Lab.adj_ne F hn (S3Lab.adj_symm F h.1)
  have h2 : t ≠ y := S3Lab.adj_ne F hn h.2
  exact ⟨by simp, by simp [h1, h2, hxy], S3Lab.adj_symm F h.1, h.2, trivial⟩

theorem pathRim_choice (x t y : Fin n) :
    F.pathRim true [x, t, y] = [F.rimEdge true x t, F.rimEdge false t y] := rfl

/-- The exposed vertices of the matching of a choice are `A_x` and `B_y`. -/
theorem missed_choiceMatching (hn : 2 ≤ n) {x t y : Fin n} (h : F.IsLabelPath true [x, t, y]) :
    Frank.missed F.graph (F.choiceMatching x t y) = {(false, x), (true, y)} := by
  obtain ⟨p, q, -, h1, h2, h3⟩ := S3Lab.missed_pathMatching F hn h
  have h4 : p = (false, x) := (Option.some.inj h2).symm
  have h5 : q = (true, y) := (Option.some.inj h3).symm
  rw [Frame.choiceMatching, h1, h4, h5]

/-- In a cyclically `5`-edge-connected graph the labels `x` and `y` of a choice are distinct. -/
theorem choice_ne (hcyc : NoCyclicCutBelow F.graph 5) {x t y : Fin n} (h : F.IsChoice x t y) :
    x ≠ y := by
  rintro rfl
  exact (S2Bas.preBasicStatement n F hcyc).2.2.1 t x ⟨h.2, h.1⟩

/-- The text after v1 Definition 4.1. -/
theorem acChoiceStatement : AcChoiceStatement := by
  intro n _ F hcyc hodd x t y h
  have hn : 3 ≤ n := by have := (S2Bas.preBasicStatement n F hcyc).1; omega
  have hxy := choice_ne F hcyc h
  have hp := isLabelPath_choice F (by omega) h hxy
  refine ⟨⟨hxy, S3Lab.adj_ne F (by omega) (S3Lab.adj_symm F h.1),
    S3Lab.adj_ne F (by omega) (S3Lab.adj_symm F h.2)⟩, hp, rfl,
    missed_choiceMatching F (by omega) hp, rfl, fun s _ ↦ ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨choiceSigning_ends F hn hodd h, choiceSigning_alt F hn h⟩
  · exact fun h1 ↦ eq_choiceSigning F hn hodd h h1.1 h1.2

/-- **v1 Lemma 4.2** (`ac:signing`). -/
theorem acSigningStatement : AcSigningStatement := by
  intro n _ F hcyc hodd x t y h
  have hn : 3 ≤ n := by have := (S2Bas.preBasicStatement n F hcyc).1; omega
  have hp := isLabelPath_choice F (by omega) h (choice_ne F hcyc h)
  obtain ⟨h1, h2, h3, h4⟩ := choiceSigning_ends F hn hodd h
  have h5 : F.IsAdmissible x t y ↔
      F.choiceSigning x t y (false, x) = 1 ∧ F.choiceSigning x t y (true, y) = -1 := by
    rw [choiceSigning_false, choiceSigning_true, neg_inj, pathSign_eq_one_iff,
      pathSign_eq_one_iff, Frame.IsAdmissible]
  refine ⟨?_, fun h6 ↦ ⟨missed_choiceMatching F (by omega) hp, h5.1 h6⟩⟩
  rw [Frame.choiceMatching,
    S3Lab.isAlternating_pathMatching_iff F (by omega) hp (isSigning_choiceSigning F x t y), h5]
  constructor
  · rintro ⟨h6, -⟩
    have h7 := h6 x (by simp)
    have h8 := h6 y (by simp)
    omega
  · rintro ⟨h6, h7⟩
    refine ⟨fun a ha ↦ ?_, fun e he ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · rw [pathRim_choice] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
      exact choiceSigning_alt F hn h e he.1 he.2

end S4Sig
end NineHalves
end GraphPuzzles
