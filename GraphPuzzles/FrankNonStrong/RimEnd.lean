module

public import GraphPuzzles.FrankNonStrong.RimPassage
public import GraphPuzzles.FrankNonStrong.RimTest

@[expose] public section

/-!
# Types of the vertices next to an anchor

Lemma 5.15 of *Graph Puzzles IV.10*, and the Hamilton path that a rim and a spoke form.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ}

/-- The path that begins at `r 1`, follows the rim to the anchor `r 0 = r n` and ends at `w`. -/
def spokePath (r : ℕ → V) (w : V) (n : ℕ) : ℕ → V := fun i ↦ if i < n then r (1 + i) else w

theorem spokePath_lt {i : ℕ} (h : i < n) : spokePath r w n i = r (1 + i) := by
  simp only [spokePath, h, ↓reduceIte]

theorem spokePath_last : spokePath r w n n = w := by
  simp only [spokePath, lt_irrefl, ↓reduceIte]

theorem spokePath_ham (c : Ctx G w C r n) (ha : IsAnchor G w (r 0)) :
    IsHamiltonPath G (spokePath r w n) := by
  have hn := c.pos
  constructor
  · rw [← c.card, Finset.eq_univ_iff_forall]
    intro x
    rw [Finset.mem_image]
    by_cases hx : x = w
    · exact ⟨n, by simp, by rw [spokePath_last, hx]⟩
    · obtain ⟨i, hi, h⟩ := (c.shift 1).surj hx
      exact ⟨i, by rw [Finset.mem_range]; omega, by rw [spokePath_lt hi]; exact h⟩
  · intro i hi
    rw [← c.card] at hi
    by_cases h : i + 1 < n
    · obtain ⟨e, -, he⟩ := c.step (1 + i)
      refine ⟨e, ?_⟩
      rwa [spokePath_lt (by omega), spokePath_lt h, ← add_assoc]
    · have h1 : i + 1 = n := by omega
      obtain ⟨e, he⟩ := ha
      refine ⟨e, ?_⟩
      rw [h1, spokePath_last, spokePath_lt (by omega), show 1 + i = 0 + n by omega, c.per]
      exact joins_symm he

/-- The vertex after an anchor has even type. -/
theorem even_first (hH : HamPathStatement.{u, v}) (h5 : NoCyclicCutBelow G 5) (hP : ¬ HasPair G)
    (c : Ctx G w C r n) {β γ : ℕ} (hr : AnchorRanks G w n r β γ) (hβ : Odd β) (h3 : 3 ≤ β) :
    EvenType G w C r 1 := by
  obtain ⟨h1, h2, h4, hanc⟩ := hr
  have hcard : Fintype.card V - 1 = n := by have := c.card; omega
  have ha : IsAnchor G w (r 0) := (hanc 0 c.pos).2 (.inl rfl)
  have hb : IsAnchor G w (r β) := (hanc β (by omega)).2 (.inr (.inl rfl))
  have hna : ¬ IsAnchor G w (r 1) := by
    rw [hanc 1 (by omega)]
    omega
  obtain ⟨y, hy⟩ := exists_mate c.snark.simple c.snark.cubic c.rim (c.ne 1) hna
  obtain ⟨d, hd, rfl⟩ := (c.shift 1).surj hy.2.1
  beta_reduce at hy
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact mate_ne_self c.snark.simple hy
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact c.mate_ne_next 1 hy
  rcases Nat.even_or_odd' d with ⟨l, rfl | rfl⟩
  · exact ⟨l, by omega, by rw [hcard]; exact hd, hy⟩
  · exfalso
    obtain ⟨k, hk⟩ := c.odd
    obtain ⟨b, rfl⟩ := hβ
    refine hP (hH V E G c.snark h5 _ (spokePath_ham c ha) ⟨l, by omega, by omega, ?_⟩
      ⟨k - b, by omega, by omega, ?_⟩)
    · rw [spokePath_lt c.pos, spokePath_lt hd]
      obtain ⟨-, -, e, -, he⟩ := hy
      exact ⟨e, he⟩
    · rw [hcard, spokePath_last, spokePath_lt (by omega),
        show 1 + (n - (2 * (k - b) + 1)) = 2 * b + 1 by omega]
      exact hb

/-- **Lemma 5.15.** -/
theorem endTypes_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hSt : StrongStatement.{u, v}) (hUn : UnitStatement.{u, v}) (hZ : ZeroStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) : EndTypesStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hP w C r hC hr ha
  have hH := hamPath_core hB hSt hUn hZ
  have c := mkCtx hB hR hG hC hr
  have hrev := ((hR V E G C _ hG.simple (rim_mem hC)
    fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv)).2.2 r hr).2.2.1
  rw [erase_card] at hrev
  have c' := mkCtx hB hR hG hC hrev
  have hcard2 : Fintype.card V - 2 = Fintype.card V - 1 - 1 := by omega
  constructor
  · obtain ⟨β, γ, h1, h2, -, h3, -, -⟩ := gaps hGap h5 hP c ha
    exact even_first hH h5 hP c h1 h2 h3
  · have ha' : IsAnchor G w (r (Fintype.card V - 1 - 0 % (Fintype.card V - 1))) := by
      rw [Nat.zero_mod, Nat.sub_zero, ← Nat.zero_add (Fintype.card V - 1), c.per]
      exact ha
    obtain ⟨β, γ, h1, h2, -, h3, -, -⟩ := gaps hGap h5 hP c' ha'
    obtain ⟨l, hl, hln, hm⟩ := even_first hH h5 hP c' h1 h2 h3
    have h5n := c.five
    obtain ⟨k, hk⟩ := c.odd
    unfold OddType
    rw [hcard2]
    generalize Fintype.card V - 1 = n at *
    beta_reduce at hm
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hm
    refine ⟨k - l, by omega, ?_⟩
    rw [show n - 1 + (2 * (k - l) + 1) = n - 1 - 2 * l + n by omega, c.per]
    by_cases h6 : 1 + 2 * l = n
    · rw [h6, Nat.mod_self, Nat.sub_zero, ← Nat.zero_add n, c.per, Nat.zero_add] at hm
      rwa [show n - 1 - 2 * l = 0 by omega]
    · rw [Nat.mod_eq_of_lt (by omega : 1 + 2 * l < n)] at hm
      rwa [show n - 1 - 2 * l = n - (1 + 2 * l) by omega]

end Rim
end FrankNonStrong
end GraphPuzzles
