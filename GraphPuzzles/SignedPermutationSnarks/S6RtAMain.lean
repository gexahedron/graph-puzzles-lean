module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# A perfect matching suffices (Lemma 6.11)

The first part of the proof of Lemma 6.11: a current system of the strip without the label `r`,
with first currents `4` and last currents `2`, is completed by the current `2` in front of both
rows to a closed current system of the whole display.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6RtA

variable {ι : Type} [DecidableEq ι]

/-- The sequence `x` with the current `2` in front. -/
def front (x : ℕ → ZMod 5) (j : ℕ) : ZMod 5 := if j = 0 then 2 else x (j - 1)

theorem front_zero (x : ℕ → ZMod 5) : front x 0 = 2 := rfl

theorem front_succ (x : ℕ → ZMod 5) (j : ℕ) : front x (j + 1) = x j := rfl

/-- The label at the first place of both rows is a block. -/
theorem isBlockAt_first {T : Strip ι} {r : ι} (hA : T.α[0]? = some r) (hB : T.β[0]? = some r) :
    T.IsBlockAt {r} 0 0 := by
  have this := Strip.isBlockAt_singleton (Strip.mem_of_getElem?_α hA)
  rwa [Strip.rkA_eq_of_getElem? hA, Strip.rkB_eq_of_getElem? hB] at this

/-- If `(4, 2; 4, 2)` extends over the strip without its first label `r` of ratio `1`, then the
display has a closed current system. -/
theorem closed_of_extends {T : Strip ι} {r : ι} (hA : T.α[0]? = some r) (hB : T.β[0]? = some r)
    (hρ : T.ρ r = 1) (h : (T.erase {r}).Extends 4 2 4 2) : T.Closed 1 1 := by
  obtain ⟨x, y, hxy, hx0, hx1, hy0, hy1⟩ := h
  have hb := isBlockAt_first hA hB
  have hr : r ∈ T.α := List.mem_of_getElem? hA
  have hlen : T.len = (T.erase {r}).len + 1 := by
    have h1 := hb.len_erase
    have h2 := hb.2.1
    simp only [Finset.card_singleton] at h1 h2
    omega
  have hrA : T.rkA r = 0 := Strip.rkA_eq_of_getElem? hA
  have hrB : T.rkB r = 0 := Strip.rkB_eq_of_getElem? hB
  have key : ∀ i ∈ T.α, i ≠ r → i ∈ (T.erase {r}).α ∧
      T.rkA i = (T.erase {r}).rkA i + 1 ∧ T.rkB i = (T.erase {r}).rkB i + 1 := by
    intro i hi hir
    have a1 : 1 ≤ T.rkA i := by
      by_contra hc
      exact hir ((Strip.rkA_inj hi hr).mp (by omega))
    have b1 : 1 ≤ T.rkB i := by
      by_contra hc
      exact hir ((Strip.rkB_inj hi hr).mp (by omega))
    have a2 := hb.rkA_erase_of_le hi (by simpa using a1)
    have b2 := hb.rkB_erase_of_le hi (by simpa using b1)
    simp only [Finset.card_singleton] at a2 b2
    exact ⟨(Strip.mem_erase_α _).mpr ⟨hi, by simpa using hir⟩, by omega, by omega⟩
  refine ⟨front x, front y, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | j) hj
    · rw [front_zero]; decide
    · exact hxy.x_ne j (by omega)
  · rintro (_ | j) hj
    · rw [front_zero]; decide
    · exact hxy.y_ne j (by omega)
  · intro i hi
    by_cases hir : i = r
    · subst hir
      rw [hrA, hrB, hρ, front_succ, front_succ, front_zero, front_zero, hx0, hy0]
      decide
    · obtain ⟨hm, e1, e2⟩ := key i hi hir
      rw [e1, e2]
      exact hxy.ratio i hm
  · intro i hi
    by_cases hir : i = r
    · subst hir
      rw [hrA, front_succ, front_zero, hx0]
      decide
    · obtain ⟨hm, e1, -⟩ := key i hi hir
      rw [e1]
      exact hxy.step i hm
  · rw [hlen, front_zero, front_succ, hx1]; decide
  · rw [hlen, front_zero, front_succ, hy1]; decide

/-- **Lemma 6.11**, first part: a perfect matching suffices. -/
theorem s6RootMatchStatement (hEncode : EncodeStatement) : S6RootMatchStatement := by
  intro ι _ T r t hodd h3 hA hB hρ hmult hpm
  have hl := (isBlockAt_first hA hB).len_erase
  rw [Finset.card_singleton] at hl
  have hev : Even (T.erase {r}).len := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have h := hEncode ι (T.erase {r}) t 1 1 true false true false (by omega) (by decide) hmult hpm
  have e0 : hh 0 true = 4 := by decide
  have e1 : hh (T.erase {r}).len false = 2 := by
    simp [hh, hev.neg_one_pow]
  simp only [sg_one, one_mul, e0, e1] at h
  exact closed_of_extends hA hB hρ h

end S6RtA
end SignedPermutationSnarks
end GraphPuzzles
