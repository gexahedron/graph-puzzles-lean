module

public import GraphPuzzles.RemovableCircuits.MarksCount

@[expose] public section

/-!
# Marks: the contract theorem

* `level_marks`: at a level `1 ≤ i < t` of the chain of a display without a removable circuit, an
  interior level has two labels, every link on `C_i` is marked if `1 < i`, and every link on
  `C_{i+1}` is marked if `i + 1 < t`.
* `marksStatement`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Marks

/-- Two different members of a parity class exhaust it when there are four positions. -/
theorem all_of_two {k b : ℕ} (hk : k = 2) {mark : Fin (2 * k) → Prop}
    (h : ∃ p p' : Fin (2 * k), p ≠ p' ∧ p.val % 2 = b ∧ p'.val % 2 = b ∧ mark p ∧ mark p') :
    ∀ q : Fin (2 * k), q.val % 2 = b → mark q := by
  obtain ⟨p, p', h1, h2, h3, h4, h5⟩ := h
  intro q hq
  have h1' : p.val ≠ p'.val := fun h ↦ h1 (Fin.ext h)
  have := p.2
  have := p'.2
  have := q.2
  rcases (by omega : q.val = p.val ∨ q.val = p'.val) with h | h
  · rwa [Fin.ext h]
  · rwa [Fin.ext h]

theorem level_marks (hHam : HamStatement) (hIns : InsertStatement) (hDist : DistStatement)
    (hChord : ChordStatement) {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {t : ℕ}
    {lev : Fin n → ℕ} (hn : n % 2 = 1) (h5 : 5 ≤ n) (hrem : ¬ PermRemovable π)
    (hc : IsChain π s t lev) {i : ℕ} (h1 : 1 ≤ i) (hit : i < t) :
    ∃ (k : ℕ) (pos : Fin (2 * k) → Bool × Fin n), IsEnum π s lev i pos ∧
      (1 < i → i + 1 < t → (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = i).card = 2) ∧
      (1 < i → ∀ p : Fin (2 * k), p.val % 2 = 0 → LinkMarked π s lev i pos p) ∧
      (i + 1 < t → ∀ q : Fin (2 * k), q.val % 2 = 1 → LinkMarked π s lev i pos q) := by
  obtain ⟨k, pos, he⟩ := hHam n π s t lev i hn h5 hrem hc h1 hit
  have h3 : 3 ≤ n := by omega
  have ht := hc.three
  obtain ⟨hcard, c, hd, hr⟩ := exists_diagram he
  have hev : k % 2 = 0 := by rw [← hcard]; exact hc.even i
  have hk : 0 < k := by
    obtain ⟨j, hj⟩ := hc.nonempty i h1 hit
    rw [← hcard]
    exact Finset.card_pos.2 ⟨j, by simpa using hj⟩
  obtain ⟨d1, d2, d3⟩ := hDist k c (LinkMarked π s lev i pos) ⟨0, hk⟩
    (valid hn h3 hc he hd _) hev (sep_marked he hr) (fun p q c' hp hq mp mq hi ↦
      (hChord (k + 1) c' (Fin.last k)
        (hIns n π s t lev i k pos c p q c' hn h5 hrem hc h1 hit he hd hp hq mp mq hi)).1)
  refine ⟨k, pos, he, fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [hcard]
    exact d1 (low_two hn h3 hc he a hit) (high_two hn h3 hc he h1 b)
  · by_cases b : i + 1 < t
    · have hl := low_two hn h3 hc he a hit
      exact all_of_two (d1 hl (high_two hn h3 hc he h1 b)) hl
    · exact d3 (last_one hn h3 hc he (by omega))
  · by_cases a : 1 < i
    · have hh := high_two hn h3 hc he h1 b
      exact all_of_two (d1 (low_two hn h3 hc he a hit) hh) hh
    · have : i = 1 := by omega
      subst this
      exact d2 (first_one hn h3 hc he)

/-- The conclusions about marks for the chain of a display without a removable circuit. -/
theorem marksStatement : HamStatement → InsertStatement → DistStatement → ChordStatement →
    MarksStatement := by
  intro hHam hIns hDist hChord n π s t lev hn h5 hrem hc
  have h3 : 3 ≤ n := by omega
  constructor
  · intro l h1 h2
    obtain ⟨k, pos, -, h, -⟩ :=
      level_marks hHam hIns hDist hChord hn h5 hrem hc (i := l) (by omega) (by omega)
    exact h h1 h2
  · intro c x hx hy hl
    have hg := lev_range hc hx
    obtain ⟨k, pos, he, -, hP, hQ⟩ :=
      level_marks hHam hIns hDist hChord hn h5 hrem hc hg.1 hg.2
    obtain ⟨m, hm⟩ := (he.range x).1 ⟨hx, rfl⟩
    have nb : ∀ b < 2, c = linkColour (lev (lab π x)) b →
        ¬ LinkMarked π s lev (lev (lab π x)) pos (lnk b m) := by
      intro b hb hcb h
      have := (marked_lnk hn h3 he hb m).1 h
      rw [hm, ← hcb] at this
      rcases this with h | h
      · exact hy h
      · exact h hl
    by_contra hne
    push Not at hne
    rcases circ_cases c (lev (lab π x)) with ⟨h, -⟩ | ⟨h, -⟩
    · refine nb 0 (by omega) (circ_eq_low h) (hP ?_ _ (lnk_parity (by omega) m))
      have := hne.1
      omega
    · refine nb 1 (by omega) (circ_eq_high h) (hQ ?_ _ (lnk_parity (by omega) m))
      have := hne.2
      omega

end Marks
end RemovableCircuits
end GraphPuzzles
