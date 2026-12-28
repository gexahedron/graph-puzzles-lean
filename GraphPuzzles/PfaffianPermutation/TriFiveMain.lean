module

public import GraphPuzzles.PfaffianPermutation.TriFiveSound
public import GraphPuzzles.PfaffianPermutation.TriFiveSearch

@[expose] public section

/-!
# The case `m = 5` of Lemma 3.1
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriFive

open BergeFulkersonPermutation BergeFulkersonPermutation.Cover RemovableCircuits

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin 5 → Fin n}

/-- The first `m + 1` letters of the word of the interval `k`. -/
def part (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) (k m : ℕ) : List ℕ :=
  (List.range (m + 1)).map (letter π f k)

theorem part_getD (k m h : ℕ) :
    (part π f k m).getD h 0 = if h ≤ m then letter π f k h else 0 := by
  rw [List.getD_eq_getElem?_getD, part, List.getElem?_map]
  split_ifs with c
  · rw [List.getElem?_range (by omega)]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

theorem part_succ (k m : ℕ) : part π f k (m + 1) = part π f k m ++ [letter π f k (m + 1)] := by
  rw [part, List.range_succ, List.map_append]; rfl

/-- Words of consecutive intervals fit; the last one may be incomplete. -/
theorem fits_of {k : ℕ} {W : List (List ℕ)} (h : ∀ r < W.length, ∃ m ≤ len f (k + r),
    W.getD r [] = part π f (k + r) m ∧ (r + 1 < W.length → m = len f (k + r))) :
    Fits π f k W := by
  constructor
  · intro r t g
    obtain ⟨m, m1, m2, -⟩ := h r (get_lt' g)
    rw [get, m2, part_getD] at g ⊢
    have c : t ≤ m := by
      by_contra c
      simp only [c, ↓reduceIte, ne_eq, not_true_eq_false] at g
    simp only [c, ↓reduceIte]
    refine ⟨by omega, trivial, fun s hs ↦ ?_⟩
    rw [get, m2, part_getD]
    simp only [show s ≤ m by omega, ↓reduceIte]
    have := letter_range (π := π) (f := f) (k + r) s
    omega
  · intro r t hr ht
    obtain ⟨m, m1, m2, m3⟩ := h r (by omega)
    rw [get, m2, part_getD, m3 hr]
    simp only [ht, ↓reduceIte]
    have := letter_range (π := π) (f := f) (k + r) t
    omega

theorem fits_part {k m : ℕ} (hm : m ≤ len f k) : Fits π f k [part π f k m] := by
  refine fits_of fun r hr ↦ ⟨m, ?_⟩
  obtain rfl : r = 0 := by simpa using hr
  exact ⟨hm, rfl, fun h ↦ absurd h (by simp)⟩

/-- The beginnings of the words have the properties (i) and (ii). -/
theorem Frame.part_level (F : Frame π f) (hs : ¬ AltSquare π) {k : ℕ} (hk : 3 ≤ k) :
    ∀ m ≤ len f k, part π f k m ∈ level m := by
  intro m
  induction m with
  | zero =>
    intro _
    have : part π f k 0 = [letter π f k 0] := rfl
    rw [this, F.letter_zero]
    exact List.mem_singleton.2 rfl
  | succ m ih =>
    intro hm
    have hf := fits_part (π := π) hm
    rw [level, List.mem_filter]
    constructor
    · rw [List.mem_flatMap]
      refine ⟨_, ih (by omega), ?_⟩
      rw [part_succ]
      have := letter_range (π := π) (f := f) k (m + 1)
      obtain e | e | e : letter π f k (m + 1) = 1 ∨ letter π f k (m + 1) = 2 ∨
          letter π f k (m + 1) = 3 := by omega
      all_goals rw [e]; simp
    · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      constructor
      · rw [← Bool.not_eq_true]
        intro e
        simp only [anyEq, List.any_eq_true] at e
        obtain ⟨h, -, e⟩ := e
        exact F.no_common (link_step (lab f (k + 0)) h) (soundStatement n π f F k hk _ hf _ _ _ _ e)
      · rw [← Bool.not_eq_true]
        exact fun e ↦ hs (F.square_of hk hf e)

theorem wordStatement : WordStatement := by
  intro n π f F hs k hk
  have h6 : len f k < 6 := by
    by_contra c
    have := F.part_level hs hk 6 (by omega)
    rw [level_six] at this
    exact List.not_mem_nil this
  refine level_seven _ h6 (F.len_pos k) _ (F.part_level hs hk _ le_rfl) ?_
  change (part π f k (len f k)).getD _ 0 = 1
  rw [part_getD]
  simp only [le_refl, ↓reduceIte]
  exact F.letter_len k

theorem fits_words {k : ℕ} {W : List (List ℕ)}
    (h : ∀ r < W.length, W.getD r [] = word π f (k + r)) : Fits π f k W :=
  fits_of fun r hr ↦ ⟨len f (k + r), le_rfl, h r hr, fun _ ↦ rfl⟩

/-- The case `m = 5` from the seven words and the computation on them. -/
theorem fiveStatement_of (hw : WordStatement) (ht : TupleStatement) : FiveStatement := by
  intro n π hn hl htri f hr ha
  have F : Frame π f := ⟨hn, hl, htri, hr, ha⟩
  by_contra hs
  have w := hw n π f F hs
  have no : ∀ W : List (List ℕ), (∀ r < W.length, W.getD r [] = word π f (5 + r)) →
      ¬ anySq W = true := fun W h e ↦ hs (F.square_of (by omega) (fits_words h) e)
  rcases ht _ (w 5 (by omega)) _ (w 6 (by omega)) with e | h
  · refine no _ (fun r hr ↦ ?_) e
    obtain rfl | rfl : r = 0 ∨ r = 1 := by simp only [List.length_cons, List.length_nil] at hr; omega
    all_goals rfl
  rcases h _ (w 7 (by omega)) with e | h
  · refine no _ (fun r hr ↦ ?_) e
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by
      simp only [List.length_cons, List.length_nil] at hr; omega
    all_goals rfl
  · refine no _ (fun r hr ↦ ?_) (h _ (w 8 (by omega)))
    obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      simp only [List.length_cons, List.length_nil] at hr; omega
    all_goals rfl

/-- **Section 3, "The case `m = 5`".** -/
theorem fiveStatement : FiveStatement := fiveStatement_of wordStatement tupleStatement

end TriFive
end PfaffianPermutation
end GraphPuzzles
