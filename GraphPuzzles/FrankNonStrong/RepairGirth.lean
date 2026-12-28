module

public import GraphPuzzles.FrankNonStrong.RepairFrame

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: short circuits

A graph of girth at least six has no closed sequence of three, four or five different vertices in
which consecutive ones are neighbours. So a chord of a rim has length at least five.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem incidence_joins {e : E} {a b : V} (h : G.Joins e a b) (x : V) :
    G.edgeIncidence x e = (if a = x then 1 else 0) + (if b = x then 1 else 0) := by
  rw [edgeIncidence_eq_ite]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exact add_comm _ _

/-- The vertices of a closed sequence contain a cycle. -/
theorem hasCycle_of_closed {m : ℕ} (hm : 2 ≤ m) (c : ℕ → V)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, c i = c j → i = j)
    (hadj : ∀ i < m, IsNbr G (c i) (c (i + 1))) (hclose : IsNbr G (c m) (c 0)) :
    HasCycle G ((Finset.range (m + 1)).image c) := by
  let nx : ℕ → ℕ := fun i ↦ if i = m then 0 else i + 1
  have hnx : ∀ i ≤ m, nx i ≤ m := by
    intro i hi; simp only [nx]; split_ifs <;> omega
  have hex : ∀ i, ∃ e, i ≤ m → G.Joins e (c i) (c (nx i)) := by
    intro i
    by_cases hi : i ≤ m
    · by_cases h : i = m
      · obtain ⟨e, he⟩ := hclose
        exact ⟨e, fun _ ↦ by simpa [nx, h] using he⟩
      · obtain ⟨e, he⟩ := hadj i (by omega)
        exact ⟨e, fun _ ↦ by simpa [nx, h] using he⟩
    · obtain ⟨e, -⟩ := hclose
      exact ⟨e, fun h ↦ absurd h hi⟩
  choose ε hε using hex
  have hinjε : Set.InjOn ε (Finset.range (m + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
    have h1 := joins_ends (hε j hj') (hij ▸ joins_left (hε i hi'))
    have h2 := joins_ends (hε j hj') (hij ▸ joins_right (hε i hi'))
    rcases h1 with h1 | h1
    · exact hinj _ hi' _ hj' h1
    · rcases h2 with h2 | h2
      · have h3 := hinj _ hi' _ (hnx j hj') h1
        have h4 := hinj _ (hnx i hi') _ hj' h2
        simp only [nx] at h3 h4
        split_ifs at h3 h4 <;> omega
      · have h3 := hinj _ hi' _ (hnx i hi') (h1.trans h2.symm)
        simp only [nx] at h3
        split_ifs at h3 <;> omega
  refine ⟨(Finset.range (m + 1)).image ε, ⟨ε 0, Finset.mem_image_of_mem ε
    (Finset.mem_range.mpr (Nat.succ_pos m))⟩, Finset.subset_univ _, ?_, ?_⟩
  · intro x
    rw [Finset.sum_image hinjε]
    have h1 : ∀ i ∈ Finset.range (m + 1), G.edgeIncidence x (ε i) =
        (if c i = x then 1 else 0) + (if c (nx i) = x then 1 else 0) := fun i hi ↦
      incidence_joins (hε i (by simpa [Nat.lt_succ_iff] using hi)) x
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h2 : ∑ i ∈ Finset.range (m + 1), (if c (nx i) = x then (1 : F₂) else 0) =
        ∑ i ∈ Finset.range (m + 1), (if c i = x then (1 : F₂) else 0) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ' _ m]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have : i ≠ m := (Finset.mem_range.mp hi).ne
        simp [nx, this]
      · simp [nx]
    rw [h2]
    have h3 : ∀ y : F₂, y + y = 0 := by decide
    exact h3 _
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    have h1 : ∀ j ≤ m, c j ∈ (Finset.range (m + 1)).image c := fun j hj ↦
      Finset.mem_image_of_mem c (by simpa [Nat.lt_succ_iff] using hj)
    rcases hε i hi' with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> unfold Inside <;> rw [h0, h2]
    · exact ⟨h1 _ hi', h1 _ (hnx i hi')⟩
    · exact ⟨h1 _ (hnx i hi'), h1 _ hi'⟩

/-- No closed sequence of at most five vertices. -/
theorem no_closed (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h6 : GirthAtLeast G 6)
    {m : ℕ} (hm : 2 ≤ m) (hm4 : m ≤ 4) (c : ℕ → V)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, c i = c j → i = j)
    (hadj : ∀ i < m, IsNbr G (c i) (c (i + 1))) (hclose : IsNbr G (c m) (c 0)) : False := by
  obtain ⟨-, -, -, -, h, -⟩ := (hB V E G).2 hG
  have h1 := h 6 h6 _ (hasCycle_of_closed hm c hinj hadj hclose)
  have h2 := Finset.card_image_le (s := Finset.range (m + 1)) (f := c)
  rw [Finset.card_range] at h2
  omega

theorem nbr_symm {a b : V} (h : IsNbr G a b) : IsNbr G b a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, G.joins_comm.mp he⟩

theorem nbr_ne (hs : G.IsSimple) {a b : V} (h : IsNbr G a b) : a ≠ b := by
  obtain ⟨e, he⟩ := h
  exact joins_ne hs he

theorem no_three (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h6 : GirthAtLeast G 6)
    {a b c : V} (h1 : IsNbr G a b) (h2 : IsNbr G b c) (h3 : IsNbr G c a) : False := by
  have n1 := nbr_ne hG.simple h1
  have n2 := nbr_ne hG.simple h2
  have n3 := nbr_ne hG.simple h3
  refine no_closed hB hG h6 (m := 2) le_rfl (by omega)
    (fun i ↦ if i = 0 then a else if i = 1 then b else c) ?_ ?_ ?_
  · intro i hi j hj h
    interval_cases i <;> interval_cases j <;> simp_all
  · intro i hi
    interval_cases i <;> simpa
  · simpa using h3

theorem no_four (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h6 : GirthAtLeast G 6)
    {a b c d : V} (h1 : IsNbr G a b) (h2 : IsNbr G b c) (h3 : IsNbr G c d) (h4 : IsNbr G d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have n1 := nbr_ne hG.simple h1
  have n2 := nbr_ne hG.simple h2
  have n3 := nbr_ne hG.simple h3
  have n4 := nbr_ne hG.simple h4
  refine no_closed hB hG h6 (m := 3) (by omega) (by omega)
    (fun i ↦ if i = 0 then a else if i = 1 then b else if i = 2 then c else d) ?_ ?_ ?_
  · intro i hi j hj h
    interval_cases i <;> interval_cases j <;> simp_all
  · intro i hi
    interval_cases i <;> simpa
  · simpa using h4

theorem mate_nbr {w : V} {C : Finset E} {x y : V} (h : IsMate G w C x y) : IsNbr G x y := by
  obtain ⟨-, -, e, -, he⟩ := h
  exact ⟨e, he⟩

namespace Frame

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}

theorem nbr_succ (F : Frame G w C r n ed ou) (i : ℕ) : IsNbr G (r i) (r (i + 1)) :=
  ⟨ed i, F.edJoin i⟩

/-- A chord does not join vertices of the rim at distance at most four. -/
theorem no_chord (F : Frame G w C r n ed ou) (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G)
    (h6 : GirthAtLeast G 6) {i d : ℕ} (h2 : 2 ≤ d) (h4 : d ≤ 4) (hd : d < n) :
    ¬ IsNbr G (r i) (r (i + d)) := by
  intro h
  refine no_closed hB hG h6 h2 h4 (fun j ↦ r (i + j)) ?_ ?_ (nbr_symm h)
  · intro a ha b hb hab
    rcases lt_trichotomy a b with h' | h' | h'
    · exfalso
      refine F.ne_add (i + a) (d := b - a) (by omega) (by omega) ?_
      rw [show i + a + (b - a) = i + b by omega]; exact hab.symm
    · exact h'
    · exfalso
      refine F.ne_add (i + b) (d := a - b) (by omega) (by omega) ?_
      rw [show i + b + (a - b) = i + a by omega]; exact hab
  · intro j _
    exact F.nbr_succ (i + j)

/-- Consecutive vertices are not mates. -/
theorem not_mate_succ (F : Frame G w C r n ed ou) (i : ℕ) : ¬ IsMate G w C (r i) (r (i + 1)) := by
  rintro ⟨-, -, e, he, hj⟩
  exact he (joins_unique F.simple hj (F.edJoin i) ▸ F.edMem i)

theorem no_mate (F : Frame G w C r n ed ou) (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G)
    (h6 : GirthAtLeast G 6) {i d : ℕ} (h4 : d ≤ 4) (hd : d < n) :
    ¬ IsMate G w C (r i) (r (i + d)) := by
  intro h
  rcases Nat.lt_or_ge d 2 with h' | h'
  · interval_cases d
    · exact nbr_ne F.simple (mate_nbr h) rfl
    · exact F.not_mate_succ i h
  · exact F.no_chord hB hG h6 h' h4 hd (mate_nbr h)

end Frame

end Repair
end FrankNonStrong
end GraphPuzzles
