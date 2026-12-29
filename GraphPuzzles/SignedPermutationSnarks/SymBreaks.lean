module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Symmetries of strips: the number of breaks

Lemma 7.1 in the language of strips. The number of breaks is computed from the list of ratios
in the order of the second row.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Sym

variable {ι : Type} [DecidableEq ι]

/-- The number of changes in the sequence `a, l`. -/
def chg : ℤˣ → List ℤˣ → ℕ
  | _, [] => 0
  | a, b :: l => (if a ≠ b then 1 else 0) + chg b l

/-- The last entry of the sequence `a, l`. -/
def lst : ℤˣ → List ℤˣ → ℤˣ
  | a, [] => a
  | _, b :: l => lst b l

/-- The number of breaks of the cyclic sequence `a, l` whose closing edge is negative. -/
def brk (a : ℤˣ) (l : List ℤˣ) : ℕ := chg a l + if lst a l = a then 1 else 0

theorem lst_snoc (a : ℤˣ) (l : List ℤˣ) (c : ℤˣ) : lst a (l ++ [c]) = c := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact ih b

theorem chg_snoc (a : ℤˣ) (l : List ℤˣ) (c : ℤˣ) :
    chg a (l ++ [c]) = chg a l + if lst a l ≠ c then 1 else 0 := by
  induction l generalizing a with
  | nil => rw [List.nil_append, chg, chg, chg, lst, add_comm]
  | cons b l ih => rw [List.cons_append, chg, ih b, chg, lst, add_assoc]

theorem chg_reverse (a : ℤˣ) (l : List ℤˣ) (c : ℤˣ) :
    chg c (l.reverse ++ [a]) = chg a (l ++ [c]) := by
  induction l generalizing a with
  | nil => simp [chg, eq_comm (a := c)]
  | cons b l ih =>
    rw [List.reverse_cons, chg_snoc, lst_snoc, ih b, List.cons_append, chg, add_comm]
    simp only [ne_comm]

theorem brk_reverse (a : ℤˣ) (l : List ℤˣ) (c : ℤˣ) :
    brk c (l.reverse ++ [a]) = brk a (l ++ [c]) := by
  rw [brk, brk, chg_reverse, lst_snoc, lst_snoc]
  simp only [eq_comm]

theorem units_ne_iff (a b : ℤˣ) : a ≠ b ↔ -a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide

theorem brk_rotate (a b : ℤˣ) (l : List ℤˣ) : brk b (l ++ [-a]) = brk a (b :: l) := by
  have h : lst b l ≠ -a ↔ lst b l = a := by rw [units_ne_iff, neg_inj]
  rw [brk, brk, chg_snoc, lst_snoc, chg, lst]
  simp only [h, units_ne_iff a b]
  omega

theorem chg_parity (a : ℤˣ) (l : List ℤˣ) :
    chg a l % 2 = if lst a l = a then 0 else 1 := by
  induction l generalizing a with
  | nil => simp [chg, lst]
  | cons b l ih =>
    have h := ih b
    rw [chg, lst]
    generalize lst b l = c at h ⊢
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;>
      simp at h ⊢ <;> omega

theorem brk_odd (a : ℤˣ) (l : List ℤˣ) : Odd (brk a l) := by
  have h := chg_parity a l
  rw [Nat.odd_iff, brk]
  split_ifs at h ⊢ <;> omega

theorem chg_eq_sum (a : ℤˣ) (l : List ℤˣ) :
    chg a l = ∑ k ∈ Finset.range l.length,
      if (a :: l)[k]? ≠ (a :: l)[k + 1]? then 1 else 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [chg, ih b, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

theorem lst_eq (a : ℤˣ) (l : List ℤˣ) : (a :: l)[l.length]? = some (lst a l) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [lst, ← ih b]; simp

/-- The number of breaks from the sequence of ratios along the second row. -/
theorem breaks_eq (T : Strip ι) {b : ι} {l : List ι} (hβ : T.β = b :: l) :
    T.breaks = brk (T.ρ b) (l.map T.ρ) := by
  classical
  have hn : T.len = l.length + 1 := by
    rw [Strip.len, T.perm.length_eq, hβ, List.length_cons]
  have hm : ∀ k : ℕ, (T.ρ b :: l.map T.ρ)[k]? = ((b :: l)[k]?).map T.ρ := fun k ↦ by
    rw [← List.map_cons, List.getElem?_map]
  rw [Strip.breaks, Finset.card_filter, hn, Finset.sum_range_succ, brk, chg_eq_sum,
    List.length_map]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < l.length := Finset.mem_range.mp hk
    have h1 : k < (b :: l).length := by rw [List.length_cons]; omega
    have h2 : k + 1 < (b :: l).length := by rw [List.length_cons]; omega
    have h3 : k + 1 ≠ l.length + 1 := by omega
    have h4 : (k + 1) % (l.length + 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
    refine if_congr ?_ rfl rfl
    rw [Strip.IsBreakAt, hβ, hn, hm, hm, h4, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2]
    simp only [h3, ↓reduceIte, Option.map_some, Option.some.injEq, ne_eq]
    constructor
    · rintro ⟨i, i', rfl, rfl, h⟩; exact h
    · intro h; exact ⟨_, _, rfl, rfl, h⟩
  · have h1 : l.length < (b :: l).length := by rw [List.length_cons]; omega
    have h5 := lst_eq (T.ρ b) (l.map T.ρ)
    rw [List.length_map, hm, List.getElem?_eq_getElem h1, Option.map_some,
      Option.some.injEq] at h5
    refine if_congr ?_ rfl rfl
    rw [Strip.IsBreakAt, hβ, hn, Nat.mod_self, List.getElem?_eq_getElem h1, ← h5]
    simp only [↓reduceIte, List.getElem?_cons_zero, Option.some.injEq]
    constructor
    · rintro ⟨i, i', rfl, rfl, h⟩; exact h
    · intro h; exact ⟨_, _, rfl, rfl, h⟩

/-- The number of breaks depends only on the second row and on the ratios. -/
theorem breaks_congr {T U : Strip ι} (hβ : U.β = T.β) (hρ : U.ρ = T.ρ) : U.breaks = T.breaks := by
  have hl : U.len = T.len := by
    rw [Strip.len, Strip.len, U.perm.length_eq, T.perm.length_eq, hβ]
  have h : ∀ k, U.IsBreakAt k ↔ T.IsBreakAt k := fun k ↦ by
    rw [Strip.IsBreakAt, Strip.IsBreakAt, hl, hβ, hρ]
  rw [Strip.breaks, Strip.breaks, hl]
  classical exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ h k)

theorem negRho_breaks (T : Strip ι) : T.negRho.breaks = T.breaks := by
  have h : ∀ k, T.negRho.IsBreakAt k ↔ T.IsBreakAt k := fun k ↦ by
    change (∃ i i', T.β[k]? = some i ∧ T.β[(k + 1) % T.len]? = some i' ∧
      if k + 1 = T.len then -T.ρ i = -T.ρ i' else -T.ρ i ≠ -T.ρ i') ↔ _
    simp only [neg_inj, ne_eq]
    rfl
  classical exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ h k)

theorem revB_breaks (T : Strip ι) {b : ι} {l : List ι} (hβ : T.β = b :: l) :
    T.revB.breaks = T.breaks := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', c, rfl⟩
  · exact breaks_congr (by simp [Strip.revB, hβ]) rfl
  · rw [breaks_eq T hβ, breaks_eq T.revB (b := c) (l := l'.reverse ++ [b])
      (by simp [Strip.revB, hβ])]
    have hr : T.revB.ρ = T.ρ := rfl
    rw [hr]
    simpa using brk_reverse (T.ρ b) (l'.map T.ρ) (T.ρ c)

theorem rotB_breaks (T : Strip ι) {b : ι} {l : List ι} (hβ : T.β = b :: l) :
    (T.rotB (-1)).breaks = T.breaks := by
  have hhead : (T.rotB (-1)).ρ b = -T.ρ b := by simp [Strip.rotB, hβ]
  cases l with
  | nil =>
    rw [breaks_eq T hβ, breaks_eq (T.rotB (-1)) (b := b) (l := []) (by simp [Strip.rotB, hβ])]
    simp [brk, chg, lst]
  | cons c l =>
    have hnd : (b :: c :: l).Nodup := hβ ▸ T.perm.nodup_iff.mp T.nodup
    have hn : b ∉ c :: l := (List.nodup_cons.mp hnd).1
    have htail : ∀ i ∈ c :: l, (T.rotB (-1)).ρ i = T.ρ i := fun i hi ↦ by
      have : b ≠ i := fun h ↦ hn (h ▸ hi)
      simp [Strip.rotB, hβ, this]
    rw [breaks_eq T hβ, breaks_eq (T.rotB (-1)) (b := c) (l := l ++ [b])
      (by simp [Strip.rotB, hβ])]
    rw [List.map_append, List.map_cons, List.map_nil, hhead, htail c (by simp),
      List.map_congr_left fun i hi ↦ htail i (List.mem_cons_of_mem _ hi), List.map_cons]
    exact brk_rotate _ _ _

theorem breaksSym : BreaksSymStatement := by
  intro ι _ T hT
  obtain ⟨b, l, hβ⟩ : ∃ b l, T.β = b :: l := by
    cases h : T.β with
    | nil => rw [Strip.len, T.perm.length_eq, h] at hT; simp at hT
    | cons b l => exact ⟨b, l, rfl⟩
  refine ⟨breaks_congr rfl ?_, rotB_breaks T hβ, breaks_congr rfl rfl, revB_breaks T hβ,
    negRho_breaks T, breaks_eq T hβ ▸ brk_odd _ _⟩
  funext i
  simp [Strip.rotA]

end Sym
end SignedPermutationSnarks
end GraphPuzzles
