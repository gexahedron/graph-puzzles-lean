module

public import GraphPuzzles.PfaffianPermutation.WinStatements
public import GraphPuzzles.PfaffianPermutation.FifteenBasic

@[expose] public section

/-!
# Windows, supports: alternating lists of slots

The function `allAlt` tests the sets given by the sublists of a row whose parities alternate, and
`altOn` tests this property for the members of a set. A list of odd length with this property,
in the order of a row of odd length cut at any slot, is a set with the property `AltRow`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinSupp

open BergeFulkersonPermutation WinSpec Win

variable {n : ℕ}

/-- The parities alternate along the list, and the first one differs from `last`. -/
def Alt : ℕ → List Slot → Prop
  | _, [] => True
  | last, s :: T => s.par ≠ last ∧ Alt s.par T

/-- The set of the points of a list, added to the set `S`. -/
def code (S : ℕ) (T : List Slot) : ℕ := T.foldl (fun S s ↦ S ||| 1 <<< s.pt) S

theorem testBit_code (T : List Slot) (S p : ℕ) :
    (code S T).testBit p = true ↔ S.testBit p = true ∨ p ∈ T.map Slot.pt := by
  induction T generalizing S with
  | nil => simp [code]
  | cons s T ih =>
    have h := ih (S ||| 1 <<< s.pt)
    have e : (1 <<< s.pt).testBit p = true ↔ p = s.pt := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp [eq_comm]
    rw [show code S (s :: T) = code (S ||| 1 <<< s.pt) T from rfl, h, Nat.testBit_or,
      Bool.or_eq_true, e, List.map_cons, List.mem_cons, or_assoc]

theorem allAlt_of (test : ℕ → ℕ → Bool) (row : List Slot) (last S k : ℕ)
    (h : ∀ T : List Slot, T.Sublist row → Alt last T → test (code S T) (k + T.length) = true) :
    allAlt test row last S k = true := by
  induction row generalizing last S k with
  | nil => exact h [] (List.Sublist.refl _) trivial
  | cons s row ih =>
    rw [allAlt, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨ih _ _ _ fun T hT hA ↦ h T (hT.cons s) hA, ?_⟩
    by_cases hs : s.par = last
    · exact Or.inl (by simp [hs])
    · refine Or.inr (ih _ _ _ fun T hT hA ↦ ?_)
      have := h (s :: T) (hT.cons_cons s) ⟨hs, hA⟩
      rwa [List.length_cons, Nat.add_comm T.length 1, ← Nat.add_assoc] at this

theorem alt_of_altOn (S : ℕ) (row : List Slot) (last : ℕ) (h : altOn S row last = true) :
    Alt last (row.filter fun a ↦ S.testBit a.pt) := by
  induction row generalizing last with
  | nil => trivial
  | cons s row ih =>
    rw [altOn] at h
    by_cases hs : S.testBit s.pt = true
    · simp only [hs, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
      rw [List.filter_cons_of_pos (by exact hs)]
      exact ⟨h.1, ih _ h.2⟩
    · simp only [hs] at h
      rw [List.filter_cons_of_neg (by exact hs)]
      exact ih _ h

theorem alt_parity (T : List Slot) (last : ℕ) (hl : last < 2) (hp : ∀ a ∈ T, a.par < 2)
    (h : Alt last T) (i : ℕ) (hi : i < T.length) : T[i].par % 2 = (last + 1 + i) % 2 := by
  induction T generalizing last i with
  | nil => simp at hi
  | cons s T ih =>
    have hs := hp s List.mem_cons_self
    have h1 := h.1
    cases i with
    | zero => simp only [List.getElem_cons_zero]; omega
    | succ i =>
      have := ih s.par hs (fun a ha ↦ hp a (List.mem_cons_of_mem _ ha)) h.2 i
        (by simpa using hi)
      simp only [List.getElem_cons_succ]
      omega

theorem alt_start (T : List Slot) (last : ℕ) (hp : ∀ a ∈ T, a.par < 2) (h : Alt last T) :
    ∃ c, ∀ (i : ℕ) (hi : i < T.length), T[i].par % 2 = (c + i) % 2 := by
  cases T with
  | nil => exact ⟨0, fun i hi ↦ by simp at hi⟩
  | cons s T =>
    have hs := hp s List.mem_cons_self
    refine ⟨(1 - s.par) + 1, alt_parity (s :: T) (1 - s.par) (by omega) hp ⟨by omega, h.2⟩⟩

/-- A list of slots of odd length that alternates along the row read from the slot `r`. -/
theorem altRow_slots (hn : n % 2 = 1) (r : Fin n) (s : ℕ → Fin n) (T : List Slot)
    (hT : T.length % 2 = 1) (hs : T.Pairwise fun a b ↦ off r (s a.pt) < off r (s b.pt))
    (hp : ∀ a ∈ T, a.par = off r (s a.pt) % 2) {last : ℕ} (h : Alt last T) (U : Finset (Fin n))
    (hU : ∀ x, x ∈ U ↔ ∃ a ∈ T, s a.pt = x) : AltRow U := by
  obtain ⟨c, hc⟩ := alt_start T last (fun a ha ↦ by rw [hp a ha]; omega) h
  let g : Fin T.length → Fin n := fun i ↦ s T[i.val].pt
  have hg : StrictMono fun i ↦ off r (g i) := fun i j hij ↦
    List.pairwise_iff_getElem.1 hs i.val j.val i.isLt j.isLt hij
  have e : U = Finset.univ.image g := by
    ext x
    rw [hU]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.getElem_mem i.isLt, rfl⟩
  have key : ∀ i : Fin T.length, off r (g i) % 2 = (c + i.val) % 2 := by
    intro i
    have h1 := hc i.val i.isLt
    rw [hp _ (List.getElem_mem i.isLt), Nat.mod_mod] at h1
    exact h1
  rw [e, Fifteen.altRow_iff hn _ (by rw [Fifteen.card_list g r hg]; exact hT) r]
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
  rw [Fifteen.rk_list g r hg, Fifteen.rk_list g r hg]
  have := key i
  have := key j
  omega

/-! ### Lists that describe a row -/

variable {r : Fin n} {s : ℕ → Fin n} {N : ℕ} {L : List Slot}

theorem mem_bits {N S p : ℕ} : p ∈ bits N S ↔ p < N ∧ S.testBit p = true := by
  simp [bits]

theorem desc_mem (h : Describes r s N L) (p : ℕ) : p ∈ L.map Slot.pt ↔ p < N := by
  rw [h.perm.mem_iff, List.mem_range]

theorem desc_nodup (h : Describes r s N L) : (L.map Slot.pt).Nodup :=
  h.perm.nodup_iff.2 List.nodup_range

/-- The labels described are distinct. -/
theorem desc_inj (h : Describes r s N L) {p q : ℕ} (hp : p < N) (hq : q < N) (e : s p = s q) :
    p = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ((desc_mem h p).2 hp)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ((desc_mem h q).2 hq)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hs := List.pairwise_iff_getElem.1 h.sorted
  rcases lt_trichotomy i j with hl | rfl | hl
  · have := hs i j hi hj hl
    rw [e] at this
    exact absurd this (lt_irrefl _)
  · rfl
  · have := hs j i hj hi hl
    rw [e] at this
    exact absurd this (lt_irrefl _)

theorem card_image_bits (h : Describes r s N L) (S : ℕ) :
    ((bits N S).image s).card = (bits N S).card :=
  Finset.card_image_of_injOn fun _ hp _ hq e ↦
    desc_inj h (mem_bits.1 (Finset.mem_coe.1 hp)).1 (mem_bits.1 (Finset.mem_coe.1 hq)).1 e

theorem toFinset_points (h : Describes r s N L) (S : ℕ) :
    ((L.filter fun a ↦ S.testBit a.pt).map Slot.pt).toFinset = bits N S := by
  ext p
  rw [List.mem_toFinset, mem_bits, ← desc_mem h, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_filter] at ha
    exact ⟨⟨a, ha.1, rfl⟩, ha.2⟩
  · rintro ⟨⟨a, ha, rfl⟩, hS⟩
    exact ⟨a, List.mem_filter.2 ⟨ha, hS⟩, rfl⟩

/-- The set of the points of a list `T`, part of a list that describes the row. -/
theorem card_points (h : Describes r s N L) {T : List Slot} (hT : T.Sublist L) {S : ℕ}
    (e : (T.map Slot.pt).toFinset = bits N S) : T.length = (bits N S).card := by
  rw [← e, List.toFinset_card_of_nodup ((desc_nodup h).sublist (hT.map _)), List.length_map]

/-- If the part `T` of the row alternates and has odd size, its labels form a set with the
property `AltRow`. -/
theorem altRow_bits (hn : n % 2 = 1) (h : Describes r s N L) {T : List Slot} (hT : T.Sublist L)
    {S last : ℕ} (e : (T.map Slot.pt).toFinset = bits N S) (hodd : T.length % 2 = 1)
    (hA : Alt last T) : AltRow ((bits N S).image s) := by
  refine altRow_slots hn r s T hodd (h.sorted.sublist hT)
    (fun a ha ↦ h.parity a (hT.subset ha)) hA _ fun x ↦ ?_
  rw [← e]
  simp

end WinSupp
end PfaffianPermutation
end GraphPuzzles
