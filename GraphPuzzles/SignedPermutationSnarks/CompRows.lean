module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 5.2, rows of the compressed strip

A row `l` is divided into consecutive pieces `P i`, one for every label `i` of the row
`l.filter (· ∈ K)`. The row edges of a matching of the compressed row give the row edges between
different pieces.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Comp

variable {ι : Type} [DecidableEq ι]

/-- The order of a filtered list is the induced order. -/
theorem idxOf_filter_lt (q : ι → Bool) (l : List ι) :
    ∀ i ∈ l.filter q, ∀ i' ∈ l.filter q,
      l.idxOf i < l.idxOf i' → (l.filter q).idxOf i < (l.filter q).idxOf i' := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i hi i' hi' h
    have hi2 := (List.mem_filter.mp hi).2
    have hi2' := (List.mem_filter.mp hi').2
    have hm := (List.mem_filter.mp hi).1
    have hm' := (List.mem_filter.mp hi').1
    by_cases hai : a = i
    · subst hai
      have hne : a ≠ i' := by rintro rfl; exact lt_irrefl _ h
      rw [List.filter_cons_of_pos hi2, List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
      omega
    · have hai' : a ≠ i' := by
        rintro rfl
        rw [List.idxOf_cons_self] at h
        omega
      have hm1 : i ∈ l := (List.mem_cons.mp hm).resolve_left (Ne.symm hai)
      have hm1' : i' ∈ l := (List.mem_cons.mp hm').resolve_left (Ne.symm hai')
      rw [List.idxOf_cons_ne _ hai, List.idxOf_cons_ne _ hai'] at h
      have := ih i (List.mem_filter.mpr ⟨hm1, hi2⟩) i' (List.mem_filter.mpr ⟨hm1', hi2'⟩)
        (by omega)
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq, List.idxOf_cons_ne _ hai, List.idxOf_cons_ne _ hai']
        omega
      · rw [List.filter_cons_of_neg hq]
        exact this

/-- The row `l` is divided into the pieces `P i`, `i ∈ l'`; the piece `P i` occupies the ranks
`p i, …, p i + |P i| - 1`. -/
structure Pieces (l l' : List ι) (P : ι → Finset ι) (p : ι → ℕ) : Prop where
  sub : ∀ i ∈ l', i ∈ l
  order : ∀ i ∈ l', ∀ i' ∈ l', l.idxOf i < l.idxOf i' → l'.idxOf i < l'.idxOf i'
  self : ∀ i ∈ l', i ∈ P i
  int : ∀ i ∈ l', ∀ x ∈ l, x ∈ P i ↔ p i ≤ l.idxOf x ∧ l.idxOf x < p i + (P i).card
  le : ∀ i ∈ l', p i + (P i).card ≤ l.length
  cover : ∀ x ∈ l, ∃ i ∈ l', x ∈ P i
  disj : ∀ i ∈ l', ∀ i' ∈ l', ∀ x, x ∈ P i → x ∈ P i' → i = i'
  nodup : l.Nodup
  nodup' : l'.Nodup

namespace Pieces

variable {l l' : List ι} {P : ι → Finset ι} {p : ι → ℕ} (H : Pieces l l' P p)
include H

theorem self_int {i : ι} (hi : i ∈ l') : p i ≤ l.idxOf i ∧ l.idxOf i < p i + (P i).card :=
  (H.int i hi i (H.sub i hi)).mp (H.self i hi)

theorem exists_piece {j : ℕ} (hj : j < l.length) : ∃ i ∈ l', p i ≤ j ∧ j < p i + (P i).card := by
  obtain ⟨i, hi, hx⟩ := H.cover l[j] (List.getElem_mem hj)
  have := (H.int i hi _ (List.getElem_mem hj)).mp hx
  rw [H.nodup.idxOf_getElem] at this
  exact ⟨i, hi, this⟩

theorem piece_unique {j : ℕ} {i i' : ι} (hi : i ∈ l') (hi' : i' ∈ l') (h1 : p i ≤ j)
    (h2 : j < p i + (P i).card) (h1' : p i' ≤ j) (h2' : j < p i' + (P i').card) : i = i' := by
  have hj : j < l.length := lt_of_lt_of_le h2 (H.le i hi)
  have hx := List.getElem_mem hj
  refine H.disj i hi i' hi' l[j] ((H.int i hi _ hx).mpr ?_) ((H.int i' hi' _ hx).mpr ?_) <;>
    rw [H.nodup.idxOf_getElem] <;> constructor <;> assumption

/-- Two pieces do not interleave. -/
theorem lt_or {i i' : ι} (hi : i ∈ l') (hi' : i' ∈ l') (h : p i ≤ p i') (hne : i ≠ i') :
    p i + (P i).card ≤ p i' := by
  by_contra hc
  have := H.self_int hi'
  exact hne (H.piece_unique (j := p i') hi hi' h (by omega) le_rfl (by omega))

theorem rank_lt {i i' : ι} (hi : i ∈ l') (hi' : i' ∈ l') (h : p i < p i') :
    l'.idxOf i < l'.idxOf i' := by
  have h1 := H.lt_or hi hi' h.le (by rintro rfl; omega)
  have h2 := H.self_int hi
  have h3 := H.self_int hi'
  exact H.order i hi i' hi' (by omega)

theorem start_lt {i i' : ι} (hi : i ∈ l') (hi' : i' ∈ l') (h : l'.idxOf i < l'.idxOf i') :
    p i < p i' := by
  rcases lt_trichotomy (p i) (p i') with h1 | h1 | h1
  · exact h1
  · have h2 := H.self_int hi
    have h3 := H.self_int hi'
    have := H.piece_unique (j := p i) hi hi' le_rfl (by omega) (by omega) (by omega)
    subst this
    omega
  · have := H.rank_lt hi' hi h1
    omega

theorem next {i i' : ι} (hi : i ∈ l') (hi' : i' ∈ l') (h : l'.idxOf i + 1 = l'.idxOf i') :
    p i + (P i).card = p i' := by
  have h1 := H.start_lt hi hi' (by omega)
  have h2 := H.lt_or hi hi' h1.le (by rintro rfl; omega)
  by_contra hne
  have h3 := H.le i' hi'
  obtain ⟨k, hk, hk1, hk2⟩ := H.exists_piece (j := p i + (P i).card) (by omega)
  have h4 := H.self_int hi
  have h5 : p i < p k := by
    by_contra hc
    have hne' : k ≠ i := by rintro rfl; omega
    have := H.lt_or hk hi (by omega) hne'
    omega
  have h6 := H.rank_lt hi hk h5
  have h7 := H.rank_lt hk hi' (by omega)
  omega

theorem first {i : ι} (hi : i ∈ l') (h : l'.idxOf i = 0) : p i = 0 := by
  by_contra hne
  have h3 := H.le i hi
  obtain ⟨k, hk, hk1, hk2⟩ := H.exists_piece (j := 0) (by omega)
  have := H.rank_lt hk hi (by omega)
  omega

theorem last {i : ι} (hi : i ∈ l') (h : l'.idxOf i + 1 = l'.length) :
    p i + (P i).card = l.length := by
  by_contra hne
  have h3 := H.le i hi
  obtain ⟨k, hk, hk1, hk2⟩ := H.exists_piece (j := p i + (P i).card) (by omega)
  have h4 := H.self_int hi
  have h5 : p i < p k := by
    by_contra hc
    have hne' : k ≠ i := by rintro rfl; omega
    have := H.lt_or hk hi (by omega) hne'
    omega
  have h6 := H.rank_lt hi hk h5
  have := List.idxOf_lt_length_iff.mpr hk
  omega

end Pieces

/-- The matched row edges of the compressed row (`L r`: the edge from rank `r` to `r + 1`) and
the bits `c`, `c'` of its ends. -/
structure RowMatch (n : ℕ) (c c' : Bool) (L : ℕ → Prop) : Prop where
  two : 2 ≤ n
  lt : ∀ r, L r → r + 1 < n
  alt : ∀ r, L r → ¬ L (r + 1)
  fst : L 0 → c = false
  lst : ∀ r, L r → r + 2 = n → c' = false

/-- The entry of rank `r` is matched to the preceding entry, or is the first one and in `Q`. -/
def Pre (c : Bool) (L : ℕ → Prop) (r : ℕ) : Prop := (r = 0 ∧ c = true) ∨ ∃ s, r = s + 1 ∧ L s

/-- The entry of rank `r` is matched to the following entry, or is the last one and in `Q`. -/
def Post (n : ℕ) (c' : Bool) (L : ℕ → Prop) (r : ℕ) : Prop := (r + 1 = n ∧ c' = true) ∨ L r

theorem RowMatch.not_both {n : ℕ} {c c' : Bool} {L : ℕ → Prop} (h : RowMatch n c c' L) (r : ℕ) :
    ¬ (Pre c L r ∧ Post n c' L r) := by
  have h2 := h.two
  rintro ⟨⟨h0, hc⟩ | ⟨s, rfl, hs⟩, ⟨h1, hc'⟩ | hL⟩
  · omega
  · subst h0
    have := h.fst hL
    simp [hc] at this
  · have := h.lst s hs (by omega)
    simp [hc'] at this
  · exact h.alt s hs hL

/-- The ranks of `l` whose row vertices are not matched inside their piece. -/
def Loc (l' : List ι) (P : ι → Finset ι) (p : ι → ℕ) (c c' : Bool) (L : ℕ → Prop) (j : ℕ) :
    Prop :=
  ∃ i ∈ l', (Pre c L (l'.idxOf i) ∧ j = p i) ∨
    (Post l'.length c' L (l'.idxOf i) ∧ j + 1 = p i + (P i).card)

/-- The ranks of the ends in `Q`. -/
def EndQ (m : ℕ) (c c' : Bool) (j : ℕ) : Prop := (j = 0 ∧ c = true) ∨ (j = m - 1 ∧ c' = true)

theorem loc_of_endQ {l l' : List ι} {P : ι → Finset ι} {p : ι → ℕ} (H : Pieces l l' P p)
    {c c' : Bool} {L : ℕ → Prop} (h2 : 2 ≤ l'.length) {j : ℕ} (hj0 : j < l.length)
    (hj : EndQ l.length c c' j) : Loc l' P p c c' L j := by
  rcases hj with ⟨rfl, hc⟩ | ⟨h1, hc⟩
  · have hm : l'[0] ∈ l' := List.getElem_mem (by omega)
    have h0 : l'.idxOf l'[0] = 0 := H.nodup'.idxOf_getElem 0 _
    exact ⟨_, hm, .inl ⟨.inl ⟨h0, hc⟩, (H.first hm h0).symm⟩⟩
  · have hm : l'[l'.length - 1] ∈ l' := List.getElem_mem (by omega)
    have h0 : l'.idxOf l'[l'.length - 1] = l'.length - 1 := H.nodup'.idxOf_getElem _ _
    have h3 := H.last hm (by omega)
    exact ⟨_, hm, .inr ⟨.inl ⟨by omega, hc⟩, by omega⟩⟩

/-- The row edges between different pieces. -/
theorem exists_rowEdges {l l' : List ι} {P : ι → Finset ι} {p : ι → ℕ} (H : Pieces l l' P p)
    {c c' : Bool} {L : ℕ → Prop} (h : RowMatch l'.length c c' L) :
    ∃ g : ℕ → ℕ, ∀ j < l.length, Loc l' P p c c' L j → ¬ EndQ l.length c c' j →
      g j < l.length ∧ (g j = j + 1 ∨ j = g j + 1) ∧ Loc l' P p c c' L (g j) ∧
        ¬ EndQ l.length c c' (g j) ∧ g (g j) = j := by
  classical
  have h2 := h.two
  let S : ℕ → Prop := fun j ↦ ∃ i ∈ l', ∃ s, l'.idxOf i = s + 1 ∧ L s ∧ j = p i
  have key : ∀ s, L s → ∃ i ∈ l', ∃ i' ∈ l', l'.idxOf i = s ∧ l'.idxOf i' = s + 1 ∧
      p i + (P i).card = p i' ∧ p i < p i' ∧ p i' < l.length ∧
      ¬ S (p i' - 1) ∧ S (p i') ∧ Loc l' P p c c' L (p i' - 1) ∧ Loc l' P p c c' L (p i') ∧
      ¬ EndQ l.length c c' (p i' - 1) ∧ ¬ EndQ l.length c c' (p i') := by
    intro s hs
    have hlt := h.lt s hs
    have hi : l'[s] ∈ l' := List.getElem_mem (by omega)
    have hi' : l'[s + 1] ∈ l' := List.getElem_mem hlt
    have e : l'.idxOf l'[s] = s := H.nodup'.idxOf_getElem s _
    have e' : l'.idxOf l'[s + 1] = s + 1 := H.nodup'.idxOf_getElem (s + 1) _
    generalize l'[s] = i at hi e
    generalize l'[s + 1] = i' at hi' e'
    have hn := H.next hi hi' (by omega)
    have h3 := H.self_int hi
    have h4 := H.self_int hi'
    have h5 := H.le i' hi'
    refine ⟨i, hi, i', hi', e, e', hn, by omega, by omega, ?_, ⟨i', hi', s, e', hs, rfl⟩,
      ⟨i, hi, .inr ⟨.inr (e ▸ hs), by omega⟩⟩, ⟨i', hi', .inl ⟨.inr ⟨s, e', hs⟩, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨k, hk, s', hs1, hs2, hs3⟩
      have h6 := H.self_int hk
      have := H.piece_unique (j := p k) hk hi le_rfl (by omega) (by omega) (by omega)
      subst this
      have : s = s' + 1 := by omega
      subst this
      exact h.alt _ hs2 hs
    · rintro (⟨h6, hc⟩ | ⟨h6, hc⟩)
      · have hs0 : s = 0 := by
          by_contra hne
          have hm : l'[0] ∈ l' := List.getElem_mem (by omega)
          have h0 : l'.idxOf l'[0] = 0 := H.nodup'.idxOf_getElem 0 _
          have := H.start_lt hm hi (by omega)
          omega
        subst hs0
        simp [h.fst hs] at hc
      · omega
    · rintro (⟨h6, hc⟩ | ⟨h6, hc⟩)
      · omega
      · have hs0 : s + 2 = l'.length := by
          by_contra hne
          have hm : l'[l'.length - 1] ∈ l' := List.getElem_mem (by omega)
          have h0 : l'.idxOf l'[l'.length - 1] = l'.length - 1 := H.nodup'.idxOf_getElem _ _
          have h7 := H.start_lt hi' hm (by omega)
          have h8 := H.le _ hm
          have h9 := H.self_int hm
          omega
        simp [h.lst s hs hs0] at hc
  refine ⟨fun j ↦ if S j then j - 1 else j + 1, fun j hj hloc hq ↦ ?_⟩
  obtain ⟨k, hk, ⟨hpre, hjk⟩ | ⟨hpost, hjk⟩⟩ := hloc
  · rcases hpre with ⟨h0, hc⟩ | ⟨s, hs, hL⟩
    · exact absurd (.inl ⟨by rw [hjk, H.first hk h0], hc⟩) hq
    · obtain ⟨i, hi, i', hi', e, e', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := key s hL
      have : k = i' := (List.idxOf_inj hk).mp (by omega)
      subst this
      subst hjk
      simp only [a5, a4, ↓reduceIte]
      exact ⟨by omega, .inr (by omega), a6, a8, by omega⟩
  · rcases hpost with ⟨h0, hc⟩ | hL
    · exact absurd (.inr ⟨by have := H.last hk h0; omega, hc⟩) hq
    · obtain ⟨i, hi, i', hi', e, e', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := key _ hL
      have : k = i := (List.idxOf_inj hk).mp (by omega)
      subst this
      have hj1 : j = p i' - 1 := by omega
      have hj2 : p i' - 1 + 1 = p i' := by omega
      subst hj1
      simp only [a4, ↓reduceIte, hj2, a5]
      exact ⟨by omega, .inl trivial, a7, a9, trivial⟩

end Comp
end SignedPermutationSnarks
end GraphPuzzles
