module

public import GraphPuzzles.PfaffianPermutation.FifteenCore

@[expose] public section

/-!
# The fifteen types: Lemma 8.1

`fifteenStatement`: if every outside label of a copy of `H_{9b}` has one of the fifteen types,
there are no outside labels.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Fifteen

open BergeFulkersonPermutation

variable {n : ℕ}

/-- The position of the label `x` on the row `A` cut at the anchor `0`. -/
def pu (f : Fin 9 → Fin n) (x : Fin n) : ℕ := off (f 0) x

/-- The position of the label `x` on the row `B` cut at the anchor `0`. -/
def pv (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (x : Fin n) : ℕ := off (π (f 0)) (π x)

/-- The positions of the anchors in the order of the row `A`, followed by `n`. -/
def ancA (f : Fin 9 → Fin n) (k : ℕ) : ℕ := if h : k < 9 then pu f (f ⟨k, h⟩) else n

/-- The positions of the anchors in the order of the row `B`, followed by `n`. -/
def ancB (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (k : ℕ) : ℕ :=
  if h : k < 9 then pv π f (f (rowB9b ⟨k, h⟩)) else n

/-- Positions of a list of nine slots that alternates, cut at its first member. -/
theorem anch_of_list (hn : n % 2 = 1) (g : Fin 9 → Fin n)
    (hg : StrictMono fun i ↦ off (g 0) (g i)) (h : AltRow (Finset.univ.image g)) :
    Anch n (fun k ↦ if h : k < 9 then off (g 0) (g ⟨k, h⟩) else n) := by
  have hp := list_of_altRow hn (by norm_num) g hg h
  have hs : ∀ i j : Fin 9, i < j → off (g 0) (g i) < off (g 0) (g j) := fun i j hij ↦ hg hij
  exact ⟨⟨off_self _, rfl⟩,
    ⟨hs 0 1 (by decide), hs 1 2 (by decide), hs 2 3 (by decide), hs 3 4 (by decide),
      hs 4 5 (by decide), hs 5 6 (by decide), hs 6 7 (by decide), hs 7 8 (by decide),
      off_lt _ _⟩,
    ⟨hp 1, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hn⟩⟩

/-- The position, cut at `r`, of a slot in a gap between the slots `a` and `b`. -/
theorem gap_pos (r a b x : Fin n) (e : ℕ) (hab : off r a < e)
    (he : e = off r b ∨ (e = n ∧ b = r)) (h0 : 0 < off a x) (h1 : off a x < off a b) :
    off r a < off r x ∧ off r x < e ∧ off a x = off r x - off r a := by
  have := r.isLt
  have := a.isLt
  have := b.isLt
  have := x.isLt
  rcases he with he | ⟨he, hb⟩
  · subst he
    rw [off_eq] at *
    rw [off_eq] at *
    simp only [off_eq] at *
    split_ifs at * <;> omega
  · subst hb he
    simp only [off_eq] at *
    split_ifs at * <;> omega

/-- A slot code of a row in terms of positions. -/
theorem code_pos (g : Fin 9 → Fin n) {P : ℕ → ℕ}
    (hP : P = fun k ↦ if h : k < 9 then off (g 0) (g ⟨k, h⟩) else n) (hA : Anch n P)
    (x : Fin n) (j : Fin 9) (c : ℕ) (h0 : 0 < off (g j) x)
    (h1 : off (g j) x < off (g j) (g (j + 1))) (hc : c = 2 * j.val + (off (g j) x + 1) % 2) :
    P (c / 2) < off (g 0) x ∧ off (g 0) x < P (c / 2 + 1) ∧
      off (g 0) x % 2 = (c / 2 + c % 2 + 1) % 2 := by
  have hj : c / 2 = j.val := by omega
  rw [hj]
  have e1 : P j.val = off (g 0) (g j) := by
    rw [hP]; simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have e2 : P (j.val + 1) = off (g 0) (g (j + 1)) ∨ (P (j.val + 1) = n ∧ g (j + 1) = g 0) := by
    rw [hP]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
  have e3 : P j.val < P (j.val + 1) ∧ P j.val % 2 = j.val % 2 := by
    obtain ⟨⟨z, -⟩, ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩⟩ := hA
    clear hP e1 e2 h0 h1 hc hj
    fin_cases j
    · exact ⟨a0, by simp [z]⟩
    · exact ⟨a1, b1⟩
    · exact ⟨a2, b2⟩
    · exact ⟨a3, b3⟩
    · exact ⟨a4, b4⟩
    · exact ⟨a5, b5⟩
    · exact ⟨a6, b6⟩
    · exact ⟨a7, b7⟩
    · exact ⟨a8, b8⟩
  have := gap_pos (g 0) (g j) (g (j + 1)) x (P (j.val + 1)) (by rw [← e1]; exact e3.1) e2 h0 h1
  rw [e1] at e3 ⊢
  omega

section Copy

variable (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n)

theorem ancA_eq : ancA f = fun k ↦ if h : k < 9 then off (f 0) (f ⟨k, h⟩) else n := rfl

theorem ancB_eq : ancB π f = fun k ↦ if h : k < 9 then
    off ((fun i ↦ π (f (rowB9b i))) 0) ((fun i ↦ π (f (rowB9b i))) ⟨k, h⟩) else n := rfl

variable {π f}

theorem anchA (hn : n % 2 = 1) (hr : Reads π f rowB9b) (hs : IsSupport π (Finset.univ.image f)) :
    Anch n (ancA f) := anch_of_list hn f hr.1 hs.2.1

theorem anchB (hn : n % 2 = 1) (hr : Reads π f rowB9b) (hs : IsSupport π (Finset.univ.image f)) :
    Anch n (ancB π f) := by
  refine anch_of_list hn (fun i ↦ π (f (rowB9b i))) hr.2 ?_
  have : (Finset.univ.image f).image π = Finset.univ.image fun i ↦ π (f (rowB9b i)) := by
    have hq : Function.Surjective rowB9b := by decide
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := hq a
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨_, rfl⟩
  rw [← this]
  exact hs.2.2

theorem fif_of (hn : n % 2 = 1) (hr : Reads π f rowB9b)
    (hs : IsSupport π (Finset.univ.image f)) (h15 : AllFifteen π f) (x : Fin n)
    (hx : x ∉ Set.range f) : Fif (ancA f) (ancB π f) (pu f x) (pv π f x) := by
  obtain ⟨t, ht, ⟨j, a0, a1, a2⟩, ⟨k, b0, b1, b2⟩⟩ := h15 x hx
  have ha := code_pos f (ancA_eq f) (anchA hn hr hs) x j t.1 a0 a1 a2
  have hb := code_pos (fun i ↦ π (f (rowB9b i))) (ancB_eq π f) (anchB hn hr hs) (π x) k t.2
    b0 b1 b2
  change _ < pu f x ∧ pu f x < _ ∧ pu f x % 2 = _ at ha
  change _ < pv π f x ∧ pv π f x < _ ∧ pv π f x % 2 = _ at hb
  clear a0 a1 a2 b0 b1 b2 h15
  unfold Fif Ty
  simp only [fifteenTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> norm_num at ha hb <;> simp only [ha, hb, and_self, true_or, or_true]

theorem range_of_atA {x : Fin n} (h : At (ancA f) (pu f x)) : x ∈ Set.range f := by
  have key : ∀ k : Fin 9, pu f x = pu f (f k) → x ∈ Set.range f :=
    fun k e ↦ ⟨k, (off_inj _ e).symm⟩
  rcases h with h | h | h | h | h | h | h | h | h
  exacts [key 0 h, key 1 h, key 2 h, key 3 h, key 4 h, key 5 h, key 6 h, key 7 h, key 8 h]

theorem atA_of_range {x : Fin n} (h : x ∈ Set.range f) : At (ancA f) (pu f x) := by
  obtain ⟨k, rfl⟩ := h
  unfold At
  fin_cases k
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]

theorem atB_of_range {x : Fin n} (h : x ∈ Set.range f) : At (ancB π f) (pv π f x) := by
  obtain ⟨k, rfl⟩ := h
  have hq : Function.Surjective rowB9b := by decide
  obtain ⟨k, rfl⟩ := hq k
  unfold At
  fin_cases k
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]

/-- The sign rule for eleven labels whose order on `B` has an even number of inversions. -/
theorem no_eleven (hn : n % 2 = 1) (hsign : SignRule π) (g : Fin 11 → Fin n)
    (σ : Fin 11 → Fin 11) (hσ : Function.Surjective σ)
    (hev : ((Finset.univ : Finset (Fin 11 × Fin 11)).filter
      fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card % 2 = 0)
    (hA : ∀ i : Fin 10, pu f (g i.castSucc) < pu f (g i.succ))
    (hB : ∀ i : Fin 10, pv π f (g (σ i.castSucc)) < pv π f (g (σ i.succ)))
    (pA : ∀ i, pu f (g i) % 2 = i.val % 2) (pB : ∀ i, pv π f (g (σ i)) % 2 = i.val % 2) :
    False := by
  have := sign_list hn hsign (by norm_num) g (f 0) (π (f 0)) σ hσ
    (Fin.strictMono_iff_lt_succ.2 hA) (Fin.strictMono_iff_lt_succ.2 hB) pA pB
  rw [hev] at this
  norm_num at this

theorem noP (hn : n % 2 = 1) (hsign : SignRule π) (a : Anch n (ancA f)) (b : Anch n (ancB π f)) :
    NoPair (ancA f) (ancB π f) (pu f) (pv π f) 3 4 6 7 0 1 := by
  intro x x' h h' hu hv
  unfold Ty at h h'
  unfold Anch at a b
  refine no_eleven (f := f) hn hsign ![f 0, f 1, f 2, f 3, x, x', f 4, f 5, f 6, f 7, f 8]
    ![0, 8, 1, 10, 3, 9, 7, 4, 5, 2, 6] (by decide) (by decide +kernel) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [a.2.1.1, a.2.1.2.1, a.2.1.2.2.1, h.1, hu, h'.2.1, a.2.1.2.2.2.2.1,
      a.2.1.2.2.2.2.2.1, a.2.1.2.2.2.2.2.2.1, a.2.1.2.2.2.2.2.2.2.1]
  · intro i; fin_cases i
    exacts [b.2.1.1, b.2.1.2.1, b.2.1.2.2.1, b.2.1.2.2.2.1, b.2.1.2.2.2.2.1,
      b.2.1.2.2.2.2.2.1, h.2.2.2.1, hv, h'.2.2.2.2.1, b.2.1.2.2.2.2.2.2.2.1]
  · obtain ⟨⟨a0, -⟩, -, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := a
    have a0' : ancA f 0 % 2 = 0 := by omega
    have x0 := h.2.2.1
    have x1 := h'.2.2.1
    intro i; fin_cases i
    exacts [a0', a1, a2, a3, x0, x1, a4, a5, a6, a7, a8]
  · obtain ⟨⟨b0, -⟩, -, b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := b
    have b0' : ancB π f 0 % 2 = 0 := by omega
    have x0 := h.2.2.2.2.2
    have x1 := h'.2.2.2.2.2
    intro i; fin_cases i
    exacts [b0', b1, b2, b3, b4, b5, b6, x0, x1, b7, b8]

theorem noQ (hn : n % 2 = 1) (hsign : SignRule π) (a : Anch n (ancA f)) (b : Anch n (ancB π f)) :
    NoPair (ancA f) (ancB π f) (pu f) (pv π f) 6 7 5 6 1 0 := by
  intro x x' h h' hu hv
  unfold Ty at h h'
  unfold Anch at a b
  refine no_eleven (f := f) hn hsign ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, x, x', f 7, f 8]
    ![0, 6, 1, 10, 3, 9, 7, 8, 5, 2, 4] (by decide) (by decide +kernel) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [a.2.1.1, a.2.1.2.1, a.2.1.2.2.1, a.2.1.2.2.2.1, a.2.1.2.2.2.2.1,
      a.2.1.2.2.2.2.2.1, h.1, hu, h'.2.1, a.2.1.2.2.2.2.2.2.2.1]
  · intro i; fin_cases i
    exacts [b.2.1.1, b.2.1.2.1, b.2.1.2.2.1, b.2.1.2.2.2.1, b.2.1.2.2.2.2.1,
      h.2.2.2.1, hv, h'.2.2.2.2.1, b.2.1.2.2.2.2.2.2.1, b.2.1.2.2.2.2.2.2.2.1]
  · obtain ⟨⟨a0, -⟩, -, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := a
    have a0' : ancA f 0 % 2 = 0 := by omega
    have x0 := h.2.2.1
    have x1 := h'.2.2.1
    intro i; fin_cases i
    exacts [a0', a1, a2, a3, a4, a5, a6, x0, x1, a7, a8]
  · obtain ⟨⟨b0, -⟩, -, b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := b
    have b0' : ancB π f 0 % 2 = 0 := by omega
    have x0 := h.2.2.2.2.2
    have x1 := h'.2.2.2.2.2
    intro i; fin_cases i
    exacts [b0', b1, b2, b3, b4, b5, x0, x1, b6, b7, b8]

theorem noR (hn : n % 2 = 1) (hsign : SignRule π) (a : Anch n (ancA f)) (b : Anch n (ancB π f)) :
    NoPair (ancA f) (ancB π f) (pu f) (pv π f) 7 8 4 5 0 1 := by
  intro x x' h h' hu hv
  unfold Ty at h h'
  unfold Anch at a b
  refine no_eleven (f := f) hn hsign ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, x, x', f 8]
    ![0, 6, 1, 10, 3, 8, 9, 7, 5, 2, 4] (by decide) (by decide +kernel) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [a.2.1.1, a.2.1.2.1, a.2.1.2.2.1, a.2.1.2.2.2.1, a.2.1.2.2.2.2.1,
      a.2.1.2.2.2.2.2.1, a.2.1.2.2.2.2.2.2.1, h.1, hu, h'.2.1]
  · intro i; fin_cases i
    exacts [b.2.1.1, b.2.1.2.1, b.2.1.2.2.1, b.2.1.2.2.2.1, h.2.2.2.1, hv, h'.2.2.2.2.1,
      b.2.1.2.2.2.2.2.1, b.2.1.2.2.2.2.2.2.1, b.2.1.2.2.2.2.2.2.2.1]
  · obtain ⟨⟨a0, -⟩, -, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := a
    have a0' : ancA f 0 % 2 = 0 := by omega
    have x0 := h.2.2.1
    have x1 := h'.2.2.1
    intro i; fin_cases i
    exacts [a0', a1, a2, a3, a4, a5, a6, a7, x0, x1, a8]
  · obtain ⟨⟨b0, -⟩, -, b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := b
    have b0' : ancB π f 0 % 2 = 0 := by omega
    have x0 := h.2.2.2.2.2
    have x1 := h'.2.2.2.2.2
    intro i; fin_cases i
    exacts [b0', b1, b2, b3, b4, x0, x1, b5, b6, b7, b8]

theorem noS (hn : n % 2 = 1) (hsign : SignRule π) (a : Anch n (ancA f)) (b : Anch n (ancB π f)) :
    NoPair (ancA f) (ancB π f) (pu f) (pv π f) 8 9 1 2 1 0 := by
  intro x x' h h' hu hv
  unfold Ty at h h'
  unfold Anch at a b
  refine no_eleven (f := f) hn hsign ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, x, x']
    ![0, 6, 9, 10, 1, 8, 3, 7, 5, 2, 4] (by decide) (by decide +kernel) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [a.2.1.1, a.2.1.2.1, a.2.1.2.2.1, a.2.1.2.2.2.1, a.2.1.2.2.2.2.1,
      a.2.1.2.2.2.2.2.1, a.2.1.2.2.2.2.2.2.1, a.2.1.2.2.2.2.2.2.2.1, h.1, hu]
  · intro i; fin_cases i
    exacts [b.2.1.1, h.2.2.2.1, hv, h'.2.2.2.2.1, b.2.1.2.2.1, b.2.1.2.2.2.1,
      b.2.1.2.2.2.2.1, b.2.1.2.2.2.2.2.1, b.2.1.2.2.2.2.2.2.1, b.2.1.2.2.2.2.2.2.2.1]
  · obtain ⟨⟨a0, -⟩, -, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := a
    have a0' : ancA f 0 % 2 = 0 := by omega
    have x0 := h.2.2.1
    have x1 := h'.2.2.1
    intro i; fin_cases i
    exacts [a0', a1, a2, a3, a4, a5, a6, a7, a8, x0, x1]
  · obtain ⟨⟨b0, -⟩, -, b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := b
    have b0' : ancB π f 0 % 2 = 0 := by omega
    have x0 := h.2.2.2.2.2
    have x1 := h'.2.2.2.2.2
    intro i; fin_cases i
    exacts [b0', b1, x0, x1, b2, b3, b4, b5, b6, b7, b8]

/-- The seven labels `0, 5, v, 7, 8, u, x` with `v`, `u`, `x` of the types `f`, `z`, `y`: the
second order `0, 8, x, 7, 5, u, v` has ten inversions. -/
theorem noFZY (hn : n % 2 = 1) (hsign : SignRule π) (a : Anch n (ancA f))
    (b : Anch n (ancB π f)) (x₁ x₂ x₃ : Fin n)
    (h₁ : Ty (ancA f) (ancB π f) 6 7 0 6 7 0 (pu f x₁) (pv π f x₁))
    (h₂ : Ty (ancA f) (ancB π f) 8 9 1 6 7 1 (pu f x₂) (pv π f x₂))
    (h₃ : Ty (ancA f) (ancB π f) 8 9 0 4 5 0 (pu f x₃) (pv π f x₃))
    (hv : pv π f x₂ < pv π f x₁) (hu : pu f x₂ < pu f x₃) : False := by
  unfold Ty at h₁ h₂ h₃
  unfold Anch at a b
  have hA : ancA f 0 < ancA f 5 ∧ ancA f 5 < pu f x₁ ∧ pu f x₁ < ancA f 7 ∧
      ancA f 7 < ancA f 8 ∧ ancA f 8 < pu f x₂ ∧ ancA f 0 % 2 = 0 := by omega
  have hB : ancB π f 0 < ancB π f 3 ∧ ancB π f 3 < pv π f x₃ ∧ pv π f x₃ < ancB π f 5 ∧
      ancB π f 5 < ancB π f 6 ∧ ancB π f 6 < pv π f x₂ ∧ ancB π f 0 % 2 = 0 := by omega
  have := sign_list hn hsign (m := 7) (by norm_num) ![f 0, f 5, x₁, f 7, f 8, x₂, x₃] (f 0)
    (π (f 0)) ![0, 4, 6, 3, 1, 5, 2] (by decide)
    (Fin.strictMono_iff_lt_succ.2 (by
      intro i; fin_cases i
      exacts [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hu]))
    (Fin.strictMono_iff_lt_succ.2 (by
      intro i; fin_cases i
      exacts [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hv]))
    (by
      obtain ⟨-, -, -, -, -, -, a5, -, a7, a8, -⟩ := a
      have x1 := h₁.2.2.1
      have x2 := h₂.2.2.1
      have x3 := h₃.2.2.1
      intro i; fin_cases i
      exacts [hA.2.2.2.2.2, a5, x1, a7, a8, x2, x3])
    (by
      obtain ⟨-, -, -, -, b3, -, b5, b6, -⟩ := b
      have x1 := h₁.2.2.2.2.2
      have x2 := h₂.2.2.2.2.2
      have x3 := h₃.2.2.2.2.2
      intro i; fin_cases i
      exacts [hB.2.2.2.2.2, b3, x3, b5, b6, x2, x1])
  revert this
  decide +kernel

end Copy

/-- **Lemma 8.1.** If every outside label has one of the fifteen types, there are no outside
labels. -/
theorem fifteenStatement : FifteenStatement := by
  intro n π hn hsign f hr hs h15 x
  have a := anchA hn hr hs
  have b := anchB hn hr hs
  refine range_of_atA (all_anchors (A := ancA f) (B := ancB π f) (u := pu f) (v := pv π f) ?_ x)
  exact
    { hA := a
      hB := b
      uinj := fun x y h ↦ off_inj _ h
      vinj := fun x y h ↦ π.injective (off_inj _ h)
      usurj := fun k hk ↦ exists_off _ hk
      vsurj := fun k hk ↦ by
        obtain ⟨y, hy⟩ := exists_off (π (f 0)) hk
        exact ⟨π.symm y, by unfold pv; rw [Equiv.apply_symm_apply]; exact hy⟩
      tyA := fun x hx ↦ fif_of hn hr hs h15 x fun h ↦ hx (atA_of_range h)
      tyB := fun x hx ↦ fif_of hn hr hs h15 x fun h ↦ hx (atB_of_range h)
      noP := noP hn hsign a b
      noQ := noQ hn hsign a b
      noR := noR hn hsign a b
      noS := noS hn hsign a b
      noFZY := noFZY hn hsign a b }

end Fifteen
end PfaffianPermutation
end GraphPuzzles
