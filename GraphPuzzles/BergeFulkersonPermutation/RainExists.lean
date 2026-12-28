module

public import GraphPuzzles.BergeFulkersonPermutation.RainWord

@[expose] public section

/-!
# Rainbow words on four groups: existence of a word

For a pairing without pairs inside a group the multiplicities between opposite pairs of groups
are equal (`mult_opp`), so that the colours of the pairs at `A` can be assigned to the pairs of
the opposite bundles (`exists_word`).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Rain

/-- The number of pairs between two groups. -/
def mult (J : Equiv.Perm (Fin 4 × Fin 4)) (g h : Fin 4) : ℕ :=
  (Finset.univ.filter fun i ↦ (J (g, i)).1 = h).card

/-- The third group different from `A`, `g`, `h`. -/
def opp (g h : Fin 4) : Fin 4 := 2 - g - h

variable {J : Equiv.Perm (Fin 4 × Fin 4)}

theorem mult_le (hJ : ∀ x, J (J x) = x) (g h : Fin 4) : mult J g h ≤ mult J h g := by
  have back : ∀ i, (J (g, i)).1 = h → J (h, (J (g, i)).2) = (g, i) := fun i hi ↦ by
    have : (h, (J (g, i)).2) = J (g, i) := Prod.ext hi.symm rfl
    rw [this, hJ]
  refine Finset.card_le_card_of_injOn (fun i ↦ (J (g, i)).2) (fun i hi ↦ ?_)
    fun i hi j hj hij ↦ ?_
  · have hi : (J (g, i)).1 = h := by simpa using hi
    simp [back i hi]
  · have hi : (J (g, i)).1 = h := by simpa using hi
    have hj : (J (g, j)).1 = h := by simpa using hj
    have hij : (J (g, i)).2 = (J (g, j)).2 := hij
    have h1 := back i hi
    rw [hij, back j hj] at h1
    exact (congrArg Prod.snd h1).symm

theorem mult_sum (J : Equiv.Perm (Fin 4 × Fin 4)) (g : Fin 4) :
    mult J g 0 + mult J g 1 + mult J g 2 + mult J g 3 = 4 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 4)))
    (t := Finset.univ) (f := fun i ↦ (J (g, i)).1) fun _ _ ↦ by simp
  rw [Fin.sum_univ_four] at h
  simpa [mult] using h.symm

theorem mult_opp (hJ : ∀ x, J (J x) = x) (hl : ∀ x, (J x).1 ≠ x.1) (g g' : Fin 4)
    (hg : g ≠ 0) (hgg : g < g') : mult J g g' = mult J 0 (opp g g') := by
  have sy : ∀ a b, mult J a b = mult J b a := fun a b ↦
    le_antisymm (mult_le hJ a b) (mult_le hJ b a)
  have di : ∀ a, mult J a a = 0 := fun a ↦ by simp [mult, hl (a, _)]
  have s0 := mult_sum J 0
  have s1 := mult_sum J 1
  have s2 := mult_sum J 2
  have s3 := mult_sum J 3
  rw [di 0] at s0
  rw [di 1, sy 1 0] at s1
  rw [di 2, sy 2 0, sy 2 1] at s2
  rw [di 3, sy 3 0, sy 3 1, sy 3 2] at s3
  have o1 : opp 1 2 = 3 := by decide
  have o2 : opp 1 3 = 2 := by decide
  have o3 : opp 2 3 = 1 := by decide
  fin_cases g <;> fin_cases g' <;> first
    | exact absurd rfl hg
    | exact absurd hgg (by decide)
    | (change mult J 1 2 = mult J 0 (opp 1 2); rw [o1]; omega)
    | (change mult J 1 3 = mult J 0 (opp 1 3); rw [o2]; omega)
    | (change mult J 2 3 = mult J 0 (opp 2 3); rw [o3]; omega)

theorem exists_bundle (hJ : ∀ x, J (J x) = x) (hl : ∀ x, (J x).1 ≠ x.1) (g g' : Fin 4) :
    ∃ e : Fin 4 → Fin 4, g ≠ 0 → g < g' →
      (∀ i, (J (g, i)).1 = g' → typ J (e i) = opp g g') ∧
      ∀ i j, (J (g, i)).1 = g' → (J (g, j)).1 = g' → e i = e j → i = j := by
  by_cases h : g ≠ 0 ∧ g < g'
  · have hc := mult_opp hJ hl g g' h.1 h.2
    let e := Finset.equivOfCardEq hc
    have mem : ∀ {i}, (J (g, i)).1 = g' →
        i ∈ Finset.univ.filter fun i ↦ (J (g, i)).1 = g' := fun hi ↦ by simpa using hi
    refine ⟨fun i ↦ if hi : (J (g, i)).1 = g' then (e ⟨i, mem hi⟩).1 else 0,
      fun _ _ ↦ ⟨fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩⟩
    · have := (e ⟨i, mem hi⟩).2
      simp only [hi, ↓reduceDIte]
      exact (Finset.mem_filter.1 this).2
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact congrArg Subtype.val (e.injective (Subtype.ext hij))
  · exact ⟨id, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩

theorem opp_facts : ∀ g a b : Fin 4, g ≠ 0 → a ≠ g → b ≠ g →
    (if a = 0 then g else opp g a) = (if b = 0 then g else opp g b) → a = b := by decide

theorem opp_comm : ∀ g h : Fin 4, opp g h = opp h g := by decide

/-- A pairing without pairs inside a group has a rainbow word. -/
theorem exists_word (hJ : ∀ x, J (J x) = x) (hl : ∀ x, (J x).1 ≠ x.1) :
    ∃ t : GWord 4, IsWord J t := by
  choose e he using exists_bundle hJ hl
  let t : GWord 4 := fun y ↦ if y.1 = 0 then y.2 else if (J y).1 = 0 then (J y).2 else
    if y.1 < (J y).1 then e y.1 (J y).1 y.2 else e (J y).1 y.1 (J y).2
  have t0 : ∀ y, y.1 = 0 → t y = y.2 := fun y h ↦ by simp only [t, h, ↓reduceIte]
  have t1 : ∀ y, y.1 ≠ 0 → (J y).1 = 0 → t y = (J y).2 := fun y h h' ↦ by
    simp only [t, h, h', ↓reduceIte]
  have t2 : ∀ y, y.1 ≠ 0 → (J y).1 ≠ 0 → y.1 < (J y).1 → t y = e y.1 (J y).1 y.2 :=
    fun y h h' h'' ↦ by simp only [t, h, h', h'', ↓reduceIte]
  have t3 : ∀ y, y.1 ≠ 0 → (J y).1 ≠ 0 → ¬y.1 < (J y).1 → t y = e (J y).1 y.1 (J y).2 :=
    fun y h h' h'' ↦ by simp only [t, h, h', h'', ↓reduceIte]
  have lt' : ∀ y, ¬y.1 < (J y).1 → (J y).1 < y.1 := fun y h ↦
    lt_of_le_of_ne (not_lt.1 h) (hl y)
  have ty : ∀ y, y.1 ≠ 0 → typ J (t y) = if (J y).1 = 0 then y.1 else opp y.1 (J y).1 := by
    intro y hy
    by_cases h : (J y).1 = 0
    · have h5 : (0, (J y).2) = J y := Prod.ext h.symm rfl
      simp only [t1 y hy h, h, ↓reduceIte, typ, h5, hJ]
    simp only [h, ↓reduceIte]
    by_cases h' : y.1 < (J y).1
    · rw [t2 y hy h h']
      exact (he _ _ hy h').1 _ rfl
    · rw [t3 y hy h h', opp_comm]
      exact (he _ _ h (lt' y h')).1 _ (by rw [Prod.mk.eta, hJ])
  refine ⟨t, fun i ↦ t0 _ rfl, fun g i j hij ↦ ?_, fun x ↦ ?_⟩
  · by_cases hg : g = 0
    · subst hg
      rwa [t0 _ rfl, t0 _ rfl] at hij
    have h1 : (J (g, i)).1 = (J (g, j)).1 := by
      refine opp_facts g _ _ hg (hl _) (hl _) ?_
      have := congrArg (typ J) hij
      rwa [ty _ hg, ty _ hg] at this
    have fin : (J (g, i)).2 = (J (g, j)).2 → i = j := fun h2 ↦
      congrArg Prod.snd (J.injective (Prod.ext h1 h2))
    by_cases h : (J (g, i)).1 = 0
    · rw [t1 _ hg h, t1 _ hg (h1 ▸ h)] at hij
      exact fin hij
    have h2 : (J (g, j)).1 ≠ 0 := h1 ▸ h
    by_cases h' : g < (J (g, i)).1
    · rw [t2 _ hg h h', t2 _ hg h2 (h1 ▸ h')] at hij
      dsimp only at hij
      rw [← h1] at hij
      exact (he _ _ hg h').2 i j rfl h1.symm hij
    · rw [t3 _ hg h h', t3 _ hg h2 (h1 ▸ h')] at hij
      dsimp only at hij
      rw [← h1] at hij
      refine fin ((he _ _ h (lt' (g, i) h')).2 _ _ ?_ ?_ hij)
      · rw [Prod.mk.eta, hJ]
      · rw [h1, Prod.mk.eta, hJ]
  · by_cases h0 : x.1 = 0
    · have h1 : (J x).1 ≠ 0 := h0 ▸ hl x
      rw [t1 (J x) h1 (by rw [hJ, h0]), t0 x h0, hJ]
    by_cases h1 : (J x).1 = 0
    · rw [t0 (J x) h1, t1 x h0 h1]
    have h2 : (J (J x)).1 ≠ 0 := by rwa [hJ]
    by_cases h' : x.1 < (J x).1
    · rw [t2 x h0 h1 h', t3 (J x) h1 h2 (by rw [hJ]; exact not_lt.2 h'.le), hJ]
    · rw [t3 x h0 h1 h', t2 (J x) h1 h2 (by rw [hJ]; exact lt' x h'), hJ]

end Rain
end BergeFulkersonPermutation
end GraphPuzzles
