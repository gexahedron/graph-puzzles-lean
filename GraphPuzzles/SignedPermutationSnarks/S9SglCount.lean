module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Equal consecutive entries along a path, and the weight inside a vertex set

Helpers for the step *There is a component with more than one vertex* of the proof of Lemma 9.11
of *Graph Puzzles V.8*: the count `δ` of equal consecutive entries of the extended sequence
(68), its parity (69), and the bound of the sum of these counts by `a(S) + w(S)`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Sgl

variable {ι : Type}

/-! ## `eqCount` -/

theorem eqCount_concat (R : ι → Bool) (a b : ι) : ∀ l : List ι, l.getLast? = some b →
    eqCount R (l ++ [a]) = eqCount R l + if R b = R a then 1 else 0
  | [], h => by simp at h
  | [c], h => by
    obtain rfl : c = b := by simpa using h
    simp [eqCount]
  | c :: d :: l, h => by
    have ih := eqCount_concat R a b (d :: l) (by simpa using h)
    simp only [List.cons_append, eqCount] at ih ⊢
    omega

theorem eqCount_map {κ : Type} (f : κ → ι) (R : ι → Bool) : ∀ l : List κ,
    eqCount R (l.map f) = eqCount (fun i ↦ R (f i)) l
  | [] => rfl
  | [_] => rfl
  | c :: d :: l => by
    have ih := eqCount_map f R (d :: l)
    simp only [List.map_cons, eqCount] at ih ⊢
    omega

theorem eqCount_not (R : ι → Bool) : ∀ l : List ι,
    eqCount (fun i ↦ !R i) l = eqCount R l
  | [] => rfl
  | [_] => rfl
  | c :: d :: l => by
    have ih := eqCount_not R (d :: l)
    simp only [eqCount, Bool.not_inj_iff] at ih ⊢
    rw [ih]

/-- The extended sequence of a path with the first and the last label `i`, `i'`. -/
theorem eqCount_ext (s : ι → Bool) (c c' : Bool) {i i' : ι} {l : List ι}
    (hi : l.head? = some i) (hi' : l.getLast? = some i') :
    eqCount id (c :: (l.map s ++ [c'])) =
      (if c = s i then 1 else 0) + eqCount s l + if s i' = c' then 1 else 0 := by
  have h2 : eqCount id (l.map s ++ [c']) = eqCount s l + if s i' = c' then 1 else 0 := by
    rw [eqCount_concat id c' (s i') (l.map s) (by simp [hi']), eqCount_map]
    simp
  cases l with
  | nil => simp at hi
  | cons a l =>
    obtain rfl : a = i := by simpa using hi
    simp only [List.map_cons, List.cons_append, eqCount, id] at h2 ⊢
    omega

/-- **(69)**: the parity of the number of equal consecutive entries. -/
theorem eqCount_parity (c' : Bool) : ∀ (c : Bool) (m : List Bool),
    Even (eqCount id (c :: (m ++ [c'])) + m.length + 1 + c.toNat + c'.toNat)
  | c, [] => by revert c c'; decide
  | c, d :: m => by
    have ih := eqCount_parity c' d m
    simp only [List.cons_append, eqCount, id, List.length_cons] at ih ⊢
    rw [Nat.even_iff] at ih ⊢
    cases c <;> cases d <;> simp at ih ⊢ <;> omega

/-- A sequence without equal consecutive entries alternates. -/
theorem alt_of_eqCount (c' : Bool) : ∀ (c : Bool) (m : List Bool),
    eqCount id (c :: (m ++ [c'])) = 0 → ∀ (j : ℕ) (b : Bool), m[j]? = some b →
      b = (c ^^ decide (Even j))
  | c, [], _, j, b, hb => by simp at hb
  | c, d :: m, h, j, b, hb => by
    simp only [List.cons_append, eqCount, id] at h
    have hcd : d = !c := by
      cases c <;> cases d <;> simp at h ⊢
    cases j with
    | zero =>
      obtain rfl : d = b := by simpa using hb
      simp [hcd]
    | succ j =>
      have := alt_of_eqCount c' d m (by omega) j b (by simpa using hb)
      rw [this, hcd]
      by_cases hj : Even j <;> simp [hj, Nat.even_add_one]

/-! ## Pairs of consecutive labels -/

/-- The pairs of consecutive labels of `l` that both satisfy `s`. -/
def bothList (s : ι → Bool) (l : List ι) : List (ι × ι) :=
  (l.zip l.tail).filter fun p ↦ s p.1 && s p.2

theorem mem_zip_tail {l : List ι} {p : ι × ι} (h : p ∈ l.zip l.tail) :
    TestGraph.Consec l p.1 p.2 := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_zip_eq_some, List.getElem?_tail] at hj
  exact ⟨j, hj⟩

theorem consec_mem {l : List ι} {i i' : ι} (h : TestGraph.Consec l i i') : i ∈ l ∧ i' ∈ l := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

theorem nodup_zip_tail {l : List ι} (h : l.Nodup) : (l.zip l.tail).Nodup := by
  refine List.nodup_iff_getElem?_ne_getElem?.mpr fun a b hab hb he ↦ ?_
  obtain ⟨p, hp⟩ : ∃ p, (l.zip l.tail)[b]? = some p := ⟨_, List.getElem?_eq_getElem hb⟩
  have h1 := (List.getElem?_zip_eq_some.mp hp).1
  have h2 := (List.getElem?_zip_eq_some.mp (he.trans hp)).1
  exact List.nodup_iff_getElem?_ne_getElem?.mp h a b hab
    (List.getElem?_eq_some_iff.mp h1).1 (h2.trans h1.symm)

/-- If no two consecutive labels both violate `s`, the equal consecutive entries are the pairs
with `s` at both places. -/
theorem eqCount_eq_both (s : ι → Bool) : ∀ l : List ι,
    (∀ p ∈ l.zip l.tail, s p.1 = true ∨ s p.2 = true) → eqCount s l = (bothList s l).length
  | [], _ => rfl
  | [_], _ => rfl
  | c :: d :: l, h => by
    have h' : ∀ p ∈ (c, d) :: (d :: l).zip l, s p.1 = true ∨ s p.2 = true := h
    have ih := eqCount_eq_both s (d :: l) fun p hp ↦ h' p (List.mem_cons_of_mem _ hp)
    have h0 := h' (c, d) List.mem_cons_self
    have hb : bothList s (c :: d :: l) =
        ((c, d) :: (d :: l).zip l).filter fun p ↦ s p.1 && s p.2 := rfl
    have hb' : bothList s (d :: l) = ((d :: l).zip l).filter fun p ↦ s p.1 && s p.2 := rfl
    rw [hb, List.filter_cons]
    rw [hb'] at ih
    simp only [eqCount, ih]
    cases hc : s c <;> cases hd : s d <;> simp [hc, hd] at h0 ⊢
    omega

/-! ## The weight inside `S` -/

variable [DecidableEq ι] (Θ : TestGraph ι) (S : Finset (TV ι))

theorem arcW_le_wIn {x y : TV ι} (hx : x ∈ S) (hy : y ∈ S) : Θ.arcW x y ≤ Θ.wIn S :=
  (Finset.single_le_sum (f := fun y ↦ Θ.arcW x y) (fun _ _ ↦ Nat.zero_le _) hy).trans
    (Finset.single_le_sum (f := fun x ↦ ∑ y ∈ S, Θ.arcW x y) (fun _ _ ↦ Nat.zero_le _) hx)

/-- A list of different pairs of adjacent vertices of `S` is at most as long as `w(S)`. -/
theorem length_le_wIn (L : List (TV ι × TV ι)) (hL : L.Nodup)
    (h : ∀ p ∈ L, p.1 ∈ S ∧ p.2 ∈ S ∧ 1 ≤ Θ.arcW p.1 p.2) : L.length ≤ Θ.wIn S := by
  have hw : Θ.wIn S = ∑ p ∈ S ×ˢ S, Θ.arcW p.1 p.2 :=
    (Finset.sum_product S S fun p ↦ Θ.arcW p.1 p.2).symm
  rw [hw, ← List.toFinset_card_of_nodup hL, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun p hp ↦ (h p (List.mem_toFinset.mp hp)).2.2).trans ?_
  refine Finset.sum_le_sum_of_subset fun p hp ↦ ?_
  have := h p (List.mem_toFinset.mp hp)
  exact Finset.mem_product.mpr ⟨this.1, this.2.1⟩

/-- Membership in `S` along a path. -/
def ind (mk : ι → TV ι) (i : ι) : Bool := decide (mk i ∈ S)

/-- The edges of the three paths with both ends in `S`. -/
theorem both_le_wIn (hA : Θ.A.Nodup) (hEF : (Θ.E ++ Θ.F).Nodup) :
    (bothList (ind S .u) Θ.A).length + (bothList (ind S .v) Θ.E).length +
      (bothList (ind S .v) Θ.F).length ≤ Θ.wIn S := by
  obtain ⟨hE, hF, hd⟩ := List.nodup_append.mp hEF
  have key : ∀ (mk : ι → TV ι) (l : List ι) (p : ι × ι), p ∈ bothList (ind S mk) l →
      TestGraph.Consec l p.1 p.2 ∧ mk p.1 ∈ S ∧ mk p.2 ∈ S := by
    intro mk l p hp
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    exact ⟨mem_zip_tail h1, by simpa [ind] using h2⟩
  have hinj : ∀ mk : ι → TV ι, Function.Injective mk →
      Function.Injective (fun p : ι × ι ↦ (mk p.1, mk p.2)) := by
    intro mk hmk p q h
    exact Prod.ext (hmk (Prod.mk.inj h).1) (hmk (Prod.mk.inj h).2)
  have hu : Function.Injective (TV.u : ι → TV ι) := fun _ _ h ↦ TV.u.inj h
  have hv : Function.Injective (TV.v : ι → TV ι) := fun _ _ h ↦ TV.v.inj h
  have := length_le_wIn Θ S
    ((bothList (ind S .u) Θ.A).map (fun p ↦ (TV.u p.1, TV.u p.2)) ++
      (bothList (ind S .v) Θ.E ++ bothList (ind S .v) Θ.F).map (fun p ↦ (TV.v p.1, TV.v p.2)))
    ?_ ?_
  · simpa [Nat.add_assoc] using this
  · refine List.nodup_append.mpr ⟨((nodup_zip_tail hA).filter _).map (hinj _ hu),
      List.Nodup.map (hinj _ hv) (List.nodup_append.mpr ⟨(nodup_zip_tail hE).filter _,
        (nodup_zip_tail hF).filter _, ?_⟩), ?_⟩
    · intro p hp q hq hpq
      subst hpq
      exact hd _ (consec_mem (key .v _ _ hp).1).1 _ (consec_mem (key .v _ _ hq).1).1 rfl
    · intro p hp q hq hpq
      obtain ⟨p', -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
      simp at hpq
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨h1, h2, h3⟩ := key .u _ _ hq
      exact ⟨h2, h3, by simp [TestGraph.arcW, h1]⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨h1, h2, h3⟩ := key .v _ _ hq
        exact ⟨h2, h3, by simp [TestGraph.arcW, h1]⟩
      · obtain ⟨h1, h2, h3⟩ := key .v _ _ hq
        exact ⟨h2, h3, by simp [TestGraph.arcW, h1]⟩

/-- The number of `0`-ends of one path carried by `S`. -/
def zer (mk : ι → TV ι) (l : List ι) (g g' : Bool) : ℕ :=
  ((endPair mk l g g').filter fun x ↦ !x.2 && decide (x.1 ∈ S)).length

theorem zerosIn_eq : Θ.zerosIn S = (if Θ.hasZ then 0 else zer S .u Θ.A Θ.a Θ.a') +
    zer S .v Θ.E Θ.e Θ.e' + zer S .v Θ.F Θ.f Θ.f' := by
  unfold TestGraph.zerosIn TestGraph.ends zer
  cases Θ.hasZ <;> simp [Nat.add_assoc]

/-- The number `δ` of one path: the `0`-ends carried by `S` and the edges inside `S`. -/
theorem delta_eq (mk : ι → TV ι) {l : List ι} (hl : l ≠ []) (g g' : Bool)
    (hno : ∀ i i', TestGraph.Consec l i i' → mk i ∈ S ∨ mk i' ∈ S)
    (hg : g = true → ∀ i, l.head? = some i → mk i ∈ S)
    (hg' : g' = true → ∀ i, l.getLast? = some i → mk i ∈ S) :
    eqCount id ((!g) :: (l.map (ind S mk) ++ [!g'])) =
      zer S mk l g g' + (bothList (ind S mk) l).length := by
  obtain ⟨i, hi⟩ : ∃ i, l.head? = some i := ⟨_, List.head?_eq_some_head hl⟩
  obtain ⟨i', hi'⟩ : ∃ i, l.getLast? = some i := ⟨_, List.getLast?_eq_some_getLast hl⟩
  rw [eqCount_ext _ _ _ hi hi', eqCount_eq_both _ _ fun p hp ↦ by
    simpa [ind] using hno _ _ (mem_zip_tail hp)]
  have h1 := fun h ↦ hg h i hi
  have h2 := fun h ↦ hg' h i' hi'
  have hz : zer S mk l g g' = (if (!g) = ind S mk i then 1 else 0) +
      if ind S mk i' = (!g') then 1 else 0 := by
    simp only [zer, endPair, hi, hi', ind]
    by_cases ha : mk i ∈ S <;> by_cases hb : mk i' ∈ S <;> cases g <;> cases g' <;>
      simp_all
  omega

end S9Sgl
end SignedPermutationSnarks
end GraphPuzzles
