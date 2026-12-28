module

public import GraphPuzzles.PfaffianPermutation.SCandList
public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# The tests (T1)–(T3): supports and the agreement graph
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SCand

open Search BergeFulkersonPermutation

variable {n : ℕ}

theorem off_add (x z : Fin n) (h : x ≠ z) : off x z + off z x = n := by
  have := x.isLt
  have := z.isLt
  have : x.val ≠ z.val := fun e ↦ h (Fin.ext e)
  rw [Fifteen.off_eq, Fifteen.off_eq]
  split_ifs <;> omega

theorem off_cut (r x z : Fin n) :
    off x z = if off r x ≤ off r z then off r z - off r x else off r z + n - off r x := by
  have := x.isLt
  have := z.isLt
  have := r.isLt
  rw [Fifteen.off_eq x z, Fifteen.off_eq r x, Fifteen.off_eq r z]
  split_ifs <;> omega

theorem agree_iff (hn : n % 2 = 1) (π : Equiv.Perm (Fin n)) (x z : Fin n) :
    Agree π x z ↔ Arrow π x z ∨ Arrow π z x := by
  by_cases h : x = z
  · subst h
    simp [Agree, Arrow, Fifteen.off_self]
  · have h1 := off_add x z h
    have h2 := off_add (π x) (π z) fun e ↦ h (π.injective e)
    unfold Agree Arrow
    constructor
    · rintro ⟨-, h3⟩
      omega
    · intro h3
      exact ⟨h, by omega⟩

/-- A list of labels in the order of a row, read from `x`, with alternating distances, is an
alternating set together with `x`. -/
theorem altRow_insert (hn : n % 2 = 1) (x : Fin n) (l : List (Fin n)) (hl : l.length % 2 = 0)
    (hx : x ∉ l) (hs : l.Pairwise fun a b ↦ off x a < off x b)
    (ha : Alt 1 (l.map fun a ↦ off x a % 2)) :
    AltRow (insert x l.toFinset) ∧ (insert x l.toFinset).card = l.length + 1 := by
  let g : Fin (x :: l).length → Fin n := fun i ↦ (x :: l)[i]
  have hs' : (x :: l).Pairwise fun a b ↦ off x a < off x b := by
    rw [List.pairwise_cons]
    refine ⟨fun a hal ↦ ?_, hs⟩
    rw [Fifteen.off_self]
    refine Nat.pos_of_ne_zero fun h0 ↦ hx ?_
    rw [Fifteen.off_inj x ((Fifteen.off_self x).trans h0.symm)]
    exact hal
  have hg : StrictMono fun i ↦ off x (g i) := fun i j hij ↦
    List.pairwise_iff_getElem.1 hs' i j i.isLt j.isLt hij
  have hp : ∀ i, off x (g i) % 2 = i.val % 2 := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => simp [g, Fifteen.off_self]
    | i + 1, hi =>
      have hi' : i < l.length := by simpa using hi
      have := alt_get _ 1 (by omega) ha i (by simpa using hi')
      simp only [List.getElem_map] at this
      simp only [g, Fin.getElem_fin, List.getElem_cons_succ]
      omega
  have him : Finset.univ.image g = insert x l.toFinset := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_toFinset]
    rw [← List.mem_cons, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, i.isLt, hi⟩
    · rintro ⟨i, h, hi⟩
      exact ⟨⟨i, h⟩, hi⟩
  rw [← him]
  refine ⟨Fifteen.altRow_of_list hn (by simp only [List.length_cons]; omega) g x hg hp, ?_⟩
  rw [Fifteen.card_list g x hg, List.length_cons]

theorem agreeCount_insert (hn : n % 2 = 1) (π : Equiv.Perm (Fin n)) (z : Fin n)
    (S : Finset (Fin n)) (hz : z ∉ S) :
    agreeCount π (insert z S) = agreeCount π S + (S.filter fun a ↦ Agree π z a).card := by
  unfold agreeCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_product,
    Finset.sum_product, Finset.sum_insert hz, Finset.sum_insert hz]
  simp only [Finset.sum_insert hz, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
  rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hne : z.val ≠ a.val := fun e ↦ hz (Fin.ext e ▸ ha)
  have hs := Basic.agree_symm π hn a z
  by_cases h : Agree π z a
  · have h' := hs.2 h
    simp only [h, h', and_true, Fin.lt_def, ↓reduceIte]
    split_ifs <;> omega
  · have h' : ¬ Agree π a z := fun e ↦ h (hs.1 e)
    simp [h, h']

theorem foldl_xor {α : Type} (h : α → Bool) : ∀ (l : List α) (b : Bool),
    l.foldl (fun e z ↦ e ^^ h z) b = (b ^^ decide (l.countP h % 2 = 1))
  | [], b => by simp
  | a :: l, b => by
    rw [List.foldl_cons, foldl_xor h l, List.countP_cons, Bool.xor_assoc]
    congr 1
    have := Nat.mod_two_eq_zero_or_one (l.countP h)
    cases h a
    · simp
    · rcases this with e | e <;> simp [Nat.add_mod, e]

/-- The points `P i`, `i < k`, and `y` describe the distinct labels `p i` and `x`, as far as the
agreement graph is concerned. -/
structure Adj (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (P : ℕ → Pt) (k : ℕ) (y : Pt) (x : Fin n) :
    Prop where
  inj : ∀ i < k, ∀ j < k, p i = p j → i = j
  ne : ∀ i < k, p i ≠ x
  pp : ∀ i < k, ∀ j < k, (adj (P i) (P j) = true ↔ Agree π (p i) (p j))
  py : ∀ i < k, (adj (P i) y = true ↔ Agree π (p i) x)
  yp : ∀ i < k, adj y (P i) = false
  yy : adj y y = false

variable {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {P : ℕ → Pt} {k : ℕ} {y : Pt} {x : Fin n}

/-- The labels of the points `P i`, `i ∈ I`, and of `y`. -/
def labs (p : ℕ → Fin n) (x : Fin n) (I : List ℕ) : Finset (Fin n) := insert x (I.map p).toFinset

theorem labs_cons (i : ℕ) (I : List ℕ) : labs p x (i :: I) = insert (p i) (labs p x I) := by
  simp only [labs, List.map_cons, List.toFinset_cons]
  rw [Finset.insert_comm]

theorem not_mem_labs (h : Adj π p P k y x) (i : ℕ) (hi : i < k) (I : List ℕ) (hI : ∀ j ∈ I, j < k)
    (hiI : i ∉ I) : p i ∉ labs p x I := by
  simp only [labs, Finset.mem_insert, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
  exact ⟨h.ne i hi, fun j hj e ↦ hiI (h.inj j (hI j hj) i hi e ▸ hj)⟩

theorem countP_adj (h : Adj π p P k y x) (i : ℕ) (hi : i < k) : ∀ I : List ℕ, (∀ j ∈ I, j < k) →
    I.Nodup → (I.map P ++ [y]).countP (adj (P i))
      = ((labs p x I).filter fun a ↦ Agree π (p i) a).card
  | [], _, _ => by
    have := h.py i hi
    by_cases e : Agree π (p i) x
    · simp [labs, Finset.filter_singleton, e, this.2 e]
    · have e' : adj (P i) y = false := by rwa [← Bool.not_eq_true, this]
      simp [labs, Finset.filter_singleton, e, e']
  | j :: I, hI, hd => by
    rw [List.nodup_cons] at hd
    have hI' : ∀ j ∈ I, j < k := fun a ha ↦ hI a (by simp [ha])
    have hj := hI j (by simp)
    have ih := countP_adj h i hi I hI' hd.2
    have hnm := not_mem_labs h j hj I hI' hd.1
    have := h.pp i hi j hj
    rw [labs_cons, List.map_cons, List.cons_append, List.countP_cons, ih, Finset.filter_insert]
    by_cases e : Agree π (p i) (p j)
    · simp only [e, this.2 e, ↓reduceIte]
      rw [Finset.card_insert_of_notMem fun hm ↦ hnm (Finset.mem_filter.1 hm).1]
    · have e' : adj (P i) (P j) = false := by rwa [← Bool.not_eq_true, this]
      simp [e, e']

theorem oddEdges_spec (hn : n % 2 = 1) (h : Adj π p P k y x) : ∀ I : List ℕ, (∀ j ∈ I, j < k) →
    I.Nodup → (oddEdges (I.map P ++ [y]) = true ↔ agreeCount π (labs p x I) % 2 = 1)
  | [], _, _ => by
    simp [oddEdges, labs, agreeCount, Finset.filter_singleton]
  | i :: I, hI, hd => by
    rw [List.nodup_cons] at hd
    have hI' : ∀ j ∈ I, j < k := fun a ha ↦ hI a (by simp [ha])
    have hi := hI i (by simp)
    have ih := oddEdges_spec hn h I hI' hd.2
    rw [labs_cons, agreeCount_insert hn π _ _ (not_mem_labs h i hi I hI' hd.1), List.map_cons,
      List.cons_append, oddEdges, foldl_xor, countP_adj h i hi I hI' hd.2]
    generalize ((labs p x I).filter fun a ↦ Agree π (p i) a).card = c
    have := Nat.mod_two_eq_zero_or_one c
    cases ho : oddEdges (I.map P ++ [y])
    · have : ¬ agreeCount π (labs p x I) % 2 = 1 := by rw [← ih, ho]; simp
      simp only [Bool.false_xor, decide_eq_true_eq]
      omega
    · have := ih.1 ho
      simp only [Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
      omega

/-- Two adjacent points of the list describe adjacent labels of the set. -/
theorem adj_mem (h : Adj π p P k y x) (I : List ℕ) (hI : ∀ j ∈ I, j < k) :
    ∃ lb : Pt → Fin n, (∀ u ∈ I.map P ++ [y], lb u ∈ labs p x I) ∧
      (∀ u ∈ I.map P ++ [y], ∀ w ∈ I.map P ++ [y], adj u w = true → Agree π (lb u) (lb w)) := by
  classical
  have key : ∀ u ∈ I.map P ++ [y], ∃ a ∈ labs p x I, (∃ i ∈ I, P i = u ∧ a = p i) ∨
      (u = y ∧ a = x) := by
    intro u hu
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu
    rcases hu with ⟨i, hi, rfl⟩ | rfl
    · refine ⟨p i, ?_, Or.inl ⟨i, hi, rfl, rfl⟩⟩
      simp only [labs, Finset.mem_insert, List.mem_toFinset, List.mem_map]
      exact Or.inr ⟨i, hi, rfl⟩
    · exact ⟨x, by simp [labs], Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨fun u ↦ if hu : u ∈ I.map P ++ [y] then (key u hu).choose else x, ?_, ?_⟩
  · intro u hu
    simp only [hu, ↓reduceDIte]
    exact (key u hu).choose_spec.1
  · intro u hu w hw e
    simp only [hu, hw, ↓reduceDIte]
    rcases (key u hu).choose_spec.2 with ⟨i, hi, e1, e2⟩ | ⟨e1, -⟩
    · rw [e2]
      rcases (key w hw).choose_spec.2 with ⟨j, hj, f1, f2⟩ | ⟨f1, f2⟩
      · rw [f2]
        rw [← e1, ← f1] at e
        exact (h.pp i (hI i hi) j (hI j hj)).1 e
      · rw [f2]
        rw [← e1, f1] at e
        exact (h.py i (hI i hi)).1 e
    · rw [e1] at e
      rcases (key w hw).choose_spec.2 with ⟨j, hj, f1, -⟩ | ⟨f1, -⟩
      · rw [← f1, h.yp j (hI j hj)] at e
        exact absurd e (by simp)
      · rw [f1, h.yy] at e
        exact absurd e (by simp)

theorem hasTri_imp : ∀ L : List Pt, hasTri L = true → ∃ u ∈ L, ∃ v ∈ L, ∃ w ∈ L,
    adj u v = true ∧ adj v w = true ∧ adj u w = true
  | [], h => by simp [hasTri] at h
  | u :: L, h => by
    simp only [hasTri, Bool.or_eq_true, List.any_eq_true, List.mem_filter] at h
    rcases h with h | ⟨v, ⟨hv, h1⟩, w, ⟨hw, h2⟩, h3⟩
    · obtain ⟨u, hu, v, hv, w, hw, h⟩ := hasTri_imp L h
      exact ⟨u, by simp [hu], v, by simp [hv], w, by simp [hw], h⟩
    · exact ⟨u, by simp, v, by simp [hv], w, by simp [hw], h1, h3, h2⟩

theorem hasTri_spec (h : Adj π p P k y x) (I : List ℕ) (hI : ∀ j ∈ I, j < k)
    (ht : hasTri (I.map P ++ [y]) = true) : HasTriangleIn π (labs p x I) := by
  obtain ⟨lb, h1, h2⟩ := adj_mem h I hI
  obtain ⟨u, hu, v, hv, w, hw, e1, e2, e3⟩ := hasTri_imp _ ht
  exact ⟨lb u, h1 u hu, lb v, h1 v hv, lb w, h1 w hw, h2 u hu v hv e1, h2 v hv w hw e2,
    h2 u hu w hw e3⟩

end SCand
end PfaffianPermutation
end GraphPuzzles
