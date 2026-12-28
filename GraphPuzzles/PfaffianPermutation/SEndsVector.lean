module

public import GraphPuzzles.PfaffianPermutation.SEndsInit
public import GraphPuzzles.PfaffianPermutation.TriAssembleMain

@[expose] public section

/-!
# Position vectors and triangles of the three arrangements

Section 4.5 of *Graph Puzzles IV.8*. The labels of an arrangement with the position vector `v` are
named by the positions `e j` on the row `A`; whether they read as a given arrangement, after
reversing or exchanging the rows, is the finite test `Test`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SEnds

open BergeFulkersonPermutation Search

variable {n : ℕ}

/-! ### Reading a position vector -/

/-- The distance from the position `a` to the position `b`, backwards if `rev`. -/
def dist (m : ℕ) (rev : Bool) (a b : ℕ) : ℕ := if rev then (a + m - b) % m else (b + m - a) % m

/-- The labels with the positions `e j` on `A` read as the arrangement with the row `q`, after
reversing the rows if `rev` and exchanging them if `ex`. -/
def Test (k : ℕ) (q : Fin (k + 1) → Fin (k + 1)) (v : List ℕ) (e : ℕ → ℕ) (rev ex : Bool) : Bool :=
  let e' : ℕ → ℕ := fun j ↦ v.getD (e j) 0
  let a := if ex then e' else e
  let b := if ex then e else e'
  decide (∀ j : Fin (k + 1), e j < k + 1 ∧ dist (k + 1) rev (a 0) (a j) = j.val ∧
    dist (k + 1) rev (b (q 0)) (b (q j)) = j.val)

/-- The positions on `A` of the labels in their order on the first row, from the position `i`. -/
def names (k : ℕ) (v : List ℕ) (rev ex : Bool) (i : ℕ) (j : ℕ) : ℕ :=
  let t := if rev then (i + (k + 1) - j) % (k + 1) else (i + j) % (k + 1)
  if ex then v.idxOf t else t

/-- The vector `v` belongs to an arrangement equivalent to that with the row `q`. -/
def good (k : ℕ) (q : Fin (k + 1) → Fin (k + 1)) (v : List ℕ) : Bool :=
  (List.range (k + 1)).any fun i ↦ [false, true].any fun rev ↦ [false, true].any fun ex ↦
    Test k q v (names k v rev ex i) rev ex

/-- All vectors of `equivVec p` are good. -/
def allGood (k : ℕ) (q : Fin (k + 1) → Fin (k + 1)) (p : List ℕ) : Bool :=
  (List.range p.length).all fun i ↦ [false, true].all fun e ↦
    good k q (shiftVec p i e) && good k q (invVec (shiftVec p i e))

theorem dist_off (z x y : Fin n) : dist n false (off z x) (off z y) = off x y :=
  (off_base z x y).symm

theorem dist_off_rev (z x y : Fin n) :
    dist n true (off z x) (off z y) = off (Fin.revPerm x) (Fin.revPerm y) := by
  change (off z x + n - off z y) % n = _
  rw [← off_base]
  by_cases h : x = y
  · subst h; rw [Fifteen.off_self, Fifteen.off_self]
  · have h1 := TriAssemble.off_rev h
    have h2 := off_add h
    omega

theorem strictMono_of_val {k : ℕ} {g : Fin (k + 1) → ℕ} (h : ∀ j, g j = j.val) : StrictMono g :=
  fun a b hab ↦ by rw [h, h]; exact hab

theorem reads_inj {k : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin (k + 1) → Fin n}
    {q : Fin (k + 1) → Fin (k + 1)} (h : Reads π f q) : Function.Injective f :=
  fun _ _ e ↦ h.1.injective (congrArg (off (f 0)) e)

theorem equiv_of_reads {k : ℕ} {π π' σ : Equiv.Perm (Fin (k + 1))} (hv : IsVariant π π' σ)
    {f : Fin (k + 1) → Fin (k + 1)} {q : Fin (k + 1) → Fin (k + 1)} (h : Reads π' f q) :
    EquivTo π Finset.univ q := by
  refine ⟨π', σ, hv, f, h, ?_⟩
  rw [Finset.image_univ_of_surjective σ.surjective,
    Finset.image_univ_of_surjective (Finite.injective_iff_surjective.1 (reads_inj h))]

/-- The test gives an equivalence. -/
theorem equiv_of_test {k : ℕ} {q : Fin (k + 1) → Fin (k + 1)} {v : List ℕ} {e : ℕ → ℕ}
    {rev ex : Bool} (π : Equiv.Perm (Fin (k + 1))) (z : Fin (k + 1))
    (hv : ∀ x, v.getD (off z x) 0 = off (π z) (π x)) (h : Test k q v e rev ex = true) :
    EquivTo π Finset.univ q := by
  have h' := of_decide_eq_true h
  have hf : ∀ j : Fin (k + 1), ∃ x, off z x = e j := fun j ↦ Fifteen.exists_off z (h' j).1
  choose f hf using hf
  have hz : e 0 = off z (f 0) := (hf 0).symm
  cases rev <;> cases ex <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hz, ← hf, hv, dist_off, dist_off_rev] at h'
  · exact equiv_of_reads (Or.inl ⟨rfl, rfl⟩) (f := f)
      ⟨strictMono_of_val fun j ↦ (h' j).2.1, strictMono_of_val fun j ↦ (h' j).2.2⟩
  · refine equiv_of_reads (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (f := fun j ↦ π (f j))
      ⟨strictMono_of_val fun j ↦ (h' j).2.1, strictMono_of_val fun j ↦ ?_⟩
    simpa using (h' j).2.2
  · refine equiv_of_reads (Or.inr (Or.inl ⟨rfl, rfl⟩)) (f := fun j ↦ Fin.revPerm (f j))
      ⟨strictMono_of_val fun j ↦ (h' j).2.1, strictMono_of_val fun j ↦ ?_⟩
    simpa using (h' j).2.2
  · refine equiv_of_reads (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      (f := fun j ↦ Fin.revPerm (π (f j)))
      ⟨strictMono_of_val fun j ↦ (h' j).2.1, strictMono_of_val fun j ↦ ?_⟩
    simpa using (h' j).2.2

theorem equiv_of_good {k : ℕ} {q : Fin (k + 1) → Fin (k + 1)} {v : List ℕ}
    (π : Equiv.Perm (Fin (k + 1))) (z : Fin (k + 1))
    (hv : ∀ x, v.getD (off z x) 0 = off (π z) (π x)) (h : good k q v = true) :
    EquivTo π Finset.univ q := by
  obtain ⟨i, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨rev, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨ex, -, h⟩ := List.any_eq_true.1 h
  exact equiv_of_test π z hv h

/-- The vectors accepted by `equivVec`. -/
theorem equivVec_cases {p v : List ℕ} (h : equivVec p v = true) :
    ∃ i < p.length, ∃ e : Bool, shiftVec p i e = v ∨ invVec (shiftVec p i e) = v := by
  obtain ⟨i, hi, h⟩ := List.any_eq_true.1 h
  obtain ⟨e, -, h⟩ := List.any_eq_true.1 h
  exact ⟨i, List.mem_range.1 hi, e, by simpa using h⟩

theorem equivVec_length {p v : List ℕ} (h : equivVec p v = true) : v.length = p.length := by
  obtain ⟨i, -, e, rfl | rfl⟩ := equivVec_cases h <;> simp [shiftVec, invVec]

theorem equiv_of_vec {k : ℕ} {q : Fin (k + 1) → Fin (k + 1)} {p : List ℕ}
    (hp : p.length = k + 1) (hg : allGood k q p = true) (π : Equiv.Perm (Fin n)) (z : Fin n)
    (v : List ℕ) (hn : v.length = n) (hv : ∀ x, v.getD (off z x) 0 = off (π z) (π x))
    (h : equivVec p v = true) : EquivTo π Finset.univ q := by
  obtain rfl : n = k + 1 := by rw [← hn, equivVec_length h, hp]
  obtain ⟨i, hi, e, h⟩ := equivVec_cases h
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 hg i (List.mem_range.2 hi)) e
    (by cases e <;> simp)
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
  refine equiv_of_good π z hv ?_
  rcases h with rfl | rfl
  · exact h2
  · exact h3

theorem good9a : allGood 8 rowB9a vec9a = true := by decide +kernel
theorem good9b : allGood 8 rowB9b vec9b = true := by decide +kernel
theorem good13 : allGood 12 rowB13 vec13 = true := by decide +kernel

theorem vectorStatement' : VectorStatement := fun _ π z v hn hv ↦
  ⟨fun h ↦ hn.symm.trans (equivVec_length h), equiv_of_vec rfl good9a π z v hn hv,
    equiv_of_vec rfl good9b π z v hn hv, equiv_of_vec rfl good13 π z v hn hv⟩

/-! ### Triangles -/

/-- An increasing function from `k + 1` numbers to the numbers below `k + 1` is the identity. -/
theorem mono_val {k : ℕ} {g : Fin (k + 1) → ℕ} (hg : StrictMono g) (hl : ∀ j, g j < k + 1)
    (j : Fin (k + 1)) : g j = j.val := by
  let g' : Fin (k + 1) → Fin (k + 1) := fun j ↦ ⟨g j, hl j⟩
  have hm : StrictMono g' := fun a b h ↦ hg h
  have hs : Function.Surjective g' := Finite.injective_iff_surjective.1 hm.injective
  have e : g' = id := (hm.range_inj_of_wellFoundedLT strictMono_id).1
    (by rw [hs.range_eq, Set.range_id])
  exact congrArg Fin.val (congrFun e j)

/-- The labels `q i` and `q j` are adjacent in the arrangement with the row `q`. -/
def adjRow (k : ℕ) (q : Fin (k + 1) → Fin (k + 1)) (i j : Fin (k + 1)) : Bool :=
  q i != q j && dist (k + 1) false (q i) (q j) % 2 == dist (k + 1) false i j % 2

theorem triangle_of_equiv {k : ℕ} {q : Fin (k + 1) → Fin (k + 1)}
    (hq : ∃ i j l, adjRow k q i j = true ∧ adjRow k q j l = true ∧ adjRow k q i l = true)
    {π : Equiv.Perm (Fin n)} (h : EquivTo π Finset.univ q) : HasTriangleIn π Finset.univ := by
  obtain ⟨π', σ, hv, f, hr, hi⟩ := h
  refine TriAssemble.triangle_of_variant hv ?_
  have hinj := reads_inj hr
  rw [Finset.image_univ_of_surjective σ.surjective] at hi
  obtain rfl : n = k + 1 := by
    have := congrArg Finset.card hi
    rw [Finset.card_image_of_injective _ hinj] at this
    simpa using this.symm
  have eA := mono_val hr.1 fun j ↦ Fifteen.off_lt _ _
  have eB := mono_val hr.2 fun j ↦ Fifteen.off_lt _ _
  have key : ∀ i j, adjRow k q i j = true → Agree π' (f (q i)) (f (q j)) := by
    intro i j h
    obtain ⟨h1, h2⟩ : q i ≠ q j ∧
        dist (k + 1) false (q i) (q j) % 2 = dist (k + 1) false i j % 2 := by
      simpa [adjRow] using h
    refine ⟨hinj.ne h1, ?_⟩
    rw [← dist_off (f 0), ← dist_off (π' (f (q 0))) (π' (f (q i)))]
    rw [eA, eA, eB, eB, h2]
  obtain ⟨i, j, l, h1, h2, h3⟩ := hq
  exact ⟨_, Finset.mem_univ _, _, Finset.mem_univ _, _, Finset.mem_univ _, key i j h1,
    key j l h2, key i l h3⟩

theorem equivTriangleStatement' : EquivTriangleStatement := by
  rintro n π - (h | h | h)
  · exact triangle_of_equiv (by decide +kernel) h
  · exact triangle_of_equiv (by decide +kernel) h
  · exact triangle_of_equiv (by decide +kernel) h

end SEnds
end PfaffianPermutation
end GraphPuzzles
