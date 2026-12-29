module

public import GraphPuzzles.SignedPermutationSnarks.S9CntEdge

@[expose] public section

/-!
# Counting in test graphs: `S9CountStatement` and `S9CostStatement`

The cost of a set `K` is written with the indicator of `K` as a sum over all edges and ends.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Cnt

open TestGraph

variable {ι : Type} [DecidableEq ι] (Θ : TestGraph ι)

/-- The indicator of `K`. -/
def ind (K : Finset (TV ι)) (x : TV ι) : ℕ := if x ∈ K then 1 else 0

/-- The indicator of the boundary of `K`. -/
def sep (K : Finset (TV ι)) (x y : TV ι) : ℕ := if x ∈ K ↔ y ∈ K then 0 else 1

/-- The weight of the boundary of `K`. -/
noncomputable def cut (K : Finset (TV ι)) : ℕ :=
  ∑ x ∈ K, ∑ y ∈ Θ.verts \ K, (Θ.arcW x y + Θ.arcW y x)

theorem cost_eq (K : Finset (TV ι)) : Θ.cost K = cut Θ K + Θ.endsIn K := rfl

/-! ### Ends -/

theorem endPair_filter (mk : ι → TV ι) (l : List ι) (g g' : Bool) (K : Finset (TV ι)) :
    ((endPair mk l g g').filter fun x ↦ decide (x.1 ∈ K)).length =
      endSum (fun i ↦ ind K (mk i)) l := by
  cases l with
  | nil => simp [endPair, endSum]
  | cons i l =>
    obtain ⟨m, hm⟩ : ∃ m, (i :: l).getLast? = some m :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    simp only [endPair, endSum, hm, List.head?_cons, Option.elim_some, ind]
    by_cases h1 : mk i ∈ K <;> by_cases h2 : mk m ∈ K <;> simp [h1, h2]

theorem endsIn_eq (K : Finset (TV ι)) :
    Θ.endsIn K = (if Θ.hasZ = true then 0 else endSum (fun i ↦ ind K (.u i)) Θ.A) +
      endSum (fun i ↦ ind K (.v i)) Θ.E + endSum (fun i ↦ ind K (.v i)) Θ.F := by
  rw [endsIn, ends, List.filter_append, List.filter_append, List.length_append,
    List.length_append, endPair_filter, endPair_filter]
  split_ifs
  · simp
  · rw [endPair_filter]

theorem endsIn_split (S : Finset (TV ι)) :
    Θ.endsIn S = (Θ.ones.filter fun x ↦ decide (x ∈ S)).length + Θ.zerosIn S := by
  unfold endsIn ones zerosIn
  induction Θ.ends with
  | nil => simp
  | cons x l ih =>
    obtain ⟨x, b⟩ := x
    by_cases h : x ∈ S <;> cases b <;> simp [h] at ih ⊢ <;> omega

omit [DecidableEq ι] in
theorem endSum_add (h h' : ι → ℕ) (l : List ι) :
    endSum (fun i ↦ h i + h' i) l = endSum h l + endSum h' l := by
  cases l with
  | nil => rfl
  | cons i l =>
    obtain ⟨m, hm⟩ : ∃ m, (i :: l).getLast? = some m :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    simp only [endSum, hm, List.head?_cons, Option.elim_some]
    omega

omit [DecidableEq ι] in
theorem endSum_const (c : ℕ) {l : List ι} (hl : l ≠ []) : endSum (fun _ ↦ c) l = 2 * c := by
  obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨m, hm⟩ : ∃ m, (i :: l).getLast? = some m :=
    ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  simp only [endSum, hm, List.head?_cons, Option.elim_some]
  omega

omit [DecidableEq ι] in
theorem endSum_congr {h h' : ι → ℕ} {l : List ι} (H : ∀ i ∈ l, h i = h' i) :
    endSum h l = endSum h' l := by
  cases l with
  | nil => rfl
  | cons i l =>
    obtain ⟨m, hm⟩ : ∃ m, (i :: l).getLast? = some m :=
      ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    simp only [endSum, hm, List.head?_cons, Option.elim_some, H i (by simp),
      H m (List.mem_of_getLast? hm)]

omit [DecidableEq ι] in
theorem A_ne {Θ : TestGraph ι} (hV : Θ.Valid) : Θ.A ≠ [] := by
  intro h
  have := hV.two
  simp [h] at this

/-- There are four ends with a prescribed bit. -/
theorem endsIn_compl {Θ : TestGraph ι} (hV : Θ.Valid) {S : Finset (TV ι)} :
    Θ.endsIn S + Θ.endsIn (Θ.verts \ S) = 4 := by
  have hu : ∀ i ∈ Θ.A, ind S (.u i) + ind (Θ.verts \ S) (.u i) = 1 := by
    intro i hi
    by_cases h : TV.u i ∈ S <;> simp [ind, h, (mem_verts_u Θ).2 hi]
  have hv : ∀ i ∈ Θ.A.toFinset, ind S (.v i) + ind (Θ.verts \ S) (.v i) = 1 := by
    intro i hi
    by_cases h : TV.v i ∈ S <;> simp [ind, h, (mem_verts_v Θ).2 (List.mem_toFinset.1 hi)]
  have e1 := (endSum_add _ _ _).symm.trans
    ((endSum_congr hu).trans (endSum_const 1 (A_ne hV)))
  have e2 := (endSum_add _ _ _).symm.trans
    ((endSum_congr fun i hi ↦ hv i (mem_E hV hi)).trans (endSum_const 1 hV.E_ne))
  rw [endsIn_eq, endsIn_eq]
  by_cases hz : Θ.hasZ = true
  · have e3 := (endSum_add _ _ _).symm.trans
      ((endSum_congr fun i hi ↦ hv i (mem_F hV hi)).trans (endSum_const 1 (hV.F_ne hz).1))
    simp only [hz, ↓reduceIte]
    omega
  · have hF := hV.F_nil (by simpa using hz)
    simp only [hz, hF, endSum, List.head?_nil, List.getLast?_nil, Option.elim_none] at e1 e2 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-! ### The boundary as a sum over all edges -/

theorem sum_ind {K V : Finset (TV ι)} (hK : K ⊆ V) (h : TV ι → ℕ) :
    ∑ x ∈ K, h x = ∑ x ∈ V, ind K x * h x := by
  simp only [ind, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hK]

theorem sum_ind_compl {K V : Finset (TV ι)} (h : TV ι → ℕ) :
    ∑ x ∈ V \ K, h x = ∑ x ∈ V, (1 - ind K x) * h x := by
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ K <;> simp [ind, hx]

theorem cut_eq {K : Finset (TV ι)} (hK : K ⊆ Θ.verts) :
    cut Θ K = ∑ x ∈ Θ.verts, ∑ y ∈ Θ.verts, Θ.arcW x y * sep K x y := by
  have h1 : cut Θ K = ∑ x ∈ Θ.verts, ∑ y ∈ Θ.verts, Θ.arcW x y * (ind K x * (1 - ind K y)) +
      ∑ x ∈ Θ.verts, ∑ y ∈ Θ.verts, Θ.arcW y x * (ind K x * (1 - ind K y)) := by
    rw [cut, sum_ind hK, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sum_ind_compl, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [h1, Finset.sum_comm (f := fun x y ↦ Θ.arcW y x * (ind K x * (1 - ind K y))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp [ind, sep, hx, hy]

theorem wIn_eq {K : Finset (TV ι)} (hK : K ⊆ Θ.verts) :
    Θ.wIn K = ∑ x ∈ Θ.verts, ∑ y ∈ Θ.verts, Θ.arcW x y * (ind K x * ind K y) := by
  rw [wIn, sum_ind hK]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_ind hK, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem cut_add {K : Finset (TV ι)} (hK : K ⊆ Θ.verts) :
    cut Θ K + 2 * Θ.wIn K =
      ∑ x ∈ Θ.verts, ∑ y ∈ Θ.verts, Θ.arcW x y * (ind K x + ind K y) := by
  rw [cut_eq Θ hK, wIn_eq Θ hK, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp [ind, sep, hx, hy]
  ring

/-! ### The statements -/

/-- The first part of `S9CountStatement`: weighted degrees. -/
theorem cost_add {Θ : TestGraph ι} (hV : Θ.Valid) {K : Finset (TV ι)} (hK : K ⊆ Θ.verts) :
    Θ.cost K + 2 * Θ.wIn K + (if TV.z ∈ K then 2 else 0) = 4 * K.card := by
  have hc := cut_add Θ hK
  rw [sum_arcW hV] at hc
  have hA := pathSum_add (fun i ↦ ind K (.u i)) Θ.A
  have hE := pathSum_add (fun i ↦ ind K (.v i)) Θ.E
  have hF := pathSum_add (fun i ↦ ind K (.v i)) Θ.F
  have hEF : (Θ.E.map fun i ↦ ind K (.v i)).sum + (Θ.F.map fun i ↦ ind K (.v i)).sum =
      ∑ i ∈ Θ.A.toFinset, ind K (.v i) := by
    rw [List.sum_toFinset _ hV.nodup, ← List.sum_append, ← List.map_append]
    exact (hV.perm.map _).sum_eq
  rw [← List.sum_toFinset _ hV.nodup] at hA
  have hcard : K.card = ∑ x ∈ Θ.verts, ind K x := by
    rw [Finset.card_eq_sum_ones, sum_ind hK]; simp
  rw [sum_verts] at hcard
  have hsp : ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then
        2 * (ind K (.u i) + ind K (.w i)) + 2 * (ind K (.w i) + ind K (.v i))
        else 2 * (ind K (.u i) + ind K (.v i))) =
      2 * ∑ i ∈ Θ.A.toFinset, ind K (.u i) + 2 * ∑ i ∈ Θ.A.toFinset, ind K (.v i) +
        4 * ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then ind K (.w i) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hz : (if TV.z ∈ K then 2 else 0) = 2 * ind K .z := by
    by_cases h : TV.z ∈ K <;> simp [ind, h]
  rw [hsp] at hc
  rw [cost_eq, endsIn_eq, hz]
  by_cases h : Θ.hasZ = true
  · simp only [h, ↓reduceIte] at hc hcard ⊢
    rw [endSum_add, endSum_const _ (A_ne hV)] at hc
    omega
  · have hzK : ind K TV.z = 0 := by
      have : TV.z ∉ K := fun hk ↦ h ((mem_verts_z Θ).1 (hK hk))
      simp [ind, this]
    simp only [h, Bool.false_eq_true, ↓reduceIte] at hc hcard ⊢
    omega

/-- The boundaries of the components of `Θ - S` form the boundary of `S`. -/
theorem sum_cut (S : Finset (TV ι)) (hS : S ⊆ Θ.verts) :
    ∑ K ∈ Θ.comps S, cut Θ K = cut Θ S := by
  have h1 : ∀ K ∈ Θ.comps S, cut Θ K = ∑ x ∈ K, ∑ y ∈ S, (Θ.arcW x y + Θ.arcW y x) := by
    intro K hK
    have hK := (mem_comps Θ).1 hK
    refine Finset.sum_congr rfl fun x hx ↦ (Finset.sum_subset ?_ ?_).symm
    · exact fun y hy ↦ Finset.mem_sdiff.2 ⟨hS hy, fun h ↦ (Finset.mem_sdiff.1 (hK.2.1 h)).2 hy⟩
    · intro y hy hyS
      have hy' := Finset.mem_sdiff.1 hy
      by_contra hne
      refine hy'.2 (hK.2.2.1 x hx y (Finset.mem_sdiff.2 ⟨hy'.1, hyS⟩) ?_)
      unfold Adj
      omega
  rw [Finset.sum_congr rfl h1, sum_comps, cut, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ add_comm _ _

/-- The ends carried by a set, as a sum over its elements. -/
theorem endsIn_sum (K : Finset (TV ι)) :
    Θ.endsIn K = ∑ x ∈ K, (Θ.ends.filter fun e ↦ decide (e.1 = x)).length := by
  unfold endsIn
  induction Θ.ends with
  | nil => simp
  | cons e l ih =>
    have key : ∀ x, ((e :: l).filter fun e ↦ decide (e.1 = x)).length =
        (if e.1 = x then 1 else 0) + (l.filter fun e ↦ decide (e.1 = x)).length := by
      intro x
      by_cases h : e.1 = x <;> simp [h, add_comm]
    simp only [key, Finset.sum_add_distrib, ← ih, Finset.sum_ite_eq]
    by_cases h : e.1 ∈ K <;> simp [h, add_comm]

/-- **Counting** (Lemma 9.11): weighted degrees and the sum of all costs. -/
theorem s9CountStatement : S9CountStatement := by
  intro ι _ Θ hV
  refine ⟨fun K hK ↦ cost_add hV hK, fun S hS ↦ ?_, endsIn_split Θ⟩
  have h1 := cost_add hV hS
  have h2 := endsIn_compl hV (S := S)
  have h3 : ∑ K ∈ Θ.comps S, Θ.cost K = cut Θ S + Θ.endsIn (Θ.verts \ S) := by
    simp only [cost_eq, Finset.sum_add_distrib, sum_cut Θ S hS]
    rw [Finset.sum_congr rfl fun K _ ↦ endsIn_sum Θ K, sum_comps, ← endsIn_sum]
  rw [cost_eq] at h1
  omega

/-- **(65)**: the cost of a set of vertices in terms of its runs. -/
theorem s9CostStatement : S9CostStatement := by
  intro ι _ Θ hV K hK
  have hc := cut_eq Θ hK
  rw [sum_arcW hV] at hc
  have hA := numRuns_eq .u Θ.A K
  have hA' := numRunsA_eq Θ (A_ne hV) K
  have hE := numRuns_eq .v Θ.E K
  have hF := numRuns_eq .v Θ.F K
  have hsp : ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then
        2 * sep K (.u i) (.w i) + 2 * sep K (.w i) (.v i) else 2 * sep K (.u i) (.v i)) =
      2 * Θ.spokeCut K := by
    rw [spokeCut, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ht : Θ.t i = true <;> simp only [ht, sep, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hsp] at hc
  rw [cost_eq, endsIn_eq]
  simp only [sep, ind] at hc ⊢
  by_cases h : Θ.hasZ = true
  · simp only [h, ↓reduceIte] at hc ⊢
    omega
  · have hz : TV.z ∉ K := fun hk ↦ h ((mem_verts_z Θ).1 (hK hk))
    have he : endSum (fun a ↦ if TV.z ∈ K ↔ TV.u a ∈ K then 0 else 1) Θ.A =
        endSum (fun a ↦ if TV.u a ∈ K then 1 else 0) Θ.A := by
      refine endSum_congr fun i _ ↦ ?_
      by_cases hu : TV.u i ∈ K <;> simp [hz, hu]
    rw [he] at hA'
    simp only [h, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    omega

end S9Cnt
end SignedPermutationSnarks
end GraphPuzzles
