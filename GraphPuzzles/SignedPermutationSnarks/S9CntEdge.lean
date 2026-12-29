module

public import GraphPuzzles.SignedPermutationSnarks.S9CntPath
public import GraphPuzzles.SignedPermutationSnarks.S9CntComp

@[expose] public section

/-!
# Counting in test graphs: sums over all edges

`sum_arcW`: a sum over all edges of `Θ`, written along the paths, the spoke paths and `z`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Cnt

open TestGraph

variable {ι : Type} [DecidableEq ι] (Θ : TestGraph ι)

theorem mem_verts_u {i : ι} : TV.u i ∈ Θ.verts ↔ i ∈ Θ.A := by
  simp only [verts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  split_ifs <;> simp

theorem mem_verts_v {i : ι} : TV.v i ∈ Θ.verts ↔ i ∈ Θ.A := by
  simp only [verts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  split_ifs <;> simp

theorem mem_verts_w {i : ι} : TV.w i ∈ Θ.verts ↔ i ∈ Θ.A ∧ Θ.t i = true := by
  simp only [verts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  split_ifs <;> simp

theorem mem_verts_z : TV.z ∈ Θ.verts ↔ Θ.hasZ = true := by
  simp only [verts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  split_ifs <;> simp_all

/-- A sum over all vertices. -/
theorem sum_verts (h : TV ι → ℕ) :
    ∑ x ∈ Θ.verts, h x = ∑ i ∈ Θ.A.toFinset, h (.u i) + ∑ i ∈ Θ.A.toFinset, h (.v i) +
      ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then h (.w i) else 0) +
      if Θ.hasZ = true then h .z else 0 := by
  unfold verts
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image,
    Finset.sum_image, Finset.sum_filter]
  · congr 1
    split_ifs <;> simp
  · intro a _ b _ h; exact TV.w.inj h
  · intro a _ b _ h; exact TV.v.inj h
  · intro a _ b _ h; exact TV.u.inj h
  · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_image]
    rintro ⟨a, -, rfl⟩ ⟨b, -, h⟩; cases h
  · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_union, Finset.mem_image]
    rintro (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) ⟨b, -, h⟩ <;> cases h
  · rw [Finset.disjoint_left]; intro x; simp only [Finset.mem_union, Finset.mem_image]
    rintro ((⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩) <;> split_ifs <;> simp

theorem mem_E {Θ : TestGraph ι} (hV : Θ.Valid) {i : ι} (h : i ∈ Θ.E) : i ∈ Θ.A.toFinset :=
  List.mem_toFinset.2 (hV.perm.mem_iff.1 (List.mem_append_left _ h))

theorem mem_F {Θ : TestGraph ι} (hV : Θ.Valid) {i : ι} (h : i ∈ Θ.F) : i ∈ Θ.A.toFinset :=
  List.mem_toFinset.2 (hV.perm.mem_iff.1 (List.mem_append_right _ h))

omit [DecidableEq ι] in
theorem nodup_EF {Θ : TestGraph ι} (hV : Θ.Valid) : (Θ.E ++ Θ.F).Nodup :=
  hV.perm.nodup_iff.2 hV.nodup

/-- A sum over the first and the last entry of a path with at least two vertices. -/
theorem sum_ends (h : ι → ℕ) (l : List ι) (hn : l.Nodup) (hl : 2 ≤ l.length) :
    ∑ i ∈ l.toFinset, (if l.head? = some i ∨ l.getLast? = some i then h i else 0) =
      endSum h l := by
  obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; simp at hl)
  obtain ⟨m, hm⟩ : ∃ m, l.getLast? = some m :=
    ⟨_, List.getLast?_eq_some_getLast (by rintro rfl; simp at hl)⟩
  have hml : m ∈ l := List.mem_of_getLast? hm
  have hne : i ≠ m := by rintro rfl; exact (List.nodup_cons.1 hn).1 hml
  have hm' : (i :: l).getLast? = some m := by simp [List.getLast?_cons, hm]
  simp only [endSum, hm', List.head?_cons, Option.elim_some, Option.some.injEq]
  have key : ∀ a, (if i = a ∨ m = a then h a else 0) =
      (if i = a then h a else 0) + if m = a then h a else 0 := by
    intro a
    by_cases h1 : i = a
    · have : m ≠ a := fun h2 ↦ hne (h1.trans h2.symm)
      simp [h1, this]
    · simp [h1]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp [hml]

/-- **A sum over all edges**, each taken in the direction in which `arcW` lists it. -/
theorem sum_arcW {Θ : TestGraph ι} (hV : Θ.Valid) (g : TV ι → TV ι → ℕ) :
    ∑ x ∈ Θ.verts, ∑ y ∈ Θ.verts, Θ.arcW x y * g x y =
      pathSum (fun i j ↦ g (.u i) (.u j)) Θ.A + pathSum (fun i j ↦ g (.v i) (.v j)) Θ.E +
      pathSum (fun i j ↦ g (.v i) (.v j)) Θ.F +
      ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then 2 * g (.u i) (.w i) + 2 * g (.w i) (.v i)
        else 2 * g (.u i) (.v i)) +
      if Θ.hasZ = true then endSum (fun i ↦ g .z (.u i)) Θ.A else 0 := by
  classical
  have hA := sum_consec (fun i j ↦ g (.u i) (.u j)) Θ.A.toFinset Θ.A hV.nodup
    fun i hi ↦ List.mem_toFinset.2 hi
  have hEF := List.nodup_append.1 (nodup_EF hV)
  have hE := sum_consec (fun i j ↦ g (.v i) (.v j)) Θ.A.toFinset Θ.E hEF.1 fun i ↦ mem_E hV
  have hF := sum_consec (fun i j ↦ g (.v i) (.v j)) Θ.A.toFinset Θ.F hEF.2.1 fun i ↦ mem_F hV
  have hZ := sum_ends (fun i ↦ g .z (.u i)) Θ.A hV.nodup hV.two
  have huu : ∑ i ∈ Θ.A.toFinset, ∑ j ∈ Θ.A.toFinset, Θ.arcW (.u i) (.u j) * g (.u i) (.u j) =
      pathSum (fun i j ↦ g (.u i) (.u j)) Θ.A := by
    rw [← hA]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [arcW, ite_mul, one_mul, zero_mul]
  have hvv : ∑ i ∈ Θ.A.toFinset, ∑ j ∈ Θ.A.toFinset, Θ.arcW (.v i) (.v j) * g (.v i) (.v j) =
      pathSum (fun i j ↦ g (.v i) (.v j)) Θ.E + pathSum (fun i j ↦ g (.v i) (.v j)) Θ.F := by
    rw [← hE, ← hF, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : Consec Θ.E i j
    · have h2 : ¬ Consec Θ.F i j := fun h2 ↦
        hEF.2.2 i (consec_mem h1).1 i (consec_mem h2).1 rfl
      simp [arcW, h1, h2]
    · simp [arcW, h1]
  have huv : ∀ i ∈ Θ.A.toFinset, ∑ j ∈ Θ.A.toFinset, Θ.arcW (.u i) (.v j) * g (.u i) (.v j) =
      if Θ.t i = true then 0 else 2 * g (.u i) (.v i) := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · by_cases ht : Θ.t i = true <;> simp [arcW, ht, List.mem_toFinset.1 hi]
    · intro j _ hj; simp [arcW, hj.symm]
    · exact fun h ↦ absurd hi h
  have huw : ∀ i ∈ Θ.A.toFinset, ∑ j ∈ Θ.A.toFinset,
      (if Θ.t j = true then Θ.arcW (.u i) (.w j) * g (.u i) (.w j) else 0) =
      if Θ.t i = true then 2 * g (.u i) (.w i) else 0 := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · by_cases ht : Θ.t i = true <;> simp [arcW, ht, List.mem_toFinset.1 hi]
    · intro j _ hj; simp [arcW, hj.symm]
    · exact fun h ↦ absurd hi h
  have hwv : ∀ i ∈ Θ.A.toFinset, ∑ j ∈ Θ.A.toFinset, Θ.arcW (.w i) (.v j) * g (.w i) (.v j) =
      if Θ.t i = true then 2 * g (.w i) (.v i) else 0 := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · by_cases ht : Θ.t i = true <;> simp [arcW, ht, List.mem_toFinset.1 hi]
    · intro j _ hj; simp [arcW, hj.symm]
    · exact fun h ↦ absurd hi h
  have hwv' : ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then
      ∑ j ∈ Θ.A.toFinset, Θ.arcW (.w i) (.v j) * g (.w i) (.v j) else 0) =
      ∑ i ∈ Θ.A.toFinset, if Θ.t i = true then 2 * g (.w i) (.v i) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hwv i hi]
    split_ifs <;> rfl
  have hzu : (if Θ.hasZ = true then ∑ j ∈ Θ.A.toFinset, Θ.arcW .z (.u j) * g .z (.u j) else 0) =
      if Θ.hasZ = true then endSum (fun i ↦ g .z (.u i)) Θ.A else 0 := by
    by_cases hz : Θ.hasZ = true
    · simp only [hz, ↓reduceIte, ← hZ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [arcW, hz, true_and, ite_mul, one_mul, zero_mul]
    · simp [hz]
  have hsp : ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then 2 * g (.u i) (.w i) + 2 * g (.w i) (.v i)
        else 2 * g (.u i) (.v i)) =
      ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then 0 else 2 * g (.u i) (.v i)) +
      ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then 2 * g (.u i) (.w i) else 0) +
      ∑ i ∈ Θ.A.toFinset, (if Θ.t i = true then 2 * g (.w i) (.v i) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have z1 : ∀ i j, Θ.arcW (.v i) (.u j) = 0 := fun _ _ ↦ rfl
  have z2 : ∀ i j, Θ.arcW (.v i) (.w j) = 0 := fun _ _ ↦ rfl
  have z3 : ∀ i j, Θ.arcW (.w i) (.u j) = 0 := fun _ _ ↦ rfl
  have z4 : ∀ i j, Θ.arcW (.w i) (.w j) = 0 := fun _ _ ↦ rfl
  have z5 : ∀ x, Θ.arcW x .z = 0 := by intro x; cases x <;> rfl
  have z6 : ∀ j, Θ.arcW .z (.v j) = 0 := fun _ ↦ rfl
  have z7 : ∀ j, Θ.arcW .z (.w j) = 0 := fun _ ↦ rfl
  rw [sum_verts]
  simp only [sum_verts Θ (fun y ↦ Θ.arcW _ y * g _ y), z1, z2, z3, z4, z5, z6, z7, zero_mul,
    ite_self, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_add_distrib, huu, hvv, hzu]
  rw [Finset.sum_congr rfl huv, Finset.sum_congr rfl huw, hwv', hsp]
  ring

end S9Cnt
end SignedPermutationSnarks
end GraphPuzzles
