module

public import GraphPuzzles.SignedPermutationSnarks.FourTutte

@[expose] public section

/-!
# Cuts of the extended matching graph

The matching graph `H(T, t)` is extended by two vertices: `u m` is joined to the two ends of the
first row and `v m` to the two ends of the second row (`m = T.len`), by edges of weight `1`. So
the rows become circuits, every vertex of `H(T, t)` has weighted degree `4`, and `u m`, `v m` have
weighted degree `2`. The vertex `u m` is the vertex `z` of the proof of Lemma 4.2 (c); a cost in
the sense of the paper is the weight of a cut of the extended graph.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Four

variable {ι : Type} [DecidableEq ι] (T : Strip ι) (t : ι → Bool)

/-! ### Ranks -/

lemma memA_iff (i : ι) : i ∈ T.labels ↔ i ∈ T.α := by simp [Strip.labels]

lemma memB_iff (i : ι) : i ∈ T.β ↔ i ∈ T.α := T.perm.mem_iff.symm

lemma lenB : T.β.length = T.len := T.perm.length_eq.symm

lemma nodupB : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

variable {T} in
lemma rkA_lt {i : ι} (h : i ∈ T.α) : T.rkA i < T.len := List.idxOf_lt_length_iff.mpr h

variable {T} in
lemma rkB_lt {i : ι} (h : i ∈ T.α) : T.rkB i < T.len := by
  rw [← lenB]; exact List.idxOf_lt_length_iff.mpr ((memB_iff T i).mpr h)

variable {T} in
lemma getA {i : ι} (h : i ∈ T.α) : T.α[T.rkA i]? = some i := by
  rw [List.getElem?_eq_getElem (rkA_lt h)]
  exact congrArg some (List.getElem_idxOf (rkA_lt h))

variable {T} in
lemma getB {i : ι} (h : i ∈ T.α) : T.β[T.rkB i]? = some i := by
  have h1 : T.rkB i < T.β.length := by rw [lenB]; exact rkB_lt h
  rw [List.getElem?_eq_getElem h1]
  exact congrArg some (List.getElem_idxOf h1)

variable {T} in
lemma rkA_of_get {i : ι} {j : ℕ} (h : T.α[j]? = some i) : i ∈ T.α ∧ T.rkA i = j := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨List.getElem_mem h1, T.nodup.idxOf_getElem j h1⟩

variable {T} in
lemma rkB_of_get {i : ι} {j : ℕ} (h : T.β[j]? = some i) : i ∈ T.α ∧ T.rkB i = j := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨(memB_iff T _).mp (List.getElem_mem h1), (nodupB T).idxOf_getElem j h1⟩

lemma exA {j : ℕ} (h : j < T.len) : ∃ i ∈ T.α, T.rkA i = j :=
  ⟨_, rkA_of_get (List.getElem?_eq_getElem h)⟩

lemma exB {j : ℕ} (h : j < T.len) : ∃ i ∈ T.α, T.rkB i = j :=
  ⟨_, rkB_of_get (List.getElem?_eq_getElem (by rw [lenB]; exact h))⟩

variable {T} in
lemma rkA_inj {i i' : ι} (h : i ∈ T.α) (h' : i' ∈ T.α) (e : T.rkA i = T.rkA i') : i = i' := by
  have h1 := getA h
  rw [e, getA h'] at h1
  exact (Option.some_injective _ h1).symm

variable {T} in
lemma rkB_inj {i i' : ι} (h : i ∈ T.α) (h' : i' ∈ T.α) (e : T.rkB i = T.rkB i') : i = i' := by
  have h1 := getB h
  rw [e, getB h'] at h1
  exact (Option.some_injective _ h1).symm

lemma sumA (f : ℕ → ℕ) : ∑ i ∈ T.labels, f (T.rkA i) = ∑ j ∈ Finset.range T.len, f j := by
  have h : Finset.range T.len = T.labels.image T.rkA := by
    ext j
    simp only [Finset.mem_range, Finset.mem_image, memA_iff]
    exact ⟨exA T, by rintro ⟨i, hi, rfl⟩; exact rkA_lt hi⟩
  rw [h, Finset.sum_image]
  intro i hi i' hi' e
  exact rkA_inj ((memA_iff T i).mp hi) ((memA_iff T i').mp hi') e

lemma sumB (f : ℕ → ℕ) : ∑ i ∈ T.labels, f (T.rkB i) = ∑ j ∈ Finset.range T.len, f j := by
  have h : Finset.range T.len = T.labels.image T.rkB := by
    ext j
    simp only [Finset.mem_range, Finset.mem_image, memA_iff]
    exact ⟨exB T, by rintro ⟨i, hi, rfl⟩; exact rkB_lt hi⟩
  rw [h, Finset.sum_image]
  intro i hi i' hi' e
  exact rkB_inj ((memA_iff T i).mp hi) ((memA_iff T i').mp hi') e

/-! ### The extended graph -/

/-- The vertices of the extended graph. -/
def Vp : Finset (MV ι) :=
  (Finset.range (T.len + 1)).image MV.u ∪ (Finset.range (T.len + 1)).image MV.v ∪
    (T.labels.filter fun i ↦ t i = true).image MV.w

@[simp] lemma mem_Vp_u (j : ℕ) : MV.u j ∈ Vp T t ↔ j ≤ T.len := by
  simp [Vp]

@[simp] lemma mem_Vp_v (j : ℕ) : MV.v j ∈ Vp T t ↔ j ≤ T.len := by
  simp [Vp]

@[simp] lemma mem_Vp_w (i : ι) : MV.w i ∈ Vp T t ↔ i ∈ T.α ∧ t i = true := by
  simp [Vp, memA_iff]

/-- The edges of the extended graph, each in one direction. -/
inductive PArc : MV ι → MV ι → Prop
  | rowA (j : ℕ) : j < T.len → PArc (.u j) (.u (j + 1))
  | closeA : PArc (.u T.len) (.u 0)
  | rowB (k : ℕ) : k < T.len → PArc (.v k) (.v (k + 1))
  | closeB : PArc (.v T.len) (.v 0)
  | spoke (i : ι) : i ∈ T.α → t i = false → PArc (.u (T.rkA i)) (.v (T.rkB i))
  | spokeA (i : ι) : i ∈ T.α → t i = true → PArc (.u (T.rkA i)) (.w i)
  | spokeB (i : ι) : i ∈ T.α → t i = true → PArc (.w i) (.v (T.rkB i))

/-- Adjacency in the extended graph. -/
def PAdj (a b : MV ι) : Prop := PArc T t a b ∨ PArc T t b a

lemma PAdj.symm {T : Strip ι} {t : ι → Bool} (a b : MV ι) (h : PAdj T t a b) : PAdj T t b a :=
  Or.symm h

lemma PAdj.irrefl (hm : 2 ≤ T.len) (a : MV ι) : ¬ PAdj T t a a := by
  have : ∀ a b, PArc T t a b → a ≠ b := by
    intro a b h
    cases h <;> simp
    all_goals omega
  rintro (h | h) <;> exact this _ _ h rfl

/-! ### Cuts -/

/-- The number of edges of the circuit `0, …, m` with exactly one end in `P`. -/
def rcut (m : ℕ) (P : ℕ → Bool) : ℕ :=
  ∑ j ∈ Finset.range m, (P j ^^ P (j + 1)).toNat + (P m ^^ P 0).toNat

/-- The number of edges of the circuit `0, …, m` with both ends in `P`. -/
def rin (m : ℕ) (P : ℕ → Bool) : ℕ :=
  ∑ j ∈ Finset.range m, (P j && P (j + 1)).toNat + (P m && P 0).toNat

/-- The number of edges of the spoke path of `i` with exactly one end in `K`. -/
def sp (K : Finset (MV ι)) (i : ι) : ℕ :=
  if t i then (decide (.u (T.rkA i) ∈ K) ^^ decide (.w i ∈ K)).toNat +
      (decide (.w i ∈ K) ^^ decide (.v (T.rkB i) ∈ K)).toNat
    else (decide (.u (T.rkA i) ∈ K) ^^ decide (.v (T.rkB i) ∈ K)).toNat

/-- The number of edges of the spoke path of `i` with both ends in `K`. -/
def spin (K : Finset (MV ι)) (i : ι) : ℕ :=
  if t i then (decide (.u (T.rkA i) ∈ K) && decide (.w i ∈ K)).toNat +
      (decide (.w i ∈ K) && decide (.v (T.rkB i) ∈ K)).toNat
    else (decide (.u (T.rkA i) ∈ K) && decide (.v (T.rkB i) ∈ K)).toNat

/-- The weight of the cut given by `K`. -/
def cut (K : Finset (MV ι)) : ℕ :=
  rcut T.len (fun j ↦ decide (.u j ∈ K)) + rcut T.len (fun j ↦ decide (.v j ∈ K)) +
    2 * ∑ i ∈ T.labels, sp T t K i

/-- The weight of the edges with both ends in `K`. -/
def inn (K : Finset (MV ι)) : ℕ :=
  rin T.len (fun j ↦ decide (.u j ∈ K)) + rin T.len (fun j ↦ decide (.v j ∈ K)) +
    2 * ∑ i ∈ T.labels, spin T t K i

lemma rcut_add_rin (m : ℕ) (P : ℕ → Bool) :
    rcut m P + 2 * rin m P = 2 * (∑ j ∈ Finset.range m, (P j).toNat) + 2 * (P m).toNat := by
  have h1 : ∑ j ∈ Finset.range m, (P (j + 1)).toNat + (P 0).toNat =
      ∑ j ∈ Finset.range m, (P j).toNat + (P m).toNat := by
    rw [← Finset.sum_range_succ' (fun j ↦ (P j).toNat), Finset.sum_range_succ]
  have h2 : ∀ a b : Bool, (a ^^ b).toNat + 2 * (a && b).toNat = a.toNat + b.toNat := by decide
  have h3 : ∑ j ∈ Finset.range m, (P j ^^ P (j + 1)).toNat +
      2 * ∑ j ∈ Finset.range m, (P j && P (j + 1)).toNat =
      ∑ j ∈ Finset.range m, (P j).toNat + ∑ j ∈ Finset.range m, (P (j + 1)).toNat := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ h2 _ _
  have h4 := h2 (P m) (P 0)
  unfold rcut rin
  omega

lemma card_eq {S : Finset (MV ι)} (hS : S ⊆ Vp T t) :
    S.card = (∑ j ∈ Finset.range T.len, (decide (MV.u j ∈ S)).toNat) +
      (decide (MV.u T.len ∈ S)).toNat +
      ((∑ j ∈ Finset.range T.len, (decide (MV.v j ∈ S)).toNat) +
      (decide (MV.v T.len ∈ S)).toNat) +
      ∑ i ∈ T.labels, (t i && decide (MV.w i ∈ S)).toNat := by
  have h0 : S = ((Finset.range (T.len + 1)).filter fun j ↦ MV.u j ∈ S).image MV.u ∪
      ((Finset.range (T.len + 1)).filter fun j ↦ MV.v j ∈ S).image MV.v ∪
      (T.labels.filter fun i ↦ (t i && decide (MV.w i ∈ S)) = true).image MV.w := by
    ext a
    constructor
    · intro ha
      have h1 := hS ha
      cases a <;> simp_all [memA_iff]
    · intro ha
      cases a <;> simp_all
  have hc : ∀ (α : Type) (s : Finset α) (f : α → Bool),
      (s.filter fun a ↦ f a = true).card = ∑ a ∈ s, (f a).toNat := by
    intro α s f
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by cases f a <;> rfl
  have hc' : ∀ (α : Type) (s : Finset α) (p : α → Prop) [DecidablePred p],
      (s.filter p).card = ∑ a ∈ s, (decide (p a)).toNat := by
    intro α s p _
    rw [← hc]
    simp
  conv_lhs => rw [h0]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h), hc, hc', hc',
    Finset.sum_range_succ, Finset.sum_range_succ]
  · rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, -, h3⟩ := Finset.mem_image.mp h2
    cases h3
  · rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1 <;>
    · obtain ⟨_, -, h3⟩ := Finset.mem_image.mp h1
      cases h3

/-- The sum of the weighted degrees over `S`. -/
lemma cut_add_inn {S : Finset (MV ι)} (hS : S ⊆ Vp T t) :
    cut T t S + 2 * inn T t S + 2 * (decide (MV.u T.len ∈ S)).toNat +
      2 * (decide (MV.v T.len ∈ S)).toNat = 4 * S.card := by
  have h1 := rcut_add_rin T.len fun j ↦ decide (MV.u j ∈ S)
  have h2 := rcut_add_rin T.len fun j ↦ decide (MV.v j ∈ S)
  have h3 : ∑ i ∈ T.labels, sp T t S i + 2 * ∑ i ∈ T.labels, spin T t S i =
      ∑ i ∈ T.labels, (decide (MV.u (T.rkA i) ∈ S)).toNat +
      ∑ i ∈ T.labels, (decide (MV.v (T.rkB i) ∈ S)).toNat +
      2 * ∑ i ∈ T.labels, (t i && decide (MV.w i ∈ S)).toNat := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold sp spin
    have : ∀ s a b c : Bool, (if s = true then (a ^^ c).toNat + (c ^^ b).toNat else (a ^^ b).toNat) +
        2 * (if s = true then (a && c).toNat + (c && b).toNat else (a && b).toNat) =
        a.toNat + b.toNat + 2 * (s && c).toNat := by decide
    exact this _ _ _ _
  rw [sumA T fun j ↦ (decide (MV.u j ∈ S)).toNat, sumB T fun j ↦ (decide (MV.v j ∈ S)).toNat] at h3
  have h4 := card_eq T t hS
  unfold cut inn
  omega

/-! ### The cuts of the members of a Tutte partition -/

variable {T t}

lemma sum_ind {S : Finset (MV ι)} {𝒦 : Finset (Finset (MV ι))}
    (h : Fam (PAdj T t) (Vp T t) S 𝒦) {a : MV ι} (ha : a ∈ Vp T t) :
    ∑ K ∈ 𝒦, (decide (a ∈ K)).toNat = (!decide (a ∈ S)).toNat := by
  by_cases haS : a ∈ S
  · rw [Finset.sum_eq_zero]
    · simp [haS]
    · intro K hK
      have : a ∉ K := fun h1 ↦ ((h.cover a).mp ⟨K, hK, h1⟩).2 haS
      simp [this]
  · obtain ⟨K, hK, haK⟩ := (h.cover a).mpr ⟨ha, haS⟩
    rw [Finset.sum_eq_single K]
    · simp [haK, haS]
    · intro K' hK' hne
      have : a ∉ K' := fun h1 ↦ hne (h.disj K' hK' K hK a h1 haK)
      simp [this]
    · exact fun h1 ↦ absurd hK h1

lemma sum_xor {S : Finset (MV ι)} {𝒦 : Finset (Finset (MV ι))}
    (h : Fam (PAdj T t) (Vp T t) S 𝒦) {a b : MV ι} (ha : a ∈ Vp T t) (hb : b ∈ Vp T t)
    (hab : PArc T t a b) :
    ∑ K ∈ 𝒦, (decide (a ∈ K) ^^ decide (b ∈ K)).toNat =
      (decide (a ∈ S) ^^ decide (b ∈ S)).toNat := by
  have hn : ∀ x ∈ S, ∀ K ∈ 𝒦, x ∉ K := fun x hx K hK h1 ↦ ((h.cover x).mp ⟨K, hK, h1⟩).2 hx
  by_cases haS : a ∈ S
  · have h1 := sum_ind h hb
    simp only [haS, decide_true, Bool.true_xor]
    rw [← h1]
    exact Finset.sum_congr rfl fun K hK ↦ by simp [hn a haS K hK]
  · by_cases hbS : b ∈ S
    · have h1 := sum_ind h ha
      simp only [hbS, decide_true, Bool.xor_true]
      rw [← h1]
      exact Finset.sum_congr rfl fun K hK ↦ by simp [hn b hbS K hK]
    · simp only [haS, hbS, decide_false, Bool.xor_false, Bool.toNat_false]
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      have : a ∈ K ↔ b ∈ K := ⟨fun h1 ↦ h.closed K hK a h1 b hb hbS (Or.inl hab),
        fun h1 ↦ h.closed K hK b h1 a ha haS (Or.inr hab)⟩
      simp [this]

/-- The costs of the members add up to the weight of the cut given by `S`. -/
lemma sum_cut {S : Finset (MV ι)} {𝒦 : Finset (Finset (MV ι))}
    (h : Fam (PAdj T t) (Vp T t) S 𝒦) : ∑ K ∈ 𝒦, cut T t K = cut T t S := by
  unfold cut rcut
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm, sum_xor h (by simp) (by simp) PArc.closeA,
    Finset.sum_comm (s := 𝒦) (t := Finset.range T.len), sum_xor h (by simp) (by simp) PArc.closeB,
    Finset.sum_comm (s := 𝒦) (t := T.labels)]
  have h1 : ∑ j ∈ Finset.range T.len, ∑ K ∈ 𝒦,
      (decide (MV.u j ∈ K) ^^ decide (MV.u (j + 1) ∈ K)).toNat =
      ∑ j ∈ Finset.range T.len, (decide (MV.u j ∈ S) ^^ decide (MV.u (j + 1) ∈ S)).toNat := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.mp hj
    exact sum_xor h (by simp; omega) (by simp; omega) (PArc.rowA j hj)
  have h2 : ∑ j ∈ Finset.range T.len, ∑ K ∈ 𝒦,
      (decide (MV.v j ∈ K) ^^ decide (MV.v (j + 1) ∈ K)).toNat =
      ∑ j ∈ Finset.range T.len, (decide (MV.v j ∈ S) ^^ decide (MV.v (j + 1) ∈ S)).toNat := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj := Finset.mem_range.mp hj
    exact sum_xor h (by simp; omega) (by simp; omega) (PArc.rowB j hj)
  have h3 : ∑ i ∈ T.labels, ∑ K ∈ 𝒦, sp T t K i = ∑ i ∈ T.labels, sp T t S i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi := (memA_iff T i).mp hi
    have ha := rkA_lt hi
    have hb := rkB_lt hi
    unfold sp
    cases hti : t i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sum_xor h (by simp; omega) (by simp; omega) (PArc.spoke i hi hti)
    · simp only [↓reduceIte, Finset.sum_add_distrib]
      rw [sum_xor h (by simp; omega) (by simp [hi, hti]) (PArc.spokeA i hi hti),
        sum_xor h (by simp [hi, hti]) (by simp; omega) (PArc.spokeB i hi hti)]
  rw [h1, h2, h3]

/-- Adding forced vertices to a Tutte set. -/
lemma Fam.extend {V : Type} [DecidableEq V] {R : V → V → Prop} {W F S : Finset V}
    {𝒦 : Finset (Finset V)} (h : Fam R (W \ F) S 𝒦) (hF : F ⊆ W) :
    Fam R W (S ∪ F) 𝒦 ∧ (S ∪ F).card = S.card + F.card := by
  refine ⟨⟨Finset.union_subset (h.sub.trans Finset.sdiff_subset) hF, h.ne, h.disj, fun x ↦ ?_,
    fun K hK x hx y hy hyS hR ↦ ?_⟩, Finset.card_union_of_disjoint ?_⟩
  · rw [h.cover x]
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  · simp only [Finset.mem_union, not_or] at hyS
    exact h.closed K hK x hx y (Finset.mem_sdiff.mpr ⟨hy, hyS.2⟩) hyS.1 hR
  · exact Finset.disjoint_left.mpr fun a ha ha' ↦ (Finset.mem_sdiff.mp (h.sub ha)).2 ha'

end Four
end SignedPermutationSnarks
end GraphPuzzles
