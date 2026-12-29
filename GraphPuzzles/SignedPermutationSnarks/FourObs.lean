module

public import GraphPuzzles.SignedPermutationSnarks.FourShape

@[expose] public section

/-!
# The obstruction given by a tight Tutte set

If all members of the Tutte partition (except the vertex `z = u m`) are odd and of cost `4`, and
no edge of the matching graph has both ends in `S`, then the blocks among the members and the
functions `s_α(i) = [u ∈ S]`, `s_β(i) = [v ∈ S]` form an obstruction.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Four

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {t : ι → Bool}

lemma PAdj_uv {j k : ℕ} (h : PAdj T t (.u j) (.v k)) :
    ∃ i ∈ T.α, t i = false ∧ T.rkA i = j ∧ T.rkB i = k := by
  rcases h with h | h
  · cases h with
    | spoke i h1 h2 => exact ⟨i, h1, h2, rfl, rfl⟩
  · cases h

lemma BlockShape.card {K : Finset (MV ι)} {J : Finset ι} (h : BlockShape T t K J) :
    K.card = 2 * J.card + (J.filter fun i ↦ t i = true).card := by
  obtain ⟨-, hJ, h1, h2⟩ := h
  have mA : ∀ i ∈ J, i ∈ T.α := fun i hi ↦ (memA_iff T i).mp (hJ hi)
  have h3 : K = J.image (fun i ↦ MV.u (T.rkA i)) ∪ J.image (fun i ↦ MV.v (T.rkB i)) ∪
      (J.filter fun i ↦ t i = true).image MV.w := by
    ext a
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl | rfl | ⟨ht, rfl⟩⟩ := h2 a ha
      · exact Or.inl (Or.inl ⟨i, ((h1 i hi).1).mp ha, rfl⟩)
      · exact Or.inl (Or.inr ⟨i, ((h1 i hi).2.1).mp ha, rfl⟩)
      · exact Or.inr ⟨i, ((h1 i hi).2.2).mp ha, rfl⟩
    · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact ((h1 i (mA i hi)).1).mpr hi
      · exact ((h1 i (mA i hi)).2.1).mpr hi
      · exact ((h1 i (mA i hi.1)).2.2).mpr hi
  rw [h3, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
    Finset.card_image_of_injOn, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
  · omega
  · intro i hi i' hi' e
    exact rkB_inj (mA i hi) (mA i' hi') (by simpa using e)
  · intro i hi i' hi' e
    exact rkA_inj (mA i hi) (mA i' hi') (by simpa using e)
  · rw [Finset.disjoint_left]
    intro a h4 h5
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h4
    obtain ⟨_, -, h6⟩ := Finset.mem_image.mp h5
    cases h6
  · rw [Finset.disjoint_left]
    intro a h4 h5
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h5
    rcases Finset.mem_union.mp h4 with h4 | h4 <;>
    · obtain ⟨_, -, h6⟩ := Finset.mem_image.mp h4
      cases h6

/-- A member with two elements belongs to a block with at least two labels. -/
lemma member_block (hm : 2 ≤ T.len) {𝒦 : Finset (Finset (MV ι))}
    (hz : ∀ K ∈ 𝒦, K ≠ {MV.u T.len} → Odd K.card ∧ (K.card ≤ 2 ∨ ∃ J, BlockShape T t K J))
    (hu : ∀ K ∈ 𝒦, Odd K.card → ∀ x ∈ K, ∀ x' ∈ K, PAdj T t x x' →
      ∃ y ∈ K, PAdj T t x y ∧ y ≠ x')
    {K : Finset (MV ι)} (hK : K ∈ 𝒦) {a b : MV ι} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    ∃ J, BlockShape T t K J ∧ 2 ≤ J.card ∧ Strip.tOdd t J := by
  have h1 : 1 < K.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
  have h2 : K ≠ {MV.u T.len} := by rintro rfl; simp at h1
  obtain ⟨hodd, h3⟩ := hz K hK h2
  have h4 : ∃ J, BlockShape T t K J := by
    rcases h3 with h3 | h3
    · have : K.card = 2 := by omega
      rw [this] at hodd
      exact absurd hodd (by decide)
    · exact h3
  obtain ⟨J, hJ⟩ := h4
  have hc := hJ.card
  have ht : Strip.tOdd t J := by unfold Strip.tOdd; grind
  refine ⟨J, hJ, ?_, ht⟩
  obtain ⟨⟨p, q, hne, -⟩, hJs, h5, h6⟩ := hJ
  by_contra hlt
  have : J.card = 1 := by have := hne.card_pos; omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp this
  have hi : i ∈ T.α := (memA_iff T i).mp (hJs (Finset.mem_singleton_self i))
  have hti : t i = true := by
    by_contra h7
    unfold Strip.tOdd at ht
    rw [Finset.filter_singleton] at ht
    simp [h7] at ht
  obtain ⟨g1, -, g3⟩ := h5 i hi
  have hu1 := g1.mpr (Finset.mem_singleton_self i)
  obtain ⟨y, hy, hy1, hy2⟩ := hu K hK hodd _ hu1 _
    (g3.mpr ⟨Finset.mem_singleton_self i, hti⟩) (Or.inl (PArc.spokeA i hi hti))
  obtain ⟨i', hi', h8⟩ := h6 y hy
  obtain ⟨e1, e2, e3⟩ := h5 i' hi'
  rcases h8 with rfl | rfl | ⟨-, rfl⟩
  · have := Finset.mem_singleton.mp (e1.mp hy)
    subst this
    exact PAdj.irrefl T t hm _ hy1
  · have := Finset.mem_singleton.mp (e2.mp hy)
    subst this
    obtain ⟨i'', hi'', h9, h10, -⟩ := PAdj_uv hy1
    rw [rkA_inj hi'' hi h10, hti] at h9
    cases h9
  · exact hy2 (by rw [Finset.mem_singleton.mp (e3.mp hy).1])

/-- **The obstruction of a tight Tutte set.** -/
theorem exists_obstruction (hm : 2 ≤ T.len) {S : Finset (MV ι)} {𝒦 : Finset (Finset (MV ι))}
    (h : Fam (PAdj T t) (Vp T t) S 𝒦)
    (hz : ∀ K ∈ 𝒦, K ≠ {MV.u T.len} → Odd K.card ∧ (K.card ≤ 2 ∨ ∃ J, BlockShape T t K J))
    (hu : ∀ K ∈ 𝒦, Odd K.card → ∀ x ∈ K, ∀ x' ∈ K, PAdj T t x x' →
      ∃ y ∈ K, PAdj T t x y ∧ y ≠ x')
    (iA : ∀ j, j + 1 < T.len → ¬ (MV.u j ∈ S ∧ MV.u (j + 1) ∈ S))
    (iB : ∀ j, j + 1 < T.len → ¬ (MV.v j ∈ S ∧ MV.v (j + 1) ∈ S))
    (iS : ∀ i ∈ T.α, spin T t S i = 0) {c c' e e' : Bool}
    (hc : MV.u 0 ∈ S ↔ c = true) (hc' : MV.u (T.len - 1) ∈ S ↔ c' = true)
    (he : MV.v 0 ∈ S ↔ e = true) (he' : MV.v (T.len - 1) ∈ S ↔ e' = true) :
    ∃ 𝒥 sα sβ, T.IsObstruction t c c' e e' 𝒥 sα sβ := by
  have hoff : ∀ K ∈ 𝒦, ∀ x ∈ K, x ∉ S := fun K hK x hx ↦ ((h.cover x).mp ⟨K, hK, hx⟩).2
  let Jof : Finset (MV ι) → Finset ι := fun K ↦
    T.labels.filter fun i ↦ MV.u (T.rkA i) ∈ K ∧ MV.v (T.rkB i) ∈ K
  have hJof : ∀ K J, BlockShape T t K J → Jof K = J := by
    rintro K J ⟨-, h1, h2, -⟩
    ext i
    simp only [Jof, Finset.mem_filter]
    constructor
    · rintro ⟨h3, h4, -⟩
      exact (h2 i ((memA_iff T i).mp h3)).1.mp h4
    · intro h3
      have h4 := h2 i ((memA_iff T i).mp (h1 h3))
      exact ⟨h1 h3, h4.1.mpr h3, h4.2.1.mpr h3⟩
  let 𝒥 := (𝒦.image Jof).filter fun J ↦ 2 ≤ J.card
  have mem𝒥 : ∀ J ∈ 𝒥, ∃ K ∈ 𝒦, BlockShape T t K J ∧ 2 ≤ J.card ∧ Strip.tOdd t J := by
    intro J hJ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hJ
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (Jof K).card by omega)
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp hi
    obtain ⟨J, g1, g2, g3⟩ := member_block hm hz hu hK h3 h4 (by simp)
    rw [hJof K J g1]
    exact ⟨K, hK, g1, g2, g3⟩
  have two : ∀ K ∈ 𝒦, ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∃ J ∈ 𝒥, BlockShape T t K J := by
    intro K hK a ha b hb hab
    obtain ⟨J, g1, g2, g3⟩ := member_block hm hz hu hK ha hb hab
    exact ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨K, hK, hJof K J g1⟩, g2⟩, g1⟩
  -- two adjacent vertices outside `S` lie in a common block
  have adj : ∀ a ∈ Vp T t, ∀ b ∈ Vp T t, PAdj T t a b → a ∉ S → b ∉ S →
      ∃ J ∈ 𝒥, ∃ K, a ∈ K ∧ b ∈ K ∧ BlockShape T t K J := by
    intro a ha b hb hab haS hbS
    obtain ⟨K, hK, haK⟩ := (h.cover a).mpr ⟨ha, haS⟩
    have hbK := h.closed K hK a haK b hb hbS hab
    obtain ⟨J, hJ, h1⟩ := two K hK a haK b hbK
      (by rintro rfl; exact PAdj.irrefl T t hm a hab)
    exact ⟨J, hJ, K, haK, hbK, h1⟩
  refine ⟨𝒥, fun i ↦ decide (MV.u (T.rkA i) ∈ S), fun i ↦ decide (MV.v (T.rkB i) ∈ S), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro J hJ
    obtain ⟨K, -, h1, h2, -⟩ := mem𝒥 J hJ
    exact ⟨h1.1, h2⟩
  · intro J hJ J' hJ' hne
    obtain ⟨K, hK, h1, -⟩ := mem𝒥 J hJ
    obtain ⟨K', hK', h1', -⟩ := mem𝒥 J' hJ'
    rw [Finset.disjoint_left]
    intro i hi hi'
    have hiα := (memA_iff T i).mp (h1.2.1 hi)
    have h2 := (h1.2.2.1 i hiα).1.mpr hi
    have h3 := (h1'.2.2.1 i hiα).1.mpr hi'
    have h4 := h.disj K hK K' hK' _ h2 h3
    subst h4
    exact hne ((hJof K J h1).symm.trans (hJof K J' h1'))
  · intro J hJ
    obtain ⟨K, hK, h1, -, h2⟩ := mem𝒥 J hJ
    refine ⟨h2, fun i hi ↦ ?_⟩
    have h3 := h1.2.2.1 i ((memA_iff T i).mp (h1.2.1 hi))
    exact ⟨by simpa using hoff K hK _ (h3.1.mpr hi), by simpa using hoff K hK _ (h3.2.1.mpr hi)⟩
  · intro j i i' h1 h2
    obtain ⟨hi, rfl⟩ := rkA_of_get h1
    obtain ⟨hi', h3⟩ := rkA_of_get h2
    have hlt := rkA_lt hi'
    by_cases a1 : MV.u (T.rkA i) ∈ S <;> by_cases a2 : MV.u (T.rkA i') ∈ S
    · exact absurd ⟨a1, h3 ▸ a2⟩ (iA _ (by omega))
    · right; simp [a1, a2]
    · right; simp [a1, a2]
    · left
      obtain ⟨J, hJ, K, b1, b2, b3⟩ := adj _ (by simp; omega) _ (by simp; omega)
        (Or.inl (h3 ▸ PArc.rowA (T.rkA i) (by omega))) a1 a2
      exact ⟨J, hJ, (b3.2.2.1 i hi).1.mp b1, (b3.2.2.1 i' hi').1.mp b2⟩
  · intro j i i' h1 h2
    obtain ⟨hi, rfl⟩ := rkB_of_get h1
    obtain ⟨hi', h3⟩ := rkB_of_get h2
    have hlt := rkB_lt hi'
    by_cases a1 : MV.v (T.rkB i) ∈ S <;> by_cases a2 : MV.v (T.rkB i') ∈ S
    · exact absurd ⟨a1, h3 ▸ a2⟩ (iB _ (by omega))
    · right; simp [a1, a2]
    · right; simp [a1, a2]
    · left
      obtain ⟨J, hJ, K, b1, b2, b3⟩ := adj _ (by simp; omega) _ (by simp; omega)
        (Or.inl (h3 ▸ PArc.rowB (T.rkB i) (by omega))) a1 a2
      exact ⟨J, hJ, (b3.2.2.1 i hi).2.1.mp b1, (b3.2.2.1 i' hi').2.1.mp b2⟩
  · intro i hi
    rw [List.head?_eq_getElem?] at hi
    rw [(rkA_of_get hi).2, Bool.eq_iff_iff]
    simpa using hc
  · intro i hi
    rw [List.getLast?_eq_getElem?] at hi
    rw [(rkA_of_get hi).2, Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans hc'
  · intro i hi
    rw [List.head?_eq_getElem?] at hi
    rw [(rkB_of_get hi).2, Bool.eq_iff_iff]
    simpa using he
  · intro i hi
    rw [List.getLast?_eq_getElem?, lenB] at hi
    rw [(rkB_of_get hi).2, Bool.eq_iff_iff]
    simpa using he'
  · intro i hi hno
    have ha := rkA_lt hi
    have hb := rkB_lt hi
    have h1 := iS i hi
    unfold spin at h1
    cases hti : t i
    · simp only [hti, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases a1 : MV.u (T.rkA i) ∈ S <;> by_cases a2 : MV.v (T.rkB i) ∈ S
      · simp [a1, a2] at h1
      · simp [a1, a2]
      · simp [a1, a2]
      · exfalso
        obtain ⟨J, hJ, K, b1, -, b3⟩ := adj _ (by simp; omega) _ (by simp; omega)
          (Or.inl (PArc.spoke i hi hti)) a1 a2
        exact hno J hJ ((b3.2.2.1 i hi).1.mp b1)
    · simp only [hti, ↓reduceIte] at h1
      have d1 : MV.u (T.rkA i) ∉ S → MV.w i ∉ S → False := by
        intro a1 a2
        obtain ⟨J, hJ, K, b1, -, b3⟩ := adj _ (by simp; omega) _ (by simp [hi, hti])
          (Or.inl (PArc.spokeA i hi hti)) a1 a2
        exact hno J hJ ((b3.2.2.1 i hi).1.mp b1)
      have d2 : MV.w i ∉ S → MV.v (T.rkB i) ∉ S → False := by
        intro a1 a2
        obtain ⟨J, hJ, K, -, b1, b3⟩ := adj _ (by simp [hi, hti]) _ (by simp; omega)
          (Or.inl (PArc.spokeB i hi hti)) a1 a2
        exact hno J hJ ((b3.2.2.1 i hi).2.1.mp b1)
      by_cases a1 : MV.u (T.rkA i) ∈ S <;> by_cases a2 : MV.v (T.rkB i) ∈ S <;>
        by_cases a3 : MV.w i ∈ S <;> simp_all

end Four
end SignedPermutationSnarks
end GraphPuzzles
