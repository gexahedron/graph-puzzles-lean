module

public import GraphPuzzles.FrankPermutation.JBlockBasic
public import GraphPuzzles.PfaffianPermutation.BridgeMain

@[expose] public section

/-!
# Common intervals splitting the even block, and the reduced graph

Lemmas 13.4 and 13.5 of *Graph Puzzles IV.9*. The block occupies the last positions of both rims,
those not less than `k`. The colourings are described rim by rim: the colours `f` of the rim
edges and `sc` of the spokes, both indexed by the positions of the rim.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JBlock

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {n : ℕ}

/-- The colours at the vertices of one rim are distinct: `f i` is the colour of the rim edge from
the position `i` to the next one, `sc i` that of the spoke at the position `i`. -/
def RimOK (f sc : Fin n → Fin 3) : Prop :=
  ∀ i, f i ≠ f (finRotate n i) ∧ f i ≠ sc i ∧ f i ≠ sc (finRotate n i)

/-- Two rims with the same colours of the spokes give a colouring of the graph. -/
theorem colourable_of_rims (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)} {fA fB z : Fin n → Fin 3}
    (hA : RimOK fA z) (hB : RimOK fB fun i ↦ z (π.symm i)) : IsColourable (permGraph π) := by
  refine PfaffianPermutation.Bridge.taitOfColourableStatement n π hn
    ⟨Sum.elim (fun x ↦ if x.1 then fB x.2 else fA x.2) z, Tait.isColouring_of ?_⟩
  rintro ⟨b, i⟩
  cases b
  · exact hA i
  · exact hB i

/-! ### Intervals splitting the block -/

/-- The positions of the block. -/
def tail (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i ↦ k ≤ i.val

theorem mem_tail {k : ℕ} {i : Fin n} : i ∈ tail n k ↔ k ≤ i.val := by simp [tail]

/-- The interval `J` splits the block and its complement. -/
def Splits (k : ℕ) (J : Finset (Fin n)) : Prop :=
  (∃ i ∈ J, k ≤ i.val) ∧ (∃ i ∉ J, k ≤ i.val) ∧ (∃ i ∈ J, i.val < k) ∧ ∃ i ∉ J, i.val < k

/-- An interval splitting the block and its complement cuts the block at one place. -/
theorem split_point {k : ℕ} {J : Finset (Fin n)} (hJ : IsInterval J) (h : Splits k J) :
    ∃ p, k < p ∧ p < n ∧ ((∀ i : Fin n, k ≤ i.val → (i ∈ J ↔ i.val < p)) ∨
      ∀ i : Fin n, k ≤ i.val → (i ∈ J ↔ p ≤ i.val)) := by
  obtain ⟨s, l, h0, hl, hJ⟩ := hJ
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, d, hd, hd'⟩ := h
  rw [hJ, off_eq] at ha hb hc hd
  have := s.isLt
  have := a.isLt
  have := b.isLt
  by_cases hs : s.val < k
  · refine ⟨s.val + l, ?_, ?_, .inl fun i hi ↦ ?_⟩
    · split_ifs at * <;> omega
    · split_ifs at * <;> omega
    · have := i.isLt
      rw [hJ, off_eq]
      split_ifs <;> omega
  · refine ⟨s.val, ?_, s.isLt, .inr fun i hi ↦ ?_⟩
    · split_ifs at * <;> omega
    · have := i.isLt
      rw [hJ, off_eq]
      split_ifs at * <;> omega

theorem interval_block {a b : ℕ} (hab : a < b) (hb : b ≤ n) (ha : 0 < a) {J : Finset (Fin n)}
    (h : ∀ i : Fin n, i ∈ J ↔ a ≤ i.val ∧ i.val < b) : IsInterval J ∧ J.card = b - a := by
  have h1 : ∀ i, i ∈ J ↔ off ⟨a, by omega⟩ i < b - a := by
    intro i
    have := i.isLt
    rw [h, off_eq]
    change _ ↔ (if a ≤ i.val then i.val - a else i.val + n - a) < b - a
    split_ifs <;> omega
  exact ⟨⟨⟨a, by omega⟩, b - a, by omega, by omega, h1⟩, card_interval (by omega) h1⟩

theorem interval_inter {k : ℕ} (hk : 0 < k) {J : Finset (Fin n)} (hJ : IsInterval J)
    (h : Splits k J) : IsInterval (J ∩ tail n k) := by
  obtain ⟨p, h1, h2, h3 | h3⟩ := split_point hJ h
  · refine (interval_block h1 h2.le hk fun i ↦ ?_).1
    rw [Finset.mem_inter, mem_tail]
    have := h3 i
    tauto
  · refine (interval_block h2 le_rfl (by omega) fun i ↦ ?_).1
    rw [Finset.mem_inter, mem_tail]
    have := h3 i
    have := i.isLt
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨(h3 i h5).1 h4, i.isLt⟩
    · rintro ⟨h4, -⟩
      exact ⟨(h3 i (by omega)).2 h4, by omega⟩

theorem Splits.compl {k : ℕ} {J : Finset (Fin n)} (h : Splits k J) : Splits k Jᶜ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Splits
  simp only [Finset.mem_compl, not_not]
  exact ⟨h2, h1, h4, h3⟩

/-! ### The odd case -/

/-- The colour of the spokes of the three intervals: the complement of the block, the part of the
block in `J`, the other part. -/
def zone (k : ℕ) (J : Finset (Fin n)) (i : Fin n) : Fin 3 :=
  if i.val < k then 0 else if i ∈ J then 1 else 2

/-- A rim that consists of three intervals of odd length, `x` and `y` being the colours of the
spokes of the second and of the third one. -/
theorem rim_three {k p : ℕ} (hk : k % 2 = 1) (hp : p % 2 = 0) (hn : n % 2 = 1) (hkp : k < p)
    (hpn : p < n) {x y : Fin 3} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    RimOK (n := n) (fun i ↦ if i.val < k then (if i.val % 2 = 0 then y else x)
      else if i.val < p then (if i.val % 2 = 0 then y else 0)
      else if i.val % 2 = 0 then x else 0)
      fun i ↦ if i.val < k then 0 else if i.val < p then x else y := by
  intro i
  have hi := i.isLt
  simp only [Tait.rotate_val]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;>
    first
    | assumption
    | exact Ne.symm ‹_›
    | omega

theorem rim_odd {k : ℕ} (hk : k % 2 = 1) (hn : n % 2 = 1) {J : Finset (Fin n)}
    (hJ : IsInterval J) (h : Splits k J) (ho : (J ∩ tail n k).card % 2 = 1) :
    ∃ f, RimOK f (zone k J) := by
  obtain ⟨p, h1, h2, h3 | h3⟩ := split_point hJ h
  · have hc := (interval_block (J := J ∩ tail n k) h1 h2.le (by omega) fun i ↦ by
      rw [Finset.mem_inter, mem_tail]
      have := h3 i
      tauto).2
    have h4 := rim_three hk (p := p) (by omega) hn h1 h2 (x := 1) (y := 2) (by decide)
      (by decide) (by decide)
    have h5 : zone k J = fun i ↦ if i.val < k then 0 else if i.val < p then 1 else 2 := by
      funext i
      unfold zone
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceIte]
      · simp only [hi, h3 i (by omega), ↓reduceIte]
    rw [h5]
    exact ⟨_, h4⟩
  · have hc := (interval_block (J := J ∩ tail n k) h2 le_rfl (by omega) fun i ↦ by
      rw [Finset.mem_inter, mem_tail]
      constructor
      · rintro ⟨h4, h5⟩
        exact ⟨(h3 i h5).1 h4, i.isLt⟩
      · rintro ⟨h4, -⟩
        exact ⟨(h3 i (by omega)).2 h4, by omega⟩).2
    have h4 := rim_three hk (p := p) (by omega) hn h1 h2 (x := 2) (y := 1) (by decide)
      (by decide) (by decide)
    have h5 : zone k J = fun i ↦ if i.val < k then 0 else if i.val < p then 2 else 1 := by
      funext i
      unfold zone
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceIte]
      · simp only [hi, h3 i (by omega), ↓reduceIte]
        split_ifs <;> first | rfl | omega
    rw [h5]
    exact ⟨_, h4⟩

/-! ### The arrangement with the block at the end -/

variable {k m : ℕ} {π : Equiv.Perm (Fin (k + m))} {ρ : Equiv.Perm (Fin k)}

theorem Reduces.symm (h : Reduces π ρ) (q : Fin k) :
    π.symm (Fin.castAdd m q) = Fin.castAdd m (ρ.symm q) := by
  rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]

theorem Reduces.lt_iff (h : Reduces π ρ) (i : Fin (k + m)) : (π i).val < k ↔ i.val < k := by
  constructor
  · intro hi
    have h1 := Reduces.symm h ⟨(π i).val, hi⟩
    have h2 : Fin.castAdd m ⟨(π i).val, hi⟩ = π i := Fin.ext rfl
    rw [h2, Equiv.symm_apply_apply] at h1
    rw [h1]
    exact (ρ.symm _).isLt
  · intro hi
    have h1 := h ⟨i.val, hi⟩
    have h2 : Fin.castAdd m ⟨i.val, hi⟩ = i := Fin.ext rfl
    rw [h2] at h1
    rw [h1]
    exact (ρ _).isLt

theorem Reduces.splits (h : Reduces π ρ) {I : Finset (Fin (k + m))} (hI : Splits k I) :
    Splits k (I.image π) := by
  have hm : ∀ i, π i ∈ I.image π ↔ i ∈ I := by simp
  have hle : ∀ i, k ≤ (π i).val ↔ k ≤ i.val := fun i ↦ by
    rw [← not_lt, ← not_lt, Reduces.lt_iff h]
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, d, hd, hd'⟩ := hI
  exact ⟨⟨π a, (hm a).2 ha, (hle a).2 ha'⟩, ⟨π b, fun h ↦ hb ((hm b).1 h), (hle b).2 hb'⟩,
    ⟨π c, (hm c).2 hc, (Reduces.lt_iff h c).2 hc'⟩,
    π d, fun h ↦ hd ((hm d).1 h), (Reduces.lt_iff h d).2 hd'⟩

theorem Reduces.image_tail (h : Reduces π ρ) (I : Finset (Fin (k + m))) :
    (I ∩ tail (k + m) k).image π = I.image π ∩ tail (k + m) k := by
  ext j
  obtain ⟨i, rfl⟩ := π.surjective j
  have := Reduces.lt_iff h i
  simp only [Finset.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, Finset.mem_inter,
    mem_tail]
  refine and_congr_right fun _ ↦ ?_
  omega

theorem Reduces.common (h : Reduces π ρ) (hk : 0 < k) {I : Finset (Fin (k + m))}
    (hI : CommonInterval π I) (hs : Splits k I) : CommonInterval π (I ∩ tail (k + m) k) :=
  ⟨interval_inter hk hI.1 hs, by
    rw [Reduces.image_tail h]
    exact interval_inter hk hI.2 (Reduces.splits h hs)⟩

theorem card_tail : (tail (k + m) k).card = m := by
  have h1 : tail (k + m) k = Finset.univ.image (Fin.natAdd k) := by
    ext i
    rw [mem_tail, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
    · rintro ⟨j, -, rfl⟩
      simp
  rw [h1, Finset.card_image_of_injective _ (Fin.natAdd_injective m k), Finset.card_univ,
    Fintype.card_fin]

/-- Lemma 13.4 (`jt:lem:nosplit`). -/
theorem noSplit : NoSplitStatement := by
  intro k m π ρ hB hR I hI _ _ hs
  obtain ⟨h4, h2, h5, -, hmin⟩ := hB.min
  have hodd := hB.odd
  replace hs : Splits k I := hs
  have hk : 0 < k := by omega
  have h1 := Reduces.common hR hk hI hs
  have h1' := Reduces.common hR hk (common_compl hI) hs.compl
  have hsum : (I ∩ tail (k + m) k).card + (Iᶜ ∩ tail (k + m) k).card = m := by
    have := Finset.card_inter_add_card_sdiff (tail (k + m) k) I
    rw [card_tail] at this
    rw [Finset.inter_comm I, Finset.inter_comm Iᶜ, ← Finset.sdiff_eq_inter_compl]
    exact this
  have hpos : ∀ {J}, Splits k J → 0 < (J ∩ tail (k + m) k).card := by
    rintro J ⟨⟨a, ha, ha'⟩, -⟩
    exact Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨ha, mem_tail.2 ha'⟩⟩
  have hp := hpos hs
  have hp' := hpos hs.compl
  by_cases he : (I ∩ tail (k + m) k).card % 2 = 0
  · have := card_ne hB.adj h1
    have := hmin _ h1 he (by omega) (by omega)
    omega
  · refine hB.snark ?_
    obtain ⟨fA, hA⟩ := rim_odd (by omega) hodd hI.1 hs (by omega)
    obtain ⟨fB, hB'⟩ := rim_odd (by omega) hodd hI.2 (Reduces.splits hR hs) (by
      rw [← Reduces.image_tail hR, Finset.card_image_of_injective _ π.injective]
      omega)
    refine colourable_of_rims (by omega) hA (fB := fB) ?_
    convert hB' using 1
    funext i
    obtain ⟨j, rfl⟩ := π.surjective i
    unfold zone
    simp only [Equiv.symm_apply_apply, Reduces.lt_iff hR, Finset.mem_image,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

/-! ### The reduced graph -/

theorem exists_third : ∀ x y : Fin 3, ∃ z, z ≠ x ∧ z ≠ y := by decide

theorem rotate_mk {v : ℕ} (h : v < k) :
    (finRotate k ⟨v, h⟩).val = if v + 1 = k then 0 else v + 1 := Tait.rotate_val _

/-- The colouring of a rim of the reduced graph extends through the block. -/
theorem rim_extend (hk : 2 ≤ k) (hm : 0 < m) (hm2 : m % 2 = 0) {f g : Fin k → Fin 3}
    (h : RimOK f g) {σ : Fin 3} (hσ : σ ≠ f ⟨k - 1, by omega⟩) {G : Fin (k + m) → Fin 3}
    (hG : ∀ i, G (Fin.castAdd m i) = g i) (hG' : ∀ i, k ≤ i.val → G i = σ) :
    ∃ F, RimOK F G := by
  obtain ⟨τ, h1, h2⟩ : ∃ τ, τ ≠ f ⟨k - 1, by omega⟩ ∧ τ ≠ σ := exists_third _ _
  set c := f ⟨k - 1, by omega⟩ with hc
  have hGlt : ∀ (i : Fin (k + m)) (hi : i.val < k), G i = g ⟨i.val, hi⟩ := fun i hi ↦
    hG ⟨i.val, hi⟩
  refine ⟨fun i ↦ if hi : i.val < k then f ⟨i.val, hi⟩ else
    if (i.val - k) % 2 = 0 then τ else c, fun i ↦ ?_⟩
  have hi := i.isLt
  have hr := Tait.rotate_val i
  by_cases h3 : i.val + 1 < k
  · have h4 : i.val < k := by omega
    have h5 : (finRotate (k + m) i).val < k := by rw [hr]; split_ifs <;> omega
    have h6 : (⟨(finRotate (k + m) i).val, h5⟩ : Fin k) = finRotate k ⟨i.val, h4⟩ := by
      apply Fin.ext
      change (finRotate (k + m) i).val = _
      rw [hr, rotate_mk]
      split_ifs <;> omega
    simp only [h4, h5, ↓reduceDIte, hGlt i h4, hGlt _ h5, h6]
    exact h _
  by_cases h4 : i.val < k
  · have h5 : ¬ (finRotate (k + m) i).val < k := by rw [hr]; split_ifs <;> omega
    have h6 : ((finRotate (k + m) i).val - k) % 2 = 0 := by rw [hr]; split_ifs <;> omega
    have h7 : (⟨i.val, h4⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp only; omega)
    simp only [h4, h5, h6, ↓reduceDIte, ↓reduceIte, hGlt i h4, hG' _ (not_lt.1 h5), h7, ← hc]
    exact ⟨h1.symm, (h _).2.1, hσ.symm⟩
  by_cases h5 : i.val + 1 = k + m
  · have h6 : (finRotate (k + m) i).val < k := by rw [hr]; split_ifs; omega
    have h7 : (i.val - k) % 2 ≠ 0 := by omega
    have h8 : (⟨(finRotate (k + m) i).val, h6⟩ : Fin k) = finRotate k ⟨k - 1, by omega⟩ := by
      apply Fin.ext
      change (finRotate (k + m) i).val = _
      rw [hr, rotate_mk]
      split_ifs <;> omega
    simp only [h4, h6, h7, ↓reduceDIte, ↓reduceIte, hG' i (not_lt.1 h4), hGlt _ h6, h8]
    exact ⟨(h _).1, hσ.symm, (h _).2.2⟩
  · have h6 : ¬ (finRotate (k + m) i).val < k := by rw [hr]; split_ifs; omega
    have h7 : (finRotate (k + m) i).val = i.val + 1 := by rw [hr]; split_ifs; rfl
    simp only [h4, h6, ↓reduceDIte, hG' i (not_lt.1 h4), hG' _ (not_lt.1 h6)]
    rw [h7]
    split_ifs <;> omega

/-- An edge colouring of the model, rim by rim. -/
theorem rims_of_colouring (hk : 2 ≤ k) {c : PEdge k → Fin 3}
    (hc : IsEdgeColouring (permGraph ρ) c) :
    RimOK (fun i ↦ c (.inl (false, i))) (fun i ↦ c (.inr i)) ∧
      RimOK (fun i ↦ c (.inl (true, i))) fun i ↦ c (.inr (ρ.symm i)) := by
  have hne : ∀ i : Fin k, i ≠ finRotate k i := by
    intro i hi
    have := congrArg Fin.val hi
    rw [Tait.rotate_val] at this
    split_ifs at this <;> omega
  have hrim : ∀ b i, c (.inl (b, i)) ≠ c (.inl (b, finRotate k i)) := fun b i ↦
    hc _ _ (fun h ↦ hne i (Prod.ext_iff.1 (Sum.inl_injective h)).2) 1 0 rfl
  refine ⟨fun i ↦ ⟨hrim _ i, hc _ _ (by simp) 0 0 rfl, hc _ _ (by simp) 1 0 rfl⟩,
    fun i ↦ ⟨hrim _ i, hc _ _ (by simp) 0 1 ?_, hc _ _ (by simp) 1 1 ?_⟩⟩
  · change (true, i) = (true, ρ (ρ.symm i))
    rw [Equiv.apply_symm_apply]
  · change (true, finRotate k i) = (true, ρ (ρ.symm (finRotate k i)))
    rw [Equiv.apply_symm_apply]

/-- Lemma 13.5 (`jt:lem:H`). -/
theorem reducedSnark : ReducedSnarkStatement := by
  rintro k m π ρ hB hR ⟨c, hc⟩
  obtain ⟨h4, h2, h5, -, -⟩ := hB.min
  have hk : 2 ≤ k := by omega
  obtain ⟨hA, hB'⟩ := rims_of_colouring hk hc
  obtain ⟨σ, h1, h1'⟩ : ∃ σ, σ ≠ c (.inl (false, ⟨k - 1, by omega⟩)) ∧
      σ ≠ c (.inl (true, ⟨k - 1, by omega⟩)) := exists_third _ _
  let z : Fin (k + m) → Fin 3 := fun i ↦ if hi : i.val < k then c (.inr ⟨i.val, hi⟩) else σ
  have hz : ∀ i : Fin k, z (Fin.castAdd m i) = c (.inr i) := fun i ↦ by
    simp only [z, Fin.val_castAdd, i.isLt, ↓reduceDIte]
  have hz' : ∀ i, k ≤ i.val → z i = σ := fun i hi ↦ by
    simp only [z, not_lt.2 hi, ↓reduceDIte]
  obtain ⟨fA, hfA⟩ := rim_extend hk (by omega) h2 hA h1 hz hz'
  obtain ⟨fB, hfB⟩ := rim_extend hk (by omega) h2 hB' h1' (G := fun i ↦ z (π.symm i))
    (fun i ↦ by rw [Reduces.symm hR, hz]) fun i hi ↦ hz' _ (by
      have := Reduces.lt_iff hR (π.symm i)
      rw [Equiv.apply_symm_apply] at this
      omega)
  exact hB.snark (colourable_of_rims (by omega) hfA hfB)

end JBlock
end FrankPermutation
end GraphPuzzles
