module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.FifteenBasic
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 4.2 and the last rule of Section 4.3: one row

A row is given by an injective position function `f` onto the positions `0, …, n - 1`.
`row_count`: the sum of the widths of the gaps of a group compared with the number of unplaced
labels of the group. `row_gap`: the labels in a gap.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace STests

open Search

variable {n : ℕ}

/-! ### The width class -/

theorem cls_le (m : ℕ) : cls m ≤ m := by unfold cls; split_ifs <;> omega

theorem cls_mod (m : ℕ) : cls m % 2 = m % 2 := by unfold cls; split_ifs <;> omega

theorem cls_eq {m : ℕ} (h : cls m < 2) : cls m = m := by
  unfold cls at h ⊢; split_ifs at h ⊢ <;> omega

/-! ### Counting the labels of a group -/

/-- The sum of the widths of a group, the number of its unplaced labels, and the wide gaps. -/
def Cmp (g : ℕ) (l : List Gap) (N : ℕ) : Prop :=
  wsum g l ≤ N ∧ wsum g l % 2 = N % 2 ∧ (wide g l = false → wsum g l = N)

theorem cmp_nil (g : ℕ) : Cmp g [] 0 := ⟨le_rfl, rfl, fun _ ↦ rfl⟩

theorem cmp_cons {g : ℕ} {u : Gap} {l : List Gap} {m N : ℕ} (hw : u.w = cls m)
    (h : Cmp g l N) : Cmp g (u :: l) ((if u.g = g then m else 0) + N) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := cls_le m
  have e2 := cls_mod m
  by_cases hg : u.g = g
  · have hs : wsum g (u :: l) = u.w + wsum g l := by simp [wsum, hg]
    have hd : wide g (u :: l) = (Nat.ble 2 u.w || wide g l) := by simp [wide, hg]
    simp only [Cmp, hs, hd, hg, ↓reduceIte]
    refine ⟨by omega, by omega, fun h ↦ ?_⟩
    rw [Bool.or_eq_false_iff] at h
    have h4 : ¬ 2 ≤ u.w := fun h' ↦ by rw [Nat.ble_eq_true_of_le h'] at h; simp at h
    have := cls_eq (m := m) (by omega)
    have := h3 h.2
    omega
  · have hs : wsum g (u :: l) = wsum g l := by simp [wsum, hg]
    have hd : wide g (u :: l) = wide g l := by simp [wide, hg]
    simp only [Cmp, hs, hd, hg, ↓reduceIte, Nat.zero_add]
    exact ⟨h1, h2, h3⟩

theorem card_between {f : Fin n → ℕ} (hf : Function.Injective f) (hs : ∀ k < n, ∃ x, f x = k)
    {a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun x ↦ a < f x ∧ f x < b).card = b - a - 1 := by
  rw [← Finset.card_image_of_injective _ hf, ← Nat.card_Ioo]
  congr 1
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hk
    obtain ⟨x, rfl⟩ := hs k (by omega)
    exact ⟨x, hk, rfl⟩

theorem fits_lt {f : ℕ → ℕ} : ∀ {l : List Gap} {u : Gap}, RowFits n f (u :: l) →
    ∀ v ∈ l, f u.lab < f v.lab
  | [], _, _, _, hv => by simp at hv
  | y :: l, u, h, v, hv => by
    obtain ⟨h1, -, h3⟩ := h
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h1
    · exact h1.trans (fits_lt h3 v hv)

open Classical in
/-- The unplaced labels of the group `g` at positions after `a`. -/
noncomputable def later (f : Fin n → ℕ) (p : ℕ → Fin n) (k : ℕ) (γ : Fin n → ℕ) (a g : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun x ↦ Unplaced p k x ∧ a < f x ∧ γ x = g

/-- The labels in the first gap: all have the group of the gap. -/
theorem later_split {f : Fin n → ℕ} (hf : Function.Injective f) (hs : ∀ k < n, ∃ x, f x = k)
    {p : ℕ → Fin n} {k : ℕ} {γ : Fin n → ℕ} {a b c g : ℕ} (hb : b ≤ n) (hab : a < b)
    (hu : ∀ x, a < f x → f x < b → Unplaced p k x ∧ γ x = c)
    (hn : ∀ x, Unplaced p k x → f x ≠ b) :
    (later f p k γ a g).card = (if c = g then b - a - 1 else 0) + (later f p k γ b g).card := by
  have h1 : (later f p k γ a g).card =
      ((later f p k γ a g).filter fun x ↦ f x < b).card +
        ((later f p k γ a g).filter fun x ↦ ¬ f x < b).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h2 : ((later f p k γ a g).filter fun x ↦ ¬ f x < b) = later f p k γ b g := by
    ext x
    simp only [later, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, -, h⟩, h'⟩
      have := hn x hx
      exact ⟨hx, by omega, h⟩
    · rintro ⟨hx, h, h'⟩
      exact ⟨⟨hx, by omega, h'⟩, by omega⟩
  rw [h1, h2]
  congr 1
  split_ifs with hg
  · rw [← card_between hf hs hb]
    congr 1
    ext x
    simp only [later, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨(hu x h h').1, h, (hu x h h').2.trans hg⟩, h'⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [later, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hg ((hu x hx.1.2.1 hx.2).2.symm.trans hx.1.2.2)

theorem count_from {f : Fin n → ℕ} (hf : Function.Injective f) (hlt : ∀ x, f x < n)
    (hs : ∀ k < n, ∃ x, f x = k) {p : ℕ → Fin n} {k : ℕ} {γ : Fin n → ℕ} (g : ℕ) :
    ∀ (l : List Gap) (u : Gap), RowFits n (fun i ↦ f (p i)) (u :: l) →
      (∀ v ∈ u :: l, v.lab < k) →
      (∀ i < k, f (p u.lab) ≤ f (p i) → ∃ v ∈ u :: l, v.lab = i) →
      (∀ x, Unplaced p k x → ∀ v ∈ u :: l, f (p v.lab) < f x →
        (∀ w ∈ u :: l, f (p w.lab) < f x → f (p w.lab) ≤ f (p v.lab)) → γ x = v.g) →
      Cmp g (u :: l) (later f p k γ (f (p u.lab)) g).card
  | [], u, h, _, h2, h3 => by
    have h0 : (later f p k γ n g).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [later, Finset.mem_filter] at hx
      have := hlt x
      omega
    rw [later_split (c := u.g) hf hs le_rfl (hlt _) (fun x hx _ ↦ ?_) (fun x _ ↦ (hlt x).ne), h0]
    · refine cmp_cons ?_ (cmp_nil g)
      have : u.w = cls (n - f (p u.lab) - 1) := h
      exact this
    · have hx' : Unplaced p k x := by
        rintro i hi rfl
        obtain ⟨v, hv, rfl⟩ := h2 i hi hx.le
        simp only [List.mem_singleton] at hv
        subst hv
        exact lt_irrefl _ hx
      exact ⟨hx', h3 x hx' u (by simp) hx (by simp)⟩
  | v :: l, u, h, h1, h2, h3 => by
    have hlu := fits_lt h
    have huv : f (p u.lab) < f (p v.lab) := h.1
    have hlv := fits_lt h.2.2
    have hge : ∀ w ∈ v :: l, f (p v.lab) ≤ f (p w.lab) := by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact le_rfl
      · exact (hlv w hw).le
    have ih := count_from hf hlt hs (γ := γ) g l v h.2.2
      (fun w hw ↦ h1 w (List.mem_cons_of_mem _ hw))
      (fun i hi hle ↦ by
        obtain ⟨w, hw, rfl⟩ := h2 i hi (huv.le.trans hle)
        rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · exact ⟨w, hw, rfl⟩)
      (fun x hx w hw hwx hm ↦ h3 x hx w (List.mem_cons_of_mem _ hw) hwx fun w' hw' hwx' ↦ by
        rcases List.mem_cons.1 hw' with rfl | hw'
        · exact (hlu w hw).le
        · exact hm w' hw' hwx')
    rw [later_split (c := u.g) hf hs (hlt (p v.lab)).le huv (fun x hx hxv ↦ ?_)
      (fun x hx e ↦ hx v.lab (h1 v (by simp)) (hf e.symm))]
    · exact cmp_cons h.2.1 ih
    · have hx' : Unplaced p k x := by
        rintro i hi rfl
        obtain ⟨w, hw, rfl⟩ := h2 i hi hx.le
        rcases List.mem_cons.1 hw with rfl | hw
        · exact lt_irrefl _ hx
        · have := hge w hw
          omega
      refine ⟨hx', h3 x hx' u (by simp) hx fun w hw hwx ↦ ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact le_rfl
      · have := hge w hw
        omega

open Classical in
/-- The number of unplaced labels of the group `g`. -/
noncomputable def groupCount (p : ℕ → Fin n) (k : ℕ) (γ : Fin n → ℕ) (g : ℕ) : ℕ :=
  (Finset.univ.filter fun x ↦ Unplaced p k x ∧ γ x = g).card

theorem row_count {f : Fin n → ℕ} (hf : Function.Injective f) (hlt : ∀ x, f x < n)
    (hs : ∀ k < n, ∃ x, f x = k) {p : ℕ → Fin n} {k : ℕ} {γ : Fin n → ℕ} {l : List Gap}
    (h0 : f (p 0) = 0) (hc : RowCore f p k l) (hg : RowGroup f p k γ l) (g : ℕ) :
    Cmp g l (groupCount p k γ g) := by
  obtain ⟨h1, h2, h3⟩ := hc
  match l, h1, h2, h3, hg with
  | u :: l, h1, h2, h3, hg =>
    have hu : u.lab = 0 := by simpa using h1
    have hm : ∀ i, (∃ v ∈ u :: l, v.lab = i) ↔ i < k := fun i ↦ by
      rw [← List.mem_range, ← h2.mem_iff, List.mem_map]
    have h := count_from hf hlt hs (γ := γ) g l u h3 (fun v hv ↦ (hm _).1 ⟨v, hv, rfl⟩)
      (fun i hi _ ↦ (hm i).2 hi) (fun x hx v hv hvx hmax ↦ hg x hx v ⟨hv, hvx, hmax⟩)
    have e : (later f p k γ (f (p u.lab)) g).card = groupCount p k γ g := by
      unfold groupCount
      congr 1
      ext x
      simp only [later, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
      have : f x ≠ 0 := fun hx ↦ h.1 0 ((hm 0).1 ⟨u, by simp, hu⟩) (hf (h0.trans hx.symm))
      rw [hu, h0]
      omega
    rwa [e] at h

/-! ### The labels in a gap -/

/-- A gap with `m` slots ends at the next label of the row or at the end. -/
theorem fits_gap {f : ℕ → ℕ} (hlt : ∀ i, f i < n) : ∀ {l : List Gap}, RowFits n f l →
    ∀ u ∈ l, ∃ m, u.w = cls m ∧ f u.lab + m + 1 ≤ n ∧
      ∀ v ∈ l, f v.lab ≤ f u.lab ∨ f u.lab + m + 1 ≤ f v.lab
  | [], _, u, hu => by simp at hu
  | [x], h, u, hu => by
    simp only [List.mem_singleton] at hu
    subst hu
    have := hlt u.lab
    exact ⟨_, h, by omega, by simp⟩
  | x :: y :: l, h, u, hu => by
    have hx := fits_lt h
    have hy := fits_lt h.2.2
    rcases List.mem_cons.1 hu with rfl | hu'
    · have := hlt y.lab
      have h1 := h.1
      refine ⟨_, h.2.1, by omega, fun v hv ↦ ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl le_rfl
      · rcases List.mem_cons.1 hv with rfl | hv
        · right; omega
        · have := hy v hv
          right; omega
    · obtain ⟨m, h1, h2, h3⟩ := fits_gap hlt h.2.2 u hu'
      refine ⟨m, h1, h2, fun v hv ↦ ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl (hx u hu').le
      · exact h3 v hv

/-- Every parity of `pars u.w` is the parity of the distance of an unplaced label in the gap. -/
theorem row_gap {f : Fin n → ℕ} (hlt : ∀ x, f x < n) (hs : ∀ k < n, ∃ x, f x = k)
    {p : ℕ → Fin n} {k : ℕ} {l : List Gap} (hc : RowCore f p k l) {u : Gap} (hu : u ∈ l)
    (hw : u.w ≠ 0) {q : ℕ} (hq : q ∈ pars u.w) :
    ∃ x, Unplaced p k x ∧ InGap f p l u x ∧ (f x - f (p u.lab)) % 2 = q := by
  obtain ⟨-, h2, h3⟩ := hc
  obtain ⟨m, hm, hmn, hv⟩ := fits_gap (fun i ↦ hlt (p i)) h3 u hu
  have key : ∀ d, 1 ≤ d → d ≤ m → d % 2 = q →
      ∃ x, Unplaced p k x ∧ InGap f p l u x ∧ (f x - f (p u.lab)) % 2 = q := by
    intro d hd hdm hdq
    obtain ⟨x, hx⟩ := hs (f (p u.lab) + d) (by omega)
    refine ⟨x, ?_, ⟨hu, by omega, fun v hv' hvx ↦ ?_⟩, by rw [hx]; omega⟩
    · rintro i hi rfl
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 (h2.mem_iff.2 (List.mem_range.2 hi))
      have := hv v hv'
      omega
    · have := hv v hv'
      omega
  have h1 := cls_le m
  unfold pars at hq
  split_ifs at hq with h
  · simp only [List.mem_singleton] at hq
    exact key 1 le_rfl (by omega) hq.symm
  · simp only [beq_iff_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · exact key 1 le_rfl (by omega) hq.symm
    · exact key 2 (by omega) (by omega) hq.symm

/-- The entries of a point that describes an unplaced label in the gap `u`. -/
theorem desc_gap {f : Fin n → ℕ} (hf : Function.Injective f) {p : ℕ → Fin n} {k : ℕ}
    (hp : ∀ i < k, ∀ j < k, p i = p j → i = j) {l : List Gap} (hc : RowCore f p k l) {u : Gap}
    {x : Fin n} (hx : Unplaced p k x) (hg : InGap f p l u x) {q c la w d : ℕ}
    (h : DescRow f p k l x q c la w d) : la = u.lab ∧ d = (f x - f (p u.lab)) % 2 := by
  rcases h.2 with ⟨⟨i, hi, e⟩, -⟩ | ⟨-, -, v, hv, rfl, -, rfl⟩
  · exact absurd e (hx i hi)
  · have hk : ∀ w ∈ l, w.lab < k := fun w hw ↦
      List.mem_range.1 (hc.2.1.mem_iff.1 (List.mem_map_of_mem hw))
    have e := le_antisymm (hg.2.2 v hv.1 hv.2.1) (hv.2.2 u hg.1 hg.2.1)
    have e' := hp _ (hk v hv.1) _ (hk u hg.1) (hf e)
    rw [e']
    exact ⟨rfl, rfl⟩

end STests
end PfaffianPermutation
end GraphPuzzles
