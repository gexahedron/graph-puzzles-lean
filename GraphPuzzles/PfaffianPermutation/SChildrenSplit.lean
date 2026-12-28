module

public import GraphPuzzles.PfaffianPermutation.SChildrenPlace
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree

@[expose] public section

/-!
# Step (R3) on one row: the distribution of the gaps of a group

Given a two-colouring `h` of the labels, constant on the gaps of the group `g`, the gaps of the
group on the side `false`, other than the gap `u`, get the new group number `k`. The resulting row
is `recol d k l`. It is a member of `regroup` and represents the same row.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SChildren

open BergeFulkersonPermutation Search
open Cover (finRotate_eq_sh sh_off sh_sh)

variable {n : ℕ}

/-- The gap `v` gets the group number `x` if `d v`. -/
def recolOne (d : Gap → Bool) (x : ℕ) (v : Gap) : Gap := if d v then ⟨v.lab, v.w, x⟩ else v

/-- The gaps with `d` get the group number `x`. -/
def recol (d : Gap → Bool) (x : ℕ) (l : List Gap) : List Gap := l.map (recolOne d x)

theorem recolOne_lab (d : Gap → Bool) (x : ℕ) (v : Gap) : (recolOne d x v).lab = v.lab := by
  unfold recolOne; split_ifs <;> rfl

theorem recolOne_w (d : Gap → Bool) (x : ℕ) (v : Gap) : (recolOne d x v).w = v.w := by
  unfold recolOne; split_ifs <;> rfl

theorem mem_regroup {d : Gap → Bool} {a g x : ℕ} : ∀ {l : List Gap},
    (∀ v ∈ l, d v = true → v.lab ≠ a ∧ v.w ≠ 0 ∧ v.g = g) → recol d x l ∈ regroup a g x l
  | [], _ => by simp [recol, regroup]
  | y :: r, h => by
    have ih := mem_regroup (d := d) (a := a) (g := g) (x := x) (l := r)
      fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    have e : recol d x (y :: r) = recolOne d x y :: recol d x r := rfl
    rw [e]
    unfold regroup
    cases hd : d y with
    | true =>
      obtain ⟨h1, h2, h3⟩ := h y (by simp) hd
      have hc : (y.lab != a && y.w != 0 && y.g == g) = true := by simp [h1, h2, h3]
      simp only [hc, ↓reduceIte, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, by simp [recolOne, hd]⟩
    | false =>
      have e' : recolOne d x y = y := by simp [recolOne, hd]
      rw [e']
      simp only
      split_ifs
      · exact List.mem_append_left _ (List.mem_map_of_mem ih)
      · exact List.mem_map_of_mem ih

theorem recol_fits {F : ℕ → ℕ} {d : Gap → Bool} {x : ℕ} : ∀ {l : List Gap}, RowFits n F l →
    RowFits n F (recol d x l)
  | [], _ => trivial
  | [y], h => by
    simp only [recol, List.map_cons, List.map_nil, RowFits, recolOne_lab, recolOne_w] at h ⊢
    exact h
  | y :: z :: l, h => by
    have ih := recol_fits (d := d) (x := x) h.2.2
    simp only [recol, List.map_cons, RowFits, recolOne_lab, recolOne_w] at ih ⊢
    exact ⟨h.1, h.2.1, ih⟩

section Row

variable {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {l : List Gap}

theorem recol_core {d : Gap → Bool} {x : ℕ} (h : RowCore f p k l) :
    RowCore f p k (recol d x l) := by
  have e : (recol d x l).map Gap.lab = l.map Gap.lab := by
    simp only [recol, List.map_map]
    exact List.map_congr_left fun v _ ↦ recolOne_lab d x v
  refine ⟨?_, by rw [e]; exact h.2.1, recol_fits h.2.2⟩
  have h1 := h.1
  cases l with
  | nil => simp at h1
  | cons y r => simpa [recol, recolOne_lab] using h1

theorem recol_gap {d : Gap → Bool} {x : ℕ} {v : Gap} {z : Fin n} (h : InGap f p l v z) :
    InGap f p (recol d x l) (recolOne d x v) z := by
  refine ⟨List.mem_map_of_mem h.1, by rw [recolOne_lab]; exact h.2.1, fun w hw ↦ ?_⟩
  obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
  rw [recolOne_lab, recolOne_lab]
  exact h.2.2 w' hw'

theorem gap_recol {d : Gap → Bool} {x : ℕ} {v : Gap} {z : Fin n}
    (h : InGap f p (recol d x l) v z) : ∃ v0, InGap f p l v0 z ∧ v = recolOne d x v0 := by
  obtain ⟨v0, hv0, rfl⟩ := List.mem_map.1 h.1
  refine ⟨v0, ⟨hv0, by simpa only [recolOne_lab] using h.2.1, fun w hw hlt ↦ ?_⟩, rfl⟩
  have := h.2.2 (recolOne d x w) (List.mem_map_of_mem hw) (by rw [recolOne_lab]; exact hlt)
  simpa only [recolOne_lab] using this

/-- **The distribution given by a two-colouring**, for one row. -/
theorem split_row (hf : Function.Injective f) (hn : ∀ x, f x < n)
    (hs : ∀ j < n, ∃ x, f x = j)
    (h : RowCore f p k l) {γ : Fin n → ℕ} (hγ : RowGroup f p k γ l) (g a : ℕ) (c : Fin n → Bool)
    (hc : ∀ y z, Unplaced p k y → γ y = g → Unplaced p k z → γ z = g → f z = f y + 1 → c y = c z) :
    ∃ d : Gap → Bool, recol d k l ∈ regroup a g k l ∧
      (∀ v z, Unplaced p k z → InGap f p l v z → v.lab ≠ a →
        (recolOne d k v).g = if γ z = g ∧ c z = false then k else γ z) ∧
      ∀ v z, Unplaced p k z → γ z = g → InGap f p l v z → v.lab ≠ a →
        otherGap a (if c z then g else k) (recol d k l) = true := by
  classical
  let d : Gap → Bool := fun v ↦ decide (v.lab ≠ a ∧ v.w ≠ 0 ∧ v.g = g ∧
    ∃ z, Unplaced p k z ∧ InGap f p l v z ∧ c z = false)
  have hw : ∀ v z, Unplaced p k z → InGap f p l v z → v.w ≠ 0 := by
    intro v z hz hv e
    obtain ⟨m, h1, -, h3, -⟩ := gap_slots hf hn h hv.1
    have h4 := h3 z hz hv
    have h5 := hv.2.1
    rw [h1] at e
    have : m = 0 := by
      unfold cls at e
      split_ifs at e <;> omega
    omega
  have hd : ∀ v z, Unplaced p k z → InGap f p l v z → v.lab ≠ a →
      (d v = true ↔ γ z = g ∧ c z = false) := by
    intro v z hz hv ha
    have hvg := hγ z hz v hv
    simp only [d, decide_eq_true_eq]
    constructor
    · rintro ⟨-, -, h3, y, hy, hyv, hcy⟩
      refine ⟨by rw [hvg, h3], ?_⟩
      rw [← hcy]
      refine gap_const hf hn hs h c (fun y z hy hyv hz hzv e ↦ hc y z hy ?_ hz ?_ e) hz hv hy hyv
      · rw [hγ y hy v hyv, h3]
      · rw [hγ z hz v hzv, h3]
    · exact fun ⟨h1, h2⟩ ↦ ⟨ha, hw v z hz hv, by rw [← hvg, h1], z, hz, hv, h2⟩
  have hgr : ∀ v z, Unplaced p k z → InGap f p l v z → v.lab ≠ a →
      (recolOne d k v).g = if γ z = g ∧ c z = false then k else γ z := by
    intro v z hz hv ha
    have := hd v z hz hv ha
    unfold recolOne
    by_cases h1 : d v = true
    · simp only [h1, this.1 h1, and_self, ↓reduceIte]
    · have h2 : ¬ (γ z = g ∧ c z = false) := fun h2 ↦ h1 (this.2 h2)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact (hγ z hz v hv).symm
  refine ⟨d, mem_regroup fun v _ hv ↦ ?_, hgr, ?_⟩
  · simp only [d, decide_eq_true_eq] at hv
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  · intro v z hz hzg hv ha
    simp only [otherGap, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    refine ⟨recolOne d k v, List.mem_map_of_mem hv.1, ⟨by rwa [recolOne_lab], ?_⟩, ?_⟩
    · rw [recolOne_w]; exact hw v z hz hv
    · rw [hgr v z hz hv ha]
      cases hcz : c z <;> simp [hzg]

end Row

/-! ### The least group number -/

theorem foldl_min (l : List Gap) : ∀ a : ℕ,
    (l.foldl (fun m x ↦ min m x.g) a = a ∨ ∃ w ∈ l, w.g = l.foldl (fun m x ↦ min m x.g) a) ∧
      ∀ w ∈ l, l.foldl (fun m x ↦ min m x.g) a ≤ w.g ∧ l.foldl (fun m x ↦ min m x.g) a ≤ a := by
  induction l with
  | nil => exact fun a ↦ ⟨Or.inl rfl, fun w hw ↦ by simp at hw⟩
  | cons y l ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (min a y.g)
    simp only [List.foldl_cons]
    have h3 : l.foldl (fun m x ↦ min m x.g) (min a y.g) ≤ min a y.g := by
      cases l with
      | nil => exact le_rfl
      | cons z l => exact (h2 z (by simp)).2
    refine ⟨?_, fun w hw ↦ ⟨?_, by omega⟩⟩
    · rcases h1 with h1 | ⟨w, hw, h1⟩
      · rw [h1]
        rcases le_total a y.g with h | h
        · exact Or.inl (min_eq_left h)
        · exact Or.inr ⟨y, by simp, (min_eq_right h).symm⟩
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, h1⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact (h2 w hw).1

/-- If some group number of a gap of positive width is at most the number of labels, `leastGroup`
is the group number of a gap of positive width. -/
theorem leastGroup_mem {s : State} {w : Gap} (hw : w ∈ s.a ++ s.b) (h0 : w.w ≠ 0)
    (hg : w.g ≤ s.k) : ∃ v ∈ s.a ++ s.b, v.w ≠ 0 ∧ v.g = leastGroup s := by
  have hw' : w ∈ (s.a ++ s.b).filter fun x ↦ x.w != 0 := by
    rw [List.mem_filter]
    exact ⟨hw, by simpa using h0⟩
  obtain ⟨h1, h2⟩ := foldl_min ((s.a ++ s.b).filter fun x ↦ x.w != 0) s.k
  have h3 := h2 w hw'
  rcases h1 with h1 | ⟨v, hv, h1⟩
  · exact ⟨w, hw, h0, by unfold leastGroup; omega⟩
  · rw [List.mem_filter] at hv
    exact ⟨v, hv.1, by simpa using hv.2, h1⟩

/-! ### Successive slots -/

theorem link_of_off (r : Fin n) {y z : Fin n} (h : off r z = off r y + 1) : Link y z := by
  left
  rw [finRotate_eq_sh, ← sh_off r z, h, ← sh_sh, sh_off]

end SChildren
end PfaffianPermutation
end GraphPuzzles
