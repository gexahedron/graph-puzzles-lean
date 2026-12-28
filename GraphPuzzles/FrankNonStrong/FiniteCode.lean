module

public import GraphPuzzles.FrankNonStrong.FiniteOrder

@[expose] public section

/-!
# Lemma 5.12: the arrays of the code

`Repr n μ mu`: the array `mu` holds the map `μ` on `1, …, n`, with positions and values lowered by
one. `matchingOf` represents every matching that passes the path test, for the order in which it
meets the blocks; `passes` returns `true` on such a matching; and (C3) makes `enlargedOK` true.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

open IntervalSpec

/-- The array `mu` holds `μ` on `1, …, n`. -/
def Repr (n : ℕ) (μ : ℕ → ℕ) (mu : Array ℕ) : Prop :=
  mu.size = n ∧ ∀ y < n, mu[y]? = some (μ (y + 1) - 1)

theorem Repr.getD {n : ℕ} {μ : ℕ → ℕ} {mu : Array ℕ} (h : Repr n μ mu) {y : ℕ} (hy : y < n)
    (d : ℕ) : mu.getD y d = μ (y + 1) - 1 := by
  rw [Array.getD_eq_getD_getElem?, h.2 y hy]; rfl

theorem set_ok {n : ℕ} {μ : ℕ → ℕ} {arr : Array ℕ} (hs : arr.size = n) {i v y : ℕ} (hy : y < n)
    (hv : v = μ (i + 1) - 1) (h : y = i ∨ arr[y]? = some (μ (y + 1) - 1)) :
    (arr.setIfInBounds i v)[y]? = some (μ (y + 1) - 1) := by
  rw [Array.getElem?_setIfInBounds]
  by_cases e : i = y
  · subst e
    simp only [↓reduceIte, hs, hy, hv]
  · simp only [e, ↓reduceIte]
    exact h.resolve_left (Ne.symm e)

theorem link_ok {k : ℕ} {μ : ℕ → ℕ} {dir : Array Bool} : ∀ (ord : List ℕ) (x : ℕ) (arr : Array ℕ),
    Links μ 1 (x + 1) (ord.map fun i ↦ (i, dir.getD (i - 1) false)) →
    (∀ i ∈ ord, 1 ≤ i) → arr.size = 2 * k + 1 →
    (link dir x ord arr).size = 2 * k + 1 ∧
    ∀ y < 2 * k + 1, (y + 1 ∈ verts 1 (x + 1) (ord.map fun i ↦ (i, dir.getD (i - 1) false)) ∨
      arr[y]? = some (μ (y + 1) - 1)) → (link dir x ord arr)[y]? = some (μ (y + 1) - 1)
  | [], x, arr, hl, _, hs => by
    simp only [link]
    refine ⟨by simp [hs], fun y hy h ↦ ?_⟩
    have hl' : μ (x + 1) = x + 1 := hl
    refine set_ok hs hy (by omega) ?_
    simpa [verts] using h
  | j :: t, x, arr, hl, hp, hs => by
    have hj := hp j (by simp)
    obtain ⟨h1, h2, h3⟩ := hl
    simp only [link]
    have ea : (if dir.getD (j - 1) false = true then 2 * j - 1 else 2 * j) + 1 =
        fstS 1 (j, dir.getD (j - 1) false) := by
      simp only [fstS, lo]; split_ifs <;> omega
    have eb : (if dir.getD (j - 1) false = true then 2 * j else 2 * j - 1) + 1 =
        lstS 1 (j, dir.getD (j - 1) false) := by
      simp only [lstS, lo]; split_ifs <;> omega
    rw [← ea] at h1 h2
    rw [← eb] at h3
    generalize (if dir.getD (j - 1) false = true then 2 * j - 1 else 2 * j) = a at *
    generalize (if dir.getD (j - 1) false = true then 2 * j else 2 * j - 1) = b at *
    obtain ⟨ih1, ih2⟩ := link_ok (k := k) t b ((arr.setIfInBounds x a).setIfInBounds a x) h3
      (fun i hi ↦ hp i (by simp [hi])) (by simp [hs])
    refine ⟨ih1, fun y hy h ↦ ih2 y hy ?_⟩
    simp only [List.map_cons, verts, List.mem_cons, ← ea, ← eb] at h
    by_cases hv : y + 1 ∈ verts 1 (b + 1) (t.map fun i ↦ (i, dir.getD (i - 1) false))
    · exact Or.inl hv
    · right
      refine set_ok (by simp [hs]) hy (by omega) ?_
      by_cases hya : y = a
      · exact Or.inl hya
      · right
        refine set_ok hs hy (by omega) ?_
        rcases h with (h | h | h) | h
        · left; omega
        · omega
        · exact absurd h hv
        · exact Or.inr h

/-- **`matchingOf` gives the matching of Lemma 5.11.** -/
theorem repr_matchingOf {k : ℕ} {μ : ℕ → ℕ} {ord : List ℕ} (ho : ord.Perm (List.range' 1 k))
    (hl : Links μ 1 1 (slotsOf k ord)) : Repr (2 * k + 1) μ (matchingOf k ord) := by
  have h := link_ok (k := k) (dir := dirArr k ord) ord 0 (Array.replicate (2 * k + 1) 0) hl
    (fun i hi ↦ (List.mem_range'_1.mp (ho.mem_iff.mp hi)).1) (by simp)
  refine ⟨h.1, fun y hy ↦ h.2 y hy (Or.inl ?_)⟩
  exact ((full_slotsOf ho).mem_verts (j := 1) le_rfl (by omega) (y + 1)).mpr
    (by rw [Finset.mem_Icc]; omega)

/-! ### The path test of the code -/

theorem partner_eq {i y : ℕ} (_ : y ≠ 2 * i) :
    partner (2 * i) y + 1 = ivPartner (2 * i + 1) (y + 1) := by
  unfold partner ivPartner
  split_ifs <;> omega

theorem walk_ok {k i : ℕ} {μ p : ℕ → ℕ} {mu : Array ℕ} (hr : Repr (2 * k + 1) μ mu)
    (h0 : p 0 = 2 * i + 1)
    (hp : IsAltPath (Finset.Icc 1 (2 * k + 1)) μ (ivPartner (2 * i + 1)) p)
    (he : μ (p (2 * k)) = p (2 * k))
    (h1 : 1 < 2 * i + 1 → EvenOn p (2 * k + 1) (2 * i + 1 - 1))
    (h2 : 2 * i + 1 < 2 * k + 1 → EvenOn p (2 * k + 1) (2 * i + 1 + 1)) :
    ∀ c d : ℕ, d + c = k → walk mu (2 * i) (c + 1) (p (2 * d) - 1) d = some k := by
  have hpos : ∀ n < 2 * k + 1, 1 ≤ p n ∧ p n ≤ 2 * k + 1 := fun n hn ↦
    Finset.mem_Icc.mp (altPath_mem hp hn)
  intro c
  induction c with
  | zero =>
    intro d hd
    have : d = k := by omega
    subst this
    have hk := hpos (2 * d) (by omega)
    simp only [walk]
    rw [hr.getD (by omega), Nat.sub_add_cancel hk.1, he]
    simp
  | succ c ih =>
    intro d hd
    have hk := hpos (2 * d) (by omega)
    have hk1 := hpos (2 * d + 1) (by omega)
    have hk2 := hpos (2 * d + 2) (by omega)
    have e1 : μ (p (2 * d)) = p (2 * d + 1) := hp.2.1 d (by rw [card_pos]; omega)
    have e2 := hp.2.2 d (by rw [card_pos]; omega)
    have n1 : p (2 * d + 1) ≠ p (2 * d) := fun h ↦ by
      have := altPath_inj hp (by omega) (by omega) h; omega
    have n0 : p (2 * d + 1) ≠ 2 * i + 1 := fun h ↦ by
      have := altPath_inj hp (i' := 0) (by omega) (by omega) (h.trans h0.symm); omega
    have n2 : p (2 * d + 1) ≠ 2 * i := fun h ↦ by
      obtain ⟨m, hm, e⟩ := h1 (by omega)
      have := altPath_inj hp (by omega) hm (h.trans (show 2 * i = p (2 * m) by omega)); omega
    have n3 : p (2 * d + 1) ≠ 2 * i + 2 := fun h ↦ by
      obtain ⟨m, hm, e⟩ := h2 (by omega)
      have := altPath_inj hp (by omega) hm (h.trans (show 2 * i + 2 = p (2 * m) by omega)); omega
    rw [walk]
    simp only
    rw [hr.getD (by omega), Nat.sub_add_cancel hk.1, e1]
    have c1 : ¬ p (2 * d + 1) - 1 = p (2 * d) - 1 := by omega
    have c2 : ¬ ((decide (p (2 * d + 1) - 1 + 1 = 2 * i) ||
        decide (p (2 * d + 1) - 1 = 2 * i + 1)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [c1, ↓reduceIte, c2]
    have e3 := partner_eq (i := i) (y := p (2 * d + 1) - 1) (by omega)
    rw [Nat.sub_add_cancel hk1.1, e2] at e3
    have e4 : partner (2 * i) (p (2 * d + 1) - 1) = p (2 * (d + 1)) - 1 := by
      rw [show 2 * (d + 1) = 2 * d + 2 by omega]; omega
    rw [e4]
    exact ih (d + 1) (by omega)

/-- **The path test of the code.** -/
theorem passes_ok {k : ℕ} {μ : ℕ → ℕ} {mu : Array ℕ} (hr : Repr (2 * k + 1) μ mu)
    (hP : PassesPathTest k μ) : passes k mu = true := by
  unfold passes
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨p, h0, hp, he, h1, h2⟩ := hP (2 * i + 1) (by rw [Finset.mem_Icc]; omega) (by omega)
  have := walk_ok hr h0 hp he h1 h2 k 0 (by omega)
  rw [Nat.mul_zero, h0] at this
  simp only [Nat.add_sub_cancel] at this
  rw [this]
  simp

/-! ### (C3) -/

theorem enlarge_repr {k : ℕ} {ν : ℕ → ℕ} {μ : ℕ → ℕ} {mu : Array ℕ} (hr : Repr (2 * k + 1) μ mu)
    {z a b c d : ℕ} (hz : ν (z + 1) = z + 1) (hab : ν (a + 1) = b + 1) (hba : ν (b + 1) = a + 1)
    (hcd : ν (c + 1) = d + 1) (hdc : ν (d + 1) = c + 1)
    (hrest : ∀ y < 2 * k + 3, y ≠ z → y ≠ a → y ≠ b → y ≠ c → y ≠ d →
      1 ≤ y ∧ y ≤ 2 * k + 1 ∧ 1 ≤ μ y ∧ ν (y + 1) = μ y + 1) :
    Repr (2 * (k + 1) + 1) ν (enlarge k mu z a b c d) := by
  have hsize : ((#[0] ++ mu.map (· + 1)).push (2 * k + 2)).size = 2 * (k + 1) + 1 := by
    simp [hr.1]; omega
  unfold enlarge
  simp only
  refine ⟨by simp only [Array.size_setIfInBounds]; exact hsize, fun y hy ↦ ?_⟩
  refine set_ok (by simp only [Array.size_setIfInBounds]; exact hsize) hy (by omega) ?_
  by_cases h1 : y = d
  · exact Or.inl h1
  right
  refine set_ok (by simp only [Array.size_setIfInBounds]; exact hsize) hy (by omega) ?_
  by_cases h2 : y = c
  · exact Or.inl h2
  right
  refine set_ok (by simp only [Array.size_setIfInBounds]; exact hsize) hy (by omega) ?_
  by_cases h3 : y = b
  · exact Or.inl h3
  right
  refine set_ok (by simp only [Array.size_setIfInBounds]; exact hsize) hy (by omega) ?_
  by_cases h4 : y = a
  · exact Or.inl h4
  right
  refine set_ok hsize hy (by omega) ?_
  by_cases h5 : y = z
  · exact Or.inl h5
  right
  obtain ⟨g1, g2, g3, g4⟩ := hrest y (by omega) h5 h4 h3 h2 h1
  obtain ⟨y, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
  have h6 := hr.2 y (by omega)
  have h7 : y + 1 ≠ (#[0] ++ mu.map (· + 1)).size := by simp [hr.1]; omega
  rw [Array.getElem?_push]
  simp only [h7, ↓reduceIte]
  rw [Array.getElem?_append_right (by simp)]
  simp only [List.size_toArray, List.length_cons, List.length_nil, zero_add, Nat.add_sub_cancel,
    Array.getElem?_map, h6, Option.map_some, Option.some.injEq]
  omega

/-- The partner of `c` if `z` is fixed and `a`, `b` are partners. -/
theorem last_pair {ν : ℕ → ℕ} {z a b c d : ℕ} (h1 : c ≠ z) (h2 : c ≠ a) (h3 : c ≠ b)
    (hz : ν (z + 1) = z + 1) (hab : ν (a + 1) = b + 1) (hba : ν (b + 1) = a + 1)
    (hf : ν (c + 1) = c + 1 → c = z)
    (hc : (ν (c + 1) = z + 1 ∧ ν (z + 1) = c + 1) ∨ (ν (c + 1) = a + 1 ∧ ν (a + 1) = c + 1) ∨
      (ν (c + 1) = b + 1 ∧ ν (b + 1) = c + 1) ∨ (ν (c + 1) = c + 1 ∧ ν (c + 1) = c + 1) ∨
      (ν (c + 1) = d + 1 ∧ ν (d + 1) = c + 1)) : ν (c + 1) = d + 1 ∧ ν (d + 1) = c + 1 := by
  rcases hc with h | h | h | h | h
  · exact absurd (h.2.symm.trans hz) (by omega)
  · exact absurd (h.2.symm.trans hab) (by omega)
  · exact absurd (h.2.symm.trans hba) (by omega)
  · exact absurd (hf h.1) h1
  · exact h

theorem swap_mid {P Q R S T : Prop} : P ∨ Q ∨ R ∨ S ∨ T → P ∨ Q ∨ S ∨ R ∨ T := by tauto

theorem rot_mid {P Q R S T : Prop} : P ∨ Q ∨ R ∨ S ∨ T → P ∨ Q ∨ T ∨ R ∨ S := by tauto

theorem triple_ok {k : ℕ} {ν : ℕ → ℕ} {μ : ℕ → ℕ} {mu : Array ℕ} (hr : Repr (2 * k + 1) μ mu)
    (hP : PassesPathTest (k + 1) ν) {F : Finset ℕ} {z a b c d : ℕ} (hF : F = {z, a, b, c, d})
    (hnd : [z, a, b, c, d].Nodup) (hz : ν (z + 1) = z + 1)
    (hmap : ∀ x ∈ F, ∃ y ∈ F, ν (x + 1) = y + 1 ∧ ν (y + 1) = x + 1)
    (hfix : ∀ x ∈ F, ν (x + 1) = x + 1 → x = z)
    (hrest : ∀ y < 2 * k + 3, y ∉ F → 1 ≤ y ∧ y ≤ 2 * k + 1 ∧ 1 ≤ μ y ∧ ν (y + 1) = μ y + 1) :
    (passes (k + 1) (enlarge k mu z a b c d) || passes (k + 1) (enlarge k mu z a c b d) ||
      passes (k + 1) (enlarge k mu z a d b c)) = true := by
  subst hF
  have key : ∀ a b c d : ℕ,
      ν (a + 1) = b + 1 → ν (b + 1) = a + 1 → ν (c + 1) = d + 1 → ν (d + 1) = c + 1 →
      (∀ y, y ≠ z → y ≠ a → y ≠ b → y ≠ c → y ≠ d → y < 2 * k + 3 →
        1 ≤ y ∧ y ≤ 2 * k + 1 ∧ 1 ≤ μ y ∧ ν (y + 1) = μ y + 1) →
      passes (k + 1) (enlarge k mu z a b c d) = true := fun a b c d h1 h2 h3 h4 h5 ↦
    passes_ok (enlarge_repr hr hz h1 h2 h3 h4 fun y hy n1 n2 n3 n4 n5 ↦ h5 y n1 n2 n3 n4 n5 hy) hP
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    and_true, List.nodup_nil] at hnd
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, not_or] at hmap hfix hrest
  obtain ⟨-, ha, hb, hc, hd⟩ := hmap
  obtain ⟨-, fa, fb, fc, fd⟩ := hfix
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hnd
  simp only [Bool.or_eq_true]
  rcases ha with h | h | h | h | h
  · exact absurd (h.2.symm.trans hz) (by omega)
  · exact absurd (fa h.1) (Ne.symm n1)
  · left; left
    have hcd := last_pair (Ne.symm n3) (Ne.symm n6) (Ne.symm n8) hz h.1 h.2 fc hc
    exact key a b c d h.1 h.2 hcd.1 hcd.2 fun y n1 n2 n3 n4 n5 hy ↦
      hrest y hy ⟨n1, n2, n3, n4, n5⟩
  · left; right
    have hbd := last_pair (d := d) (Ne.symm n2) (Ne.symm n5) n8 hz h.1 h.2 fb (swap_mid hb)
    exact key a c b d h.1 h.2 hbd.1 hbd.2 fun y n1 n2 n3 n4 n5 hy ↦
      hrest y hy ⟨n1, n2, n4, n3, n5⟩
  · right
    have hbc := last_pair (d := c) (Ne.symm n2) (Ne.symm n5) n9 hz h.1 h.2 fb (rot_mid hb)
    exact key a d b c h.1 h.2 hbc.1 hbc.2 fun y n1 n2 n3 n4 n5 hy ↦
      hrest y hy ⟨n1, n2, n4, n5, n3⟩

/-- **(C3) in the code.** Here `l`, `s`, `h` are positions of the paper. -/
theorem enlargedOK_ok {k : ℕ} {μ ν : ℕ → ℕ} {mu : Array ℕ} {l s h t : ℕ}
    (hr : Repr (2 * k + 1) μ mu) (hμ : IsHoled k μ h) (hls : l ≠ s) (hl : μ l = s)
    (hlm : l ∈ Finset.Icc 1 (2 * k + 1)) (hsm : s ∈ Finset.Icc 1 (2 * k + 1))
    (hhm : h ∈ Finset.Icc 1 (2 * k + 1)) (hν : IsHoled (k + 1) ν t)
    (hP : PassesPathTest (k + 1) ν)
    (hag : ∀ x ∈ Finset.Icc 1 (2 * k + 1), x ≠ l → x ≠ s → x ≠ h → ν (x + 1) = μ x + 1) :
    enlargedOK k mu (l - 1) (s - 1) (h - 1) = true := by
  have hsl : μ s = l := by rw [← hl]; exact (hμ.1 l hlm).2
  have hh : μ h = h := (hμ.2 h hhm).mpr rfl
  have hlh : l ≠ h := fun e ↦ hls (by rw [← hl, e, hh])
  have hsh : s ≠ h := fun e ↦ hls (by rw [← hsl, e, hh])
  have il := Finset.mem_Icc.mp hlm
  have is := Finset.mem_Icc.mp hsm
  have ih := Finset.mem_Icc.mp hhm
  obtain ⟨F, hFdef⟩ : ∃ F : Finset ℕ, F = {0, l, s, h, 2 * k + 2} := ⟨_, rfl⟩
  have memF : ∀ x, x ∈ F ↔ x = 0 ∨ x = l ∨ x = s ∨ x = h ∨ x = 2 * k + 2 := by
    intro x; simp [hFdef]
  have hrest : ∀ y < 2 * k + 3, y ∉ F →
      1 ≤ y ∧ y ≤ 2 * k + 1 ∧ 1 ≤ μ y ∧ ν (y + 1) = μ y + 1 := by
    intro y hy hyF
    rw [memF] at hyF
    have hyI : y ∈ Finset.Icc 1 (2 * k + 1) := by rw [Finset.mem_Icc]; omega
    have := Finset.mem_Icc.mp (hμ.1 y hyI).1
    exact ⟨by omega, by omega, this.1, hag y hyI (by omega) (by omega) (by omega)⟩
  have hmap : ∀ x ∈ F, ∃ y ∈ F, ν (x + 1) = y + 1 ∧ ν (y + 1) = x + 1 := by
    intro x hx
    rw [memF] at hx
    have hxI : x + 1 ∈ Finset.Icc 1 (2 * (k + 1) + 1) := by rw [Finset.mem_Icc]; omega
    obtain ⟨h1, h2⟩ := hν.1 _ hxI
    rw [Finset.mem_Icc] at h1
    refine ⟨ν (x + 1) - 1, ?_, by omega, by rw [Nat.sub_add_cancel h1.1, h2]⟩
    by_contra hy
    obtain ⟨g1, g2, g3, g4⟩ := hrest _ (by omega) hy
    rw [Nat.sub_add_cancel h1.1, h2] at g4
    rw [memF] at hy
    have hyI : ν (x + 1) - 1 ∈ Finset.Icc 1 (2 * k + 1) := by rw [Finset.mem_Icc]; omega
    have g5 := hμ.1 _ hyI
    have g6 := Finset.mem_Icc.mp g5.1
    have g7 : μ (ν (x + 1) - 1) = x := by omega
    rw [g7] at g5 g6
    rcases hx with e | e | e | e | e
    · omega
    · rw [e, hl, ← e] at g5; omega
    · rw [e, hsl, ← e] at g5; omega
    · rw [e, hh, ← e] at g5; omega
    · omega
  have hfix : ∀ x ∈ F, ν (x + 1) = x + 1 → x + 1 = t := by
    intro x hx e
    rw [memF] at hx
    exact (hν.2 _ (by rw [Finset.mem_Icc]; omega)).mp e
  have hfix2 : ∀ z ∈ F, ν (z + 1) = z + 1 → ∀ x ∈ F, ν (x + 1) = x + 1 → x = z := by
    intro z hz ez x hx ex
    have := hfix z hz ez
    have := hfix x hx ex
    omega
  have ht : ∃ z ∈ F, ν (z + 1) = z + 1 := by
    -- the hole of `ν` is free: otherwise `μ` fixes it, so it is `h`
    by_contra hcon
    have hnofix : ∀ y < 2 * k + 3, ν (y + 1) ≠ y + 1 := by
      intro y hy e
      by_cases hyF : y ∈ F
      · exact hcon ⟨y, hyF, e⟩
      · obtain ⟨g1, g2, _, g4⟩ := hrest y hy hyF
        have g5 : μ y = y := by omega
        have g6 := (hμ.2 y (Finset.mem_Icc.mpr ⟨g1, g2⟩)).mp g5
        exact hyF ((memF y).mpr (by omega))
    obtain ⟨p, _, hp, he, _⟩ := hP 1 (by simp) rfl
    have hm := Finset.mem_Icc.mp (altPath_mem hp (i := 2 * (k + 1)) (by omega))
    refine hnofix (p (2 * (k + 1)) - 1) (by omega) ?_
    rw [Nat.sub_add_cancel hm.1, he]
  obtain ⟨z, hz, ez⟩ := ht
  unfold enlargedOK
  simp only [Nat.sub_add_cancel il.1, Nat.sub_add_cancel is.1, Nat.sub_add_cancel ih.1]
  have hz' := (memF z).mp hz
  have T := fun (a b c d : ℕ) (hF : F = {z, a, b, c, d}) (hnd : [z, a, b, c, d].Nodup) ↦
    triple_ok hr hP hF hnd ez hmap (hfix2 z hz ez) hrest
  simp only [Bool.or_eq_true] at T ⊢
  rcases hz' with e | e | e | e | e
  · left; left; left; left
    rw [e] at T
    exact T _ _ _ _ hFdef (by simp; omega)
  · left; left; left; right
    rw [e] at T
    exact T _ _ _ _ (by ext x; rw [memF]; simp; omega) (by simp; omega)
  · left; left; right
    rw [e] at T
    exact T _ _ _ _ (by ext x; rw [memF]; simp; omega) (by simp; omega)
  · left; right
    rw [e] at T
    exact T _ _ _ _ (by ext x; rw [memF]; simp; omega) (by simp; omega)
  · right
    rw [e] at T
    exact T _ _ _ _ (by ext x; rw [memF]; simp; omega) (by simp; omega)

end Finite
end FrankNonStrong
end GraphPuzzles
