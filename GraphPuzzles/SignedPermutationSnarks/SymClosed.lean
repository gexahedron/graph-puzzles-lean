module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Symmetries of strips: current systems

Lemma 2.8 and the invariance of `Closed` under changes of the cut form.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Sym

variable {ι : Type} [DecidableEq ι]

theorem sg_mul_self (e : ℤˣ) : sg e * sg e = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

theorem sg_mul (e f : ℤˣ) : sg (e * f) = sg e * sg f := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    rcases Int.units_eq_one_or f with rfl | rfl <;> decide

theorem sg_neg (e : ℤˣ) : sg (-e) = -sg e := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

theorem sg_ne (e : ℤˣ) : sg e ≠ 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

theorem sg_mul_ne {e : ℤˣ} {a : ZMod 5} (h : a ≠ 0) : sg e * a ≠ 0 := by
  intro h0
  apply h
  linear_combination sg e * h0 - a * sg_mul_self e

theorem nodup_beta (T : Strip ι) : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

theorem len_beta (T : Strip ι) : T.β.length = T.len := T.perm.length_eq.symm

/-- The defining conditions of a current system by positions. -/
theorem isCS_iff (T : Strip ι) (x y : ℕ → ZMod 5) :
    T.IsCS x y ↔ (∀ j, j ≤ T.len → x j ≠ 0) ∧ (∀ k, k ≤ T.len → y k ≠ 0) ∧
      ∀ i j k, T.α[j]? = some i → T.β[k]? = some i →
        y (k + 1) - y k = sg (T.ρ i) * (x (j + 1) - x j) ∧ x (j + 1) ≠ x j := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun i j k hj hk ↦ ?_⟩
    obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
    obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
    have hi : i ∈ T.α := hj2 ▸ List.getElem_mem hj1
    have ha : T.rkA i = j := by
      rw [Strip.rkA, ← hj2]; exact T.nodup.idxOf_getElem j hj1
    have hb : T.rkB i = k := by
      rw [Strip.rkB, ← hk2]; exact (nodup_beta T).idxOf_getElem k hk1
    have := h3 i hi
    have h' := h4 i hi
    rw [ha] at h' this
    rw [hb] at this
    exact ⟨this, h'⟩
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ i ∈ T.α, T.α[T.rkA i]? = some i ∧ T.β[T.rkB i]? = some i := fun i hi ↦
      ⟨List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_iff.mpr hi, List.getElem_idxOf _⟩,
        List.getElem?_eq_some_iff.mpr
          ⟨List.idxOf_lt_length_iff.mpr (T.perm.mem_iff.mp hi), List.getElem_idxOf _⟩⟩
    exact ⟨h1, h2, fun i hi ↦ (h3 i _ _ (key i hi).1 (key i hi).2).1,
      fun i hi ↦ (h3 i _ _ (key i hi).1 (key i hi).2).2⟩

/-! ### The effect of the symmetries on current systems -/

theorem scale_isCS {T : Strip ι} {x y : ℕ → ZMod 5} (h : T.IsCS x y) {c : ZMod 5} (hc : c ≠ 0) :
    T.IsCS (fun j ↦ c * x j) (fun k ↦ c * y k) := by
  have dom : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
  have canc : ∀ a b b' : ZMod 5, a ≠ 0 → a * b = a * b' → b = b' := by decide
  refine ⟨fun j hj ↦ dom _ _ hc (h.x_ne j hj), fun k hk ↦ dom _ _ hc (h.y_ne k hk),
    fun i hi ↦ ?_, fun i hi h' ↦ h.step i hi (canc _ _ _ hc h')⟩
  linear_combination c * h.ratio i hi

theorem revA_isCS {T : Strip ι} {x y : ℕ → ZMod 5} (h : T.IsCS x y) :
    T.revA.IsCS (fun j ↦ -x (T.len - j)) y := by
  have hl : T.revA.len = T.len := List.length_reverse
  rw [isCS_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  rw [hl]
  refine ⟨fun j _ ↦ neg_ne_zero.mpr (h1 _ (Nat.sub_le _ _)), h2, fun i j k hj hk ↦ ?_⟩
  have hj' : T.α.reverse[j]? = some i := hj
  have hlt : j < T.α.length := by
    have := (List.getElem?_eq_some_iff.mp hj').1
    simpa using this
  rw [List.getElem?_reverse hlt] at hj'
  obtain ⟨h4, h5⟩ := h3 i _ k hj' hk
  have e1 : T.α.length - 1 - j + 1 = T.len - j := by
    unfold Strip.len; omega
  have e2 : T.α.length - 1 - j = T.len - (j + 1) := by
    unfold Strip.len; omega
  rw [e1, e2] at h4 h5
  have h4' : y (k + 1) - y k = sg (T.revA.ρ i) * (x (T.len - j) - x (T.len - (j + 1))) := h4
  exact ⟨by linear_combination h4', fun h ↦ h5 (neg_injective h).symm⟩

theorem negRho_isCS {T : Strip ι} {x y : ℕ → ZMod 5} (h : T.IsCS x y) :
    T.negRho.IsCS x (fun k ↦ -y k) := by
  refine ⟨h.x_ne, fun k hk ↦ neg_ne_zero.mpr (h.y_ne k hk), fun i hi ↦ ?_, h.step⟩
  have h1 := h.ratio i hi
  have h2 : sg (T.negRho.ρ i) = -sg (T.ρ i) := sg_neg _
  rw [h2]
  change -y (T.rkB i + 1) - -y (T.rkB i) = -sg (T.ρ i) * (x (T.rkA i + 1) - x (T.rkA i))
  linear_combination -h1

theorem swap_isCS {T : Strip ι} {x y : ℕ → ZMod 5} (h : T.IsCS x y) : T.swap.IsCS y x := by
  have hl : T.swap.len = T.len := len_beta T
  rw [isCS_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  rw [hl]
  refine ⟨h2, h1, fun i j k hj hk ↦ ?_⟩
  obtain ⟨h4, h5⟩ := h3 i k j hk hj
  have h4' : y (j + 1) - y j = sg (T.swap.ρ i) * (x (k + 1) - x k) := h4
  refine ⟨?_, fun h ↦ h5 ?_⟩
  · linear_combination -sg (T.swap.ρ i) * h4' - (x (k + 1) - x k) * sg_mul_self (T.swap.ρ i)
  · linear_combination sg (T.swap.ρ i) * h - sg (T.swap.ρ i) * h4'
      - (x (k + 1) - x k) * sg_mul_self (T.swap.ρ i)

/-! ### Lemma 2.8 -/

theorem swap_extends {T : Strip ι} {a a' b b' : ZMod 5} (h : T.Extends a a' b b') :
    T.swap.Extends b b' a a' := by
  obtain ⟨x, y, h, h1, h2, h3, h4⟩ := h
  have hl : T.swap.len = T.len := len_beta T
  exact ⟨y, x, swap_isCS h, h3, by rw [hl, h4], h1, by rw [hl, h2]⟩

theorem revA_extends {T : Strip ι} {a a' b b' : ZMod 5} (h : T.Extends a a' b b') :
    T.revA.Extends (-a') (-a) b b' := by
  obtain ⟨x, y, h, h1, h2, h3, h4⟩ := h
  have hl : T.revA.len = T.len := List.length_reverse
  exact ⟨_, y, revA_isCS h, by simp [h2], by simp [hl, h1], h3, by rw [hl, h4]⟩

theorem symmetry : SymmetryStatement := by
  intro ι _ T a a' b b' h
  refine ⟨fun c hc ↦ ?_, revA_extends h, swap_extends (revA_extends (swap_extends h)), ?_,
    swap_extends h⟩
  · obtain ⟨x, y, h, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, scale_isCS h hc, rfl, rfl, rfl, rfl⟩
  · obtain ⟨x, y, h, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, negRho_isCS h, rfl, rfl, rfl, rfl⟩

/-! ### Changes of the cut form -/

theorem swap_closed {T : Strip ι} {εA εB : ℤˣ} (h : T.Closed εA εB) : T.swap.Closed εB εA := by
  obtain ⟨x, y, h, h1, h2⟩ := h
  have hl : T.swap.len = T.len := len_beta T
  exact ⟨y, x, swap_isCS h, by rw [hl, h2], by rw [hl, h1]⟩

theorem revA_closed {T : Strip ι} {εA εB : ℤˣ} (h : T.Closed εA εB) : T.revA.Closed εA εB := by
  obtain ⟨x, y, h, h1, h2⟩ := h
  have hl : T.revA.len = T.len := List.length_reverse
  refine ⟨_, y, revA_isCS h, ?_, by rw [hl, h2]⟩
  simp only [hl, Nat.sub_zero, Nat.sub_self]
  linear_combination sg εA * h1 + x T.len * sg_mul_self εA

theorem negRho_closed {T : Strip ι} {εA εB : ℤˣ} (h : T.Closed εA εB) :
    T.negRho.Closed εA εB := by
  obtain ⟨x, y, h, h1, h2⟩ := h
  refine ⟨x, _, negRho_isCS h, h1, ?_⟩
  change -y 0 = sg εB * -y T.len
  linear_combination -h2

theorem revA_revA (T : Strip ι) : T.revA.revA = T := by
  cases T; simp [Strip.revA]

theorem negRho_negRho (T : Strip ι) : T.negRho.negRho = T := by
  cases T; simp [Strip.negRho]

theorem rotA_nil {T : Strip ι} (h : T.α = []) (ε : ℤˣ) : T.rotA ε = T := by
  cases T; simp_all [Strip.rotA]

section Rot

variable {T : Strip ι} {a : ι} {l : List ι} (hα : T.α = a :: l) (ε : ℤˣ)
include hα

theorem rotA_alpha : (T.rotA ε).α = l ++ [a] := by simp [Strip.rotA, hα]

theorem rotA_len : (T.rotA ε).len = l.length + 1 := by simp [Strip.len, rotA_alpha hα]

theorem len_cons : T.len = l.length + 1 := by simp [Strip.len, hα]

theorem rotA_rho_head : (T.rotA ε).ρ a = ε * T.ρ a := by simp [Strip.rotA, hα]

theorem rotA_rho_tail {i : ι} (hi : i ∈ l) : (T.rotA ε).ρ i = T.ρ i := by
  have hn : a ∉ l := (List.nodup_cons.mp (hα ▸ T.nodup)).1
  have : a ≠ i := fun h ↦ hn (h ▸ hi)
  simp [Strip.rotA, hα, this]

theorem rotA_closed {εB : ℤˣ} (h : T.Closed ε εB) : (T.rotA ε).Closed ε εB := by
  obtain ⟨x, y, h, hx, hy⟩ := h
  rw [isCS_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [len_cons hα] at h1 h2 hx hy
  refine ⟨fun j ↦ if j = l.length + 1 then sg ε * x 1 else x (j + 1), y, ?_, ?_, ?_⟩
  · rw [isCS_iff, rotA_len hα]
    refine ⟨fun j hj ↦ ?_, h2, fun i j k hj hk ↦ ?_⟩
    · split_ifs with hj'
      · exact sg_mul_ne (h1 1 (by omega))
      · exact h1 _ (by omega)
    · rw [rotA_alpha hα] at hj
      have hk' : T.β[k]? = some i := hk
      have hlt : j < l.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simpa using this
      have e1 : j ≠ l.length + 1 := by omega
      by_cases hjl : j = l.length
      · subst hjl
        have hi : a = i := by simpa using hj
        subst hi
        obtain ⟨h4, h5⟩ := h3 a 0 k (by simp [hα]) hk'
        rw [zero_add] at h4 h5
        rw [rotA_rho_head hα, sg_mul]
        simp only [e1, ↓reduceIte]
        constructor
        · linear_combination h4 - sg (T.ρ a) * hx
            - sg (T.ρ a) * x 1 * sg_mul_self ε
        · intro h6
          apply h5
          linear_combination sg ε * h6 - x 1 * sg_mul_self ε - hx
      · have hjl' : j < l.length := by omega
        rw [List.getElem?_append_left hjl'] at hj
        have hi : i ∈ l := List.mem_of_getElem? hj
        rw [rotA_rho_tail hα ε hi]
        have e2 : j + 1 ≠ l.length + 1 := by omega
        simp only [e1, e2, ↓reduceIte]
        exact h3 i (j + 1) k (by simpa [hα] using hj) hk'
  · rw [rotA_len hα]
    simp only [↓reduceIte, (Nat.succ_ne_zero l.length).symm, zero_add]
    linear_combination -x 1 * sg_mul_self ε
  · rw [rotA_len hα]; exact hy

theorem closed_of_rotA {εB : ℤˣ} (h : (T.rotA ε).Closed ε εB) : T.Closed ε εB := by
  obtain ⟨x, y, h, hx, hy⟩ := h
  rw [isCS_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [rotA_len hα] at h1 h2 hx hy
  refine ⟨fun j ↦ if j = 0 then sg ε * x l.length else x (j - 1), y, ?_, ?_, ?_⟩
  · rw [isCS_iff, len_cons hα]
    refine ⟨fun j hj ↦ ?_, h2, fun i j k hj hk ↦ ?_⟩
    · split_ifs with hj'
      · exact sg_mul_ne (h1 _ (by omega))
      · exact h1 _ (by omega)
    · rw [hα] at hj
      have hk' : (T.rotA ε).β[k]? = some i := hk
      cases j with
      | zero =>
        have hi : a = i := by simpa using hj
        subst hi
        obtain ⟨h4, h5⟩ := h3 a l.length k (by simp [rotA_alpha hα]) hk'
        rw [rotA_rho_head hα, sg_mul] at h4
        simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self]
        constructor
        · linear_combination h4 - sg (T.ρ a) * hx
        · intro h6
          apply h5
          linear_combination sg ε * h6 - sg ε * hx
            + (x l.length - x (l.length + 1)) * sg_mul_self ε
      | succ j =>
        have hj2 : l[j]? = some i := by simpa using hj
        have hlt : j < l.length := (List.getElem?_eq_some_iff.mp hj2).1
        have h4 := h3 i j k (by rw [rotA_alpha hα, List.getElem?_append_left hlt]; exact hj2) hk'
        rw [rotA_rho_tail hα ε (List.mem_of_getElem? hj2)] at h4
        simpa using h4
  · rw [len_cons hα]
    simp
  · rw [len_cons hα]; exact hy

end Rot

theorem rotA_closed_iff (T : Strip ι) (εA εB : ℤˣ) :
    (T.rotA εA).Closed εA εB ↔ T.Closed εA εB := by
  cases hα : T.α with
  | nil => rw [rotA_nil hα]
  | cons a l => exact ⟨closed_of_rotA hα εA, rotA_closed hα εA⟩

theorem swap_closed_iff (T : Strip ι) (εA εB : ℤˣ) :
    T.swap.Closed εB εA ↔ T.Closed εA εB :=
  ⟨fun h ↦ swap_closed (T := T.swap) h, swap_closed⟩

theorem revA_closed_iff (T : Strip ι) (εA εB : ℤˣ) :
    T.revA.Closed εA εB ↔ T.Closed εA εB :=
  ⟨fun h ↦ revA_revA T ▸ revA_closed h, revA_closed⟩

theorem closedSym : ClosedSymStatement := by
  intro ι _ T εA εB
  refine ⟨rotA_closed_iff T εA εB, ?_, revA_closed_iff T εA εB, ?_,
    ⟨fun h ↦ negRho_negRho T ▸ negRho_closed h, negRho_closed⟩, swap_closed_iff T εA εB⟩
  · exact (swap_closed_iff (T.swap.rotA εB) εB εA).trans
      ((rotA_closed_iff T.swap εB εA).trans (swap_closed_iff T εA εB))
  · exact (swap_closed_iff T.swap.revA εB εA).trans
      ((revA_closed_iff T.swap εB εA).trans (swap_closed_iff T εA εB))

end Sym
end SignedPermutationSnarks
end GraphPuzzles
