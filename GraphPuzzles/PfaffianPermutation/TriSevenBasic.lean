module

public import GraphPuzzles.PfaffianPermutation.StatementsTri
public import GraphPuzzles.PfaffianPermutation.BasicMain

@[expose] public section

/-!
# The case `m = 7` of Lemma 3.1: positions, ranks and the enumeration

* `cyc a b c`: the numbers `a, b, c` are in cyclic order. `triple_cyc` is the triple rule for the
  positions read from any two labels.
* `rk g v` is the rank of the position `v` relative to seven positions `g 0 < … < g 6`: it is
  `2 * k` for `v = g k` and `2 * k + 1` for `v` between `g k` and the next one.
* `Valid i r s`: the ranks `r`, `s` on the two rows allowed for a copy of the label `i`.
* `outside`: the enumeration of the places of an outside label.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriSeven

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation Basic

variable {n : ℕ}

/-- The numbers `a, b, c` are in cyclic order. -/
def cyc (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

instance (a b c : ℕ) : Decidable (cyc a b c) := by unfold cyc; infer_instance

theorem off_lt_n (o x : Fin n) : off o x < n := by
  have := x.isLt
  have := o.isLt
  rw [off_eq]
  split_ifs <;> omega

theorem off_inj {o x y : Fin n} (h : off o x = off o y) : x = y := by
  have := x.isLt
  have := y.isLt
  have := o.isLt
  apply Fin.ext
  rw [off_eq, off_eq] at h
  split_ifs at h <;> omega

theorem off_surj (o : Fin n) {v : ℕ} (hv : v < n) : ∃ x, off o x = v := by
  have := o.isLt
  by_cases h : o.val + v < n
  · refine ⟨⟨o.val + v, h⟩, ?_⟩
    rw [off_eq]
    simp
  · refine ⟨⟨o.val + v - n, by omega⟩, ?_⟩
    rw [off_eq]
    simp only
    split_ifs <;> omega

theorem off_cyc (o : Fin n) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    off x y < off x z ↔ cyc (off o x) (off o y) (off o z) := by
  have := val_ne hxy
  have := val_ne hyz
  have := val_ne hxz
  have := x.isLt
  have := y.isLt
  have := z.isLt
  have := o.isLt
  simp only [off_eq, cyc]
  split_ifs <;> omega

theorem finRotate_val (x : Fin n) :
    (finRotate n x).val = if x.val + 1 = n then 0 else x.val + 1 := by
  have := x.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

/-- `b` follows `a` on a row with `n` positions. -/
def Succ (n a b : ℕ) : Prop := a + 1 = b ∨ (a + 1 = n ∧ b = 0)

theorem rotate_of_succ {o x y : Fin n} (h : Succ n (off o x) (off o y)) : finRotate n x = y := by
  have := x.isLt
  have := y.isLt
  have := o.isLt
  apply Fin.ext
  rw [finRotate_val]
  unfold Succ at h
  rw [off_eq, off_eq] at h
  split_ifs at h ⊢ <;> omega

/-- The triple rule for positions. -/
theorem triple_cyc (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (o o' : Fin n) {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (cyc (off o x) (off o y) (off o z) ↔ cyc (off o' (π x)) (off o' (π y)) (off o' (π z))) ↔
      ((if Agree π x y then 1 else 0) + (if Agree π y z then 1 else 0) +
        (if Agree π x z then 1 else 0)) % 2 = 1 := by
  have i := π.injective
  have h := tripleStatement n π hn x y z hxy hyz hxz
  rw [off_cyc o hxy hyz hxz, off_cyc o' (i.ne hxy) (i.ne hyz) (i.ne hxz),
    count_triple π hn hxy hyz hxz] at h
  simp only [agree_symm π hn z x] at h
  exact h

/-! ### Ranks -/

/-- The rank of the position `v` relative to the seven positions `g`. -/
def rk (g : Fin 7 → ℕ) (v : ℕ) : ℕ :=
  (∑ j, if g j < v then 1 else 0) + (∑ j, if g j ≤ v then 1 else 0) - 1

theorem rk_mono (g : Fin 7 → ℕ) {u v : ℕ} (h : u ≤ v) : rk g u ≤ rk g v := by
  unfold rk
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add <;> apply Finset.sum_le_sum <;> intro j _ <;> split_ifs <;> omega

theorem lt_of_rk {g : Fin 7 → ℕ} {u v : ℕ} (h : rk g u < rk g v) : u < v := by
  by_contra h'
  have := rk_mono g (not_lt.1 h')
  omega

theorem rk_spec {g : Fin 7 → ℕ} (hg : StrictMono g) (h0 : g 0 = 0) (v : ℕ) :
    ∃ k : Fin 7, (v = g k ∧ rk g v = 2 * k.val) ∨ ((∀ j, v ≠ g j) ∧ rk g v = 2 * k.val + 1) := by
  have h1 : g 0 < g 1 := hg (by decide)
  have h2 : g 1 < g 2 := hg (by decide)
  have h3 : g 2 < g 3 := hg (by decide)
  have h4 : g 3 < g 4 := hg (by decide)
  have h5 : g 4 < g 5 := hg (by decide)
  have h6 : g 5 < g 6 := hg (by decide)
  have key : ∀ k : Fin 7, g k ≤ v → (∀ j, k < j → v < g j) →
      rk g v = 2 * k.val + if v = g k then 0 else 1 := by
    intro k hk hj
    have e1 : ∀ j, (g j ≤ v) ↔ j ≤ k := fun j ↦
      ⟨fun h ↦ not_lt.1 fun h' ↦ absurd (hj j h') (not_lt.2 h), fun h ↦ (hg.monotone h).trans hk⟩
    have e2 : ∀ j, (g j < v) ↔ (j < k ∨ (j = k ∧ v ≠ g k)) := by
      intro j
      rcases lt_trichotomy j k with h | h | h
      · simp only [h, true_or, iff_true]
        exact (hg h).trans_le hk
      · subst h
        simp only [lt_irrefl, false_or, true_and]
        omega
      · simp only [h.asymm, h.ne', false_and, or_self, iff_false, not_lt]
        exact (hj j h).le
    unfold rk
    simp only [e1, e2]
    by_cases hv : v = g k
    · simp only [hv, ne_eq, not_true_eq_false, and_false, or_false, ↓reduceIte]
      clear e1 e2 hk hj hv
      revert k
      decide
    · simp only [hv, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
      clear e1 e2 hk hj hv
      revert k
      decide
  have ex : ∃ k : Fin 7, g k ≤ v ∧ ∀ j, k < j → v < g j := by
    have hne : (Finset.univ.filter fun k : Fin 7 ↦ g k ≤ v).Nonempty :=
      ⟨0, by simp [h0]⟩
    refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun j hj ↦ ?_⟩
    by_contra h
    exact absurd (Finset.le_max' _ j (by simpa using not_lt.1 h)) (not_le.2 hj)
  obtain ⟨k, hk, hj⟩ := ex
  refine ⟨k, ?_⟩
  have h := key k hk hj
  by_cases hv : v = g k
  · exact .inl ⟨hv, by simpa only [hv, ↓reduceIte, add_zero] using h⟩
  · simp only [hv, ↓reduceIte] at h
    refine .inr ⟨fun j e ↦ ?_, h⟩
    rcases lt_trichotomy j k with l | l | l
    · have := hg l; omega
    · exact hv (l ▸ e)
    · have := hj j l; omega

theorem rk_self {g : Fin 7 → ℕ} (hg : StrictMono g) (h0 : g 0 = 0) (k : Fin 7) :
    rk g (g k) = 2 * k.val := by
  obtain ⟨j, ⟨h, h'⟩ | ⟨h, _⟩⟩ := rk_spec hg h0 (g k)
  · rw [hg.injective h, ← hg.injective h, h', hg.injective h]
  · exact absurd rfl (h k)

theorem cyc_rk (g : Fin 7 → ℕ) {a b c : ℕ} (h1 : rk g a ≠ rk g b) (h2 : rk g b ≠ rk g c)
    (h3 : rk g a ≠ rk g c) : cyc a b c ↔ cyc (rk g a) (rk g b) (rk g c) := by
  have t : ∀ {u v}, rk g u ≠ rk g v → (u < v ↔ rk g u < rk g v) := fun {u v} h ↦
    ⟨fun h' ↦ lt_of_le_of_ne (rk_mono g h'.le) h, lt_of_rk⟩
  unfold cyc
  rw [t h1, t h2, t h3.symm]

/-! ### Finite checks -/

/-- The place on the row `B` of the label `i` of the cycle. -/
def plB (i : Fin 7) : Fin 7 := 4 * i

/-- The ranks on the two rows of a label with the neighbours of `i`. -/
def Valid (i : Fin 7) (r s : ℕ) : Prop :=
  (r = 2 * i.val ∧ s = 2 * (plB i).val) ∨
    (r = 2 * i.val + 1 ∧ s = (2 * (plB i).val + 13) % 14) ∨
      (r = (2 * i.val + 13) % 14 ∧ s = 2 * (plB i).val + 1)

instance (i : Fin 7) (r s : ℕ) : Decidable (Valid i r s) := by unfold Valid; infer_instance

/-- The enumeration of the places of an outside label with the set `a` of neighbours, without a
triangle and without a cycle of length five. -/
theorem outside : ∀ a : Fin 7 → Bool, (∀ k, ¬ (a k = true ∧ a (k + 4) = true)) →
    (∀ k, ¬ (a k = true ∧ a (k + 5) = true)) → ∀ p q : Fin 7,
    (∀ j k : Fin 7, j < k →
      ((cyc (2 * p.val + 1) (2 * j.val) (2 * k.val) ↔
        cyc (2 * q.val + 1) (2 * (plB j).val) (2 * (plB k).val)) ↔
      ((if a j = true then 1 else 0) + (if k = j + 4 ∨ j = k + 4 then 1 else 0) +
        (if a k = true then 1 else 0)) % 2 = 1)) →
    ∃ i : Fin 7, (∀ k, a k = true ↔ (k = i + 4 ∨ i = k + 4)) ∧
      Valid i (2 * p.val + 1) (2 * q.val + 1) := by
  decide +kernel

/-- `cyc u v w` in terms of ranks, `β` telling whether `u < v`. -/
def cycb (β : Bool) (u v w : ℕ) : Prop :=
  (β = true ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ β = true)

instance (β : Bool) (u v w : ℕ) : Decidable (cycb β u v w) := by unfold cycb; infer_instance

/-- The rank `s` on the row `B` allowed for a copy of `i`. -/
def ValidB (i : Fin 7) (s : ℕ) : Prop :=
  s = 2 * (plB i).val ∨ s = (2 * (plB i).val + 13) % 14 ∨ s = 2 * (plB i).val + 1

instance (i : Fin 7) (s : ℕ) : Decidable (ValidB i s) := by unfold ValidB; infer_instance

theorem Valid.b {i : Fin 7} {r s : ℕ} (h : Valid i r s) : ValidB i s := by
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- On the row `B` a copy of a neighbour `j` of `i` does not stand between two copies of `i`. -/
theorem arc : ∀ i j : Fin 7, (j = i + 4 ∨ i = j + 4) → ∀ s : Fin 14, ValidB i s.val →
    ∀ s' : Fin 14, ValidB i s'.val → ∀ t : Fin 14, ValidB j t.val → ∀ β : Bool,
    (s'.val < s.val → β = true) → (s.val < s'.val → β = false) →
    cycb β s'.val s.val (2 * (plB (i + 5)).val) →
      cycb β s'.val s.val t.val ∧ t ≠ s ∧ t ≠ s' := by
  decide +kernel

theorem ref_ne : ∀ i : Fin 7, ∀ s : Fin 14, ValidB i s.val →
    2 * (plB (i + 5)).val ≠ s.val := by decide +kernel

/-- A label that stands after `f i` on `A`, before the next label of the cycle. -/
theorem next_type : ∀ i k : Fin 7, ∀ s : Fin 14, Valid k (2 * i.val + 1) s.val →
    k = i ∨ (k = i + 1 ∧ (2 * (plB i).val ≠ s.val ∧ s.val ≠ (2 * (plB i).val + 13) % 14 ∧
      cyc (2 * (plB i).val) s.val ((2 * (plB i).val + 13) % 14))) := by
  decide +kernel

/-- A label that stands before `f i` on `A`, after the previous label of the cycle. -/
theorem prev_type : ∀ i k : Fin 7, ∀ s : Fin 14, Valid k ((2 * i.val + 13) % 14) s.val →
    k = i ∨ (i = k + 1 ∧ (2 * (plB i).val ≠ s.val ∧ s.val ≠ 2 * (plB i).val + 1 ∧
      cyc (2 * (plB i).val + 1) s.val (2 * (plB i).val))) := by
  decide +kernel

end TriSeven
end PfaffianPermutation
end GraphPuzzles
