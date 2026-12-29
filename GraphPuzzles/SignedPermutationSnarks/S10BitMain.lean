module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Breaks and positive runs (Section 10, the cases `d₁ = 1` and `d₁ = 3`)

Two positive runs with a common label are equal. If exactly one break joins labels of bit `1`, no
label of bit `1` lies on two such breaks. If no break joins labels of bit `0`, every positive run
begins and ends with bit `1`, and its size is odd.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Bit

variable {ι : Type} [DecidableEq ι]

theorem len_β (T : Strip ι) : T.β.length = T.len := T.perm.length_eq.symm

/-- The labels of `C_B` by their cyclic positions, all natural numbers being allowed. -/
theorem exists_walk {T : Strip ι} (hn : 0 < T.len) :
    ∃ x : ℕ → ι, ∀ k, x k ∈ T.α ∧ T.rkB (x k) = k % T.len := by
  have h : ∀ k, ∃ i, i ∈ T.α ∧ T.rkB i = k % T.len := fun k ↦
    Strip.exists_rkB_eq (Nat.mod_lt k hn)
  choose x hx using h
  exact ⟨x, hx⟩

theorem eq_of_rkB {T : Strip ι} {i j : ι} (hi : i ∈ T.α) (hj : j ∈ T.α)
    (h : T.rkB i = T.rkB j) : i = j :=
  T.rkB_injOn (T.mem_labels.mpr hi) (T.mem_labels.mpr hj) h

theorem cycNext_eq {T : Strip ι} {i j : ι} (hj : j ∈ T.α)
    (h : (T.rkB i + 1) % T.len = T.rkB j) : cycNext T.β i = j := by
  have h1 : T.β[(T.rkB i + 1) % T.len]? = some j := T.getElem?_β_iff.mpr ⟨hj, h.symm⟩
  have h2 : cycNext T.β i = T.β.getD ((T.rkB i + 1) % T.len) i := by
    rw [cycNext, len_β]; rfl
  rw [h2, List.getD_eq_getElem?_getD, h1, Option.getD_some]

/-- Lemma 9.4 for a label and the next one. -/
theorem isBreakAt_iff (hB : S9BreakBitStatement) {T : Strip ι} (hT : Odd T.len) {i j : ι}
    (hi : i ∈ T.α) (hj : j ∈ T.α) (h : (T.rkB i + 1) % T.len = T.rkB j) :
    T.IsBreakAt (T.rkB i) ↔ T.bitR i = T.bitR j := by
  rw [(hB ι T hT).1 i hi, cycNext_eq hj h]

/-- The labels at the cyclic positions `s, …, s + ℓ - 1`. -/
theorem mem_run {T : Strip ι} {x : ℕ → ι} (hx : ∀ k, x k ∈ T.α ∧ T.rkB (x k) = k % T.len)
    {s ℓ : ℕ} (hℓ : ℓ ≤ T.len) (a : ι) :
    a ∈ ((T.β.rotate s).take ℓ).toFinset ↔ ∃ j < ℓ, a = x (s + j) := by
  have hget : ∀ j < ℓ, ((T.β.rotate s).take ℓ)[j]? = some (x (s + j)) := by
    intro j hj
    rw [List.getElem?_take_of_lt hj, List.getElem?_rotate (by rw [len_β]; omega), len_β,
      T.getElem?_β_iff, add_comm j s]
    exact ⟨(hx _).1, (hx _).2⟩
  rw [List.mem_toFinset, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    have hj' : j < ℓ := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_take] at this
      omega
    exact ⟨j, hj', Option.some.inj (hj.symm.trans (hget j hj'))⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hget j hj⟩

theorem card_run {T : Strip ι} {s ℓ : ℕ} (hℓ : ℓ ≤ T.len) :
    ((T.β.rotate s).take ℓ).toFinset.card = ℓ := by
  have h : ((T.β.rotate s).take ℓ).Nodup :=
    (List.nodup_rotate.mpr (T.perm.nodup_iff.mp T.nodup)).sublist (List.take_sublist _ _)
  rw [List.toFinset_card_of_nodup h, List.length_take, List.length_rotate, len_β]
  omega

/-- A positive run that meets a positive run is contained in it. -/
theorem posRun_subset {T : Strip ι} {P P' : Finset ι} {r : ι} (h : T.IsPosRun P)
    (h' : T.IsPosRun P') (hr : r ∈ P) (hr' : r ∈ P') : P ⊆ P' := by
  obtain ⟨s, ℓ, hs, -, hℓ, rfl, hin, -, -⟩ := h
  obtain ⟨s', ℓ', hs', -, hℓ', rfl, -, hlast, hfirst⟩ := h'
  have hn : 0 < T.len := by omega
  obtain ⟨x, hx⟩ := exists_walk hn
  have hxx : ∀ {k k'}, x k = x k' ↔ k ≡ k' [MOD T.len] := fun {k k'} ↦
    ⟨fun h ↦ by have := congrArg T.rkB h; rwa [(hx _).2, (hx _).2] at this,
      fun h ↦ eq_of_rkB (hx _).1 (hx _).1 (by rw [(hx _).2, (hx _).2]; exact h)⟩
  -- one step forwards and one step backwards
  have fwd : ∀ j, j + 1 < ℓ → x (s + j) ∈ ((T.β.rotate s').take ℓ').toFinset →
      x (s + (j + 1)) ∈ ((T.β.rotate s').take ℓ').toFinset := by
    intro j hj hm
    obtain ⟨u, hu, e⟩ := (mem_run hx hℓ' _).mp hm
    have e := hxx.mp e
    refine (mem_run hx hℓ' _).mpr ⟨u + 1, ?_, hxx.mpr (e.add_right 1)⟩
    by_contra hc
    refine hin j hj ?_
    rw [show (s + j) % T.len = (s' + u) % T.len from e, show s' + u = s' + ℓ' - 1 by omega]
    exact hlast
  have bwd : ∀ j, j + 1 < ℓ → x (s + (j + 1)) ∈ ((T.β.rotate s').take ℓ').toFinset →
      x (s + j) ∈ ((T.β.rotate s').take ℓ').toFinset := by
    intro j hj hm
    obtain ⟨u, hu, e⟩ := (mem_run hx hℓ' _).mp hm
    have e := hxx.mp e
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · exfalso
      refine hin j hj ?_
      have e2 : s + j ≡ s' + T.len - 1 [MOD T.len] := by
        refine Nat.ModEq.add_right_cancel' 1 ?_
        rw [show s' + T.len - 1 + 1 = s' + T.len by omega]
        exact e.trans (Nat.add_mod_right _ _).symm
      rw [show (s + j) % T.len = _ from e2]
      exact hfirst
    · refine (mem_run hx hℓ' _).mpr ⟨u - 1, by omega, hxx.mpr ?_⟩
      refine Nat.ModEq.add_right_cancel' 1 ?_
      rw [show s' + (u - 1) + 1 = s' + u by omega]
      exact e
  obtain ⟨j, hj, rfl⟩ := (mem_run hx hℓ _).mp hr
  have up : ∀ t, j + t < ℓ → x (s + (j + t)) ∈ ((T.β.rotate s').take ℓ').toFinset := by
    intro t
    induction t with
    | zero => exact fun _ ↦ hr'
    | succ t ih => exact fun ht ↦ fwd (j + t) ht (ih (by omega))
  have down : ∀ t ≤ j, x (s + (j - t)) ∈ ((T.β.rotate s').take ℓ').toFinset := by
    intro t
    induction t with
    | zero => exact fun _ ↦ hr'
    | succ t ih =>
      intro ht
      refine bwd (j - (t + 1)) (by omega) ?_
      rw [show j - (t + 1) + 1 = j - t by omega]
      exact ih (by omega)
  intro a ha
  obtain ⟨i, hi, rfl⟩ := (mem_run hx hℓ _).mp ha
  rcases Nat.le_total j i with h | h
  · have := up (i - j) (by omega)
    rwa [show j + (i - j) = i by omega] at this
  · have := down (j - i) (by omega)
    rwa [show j - (j - i) = i by omega] at this

/-- Two `B`-adjacent labels of equal bit `b` give a break counted by `d_b`, at the position of the
first of them. -/
theorem break_of_bAdj (hB : S9BreakBitStatement) {T : Strip ι} (hT : Odd T.len) {b : Bool}
    {i j : ι} (h : T.BAdj i j) (hi : T.bitR i = b) (hj : T.bitR j = b) :
    ∃ k, (k < T.len ∧ T.IsBreakAt k ∧ ∀ a, T.β[k]? = some a → T.bitR a = b) ∧
      ((T.rkB i = k ∧ T.rkB j = (k + 1) % T.len) ∨
        (T.rkB j = k ∧ T.rkB i = (k + 1) % T.len)) := by
  have key : ∀ i j : ι, i ∈ T.α → j ∈ T.α → (T.rkB i + 1) % T.len = T.rkB j → T.bitR i = b →
      T.bitR j = b → T.rkB i < T.len ∧ T.IsBreakAt (T.rkB i) ∧
        ∀ a, T.β[T.rkB i]? = some a → T.bitR a = b := by
    intro i j hi hj h hbi hbj
    refine ⟨Strip.rkB_lt hi, (isBreakAt_iff hB hT hi hj h).mpr (hbi.trans hbj.symm), ?_⟩
    intro a ha
    obtain ⟨ha, e⟩ := T.getElem?_β_iff.mp ha
    rw [eq_of_rkB ha hi e, hbi]
  obtain ⟨hia, hja, -, h | h⟩ := T.bAdj_iff.mp h
  · exact ⟨_, key i j hia hja h hi hj, Or.inl ⟨rfl, h.symm⟩⟩
  · exact ⟨_, key j i hja hia h hj hi, Or.inr ⟨rfl, h.symm⟩⟩

/-- *The case `d₁ = 1`*: there are not two breaks of bit `1` at one label. -/
theorem unique_break (hB : S9BreakBitStatement) {T : Strip ι} (hT : Odd T.len)
    (h1 : T.breaksOfBit true = 1) {r s q : ι} (hrs : T.BAdj r s) (hsq : T.BAdj s q)
    (hr : T.bitR r = true) (hs : T.bitR s = true) (hq : T.bitR q = true) : q = r := by
  classical
  obtain ⟨k, hk, h⟩ := break_of_bAdj hB hT hrs hr hs
  obtain ⟨k', hk', h'⟩ := break_of_bAdj hB hT hsq hs hq
  have e : k = k' := by
    rw [Strip.breaksOfBit] at h1
    exact Finset.card_le_one.mp h1.le k
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk.2⟩) k'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'.1, hk'.2⟩)
  subst e
  obtain ⟨hra, hsa, hne, -⟩ := T.bAdj_iff.mp hrs
  obtain ⟨-, hqa, hne', -⟩ := T.bAdj_iff.mp hsq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact absurd (eq_of_rkB hra hsa (h1.trans h3.symm)) hne
  · exact eq_of_rkB hqa hra (h3.trans h1.symm)
  · exact eq_of_rkB hqa hra (h4.trans h2.symm)
  · exact absurd (eq_of_rkB hsa hqa (h1.trans h3.symm)) hne'

/-- *The case `d₁ = 3`*: if all breaks join labels of bit `1`, the positive runs are odd. -/
theorem odd_posRun (hB : S9BreakBitStatement) {T : Strip ι} (hT : Odd T.len)
    (h0 : T.breaksOfBit false = 0) {P : Finset ι} (hP : T.IsPosRun P) : Odd P.card := by
  classical
  obtain ⟨s, ℓ, hs, hℓ1, hℓ, rfl, hin, hlast, hfirst⟩ := hP
  rw [card_run hℓ]
  obtain ⟨x, hx⟩ := exists_walk hT.pos
  have hbr : ∀ k, T.IsBreakAt (k % T.len) ↔ T.bitR (x k) = T.bitR (x (k + 1)) := fun k ↦ by
    rw [← (hx k).2]
    exact isBreakAt_iff hB hT (hx k).1 (hx _).1 (by rw [(hx k).2, (hx _).2, Nat.mod_add_mod])
  have hbit : ∀ k, T.IsBreakAt (k % T.len) → T.bitR (x k) = true := by
    intro k hk
    by_contra hc
    rw [Strip.breaksOfBit, Finset.card_eq_zero] at h0
    refine Finset.notMem_empty (k % T.len) (h0 ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hT.pos), hk, fun a ha ↦ ?_⟩)
    obtain ⟨ha, e⟩ := T.getElem?_β_iff.mp ha
    rw [eq_of_rkB ha (hx k).1 (e.trans (hx k).2.symm)]
    exact Bool.eq_false_iff.mpr hc
  have hstart : T.bitR (x s) = true := by
    have h1 := hbit _ hfirst
    rw [(hbr _).mp hfirst, show s + T.len - 1 + 1 = s + T.len by omega] at h1
    rwa [eq_of_rkB (hx (s + T.len)).1 (hx s).1
      (by rw [(hx _).2, (hx _).2, Nat.add_mod_right])] at h1
  have halt : ∀ j < ℓ, (T.bitR (x (s + j)) = true ↔ Even j) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ by simp [hstart]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (hbr (s + j)).not.mp (hin j hj)
      rw [Nat.even_add_one, ← h1, ← add_assoc]
      revert h2
      cases T.bitR (x (s + j)) <;> cases T.bitR (x (s + j + 1)) <;> decide
  have h1 := hbit _ hlast
  rw [show s + ℓ - 1 = s + (ℓ - 1) by omega, halt (ℓ - 1) (by omega), Nat.even_iff] at h1
  rw [Nat.odd_iff]
  omega

/-- *The cases `d₁ = 1` and `d₁ = 3`* of the proof of Proposition 10.3. -/
theorem s10BitRunStatement (hB : S9BreakBitStatement) : S10BitRunStatement := fun _ _ _ hT _ ↦
  ⟨fun _ _ _ h h' hr hr' ↦
      Finset.Subset.antisymm (posRun_subset h h' hr hr') (posRun_subset h' h hr' hr),
    fun h1 _ _ _ hrs hsq hr hs hq ↦ unique_break hB hT h1 hrs hsq hr hs hq,
    fun h0 _ hP ↦ odd_posRun hB hT h0 hP⟩

end S10Bit
end SignedPermutationSnarks
end GraphPuzzles
