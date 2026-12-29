module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# The flow of the forced display (end of Section 11)

* `s11SeqStatement`: the cyclic sequence of blocks `1, 2, 3` and `1, 2, 3, 4` has non-zero values,
  and any three consecutive values are different.
* `s11DirStatement`: in one of the two directions of `C_A` the next label is two places further
  along `C_B`.
* `s11BalanceStatement`: the explicit solution of the balance system.
* `s11FlowStatement`: the forced display with `n ≥ 7` has a nowhere-zero `𝔽₅`-flow.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Flo

variable {ι : Type} [DecidableEq ι]

/-! ## Next and previous labels in a cyclic order -/

theorem pred_mod {k n : ℕ} (hk : k < n) :
    (k + n - 1) % n = if k = 0 then n - 1 else k - 1 := by
  split_ifs with h
  · subst h
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show k + n - 1 = k - 1 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem succ_mod {k n : ℕ} (hk : k < n) :
    (k + 1) % n = if k + 1 = n then 0 else k + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem idxOf_getD {l : List ι} (hl : l.Nodup) (i : ι) {m : ℕ} (hm : m < l.length) :
    l.idxOf (l.getD m i) = m := by
  rw [show l.getD m i = l[m] by simp [hm]]
  exact hl.idxOf_getElem _ hm

omit [DecidableEq ι] in
theorem getD_mem (l : List ι) (i : ι) {m : ℕ} (hm : m < l.length) : l.getD m i ∈ l := by
  rw [show l.getD m i = l[m] by simp [hm]]
  exact List.getElem_mem hm

theorem cycPrev_mem {l : List ι} {i : ι} (hi : i ∈ l) : cycPrev l i ∈ l :=
  getD_mem l i (Nat.mod_lt _ (List.length_pos_of_mem hi))

theorem cycNext_mem {l : List ι} {i : ι} (hi : i ∈ l) : cycNext l i ∈ l :=
  getD_mem l i (Nat.mod_lt _ (List.length_pos_of_mem hi))

theorem idxOf_cycPrev_mod {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.idxOf (cycPrev l i) = (l.idxOf i + l.length - 1) % l.length :=
  idxOf_getD hl i (Nat.mod_lt _ (List.length_pos_of_mem hi))

theorem idxOf_cycPrev {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.idxOf (cycPrev l i) = if l.idxOf i = 0 then l.length - 1 else l.idxOf i - 1 := by
  rw [idxOf_cycPrev_mod hl hi, pred_mod (List.idxOf_lt_length_iff.mpr hi)]

theorem idxOf_cycNext {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.idxOf (cycNext l i) = if l.idxOf i + 1 = l.length then 0 else l.idxOf i + 1 := by
  rw [← succ_mod (List.idxOf_lt_length_iff.mpr hi)]
  exact idxOf_getD hl i (Nat.mod_lt _ (List.length_pos_of_mem hi))

theorem eq_of_idxOf {l : List ι} {i j : ι} (hi : i ∈ l) (h : l.idxOf i = l.idxOf j) : i = j :=
  (List.idxOf_inj hi).mp h

theorem cycPrev_cycNext {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycPrev l (cycNext l i) = i := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  refine eq_of_idxOf (cycPrev_mem (cycNext_mem hi)) ?_
  rw [idxOf_cycPrev hl (cycNext_mem hi), idxOf_cycNext hl hi]
  by_cases h : l.idxOf i + 1 = l.length
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte, Nat.succ_ne_zero]
    omega

theorem cycPrev_cycPrev_ne {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i : ι}
    (hi : i ∈ l) : cycPrev l (cycPrev l i) ≠ i := by
  intro h
  have hk := List.idxOf_lt_length_iff.mpr hi
  have h' := congrArg l.idxOf h
  rw [idxOf_cycPrev hl (cycPrev_mem hi), idxOf_cycPrev hl hi] at h'
  split_ifs at h' <;> omega

theorem cycAdj_cycPrev {l : List ι} (hl : l.Nodup) (h2 : 2 ≤ l.length) {i : ι} (hi : i ∈ l) :
    Strip.CycAdj l (cycPrev l i) i := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  have hp := idxOf_cycPrev hl hi
  have hlt := List.idxOf_lt_length_iff.mpr (cycPrev_mem hi)
  refine ⟨cycPrev_mem hi, hi, fun h ↦ ?_, Or.inl ?_⟩
  · rw [h] at hp
    split_ifs at hp <;> omega
  · rw [succ_mod hlt, hp]
    split_ifs <;> omega

theorem idxOf_reverse {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    l.reverse.idxOf i = l.length - 1 - l.idxOf i := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  have hm : l.length - 1 - l.idxOf i < l.reverse.length := by
    rw [List.length_reverse]; omega
  have hg : l.reverse[l.length - 1 - l.idxOf i] = i := by
    rw [List.getElem_reverse]
    have : l.length - 1 - (l.length - 1 - l.idxOf i) = l.idxOf i := by omega
    simp [this]
  have := (List.nodup_reverse.mpr hl).idxOf_getElem _ hm
  rwa [hg] at this

theorem cycPrev_reverse {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycPrev l.reverse i = cycNext l i := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  have hi' : i ∈ l.reverse := List.mem_reverse.mpr hi
  have hm : cycPrev l.reverse i ∈ l := List.mem_reverse.mp (cycPrev_mem hi')
  have h1 := idxOf_cycPrev (List.nodup_reverse.mpr hl) hi'
  rw [idxOf_reverse hl hm, idxOf_reverse hl hi, List.length_reverse] at h1
  have hlt := List.idxOf_lt_length_iff.mpr hm
  refine eq_of_idxOf hm ?_
  rw [idxOf_cycNext hl hi]
  split_ifs at h1 ⊢ <;> omega

/-! ## The sequence -/

theorem cast_ne {a b : ℕ} (ha : a < 5) (hb : b < 5) (h : a ≠ b) : (a : ZMod 5) ≠ (b : ZMod 5) := by
  intro he
  have := (ZMod.natCast_eq_natCast_iff' a b 5).mp he
  omega

/-- The values of `S11seq` as natural numbers. -/
def val (n j : ℕ) : ℕ :=
  if j < 4 * (n % 3) then 1 + j % 4 else 1 + (j - 4 * (n % 3)) % 3

theorem seq_eq (n j : ℕ) : S11seq n j = (val n j : ZMod 5) := by
  unfold S11seq val
  split_ifs <;> rfl

theorem val_bounds (n j : ℕ) : 1 ≤ val n j ∧ val n j < 5 := by
  unfold val
  split_ifs <;> omega

theorem pred_pred_mod {j n : ℕ} (hn : 2 ≤ n) (hj : j < n) :
    (j + n - 2) % n = if j < 2 then j + n - 2 else j - 2 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show j + n - 2 = j - 2 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem val_ne {n j : ℕ} (hn : 7 ≤ n) (hj : j < n) :
    val n j ≠ val n ((j + n - 1) % n) ∧ val n j ≠ val n ((j + n - 2) % n) := by
  rw [pred_mod hj, pred_pred_mod (by omega) hj]
  unfold val
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h <;> rw [h] <;> constructor <;> split_ifs <;> omega

/-- **(85)**: the values are non-zero, and three cyclically consecutive values are different. -/
theorem s11SeqStatement : S11SeqStatement := by
  intro n j hn hj
  obtain ⟨h1, h2⟩ := val_ne hn hj
  have hb := val_bounds n
  simp only [seq_eq]
  refine ⟨?_, cast_ne (hb _).2 (hb _).2 h1, cast_ne (hb _).2 (hb _).2 h2⟩
  have := cast_ne (hb j).2 (by omega : 0 < 5) (by have := (hb j).1; omega)
  simpa using this

/-! ## The direction of `C_A` -/

/-- In one of the two directions of `C_A` the next label is two places further along `C_B`. -/
theorem s11DirStatement : S11DirStatement := by
  intro ι _ T h5 h2
  have hα := T.nodup
  have hβ : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have h3 : 3 ≤ T.α.length := by have : T.len = T.α.length := rfl; omega
  have hmem : ∀ {i}, i ∈ T.α → i ∈ T.β := fun h ↦ T.perm.mem_iff.mp h
  -- two steps back undo two steps forward
  have hback : ∀ i ∈ T.α, T.S11prv true (T.S11prv true (T.S11two i)) = i := by
    intro i hi
    change cycPrev T.β (cycPrev T.β (cycNext T.β (cycNext T.β i))) = i
    rw [cycPrev_cycNext hβ (cycNext_mem (hmem hi)), cycPrev_cycNext hβ (hmem hi)]
  have hinj : ∀ i ∈ T.α, ∀ j ∈ T.α, T.S11two i = T.S11two j → i = j := by
    intro i hi j hj h
    rw [← hback i hi, h, hback j hj]
  have hor : ∀ i ∈ T.α, i = T.S11two (cycPrev T.α i) ∨ cycPrev T.α i = T.S11two i :=
    fun i hi ↦ h2.2 _ _ (cycAdj_cycPrev hα (by omega) hi)
  -- the choice is the same for consecutive labels
  have hstep : ∀ i ∈ T.α, (i = T.S11two (cycPrev T.α i) ↔
      cycPrev T.α i = T.S11two (cycPrev T.α (cycPrev T.α i))) := by
    intro i hi
    have hp := cycPrev_mem hi
    have hne := cycPrev_cycPrev_ne hα h3 hi
    constructor
    · intro h
      exact (hor _ hp).resolve_right fun h' ↦ hne (h'.trans h.symm)
    · intro h
      exact (hor i hi).resolve_right fun h' ↦
        hne (hinj _ (cycPrev_mem hp) _ hi (h.symm.trans h'))
  have hall : ∀ k, ∀ i ∈ T.α, ∀ j ∈ T.α, T.α.idxOf i = k → T.α.idxOf j = 0 →
      (i = T.S11two (cycPrev T.α i) ↔ j = T.S11two (cycPrev T.α j)) := by
    intro k
    induction k with
    | zero =>
      intro i hi j _ h h'
      rw [eq_of_idxOf hi (h.trans h'.symm)]
    | succ k ih =>
      intro i hi j hj h h'
      rw [hstep i hi]
      refine ih _ (cycPrev_mem hi) j hj ?_ h'
      rw [idxOf_cycPrev hα hi, h]
      simp
  have h0 : 0 < T.α.length := by omega
  have hz : T.α.idxOf T.α[0] = 0 := hα.idxOf_getElem _ h0
  by_cases hc : T.α[0] = T.S11two (cycPrev T.α T.α[0])
  · refine ⟨true, fun i hi ↦ ?_⟩
    have h := (hall _ i hi _ (List.getElem_mem h0) rfl hz).mpr hc
    change cycPrev T.α i = _
    conv_rhs => rw [h]
    exact (hback _ (cycPrev_mem hi)).symm
  · refine ⟨false, fun i hi ↦ ?_⟩
    have hq := cycNext_mem hi
    have h := (hor _ hq).resolve_left
      fun h' ↦ hc ((hall _ _ hq _ (List.getElem_mem h0) rfl hz).mp h')
    rw [cycPrev_cycNext hα hi] at h
    change cycPrev T.α.reverse i = _
    rw [cycPrev_reverse hα hi]
    conv_rhs => rw [h]
    exact (hback _ hq).symm

/-! ## The flow -/

theorem unit_mul_ne : ∀ (b : Bool) (x y : ZMod 5), x ≠ y →
    (if b then (1 : ZMod 5) else -1) * (x - y) ≠ 0 := by decide

/-- **(86)**: `φ_i = x_i`, `ψ_i = (-1)^{1+R} (x_i - x_{i-1})` solve the balance system. -/
theorem s11BalanceStatement : S11BalanceStatement := by
  intro ι _ T d h7 hR hd i hi
  have hβ : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  have hiα : i ∈ T.α := by
    cases d
    · exact List.mem_reverse.mp hi
    · exact hi
  have hiβ : i ∈ T.β := T.perm.mem_iff.mp hiα
  have hpβ : T.S11prv true i ∈ T.β := cycPrev_mem hiβ
  have hpα : T.S11prv true i ∈ T.α := T.perm.mem_iff.mpr hpβ
  have hk : T.rkB i < T.len := hlen ▸ List.idxOf_lt_length_iff.mpr hiβ
  have r1 : T.rkB (T.S11prv true i) = (T.rkB i + T.len - 1) % T.len := by
    rw [← hlen]; exact idxOf_cycPrev_mod hβ hiβ
  have r2 : T.rkB (T.S11prv true (T.S11prv true i)) = (T.rkB i + T.len - 2) % T.len := by
    have h : T.rkB (T.S11prv true (T.S11prv true i)) =
        (T.rkB (T.S11prv true i) + T.len - 1) % T.len := by
      rw [← hlen]; exact idxOf_cycPrev_mod hβ hpβ
    have hlt : T.rkB (T.S11prv true i) < T.len := by rw [r1]; exact Nat.mod_lt _ (by omega)
    rw [h, pred_mod hlt, r1, pred_mod hk, pred_pred_mod (by omega) hk]
    split_ifs <;> omega
  obtain ⟨s0, s1, s2⟩ := s11SeqStatement T.len (T.rkB i) h7 hk
  rw [← r1] at s1
  rw [← r2] at s2
  rw [hd i hiα]
  refine ⟨s0, unit_mul_ne _ _ _ s1, s2, ?_⟩
  change T.S11psi i + T.S11psi (T.S11prv true i) = _
  unfold Strip.S11psi
  rw [hR _ hpα i hiα]
  ring

/-- The forced display of length `n ≥ 7` has a nowhere-zero `𝔽₅`-flow. -/
theorem s11FlowStatement (hB : S9BalanceStatement) : S11FlowStatement := by
  intro ι _ T hodd h7 hF
  obtain ⟨d, hd⟩ := s11DirStatement ι T (by omega) hF.two
  exact (hB ι T d true hodd (by omega)).mpr
    ⟨_, _, s11BalanceStatement ι T d h7 hF.bits hd⟩

end S11Flo
end SignedPermutationSnarks
end GraphPuzzles
