module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Positions on a cyclic row, and a path with one change

`pos l d t` is the entry of `l` at the cyclic position `t`. `arcSide` is the description of the part
of an arc on one side of the only edge on which a function `κ` changes.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Sid

variable {ι : Type} [DecidableEq ι]

/-- The entry at the cyclic position `t`. -/
def pos (l : List ι) (z : ι) (t : ℕ) : ι := l.getD (t % l.length) z

omit [DecidableEq ι] in
theorem pos_get {l : List ι} (h0 : 0 < l.length) (z : ι) (t : ℕ) :
    l[t % l.length]? = some (pos l z t) := by
  have h := Nat.mod_lt t h0
  simp [pos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem idxOf_of_get {l : List ι} (hl : l.Nodup) {k : ℕ} {i : ι} (h : l[k]? = some i) :
    l.idxOf i = k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact hl.idxOf_getElem k hk

theorem idxOf_pos {l : List ι} (hl : l.Nodup) (h0 : 0 < l.length) (z : ι) (t : ℕ) :
    l.idxOf (pos l z t) = t % l.length := idxOf_of_get hl (pos_get h0 z t)

theorem cycNext_of_get {l : List ι} {i j : ι}
    (h : l[(l.idxOf i + 1) % l.length]? = some j) : cycNext l i = j := by
  simp [cycNext, List.getD_eq_getElem?_getD, h]

theorem cycNext_pos {l : List ι} (hl : l.Nodup) (h0 : 0 < l.length) (z : ι) (t : ℕ) :
    cycNext l (pos l z t) = pos l z (t + 1) := by
  apply cycNext_of_get
  rw [idxOf_pos hl h0, Nat.mod_add_mod]
  exact pos_get h0 z _

theorem mem_rot_take {l : List ι} (h0 : 0 < l.length) {r m : ℕ} (hm : m ≤ l.length) (z i : ι) :
    i ∈ ((l.rotate r).take m).toFinset ↔ ∃ j < m, pos l z (r + j) = i := by
  rw [List.mem_toFinset, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, by omega, ?_⟩
    have h := pos_get h0 z (r + j)
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ h0)] at h
    rw [List.getElem_rotate]
    simp only [Nat.add_comm j r]
    exact (Option.some.inj h).symm
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, by simp; omega, ?_⟩
    have h := pos_get h0 z (r + j)
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ h0)] at h
    rw [List.getElem_rotate]
    simp only [Nat.add_comm j r]
    exact Option.some.inj h

omit [DecidableEq ι] in
theorem rev_get {l : List ι} (h0 : 0 < l.length) (z : ι) {t u : ℕ}
    (h : l.length ∣ t + u + 1) : l.reverse[t % l.length]? = some (pos l z u) := by
  have ht := Nat.mod_lt t h0
  have hu := Nat.mod_lt u h0
  rw [List.getElem?_reverse ht, ← pos_get h0 z u]
  congr 1
  have h' : l.length ∣ t % l.length + u % l.length + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
    rw [← h]
    simp [Nat.add_mod]
  obtain ⟨c, hc⟩ := h'
  have : c = 1 := by
    rcases Nat.lt_or_ge c 2 with h2 | h2
    · interval_cases c <;> omega
    · have := Nat.mul_le_mul_left l.length h2
      omega
  subst this
  omega

/-- A function to `Bool` along a path that changes only between the places `k` and `k + 1`. -/
theorem oneChange (f : ℕ → Bool) {ℓ k : ℕ} (hk : k + 1 < ℓ)
    (h : ∀ j, j + 1 < ℓ → (f j ≠ f (j + 1) ↔ j = k)) :
    (∀ j ≤ k, f j = f k) ∧ ∀ j, k < j → j < ℓ → f j = !f k := by
  constructor
  · intro j hj
    induction hj using Nat.decreasingInduction with
    | self => rfl
    | of_succ j hj ih =>
      rw [← ih]
      by_contra hne
      have := (h j (by omega)).mp hne
      omega
  · intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      have := (h k hk).mpr rfl
      revert this
      cases f k <;> cases f (k + 1) <;> simp
    | succ j hj ih =>
      intro hl
      rw [← ih (by omega)]
      by_contra hne
      have := (h j hl).mp (fun e ↦ hne e.symm)
      omega

/-- The part of an arc of the cyclic row `l` on one side of the only edge on which `κ` changes. -/
theorem arcSide {l : List ι} (hl : l.Nodup) {s ℓ : ℕ} (hℓ : ℓ < l.length) (κ : ι → Bool)
    {X : Finset ι} (hX : ((l.rotate s).take ℓ).toFinset = X)
    (hend : ∀ i, l[(s + ℓ) % l.length]? = some i → i ∉ X)
    {w v d : ι} (hw : w ∈ X) (hw' : cycNext l w ∈ X)
    (hch : ∀ i ∈ X, cycNext l i ∈ X → (κ i ≠ κ (cycNext l i) ↔ i = w))
    (hvd : (d = cycNext l v ∧ v = w) ∨ (v = cycNext l d ∧ d = w)) :
    ∃ (d' : Bool) (m : ℕ), d = cycNext (dirRow d' l) v ∧ 1 ≤ m ∧ m < l.length ∧
      X.filter (fun i ↦ κ i = κ d) =
        (((dirRow d' l).rotate ((dirRow d' l).idxOf d)).take m).toFinset := by
  have h0 : 0 < l.length := by omega
  have hmem : ∀ i, i ∈ X ↔ ∃ j < ℓ, pos l w (s + j) = i := fun i ↦ by
    rw [← hX]; exact mem_rot_take h0 hℓ.le w i
  have hinj : ∀ i < ℓ, ∀ j < ℓ, pos l w (s + i) = pos l w (s + j) → i = j := by
    intro i hi j hj e
    have e' := congrArg l.idxOf e
    rw [idxOf_pos hl h0, idxOf_pos hl h0] at e'
    have := Nat.ModEq.add_left_cancel' s (show s + i ≡ s + j [MOD l.length] from e')
    exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
  obtain ⟨k, hk, hkw⟩ := (hmem w).mp hw
  have hnw : cycNext l w = pos l w (s + (k + 1)) := by
    conv_lhs => rw [← hkw]
    exact cycNext_pos hl h0 w _
  have hk1 : k + 1 < ℓ := by
    rcases Nat.lt_or_ge (k + 1) ℓ with h | h
    · exact h
    · have : k + 1 = ℓ := by omega
      rw [hnw, this] at hw'
      exact absurd hw' (hend _ (pos_get h0 w _))
  obtain ⟨hlow, hhigh⟩ := oneChange (fun j ↦ κ (pos l w (s + j))) hk1 (by
    intro j hj
    have hn : cycNext l (pos l w (s + j)) = pos l w (s + (j + 1)) := cycNext_pos hl h0 w _
    have := hch _ ((hmem _).mpr ⟨j, by omega, rfl⟩) (by rw [hn]; exact (hmem _).mpr ⟨_, hj, rfl⟩)
    rw [hn] at this
    rw [this]
    constructor
    · intro e
      exact hinj j (by omega) k hk (e.trans hkw.symm)
    · rintro rfl
      exact hkw)
  rcases hvd with ⟨hd, rfl⟩ | ⟨hv, rfl⟩
  · rw [hnw] at hd
    refine ⟨true, ℓ - (k + 1), by rw [hd, ← hnw]; rfl, by omega, by omega, ?_⟩
    ext i
    have hr : dirRow true l = l := rfl
    rw [hr, mem_rot_take h0 (by omega) v, Finset.mem_filter, hmem, hd, idxOf_pos hl h0]
    have hp : ∀ j, pos l v ((s + (k + 1)) % l.length + j) = pos l v (s + (k + 1 + j)) := by
      intro j
      simp only [pos, Nat.mod_add_mod, Nat.add_assoc]
    simp only [hp]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hκ⟩
      have hkj : k < j := by
        by_contra hle
        rw [hlow j (by omega), hhigh (k + 1) (by omega) hk1] at hκ
        revert hκ
        cases κ (pos l v (s + k)) <;> simp
      exact ⟨j - (k + 1), by omega, by congr 2; omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨k + 1 + j, by omega, rfl⟩, by
        rw [hhigh (k + 1 + j) (by omega) (by omega), hhigh (k + 1) (by omega) hk1]⟩
  · rw [hnw] at hv
    have hr : dirRow false l = l.reverse := rfl
    have hlr : l.reverse.Nodup := List.nodup_reverse.mpr hl
    have h0r : 0 < l.reverse.length := by simpa using h0
    have hidx : ∀ u, l.reverse.idxOf (pos l d u) = l.length - 1 - u % l.length := by
      intro u
      have hu := Nat.mod_lt u h0
      apply idxOf_of_get hlr
      have h1 : l.length ∣ (l.length - 1 - u % l.length) + u + 1 := by
        refine ⟨u / l.length + 1, ?_⟩
        have := Nat.div_add_mod u l.length
        rw [Nat.mul_add]
        omega
      have h2 := rev_get h0 d h1
      rwa [Nat.mod_eq_of_lt (show l.length - 1 - u % l.length < l.length by omega)] at h2
    refine ⟨false, k + 1, ?_, by omega, by omega, ?_⟩
    · symm
      rw [hr]
      apply cycNext_of_get
      rw [hv, hidx, List.length_reverse]
      conv_rhs => rw [← hkw]
      have hu := Nat.mod_lt (s + (k + 1)) h0
      apply rev_get h0 d
      refine ⟨(s + (k + 1)) / l.length + 1, ?_⟩
      have := Nat.div_add_mod (s + (k + 1)) l.length
      rw [Nat.mul_add]
      omega
    · have hidd : l.reverse.idxOf d = l.length - 1 - (s + k) % l.length := by
        rw [← hidx (s + k), hkw]
      have hp : ∀ j ≤ k, pos l.reverse d (l.reverse.idxOf d + j) = pos l d (s + (k - j)) := by
        intro j hj
        have h1 := pos_get h0r d (l.reverse.idxOf d + j)
        rw [List.length_reverse] at h1
        rw [rev_get h0 d (u := s + (k - j))] at h1
        · exact (Option.some.inj h1).symm
        · rw [hidd]
          have hu := Nat.mod_lt (s + k) h0
          refine ⟨(s + k) / l.length + 1, ?_⟩
          have := Nat.div_add_mod (s + k) l.length
          rw [Nat.mul_add]
          omega
      ext i
      rw [hr, mem_rot_take h0r (by simp; omega) d, Finset.mem_filter, hmem]
      have hκd : κ d = κ (pos l d (s + k)) := by rw [hkw]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hκ⟩
        have hkj : j ≤ k := by
          by_contra hle
          rw [hκd, hhigh j (by omega) hj] at hκ
          revert hκ
          cases κ (pos l d (s + k)) <;> simp
        exact ⟨k - j, by omega, by rw [hp _ (by omega)]; congr 2; omega⟩
      · rintro ⟨j, hj, rfl⟩
        rw [hp j (by omega)]
        exact ⟨⟨k - j, by omega, rfl⟩, by rw [hκd, hlow (k - j) (by omega)]⟩

end S11Sid
end SignedPermutationSnarks
end GraphPuzzles
