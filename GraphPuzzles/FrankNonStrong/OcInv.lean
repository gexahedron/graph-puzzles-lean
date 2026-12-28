module

public import GraphPuzzles.FrankNonStrong.Shared

@[expose] public section

/-! # Section 4, two involutions on a finite set

The combinatorial part of Lemmas 4.5 to 4.8. `D` and `T` are involutions on `X`; the multigraph with
an edge from `x` to `D x` and one from `x` to `T x` consists of paths and even circuits.

* `exists_alt`: signs that alternate, if `D` and `T` have no fixed point;
* `exists_path`: the path from the fixed point of `T` to the fixed point of `D`;
* `exists_signs`: signs with a prescribed value at a vertex that is not at odd distance on the path.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

variable {α : Type*} [DecidableEq α]

/-- `D` maps `X` to itself and `D (D x) = x`. -/
def IsInv (X : Finset α) (D : α → α) : Prop := ∀ x ∈ X, D x ∈ X ∧ D (D x) = x

/-- Two involutions without fixed points have alternating signs. -/
theorem exists_alt (n : ℕ) : ∀ (Y : Finset α) (D T : α → α), Y.card = n → IsInv Y D → IsInv Y T →
    (∀ x ∈ Y, D x ≠ x) → (∀ x ∈ Y, T x ≠ x) →
    ∃ σ : α → Bool, ∀ x ∈ Y, σ (D x) = !σ x ∧ σ (T x) = !σ x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y D T hn hD hT hD0 hT0
    rcases Y.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨fun _ ↦ true, by simp⟩
    obtain ⟨hb, hDb⟩ := hD a ha
    have hba := hD0 a ha
    generalize hbd : D a = b at hb hDb hba
    obtain ⟨hTa, hTTa⟩ := hT a ha
    obtain ⟨hTb, hTTb⟩ := hT b hb
    have hTa0 := hT0 a ha
    have hTb0 := hT0 b hb
    let Y' := (Y.erase a).erase b
    have hY' : ∀ x, x ∈ Y' ↔ x ≠ b ∧ x ≠ a ∧ x ∈ Y := fun x ↦ by simp [Y']
    have hcard : Y'.card < n := by
      rw [← hn]
      exact Finset.card_lt_card ⟨fun x hx ↦ ((hY' x).1 hx).2.2, fun h ↦ ((hY' a).1 (h ha)).2.1 rfl⟩
    have hD' : IsInv Y' D := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := (hY' x).1 hx
      refine ⟨(hY' _).2 ⟨fun h ↦ h2 ?_, fun h ↦ h1 ?_, (hD x h3).1⟩, (hD x h3).2⟩
      · rw [← (hD x h3).2, h, hDb]
      · rw [← (hD x h3).2, h, hbd]
    let T' : α → α := fun x ↦ if x = T a then T b else if x = T b then T a else T x
    have hTab : T a ≠ T b := fun h ↦ hba (by rw [← hTTb, ← h, hTTa])
    have key : ∀ x ∈ Y', T' x ∈ Y' ∧ T' (T' x) = x ∧ T' x ≠ x := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := (hY' x).1 hx
      by_cases hxa : x = T a
      · have e1 : T' x = T b := by simp [T', hxa]
        have e2 : T' (T b) = T a := by simp [T', hTab.symm]
        rw [e1, e2]
        refine ⟨(hY' _).2 ⟨hTb0, fun h ↦ h1 ?_, hTb⟩, hxa.symm, hxa ▸ hTab.symm⟩
        rw [hxa, ← h, hTTb]
      · by_cases hxb : x = T b
        · have e1 : T' x = T a := by simp [T', hxb, hTab.symm]
          have e2 : T' (T a) = T b := by simp [T']
          rw [e1, e2]
          refine ⟨(hY' _).2 ⟨fun h ↦ h2 ?_, hTa0, hTa⟩, hxb.symm, hxb ▸ hTab⟩
          rw [hxb, ← h, hTTa]
        · have e1 : T' x = T x := by simp [T', hxa, hxb]
          obtain ⟨h4, h5⟩ := hT x h3
          have h6 : T x ≠ T a := fun h ↦ h2 (by rw [← h5, h, hTTa])
          have h7 : T x ≠ T b := fun h ↦ h1 (by rw [← h5, h, hTTb])
          have e2 : T' (T x) = x := by simp [T', h6, h7, h5]
          rw [e1, e2]
          refine ⟨(hY' _).2 ⟨fun h ↦ hxb ?_, fun h ↦ hxa ?_, h4⟩, rfl, hT0 x h3⟩
          · rw [← h, h5]
          · rw [← h, h5]
    obtain ⟨σ, hσ⟩ := ih _ hcard Y' D T' rfl hD' (fun x hx ↦ ⟨(key x hx).1, (key x hx).2.1⟩)
      (fun x hx ↦ hD0 x ((hY' x).1 hx).2.2) fun x hx ↦ (key x hx).2.2
    by_cases hTba : T a = b
    · -- the pair `a, b` is a component
      have hTb' : T b = a := by rw [← hTba, hTTa]
      refine ⟨fun x ↦ if x = a then true else if x = b then false else σ x, fun x hx ↦ ?_⟩
      by_cases hxa : x = a
      · subst hxa; simp [hbd, hTba, hba]
      · by_cases hxb : x = b
        · subst hxb; simp [hDb, hTb', hba]
        · have hx' := (hY' x).2 ⟨hxb, hxa, hx⟩
          obtain ⟨h1, h2, -⟩ := (hY' _).1 (hD' x hx').1
          have e1 : T' x = T x := by simp [T', hTba, hTb', hxa, hxb]
          obtain ⟨h3, h4, -⟩ := (hY' _).1 (key x hx').1
          rw [e1] at h3 h4
          have := hσ x hx'
          rw [e1] at this
          simpa [hxa, hxb, h1, h2, h3, h4] using this
    · have hTab' : T b ≠ a := fun h ↦ hTba (by rw [← h, hTTb])
      have h1 : T a ∈ Y' := (hY' _).2 ⟨hTba, hTa0, hTa⟩
      have h2 : T b ∈ Y' := (hY' _).2 ⟨hTb0, hTab', hTb⟩
      have h3 : σ (T b) = !σ (T a) := by
        have := (hσ _ h1).2
        simpa [T'] using this
      refine ⟨fun x ↦ if x = a then !σ (T a) else if x = b then σ (T a) else σ x, fun x hx ↦ ?_⟩
      by_cases hxa : x = a
      · subst hxa; simp [hbd, hTba, hba, hTa0]
      · by_cases hxb : x = b
        · subst hxb; simp [hDb, hTab', hba, hTb0, h3]
        · have hx' := (hY' x).2 ⟨hxb, hxa, hx⟩
          obtain ⟨h4, h5, -⟩ := (hY' _).1 (hD' x hx').1
          have h6 := hσ x hx'
          refine ⟨by simpa [hxa, hxb, h4, h5] using h6.1, ?_⟩
          by_cases hxTa : x = T a
          · subst hxTa
            simp [hTTa, hTa0, hTba]
          · by_cases hxTb : x = T b
            · subst hxTb
              simp [hTTb, hba, hTab', hTb0, h3]
            · have e1 : T' x = T x := by simp [T', hxTa, hxTb]
              have h7 : T x ≠ a := fun h ↦ hxTa (by rw [← h, (hT x hx).2])
              have h8 : T x ≠ b := fun h ↦ hxTb (by rw [← h, (hT x hx).2])
              rw [e1] at h6
              simpa [hxa, hxb, h7, h8] using h6.2

/-- The same with a prescribed sign at one vertex. -/
theorem exists_alt_at {Y : Finset α} {D T : α → α} (hD : IsInv Y D) (hT : IsInv Y T)
    (hD0 : ∀ x ∈ Y, D x ≠ x) (hT0 : ∀ x ∈ Y, T x ≠ x) (t : α) (b : Bool) :
    ∃ σ : α → Bool, σ t = b ∧ ∀ x ∈ Y, σ (D x) = !σ x ∧ σ (T x) = !σ x := by
  obtain ⟨σ, hσ⟩ := exists_alt _ Y D T rfl hD hT hD0 hT0
  by_cases h : σ t = b
  · exact ⟨σ, h, hσ⟩
  · refine ⟨fun x ↦ !σ x, by cases hb : σ t <;> cases b <;> simp_all, fun x hx ↦ ?_⟩
    simp only [(hσ x hx).1, (hσ x hx).2, Bool.not_not, and_self]

/-! ### The path between the fixed points -/

/-- The alternating walk from `m`, beginning with `D`. -/
def walk (D T : α → α) (m : α) : ℕ → α
  | 0 => m
  | n + 1 => if n % 2 = 0 then D (walk D T m n) else T (walk D T m n)

omit [DecidableEq α] in
theorem walk_even (D T : α → α) (m : α) {n : ℕ} (hn : n % 2 = 0) :
    walk D T m (n + 1) = D (walk D T m n) := by
  simp [walk, hn]

omit [DecidableEq α] in
theorem walk_odd (D T : α → α) (m : α) {n : ℕ} (hn : n % 2 = 1) :
    walk D T m (n + 1) = T (walk D T m n) := by
  simp [walk, hn]

omit [DecidableEq α] in
theorem walk_mem {X : Finset α} {D T : α → α} (hD : IsInv X D) (hT : IsInv X T) {m : α}
    (hm : m ∈ X) (n : ℕ) : walk D T m n ∈ X := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [walk_even D T m h]; exact (hD _ ih).1
    · rw [walk_odd D T m h]; exact (hT _ ih).1

omit [DecidableEq α] in
/-- The walk does not return as long as it moves. -/
theorem walk_new {X : Finset α} {D T : α → α} (hD : IsInv X D) (hT : IsInv X T) {m : α}
    (hm : m ∈ X) (hTm : T m = m) (k : ℕ)
    (hinj : ∀ i ≤ k, ∀ j ≤ k, walk D T m i = walk D T m j → i = j)
    (hmove : walk D T m (k + 1) ≠ walk D T m k) : ∀ j ≤ k, walk D T m (k + 1) ≠ walk D T m j := by
  intro j hj h
  have hmem := walk_mem hD hT hm
  have hjk : j ≠ k := by rintro rfl; exact hmove h
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · rw [walk_even D T m hk] at h
    have h' : walk D T m k = D (walk D T m j) := by rw [← h, (hD _ (hmem k)).2]
    rcases Nat.mod_two_eq_zero_or_one j with hj' | hj'
    · rw [← walk_even D T m hj'] at h'
      have := hinj k le_rfl (j + 1) (by omega) h'
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [walk_even D T m (by omega), (hD _ (hmem i)).2] at h'
      have := hinj k le_rfl i (by omega) h'
      omega
  · rw [walk_odd D T m hk] at h
    have h' : walk D T m k = T (walk D T m j) := by rw [← h, (hT _ (hmem k)).2]
    rcases Nat.mod_two_eq_zero_or_one j with hj' | hj'
    · rcases Nat.eq_zero_or_pos j with rfl | hpos
      · have h0 : walk D T m 0 = m := rfl
        rw [h0, hTm] at h'
        have := hinj k le_rfl 0 (by omega) h'
        omega
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [walk_odd D T m (by omega), (hT _ (hmem i)).2] at h'
        have := hinj k le_rfl i (by omega) h'
        omega
    · rw [← walk_odd D T m hj'] at h'
      have := hinj k le_rfl (j + 1) (by omega) h'
      omega

omit [DecidableEq α] in
/-- The walk stops at the fixed point of `D`. -/
theorem exists_stop {X : Finset α} {D T : α → α} (hD : IsInv X D) (hT : IsInv X T) {m c : α}
    (hm : m ∈ X) (hTm : T m = m) (hTm' : ∀ x ∈ X, T x = x → x = m) (hDc : ∀ x ∈ X, D x = x → x = c) :
    ∃ L, L % 2 = 0 ∧ walk D T m L = c ∧
      ∀ i ≤ L, ∀ j ≤ L, walk D T m i = walk D T m j → i = j := by
  classical
  have hmem := walk_mem hD hT hm
  have hex : ∃ k, walk D T m (k + 1) = walk D T m k := by
    by_contra hno
    push Not at hno
    have hall : ∀ k, ∀ i ≤ k, ∀ j ≤ k, walk D T m i = walk D T m j → i = j := by
      intro k
      induction k with
      | zero => intro i hi j hj _; omega
      | succ k ih =>
        have hnew := walk_new hD hT hm hTm k ih (hno k)
        intro i hi j hj h
        rcases Nat.lt_or_ge k i with h1 | h1 <;> rcases Nat.lt_or_ge k j with h2 | h2
        · omega
        · obtain rfl : i = k + 1 := by omega
          exact absurd h (hnew j h2)
        · obtain rfl : j = k + 1 := by omega
          exact absurd h.symm (hnew i h1)
        · exact ih i h1 j h2 h
    have hinj : Function.Injective (walk D T m) := fun i j h ↦
      hall (max i j) i (le_max_left _ _) j (le_max_right _ _) h
    have := Finset.card_le_card_of_injOn (s := Finset.range (X.card + 1)) (t := X) (walk D T m)
      (fun i _ ↦ hmem i) (hinj.injOn)
    simp at this
  have hL := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) ↦ Nat.find_min hex hk
  generalize Nat.find hex = L at hL hmin
  have hall : ∀ k ≤ L, ∀ i ≤ k, ∀ j ≤ k, walk D T m i = walk D T m j → i = j := by
    intro k
    induction k with
    | zero => intro _ i hi j hj _; omega
    | succ k ih =>
      intro hk
      have hnew := walk_new hD hT hm hTm k (ih (by omega)) (hmin k (by omega))
      intro i hi j hj h
      rcases Nat.lt_or_ge k i with h1 | h1 <;> rcases Nat.lt_or_ge k j with h2 | h2
      · omega
      · obtain rfl : i = k + 1 := by omega
        exact absurd h (hnew j h2)
      · obtain rfl : j = k + 1 := by omega
        exact absurd h.symm (hnew i h1)
      · exact ih (by omega) i h1 j h2 h
  rcases Nat.mod_two_eq_zero_or_one L with h | h
  · rw [walk_even D T m h] at hL
    exact ⟨L, h, hDc _ (hmem L) hL, hall L le_rfl⟩
  · rw [walk_odd D T m h] at hL
    have h0 : walk D T m L = walk D T m 0 := hTm' _ (hmem L) hL
    have := hall L le_rfl L le_rfl 0 (by omega) h0
    omega

/-- The path from the fixed point `m` of `T` to the fixed point `c` of `D`. -/
theorem exists_path {X : Finset α} {D T : α → α} (hD : IsInv X D) (hT : IsInv X T) {m c : α}
    (hm : m ∈ X) (hTm : T m = m) (hTm' : ∀ x ∈ X, T x = x → x = m) (hDc : ∀ x ∈ X, D x = x → x = c) :
    ∃ (K : Finset α) (p : ℕ → α), K ⊆ X ∧ Odd K.card ∧ p 0 = m ∧ IsAltPath K D T p ∧
      p (K.card - 1) = c := by
  obtain ⟨L, hL, hc, hinj⟩ := exists_stop hD hT hm hTm hTm' hDc
  have hcard : ((Finset.range (L + 1)).image (walk D T m)).card = L + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hinj i (by omega) j (by omega) h
  refine ⟨(Finset.range (L + 1)).image (walk D T m), walk D T m, ?_, ?_, rfl, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact walk_mem hD hT hm i
  · rw [hcard, Nat.odd_iff]; omega
  · rw [hcard]
  · intro i _
    exact (walk_even D T m (by omega)).symm
  · intro i _
    exact (walk_odd D T m (n := 2 * i + 1) (by omega)).symm
  · rw [hcard]; exact hc

/-! ### Facts on alternating paths -/

theorem alt_mem {K : Finset α} {D T : α → α} {p : ℕ → α} (h : IsAltPath K D T p) {i : ℕ}
    (hi : i < K.card) : p i ∈ K := by
  rw [← h.1]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)

theorem alt_exists {K : Finset α} {D T : α → α} {p : ℕ → α} (h : IsAltPath K D T p) {x : α}
    (hx : x ∈ K) : ∃ i < K.card, p i = x := by
  rw [← h.1] at hx
  obtain ⟨i, hi, hx⟩ := Finset.mem_image.1 hx
  exact ⟨i, Finset.mem_range.1 hi, hx⟩

theorem alt_inj {K : Finset α} {D T : α → α} {p : ℕ → α} (h : IsAltPath K D T p) {i j : ℕ}
    (hi : i < K.card) (hj : j < K.card) (hij : p i = p j) : i = j := by
  have : Set.InjOn p (Finset.range K.card) :=
    Finset.injOn_of_card_image_eq (by rw [h.1, Finset.card_range])
  exact this (by simpa using hi) (by simpa using hj) hij

/-- A path beginning in a set closed under `D` and `T` stays in it. -/
theorem alt_sub {K Z : Finset α} {D T : α → α} {p : ℕ → α} (h : IsAltPath K D T p) (h0 : p 0 ∈ Z)
    (hZ : ∀ x ∈ Z, D x ∈ Z ∧ T x ∈ Z) : K ⊆ Z := by
  have hall : ∀ i, i < K.card → p i ∈ Z := by
    intro i
    induction i with
    | zero => exact fun _ ↦ h0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · rw [← h.2.1 j hi]; exact (hZ _ h1).1
      · rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, ← h.2.2 j (by omega)]
        exact (hZ _ h1).2
  intro x hx
  obtain ⟨i, hi, rfl⟩ := alt_exists h hx
  exact hall i hi

/-- The set of a path between the fixed points is closed. -/
theorem alt_closed {X K : Finset α} {D T : α → α} (hD : IsInv X D) (hT : IsInv X T) {p : ℕ → α}
    (hKX : K ⊆ X) (hodd : Odd K.card) (h : IsAltPath K D T p) (hT0 : T (p 0) = p 0)
    (hDl : D (p (K.card - 1)) = p (K.card - 1)) : ∀ x ∈ K, D x ∈ K ∧ T x ∈ K := by
  obtain ⟨n, hn⟩ := hodd
  intro x hx
  obtain ⟨i, hi, rfl⟩ := alt_exists h hx
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · constructor
    · by_cases hj : 2 * j + 1 < K.card
      · rw [h.2.1 j hj]; exact alt_mem h hj
      · have : 2 * j = K.card - 1 := by omega
        rw [this, hDl]; exact alt_mem h (by omega)
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Nat.mul_zero, hT0]; exact alt_mem h (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have h1 := h.2.2 k (by omega)
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, ← h1, (hT _ (hKX (alt_mem h (by omega)))).2]
        exact alt_mem h (by omega)
  · constructor
    · rw [← h.2.1 j hi, (hD _ (hKX (alt_mem h (by omega)))).2]
      exact alt_mem h (by omega)
    · rw [h.2.2 j (by omega)]; exact alt_mem h (by omega)

/-- Signs that alternate along `D` and `T`, positive at both fixed points and negative at a vertex
that is not at even distance on the path. -/
theorem exists_signs {X K : Finset α} {D T : α → α} (hD : IsInv X D) (hT : IsInv X T) {p : ℕ → α}
    (hKX : K ⊆ X) (hodd : Odd K.card) (h : IsAltPath K D T p) (hT0 : T (p 0) = p 0)
    (hDl : D (p (K.card - 1)) = p (K.card - 1)) (hT0' : ∀ x ∈ X, T x = x → x = p 0)
    (hDl' : ∀ x ∈ X, D x = x → x = p (K.card - 1)) {t : α} (ht : ¬ EvenOn p K.card t) :
    ∃ σ : α → Bool, σ (p 0) = true ∧ σ (p (K.card - 1)) = true ∧ σ t = false ∧
      (∀ x ∈ X, D x ≠ x → σ (D x) = !σ x) ∧ ∀ x ∈ X, T x ≠ x → σ (T x) = !σ x := by
  classical
  have hcl := alt_closed hD hT hKX hodd h hT0 hDl
  obtain ⟨n, hn⟩ := hodd
  have hmem : ∀ x, x ∈ X \ K → D x ∈ X \ K ∧ T x ∈ X \ K := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    refine ⟨Finset.mem_sdiff.2 ⟨(hD x h1).1, fun h3 ↦ h2 ?_⟩,
      Finset.mem_sdiff.2 ⟨(hT x h1).1, fun h3 ↦ h2 ?_⟩⟩
    · rw [← (hD x h1).2]; exact (hcl _ h3).1
    · rw [← (hT x h1).2]; exact (hcl _ h3).2
  have hX : ∀ {x}, x ∈ X \ K → x ∈ X := fun hx ↦ (Finset.mem_sdiff.1 hx).1
  have hK : ∀ {x}, x ∈ X \ K → x ∉ K := fun hx ↦ (Finset.mem_sdiff.1 hx).2
  obtain ⟨τ, hτt, hτ⟩ := exists_alt_at (Y := X \ K) (D := D) (T := T)
    (fun x hx ↦ ⟨(hmem x hx).1, (hD x (hX hx)).2⟩) (fun x hx ↦ ⟨(hmem x hx).2, (hT x (hX hx)).2⟩)
    (fun x hx h1 ↦ hK hx (by rw [hDl' x (hX hx) h1]; exact alt_mem h (by omega)))
    (fun x hx h1 ↦ hK hx (by rw [hT0' x (hX hx) h1]; exact alt_mem h (by omega))) t false
  let σ : α → Bool := fun x ↦ if x ∈ K then decide (EvenOn p K.card x) else τ x
  have hev : ∀ i < K.card, σ (p i) = decide (i % 2 = 0) := by
    intro i hi
    simp only [σ, alt_mem h hi, ↓reduceIte, decide_eq_decide]
    constructor
    · rintro ⟨j, hj, hji⟩
      have := alt_inj h hj hi hji
      omega
    · intro h2
      exact ⟨i / 2, by omega, by rw [show 2 * (i / 2) = i by omega]⟩
  refine ⟨σ, by rw [hev 0 (by omega)]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [hev _ (by omega)]; exact decide_eq_true (by omega)
  · by_cases htK : t ∈ K
    · simp [σ, htK, ht]
    · simp [σ, htK, hτt]
  · intro x hx hne
    by_cases hxK : x ∈ K
    · obtain ⟨i, hi, rfl⟩ := alt_exists h hxK
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · have hj : 2 * j + 1 < K.card := by
          by_contra hj
          exact hne (by rw [show 2 * j = K.card - 1 by omega, hDl])
        rw [h.2.1 j hj, hev _ hj, hev _ hi]
        simp
      · have h1 : D (p (2 * j + 1)) = p (2 * j) := by
          rw [← h.2.1 j hi, (hD _ (hKX (alt_mem h (by omega)))).2]
        rw [h1, hev _ hi, hev _ (by omega)]
        simp
    · have hx' := Finset.mem_sdiff.2 ⟨hx, hxK⟩
      have h1 := hK (hmem x hx').1
      simp only [σ, hxK, h1, ↓reduceIte]
      exact (hτ x hx').1
  · intro x hx hne
    by_cases hxK : x ∈ K
    · obtain ⟨i, hi, rfl⟩ := alt_exists h hxK
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by
          have : j ≠ 0 := by rintro rfl; exact hne hT0
          omega⟩
        have h1 : T (p (2 * (k + 1))) = p (2 * k + 1) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, ← h.2.2 k (by omega),
            (hT _ (hKX (alt_mem h (by omega)))).2]
        rw [h1, hev _ hi, hev _ (by omega)]
        simp
      · rw [h.2.2 j (by omega), hev _ hi, hev _ (by omega)]
        simp
    · have hx' := Finset.mem_sdiff.2 ⟨hx, hxK⟩
      have h1 := hK (hmem x hx').2
      simp only [σ, hxK, h1, ↓reduceIte]
      exact (hτ x hx').2

end Oc
end FrankNonStrong
end GraphPuzzles
