module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Connected finite relations: a node that can be dropped, and paths

`Conn R A`: every two-colouring of the nodes that is constant along `R` inside `A` is constant
on `A`.

* `exists_drop`: a connected proper part of a connected finite set extends to the set without
  one node.  (A spanning tree containing the part has a leaf outside the part.)
* `path_index`: if every path from `a` to `b` uses all nodes, then the nodes form an induced
  path from `a` to `b`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Path

variable {ι : Type*} [DecidableEq ι]

/-- The set `A` is connected under `R`. -/
def Conn (R : ι → ι → Prop) (A : Finset ι) : Prop :=
  ∀ c : ι → Bool, (∀ i ∈ A, ∀ j ∈ A, R i j → c i = c j) → ∀ i ∈ A, ∀ j ∈ A, c i = c j

omit [DecidableEq ι] in
theorem conn_singleton (R : ι → ι → Prop) (a : ι) : Conn R {a} := by
  intro c _ i hi j hj
  rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]

theorem conn_insert {R : ι → ι → Prop} {A : Finset ι} (hA : Conn R A) {a x : ι} (ha : a ∈ A)
    (hR : R a x) : Conn R (insert x A) := by
  intro c hc
  have h1 := hA c fun i hi j hj ↦
    hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
  have hx := hc a (Finset.mem_insert_of_mem ha) x (Finset.mem_insert_self _ _) hR
  have key : ∀ i ∈ insert x A, c i = c a := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hx.symm
    · exact h1 i hi a ha
  intro i hi j hj
  rw [key i hi, key j hj]

/-- A connected proper part of a connected set extends to the set without one node. -/
theorem exists_drop {R : ι → ι → Prop} (hR : ∀ i j, R i j → R j i) {F : Finset ι}
    (hF : Conn R F) :
    ∀ (k : ℕ) (A : Finset ι), (F \ A).card = k → A ⊆ F → A ≠ F → A.Nonempty → Conn R A →
      ∃ x ∈ F, x ∉ A ∧ Conn R (F.erase x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hk hAF hne ⟨a, ha⟩ hA
    obtain ⟨y, hy, hyA⟩ : ∃ y ∈ F, y ∉ A := by
      by_contra h
      push Not at h
      exact hne (hAF.antisymm h)
    obtain ⟨i, hi, x, hx, hxA, hix⟩ : ∃ i ∈ A, ∃ x ∈ F, x ∉ A ∧ R i x := by
      by_contra h
      push Not at h
      have := hF (fun z ↦ decide (z ∈ A)) (fun i hi j hj hij ↦ by
        by_cases h1 : i ∈ A <;> by_cases h2 : j ∈ A
        · simp [h1, h2]
        · exact absurd hij (h i h1 j hj h2)
        · exact absurd (hR i j hij) (h j h2 i hi h1)
        · simp [h1, h2]) a (hAF ha) y hy
      simp [ha, hyA] at this
    by_cases hins : insert x A = F
    · refine ⟨x, hx, hxA, ?_⟩
      have : F.erase x = A := by
        rw [← hins]
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h ↦ h.2.resolve_left h.1, fun h ↦ ⟨fun h0 ↦ hxA (h0 ▸ h), Or.inr h⟩⟩
      rwa [this]
    · have hsub : insert x A ⊆ F := Finset.insert_subset hx hAF
      have hlt : (F \ insert x A).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff subset_rfl
          (Finset.subset_insert _ _), fun h ↦ ?_⟩
        have := h (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
        simp at this
      obtain ⟨z, hz, hzA, hzc⟩ := ih _ hlt (insert x A) rfl hsub hins
        ⟨x, Finset.mem_insert_self _ _⟩ (conn_insert hA hi hix)
      exact ⟨z, hz, fun h ↦ hzA (Finset.mem_insert_of_mem h), hzc⟩

/-- A path of length `m` in `F` from `a` to `b`. -/
structure Walk (R : ι → ι → Prop) (F : Finset ι) (a b : ι) (m : ℕ) (p : ℕ → ι) : Prop where
  first : p 0 = a
  last : p m = b
  mem : ∀ k ≤ m, p k ∈ F
  step : ∀ k < m, R (p k) (p (k + 1))

theorem Walk.conn {R : ι → ι → Prop} {F : Finset ι} {a b : ι} {m : ℕ}
    {p : ℕ → ι} (hp : Walk R F a b m p) : Conn R ((Finset.range (m + 1)).image p) := by
  have key : ∀ k ≤ m, Conn R ((Finset.range (k + 1)).image p) := by
    intro k
    induction k with
    | zero => intro _; simpa using conn_singleton R (p 0)
    | succ k ih =>
      intro hk
      rw [Finset.range_add_one, Finset.image_insert]
      exact conn_insert (ih (by omega))
        (Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_self k)))
        (hp.step k (by omega))
  exact key m le_rfl

omit [DecidableEq ι] in
theorem exists_walk {R : ι → ι → Prop} (hR : ∀ i j, R i j → R j i) {F : Finset ι}
    (hF : Conn R F) {a b : ι} (ha : a ∈ F) (hb : b ∈ F) : ∃ m p, Walk R F a b m p := by
  classical
  have hstep : ∀ i ∈ F, ∀ j ∈ F, R i j → (∃ m p, Walk R F a i m p) →
      ∃ m p, Walk R F a j m p := by
    rintro i hi j hj hij ⟨m, p, hp⟩
    refine ⟨m + 1, fun k ↦ if k ≤ m then p k else j, by simpa using hp.first, by simp, ?_, ?_⟩
    · intro k _
      by_cases h : k ≤ m
      · simpa [h] using hp.mem k h
      · simpa [h] using hj
    · intro k hk
      rcases Nat.lt_or_ge k m with h | h
      · simpa [h.le, Nat.succ_le_of_lt h] using hp.step k h
      · have hkm : k = m := by omega
        subst hkm
        simpa [hp.last] using hij
  have := hF (fun i ↦ decide (∃ m p, Walk R F a i m p)) (fun i hi j hj hij ↦ by
    rw [decide_eq_decide]
    exact ⟨hstep i hi j hj hij, hstep j hj i hi (hR i j hij)⟩) a ha b hb
  rw [decide_eq_decide] at this
  exact this.mp ⟨0, fun _ ↦ a, rfl, rfl, fun _ _ ↦ ha, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩

omit [DecidableEq ι] in
/-- Shorten a walk along a related pair. -/
theorem Walk.shortcut {R : ι → ι → Prop} {F : Finset ι} {a b : ι} {m : ℕ} {p : ℕ → ι}
    (hp : Walk R F a b m p) {k l : ℕ} (hkl : k < l) (hl : l ≤ m) (h : R (p k) (p l)) :
    ∃ q, Walk R F a b (m - (l - k - 1)) q := by
  refine ⟨fun j ↦ if j ≤ k then p j else p (j + (l - k - 1)), by simpa using hp.first, ?_, ?_, ?_⟩
  · have h1 : ¬ m - (l - k - 1) ≤ k := by omega
    have h2 : m - (l - k - 1) + (l - k - 1) = m := by omega
    simpa [h1, h2] using hp.last
  · intro j hj
    by_cases h1 : j ≤ k
    · simpa [h1] using hp.mem j (by omega)
    · simpa [h1] using hp.mem (j + (l - k - 1)) (by omega)
  · intro j hj
    rcases Nat.lt_trichotomy j k with h1 | h1 | h1
    · simpa [h1.le, Nat.succ_le_of_lt h1] using hp.step j (by omega)
    · subst h1
      have : j + 1 + (l - j - 1) = l := by omega
      simpa [this] using h
    · have h2 := hp.step (j + (l - k - 1)) (by omega)
      rw [show j + (l - k - 1) + 1 = j + 1 + (l - k - 1) by omega] at h2
      simpa [show ¬ j ≤ k by omega, show ¬ j + 1 ≤ k by omega] using h2

/-- If every walk from `a` to `b` uses all nodes, then the nodes form an induced path from `a`
to `b`. -/
theorem path_index {R : ι → ι → Prop} (hR : ∀ i j, R i j → R j i) {F : Finset ι}
    (hF : Conn R F) {a b : ι} (ha : a ∈ F) (hb : b ∈ F)
    (hall : ∀ m p, Walk R F a b m p → ∀ i ∈ F, ∃ k ≤ m, p k = i) :
    ∃ (m : ℕ) (idx : ι → ℕ), idx a = 0 ∧ idx b = m ∧ (∀ i ∈ F, idx i ≤ m) ∧
      (∀ i ∈ F, ∀ j ∈ F, idx i = idx j → i = j) ∧ (∀ k ≤ m, ∃ i ∈ F, idx i = k) ∧
      ∀ i ∈ F, ∀ j ∈ F, (i ≠ j ∧ R i j) ↔ (idx i + 1 = idx j ∨ idx j + 1 = idx i) := by
  classical
  have hex := exists_walk hR hF ha hb
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin : ∀ m' q, Walk R F a b m' q → Nat.find hex ≤ m' :=
    fun m' q hq ↦ Nat.find_min' hex ⟨q, hq⟩
  set m := Nat.find hex
  have hinj : ∀ k l, k < l → l ≤ m → p k ≠ p l := by
    intro k l hkl hl h
    rcases Nat.lt_or_ge l m with hlm | hlm
    · obtain ⟨q, hq⟩ := hp.shortcut (k := k) (l := l + 1) (by omega) (by omega)
        (h ▸ hp.step l hlm)
      have := hmin _ _ hq
      omega
    · have hlm' : l = m := by omega
      have := hmin k p ⟨hp.first, by rw [h, hlm', hp.last], fun j hj ↦ hp.mem j (by omega),
        fun j hj ↦ hp.step j (by omega)⟩
      omega
  have hinj' : ∀ k ≤ m, ∀ l ≤ m, p k = p l → k = l := by
    intro k hk l hl h
    rcases Nat.lt_trichotomy k l with h' | h' | h'
    · exact absurd h (hinj k l h' hl)
    · exact h'
    · exact absurd h.symm (hinj l k h' hk)
  let idx : ι → ℕ := fun i ↦ if h : ∃ k ≤ m, p k = i then h.choose else 0
  have hidx : ∀ k ≤ m, idx (p k) = k := by
    intro k hk
    have h : ∃ l ≤ m, p l = p k := ⟨k, hk, rfl⟩
    have hd : idx (p k) = h.choose := dite_eq_left h
    rw [hd]
    exact hinj' _ h.choose_spec.1 _ hk h.choose_spec.2
  have hstep : ∀ k l, k < l → l ≤ m → R (p k) (p l) → k + 1 = l := by
    intro k l hkl hl h
    obtain ⟨q, hq⟩ := hp.shortcut hkl hl h
    have := hmin _ _ hq
    omega
  refine ⟨m, idx, ?_, ?_, ?_, ?_, fun k hk ↦ ⟨p k, hp.mem k hk, hidx k hk⟩, ?_⟩
  · rw [← hp.first, hidx 0 (Nat.zero_le _)]
  · rw [← hp.last, hidx m le_rfl]
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := hall m p hp i hi
    rwa [hidx k hk]
  · intro i hi j hj h
    obtain ⟨k, hk, rfl⟩ := hall m p hp i hi
    obtain ⟨l, hl, rfl⟩ := hall m p hp j hj
    rw [hidx k hk, hidx l hl] at h
    rw [h]
  · intro i hi j hj
    obtain ⟨k, hk, rfl⟩ := hall m p hp i hi
    obtain ⟨l, hl, rfl⟩ := hall m p hp j hj
    rw [hidx k hk, hidx l hl]
    constructor
    · rintro ⟨hne, h⟩
      rcases Nat.lt_trichotomy k l with h' | h' | h'
      · exact Or.inl (hstep k l h' hl h)
      · exact absurd (congrArg p h') hne
      · exact Or.inr (hstep l k h' hk (hR _ _ h))
    · rintro (h | h)
      · subst h
        exact ⟨hinj k _ (by omega) hl, hp.step k (by omega)⟩
      · subst h
        exact ⟨(hinj l _ (by omega) hk).symm, hR _ _ (hp.step l (by omega))⟩

end Path
end RemovableCircuits
end GraphPuzzles
