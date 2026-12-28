module

public import GraphPuzzles.FrankNonStrong.FiniteChain
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Lemma 5.11: numberings and slots, and the path test

A numbering `p` as in `IsAltPath` for the mark `2 j - 1` is the same as a list of slots with `Links`.
The path test holds if and only if, for `j = 1, …, k` in turn, the block `j` is traversed from
`2 j + 1` to `2 j` before the `j`-th move (`Good`).
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

theorem card_pos (k : ℕ) : (Finset.Icc 1 (2 * k + 1)).card = 2 * k + 1 := by simp

/-- The slot with first element `y`. -/
def slotOf (j y : ℕ) : ℕ × Bool :=
  if 2 * j ≤ y then (y / 2, y % 2 == 0) else ((y + 1) / 2, y % 2 == 1)

theorem fstS_slotOf {j y : ℕ} (h1 : 1 ≤ y) (h : y ≠ 2 * j - 1) : fstS j (slotOf j y) = y := by
  unfold slotOf fstS lo
  split_ifs <;> simp_all <;> omega

theorem lstS_slotOf {j y : ℕ} (h1 : 1 ≤ y) (h : y ≠ 2 * j - 1) :
    lstS j (slotOf j y) = ivPartner (2 * j - 1) y := by
  unfold slotOf lstS lo ivPartner
  split_ifs <;> simp_all <;> omega

theorem slotOf_fstS {j : ℕ} {s : ℕ × Bool} (h : 1 ≤ s.1) : slotOf j (fstS j s) = s := by
  obtain ⟨b, d⟩ := s
  simp only at h
  cases d <;> simp only [slotOf, fstS, lo] <;> split_ifs <;> simp_all <;> omega

theorem ivPartner_fstS {j : ℕ} {s : ℕ × Bool} (h : 1 ≤ s.1) :
    ivPartner (2 * j - 1) (fstS j s) = lstS j s := by
  obtain ⟨b, d⟩ := s
  simp only at h
  cases d <;> simp only [ivPartner, fstS, lstS, lo] <;> split_ifs <;> simp_all <;> omega

theorem altPath_mem {k : ℕ} {D T : ℕ → ℕ} {p : ℕ → ℕ}
    (hp : IsAltPath (Finset.Icc 1 (2 * k + 1)) D T p) {i : ℕ} (hi : i < 2 * k + 1) :
    p i ∈ Finset.Icc 1 (2 * k + 1) := by
  have := hp.1
  rw [card_pos] at this
  rw [← this]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

theorem altPath_surj {k : ℕ} {D T : ℕ → ℕ} {p : ℕ → ℕ}
    (hp : IsAltPath (Finset.Icc 1 (2 * k + 1)) D T p) {x : ℕ} (hx : x ∈ Finset.Icc 1 (2 * k + 1)) :
    ∃ i < 2 * k + 1, p i = x := by
  have := hp.1
  rw [card_pos] at this
  rw [← this] at hx
  simpa using hx

theorem altPath_inj {k : ℕ} {D T : ℕ → ℕ} {p : ℕ → ℕ}
    (hp : IsAltPath (Finset.Icc 1 (2 * k + 1)) D T p) {i i' : ℕ} (hi : i < 2 * k + 1)
    (hi' : i' < 2 * k + 1) (h : p i = p i') : i = i' := by
  have h1 := hp.1
  have h2 : ((Finset.range (2 * k + 1)).image p).card = (Finset.range (2 * k + 1)).card := by
    rw [card_pos] at h1
    rw [h1]; simp
  exact Finset.injOn_of_card_image_eq h2 (by simpa using hi) (by simpa using hi') h

/-- From a numbering to slots, starting at place `k - m`. -/
theorem links_of_path {k j : ℕ} {μ p : ℕ → ℕ}
    (hinv : ∀ x ∈ Finset.Icc 1 (2 * k + 1), μ (μ x) = x) (h0 : p 0 = 2 * j - 1)
    (hp : IsAltPath (Finset.Icc 1 (2 * k + 1)) μ (ivPartner (2 * j - 1)) p)
    (hend : μ (p (2 * k)) = p (2 * k)) : ∀ m a : ℕ, a + m = k →
    Links μ j (p (2 * a)) ((List.range' a m).map fun a ↦ slotOf j (p (2 * a + 1)))
  | 0, a, h => by
    have : a = k := by omega
    subst this
    exact hend
  | m + 1, a, h => by
    have hm := altPath_mem hp (i := 2 * a + 1) (by omega)
    have hne : p (2 * a + 1) ≠ 2 * j - 1 := by
      intro h'
      have := altPath_inj hp (i := 2 * a + 1) (i' := 0) (by omega) (by omega) (h'.trans h0.symm)
      omega
    have h1 := (Finset.mem_Icc.mp hm).1
    have e1 : μ (p (2 * a)) = p (2 * a + 1) := hp.2.1 a (by rw [card_pos]; omega)
    have e2 : ivPartner (2 * j - 1) (p (2 * a + 1)) = p (2 * (a + 1)) :=
      hp.2.2 a (by rw [card_pos]; omega)
    simp only [List.range'_succ, List.map_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [fstS_slotOf h1 hne]; exact e1
    · rw [fstS_slotOf h1 hne, ← e1]
      exact hinv _ (altPath_mem hp (by omega))
    · rw [lstS_slotOf h1 hne, e2]
      exact links_of_path hinv h0 hp hend m (a + 1) (by omega)

/-- The slots of a numbering. -/
theorem exists_slots {k j : ℕ} {μ p : ℕ → ℕ} (hj : 1 ≤ j)
    (hinv : ∀ x ∈ Finset.Icc 1 (2 * k + 1), μ (μ x) = x) (h0 : p 0 = 2 * j - 1)
    (hp : IsAltPath (Finset.Icc 1 (2 * k + 1)) μ (ivPartner (2 * j - 1)) p)
    (hend : μ (p (2 * k)) = p (2 * k)) :
    ∃ L, Links μ j (2 * j - 1) L ∧ Full k L ∧
      L = (List.range k).map fun a ↦ slotOf j (p (2 * a + 1)) := by
  refine ⟨_, ?_, ?_, rfl⟩
  · have := links_of_path hinv h0 hp hend k 0 (by omega)
    rw [Nat.mul_zero, h0] at this
    rwa [List.range_eq_range']
  · refine (List.Subperm.perm_of_length_le (List.subperm_of_subset List.nodup_range' ?_) ?_).symm
    · intro i hi
      rw [List.mem_range'_1] at hi
      have key : ∀ y ∈ Finset.Icc 1 (2 * k + 1), y ≠ 2 * j - 1 →
          (slotOf j (ivPartner (2 * j - 1) y)).1 = (slotOf j y).1 := by
        intro y hy hne
        rw [Finset.mem_Icc] at hy
        simp only [slotOf, ivPartner]
        split_ifs <;> simp only <;> omega
      have hlo : ∃ y ∈ Finset.Icc 1 (2 * k + 1), y ≠ 2 * j - 1 ∧ (slotOf j y).1 = i := by
        refine ⟨lo j i, ?_, ?_, ?_⟩
        · rw [Finset.mem_Icc]; unfold lo; split_ifs <;> omega
        · unfold lo; split_ifs <;> omega
        · unfold slotOf lo; split_ifs <;> simp only <;> omega
      obtain ⟨y, hy, hne, e⟩ := hlo
      obtain ⟨n, hn, rfl⟩ := altPath_surj hp hy
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp]
      rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
      · obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := by
          rcases c with _ | a
          · exact absurd h0 hne
          · exact ⟨a, rfl⟩
        refine ⟨a, by omega, ?_⟩
        have hm := altPath_mem hp (i := 2 * a + 1) (by omega)
        have hne' : p (2 * a + 1) ≠ 2 * j - 1 := by
          intro h'
          have := altPath_inj hp (i := 2 * a + 1) (i' := 0) (by omega) (by omega)
            (h'.trans h0.symm)
          omega
        rw [← key _ hm hne', hp.2.2 a (by rw [card_pos]; omega)]
        exact e
      · exact ⟨c, by omega, e⟩
    · simp

/-! ### From slots to a numbering -/

theorem verts_getD_zero (j x : ℕ) (L : List (ℕ × Bool)) : (verts j x L).getD 0 0 = x := by
  cases L <;> rfl

theorem verts_steps {μ : ℕ → ℕ} {j : ℕ} : ∀ (L : List (ℕ × Bool)) (x : ℕ), (∀ s ∈ L, 1 ≤ s.1) →
    Links μ j x L →
    (∀ a < L.length, μ ((verts j x L).getD (2 * a) 0) = (verts j x L).getD (2 * a + 1) 0 ∧
      ivPartner (2 * j - 1) ((verts j x L).getD (2 * a + 1) 0) =
        (verts j x L).getD (2 * a + 2) 0) ∧
    μ ((verts j x L).getD (2 * L.length) 0) = (verts j x L).getD (2 * L.length) 0
  | [], x, _, h => ⟨fun a ha ↦ by simp at ha, h⟩
  | s :: t, x, hs, h => by
    obtain ⟨ih1, ih2⟩ := verts_steps t _ (fun a ha ↦ hs a (by simp [ha])) h.2.2
    constructor
    · intro a ha
      rcases a with _ | a
      · refine ⟨h.1, ?_⟩
        change ivPartner (2 * j - 1) (fstS j s) = (verts j (lstS j s) t).getD 0 0
        rw [verts_getD_zero, ivPartner_fstS (hs s (by simp))]
      · exact ih1 a (by simpa using ha)
    · exact ih2

theorem verts_fst : ∀ {j : ℕ} (L : List (ℕ × Bool)) (x a : ℕ) (h : a < L.length),
    (verts j x L).getD (2 * a + 1) 0 = fstS j L[a] ∧ (verts j x L).getD (2 * a + 2) 0 = lstS j L[a]
  | _, [], _, _, h => by simp at h
  | j, s :: t, x, 0, _ => ⟨rfl, verts_getD_zero j _ t⟩
  | j, s :: t, x, a + 1, h => verts_fst t (lstS j s) a (by simpa using h)

/-- The numbering of a list of slots. -/
theorem altPath_of_links {k j : ℕ} {μ : ℕ → ℕ} {L : List (ℕ × Bool)} (hj : 1 ≤ j)
    (hjk : j ≤ k + 1) (hf : Full k L) (hl : Links μ j (2 * j - 1) L) :
    IsAltPath (Finset.Icc 1 (2 * k + 1)) μ (ivPartner (2 * j - 1))
        (fun n ↦ (verts j (2 * j - 1) L).getD n 0) ∧
      μ ((verts j (2 * j - 1) L).getD (2 * k) 0) = (verts j (2 * j - 1) L).getD (2 * k) 0 := by
  have hst := verts_steps L _ hf.pos hl
  have hlen := hf.length
  rw [hlen] at hst
  refine ⟨⟨?_, ?_, ?_⟩, hst.2⟩
  · ext y
    rw [← hf.mem_verts hj hjk, card_pos, Finset.mem_image, List.mem_iff_getElem]
    simp only [Finset.mem_range, verts_length, hlen]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, by rw [List.getD_eq_getElem _ _ (by rw [verts_length, hlen]; exact ha)]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, by rw [List.getD_eq_getElem _ _ (by rw [verts_length, hlen]; exact ha)]⟩
  · intro a ha
    rw [card_pos] at ha
    exact (hst.1 a (by omega)).1
  · intro a ha
    rw [card_pos] at ha
    exact (hst.1 a (by omega)).2

/-- The values of `μ` on the positions, from its slots. -/
theorem holed_of_links {k : ℕ} {μ : ℕ → ℕ} {L : List (ℕ × Bool)} (hf : Full k L)
    (hl : Links μ 1 1 L) : ∃ h, IsHoled k μ h := by
  obtain ⟨hp, he⟩ := altPath_of_links (μ := μ) (j := 1) le_rfl (by omega) hf hl
  set p := fun n ↦ (verts 1 (2 * 1 - 1) L).getD n 0 with hpdef
  change μ (p (2 * k)) = p (2 * k) at he
  have inv : ∀ a < k, μ (p (2 * a + 1)) = p (2 * a) := by
    have : ∀ (L : List (ℕ × Bool)) (x : ℕ), Links μ 1 x L → ∀ a < L.length,
        μ ((verts 1 x L).getD (2 * a + 1) 0) = (verts 1 x L).getD (2 * a) 0 := by
      intro L
      induction L with
      | nil => intro x _ a ha; simp at ha
      | cons s t ih =>
        intro x h a ha
        rcases a with _ | a
        · exact h.2.1
        · exact ih _ h.2.2 a (by simpa using ha)
    intro a ha
    exact this L _ hl a (by rw [hf.length]; exact ha)
  have fwd : ∀ a < k, μ (p (2 * a)) = p (2 * a + 1) := fun a ha ↦
    hp.2.1 a (by rw [card_pos]; omega)
  refine ⟨p (2 * k), ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := altPath_surj hp hx
    rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
    · by_cases hc : c = k
      · subst hc; rw [he, he]; exact ⟨hx, rfl⟩
      · rw [fwd c (by omega), inv c (by omega)]
        exact ⟨altPath_mem hp (by omega), rfl⟩
    · rw [inv c (by omega), fwd c (by omega)]
      exact ⟨altPath_mem hp (by omega), rfl⟩
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := altPath_surj hp hx
    constructor
    · intro h
      rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
      · by_cases hc : c = k
        · rw [hc]
        · rw [fwd c (by omega)] at h
          have := altPath_inj hp (by omega) (by omega) h
          omega
      · rw [inv c (by omega)] at h
        have := altPath_inj hp (by omega) (by omega) h
        omega
    · intro h; rw [h, he]

/-! ### The path test -/

/-- For `j, …, j + c - 1` in turn the block is traversed from its larger element, before the
move. -/
def Good : ℕ → ℕ → List (ℕ × Bool) → Prop
  | 0, _, _ => True
  | c + 1, j, L => (j, false) ∈ L ∧ Good c (j + 1) (mv j [] L)

theorem lstS_eq_even {j : ℕ} {s : ℕ × Bool} (h1 : 1 ≤ s.1) (h : lstS j s = 2 * j) :
    s = (j, false) := by
  obtain ⟨b, d⟩ := s
  simp only at h1
  cases d <;> simp [lstS, lo] at h ⊢ <;> split_ifs at h <;> omega

/-- A slot is met at its place. -/
theorem evenOn_of_mem {k j : ℕ} {L : List (ℕ × Bool)} (hf : Full k L) {s : ℕ × Bool} (hs : s ∈ L) :
    EvenOn (fun n ↦ (verts j (2 * j - 1) L).getD n 0) (2 * k + 1) (lstS j s) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hs
  exact ⟨a + 1, by rw [hf.length] at ha; omega, (verts_fst L _ a ha).2⟩

theorem mem_of_test {k j : ℕ} {μ : ℕ → ℕ} {h : ℕ} (hμ : IsHoled k μ h) (hP : PassesPathTest k μ)
    (hj : 1 ≤ j) (hjk : j ≤ k) {L : List (ℕ × Bool)} (hf : Full k L)
    (hl : Links μ j (2 * j - 1) L) : (j, false) ∈ L := by
  obtain ⟨p, h0, hp, he, _, h2⟩ := hP (2 * j - 1) (by rw [Finset.mem_Icc]; omega) (by omega)
  obtain ⟨L', hl', hf', e⟩ := exists_slots hj (fun x hx ↦ (hμ.1 x hx).2) h0 hp he
  have hLL : L = L' := links_unique L L' _ (by rw [hf.length, hf'.length]) hf.pos hf'.pos hl hl'
  rw [hLL, e]
  obtain ⟨i, hi, hpi⟩ := h2 (by omega)
  have hpi' : p (2 * i) = 2 * j := by omega
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := by
    rcases i with _ | a
    · rw [Nat.mul_zero, h0] at hpi'; omega
    · exact ⟨a, rfl⟩
  have hm := altPath_mem hp (i := 2 * a + 1) (by omega)
  have hne : p (2 * a + 1) ≠ 2 * j - 1 := by
    intro h'
    have := altPath_inj hp (i := 2 * a + 1) (i' := 0) (by omega) (by omega) (h'.trans h0.symm)
    omega
  have h1 := (Finset.mem_Icc.mp hm).1
  have h3 := lstS_slotOf h1 hne
  rw [hp.2.2 a (by rw [card_pos]; omega)] at h3
  have h4 := lstS_eq_even (j := j) (s := slotOf j (p (2 * a + 1))) ?_ (h3.trans hpi')
  · rw [← h4]
    exact List.mem_map.mpr ⟨a, by simp; omega, rfl⟩
  · unfold slotOf; split_ifs <;> simp only <;> omega

theorem good_of_test {k : ℕ} {μ : ℕ → ℕ} {h : ℕ} (hμ : IsHoled k μ h) (hP : PassesPathTest k μ) :
    ∀ (c j : ℕ) (L : List (ℕ × Bool)), 1 ≤ j → j + c = k + 1 → Full k L →
      Links μ j (2 * j - 1) L → Good c j L
  | 0, _, _, _, _, _, _ => trivial
  | c + 1, j, L, hj, hc, hf, hl => by
    have hm := mem_of_test hμ hP hj (by omega) hf hl
    refine ⟨hm, good_of_test hμ hP c (j + 1) _ (by omega) (by omega) (hf.mv j) ?_⟩
    have := links_move hj hf.nodup hm hl
    rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]

theorem stages {k : ℕ} {μ : ℕ → ℕ} : ∀ (c j : ℕ) (L : List (ℕ × Bool)), 1 ≤ j → j + c = k + 1 →
    Full k L → Links μ j (2 * j - 1) L → (1 < j → (j - 1, true) ∈ L) → Good c j L →
    ∀ j', j ≤ j' → j' ≤ k + 1 → ∃ L', Full k L' ∧ Links μ j' (2 * j' - 1) L' ∧
      (1 < j' → (j' - 1, true) ∈ L') ∧ (j' ≤ k → (j', false) ∈ L')
  | 0, j, L, _, hc, hf, hl, ht, _, j', h1, h2 => by
    have : j' = j := by omega
    subst this
    exact ⟨L, hf, hl, ht, fun h ↦ by omega⟩
  | c + 1, j, L, hj, hc, hf, hl, ht, hg, j', h1, h2 => by
    by_cases e : j' = j
    · subst e
      exact ⟨L, hf, hl, ht, fun _ ↦ hg.1⟩
    · refine stages c (j + 1) _ (by omega) (by omega) (hf.mv j) ?_ ?_ hg.2 j' (by omega) h2
      · have := links_move hj hf.nodup hg.1 hl
        rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      · intro _
        exact mem_mv _ hf.nodup hg.1

theorem test_of_good {k : ℕ} {μ : ℕ → ℕ} {L : List (ℕ × Bool)} (hf : Full k L)
    (hl : Links μ 1 1 L) (hg : Good k 1 L) : PassesPathTest k μ := by
  intro x hx hodd
  rw [Finset.mem_Icc] at hx
  obtain ⟨j, rfl⟩ : ∃ j, x = 2 * j - 1 := ⟨(x + 1) / 2, by omega⟩
  obtain ⟨L', hf', hl', h1, h2⟩ := stages k 1 L le_rfl (by omega) hf hl (by omega) hg j
    (by omega) (by omega)
  obtain ⟨hp, he⟩ := altPath_of_links (by omega) (by omega) hf' hl'
  refine ⟨fun n ↦ (verts j (2 * j - 1) L').getD n 0, verts_getD_zero _ _ _, hp, he, ?_, ?_⟩
  · intro h
    have := evenOn_of_mem (j := j) hf' (h1 (by omega))
    rwa [show lstS j (j - 1, true) = 2 * j - 1 - 1 by simp [lstS, lo]; split_ifs <;> omega] at this
  · intro h
    have := evenOn_of_mem (j := j) hf' (h2 (by omega))
    rwa [show lstS j (j, false) = 2 * j - 1 + 1 by simp [lstS, lo]; omega] at this

end Finite
end FrankNonStrong
end GraphPuzzles
