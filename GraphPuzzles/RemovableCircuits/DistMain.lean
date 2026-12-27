module

public import GraphPuzzles.RemovableCircuits.DistTree

@[expose] public section

/-!
# The distance between marks

Marked links of different parity have records at distance one (`DistTree`).  Two different sets
have at most two common neighbours at distance one, and if they have one they are at distance two.
Between consecutive marked links every chord has at most one end, so the number of points between
them is the distance of their records.  Counting the points gives `distStatement`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Dist

/-! ### Neighbours in a cube -/

section Cube

variable {k : ℕ} {c : Chords k}

theorem dst_comm (m m' : ℕ) : dst c m m' = dst c m' m := by
  unfold dst; congr 1; ext a; simp only [Finset.mem_filter]; tauto

theorem dst_one {m m' : ℕ} (h : dst c m m' = 1) :
    ∃ a, ∀ x, ¬ (Rcd c x m ↔ Rcd c x m') ↔ x = a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  exact ⟨a, fun x ↦ by simpa using Finset.ext_iff.mp ha x⟩

/-- Links with different records and a common neighbour are at distance two. -/
theorem dst_two {m m' n : ℕ} (hne : ¬ ∀ a, Rcd c a m ↔ Rcd c a m') (h : dst c m n = 1)
    (h' : dst c m' n = 1) : dst c m m' = 2 := by
  obtain ⟨a, ha⟩ := dst_one h
  obtain ⟨b, hb⟩ := dst_one h'
  have hab : a ≠ b := by
    rintro rfl
    exact hne fun x ↦ by have := ha x; have := hb x; tauto
  refine Finset.card_eq_two.mpr ⟨a, b, hab, ?_⟩
  ext x
  have h1 := ha x
  have h2 := hb x
  have h3 : ¬ (x = a ∧ x = b) := fun e ↦ hab (e.1.symm.trans e.2)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- Two links with different records have no three common neighbours. -/
theorem no_three {m m' n₁ n₂ n₃ : ℕ} (hne : ¬ ∀ a, Rcd c a m ↔ Rcd c a m')
    (h12 : ¬ ∀ a, Rcd c a n₁ ↔ Rcd c a n₂) (h13 : ¬ ∀ a, Rcd c a n₁ ↔ Rcd c a n₃)
    (h23 : ¬ ∀ a, Rcd c a n₂ ↔ Rcd c a n₃) (h1 : dst c m n₁ = 1) (h2 : dst c m n₂ = 1)
    (h3 : dst c m n₃ = 1) (h1' : dst c m' n₁ = 1) (h2' : dst c m' n₂ = 1)
    (h3' : dst c m' n₃ = 1) : False := by
  have hD := dst_two hne h1 h1'
  -- the chord in which `m` and a common neighbour differ separates `m` and `m'`
  have key : ∀ n, dst c m n = 1 → dst c m' n = 1 → ∃ a,
      (∀ x, ¬ (Rcd c x m ↔ Rcd c x n) ↔ x = a) ∧
        a ∈ Finset.univ.filter fun a ↦ ¬ (Rcd c a m ↔ Rcd c a m') := by
    intro n h h'
    obtain ⟨a, ha⟩ := dst_one h
    obtain ⟨b, hb⟩ := dst_one h'
    refine ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦ hne fun x ↦ ?_⟩⟩
    have h4 := ha a
    have h5 := hb a
    have hab : a = b := by tauto
    subst hab
    have := ha x; have := hb x; tauto
  have same : ∀ n n' a, (∀ x, ¬ (Rcd c x m ↔ Rcd c x n) ↔ x = a) →
      (∀ x, ¬ (Rcd c x m ↔ Rcd c x n') ↔ x = a) → ∀ x, Rcd c x n ↔ Rcd c x n' := by
    intro n n' a h h' x
    have := h x; have := h' x; tauto
  obtain ⟨a₁, ha₁, hm₁⟩ := key n₁ h1 h1'
  obtain ⟨a₂, ha₂, hm₂⟩ := key n₂ h2 h2'
  obtain ⟨a₃, ha₃, hm₃⟩ := key n₃ h3 h3'
  have n12 : a₁ ≠ a₂ := fun e ↦ h12 (same _ _ _ ha₁ (e ▸ ha₂))
  have n13 : a₁ ≠ a₃ := fun e ↦ h13 (same _ _ _ ha₁ (e ▸ ha₃))
  have n23 : a₂ ≠ a₃ := fun e ↦ h23 (same _ _ _ ha₂ (e ▸ ha₃))
  have h4 : ({a₁, a₂, a₃} : Finset (Fin k)) ⊆
      Finset.univ.filter fun a ↦ ¬ (Rcd c a m ↔ Rcd c a m') := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h5 := Finset.card_le_card h4
  rw [Finset.card_eq_three.mpr ⟨a₁, a₂, a₃, n12, n13, n23, rfl⟩] at h5
  unfold dst at hD
  omega

end Cube

/-! ### The number of points between marks -/

section Count

variable {k : ℕ} (c : Chords k)

/-- A set of points that contains at most one end of each chord has as many points as there are
chords with an end in it. -/
theorem card_points (P : ℕ → Prop) [DecidablePred P] (h : ∀ a, ¬ (P (lo c a) ∧ P (hi c a))) :
    (Finset.univ.filter fun x ↦ P (c x).val).card =
      (Finset.univ.filter fun a ↦ P (lo c a) ∨ P (hi c a)).card := by
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    have hx := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases ends_or c x with e | e <;> rw [e] at hx
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy (rfl : a = a')
    have hx := (Finset.mem_filter.mp hx).2
    have hy := (Finset.mem_filter.mp hy).2
    by_contra hne
    have hb : (a, b') = flipSlot (a, b) := by
      cases b <;> cases b' <;> simp_all [flipSlot]
    rw [hb] at hy
    rcases flip_or c (a, b) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at hx <;> rw [e'] at hy
    · exact h a ⟨hx, hy⟩
    · exact h a ⟨hy, hx⟩
  · intro a ha
    have ha := (Finset.mem_filter.mp ha).2
    rcases flip_or c (a, false) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases ha with ha | ha
    · exact ⟨(a, false), by simpa [e] using ha, rfl⟩
    · exact ⟨flipSlot (a, false), by simpa [e'] using ha, rfl⟩
    · exact ⟨flipSlot (a, false), by simpa [e'] using ha, rfl⟩
    · exact ⟨(a, false), by simpa [e] using ha, rfl⟩

variable {c} {mark : Fin (2 * k) → Prop}
  (hs : ∀ a : Fin k, ∃ m m' : Fin (2 * k), mark m ∧ mark m' ∧ Sep c a m ∧ ¬ Sep c a m')
include hs

/-- The points between two links without a marked link between them. -/
theorem inner_count {m m' : ℕ} (h : m < m') (h' : m' < 2 * k)
    (hn : ∀ x, mark x → ¬ (m < x.val ∧ x.val < m')) : m' - m = dst c m m' := by
  rw [← card_between c h', card_points c (fun x ↦ m < x ∧ x ≤ m')]
  · unfold dst Rcd
    congr 1; ext a
    have := lo_lt_hi c a
    obtain ⟨x, -, hx, -, hx1, -⟩ := hs a
    have := hn x hx
    rw [sep_iff] at hx1
    unfold Rcd at hx1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro a ha
    obtain ⟨x, -, hx, -, hx1, -⟩ := hs a
    have := hn x hx
    rw [sep_iff] at hx1
    unfold Rcd at hx1
    omega

/-- The points outside two links without a marked link outside them. -/
theorem outer_count {m m' : ℕ} (h' : m' < 2 * k)
    (hn : ∀ x, mark x → m ≤ x.val ∧ x.val ≤ m') : 2 * k - (m' - m) = dst c m m' := by
  have h1 := card_between c (m := m) h'
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k × Bool)))
    (fun x ↦ m < (c x).val ∧ (c x).val ≤ m')
  have h3 : (Finset.univ : Finset (Fin k × Bool)).card = 2 * k := by
    simp [mul_comm]
  rw [h1, h3] at h2
  have h4 := card_points c (fun x ↦ ¬ (m < x ∧ x ≤ m')) (fun a ha ↦ by
    have := lo_lt_hi c a
    obtain ⟨x, y, hx, hy, hx1, hy1⟩ := hs a
    have := hn x hx
    have := hn y hy
    rw [sep_iff] at hx1 hy1
    unfold Rcd at hx1 hy1
    omega)
  have h5 : (Finset.univ.filter fun a ↦ ¬ (m < lo c a ∧ lo c a ≤ m') ∨
      ¬ (m < hi c a ∧ hi c a ≤ m')).card = dst c m m' := by
    unfold dst Rcd
    congr 1; ext a
    have := lo_lt_hi c a
    obtain ⟨x, y, hx, hy, hx1, hy1⟩ := hs a
    have := hn x hx
    have := hn y hy
    rw [sep_iff] at hx1 hy1
    unfold Rcd at hx1 hy1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  omega

end Count

/-! ### The conclusions -/

/-- The first and the last mark. -/
theorem extremes {n : ℕ} {mark : Fin n → Prop} {p : Fin n} (mp : mark p)
    (hex : ∃ x, mark x ∧ x ≠ p) : ∃ m m', mark m ∧ mark m' ∧ m.val < m'.val ∧
      ∀ x, mark x → m.val ≤ x.val ∧ x.val ≤ m'.val := by
  classical
  let A := Finset.univ.filter mark
  have mem : ∀ x, x ∈ A ↔ mark x := fun x ↦ by simp [A]
  have hA : A.Nonempty := ⟨p, (mem p).mpr mp⟩
  have hb : ∀ x, mark x → (A.min' hA).val ≤ x.val ∧ x.val ≤ (A.max' hA).val := fun x hx ↦
    ⟨A.min'_le x ((mem x).mpr hx), A.le_max' x ((mem x).mpr hx)⟩
  refine ⟨A.min' hA, A.max' hA, (mem _).mp (A.min'_mem hA), (mem _).mp (A.max'_mem hA), ?_, hb⟩
  obtain ⟨x, hx, hne⟩ := hex
  have h1 := hb x hx
  have h2 := hb p mp
  have h3 : x.val ≠ p.val := fun e ↦ hne (Fin.ext e)
  omega

section Final

variable {k : ℕ} {mark : Fin (2 * k) → Prop} {d : ℕ → ℕ → ℕ}
  (hin : ∀ m m' : Fin (2 * k), m.val < m'.val →
    (∀ x, mark x → ¬ (m.val < x.val ∧ x.val < m'.val)) → m'.val - m.val = d m.val m'.val)
  (hout : ∀ m m' : Fin (2 * k), m.val < m'.val →
    (∀ x, mark x → m.val ≤ x.val ∧ x.val ≤ m'.val) → 2 * k - (m'.val - m.val) = d m.val m'.val)
  (h1 : ∀ m m', mark m → mark m' → m.val % 2 ≠ m'.val % 2 → d m.val m'.val = 1)
include hin hout h1

/-- Two marks of each parity: the count of the points. -/
theorem two_marks (hk : k % 2 = 0) {p p' q q' : Fin (2 * k)} (hp : p.val < p'.val)
    (hq : q.val < q'.val) (ep : p.val % 2 = 0) (ep' : p'.val % 2 = 0) (eq : q.val % 2 = 1)
    (eq' : q'.val % 2 = 1) (mp : mark p) (mp' : mark p') (mq : mark q) (mq' : mark q')
    (hall : ∀ x, mark x → x = p ∨ x = p' ∨ x = q ∨ x = q') (dp : d p.val p'.val = 2)
    (dq : d q.val q'.val = 2) : k = 2 := by
  have d1 := h1 p q mp mq (by omega)
  have d2 := h1 p q' mp mq' (by omega)
  have d3 := h1 p' q mp' mq (by omega)
  have d4 := h1 p' q' mp' mq' (by omega)
  have d1' := h1 q p mq mp (by omega)
  have d2' := h1 q' p mq' mp (by omega)
  have d3' := h1 q p' mq mp' (by omega)
  have d4' := h1 q' p' mq' mp' (by omega)
  have gin : ∀ m m' : Fin (2 * k), m.val < m'.val → (¬ (m.val < p.val ∧ p.val < m'.val)) →
      (¬ (m.val < p'.val ∧ p'.val < m'.val)) → (¬ (m.val < q.val ∧ q.val < m'.val)) →
      (¬ (m.val < q'.val ∧ q'.val < m'.val)) → m'.val - m.val = d m.val m'.val := by
    intro m m' h a1 a2 a3 a4
    refine hin m m' h fun x hx ↦ ?_
    rcases hall x hx with rfl | rfl | rfl | rfl <;> assumption
  have gout : ∀ m m' : Fin (2 * k), m.val < m'.val → (m.val ≤ p.val ∧ p.val ≤ m'.val) →
      (m.val ≤ p'.val ∧ p'.val ≤ m'.val) → (m.val ≤ q.val ∧ q.val ≤ m'.val) →
      (m.val ≤ q'.val ∧ q'.val ≤ m'.val) → 2 * k - (m'.val - m.val) = d m.val m'.val := by
    intro m m' h a1 a2 a3 a4
    refine hout m m' h fun x hx ↦ ?_
    rcases hall x hx with rfl | rfl | rfl | rfl <;> assumption
  have := p.isLt; have := p'.isLt; have := q.isLt; have := q'.isLt
  rcases lt_or_gt_of_ne (show p.val ≠ q.val by omega) with a | a
  · rcases lt_or_gt_of_ne (show p'.val ≠ q.val by omega) with b | b
    · -- `p p' q q'`
      have := gin p p' (by omega) (by omega) (by omega) (by omega) (by omega)
      have := gin p' q (by omega) (by omega) (by omega) (by omega) (by omega)
      have := gin q q' (by omega) (by omega) (by omega) (by omega) (by omega)
      have := gout p q' (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rcases lt_or_gt_of_ne (show p'.val ≠ q'.val by omega) with e | e
      · -- `p q p' q'`
        have := gin p q (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin q p' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin p' q' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gout p q' (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      · -- `p q q' p'`
        have := gin p q (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin q q' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin q' p' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gout p p' (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
  · rcases lt_or_gt_of_ne (show q'.val ≠ p.val by omega) with b | b
    · -- `q q' p p'`
      have := gin q q' (by omega) (by omega) (by omega) (by omega) (by omega)
      have := gin q' p (by omega) (by omega) (by omega) (by omega) (by omega)
      have := gin p p' (by omega) (by omega) (by omega) (by omega) (by omega)
      have := gout q p' (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · rcases lt_or_gt_of_ne (show p'.val ≠ q'.val by omega) with e | e
      · -- `q p p' q'`
        have := gin q p (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin p p' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin p' q' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gout q q' (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      · -- `q p q' p'`
        have := gin q p (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin p q' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gin q' p' (by omega) (by omega) (by omega) (by omega) (by omega)
        have := gout q p' (by omega) (by omega) (by omega) (by omega) (by omega)
        omega

/-- A single mark of one parity: all links of the other parity are marked. -/
theorem one_mark {p : Fin (2 * k)} (mp : mark p)
    (hp : ∀ x, x.val % 2 = p.val % 2 → mark x → x = p) (hex : ∃ x, mark x ∧ x ≠ p)
    (h2 : ∀ m m', mark m → mark m' → m ≠ m' → m.val % 2 = m'.val % 2 → d m.val m'.val = 2)
    (q : Fin (2 * k)) (hq : q.val % 2 ≠ p.val % 2) : mark q := by
  classical
  by_contra hcon
  have hqm : ∀ x, mark x → x.val ≠ q.val := fun x hx e ↦ hcon (Fin.ext e ▸ hx)
  -- the distance of two marks
  have hd : ∀ m m', mark m → mark m' → m.val < m'.val →
      (d m.val m'.val = 1) ∨ (d m.val m'.val = 2 ∧ m.val % 2 ≠ p.val % 2 ∧
        m'.val % 2 ≠ p.val % 2) := by
    intro m m' hm hm' hlt
    by_cases e : m.val % 2 = m'.val % 2
    · have hne : m ≠ m' := fun e ↦ hlt.ne (congrArg Fin.val e)
      refine Or.inr ⟨h2 m m' hm hm' hne e, fun e' ↦ ?_, fun e' ↦ ?_⟩
      · exact hne ((hp m e' hm).trans (hp m' (e ▸ e') hm').symm)
      · exact hne ((hp m (e.trans e') hm).trans (hp m' e' hm').symm)
    · exact Or.inl (h1 m m' hm hm' e)
  let A := Finset.univ.filter fun x : Fin (2 * k) ↦ mark x ∧ x < q
  let B := Finset.univ.filter fun x : Fin (2 * k) ↦ mark x ∧ q < x
  have hql := q.isLt
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · -- the nearest marks on the two sides
      have hm := (Finset.mem_filter.mp (A.max'_mem hA)).2
      have hm' := (Finset.mem_filter.mp (B.min'_mem hB)).2
      have hmax : ∀ x, mark x → x < q → x ≤ A.max' hA := fun x hx h ↦
        A.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, h⟩)
      have hmin : ∀ x, mark x → q < x → B.min' hB ≤ x := fun x hx h ↦
        B.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, h⟩)
      generalize A.max' hA = m at hm hmax
      generalize B.min' hB = m' at hm' hmin
      simp only [Fin.lt_def, Fin.le_def] at hm hm' hmax hmin
      have h3 := hin m m' (by omega) fun x hx ↦ by
        have := hqm x hx; have := hmax x hx; have := hmin x hx; omega
      have h4 := hd m m' hm.1 hm'.1 (by omega)
      omega
    · -- all marks precede `q`
      have hall : ∀ x, mark x → x.val < q.val := by
        intro x hx
        have h3 : ¬ q < x := fun h ↦ hB ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, h⟩⟩
        have := hqm x hx
        rw [Fin.lt_def] at h3; omega
      obtain ⟨m, m', hm, hm', hlt, hb⟩ : ∃ m m', mark m ∧ mark m' ∧ m.val < m'.val ∧
          ∀ x, mark x → m.val ≤ x.val ∧ x.val ≤ m'.val := by
        exact extremes mp hex
      have h3 := hout m m' hlt hb
      have h4 := hd m m' hm hm' hlt
      have := hall m' hm'
      omega
  · -- all marks follow `q`
    have hall : ∀ x, mark x → q.val < x.val := by
      intro x hx
      have h3 : ¬ x < q := fun h ↦ hA ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, h⟩⟩
      have := hqm x hx
      rw [Fin.lt_def] at h3; omega
    obtain ⟨m, m', hm, hm', hlt, hb⟩ : ∃ m m', mark m ∧ mark m' ∧ m.val < m'.val ∧
        ∀ x, mark x → m.val ≤ x.val ∧ x.val ≤ m'.val := extremes mp hex
    have h3 := hout m m' hlt hb
    have h4 := hd m m' hm hm' hlt
    have := hall m hm
    have := m'.isLt
    omega

end Final

/-- **Marks at distance one.** -/
theorem distStatement : DistStatement := by
  intro k c mark root hv hk hs ht
  have hrne : ∀ m m' : Fin (2 * k), m ≠ m' → ¬ ∀ a, Rcd c a m.val ↔ Rcd c a m'.val := by
    intro m m' hne hr
    rcases lt_or_gt_of_ne (fun e ↦ hne (Fin.ext e) : m.val ≠ m'.val) with h | h
    · exact rcd_ne c hv h m'.isLt hr
    · exact rcd_ne c hv h m.isLt fun a ↦ (hr a).symm
  have h1 : ∀ m m', mark m → mark m' → m.val % 2 ≠ m'.val % 2 → dst c m.val m'.val = 1 := by
    intro m m' hm hm' hne
    have hne' : m ≠ m' := fun e ↦ hne (by rw [e])
    rcases Nat.mod_two_eq_zero_or_one m.val with e | e
    · exact dst_eq_one hv hne' fun c' hc ↦ ht m m' c' e (by omega) hm hm' hc
    · rw [dst_comm]
      exact dst_eq_one hv hne'.symm fun c' hc ↦ ht m' m c' (by omega) e hm' hm hc
  have hin := fun (m m' : Fin (2 * k)) (h : m.val < m'.val) ↦ inner_count hs h m'.isLt
  have hout := fun (m m' : Fin (2 * k)) (_ : m.val < m'.val) ↦ outer_count hs (m := m.val) m'.isLt
  have hex : ∀ p : Fin (2 * k), ∃ x, mark x ∧ x ≠ p := by
    intro p
    obtain ⟨m, m', hm, hm', h, h'⟩ := hs root
    by_cases e : m = p
    · exact ⟨m', hm', fun e' ↦ h' (e' ▸ e ▸ h)⟩
    · exact ⟨m, hm, e⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, p', hp, ep, ep', mp, mp'⟩ ⟨q, q', hq, eq, eq', mq, mq'⟩
    have dp := dst_two (hrne p p' hp) (h1 p q mp mq (by omega)) (h1 p' q mp' mq (by omega))
    have dq := dst_two (hrne q q' hq) (h1 q p mq mp (by omega)) (h1 q' p mq' mp (by omega))
    have hall : ∀ x, mark x → x = p ∨ x = p' ∨ x = q ∨ x = q' := by
      intro x hx
      by_contra h
      push Not at h
      obtain ⟨n1, n2, n3, n4⟩ := h
      rcases Nat.mod_two_eq_zero_or_one x.val with e | e
      · exact no_three (hrne q q' hq) (hrne p p' hp) (hrne p x n1.symm) (hrne p' x n2.symm)
          (h1 _ _ mq mp (by omega)) (h1 _ _ mq mp' (by omega)) (h1 _ _ mq hx (by omega))
          (h1 _ _ mq' mp (by omega)) (h1 _ _ mq' mp' (by omega)) (h1 _ _ mq' hx (by omega))
      · exact no_three (hrne p p' hp) (hrne q q' hq) (hrne q x n3.symm) (hrne q' x n4.symm)
          (h1 _ _ mp mq (by omega)) (h1 _ _ mp mq' (by omega)) (h1 _ _ mp hx (by omega))
          (h1 _ _ mp' mq (by omega)) (h1 _ _ mp' mq' (by omega)) (h1 _ _ mp' hx (by omega))
    rcases lt_or_gt_of_ne (fun e ↦ hp (Fin.ext e) : p.val ≠ p'.val) with a | a <;>
      rcases lt_or_gt_of_ne (fun e ↦ hq (Fin.ext e) : q.val ≠ q'.val) with b | b
    · exact two_marks hin hout h1 hk a b ep ep' eq eq' mp mp' mq mq' hall dp dq
    · exact two_marks hin hout h1 hk a b ep ep' eq' eq mp mp' mq' mq
        (fun x hx ↦ by have := hall x hx; tauto) dp (by rw [dst_comm]; exact dq)
    · exact two_marks hin hout h1 hk a b ep' ep eq eq' mp' mp mq mq'
        (fun x hx ↦ by have := hall x hx; tauto) (by rw [dst_comm]; exact dp) dq
    · exact two_marks hin hout h1 hk a b ep' ep eq' eq mp' mp mq' mq
        (fun x hx ↦ by have := hall x hx; tauto) (by rw [dst_comm]; exact dp)
        (by rw [dst_comm]; exact dq)
  · rintro ⟨p, ep, mp, hp⟩ q eq
    have hp' : ∀ x : Fin (2 * k), x.val % 2 = p.val % 2 → mark x → x = p := fun x e hx ↦
      hp x (by omega) hx
    refine one_mark hin hout h1 mp hp' (hex p) (fun m m' hm hm' hne e ↦ ?_) q (by omega)
    have e' : m.val % 2 ≠ p.val % 2 := fun e' ↦
      hne ((hp' m e' hm).trans (hp' m' (e ▸ e') hm').symm)
    exact dst_two (hrne m m' hne) (h1 m p hm mp e') (h1 m' p hm' mp (e ▸ e'))
  · rintro ⟨p, ep, mp, hp⟩ q eq
    have hp' : ∀ x : Fin (2 * k), x.val % 2 = p.val % 2 → mark x → x = p := fun x e hx ↦
      hp x (by omega) hx
    refine one_mark hin hout h1 mp hp' (hex p) (fun m m' hm hm' hne e ↦ ?_) q (by omega)
    have e' : m.val % 2 ≠ p.val % 2 := fun e' ↦
      hne ((hp' m e' hm).trans (hp' m' (e ▸ e') hm').symm)
    exact dst_two (hrne m m' hne) (h1 m p hm mp e') (h1 m' p hm' mp (e ▸ e'))

end Dist
end RemovableCircuits
end GraphPuzzles
