module

public import GraphPuzzles.RemovableCircuits.DistBasic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The distance between marks: the inserted chord

The intersection graph of a valid diagram is connected.  Hence, if the insertion of a chord
between two links gives a tree, the new chord crosses exactly one old chord: the records of the
two links differ in exactly one chord.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Dist

variable {k : ℕ} (c : Chords k)

/-- The Hamming distance of the records of two links. -/
def dst (m m' : ℕ) : ℕ := (Finset.univ.filter fun a ↦ ¬ (Rcd c a m ↔ Rcd c a m')).card

theorem cross_reach_symm {x y : Fin k} (h : Relation.ReflTransGen c.Cross x y) :
    Relation.ReflTransGen c.Cross y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (cross_symm c h) ih

/-- The intersection graph of a valid diagram is connected. -/
theorem reach {root : Fin k} (hv : (c.toMarkedPair root).IsValid) (x y : Fin k) :
    Relation.ReflTransGen c.Cross x y := by
  have hk := root.isLt
  -- the component of the chord at the point `0`
  obtain ⟨a₀, h₀⟩ := exists_end c (x := 0) (by omega)
  have h₀' : lo c a₀ = 0 := by have := lo_lt_hi c a₀; omega
  suffices H : ∀ b, Relation.ReflTransGen c.Cross a₀ b from
    (cross_reach_symm c (H x)).trans (H y)
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := hcon
  let K : Fin k → Prop := fun a ↦ Relation.ReflTransGen c.Cross a₀ a
  -- no chord of the component has an end between the ends of another chord
  have L : ∀ b, ¬ K b → ∀ a, K a → ¬ (lo c b < lo c a ∧ lo c a < hi c b) ∧
      ¬ (lo c b < hi c a ∧ hi c a < hi c b) := by
    intro b hb a ha
    have hne : ∀ a, K a → a ≠ b := fun a ha e ↦ hb (e ▸ ha)
    have hnc : ∀ a, K a → ¬ c.Cross a b := fun a ha e ↦ hb (ha.tail e)
    induction ha with
    | refl =>
      have h1 := hnc a₀ .refl
      have h2 := ends_ne c (hne a₀ .refl)
      rw [cross_iff] at h1
      have := lo_lt_hi c b
      omega
    | @tail a a' ha hs ih =>
      have h1 := hnc a' (ha.tail hs)
      have h2 := ends_ne c (hne a' (ha.tail hs))
      have h3 := ends_ne c (hne a ha)
      rw [cross_iff] at h1 hs
      have := lo_lt_hi c b
      have := lo_lt_hi c a
      have := lo_lt_hi c a'
      omega
  -- the gap of the component at the first end of `b`
  let KE : ℕ → Prop := fun x ↦ ∃ a, K a ∧ (x = lo c a ∨ x = hi c a)
  have hKE : ∀ b, ¬ K b → ∀ x, KE x → x ≠ lo c b ∧ x ≠ hi c b ∧ ¬ (lo c b < x ∧ x < hi c b) := by
    rintro b hb x ⟨a, ha, hx⟩
    have h1 := L b hb a ha
    have h2 := ends_ne c (a := a) (b := b) (fun e ↦ hb (e ▸ ha))
    omega
  have hK0 : KE 0 := ⟨a₀, .refl, Or.inl h₀'.symm⟩
  have hb0 : 0 < lo c b := by have := hKE b hb 0 hK0; omega
  have hbl := lo_lt_hi c b
  have hbh := hi_lt c b
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, m < lo c b ∧ KE m ∧ ∀ y, m < y → y ≤ lo c b → ¬ KE y := by
    classical
    refine ⟨Nat.findGreatest KE (lo c b), ?_, ?_, ?_⟩
    · have h1 := Nat.findGreatest_spec (P := KE) (Nat.zero_le (lo c b)) hK0
      have h2 := Nat.findGreatest_le (P := KE) (lo c b)
      have := hKE b hb _ h1
      omega
    · exact Nat.findGreatest_spec (P := KE) (Nat.zero_le (lo c b)) hK0
    · exact fun y h1 h2 ↦ Nat.findGreatest_is_greatest h1 h2
  obtain ⟨m', hn1, hn2, hn3, hn4⟩ : ∃ m', lo c b ≤ m' ∧ m' < 2 * k ∧
      (m' + 1 < 2 * k → KE (m' + 1)) ∧ ∀ y, lo c b < y → y ≤ m' → ¬ KE y := by
    classical
    have hex : ∃ y, lo c b < y ∧ (y = 2 * k ∨ KE y) := ⟨2 * k, by omega, Or.inl rfl⟩
    have h1 := Nat.find_spec hex
    have h2 := Nat.find_min' hex (m := 2 * k) ⟨by omega, Or.inl rfl⟩
    refine ⟨Nat.find hex - 1, by omega, by omega, fun h3 ↦ ?_, fun y h3 h4 h5 ↦ ?_⟩
    · rw [Nat.sub_add_cancel (by omega)] at h3 ⊢
      rcases h1.2 with h4 | h4
      · omega
      · exact h4
    · exact Nat.find_min hex (m := y) (by omega) ⟨h3, Or.inr h5⟩
  have gap : ∀ y, m < y → y ≤ m' → ¬ KE y := fun y h1 h2 ↦ by
    rcases le_or_gt y (lo c b) with h | h
    · exact hm3 y h1 h
    · exact hn4 y h h2
  refine rcd_ne c hv (m := m) (m' := m') (by omega) hn2 fun a ↦ ?_
  have ha := lo_lt_hi c a
  have ha' := hi_lt c a
  unfold Rcd
  by_cases hK : K a
  · have h1 : ¬ (m < lo c a ∧ lo c a ≤ m') := fun h ↦ gap _ h.1 h.2 ⟨a, hK, Or.inl rfl⟩
    have h2 : ¬ (m < hi c a ∧ hi c a ≤ m') := fun h ↦ gap _ h.1 h.2 ⟨a, hK, Or.inr rfl⟩
    omega
  · have h1 := hKE a hK m hm2
    have h2 : m' + 1 < 2 * k → _ := fun h ↦ hKE a hK _ (hn3 h)
    omega

/-- A valid diagram has at least `k - 1` crossings. -/
theorem crossings {root : Fin k} (hv : (c.toMarkedPair root).IsValid) :
    k ≤ (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ c.Cross p.1 p.2).card + 1 := by
  classical
  let G : SimpleGraph (Fin k) :=
    { Adj := fun a b ↦ c.Cross a b
      symm := ⟨fun _ _ h ↦ cross_symm c h⟩
      loopless := ⟨fun a h ↦ by rw [cross_iff] at h; omega⟩ }
  have hG : G.Connected := by
    have : Nonempty (Fin k) := ⟨root⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    induction reach c hv x y with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ h ih => exact ih.trans (SimpleGraph.Adj.reachable (G := G) h)
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at h1
  refine h1.trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_le_card_of_surjOn (fun p ↦ s(p.1, p.2)) ?_
  intro e he
  induction e with
  | _ a b =>
    have hab : c.Cross a b := by simpa [G] using he
    have hne : a ≠ b := fun e ↦ by subst e; rw [cross_iff] at hab; omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(a, b), by simp [h, hab], rfl⟩
    · exact ⟨(b, a), by simp [h, cross_symm c hab], Sym2.eq_swap⟩

/-! ### The insertion of a chord -/

theorem insPos_lt {p q x y : ℕ} : insPos p q x < insPos p q y ↔ x < y := by
  unfold insPos; split_ifs <;> omega

/-- A chord can be inserted between two different links. -/
theorem exists_insertion {p q : Fin (2 * k)} (hpq : p ≠ q) :
    ∃ c' : Chords (k + 1), IsInsertion c p q c' := by
  have hpq' : p.val ≠ q.val := fun e ↦ hpq (Fin.ext e)
  let f : Fin (k + 1) × Bool → ℕ := fun x ↦
    if h : x.1.val < k then insPos p.val q.val (c (⟨x.1.val, h⟩, x.2)).val
    else if x.2 then q.val + 1 + (if p < q then 1 else 0)
    else p.val + 1 + (if q < p then 1 else 0)
  have f1 : ∀ (a : Fin k) b, f (Fin.castSucc a, b) = insPos p.val q.val (c (a, b)).val := by
    intro a b; simp [f]
  have f2 : f (Fin.last k, false) = p.val + 1 + (if q < p then 1 else 0) := by simp [f]
  have f3 : f (Fin.last k, true) = q.val + 1 + (if p < q then 1 else 0) := by simp [f]
  have hp := p.isLt
  have hq := q.isLt
  have flt : ∀ x, f x < 2 * (k + 1) := by
    rintro ⟨a, b⟩
    refine Fin.lastCases ?_ (fun a ↦ ?_) a
    · cases b
      · rw [f2]; split_ifs <;> omega
      · rw [f3]; split_ifs <;> omega
    · rw [f1]
      have := (c (a, b)).isLt
      unfold insPos; split_ifs <;> omega
  have new : ∀ (a : Fin k) b b', f (Fin.castSucc a, b) ≠ f (Fin.last k, b') := by
    intro a b b'
    rw [f1]
    cases b'
    · rw [f2]; simp only [Fin.lt_def]; unfold insPos; split_ifs <;> omega
    · rw [f3]; simp only [Fin.lt_def]; unfold insPos; split_ifs <;> omega
  have new' : f (Fin.last k, false) ≠ f (Fin.last k, true) := by
    rw [f2, f3]; simp only [Fin.lt_def]; split_ifs <;> omega
  have finj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩
    refine Fin.lastCases ?_ (fun a ↦ ?_) a <;> refine Fin.lastCases ?_ (fun a' ↦ ?_) a'
    · cases b <;> cases b' <;> intro h
      · rfl
      · exact absurd h new'
      · exact absurd h.symm new'
      · rfl
    · exact fun h ↦ absurd h.symm (new _ _ _)
    · exact fun h ↦ absurd h (new _ _ _)
    · intro h
      rw [f1, f1] at h
      have h1 : (c (a, b)).val = (c (a', b')).val := by
        have h2 := insPos_lt (p := p.val) (q := q.val) (x := (c (a, b)).val)
          (y := (c (a', b')).val)
        have h3 := insPos_lt (p := p.val) (q := q.val) (x := (c (a', b')).val)
          (y := (c (a, b)).val)
        omega
      have h4 := c.injective (Fin.ext h1)
      rw [Prod.mk.injEq] at h4 ⊢
      exact ⟨congrArg Fin.castSucc h4.1, h4.2⟩
  let g : Fin (k + 1) × Bool → Fin (2 * (k + 1)) := fun x ↦ ⟨f x, flt x⟩
  have gb : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h ↦ finj (congrArg Fin.val h), ?_⟩
    simp [mul_comm]
  exact ⟨Equiv.ofBijective g gb, f1, f2, f3⟩

variable {c}

/-- If the insertion of a chord gives a tree, the records of the two links are at distance
one. -/
theorem dst_eq_one {root : Fin k} (hv : (c.toMarkedPair root).IsValid) {p q : Fin (2 * k)}
    (hpq : p ≠ q) (ht : ∀ c' : Chords (k + 1), IsInsertion c p q c' → c'.IsTree) :
    dst c p.val q.val = 1 := by
  have hpq' : p.val ≠ q.val := fun e ↦ hpq (Fin.ext e)
  obtain ⟨c', h1, h2, h3⟩ := exists_insertion c hpq
  have hcard := (ht c' ⟨h1, h2, h3⟩).2
  have hE := crossings c hv
  have hlo : ∀ a : Fin k, lo c' (Fin.castSucc a) = insPos p.val q.val (lo c a) := by
    intro a; unfold lo; rw [h1, h1]; unfold insPos; split_ifs <;> omega
  have hhi : ∀ a : Fin k, hi c' (Fin.castSucc a) = insPos p.val q.val (hi c a) := by
    intro a; unfold hi; rw [h1, h1]; unfold insPos; split_ifs <;> omega
  have llo : lo c' (Fin.last k) = min p.val q.val + 1 := by
    unfold lo; rw [h2, h3]; simp only [Fin.lt_def]; split_ifs <;> omega
  have lhi : hi c' (Fin.last k) = max p.val q.val + 2 := by
    unfold hi; rw [h2, h3]; simp only [Fin.lt_def]; split_ifs <;> omega
  have old : ∀ a b : Fin k, c.Cross a b → c'.Cross (Fin.castSucc a) (Fin.castSucc b) := by
    intro a b h
    rw [cross_iff] at h ⊢
    simp only [hlo, hhi, insPos_lt]
    exact h
  have new : ∀ a : Fin k, ¬ (Rcd c a p.val ↔ Rcd c a q.val) →
      c'.Cross (Fin.castSucc a) (Fin.last k) := by
    intro a h
    have := lo_lt_hi c a
    rw [cross_iff, hlo, hhi, llo, lhi]
    unfold Rcd at h
    unfold insPos
    split_ifs <;> omega
  -- the crossings of the new diagram
  let A := (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ c.Cross p.1 p.2).image
    fun p ↦ (Fin.castSucc p.1, Fin.castSucc p.2)
  let B := (Finset.univ.filter fun a ↦ ¬ (Rcd c a p.val ↔ Rcd c a q.val)).image
    fun a ↦ (Fin.castSucc a, Fin.last k)
  have hA : A.card = _ := Finset.card_image_of_injective _ fun x y h ↦ by
    simpa [Prod.ext_iff] using h
  have hB : B.card = dst c p.val q.val := Finset.card_image_of_injective _ fun x y h ↦ by
    simpa using h
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp hy
    exact (Fin.castSucc_lt_last y.2).ne (congrArg Prod.snd hz).symm
  have hsub : A ∪ B ⊆ Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) ↦
      p.1 < p.2 ∧ c'.Cross p.1 p.2 := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy := (Finset.mem_filter.mp hy).2
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hy.1, old _ _ hy.2⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨Fin.castSucc_lt_last y, new _ (Finset.mem_filter.mp hy).2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hA, hB] at hle
  have hpos : 0 < dst c p.val q.val := by
    by_contra h0
    have h0 : ∀ a, Rcd c a p.val ↔ Rcd c a q.val := fun a ↦ by
      by_contra h
      exact h0 (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    rcases lt_or_gt_of_ne hpq' with h' | h'
    · exact rcd_ne c hv h' q.isLt h0
    · exact rcd_ne c hv h' p.isLt fun a ↦ (h0 a).symm
  omega

end Dist
end RemovableCircuits
end GraphPuzzles
