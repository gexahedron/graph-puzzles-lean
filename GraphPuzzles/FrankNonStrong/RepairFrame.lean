module

public import GraphPuzzles.FrankNonStrong.StatementsRepair
public import GraphPuzzles.FiveFlowOddness.CornerBBasic
public import GraphPuzzles.FrankPermutation.Main
public import GraphPuzzles.Core.Tactics

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: the edges of a rim in terms of a reading

`Frame G w C r n ed ou` collects what is used of a rim `C` omitting `w` with a reading `r`: the
length `n`, the edge `ed i` of the rim from `r i` to `r (i + 1)`, and the edge `ou x` outside the
rim at the vertex `x`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq V] [DecidableEq E] in
theorem joins_unique (hs : G.IsSimple) {e f : E} {a b : V} (he : G.Joins e a b)
    (hf : G.Joins f a b) : e = f := by
  refine hs.no_parallel e f ?_
  rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · exact hf
  · exact G.joins_comm.mp hf

omit [DecidableEq V] [DecidableEq E] in
theorem joins_ne (hs : G.IsSimple) {e : E} {a b : V} (he : G.Joins e a b) : a ≠ b := by
  have := hs.loopless e
  rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at this
  · exact this
  · exact this.symm

omit [DecidableEq V] [DecidableEq E] in
theorem atVertex_iff {e : E} {x : V} : AtVertex G e x ↔ G.endAt e 0 = x ∨ G.endAt e 1 = x := by
  unfold AtVertex
  exact Fin.exists_fin_two

omit [DecidableEq V] [DecidableEq E] in
theorem atVertex_joins {e : E} {x : V} (h : AtVertex G e x) : ∃ y, G.Joins e x y := by
  rcases atVertex_iff.mp h with h | h
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · exact ⟨_, .inr ⟨rfl, h⟩⟩

omit [DecidableEq V] [DecidableEq E] in
theorem joins_left {e : E} {a b : V} (h : G.Joins e a b) : AtVertex G e a :=
  atVertex_iff.mpr (by rcases h with h | h <;> simp [h])

omit [DecidableEq V] [DecidableEq E] in
theorem joins_right {e : E} {a b : V} (h : G.Joins e a b) : AtVertex G e b :=
  joins_left (G.joins_comm.mp h)

omit [DecidableEq V] [DecidableEq E] in
theorem joins_ends {e : E} {a b x : V} (h : G.Joins e a b) (hx : AtVertex G e x) :
    x = a ∨ x = b := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases atVertex_iff.mp hx with h | h <;>
    simp_all

omit [DecidableEq V] [DecidableEq E] in
/-- The other end of an edge is determined. -/
theorem joins_other {e : E} {a b c : V} (h : G.Joins e a b) (h' : G.Joins e a c) : b = c := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact h1.symm.trans h3
  · exact ((h1.symm.trans h3).trans (h0.symm.trans h2))
  · exact ((h0.symm.trans h2).trans (h1.symm.trans h3))
  · exact h0.symm.trans h2

/-- The edges of a rim in terms of a reading. -/
structure Frame (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (n : ℕ) (ed : ℕ → E)
    (ou : V → E) : Prop where
  simple : G.IsSimple
  card : Fintype.card V = n + 1
  odd : Odd n
  three : 3 ≤ n
  inj : ∀ i j, r i = r j ↔ i % n = j % n
  ne : ∀ i, r i ≠ w
  surj : ∀ x, x ≠ w → ∃ i < n, r i = x
  edMem : ∀ i, ed i ∈ C
  edJoin : ∀ i, G.Joins (ed i) (r i) (r (i + 1))
  edAll : ∀ e ∈ C, ∃ i < n, e = ed i
  ouNot : ∀ x, x ≠ w → ou x ∉ C
  ouAt : ∀ x, x ≠ w → AtVertex G (ou x) x
  ouAll : ∀ e, e ∉ C → ∀ x, x ≠ w → AtVertex G e x → e = ou x

theorem card_erase (w : V) {n : ℕ} (h : Fintype.card V = n + 1) :
    (Finset.univ.erase w).card = n := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, h]; rfl

theorem exists_frame (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hG : IsSnark G) {w : V} {C : Finset E} {r : ℕ → V} (hC : IsRim G w C)
    (hr : IsReading G C (Finset.univ.erase w) r) :
    ∃ (n : ℕ) (ed : ℕ → E) (ou : V → E), Frame G w C r n ed ou := by
  obtain ⟨heven, -, -, -⟩ := (hB V E G).2 hG
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hcard : (Finset.univ.erase w).card = n := card_erase w hn
  obtain ⟨h3, -, h⟩ := hR V E G C (Finset.univ.erase w) hG.simple (by rw [hC.conn]; simp)
    (fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv))
  obtain ⟨hinj, -, -, -, hstep⟩ := h r hr
  rw [hcard] at h3 hinj hstep
  have hne : ∀ i, r i ≠ w := by
    intro i
    have h1 : r (i % n) = r i := (hinj _ _).mpr (Nat.mod_mod _ _)
    have h2 : r (i % n) ∈ Finset.univ.erase w := by
      rw [← hr.image, hcard]
      exact Finset.mem_image_of_mem r (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [h1] at h2
    exact Finset.ne_of_mem_erase h2
  have hsurj : ∀ x, x ≠ w → ∃ i < n, r i = x := by
    intro x hx
    have h2 : x ∈ (Finset.range (Finset.univ.erase w).card).image r := by
      rw [hr.image]; simp [hx]
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp h2
    exact ⟨i, by rw [hcard] at hi; exact Finset.mem_range.mp hi, hix⟩
  choose ed hed using hr.step
  have hw : ∀ e ∈ C, ¬ AtVertex G e w := by
    intro e he h
    have := (Iso.degreeIn_pos G).mpr ⟨e, he, h⟩
    have := hC.zero
    omega
  have hout : ∀ x, x ≠ w → ∃ e, e ∉ C ∧ AtVertex G e x ∧
      ∀ f, f ∉ C → AtVertex G f x → f = e := by
    intro x hx
    have h1 := Iso.degreeIn_add_compl G C x
    rw [hC.two x hx, hG.cubic, CornerB.degreeIn_eq_card hG.simple.loopless] at h1
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by omega : (Cᶜ.filter (CornerB.At G x)).card = 1)
    have h2 : ∀ f, f ∉ C ∧ AtVertex G f x ↔ f = e := by
      intro f
      have := Finset.ext_iff.mp he f
      rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton] at this
      rw [atVertex_iff]
      exact this
    exact ⟨e, ((h2 e).mpr rfl).1, ((h2 e).mpr rfl).2, fun f h h' ↦ (h2 f).mp ⟨h, h'⟩⟩
  have hout' : ∀ x, ∃ e, x ≠ w → e ∉ C ∧ AtVertex G e x ∧
      ∀ f, f ∉ C → AtVertex G f x → f = e := by
    intro x
    by_cases hx : x = w
    · exact ⟨ed 0, fun h ↦ absurd hx h⟩
    · obtain ⟨e, he⟩ := hout x hx
      exact ⟨e, fun _ ↦ he⟩
  choose ou hou using hout'
  refine ⟨n, ed, ou, hG.simple, hn, ?_, h3, hinj, hne, hsurj, fun i ↦ (hed i).1,
    fun i ↦ (hed i).2, ?_, fun x hx ↦ (hou x hx).1, fun x hx ↦ (hou x hx).2.1,
    fun e he x hx h ↦ (hou x hx).2.2 e he h⟩
  · rw [hn] at heven
    exact Nat.not_even_iff_odd.mp fun h ↦ by
      obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := h; omega
  · intro e he
    have h0 : G.endAt e 0 ≠ w := fun h ↦ hw e he (atVertex_iff.mpr (.inl h))
    obtain ⟨i, hi, hix⟩ := hsurj _ h0
    have hj : G.Joins e (r i) (G.endAt e 1) := .inl ⟨hix.symm, rfl⟩
    rcases hstep i e he _ hj with h | h
    · rw [h] at hj
      exact ⟨i, hi, joins_unique hG.simple hj (hed i).2⟩
    · rw [h] at hj
      have h4 := (hed (i + (n - 1))).2
      have h5 : r (i + (n - 1) + 1) = r i := by
        rw [hinj, show i + (n - 1) + 1 = i + n by omega, Nat.add_mod_right]
      rw [h5] at h4
      have h6 := joins_unique hG.simple hj (G.joins_comm.mp h4)
      refine ⟨(i + (n - 1)) % n, Nat.mod_lt _ (by omega), h6.trans ?_⟩
      refine joins_unique hG.simple (hed _).2 ?_
      have h7 := (hed ((i + (n - 1)) % n)).2
      rwa [(hinj _ (i + (n - 1))).mpr (Nat.mod_mod _ _),
        (hinj ((i + (n - 1)) % n + 1) (i + (n - 1) + 1)).mpr (Nat.mod_add_mod _ _ _)] at h7

namespace Frame

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E}

omit [DecidableEq E] in
theorem per (F : Frame G w C r n ed ou) (i : ℕ) : r (i + n) = r i := by
  rw [F.inj, Nat.add_mod_right]

omit [DecidableEq E] in
theorem inj_lt (F : Frame G w C r n ed ou) {i j : ℕ} (hi : i < n) (hj : j < n) (h : r i = r j) :
    i = j := by
  have := (F.inj i j).mp h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

omit [DecidableEq E] in
theorem ne_lt (F : Frame G w C r n ed ou) {i j : ℕ} (hi : i < n) (hj : j < n) (h : i ≠ j) :
    r i ≠ r j := fun h' ↦ h (F.inj_lt hi hj h')

omit [DecidableEq E] in
/-- Vertices at a distance `d` with `0 < d < n` are different. -/
theorem ne_add (F : Frame G w C r n ed ou) (i : ℕ) {d : ℕ} (h0 : 0 < d) (hd : d < n) :
    r (i + d) ≠ r i := by
  intro h
  have h1 := (F.inj _ _).mp h
  have h2 : (i + d) ≡ i + 0 [MOD n] := h1
  have h3 := Nat.ModEq.add_left_cancel' i h2
  have h4 : d % n = 0 % n := h3
  rw [Nat.mod_eq_of_lt hd, Nat.zero_mod] at h4
  omega

omit [DecidableEq E] in
theorem ed_per (F : Frame G w C r n ed ou) (i : ℕ) : ed (i + n) = ed i := by
  refine joins_unique F.simple (F.edJoin _) ?_
  have h := F.edJoin i
  rwa [← F.per i, ← F.per (i + 1), show i + 1 + n = i + n + 1 by omega] at h

omit [DecidableEq E] in
theorem ed_not_w (F : Frame G w C r n ed ou) (i : ℕ) : ¬ AtVertex G (ed i) w := by
  intro h
  rcases joins_ends (F.edJoin i) h with h | h
  · exact F.ne _ h.symm
  · exact F.ne _ h.symm

omit [DecidableEq E] in
theorem ed_inj (F : Frame G w C r n ed ou) {i j : ℕ} (hi : i < n) (hj : j < n) (h : ed i = ed j) :
    i = j := by
  have h3 := F.three
  have h1 := joins_ends (F.edJoin j) (h ▸ joins_left (F.edJoin i))
  have h2 := joins_ends (F.edJoin j) (h ▸ joins_right (F.edJoin i))
  rcases h1 with h1 | h1
  · exact F.inj_lt hi hj h1
  · rcases h2 with h2 | h2
    · exfalso
      have h4 : r (j + 2) = r j := by
        rw [← h2, F.inj, ← Nat.mod_add_mod, ← Nat.mod_add_mod i, (F.inj _ _).mp h1,
          Nat.mod_add_mod, Nat.mod_add_mod]
      exact F.ne_add j (by omega) (by omega) h4
    · exact absurd (h1.trans h2.symm) (F.ne_add i one_pos (by omega)).symm

omit [DecidableEq E] in
/-- The anchors are the vertices whose outer edge is a spoke. -/
theorem anchor_iff (F : Frame G w C r n ed ou) {x : V} (hx : x ≠ w) :
    IsAnchor G w x ↔ AtVertex G (ou x) w := by
  constructor
  · rintro ⟨e, he⟩
    have h1 : e ∉ C := by
      intro h
      obtain ⟨i, -, rfl⟩ := F.edAll e h
      exact F.ed_not_w i (joins_left he)
    rw [← F.ouAll e h1 x hx (joins_right he)]
    exact joins_left he
  · intro h
    obtain ⟨y, hy⟩ := atVertex_joins (F.ouAt x hx)
    rcases joins_ends hy h with h | h
    · exact absurd h.symm hx
    · exact ⟨_, G.joins_comm.mp (h ▸ hy)⟩

omit [DecidableEq E] in
theorem spoke (F : Frame G w C r n ed ou) {x : V} (hx : IsAnchor G w x) (hxw : x ≠ w) :
    G.Joins (ou x) w x := by
  obtain ⟨y, hy⟩ := atVertex_joins (F.ouAt x hxw)
  rcases joins_ends hy ((F.anchor_iff hxw).mp hx) with h | h
  · exact absurd h.symm hxw
  · exact G.joins_comm.mp (h ▸ hy)

omit [DecidableEq E] in
theorem anchor_ne (F : Frame G w C r n ed ou) {x : V} (hx : IsAnchor G w x) : x ≠ w := by
  obtain ⟨e, he⟩ := hx
  exact (joins_ne F.simple he).symm

omit [DecidableEq E] in
theorem mate_joins (F : Frame G w C r n ed ou) {x y : V} (h : IsMate G w C x y) :
    G.Joins (ou x) x y := by
  obtain ⟨hx, hy, e, he, hj⟩ := h
  rwa [← F.ouAll e he x hx (joins_left hj)]

omit [DecidableEq E] in
theorem mate_unique (F : Frame G w C r n ed ou) {x y z : V} (h : IsMate G w C x y)
    (h' : IsMate G w C x z) : y = z := joins_other (F.mate_joins h) (F.mate_joins h')

omit [DecidableEq E] in
theorem mate_ou (F : Frame G w C r n ed ou) {x y : V} (h : IsMate G w C x y) : ou x = ou y :=
  F.ouAll _ (F.ouNot x h.1) y h.2.1 (joins_right (F.mate_joins h))

omit [DecidableEq E] in
theorem mate_not_anchor (F : Frame G w C r n ed ou) {x y : V} (h : IsMate G w C x y) :
    ¬ IsAnchor G w x := by
  intro ha
  rcases joins_ends (F.mate_joins h) ((F.anchor_iff h.1).mp ha) with h1 | h1
  · exact h.1 h1.symm
  · exact h.2.1 h1.symm

omit [DecidableEq E] in
theorem exists_mate (F : Frame G w C r n ed ou) {x : V} (hx : x ≠ w) (ha : ¬ IsAnchor G w x) :
    ∃ y, IsMate G w C x y := by
  obtain ⟨y, hy⟩ := atVertex_joins (F.ouAt x hx)
  refine ⟨y, hx, ?_, _, F.ouNot x hx, hy⟩
  rintro rfl
  exact ha ((F.anchor_iff hx).mpr (joins_right hy))

end Frame

omit [DecidableEq V] [DecidableEq E] in
theorem mate_symm {w : V} {C : Finset E} {x y : V} (h : IsMate G w C x y) : IsMate G w C y x := by
  obtain ⟨hx, hy, e, he, hj⟩ := h
  exact ⟨hy, hx, e, he, G.joins_comm.mp hj⟩

end Repair
end FrankNonStrong
end GraphPuzzles
