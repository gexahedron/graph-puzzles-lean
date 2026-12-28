module

public import GraphPuzzles.FrankNonStrong.StatementsRim
public import GraphPuzzles.FiveFlowOddness.IsoBasic
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Rims: edges at a vertex, readings, mates

Helper facts for Section 5, first part. `Ctx G w C r n` bundles a rim `C` omitting `w` of a snark,
its length `n`, a reading `r`, and the elementary consequences used everywhere.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

instance decAt (G : LoopMultigraph V E) (e : E) (v : V) : Decidable (AtVertex G e v) := by
  unfold AtVertex; infer_instance

/-! ### Edges and their ends -/

theorem joins_self (e : E) : G.Joins e (G.endAt e 0) (G.endAt e 1) := .inl ⟨rfl, rfl⟩

theorem joins_symm {e : E} {a b : V} (h : G.Joins e a b) : G.Joins e b a := h.symm

theorem at_iff {e : E} {v : V} : AtVertex G e v ↔ ∃ x, G.Joins e v x := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact ⟨_, .inl ⟨hi, rfl⟩⟩
    · exact ⟨_, .inr ⟨rfl, hi⟩⟩
  · rintro ⟨x, h | h⟩
    · exact ⟨0, h.1⟩
    · exact ⟨1, h.2⟩

theorem joins_ne (hs : G.IsSimple) {e : E} {a b : V} (h : G.Joins e a b) : a ≠ b := by
  have h1 := hs.loopless e
  rcases h with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> rw [h0, h2] at h1
  · exact h1
  · exact h1.symm

theorem at_joins {e : E} {a b v : V} (h : G.Joins e a b) : AtVertex G e v ↔ v = a ∨ v = b := by
  unfold AtVertex
  rw [Fin.exists_fin_two]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> tauto

/-- The unordered pair of ends. -/
theorem joins_pair {e : E} {a b c d : V} (h : G.Joins e a b) (h' : G.Joins e c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
    subst h0 h1 h2 h3 <;> tauto

theorem joins_right {e : E} {a b d : V} (hs : G.IsSimple) (h : G.Joins e a b)
    (h' : G.Joins e a d) : b = d := by
  rcases joins_pair h h' with h1 | h1
  · exact h1.2
  · exact absurd h1.2.symm (joins_ne hs h)

theorem joins_inj (hs : G.IsSimple) {e f : E} {a b : V} (h : G.Joins e a b)
    (h' : G.Joins f a b) : e = f := by
  refine hs.no_parallel e f ?_
  rcases joins_pair h (joins_self e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [← h1, ← h2]
  · rw [← h1, ← h2]
    exact joins_symm h'

theorem crosses_joins {e : E} {a b : V} {S : Finset V} (h : G.Joins e a b) :
    Crosses G S e ↔ (a ∈ S ↔ b ∉ S) := by
  rw [crosses_iff_ne]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  tauto

theorem degIn_eq (hs : G.IsSimple) (F : Finset E) (v : V) :
    G.degreeIn F v = (F.filter fun e ↦ AtVertex G e v).card := by
  unfold LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h1 := hs.loopless e
  have h3 : AtVertex G e v ↔ G.endAt e 0 = v ∨ G.endAt e 1 = v := Fin.exists_fin_two
  by_cases h0 : G.endAt e 0 = v <;> by_cases h2 : G.endAt e 1 = v <;> simp_all

/-- At a vertex of degree two in `C` of a cubic graph there is exactly one edge outside `C`. -/
theorem exists_out (hs : G.IsSimple) (h3 : ∀ v, G.degree v = 3) {C : Finset E} {v : V}
    (h : G.degreeIn C v = 2) :
    ∃ e, e ∉ C ∧ AtVertex G e v ∧ ∀ f, f ∉ C → AtVertex G f v → f = e := by
  have h1 := Iso.degreeIn_add_compl G C v
  rw [h3, h, degIn_eq hs Cᶜ] at h1
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (show (Cᶜ.filter fun e ↦ AtVertex G e v).card = 1 by omega)
  have h2 : ∀ f, (f ∉ C ∧ AtVertex G f v) ↔ f = e := fun f ↦ by
    have := congrArg (f ∈ ·) he
    simpa using this
  exact ⟨e, ((h2 e).2 rfl).1, ((h2 e).2 rfl).2, fun f hf hf' ↦ (h2 f).1 ⟨hf, hf'⟩⟩

/-- At a vertex of degree two in `C`, two given edges of `C` are all. -/
theorem two_edges (hs : G.IsSimple) {C : Finset E} {v : V} (h : G.degreeIn C v = 2) {e f : E}
    (he : e ∈ C) (hf : f ∈ C) (hev : AtVertex G e v) (hfv : AtVertex G f v) (hne : e ≠ f) :
    ∀ g ∈ C, AtVertex G g v → g = e ∨ g = f := by
  classical
  intro g hg hgv
  rw [degIn_eq hs] at h
  by_contra hcon
  push Not at hcon
  have h1 : ({e, f, g} : Finset E) ⊆ C.filter fun e ↦ AtVertex G e v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_eq_three.2 ⟨e, f, g, hne, hcon.1.symm, hcon.2.symm, rfl⟩] at h2
  omega

theorem not_mem_of_zero (hs : G.IsSimple) {C : Finset E} {w : V} (h : G.degreeIn C w = 0) {e : E}
    (he : AtVertex G e w) : e ∉ C := by
  intro heC
  rw [degIn_eq hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h heC he

theorem anchor_symm {a b : V} (h : IsAnchor G a b) : IsAnchor G b a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, joins_symm he⟩

theorem mem_closed {v x : V} : x ∈ closedNbhd G v ↔ x = v ∨ IsNbr G v x := by
  classical
  simp [closedNbhd]

/-! ### Mates -/

theorem mate_symm {w : V} {C : Finset E} {a b : V} (h : IsMate G w C a b) : IsMate G w C b a := by
  obtain ⟨h1, h2, e, he, hj⟩ := h
  exact ⟨h2, h1, e, he, joins_symm hj⟩

theorem mate_unique (hs : G.IsSimple) (h3 : ∀ v, G.degree v = 3) {w : V} {C : Finset E}
    (hC : IsRim G w C) {a b b' : V} (h : IsMate G w C a b) (h' : IsMate G w C a b') : b = b' := by
  obtain ⟨h1, -, e, he, hj⟩ := h
  obtain ⟨-, -, f, hf, hj'⟩ := h'
  obtain ⟨g, -, -, hg⟩ := exists_out hs h3 (hC.two a h1)
  have h4 := hg e he (at_iff.2 ⟨_, hj⟩)
  have h5 := hg f hf (at_iff.2 ⟨_, hj'⟩)
  rw [h4] at hj
  rw [h5] at hj'
  exact joins_right hs hj hj'

theorem mate_not_anchor (hs : G.IsSimple) (h3 : ∀ v, G.degree v = 3) {w : V} {C : Finset E}
    (hC : IsRim G w C) {a b : V} (h : IsMate G w C a b) : ¬ IsAnchor G w a := by
  rintro ⟨f, hf⟩
  obtain ⟨h1, h2, e, he, hj⟩ := h
  obtain ⟨g, -, -, hg⟩ := exists_out hs h3 (hC.two a h1)
  have h4 := hg e he (at_iff.2 ⟨_, hj⟩)
  have h5 := hg f (not_mem_of_zero hs hC.zero (at_iff.2 ⟨_, hf⟩)) (at_iff.2 ⟨_, joins_symm hf⟩)
  rw [h4] at hj
  rw [h5] at hf
  exact h2 (joins_right hs hj (joins_symm hf))

theorem exists_mate (hs : G.IsSimple) (h3 : ∀ v, G.degree v = 3) {w : V} {C : Finset E}
    (hC : IsRim G w C) {a : V} (ha : a ≠ w) (hna : ¬ IsAnchor G w a) : ∃ b, IsMate G w C a b := by
  obtain ⟨g, hg, hga, -⟩ := exists_out hs h3 (hC.two a ha)
  obtain ⟨b, hb⟩ := at_iff.1 hga
  refine ⟨b, ha, ?_, g, hg, hb⟩
  rintro rfl
  exact hna ⟨g, joins_symm hb⟩

theorem exists_mateMap (hs : G.IsSimple) (h3 : ∀ v, G.degree v = 3) {w : V} {C : Finset E}
    (hC : IsRim G w C) : ∃ D, IsMateMap G w C D := by
  classical
  have h : ∀ x, ∃ y, x ≠ w → (IsAnchor G w x → y = x) ∧ (¬ IsAnchor G w x → IsMate G w C x y) := by
    intro x
    by_cases hx : x = w
    · exact ⟨x, fun h ↦ absurd hx h⟩
    · by_cases ha : IsAnchor G w x
      · exact ⟨x, fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd ha h⟩⟩
      · obtain ⟨b, hb⟩ := exists_mate hs h3 hC hx ha
        exact ⟨b, fun _ ↦ ⟨fun h ↦ absurd h ha, fun _ ↦ hb⟩⟩
  choose D hD using h
  exact ⟨D, hD⟩

/-! ### Rims with a reading -/

/-- A rim of a snark with a reading and its elementary properties. -/
structure Ctx (G : LoopMultigraph V E) (w : V) (C : Finset E) (r : ℕ → V) (n : ℕ) : Prop where
  snark : IsSnark G
  rim : IsRim G w C
  reading : IsReading G C (Finset.univ.erase w) r
  card : n + 1 = Fintype.card V
  odd : Odd n
  five : 5 ≤ n
  inj : ∀ i j, r i = r j ↔ i % n = j % n

theorem erase_card (w : V) : (Finset.univ.erase w).card = Fintype.card V - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]

/-- A snark has at least six vertices. -/
theorem six_le (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) :
    Even (Fintype.card V) ∧ 6 ≤ Fintype.card V := by
  obtain ⟨h1, h2, -, -, h3, h4, -, -⟩ := (hB V E G).2 hG
  refine ⟨h1, ?_⟩
  have h5 : HasCycle G Finset.univ := by
    by_contra h
    have h6 := h4 Finset.univ Finset.univ_nonempty h
    have h7 : cutCard G Finset.univ = 0 := by
      unfold cutCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      simp [Crosses]
    omega
  have h6 := h3 5 hG.girth _ h5
  rw [Finset.card_univ] at h6
  obtain ⟨k, hk⟩ := h1
  omega

theorem rim_mem {w : V} {C : Finset E} (hC : IsRim G w C) : Finset.univ.erase w ∈ comps G C := by
  rw [hC.conn]
  simp

theorem mkCtx (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v}) (hG : IsSnark G)
    {w : V} {C : Finset E} {r : ℕ → V} (hC : IsRim G w C)
    (hr : IsReading G C (Finset.univ.erase w) r) : Ctx G w C r (Fintype.card V - 1) := by
  obtain ⟨h1, h2⟩ := six_le hB hG
  have h3 := (hR V E G C _ hG.simple (rim_mem hC)
    fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv)).2.2 r hr
  refine ⟨hG, hC, hr, by omega, ?_, by omega, ?_⟩
  · obtain ⟨k, hk⟩ := h1
    exact ⟨k - 1, by omega⟩
  · intro i j
    rw [h3.1 i j, erase_card]

/-- A rim has a reading. -/
theorem exists_reading (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hG : IsSnark G) {w : V} {C : Finset E} (hC : IsRim G w C) {m : V} (hm : m ≠ w) :
    ∃ r, r 0 = m ∧ Ctx G w C r (Fintype.card V - 1) := by
  have h3 := (hR V E G C _ hG.simple (rim_mem hC)
    fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv)).2.1
  have h4 := hC.two m hm
  rw [degIn_eq hG.simple] at h4
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (C.filter fun e ↦ AtVertex G e m).card)
  rw [Finset.mem_filter] at he
  obtain ⟨x, hx⟩ := at_iff.1 he.2
  obtain ⟨r, hr, h0, -⟩ := h3 m (by simp [hm]) e he.1 x hx
  exact ⟨r, h0, mkCtx hB hR hG hC hr⟩

namespace Ctx

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ}

theorem ecard (c : Ctx G w C r n) : (Finset.univ.erase w).card = n := by
  rw [erase_card, ← c.card, Nat.add_sub_cancel]

theorem per (c : Ctx G w C r n) (i : ℕ) : r (i + n) = r i := by
  have := c.reading.period i
  rwa [c.ecard] at this

theorem step (c : Ctx G w C r n) (i : ℕ) : ∃ e ∈ C, G.Joins e (r i) (r (i + 1)) := c.reading.step i

theorem mod (c : Ctx G w C r n) (i : ℕ) : r (i % n) = r i := by
  rw [c.inj, Nat.mod_mod]

theorem injLt (c : Ctx G w C r n) {i j : ℕ} (hi : i < n) (hj : j < n) (h : r i = r j) : i = j := by
  rw [c.inj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact h

theorem pos (c : Ctx G w C r n) : 0 < n := by have := c.five; omega

theorem ne (c : Ctx G w C r n) (i : ℕ) : r i ≠ w := by
  have h1 : r (i % n) ∈ Finset.univ.erase w := by
    rw [← c.reading.image, c.ecard]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ c.pos))
  rw [c.mod] at h1
  exact Finset.ne_of_mem_erase h1

theorem surj (c : Ctx G w C r n) {x : V} (hx : x ≠ w) : ∃ i < n, r i = x := by
  have h1 : x ∈ Finset.univ.erase w := by simp [hx]
  rw [← c.reading.image, c.ecard] at h1
  simpa using h1

theorem edge (c : Ctx G w C r n) {e : E} (he : e ∈ C) :
    ∃ i < n, G.Joins e (r i) (r (i + 1)) := by
  have hs := c.snark.simple
  have h0 : G.endAt e 0 ≠ w := fun h ↦ not_mem_of_zero hs c.rim.zero ⟨0, h⟩ he
  obtain ⟨i, hi, hx⟩ := c.surj h0
  obtain ⟨f, hf, hfj⟩ := c.step i
  obtain ⟨g, hg, hgj⟩ := c.step (i + (n - 1))
  have h5 := c.five
  rw [show i + (n - 1) + 1 = i + n by omega, c.per] at hgj
  have hne : f ≠ g := by
    rintro rfl
    have h := joins_right hs hfj (joins_symm hgj)
    rw [c.inj] at h
    have h2 : i + 1 ≡ i + (n - 1) [MOD n] := h
    have h3 := Nat.ModEq.add_left_cancel' i h2
    unfold Nat.ModEq at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    omega
  rcases two_edges hs (c.rim.two (r i) (c.ne i)) hf hg (at_iff.2 ⟨_, hfj⟩)
    (at_iff.2 ⟨_, joins_symm hgj⟩) hne e he ⟨0, hx.symm⟩ with rfl | rfl
  · exact ⟨i, hi, hfj⟩
  · by_cases h : i = 0
    · subst h
      refine ⟨n - 1, by omega, ?_⟩
      rw [show n - 1 + 1 = 0 + n by omega, c.per]
      simpa using hgj
    · refine ⟨i - 1, by omega, ?_⟩
      rw [show i + (n - 1) = i - 1 + n by omega, c.per] at hgj
      rwa [show i - 1 + 1 = i by omega]

theorem shift (c : Ctx G w C r n) (s : ℕ) : Ctx G w C (fun i ↦ r (s + i)) n := by
  refine ⟨c.snark, c.rim, ⟨?_, ?_, ?_⟩, c.card, c.odd, c.five, ?_⟩
  · rw [c.ecard]
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact c.ne _
    · intro hx
      obtain ⟨i, hi, rfl⟩ := c.surj hx
      have hsn := Nat.mod_lt s c.pos
      by_cases h : s % n ≤ i
      · refine ⟨i - s % n, by omega, ?_⟩
        rw [c.inj, ← Nat.mod_add_mod, Nat.add_sub_cancel' h]
      · refine ⟨i + n - s % n, by omega, ?_⟩
        rw [c.inj, ← Nat.mod_add_mod, show s % n + (i + n - s % n) = i + n by omega,
          Nat.add_mod_right]
  · intro i
    rw [c.ecard, ← add_assoc, c.per]
  · intro i
    exact c.step (s + i)
  · intro i j
    rw [c.inj]
    exact ⟨fun h ↦ Nat.ModEq.add_left_cancel' s h, fun h ↦ Nat.ModEq.add_left s h⟩

theorem next_ne (c : Ctx G w C r n) (i : ℕ) : r i ≠ r (i + 1) := by
  obtain ⟨e, -, he⟩ := c.step i
  exact joins_ne c.snark.simple he

/-- A mate is not the next vertex of the rim. -/
theorem mate_ne_next (c : Ctx G w C r n) (i : ℕ) : ¬ IsMate G w C (r i) (r (i + 1)) := by
  rintro ⟨-, -, e, he, hj⟩
  obtain ⟨f, hf, hfj⟩ := c.step i
  exact he (joins_inj c.snark.simple hj hfj ▸ hf)

theorem next_two_ne (c : Ctx G w C r n) (i : ℕ) : r i ≠ r (i + 2) := by
  intro h
  have h2 : i + 0 ≡ i + 2 [MOD n] := (c.inj _ _).1 h
  have h3 := Nat.ModEq.add_left_cancel' i h2
  have h5 := c.five
  unfold Nat.ModEq at h3
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

/-- The edge number `k` belongs to the matching of the mark `r 0` if and only if `k` is odd. -/
theorem mem_mark (c : Ctx G w C r n) {e : E} (he : e ∈ C) {k : ℕ} (hk : k < n)
    (hj : G.Joins e (r k) (r (k + 1))) :
    e ∈ markMatching G C (Finset.univ.erase w) r ↔ Odd k := by
  classical
  have hn := c.odd
  unfold markMatching
  rw [Finset.mem_filter, c.ecard]
  constructor
  · rintro ⟨-, i, hi, h⟩
    rcases joins_pair hj h with h1 | h1
    · exact ⟨i, c.injLt hk (by omega) h1.1⟩
    · have h2 := c.injLt hk hi h1.1
      subst h2
      exact absurd h1.2.symm (c.next_two_ne (2 * i + 1))
  · rintro ⟨i, rfl⟩
    refine ⟨he, i, ?_, hj⟩
    obtain ⟨m, hm⟩ := hn
    omega

/-- The same for the mark `r s`. -/
theorem mem_mark_shift (c : Ctx G w C r n) {e : E} (he : e ∈ C) {k s : ℕ} (hk : k < n) (hs : s < n)
    (hj : G.Joins e (r k) (r (k + 1))) :
    e ∈ markMatching G C (Finset.univ.erase w) (fun i ↦ r (s + i)) ↔
      (s ≤ k ∧ Odd (k - s)) ∨ (k < s ∧ Odd (k + n - s)) := by
  by_cases h : s ≤ k
  · rw [(c.shift s).mem_mark (k := k - s) he (by omega)]
    · simp only [h, true_and, not_lt.2 h, false_and, or_false]
    · rwa [Nat.add_sub_cancel' h, show s + (k - s + 1) = k + 1 by omega]
  · rw [(c.shift s).mem_mark (k := k + n - s) he (by omega)]
    · simp only [h, false_and, not_le.1 h, true_and, false_or]
    · rwa [show s + (k + n - s) = k + n by omega, show s + (k + n - s + 1) = k + 1 + n by omega,
        c.per, c.per]

end Ctx

end Rim
end FrankNonStrong
end GraphPuzzles
