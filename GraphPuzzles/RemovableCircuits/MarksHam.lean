module

public import GraphPuzzles.RemovableCircuits.MarksLink

@[expose] public section

/-!
# Marks: the chord diagram of a level

* `exists_diagram`: the spokes of a level as chords of the light Hamilton circuit; the number of
  chords is the number of labels of the level.
* `valid`: the links of either parity together with the chords form one circuit.
* `sep_marked`: each arc between the two ends of a chord contains a marked link.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Marks

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {t : ℕ} {lev : Fin n → ℕ} {i k : ℕ}
  {pos : Fin (2 * k) → Bool × Fin n}

/-- The end on the rim `b` of the spoke `j`. -/
def vtx (π : Equiv.Perm (Fin n)) (b : Bool) (j : Fin n) : Bool × Fin n :=
  (b, if b then π j else j)

theorem lab_vtx (b : Bool) (j : Fin n) : lab π (vtx π b j) = j := by
  cases b <;> simp [vtx, lab]

theorem vtx_lab (x : Bool × Fin n) : vtx π x.1 (lab π x) = x := by
  obtain ⟨b, j⟩ := x; cases b <;> simp [vtx, lab]

theorem across_vtx (j : Fin n) : vtx π true j = across π (vtx π false j) := by
  simp [vtx, across]

theorem vtx_level {b : Bool} {j : Fin n} (h : j ≠ s ∧ lev j = i) :
    ¬ IsRoot π s (vtx π b j) ∧ lev (lab π (vtx π b j)) = i := by
  rw [root_iff, lab_vtx]; exact h

theorem exists_diagram (he : IsEnum π s lev i pos) :
    (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = i).card = k ∧
      ∃ c : Chords k, IsDiagram π pos c ∧
        ∀ a, (pos (c (a, false))).1 = false ∧ (pos (c (a, true))).1 = true := by
  classical
  let L := {j : Fin n // j ≠ s ∧ lev j = i}
  let g : Fin (2 * k) → L × Bool := fun m ↦
    (⟨lab π (pos m), by
      have := pos_level he m
      rwa [root_iff] at this⟩, (pos m).1)
  have hg : Function.Bijective g := by
    constructor
    · intro m m' h
      apply he.inj
      have h1 := congrArg (fun z ↦ z.1.1) h
      have h2 := congrArg Prod.snd h
      simp only [g] at h1 h2
      rw [← vtx_lab (π := π) (pos m), ← vtx_lab (π := π) (pos m'), h1, h2]
    · rintro ⟨⟨j, hj⟩, b⟩
      obtain ⟨m, hm⟩ := (he.range (vtx π b j)).1 (vtx_level hj)
      refine ⟨m, Prod.ext (Subtype.ext ?_) ?_⟩
      · change lab π (pos m) = j
        rw [hm, lab_vtx]
      · change (pos m).1 = b
        rw [hm]; rfl
  let E := Equiv.ofBijective g hg
  have hc : Fintype.card L = k := by
    have := Fintype.card_congr E
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
    omega
  refine ⟨by rw [← hc, Fintype.card_subtype], ?_⟩
  let e : Fin k ≃ L := (Fintype.equivFinOfCardEq hc).symm
  let c : Chords k := (Equiv.prodCongr e (Equiv.refl Bool)).trans E.symm
  have hpos : ∀ a b, pos (c (a, b)) = vtx π b (e a).1 := by
    intro a b
    have h : g (c (a, b)) = (e a, b) := E.apply_symm_apply (e a, b)
    have h1 := congrArg (fun z ↦ z.1.1) h
    have h2 := congrArg Prod.snd h
    simp only [g] at h1 h2
    rw [← vtx_lab (π := π) (pos (c (a, b))), h1, h2]
  refine ⟨c, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hpos, hpos, across_vtx]
  · rw [hpos, hpos]; exact ⟨rfl, rfl⟩

theorem reach (hn : n % 2 = 1) (h3 : 3 ≤ n) (hc : IsChain π s t lev)
    (he : IsEnum π s lev i pos) {b : ℕ} (hb : b < 2) (m m' : Fin (2 * k)) :
    Relation.ReflTransGen (fun a a' ↦ pos a' = across π (pos a) ∨ a' = stp b a) m m' := by
  set H : Fin (2 * k) → Fin (2 * k) → Prop :=
    fun a a' ↦ pos a' = across π (pos a) ∨ a' = stp b a with hH
  set c := linkColour i b with hcdef
  let R : Bool × Fin n → Prop := fun x ↦ ∃ a, pos a = x ∧ Relation.ReflTransGen H m a
  let Z : Bool × Fin n → Prop := fun w ↦ (lev (lab π w) = i ∧ R w) ∨
    (lev (lab π w) ≠ i ∧ (∃ y, R y ∧ Run π s lev i c w y) ∧
      ∃ y, R y ∧ Run π s lev i c (across π w) y)
  have Zacross : ∀ w, ¬ IsRoot π s w → Z w → Z (across π w) := by
    rintro w hw (⟨h1, a, rfl, h2⟩ | ⟨h1, h2, h4⟩)
    · left
      have hl : lev (lab π (across π (pos a))) = i := by rwa [lab_across]
      obtain ⟨a', ha'⟩ := (he.range _).1 ⟨by rwa [across_root], hl⟩
      exact ⟨hl, a', ha', h2.tail (Or.inl ha')⟩
    · right
      exact ⟨by rwa [lab_across], h4, by rwa [across_across]⟩
  have Zrim : ∀ w, ¬ IsRoot π s w → Z w → Z (rimS π s c w) := by
    intro w hw hZ
    have hf := rimS_facts π s hn h3 (c := c) hw
    have h1 : ∃ y, R y ∧ Run π s lev i c (rimS π s c w) y := by
      rcases hZ with ⟨h1, a, rfl, h2⟩ | ⟨h1, -, y, h2, h4⟩
      · exact ⟨_, ⟨stp b a, rfl, h2.tail (Or.inr rfl)⟩, link_stp hn h3 he hb a⟩
      · cases h4 with
        | stop h => exact absurd (by rwa [lab_across] at h) h1
        | hop _ h => exact ⟨y, h2, by rwa [across_across] at h⟩
    by_cases hl : lev (lab π (rimS π s c w)) = i
    · obtain ⟨y, h2, h4⟩ := h1
      left
      refine ⟨hl, ?_⟩
      rw [← run_det h4 (Run.stop hl)]
      exact h2
    · right
      refine ⟨hl, h1, ?_⟩
      have h5 : ∃ y, R y ∧ Run π s lev i c w y := by
        rcases hZ with ⟨h1, h2⟩ | ⟨-, h2, -⟩
        · exact ⟨w, h2, Run.stop h1⟩
        · exact h2
      obtain ⟨y, h2, h4⟩ := h5
      exact ⟨y, h2, Run.hop (by rwa [lab_across]) (by rwa [across_across, hf.2])⟩
  -- the invariant along a walk on the circuit, which may pass through an end of `s`
  let I : Bool × Fin n → Prop := fun w ↦ (¬ IsRoot π s w → Z w) ∧
    (IsRoot π s w → ∀ y, ¬ IsRoot π s y → rimNext π s c y = w → Z y)
  have step : ∀ w w', LayerAdj π s c w w' → I w → I w' := by
    intro w w' hw hI
    by_cases hr : IsRoot π s w
    · have hr' : ¬ IsRoot π s w' := fun h ↦ layer_root_root π s (by omega) hr h hw
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h hr'⟩
      rcases layer_step π s hr' (layer_symm π s hw) with h | h
      · exact absurd ((across_root π s w').1 (h ▸ hr)) hr'
      · exact hI.2 hr w' hr' h.symm
    · have hZ := hI.1 hr
      rcases layer_step π s hr hw with rfl | rfl
      · have h' : ¬ IsRoot π s (across π w) := by rwa [across_root]
        exact ⟨fun _ ↦ Zacross w hr hZ, fun h ↦ absurd h h'⟩
      · constructor
        · intro h
          have := Zrim w hr hZ
          rwa [rimS_eq, ite_eq_right h] at this
        · intro h y _ hyw
          rcases rimS_common π s h hyw with rfl | rfl
          · exact hZ
          · exact Zrim w hr hZ
  have p := pos_level he m
  have p' := pos_level he m'
  have walk := hc.conn c (pos m) (pos m') p.1 p'.1 (by rw [p.2, p'.2])
  have hI : I (pos m') := by
    generalize pos m' = w at walk
    induction walk with
    | refl => exact ⟨fun _ ↦ Or.inl ⟨p.2, m, rfl, .refl⟩, fun h ↦ absurd h p.1⟩
    | tail _ h ih => exact step _ _ h ih
  rcases hI.1 p'.1 with ⟨-, a, ha, h⟩ | ⟨h, -⟩
  · rwa [he.inj ha] at h
  · exact absurd p'.2 h

theorem pos_flip {c : Chords k} (hd : IsDiagram π pos c) (x : Fin k × Bool) :
    pos (c (flipSlot x)) = across π (pos (c x)) := by
  obtain ⟨a, b⟩ := x
  cases b
  · exact hd a
  · change pos (c (a, false)) = _
    rw [hd a, across_across]

theorem slot_reach {c : Chords k} (he : IsEnum π s lev i pos) (hd : IsDiagram π pos c) {b : ℕ}
    {m m' : Fin (2 * k)}
    (h : Relation.ReflTransGen (fun a a' ↦ pos a' = across π (pos a) ∨ a' = stp b a) m m') :
    Relation.ReflTransGen (fun x y ↦ y = flipSlot x ∨ y = c.symm (stp b (c x)))
      (c.symm m) (c.symm m') := by
  induction h with
  | refl => exact .refl
  | @tail a a' _ h ih =>
    refine ih.tail ?_
    rcases h with h | h
    · left
      apply c.injective
      apply he.inj
      rw [pos_flip hd, c.apply_symm_apply, c.apply_symm_apply, h]
    · right
      rw [c.apply_symm_apply, h]

theorem valid (hn : n % 2 = 1) (h3 : 3 ≤ n) (hc : IsChain π s t lev)
    (he : IsEnum π s lev i pos) {c : Chords k} (hd : IsDiagram π pos c) (root : Fin k) :
    (c.toMarkedPair root).IsValid where
  p_invol := (Chord.chord_light c root).p_invol
  q_invol := (Chord.chord_light c root).q_invol
  p_ne := (Chord.chord_light c root).p_ne
  q_ne := (Chord.chord_light c root).q_ne
  hamP x y := by
    have := slot_reach he hd (reach hn h3 hc he (b := 0) (by omega) (c x) (c y))
    rw [c.symm_apply_apply, c.symm_apply_apply] at this
    exact this
  hamQ x y := by
    have := slot_reach he hd (reach hn h3 hc he (b := 1) (by omega) (c x) (c y))
    rw [c.symm_apply_apply, c.symm_apply_apply] at this
    simp only [stp_one] at this
    exact this

/-! ### Arcs between the ends of a chord -/

theorem unmarked_rim (he : IsEnum π s lev i pos) {m : Fin (2 * k)}
    (h : ¬ LinkMarked π s lev i pos m) : (pos (finRotate (2 * k) m)).1 = (pos m).1 := by
  rw [link_unmarked (c := linkColour i m.val) h (he.link m), rimNext_fst]

theorem climb (he : IsEnum π s lev i pos) {lo : ℕ} (hlo : lo < 2 * k) :
    ∀ hi (hhi : hi < 2 * k), lo ≤ hi →
      (∀ m : Fin (2 * k), lo ≤ m.val → m.val < hi → ¬ LinkMarked π s lev i pos m) →
      (pos ⟨hi, hhi⟩).1 = (pos ⟨lo, hlo⟩).1 := by
  intro hi
  induction hi with
  | zero =>
    intro hhi h _
    have : lo = 0 := by omega
    subst this; rfl
  | succ hi ih =>
    intro hhi h hm
    rcases Nat.lt_or_ge hi lo with h' | h'
    · have : lo = hi + 1 := by omega
      subst this; rfl
    · rw [← ih (by omega) h' fun m h1 h2 ↦ hm m h1 (by omega)]
      have := unmarked_rim he (hm ⟨hi, by omega⟩ h' (by simp))
      rw [← this]
      congr 2
      apply Fin.ext
      rw [Chord.rotate_val]
      simp only
      rw [ite_eq_right (by omega)]

theorem arcs (he : IsEnum π s lev i pos) {x y : Fin (2 * k)} (hxy : x < y)
    (h : (pos x).1 ≠ (pos y).1) :
    (∃ m, LinkMarked π s lev i pos m ∧ (x ≤ m ∧ m < y)) ∧
      ∃ m, LinkMarked π s lev i pos m ∧ ¬ (x ≤ m ∧ m < y) := by
  constructor
  · by_contra hne
    exact h (climb he x.2 y.val y.2 hxy.le fun m h1 h2 h3 ↦ hne ⟨m, h3, h1, h2⟩).symm
  · by_contra hne
    have hm : ∀ m : Fin (2 * k), ¬ (x ≤ m ∧ m < y) → ¬ LinkMarked π s lev i pos m :=
      fun m h1 h2 ↦ hne ⟨m, h2, h1⟩
    have hx := x.2
    have hy := y.2
    have hv : x.val < y.val := hxy
    have e1 := climb he (lo := 0) (by omega) x.val x.2 (by omega) fun m _ h2 ↦ hm m (by
      rintro ⟨h4, -⟩
      have : x.val ≤ m.val := h4
      omega)
    have e2 := climb he y.2 (2 * k - 1) (by omega) (by omega) fun m h1 _ ↦ hm m (by
      rintro ⟨-, h4⟩
      have : m.val < y.val := h4
      omega)
    have e3 := unmarked_rim he (hm ⟨2 * k - 1, by omega⟩ (by
      rintro ⟨-, h4⟩
      have : 2 * k - 1 < y.val := h4
      omega))
    have e4 : finRotate (2 * k) ⟨2 * k - 1, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      rw [Chord.rotate_val]
      simp only
      rw [ite_eq_left (by omega)]
    rw [e4] at e3
    exact h (e1.trans (e3.trans e2))

theorem sep_marked (he : IsEnum π s lev i pos) {c : Chords k}
    (hr : ∀ a, (pos (c (a, false))).1 = false ∧ (pos (c (a, true))).1 = true) (a : Fin k) :
    ∃ m m' : Fin (2 * k), LinkMarked π s lev i pos m ∧ LinkMarked π s lev i pos m' ∧
      Sep c a m ∧ ¬ Sep c a m' := by
  have h := hr a
  unfold Sep
  rcases lt_trichotomy (c (a, false)) (c (a, true)) with h1 | h1 | h1
  · obtain ⟨⟨m, h2, h3⟩, m', h4, h5⟩ := arcs he h1 (by rw [h.1, h.2]; simp)
    rw [min_eq_left h1.le, max_eq_right h1.le]
    exact ⟨m, m', h2, h4, h3, h5⟩
  · rw [h1, h.2] at h
    exact absurd h.1 (by simp)
  · obtain ⟨⟨m, h2, h3⟩, m', h4, h5⟩ := arcs he h1 (by rw [h.1, h.2]; simp)
    rw [min_eq_right h1.le, max_eq_left h1.le]
    exact ⟨m, m', h2, h4, h3, h5⟩

end Marks
end RemovableCircuits
end GraphPuzzles
