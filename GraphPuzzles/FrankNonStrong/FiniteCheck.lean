module

public import GraphPuzzles.FrankNonStrong.FiniteStates

@[expose] public section

/-!
# Lemma 5.12: the test of a pair and of an order

(C2) makes `girthOK` true; `coreFree` excludes a circuit in the graph of the pairs that are not
states; and `check = true` gives Lemma 5.12.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

open IntervalSpec

/-! ### (C2) -/

section Girth

variable {k : ℕ} {μ : ℕ → ℕ} {l s h : ℕ}

theorem hadj_step {x y : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2 * k + 1) (hy : 1 ≤ y) (hy' : y ≤ 2 * k + 1)
    (h : y = x + 1 ∨ x = y + 1) : HAdj k μ l s x y :=
  ⟨Finset.mem_Icc.mpr ⟨hx, hx'⟩, Finset.mem_Icc.mpr ⟨hy, hy'⟩, by tauto⟩

/-- A chord of `H` with ends `x < y`. -/
structure IsHChord (k : ℕ) (μ : ℕ → ℕ) (l s x y : ℕ) : Prop where
  pos : 1 ≤ x
  lt : x < y
  le : y ≤ 2 * k + 1
  fwd : μ x = y
  bwd : μ y = x
  nl : x ≠ l
  ns : x ≠ s
  nl' : y ≠ l
  ns' : y ≠ s

theorem IsHChord.adj {x y : ℕ} (hc : IsHChord k μ l s x y) : HAdj k μ l s x y :=
  ⟨Finset.mem_Icc.mpr ⟨hc.pos, by have := hc.lt; have := hc.le; omega⟩,
    Finset.mem_Icc.mpr ⟨by have := hc.lt; omega, hc.le⟩, Or.inr (Or.inr ⟨by have := hc.lt; omega,
      hc.nl, hc.ns, hc.fwd⟩)⟩

theorem IsHChord.adj' {x y : ℕ} (hc : IsHChord k μ l s x y) : HAdj k μ l s y x :=
  ⟨Finset.mem_Icc.mpr ⟨by have := hc.lt; omega, hc.le⟩,
    Finset.mem_Icc.mpr ⟨hc.pos, by have := hc.lt; have := hc.le; omega⟩,
    Or.inr (Or.inr ⟨by have := hc.lt; omega, hc.nl', hc.ns', hc.bwd⟩)⟩

/-- Every chord has length at least five. -/
theorem chord_long (hc : IsCandidate k μ l s h) {x y : ℕ} (hx : IsHChord k μ l s x y) :
    x + 5 ≤ y := by
  by_contra hcon
  have h1 := hx.pos
  have h2 := hx.lt
  have h3 := hx.le
  have h4 : y ≠ x + 1 := fun e ↦
    hc.noDouble x (by rw [Finset.mem_Icc]; omega) hx.nl hx.ns (by rw [hx.fwd, e])
  refine hc.noShort (y - x + 1) (fun i ↦ x + i) (by omega) (by omega)
    (fun i _ j _ e ↦ by simpa using e) ?_
  intro i hi
  by_cases h5 : i + 1 = y - x + 1
  · rw [h5, Nat.mod_self]
    have : x + i = y := by omega
    simp only [this, Nat.add_zero]
    exact hx.adj'
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact hadj_step (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Two chords are not in a circuit of length at most five. -/
theorem chords_far (hc : IsCandidate k μ l s h) {x y x' y' : ℕ} (hx : IsHChord k μ l s x y)
    (hx' : IsHChord k μ l s x' y') (hlt : x < x') (hsmall : (x' - x) + dist y y' ≤ 3) : False := by
  have h1 := chord_long hc hx
  have h2 := chord_long hc hx'
  have h3 := hx.pos
  have h4 := hx.le
  have h5 := hx'.le
  have h6 : y ≠ y' := fun e ↦ by
    have := hx.bwd.symm.trans ((congrArg μ e).trans hx'.bwd)
    omega
  unfold dist at hsmall
  rcases Nat.lt_or_gt_of_ne h6 with h7 | h7
  · refine hc.noShort (x' - x + (y' - y) + 2)
      (fun i ↦ if i ≤ x' - x then x + i else y' - (i - (x' - x) - 1)) (by omega) (by omega) ?_ ?_
    · intro i hi j hj e
      split_ifs at e <;> omega
    · intro i hi
      by_cases e1 : i = x' - x
      · subst e1
        rw [Nat.mod_eq_of_lt (by omega)]
        have n1 : ¬ x' - x + 1 ≤ x' - x := by omega
        have n2 : x + (x' - x) = x' := by omega
        have n3 : y' - (x' - x + 1 - (x' - x) - 1) = y' := by omega
        simp only [le_refl, ↓reduceIte, n1, n2, n3]
        exact hx'.adj
      · by_cases e2 : i + 1 = x' - x + (y' - y) + 2
        · rw [e2, Nat.mod_self]
          have n1 : ¬ i ≤ x' - x := by omega
          have n2 : y' - (i - (x' - x) - 1) = y := by omega
          simp only [n1, ↓reduceIte, n2, Nat.zero_le, Nat.add_zero]
          exact hx.adj'
        · rw [Nat.mod_eq_of_lt (by omega)]
          refine hadj_step ?_ ?_ ?_ ?_ ?_ <;> split_ifs <;> omega
  · refine hc.noShort (x' - x + (y - y') + 2)
      (fun i ↦ if i ≤ x' - x then x + i else y' + (i - (x' - x) - 1)) (by omega) (by omega) ?_ ?_
    · intro i hi j hj e
      split_ifs at e <;> omega
    · intro i hi
      by_cases e1 : i = x' - x
      · subst e1
        rw [Nat.mod_eq_of_lt (by omega)]
        have n1 : ¬ x' - x + 1 ≤ x' - x := by omega
        have n2 : x + (x' - x) = x' := by omega
        have n3 : y' + (x' - x + 1 - (x' - x) - 1) = y' := by omega
        simp only [le_refl, ↓reduceIte, n1, n2, n3]
        exact hx'.adj
      · by_cases e2 : i + 1 = x' - x + (y - y') + 2
        · rw [e2, Nat.mod_self]
          have n1 : ¬ i ≤ x' - x := by omega
          have n2 : y' + (i - (x' - x) - 1) = y := by omega
          simp only [n1, ↓reduceIte, n2, Nat.zero_le, Nat.add_zero]
          exact hx.adj'
        · rw [Nat.mod_eq_of_lt (by omega)]
          refine hadj_step ?_ ?_ ?_ ?_ ?_ <;> split_ifs <;> omega

theorem girthOK_of {t : List (ℕ × ℕ)} (h1 : ∀ p ∈ t, 5 ≤ dist p.1 p.2)
    (h2 : t.Pairwise fun p p' ↦ 4 ≤ dist p.1 p'.1 + dist p.2 p'.2 ∧
      4 ≤ dist p.1 p'.2 + dist p.2 p'.1) : girthOK t = true := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    rw [List.pairwise_cons] at h2
    simp only [girthOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨h1 (a, b) (by simp), fun p hp ↦ h2.1 p hp⟩,
      ih (fun p hp ↦ h1 p (by simp [hp])) h2.2⟩

/-- **(C2) in the code**, for a list of chords, in positions lowered by one. -/
theorem girthOK_ok (hc : IsCandidate k μ l s h) {t : List (ℕ × ℕ)} (hn : t.Nodup)
    (ht : ∀ p ∈ t, IsHChord k μ l s (p.1 + 1) (p.2 + 1)) : girthOK t = true := by
  refine girthOK_of ?_ (hn.pairwise_of_forall_ne ?_)
  · intro p hp
    have := chord_long hc (ht p hp)
    unfold dist; omega
  · intro p hp p' hp' hne
    have g1 := ht p hp
    have g2 := ht p' hp'
    have g3 := chord_long hc g1
    have g4 := chord_long hc g2
    constructor
    · by_contra hcon
      rcases lt_trichotomy p.1 p'.1 with hlt | heq | hgt
      · exact chords_far hc g1 g2 (by omega) (by unfold dist at hcon ⊢; omega)
      · refine hne (Prod.ext heq ?_)
        have := g1.fwd
        rw [heq, g2.fwd] at this
        omega
      · exact chords_far hc g2 g1 (by omega) (by unfold dist at hcon ⊢; omega)
    · unfold dist; omega

end Girth

/-! ### The graph of the pairs that are not states -/

theorem exists_mask : ∀ X : Finset (Fin 5), ∃ n < 32, ∀ i : Fin 5,
    n.testBit i = decide (i ∈ X) := by decide

theorem coreFree_ok {st : ℕ} (hst : coreFree st = true) {rel : Fin 5 → Fin 5 → Prop}
    (hsymm : ∀ i j, rel i j → rel j i)
    (hrel : ∀ i j : Fin 5, i < j → st.testBit (5 * i + j) = true → ¬ rel i j) : ¬ HasCore rel := by
  rintro ⟨X, ⟨x, hx⟩, hX⟩
  obtain ⟨n, hn, hb⟩ := exists_mask X
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := hb x
    simp [hx] at this
  unfold coreFree at hst
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨a, ha5, ha, hlen⟩ := (hst n hn).resolve_left hn0
  have haX : (⟨a, ha5⟩ : Fin 5) ∈ X := by
    have := hb ⟨a, ha5⟩
    simp only [ha] at this
    exact of_decide_eq_true this.symm
  obtain ⟨b, hbX, c, hcX, hba, hca, hbc, r1, r2⟩ := hX _ haX
  have key : ∀ b : Fin 5, b ∈ X → b ≠ ⟨a, ha5⟩ → rel ⟨a, ha5⟩ b →
      (b : ℕ) ∈ (List.range 5).filter fun b ↦ n.testBit b &&
        (a != b && !(st.testBit (5 * min a b + max a b))) := by
    intro b hbX hne r
    have h1 : a ≠ (b : ℕ) := fun e ↦ hne (Fin.ext e.symm)
    have h2 : st.testBit (5 * min a (b : ℕ) + max a (b : ℕ)) = false := by
      rcases Nat.lt_or_gt_of_ne h1 with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]
        by_contra hcon
        exact hrel ⟨a, ha5⟩ b h (by simpa using hcon) r
      · rw [min_eq_right h.le, max_eq_left h.le]
        by_contra hcon
        exact hrel b ⟨a, ha5⟩ h (by simpa using hcon) (hsymm _ _ r)
    rw [List.mem_filter, List.mem_range]
    refine ⟨b.2, ?_⟩
    rw [hb b, h2]
    simp [hbX, h1]
  have m1 := key b hbX hba r1
  have m2 := key c hcX hca r2
  have hnd : ([(b : ℕ), (c : ℕ)]).Nodup := by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact fun e ↦ hbc (Fin.ext e)
  have := (List.subperm_of_subset hnd (l₂ := (List.range 5).filter fun b ↦ n.testBit b &&
        (a != b && !(st.testBit (5 * min a b + max a b)))) (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact m1
      · exact m2)).length_le
  simp only [List.length_cons, List.length_nil] at this
  omega

/-! ### All orders -/

theorem allOrders_ok {test : List ℕ → Bool} : ∀ (c : ℕ) (done left : List ℕ),
    left.length = c → allOrders test c done left = true →
    ∀ t : List ℕ, t.Perm left → test (done.reverse ++ t) = true
  | 0, done, left, hl, h, t, ht => by
    have : t = [] := by
      rw [← List.length_eq_zero_iff, ht.length_eq, hl]
    subst this
    simpa [allOrders] using h
  | c + 1, done, left, hl, h, t, ht => by
    rcases t with _ | ⟨j, t⟩
    · have := ht.length_eq
      simp [hl] at this
    · simp only [allOrders, List.all_eq_true] at h
      have hj : j ∈ left := ht.mem_iff.mp (by simp)
      have ht' : t.Perm (left.erase j) := by
        simpa using ht.erase j
      have := allOrders_ok c (j :: done) (left.erase j) (by rw [← ht'.length_eq]
                                                            have := ht.length_eq
                                                            simp at this; omega) (h j hj) t ht'
      simpa using this

theorem orderOK_of_check (hch : check = true) {k : ℕ} (h3 : 3 ≤ k) (h11 : k ≤ 11) {ord : List ℕ}
    (ho : ord.Perm (List.range' 1 k)) : orderOK k ord = true := by
  unfold check at hch
  rw [List.all_eq_true] at hch
  have h1 := hch k (by rw [List.mem_range'_1]; omega)
  unfold checkOrder at h1
  simpa using allOrders_ok k [] _ (by simp) h1 ord ho

/-! ### The test of an order -/

/-- `orderOK` tests the pair of a candidate. -/
theorem pairOK_of_order {k : ℕ} {ord : List ℕ} {chords : List (ℕ × ℕ)} {hole : ℕ}
    {mu : Array ℕ} (hmu : matchingOf k ord = mu)
    (hch : chords = ((List.range (2 * k + 1)).filter fun x ↦ decide (x < mu.getD x x)).map
      fun x ↦ (x, mu.getD x x))
    (hh : ((List.range (2 * k + 1)).find? fun x ↦ mu.getD x x == x).getD 0 = hole)
    (hok : orderOK k ord = true) (hnd : chords.Nodup) {p : ℕ × ℕ} (hp : p ∈ chords)
    (hlong : ∀ p' ∈ chords, p' ≠ p → 5 ≤ dist p'.1 p'.2) :
    pairOK k mu chords hole p = true := by
  have hs : ∀ p' ∈ chords.filter fun p ↦ decide (dist p.1 p.2 < 5), p' = p := by
    intro p' hp'
    rw [List.mem_filter, decide_eq_true_eq] at hp'
    by_contra hne
    have := hlong p' hp'.1 hne
    omega
  have hsn := hnd.filter fun p ↦ decide (dist p.1 p.2 < 5)
  unfold orderOK at hok
  simp only [hmu, ← hch, hh] at hok
  generalize chords.filter (fun p ↦ decide (dist p.1 p.2 < 5)) = short at *
  match short, hs, hsn, hok with
  | [], _, _, hok => exact List.all_eq_true.mp hok p hp
  | [q], hs, _, hok => rwa [hs q (by simp)] at hok
  | q :: q' :: t, hs, hsn, _ =>
    exfalso
    have e1 := hs q (by simp)
    have e2 := hs q' (by simp)
    simp [e1, e2] at hsn

theorem candidate_ok (hch : check = true) {k : ℕ} (h3 : 3 ≤ k) (h11 : k ≤ 11) {μ : ℕ → ℕ}
    {l s h : ℕ} (hc : IsCandidate k μ l s h) (hls : l < s) :
    ¬ HasCore fun i j : Fin 5 ↦ i ≠ j ∧ ¬ IsHState k μ l s h i j := by
  obtain ⟨ord, ho, hl⟩ := slots_of_passing hc.holed hc.passes
  have hok := orderOK_of_check hch h3 h11 ho
  have hr := repr_matchingOf ho hl
  generalize hmu : matchingOf k ord = mu at *
  have il := Finset.mem_Icc.mp hc.memL
  have is := Finset.mem_Icc.mp hc.memS
  have hsl : μ s = l := by rw [← hc.pair]; exact (hc.holed.1 l hc.memL).2
  have hhm : h ∈ Finset.Icc 1 (2 * k + 1) := by
    obtain ⟨p, _, hp, he, _⟩ := hc.passes 1 (by simp) rfl
    have hm := altPath_mem hp (i := 2 * k) (by omega)
    rwa [(hc.holed.2 _ hm).mp he] at hm
  have ih := Finset.mem_Icc.mp hhm
  have hhh := (hc.holed.2 h hhm).mpr rfl
  -- the hole found by the code
  have hhole : ((List.range (2 * k + 1)).find? fun x ↦ mu.getD x x == x).getD 0 = h - 1 := by
    have hfix : ∀ x < 2 * k + 1, mu.getD x x = x → x = h - 1 := by
      intro x hx e
      have hxI : x + 1 ∈ Finset.Icc 1 (2 * k + 1) := by rw [Finset.mem_Icc]; omega
      have := Finset.mem_Icc.mp (hc.holed.1 _ hxI).1
      rw [hr.getD hx] at e
      have := (hc.holed.2 _ hxI).mp (by omega)
      omega
    cases hf : (List.range (2 * k + 1)).find? fun x ↦ mu.getD x x == x with
    | none =>
      rw [List.find?_eq_none] at hf
      refine absurd ?_ (hf (h - 1) (by rw [List.mem_range]; omega))
      rw [hr.getD (by omega), Nat.sub_add_cancel ih.1, hhh]
      simp
    | some x =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      exact hfix x (List.mem_range.mp h2) (by simpa using h1)
  -- the chords
  obtain ⟨chords, hchords⟩ : ∃ chords, chords = ((List.range (2 * k + 1)).filter fun x ↦
      decide (x < mu.getD x x)).map fun x ↦ (x, mu.getD x x) := ⟨_, rfl⟩
  have hnd : chords.Nodup := by
    rw [hchords]
    exact (List.nodup_range.filter _).map fun x y e ↦ congrArg Prod.fst e
  have hmem : ∀ p, p ∈ chords ↔ p.1 < 2 * k + 1 ∧ p.1 < p.2 ∧ p.2 = μ (p.1 + 1) - 1 := by
    rintro ⟨x, y⟩
    rw [hchords, List.mem_map]
    constructor
    · rintro ⟨z, hz, e⟩
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hz
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hz.1, hz.2, hr.getD hz.1 _⟩
    · rintro ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      have e := (hr.getD h1 x).trans h3.symm
      exact ⟨x, by rw [List.mem_filter, List.mem_range, decide_eq_true_eq, e]; exact ⟨h1, h2⟩,
        by rw [e]⟩
  have hp0 : (l - 1, s - 1) ∈ chords := by
    rw [hmem]
    refine ⟨by simp only; omega, by simp only; omega, ?_⟩
    simp only [Nat.sub_add_cancel il.1, hc.pair]
  have hother : ∀ p ∈ chords, p ≠ (l - 1, s - 1) → IsHChord k μ l s (p.1 + 1) (p.2 + 1) := by
    rintro ⟨x, y⟩ hp hne
    obtain ⟨h1, h2, h3⟩ := (hmem _).mp hp
    simp only at h1 h2 h3 ⊢
    have g1 := hc.holed.1 (x + 1) (by rw [Finset.mem_Icc]; omega)
    have g2 := Finset.mem_Icc.mp g1.1
    have g3 : μ (x + 1) = y + 1 := by omega
    rw [g3] at g1 g2
    have hxl : x + 1 ≠ l := fun e ↦ by
      rw [e, hc.pair] at g3
      exact hne (by rw [Prod.mk.injEq]; omega)
    have hxs : x + 1 ≠ s := fun e ↦ by
      rw [e, hsl] at g3
      omega
    refine ⟨by omega, by omega, g2.2, g3, g1.2, hxl, hxs, fun e ↦ ?_, fun e ↦ ?_⟩
    · have := g1.2
      rw [e, hc.pair] at this
      exact hxs this.symm
    · have := g1.2
      rw [e, hsl] at this
      exact hxl this.symm
  have hpair := pairOK_of_order hmu hchords hhole hok hnd hp0 fun p hp hne ↦ by
    have := chord_long hc (hother p hp hne)
    unfold dist; omega
  have hgirth : girthOK (chords.filter (· != (l - 1, s - 1))) = true := by
    refine girthOK_ok hc (hnd.filter _) fun p hp ↦ ?_
    rw [List.mem_filter] at hp
    exact hother p hp.1 (by simpa using hp.2)
  obtain ⟨ν, t, hν, hνP, hag⟩ := hc.c3
  have henl := enlargedOK_ok hr hc.holed hc.ne hc.pair hc.memL hc.memS hhm hν hνP hag
  have c1l := hc.c1 l (Or.inl rfl)
  have c1s := hc.c1 s (Or.inr (Or.inl rfl))
  have c1h := hc.c1 h (Or.inr (Or.inr rfl))
  have z1 : ¬ l - 1 = 0 := by omega
  have z2 : ¬ s - 1 = 2 * k := by omega
  have z3 : ¬ h - 1 = 0 := by omega
  have z4 : ¬ h - 1 = 2 * k := by omega
  unfold pairOK at hpair
  simp only [hgirth, henl, Bool.or_eq_true, beq_iff_eq, z1, z2, z3, z4, Bool.not_true,
    Bool.false_eq_true, false_or] at hpair
  refine coreFree_ok hpair ?_ ?_
  · rintro i j ⟨hij, hn⟩
    exact ⟨hij.symm, fun ⟨_, a, b, hab, o1, o2⟩ ↦ hn ⟨hij, a, b, hab, o2, o1⟩⟩
  · intro i j hij hb hrel
    obtain ⟨i', j', hij', e, hst⟩ :=
      state_of_bit hr hc.holed hc.pair hsl hc.memL hc.memS hhm hb
    have h1 : i = i' := Fin.ext (by omega)
    have h2 : j = j' := Fin.ext (by omega)
    subst h1 h2
    exact hrel.2 hst

/-! ### The names `l`, `s` can be exchanged -/

theorem candidate_swap {k : ℕ} {μ : ℕ → ℕ} {l s h : ℕ} (hc : IsCandidate k μ l s h) :
    IsCandidate k μ s l h where
  holed := hc.holed
  passes := hc.passes
  memL := hc.memS
  memS := hc.memL
  ne := hc.ne.symm
  pair := by rw [← hc.pair]; exact (hc.holed.1 l hc.memL).2
  c1 := fun x hx ↦ hc.c1 x (by tauto)
  noDouble := fun x hx h1 h2 ↦ hc.noDouble x hx h2 h1
  noShort := fun m q h1 h2 h3 h4 ↦ hc.noShort m q h1 h2 h3 fun i hi ↦ by
    obtain ⟨g1, g2, g3⟩ := h4 i hi
    exact ⟨g1, g2, by tauto⟩
  c3 := by
    obtain ⟨ν, t, h1, h2, h3⟩ := hc.c3
    exact ⟨ν, t, h1, h2, fun x hx n1 n2 n3 ↦ h3 x hx n2 n1 n3⟩

theorem hstate_swap {k : ℕ} {μ : ℕ → ℕ} {l s h : ℕ} {i j : Fin 5}
    (hst : IsHState k μ s l h i j) :
    IsHState k μ l s h (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) := by
  obtain ⟨hij, a, b, hab, h1, h2⟩ := hst
  have e : ∀ t : Fin 5, hTerminals k l s h a b (Equiv.swap 1 2 t) = hTerminals k s l h a b t := by
    intro t
    fin_cases t <;> rfl
  have honce : ∀ t, OnceOn Finset.univ (hTerminals k s l h a b) t →
      OnceOn Finset.univ (hTerminals k l s h a b) (Equiv.swap 1 2 t) := by
    intro t ht u _ hu
    have := ht (Equiv.swap 1 2 u) (Finset.mem_univ _) fun h ↦ hu (by rw [← h]; simp)
    rw [← e, ← e, Equiv.swap_apply_self] at this
    exact this
  exact ⟨fun h ↦ hij ((Equiv.swap 1 2).injective h), a, b,
    ⟨hab.proper, fun x hx n1 n2 n3 ↦ hab.pairs x hx n2 n1 n3⟩, honce i h1, honce j h2⟩

/-- **Lemma 5.12, finite interval lemma** (`nh:finite`), from the closed computation. -/
theorem finiteStatement (h : IntervalSpec.check = true) : FiniteStatement := by
  intro k h3 h11 μ l s h' hc
  rcases Nat.lt_or_gt_of_ne hc.ne with hlt | hgt
  · exact candidate_ok h h3 h11 hc hlt
  · intro hcore
    refine candidate_ok h h3 h11 (candidate_swap hc) hgt ?_
    obtain ⟨X, hX, hX'⟩ := hcore
    refine ⟨X.map (Equiv.swap 1 2).toEmbedding, hX.map, ?_⟩
    intro a ha
    rw [Finset.mem_map] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, c, hc', h1, h2, h3, h4, h5⟩ := hX' a ha
    have inj := (Equiv.swap (1 : Fin 5) 2).injective
    have key : ∀ b, a ≠ b ∧ ¬ IsHState k μ l s h' a b →
        Equiv.swap 1 2 a ≠ Equiv.swap 1 2 b ∧
          ¬ IsHState k μ s l h' (Equiv.swap 1 2 a) (Equiv.swap 1 2 b) := by
      rintro b ⟨g1, g2⟩
      refine ⟨fun e ↦ g1 (inj e), fun e ↦ g2 ?_⟩
      simpa using hstate_swap e
    exact ⟨_, Finset.mem_map_of_mem _ hb, _, Finset.mem_map_of_mem _ hc', fun e ↦ h1 (inj e),
      fun e ↦ h2 (inj e), fun e ↦ h3 (inj e), key b h4, key c h5⟩

end Finite
end FrankNonStrong
end GraphPuzzles
