module

public import GraphPuzzles.FrankNonStrong.OcBasic

@[expose] public section

/-! # Section 4, the assignments in the proof of the contact test -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V}

/-! ### Central pairs and readings -/

omit [DecidableEq E] in
theorem central_mem (hc : IsCentralPair G w Φ R) : R ∈ comps G Φ ∧ Odd R.card := by
  have h : R ∈ oddComponents G Φ := by rw [hc.odd]; simp
  simpa [oddComponents] using h

omit [DecidableEq E] in
theorem ne_of_mem (hc : IsCentralPair G w Φ R) {x : V} (hx : x ∈ R) : x ≠ w := by
  rintro rfl; exact hc.notMem hx

theorem not_mem_of_at (hs : G.IsSimple) (hc : IsCentralPair G w Φ R) {e : E}
    (he : AtVertex G e w) : e ∉ Φ := by
  intro h
  have h0 := hc.zero
  rw [degreeIn_eq hs, Finset.card_eq_zero] at h0
  have : e ∈ Φ ∩ inc G w := Finset.mem_inter.2 ⟨h, mem_inc.2 he⟩
  rw [h0] at this
  simp at this

/-- The facts on a reading used below. -/
structure Cyc (n : ℕ) (r : ℕ → V) : Prop where
  three : 3 ≤ n
  odd : n % 2 = 1
  eq_iff : ∀ i j, r i = r j ↔ i % n = j % n

theorem cyc_of (hread : ReadingStatement.{u, v}) (hs : G.IsSimple) (hc : IsCentralPair G w Φ R)
    {r : ℕ → V} (hr : IsReading G Φ R r) : Cyc R.card r := by
  obtain ⟨h1, h2⟩ := central_mem hc
  obtain ⟨h3, -, h4⟩ := hread V E G Φ R hs h1 fun v hv ↦ hc.two v (ne_of_mem hc hv)
  exact ⟨h3, Nat.odd_iff.1 h2, (h4 r hr).1⟩

omit [Fintype V] [DecidableEq V] in
theorem Cyc.inj {n : ℕ} {r : ℕ → V} (h : Cyc n r) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : r i = r j) : i = j := by
  have := (h.eq_iff i j).1 hij
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

omit [Fintype V] [DecidableEq V] in
theorem Cyc.mod {n : ℕ} {r : ℕ → V} (h : Cyc n r) (i : ℕ) : r (i % n) = r i :=
  (h.eq_iff _ _).2 (Nat.mod_mod _ _)

theorem succ_mod (i : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (i % n + 1 < n ∧ (i + 1) % n = i % n + 1) ∨ (i % n + 1 = n ∧ (i + 1) % n = 0) := by
  have h := Nat.mod_lt i (by omega : 0 < n)
  have h1 : (i + 1) % n = (i % n + 1) % n := by simp
  rcases Nat.lt_or_ge (i % n + 1) n with h2 | h2
  · exact .inl ⟨h2, by rw [h1, Nat.mod_eq_of_lt h2]⟩
  · have : i % n + 1 = n := by omega
    exact .inr ⟨this, by rw [h1, this, Nat.mod_self]⟩

omit [DecidableEq E] in
theorem reading_mem {r : ℕ → V} (hr : IsReading G Φ R r) (hn : 0 < R.card) (i : ℕ) : r i ∈ R := by
  have h : ∀ k i, i < R.card → r (i + k * R.card) ∈ R := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [← hr.image, Nat.zero_mul, Nat.add_zero]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)
    | succ k ih =>
      intro i hi
      rw [Nat.succ_mul, ← Nat.add_assoc, hr.period]
      exact ih i hi
  have := h (i / R.card) (i % R.card) (Nat.mod_lt _ hn)
  rwa [Nat.mod_add_div'] at this

omit [DecidableEq E] in
theorem reading_exists {r : ℕ → V} (hr : IsReading G Φ R r) {x : V} (hx : x ∈ R) :
    ∃ i < R.card, r i = x := by
  rw [← hr.image] at hx
  obtain ⟨i, hi, hx⟩ := Finset.mem_image.1 hx
  exact ⟨i, Finset.mem_range.1 hi, hx⟩

omit [DecidableEq V] [DecidableEq E] in
theorem mem_mark {r : ℕ → V} {e : E} : e ∈ markMatching G Φ R r ↔
    e ∈ Φ ∧ ∃ i, 2 * i + 2 < R.card ∧ G.Joins e (r (2 * i + 1)) (r (2 * i + 2)) := by
  simp [markMatching]

omit [DecidableEq V] [DecidableEq E] in
/-- The edge from `r i` to `r (i + 1)` is in `T_m` if and only if the rank of `r i` is odd. -/
theorem mark_iff {r : ℕ → V} (hy : Cyc R.card r) {e : E} (he : e ∈ Φ) {i : ℕ}
    (hj : G.Joins e (r i) (r (i + 1))) : e ∈ markMatching G Φ R r ↔ i % R.card % 2 = 1 := by
  have h3 := hy.three
  have hodd := hy.odd
  have hs := succ_mod i (n := R.card) (by omega)
  rw [mem_mark]
  constructor
  · rintro ⟨-, k, hk, hj'⟩
    rcases joins_at_cases hj' (joins_at hj).1 with h | h
    · have := (hy.eq_iff _ _).1 h
      rw [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < R.card)] at this
      omega
    · have h' : r (i + 1) = r (2 * k + 1) := by
        rw [h] at hj
        exact joins_other hj (joins_symm hj')
      have h1 := (hy.eq_iff _ _).1 h
      have h2 := (hy.eq_iff _ _).1 h'
      rw [Nat.mod_eq_of_lt (by omega : 2 * k + 1 < R.card)] at h2
      rw [Nat.mod_eq_of_lt (by omega : 2 * k + 2 < R.card)] at h1
      omega
  · intro h
    refine ⟨he, i % R.card / 2, by omega, ?_⟩
    have e1 : r (2 * (i % R.card / 2) + 1) = r i := by
      rw [show 2 * (i % R.card / 2) + 1 = i % R.card by omega, hy.mod]
    have e2 : r (2 * (i % R.card / 2) + 2) = r (i + 1) := by
      rw [show 2 * (i % R.card / 2) + 2 = (i + 1) % R.card by omega, hy.mod]
    rwa [e1, e2]

/-- The three edges at a vertex other than `w`: `o` is outside `Φ`, and `a`, `b` are in `Φ`. -/
structure Star (G : LoopMultigraph V E) (Φ : Finset E) (x : V) (o a b : E) : Prop where
  ato : AtVertex G o x
  ata : AtVertex G a x
  atb : AtVertex G b x
  o_not : o ∉ Φ
  a_mem : a ∈ Φ
  b_mem : b ∈ Φ
  ne : a ≠ b

omit [DecidableEq V] [DecidableEq E] in
theorem Star.oa {x : V} {o a b : E} (h : Star G Φ x o a b) : o ≠ a := by
  rintro rfl; exact h.o_not h.a_mem

omit [DecidableEq V] [DecidableEq E] in
theorem Star.ob {x : V} {o a b : E} (h : Star G Φ x o a b) : o ≠ b := by
  rintro rfl; exact h.o_not h.b_mem

omit [DecidableEq V] [DecidableEq E] in
theorem Star.symm {x : V} {o a b : E} (h : Star G Φ x o a b) : Star G Φ x o b a :=
  ⟨h.ato, h.atb, h.ata, h.o_not, h.b_mem, h.a_mem, h.ne.symm⟩

theorem Star.inc_eq (hG : IsSnark G) {x : V} {o a b : E} (h : Star G Φ x o a b) :
    inc G x = {o, a, b} :=
  Oc.inc_eq hG.simple (hG.cubic x) h.ato h.ata h.atb h.oa h.ob h.ne

theorem Star.cases (hG : IsSnark G) {x : V} {o a b : E} (h : Star G Φ x o a b) {e : E}
    (he : AtVertex G e x) : e = o ∨ e = a ∨ e = b :=
  at_cases hG.simple (hG.cubic x) h.ato h.ata h.atb h.oa h.ob h.ne he

theorem Star.div (hG : IsSnark G) {x : V} {o a b : E} (h : Star G Φ x o a b) (k : E → ℤ) :
    divergence G k x = valueAt G k o x + valueAt G k a x + valueAt G k b x :=
  div_three hG.simple (hG.cubic x) h.ato h.ata h.atb h.oa h.ob h.ne k

theorem exists_star (hG : IsSnark G) {x : V} (h2 : G.degreeIn Φ x = 2) :
    ∃ o a b, Star G Φ x o a b := by
  rw [degreeIn_eq hG.simple] at h2
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ Φ ∩ inc G x := by rw [h]; simp
  have hb : b ∈ Φ ∩ inc G x := by rw [h]; simp
  rw [Finset.mem_inter, mem_inc] at ha hb
  have h3 : ∃ o ∈ inc G x, o ∉ Φ ∩ inc G x := by
    by_contra hno
    push Not at hno
    have := Finset.card_le_card hno
    rw [card_inc hG.simple, hG.cubic, h2] at this
    omega
  obtain ⟨o, ho, ho'⟩ := h3
  exact ⟨o, a, b, mem_inc.1 ho, ha.2, hb.2, fun h ↦ ho' (Finset.mem_inter.2 ⟨h, ho⟩), ha.1, hb.1,
    hab⟩

theorem Star.sum_deg (hG : IsSnark G) {x : V} {o a b : E} (h : Star G Φ x o a b) (M : Finset E) :
    G.degreeIn M x = (if o ∈ M then 1 else 0) + (if a ∈ M then 1 else 0) +
      if b ∈ M then 1 else 0 := by
  rw [degreeIn_eq hG.simple, h.inc_eq hG, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.card_filter, Finset.sum_insert (by simp [h.oa, h.ob]),
    Finset.sum_insert (by simp [h.ne]), Finset.sum_singleton, add_assoc]

variable {T₀ : Finset E}

/-- The star at the vertex of rank `j`: `a` leads to the next vertex, `b` to the preceding one. -/
theorem star_rank (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    {j : ℕ} (hj : j < R.card) :
    ∃ o a b, Star G Φ (r j) o a b ∧ G.Joins a (r j) (r (j + 1)) ∧
      G.Joins b (r j) (r (j + (R.card - 1))) ∧
      (a ∈ T₀ ∪ markMatching G Φ R r ↔ j % 2 = 1) ∧
      (b ∈ T₀ ∪ markMatching G Φ R r ↔ j % 2 = 0 ∧ j ≠ 0) := by
  have h3 := hy.three
  have hodd := hy.odd
  have hmem := reading_mem hr (by omega) j
  obtain ⟨a, ha, hja⟩ := hr.step j
  obtain ⟨b, hb, hjb⟩ := hr.step (j + (R.card - 1))
  have hb' : r (j + (R.card - 1) + 1) = r j := by
    rw [show j + (R.card - 1) + 1 = j + R.card by omega, hr.period]
  have hma := mark_iff hy ha hja
  have hmb := mark_iff hy hb hjb
  rw [hb'] at hjb
  have hmod : (j + (R.card - 1)) % R.card = if j = 0 then R.card - 1 else j - 1 := by
    split_ifs with h
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show j + (R.card - 1) = j - 1 + R.card by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt hj] at hma
  rw [hmod] at hmb
  have hab : a ≠ b := by
    rintro rfl
    have h := joins_other hja (joins_symm hjb)
    have h1 := (hy.eq_iff _ _).1 h
    have h2 := succ_mod j (n := R.card) (by omega)
    rw [hmod] at h1
    rw [Nat.mod_eq_of_lt hj] at h2
    split_ifs at h1 <;> omega
  obtain ⟨o, a', b', hst⟩ := exists_star hG (hc.two _ (ne_of_mem hc hmem))
  have hoa : o ≠ a := by rintro rfl; exact hst.o_not ha
  have hob : o ≠ b := by rintro rfl; exact hst.o_not hb
  have hnot : ∀ e, AtVertex G e (r j) → e ∉ T₀ := by
    intro e he hin
    have h := h0.zero _ hmem
    rw [degreeIn_eq hG.simple, Finset.card_eq_zero] at h
    have : e ∈ T₀ ∩ inc G (r j) := Finset.mem_inter.2 ⟨hin, mem_inc.2 he⟩
    rw [h] at this
    simp at this
  refine ⟨o, a, b, ⟨hst.ato, (joins_at hja).1, (joins_at hjb).2, hst.o_not, ha, hb, hab⟩, hja,
    joins_symm hjb, ?_, ?_⟩
  · rw [Finset.mem_union, hma]
    simp [hnot a (joins_at hja).1]
  · rw [Finset.mem_union, hmb]
    simp only [hnot b (joins_at hjb).2, false_or]
    split_ifs <;> omega

/-- `T = T_0 ∪ T_m` covers every vertex except `w` and `m` once. -/
theorem star_T (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    {x : V} (hx : x ≠ w) {o a b : E} (hst : Star G Φ x o a b) :
    (x = r 0 → a ∉ T₀ ∪ markMatching G Φ R r ∧ b ∉ T₀ ∪ markMatching G Φ R r) ∧
    (x ≠ r 0 → (a ∈ T₀ ∪ markMatching G Φ R r ∧ b ∉ T₀ ∪ markMatching G Φ R r) ∨
      (a ∉ T₀ ∪ markMatching G Φ R r ∧ b ∈ T₀ ∪ markMatching G Φ R r)) := by
  by_cases hxR : x ∈ R
  · obtain ⟨j, hj, rfl⟩ := reading_exists hr hxR
    obtain ⟨o', a', b', hst', -, -, h1, h2⟩ := star_rank hG hc h0 hr hy hj
    have hj0 : r j = r 0 ↔ j = 0 := ⟨fun h ↦ hy.inj hj (by omega) h, fun h ↦ by rw [h]⟩
    have ha := hst'.cases hG hst.ata
    have hb := hst'.cases hG hst.atb
    have ha' : a ≠ o' := by rintro rfl; exact hst'.o_not hst.a_mem
    have hb' : b ≠ o' := by rintro rfl; exact hst'.o_not hst.b_mem
    have hne := hst.ne
    simp only [ne_eq, hj0]
    rcases ha with ha | rfl | rfl <;> rcases hb with hb | rfl | rfl <;>
      first | exact absurd ‹_› ha' | exact absurd ‹_› hb' | exact absurd rfl hne |
        (rw [h1, h2]; omega)
  · have hx0 : x ≠ r 0 := fun h ↦ hxR (h ▸ reading_mem hr (by have := hy.three; omega) 0)
    have hmark : ∀ e, AtVertex G e x → e ∉ markMatching G Φ R r := by
      intro e he hin
      obtain ⟨-, i, -, hj⟩ := mem_mark.1 hin
      have hpos : 0 < R.card := by have := hy.three; omega
      rcases joins_at_cases hj he with h | h <;> exact hxR (h ▸ reading_mem hr hpos _)
    refine ⟨fun h ↦ absurd h hx0, fun _ ↦ ?_⟩
    have h1 := h0.one x hxR hx
    rw [hst.sum_deg hG] at h1
    have ho : o ∉ T₀ := fun h ↦ hst.o_not (h0.sub h)
    simp only [Finset.mem_union, hmark a hst.ata, hmark b hst.atb, or_false]
    by_cases ha : a ∈ T₀ <;> by_cases hb : b ∈ T₀ <;> simp_all

omit [Fintype V] [DecidableEq V] in
theorem signOf_cases (σ : V → Bool) (x : V) :
    (σ x = true ∧ signOf σ x = 1) ∨ (σ x = false ∧ signOf σ x = -1) := by
  unfold signOf; cases σ x <;> simp

omit [Fintype V] [DecidableEq V] in
theorem signOf_ne {σ : V → Bool} {x y : V} (h : σ x ≠ σ y) : signOf σ y = -signOf σ x := by
  unfold signOf; revert h; cases σ x <;> cases σ y <;> simp

/-- The values of `F` and `U` at a vertex other than `w`: `a` leaves and `b` enters in `F`. -/
theorem star_values (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    {r : ℕ → V} {σ : V → Bool} {F U : E → ℤ} (hA : IsContactAssignment G w Φ R T₀ r σ F U)
    {x : V} (hx : x ≠ w) :
    ∃ o a b, Star G Φ x o a b ∧ valueAt G F o x = 0 ∧ valueAt G F a x = 1 ∧
      valueAt G F b x = -1 ∧ valueAt G U o x = signOf σ x ∧
      (a ∈ T₀ ∪ markMatching G Φ R r → valueAt G U a x = -signOf σ x) ∧
      (a ∉ T₀ ∪ markMatching G Φ R r → valueAt G U a x = 0) ∧
      (b ∈ T₀ ∪ markMatching G Φ R r → valueAt G U b x = -signOf σ x) ∧
      (b ∉ T₀ ∪ markMatching G Φ R r → valueAt G U b x = 0) := by
  have hz : ∀ e ∈ Φ, e ∉ T₀ ∪ markMatching G Φ R r → valueAt G U e x = 0 := fun e he hT ↦
    valueAt_zero (hA.signsU.1 e (by simp only [Finset.mem_sdiff]; tauto))
  have hU : ∀ o a b, Star G Φ x o a b → valueAt G U o x = signOf σ x ∧
      (a ∈ T₀ ∪ markMatching G Φ R r → valueAt G U a x = -signOf σ x) ∧
      (a ∉ T₀ ∪ markMatching G Φ R r → valueAt G U a x = 0) ∧
      (b ∈ T₀ ∪ markMatching G Φ R r → valueAt G U b x = -signOf σ x) ∧
      (b ∉ T₀ ∪ markMatching G Φ R r → valueAt G U b x = 0) := fun o a b h ↦
    ⟨hA.outer o h.o_not x hx h.ato, fun h' ↦ hA.inner a h' x h.ata, hz a h.a_mem,
      fun h' ↦ hA.inner b h' x h.atb, hz b h.b_mem⟩
  obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two x hx)
  have h0 : valueAt G F o x = 0 := valueAt_zero (hA.signsF.1 o hst.o_not)
  have hd := hst.div hG F
  rw [hA.divF, h0] at hd
  have ha : valueAt G F a x = 1 ∨ valueAt G F a x = -1 := by
    have h1 := abs_valueAt (h := F) hst.ata
    rcases hA.signsF.2 a hst.a_mem with h2 | h2 <;> rw [h2] at h1 <;>
      exact eq_or_eq_neg_of_abs_eq h1
  rcases ha with ha | ha
  · exact ⟨o, a, b, hst, h0, ha, by omega, hU o a b hst⟩
  · exact ⟨o, b, a, hst.symm, h0, by omega, ha, hU o b a hst.symm⟩

end Oc
end FrankNonStrong
end GraphPuzzles
