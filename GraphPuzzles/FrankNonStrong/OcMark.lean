module

public import GraphPuzzles.FrankNonStrong.OcChord
public import GraphPuzzles.FrankNonStrong.OcInv

@[expose] public section

/-! # Section 4, readings, the map of `T_m`, and the contact test for signs on `R` -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V} {T₀ : Finset E}

/-! ### Shifts and reversals -/

omit [DecidableEq E] in
theorem reading_shift {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r) (s : ℕ) :
    IsReading G Φ R fun j ↦ r (s + j) := by
  have h3 := hy.three
  refine ⟨?_, fun i ↦ by rw [← Nat.add_assoc, hr.period], fun i ↦ hr.step (s + i)⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact reading_mem hr (by omega) _
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 : (s + i) ≡ (s + j) [MOD R.card] := (hy.eq_iff _ _).1 h
    have h2 := Nat.ModEq.add_left_cancel' s h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2

/-- The other reading direction. -/
def rev (n : ℕ) (r : ℕ → V) : ℕ → V := fun i ↦ r (n - i % n)

omit [Fintype V] [DecidableEq V] in
theorem rev_lt {n : ℕ} {r : ℕ → V} {i : ℕ} (hi : i < n) : rev n r i = r (n - i) := by
  unfold rev; rw [Nat.mod_eq_of_lt hi]

theorem reading_rev (hread : ReadingStatement.{u, v}) (hs : G.IsSimple)
    (hc : IsCentralPair G w Φ R) {r : ℕ → V} (hr : IsReading G Φ R r) :
    IsReading G Φ R (rev R.card r) :=
  ((hread V E G Φ R hs (central_mem hc).1 fun v hv ↦ hc.two v (ne_of_mem hc hv)).2.2 r hr).2.2.1

/-! ### The partner of a rank -/

theorem partner_odd {j : ℕ} (h : j % 2 = 1) : rankPartner j = j + 1 := by
  unfold rankPartner; split_ifs <;> omega

theorem partner_even {j : ℕ} (_h0 : j ≠ 0) (h : j % 2 = 0) : rankPartner j = j - 1 := by
  unfold rankPartner; split_ifs <;> omega

theorem partner_lt {n j : ℕ} (hn : n % 2 = 1) (hj : j < n) : rankPartner j < n := by
  unfold rankPartner; split_ifs <;> omega

theorem partner_partner (j : ℕ) : rankPartner (rankPartner j) = j := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rfl
  · rcases Nat.mod_two_eq_zero_or_one j with h1 | h1
    · rw [partner_even (by omega) h1, partner_odd (by omega)]; omega
    · rw [partner_odd h1, partner_even (by omega) (by omega)]; omega

theorem partner_eq (j : ℕ) : rankPartner j = j ↔ j = 0 := by
  unfold rankPartner; split_ifs <;> omega

omit [Fintype V] [DecidableEq V] in
/-- `T_m` does not depend on the reading direction. -/
theorem mark_rev {n : ℕ} {r : ℕ → V} (hy : Cyc n r) {T : V → V} (hT : IsMarkMap n r T) :
    IsMarkMap n (rev n r) T := by
  intro j hj
  have h3 := hy.odd
  have hn0 : r n = r 0 := (hy.eq_iff _ _).2 (by simp)
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · have h1 : rankPartner 0 = 0 := rfl
    rw [h1, rev_lt hj, Nat.sub_zero, hn0, hT 0 hj, h1]
  · rw [rev_lt hj, rev_lt (partner_lt h3 hj), hT _ (by omega)]
    congr 1
    unfold rankPartner
    split_ifs <;> omega

omit [DecidableEq E] in
theorem mark_facts {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r) {T : V → V}
    (hT : IsMarkMap R.card r T) :
    IsInv R T ∧ T (r 0) = r 0 ∧ ∀ x ∈ R, T x = x → x = r 0 := by
  have h3 := hy.three
  refine ⟨fun x hx ↦ ?_, hT 0 (by omega), fun x hx h ↦ ?_⟩ <;>
    obtain ⟨j, hj, rfl⟩ := reading_exists hr hx
  · rw [hT j hj, hT _ (partner_lt hy.odd hj), partner_partner]
    exact ⟨reading_mem hr (by omega) _, rfl⟩
  · rw [hT j hj] at h
    rw [(partner_eq j).1 (hy.inj (partner_lt hy.odd hj) hj h)]

omit [Fintype V] in
/-- The map of `T_m` exists. -/
theorem exists_mark {n : ℕ} {r : ℕ → V} (hy : Cyc n r) : ∃ T : V → V, IsMarkMap n r T := by
  classical
  refine ⟨fun x ↦ if h : ∃ j < n, r j = x then r (rankPartner h.choose) else x, fun j hj ↦ ?_⟩
  have h : ∃ k < n, r k = r j := ⟨j, hj, rfl⟩
  have h1 := h.choose_spec
  have h2 : h.choose = j := hy.inj h1.1 hj h1.2
  simp only [h, ↓reduceDIte, h2]

/-! ### The virtual edge -/

omit [Fintype V] in
/-- `D_J` is an involution on `R`, and its fixed points are the anchors that are not ends of the
virtual edge. -/
theorem gapMap_inv {D : V → V} {A : V → Prop} {α β : V} (hα : α ∈ R) (hβ : β ∈ R) (hαβ : α ≠ β)
    (hA : A α) (hB : A β) (hD : ∀ x ∈ R, D x ∈ R ∧ D (D x) = x ∧ (D x = x ↔ A x)) :
    IsInv R (gapMap D α β) ∧ ∀ x ∈ R, (gapMap D α β x = x ↔ A x ∧ x ≠ α ∧ x ≠ β) := by
  have h1 : gapMap D α β α = β := by simp [gapMap]
  have h2 : gapMap D α β β = α := by simp [gapMap, hαβ.symm]
  have h3 : ∀ x, x ≠ α → x ≠ β → gapMap D α β x = D x := fun x h h' ↦ by simp [gapMap, h, h']
  have hne : ∀ x ∈ R, x ≠ α → x ≠ β → D x ≠ α ∧ D x ≠ β := by
    intro x hx h h'
    obtain ⟨-, h4, -⟩ := hD x hx
    refine ⟨fun h5 ↦ h ?_, fun h5 ↦ h' ?_⟩
    · rw [← h4, h5, (hD α hα).2.2.2 hA]
    · rw [← h4, h5, (hD β hβ).2.2.2 hB]
  constructor
  · intro x hx
    by_cases h : x = α
    · subst h; rw [h1, h2]; exact ⟨hβ, rfl⟩
    · by_cases h' : x = β
      · subst h'; rw [h2, h1]; exact ⟨hα, rfl⟩
      · obtain ⟨h4, h5⟩ := hne x hx h h'
        rw [h3 x h h', h3 _ h4 h5]
        exact ⟨(hD x hx).1, (hD x hx).2.1⟩
  · intro x hx
    by_cases h : x = α
    · subst h; simp [h1, hαβ.symm]
    · by_cases h' : x = β
      · subst h'; simp [h2, hαβ]
      · rw [h3 x h h', (hD x hx).2.2]
        simp [h, h']

omit [Fintype V] in
theorem gapMap_comm (D : V → V) {α β : V} (h : α ≠ β) : gapMap D α β = gapMap D β α := by
  funext x
  unfold gapMap
  split_ifs with h1 h2 <;> first | rfl | (subst h1; exact absurd h2 h)

omit [Fintype V] in
theorem gapMap_other (D : V → V) {α β x : V} (h : x ≠ α) (h' : x ≠ β) : gapMap D α β x = D x := by
  simp [gapMap, h, h']

/-! ### The contact test with signs on `R` -/

/-- The contact test for signs that are given on `R` and alternate along `D_0` and `T_m`. -/
theorem contact_R (hcon : ContactStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (hc : IsCentralPair G w Φ R) (h0 : IsEvenMatching G w Φ R T₀) {D : V → V}
    (hD : IsChordMap G w Φ R T₀ D) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    {T : V → V} (hT : IsMarkMap R.card r T) {τ : V → Bool}
    (hτD : ∀ x ∈ R, D x ≠ x → τ (D x) = !τ x) (hτT : ∀ x ∈ R, T x ≠ x → τ (T x) = !τ x)
    (hm : τ (r 0) = true) (hneg : τ (r (R.card - 1)) = false) {i₁ i₂ : ℕ} {a₃ : V}
    (hi₁ : i₁ < R.card) (hi₁' : i₁ % 2 = 1) (ha₁ : IsAnchor G w (r i₁)) (hp₁ : τ (r i₁) = true)
    (hi₂ : i₂ < R.card) (hi₂' : i₂ % 2 = 0) (ha₂ : IsAnchor G w (r i₂)) (hp₂ : τ (r i₂) = true)
    (ha₃ : IsAnchor G w a₃) (hp₃ : τ a₃ = false) : HasPair G := by
  have h3 := hy.three
  obtain ⟨σ, hσR, hσ⟩ := exists_extend hG hc h0 hD τ hτD
  have hmem := reading_mem hr (by omega)
  have ha₃R : a₃ ∈ R := by obtain ⟨e, he⟩ := ha₃; exact hc.anchors e _ he
  have hne : ∀ e x y, G.Joins e x y → σ y = !σ x → σ (G.endAt e 0) ≠ σ (G.endAt e 1) := by
    intro e x y hj h
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, h] <;> cases σ x <;> simp
  refine hcon V E G hG h5 w Φ R T₀ r σ i₁ i₂ a₃ ⟨hc, h0, hr, ?_, ?_, hi₁, Nat.odd_iff.2 hi₁', ha₁, ?_,
    hi₂, Nat.even_iff.2 hi₂', ha₂, ?_, ha₃, ?_⟩ ?_
  · intro e he
    rcases Finset.mem_union.1 he with h | h
    · exact hne e _ _ (.inl ⟨rfl, rfl⟩) (hσ e h _ _ (.inl ⟨rfl, rfl⟩))
    · obtain ⟨-, i, hi, hj⟩ := mem_mark.1 h
      refine hne e _ _ hj ?_
      have h1 : T (r (2 * i + 1)) = r (2 * i + 2) := by
        rw [hT _ (by omega)]
        congr 1
        unfold rankPartner
        split_ifs <;> omega
      rw [hσR _ (hmem _), hσR _ (hmem _), ← h1]
      refine hτT _ (hmem _) fun h2 ↦ ?_
      have := (mark_facts hr hy hT).2.2 _ (hmem _) h2
      have := hy.inj (by omega) (by omega) this
      omega
  · rw [hσR _ (hmem _), hm]
  · rw [hσR _ (hmem _), hp₁]
  · rw [hσR _ (hmem _), hp₂]
  · rw [hσR _ ha₃R, hp₃]
  · rw [hσR _ (hmem _), hneg]

/-! ### The three anchors -/

theorem exists_anchors (hG : IsSnark G) (w : V) : ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ∀ a, IsAnchor G w a ↔ a = x ∨ a = y ∨ a = z := by
  have hs := hG.simple
  have h3 := card_inc hs w
  rw [hG.cubic, Finset.card_eq_three] at h3
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := h3
  have hat : ∀ e, AtVertex G e w ↔ e = a ∨ e = b ∨ e = c := fun e ↦ by
    rw [← mem_inc, h]; simp
  obtain ⟨x, hx⟩ := exists_joins ((hat a).2 (.inl rfl))
  obtain ⟨y, hy⟩ := exists_joins ((hat b).2 (.inr (.inl rfl)))
  obtain ⟨z, hz⟩ := exists_joins ((hat c).2 (.inr (.inr rfl)))
  refine ⟨x, y, z, ?_, ?_, ?_, fun t ↦ ⟨fun ⟨e, he⟩ ↦ ?_, ?_⟩⟩
  · rintro rfl; exact hab (joins_edge_eq hs hx hy)
  · rintro rfl; exact hac (joins_edge_eq hs hx hz)
  · rintro rfl; exact hbc (joins_edge_eq hs hy hz)
  · rcases (hat e).1 (joins_at he).1 with rfl | rfl | rfl
    · exact .inl (joins_other he hx)
    · exact .inr (.inl (joins_other he hy))
    · exact .inr (.inr (joins_other he hz))
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, hx⟩
    · exact ⟨b, hy⟩
    · exact ⟨c, hz⟩

/-- The ranks of the anchors in a reading that begins at an anchor. -/
theorem exists_ranks (hG : IsSnark G) (hc : IsCentralPair G w Φ R) {r : ℕ → V}
    (hr : IsReading G Φ R r) (hy : Cyc R.card r) (ha : IsAnchor G w (r 0)) :
    ∃ β γ, AnchorRanks G w R.card r β γ := by
  have h3 := hy.three
  obtain ⟨x, y, z, hxy, hxz, hyz, hall⟩ := exists_anchors hG w
  -- name the two anchors other than `r 0`
  obtain ⟨y', z', h1, h2, h12, hall'⟩ : ∃ y' z', y' ≠ r 0 ∧ z' ≠ r 0 ∧ y' ≠ z' ∧
      ∀ a, IsAnchor G w a ↔ a = r 0 ∨ a = y' ∨ a = z' := by
    rcases (hall _).1 ha with h | h | h
    · exact ⟨y, z, h ▸ hxy.symm, h ▸ hxz.symm, hyz, fun a ↦ by rw [hall, h]⟩
    · exact ⟨x, z, h ▸ hxy, h ▸ hyz.symm, hxz, fun a ↦ by rw [hall, h]; tauto⟩
    · exact ⟨x, y, h ▸ hxz, h ▸ hyz, hxy, fun a ↦ by rw [hall, h]; tauto⟩
  have hR : ∀ a, IsAnchor G w a → a ∈ R := fun a ⟨e, he⟩ ↦ hc.anchors e a he
  obtain ⟨i, hi, rfl⟩ := reading_exists hr (hR y' ((hall' _).2 (.inr (.inl rfl))))
  obtain ⟨j, hj, rfl⟩ := reading_exists hr (hR z' ((hall' _).2 (.inr (.inr rfl))))
  have hi0 : i ≠ 0 := by rintro rfl; exact h1 rfl
  have hj0 : j ≠ 0 := by rintro rfl; exact h2 rfl
  have hij : i ≠ j := by rintro rfl; exact h12 rfl
  have hall'' : ∀ k < R.card, IsAnchor G w (r k) ↔ k = 0 ∨ k = i ∨ k = j := fun k hk ↦ by
    rw [hall']
    constructor
    · rintro (h | h | h)
      · exact .inl (hy.inj hk (by omega) h)
      · exact .inr (.inl (hy.inj hk hi h))
      · exact .inr (.inr (hy.inj hk hj h))
    · rintro (rfl | rfl | rfl) <;> simp
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, by omega, h, hj, hall''⟩
  · exact ⟨j, i, by omega, h, hi, fun k hk ↦ by rw [hall'' k hk]; tauto⟩

end Oc
end FrankNonStrong
end GraphPuzzles
