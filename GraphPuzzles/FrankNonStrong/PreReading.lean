module

public import GraphPuzzles.FrankNonStrong.PreStar
public import Mathlib.Dynamics.PeriodicPts.Defs

@[expose] public section

/-!
# Readings of a circuit

`reading`: existence in both directions from every vertex, injectivity, shifts, reversal and
uniqueness.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {Φ : Finset E} {R : Finset V}

/-! ### Existence -/

theorem mem_of_fadj (hR : R ∈ comps G Φ) {x y : V} (hx : x ∈ R) (h : FAdj G Φ x y) : y ∈ R := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hR
  exact Iso.mem_comp.2 ((Iso.mem_comp.1 hx).tail h)

theorem fconn_of_mem (hR : R ∈ comps G Φ) {x y : V} (hx : x ∈ R) (hy : y ∈ R) :
    FConn G Φ x y := by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hR
  exact (Iso.FConn.symm (Iso.mem_comp.1 hx)).trans (Iso.mem_comp.1 hy)

theorem three_le (hs : G.IsSimple) (hR : R ∈ comps G Φ) (h2 : ∀ v ∈ R, G.degreeIn Φ v = 2) :
    3 ≤ R.card := by
  obtain ⟨m, -, hm⟩ := Finset.mem_image.1 hR
  have hmR : m ∈ R := hm ▸ Iso.mem_comp.2 .refl
  have hd := h2 m hmR
  rw [degreeIn_eq_card hs.loopless, Finset.card_eq_two] at hd
  obtain ⟨e, f, hef, hd⟩ := hd
  have he : e ∈ Φ ∩ star G m := by simp [hd]
  have hf : f ∈ Φ ∩ star G m := by simp [hd]
  rw [Finset.mem_inter, mem_star] at he hf
  obtain ⟨x, hx⟩ := exists_joins he.2
  obtain ⟨y, hy⟩ := exists_joins hf.2
  have hxy : x ≠ y := by
    rintro rfl
    exact hef (edge_unique hs hx hy)
  have hsub : ({m, x, y} : Finset V) ⊆ R := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hmR
    · exact mem_of_fadj hR hmR ⟨e, he.1, hx⟩
    · exact mem_of_fadj hR hmR ⟨f, hf.1, hy⟩
  rw [← Finset.card_eq_three.2 ⟨m, x, y, joins_ne hs.loopless hx, joins_ne hs.loopless hy, hxy, rfl⟩]
  exact Finset.card_le_card hsub

/-- A permutation that moves along `Φ` and is transitive on `R` gives a reading. -/
theorem reading_of_perm (τ : V → V) (hτ : Function.Injective τ) {m : V}
    (hstep : ∀ y ∈ R, τ y ∈ R ∧ ∃ e ∈ Φ, G.Joins e y (τ y)) (hm : m ∈ R)
    (htr : ∀ y ∈ R, ∃ i : ℕ, τ^[i] m = y) : IsReading G Φ R fun i ↦ τ^[i] m := by
  have hmem : ∀ i, τ^[i] m ∈ R := by
    intro i
    induction i with
    | zero => exact hm
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep _ ih).1
  have hpos : 0 < Function.minimalPeriod τ m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hτ.mem_periodicPts m)
  have himg : (Finset.range (Function.minimalPeriod τ m)).image (fun i ↦ τ^[i] m) = R := by
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact hmem i
    · intro hy
      obtain ⟨i, hi⟩ := htr y hy
      exact ⟨i % Function.minimalPeriod τ m, Finset.mem_range.2 (Nat.mod_lt _ hpos),
        (Function.iterate_mod_minimalPeriod_eq).trans hi⟩
  have hcard : R.card = Function.minimalPeriod τ m := by
    rw [← himg, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    rw [Finset.coe_range] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  refine ⟨hcard ▸ himg, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hcard]
    exact Function.iterate_add_minimalPeriod_eq
  · rw [Function.iterate_succ_apply']
    exact (hstep _ (hmem i)).2

theorem exists_reading (hs : G.IsSimple) (hR : R ∈ comps G Φ)
    (h2 : ∀ v ∈ R, G.degreeIn Φ v = 2) {m x : V} (hm : m ∈ R) {e : E} (he : e ∈ Φ)
    (hx : G.Joins e m x) : ∃ r, IsReading G Φ R r ∧ r 0 = m ∧ r 1 = x := by
  have hl := hs.loopless
  -- the part of `Φ` on `R`
  let F : Finset E := Φ.filter (Inside G R)
  have hin : ∀ e ∈ Φ, ∀ y ∈ R, AtVertex G e y → e ∈ F := by
    intro e he y hy hey
    obtain ⟨z, hz⟩ := exists_joins hey
    have hzR := mem_of_fadj hR hy ⟨e, he, hz⟩
    refine Finset.mem_filter.2 ⟨he, ?_⟩
    rcases hz with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨h0 ▸ hy, h1 ▸ hzR⟩
    · exact ⟨h0 ▸ hzR, h1 ▸ hy⟩
  have hdR : ∀ y ∈ R, G.degreeIn F y = 2 := by
    intro y hy
    rw [← h2 y hy, degreeIn_eq_card hl, degreeIn_eq_card hl]
    congr 1
    ext f
    simp only [Finset.mem_inter, mem_star]
    exact ⟨fun h ↦ ⟨(Finset.mem_filter.1 h.1).1, h.2⟩, fun h ↦ ⟨hin f h.1 y hy h.2, h.2⟩⟩
  have hdF : ∀ y, G.degreeIn F y = 0 ∨ G.degreeIn F y = 2 := by
    intro y
    by_cases hy : y ∈ R
    · exact .inr (hdR y hy)
    · left
      by_contra h
      obtain ⟨f, hf, i, hi⟩ := (Iso.degreeIn_pos G).1 (Nat.pos_of_ne_zero h)
      have := (Finset.mem_filter.1 hf).2
      rcases atVertex_iff.1 ⟨i, hi⟩ with h' | h'
      · exact hy (h' ▸ this.1)
      · exact hy (h' ▸ this.2)
  obtain ⟨t, h, s, D⟩ := Frame.exists_dir F hdF
  have hconn : ∀ y ∈ R, FConn G F m y := by
    intro y hy
    have hc := fconn_of_mem hR hm hy
    clear hy
    induction hc with
    | refl => exact .refl
    | @tail y z hy h ih =>
      obtain ⟨f, hf, hj⟩ := h
      have hyR : y ∈ R := by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hR
        exact Iso.mem_comp.2 ((Iso.mem_comp.1 hm).trans hy)
      exact ih.tail ⟨f, hin f hf y hyR (atVertex_of_joins hj), hj⟩
  have hsucc : ∀ y ∈ R, ∃ f ∈ Φ, G.Joins f y (s y) := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := D.tex y (hdR y hy)
    rw [D.succ f hf]
    exact ⟨f, (Finset.mem_filter.1 hf).1, D.ends f⟩
  have hsR : ∀ y ∈ R, s y ∈ R := fun y hy ↦ by
    obtain ⟨f, hf, hj⟩ := hsucc y hy
    exact mem_of_fadj hR hy ⟨f, hf, hj⟩
  have hsR' : ∀ y ∈ R, s.symm y ∈ R := by
    intro y hy
    have h1 := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 hsR) (Finset.card_image_of_injective R s.injective).ge
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (h1.symm ▸ hy)
    rwa [s.symm_apply_apply]
  rcases D.fadj ⟨e, hin e he m hm (atVertex_of_joins hx), hx⟩ with h1 | h1
  · refine ⟨_, reading_of_perm s s.injective (fun y hy ↦ ⟨hsR y hy, hsucc y hy⟩) hm
      (fun y hy ↦ ?_), rfl, h1.symm⟩
    obtain ⟨i, -, hi⟩ := (D.sameCycle (hconn y hy)).exists_pow_eq'
    exact ⟨i, by rw [Equiv.Perm.iterate_eq_pow, hi]⟩
  · refine ⟨_, reading_of_perm s.symm s.symm.injective (fun y hy ↦ ⟨hsR' y hy, ?_⟩) hm
      (fun y hy ↦ ?_), rfl, ?_⟩
    · obtain ⟨f, hf, hj⟩ := hsucc _ (hsR' y hy)
      rw [s.apply_symm_apply] at hj
      exact ⟨f, hf, joins_symm hj⟩
    · obtain ⟨i, -, hi⟩ :=
        (Equiv.Perm.sameCycle_inv.2 (D.sameCycle (hconn y hy))).exists_pow_eq'
      exact ⟨i, by rw [← hi, ← Equiv.Perm.iterate_eq_pow]; rfl⟩
    · change s.symm m = x
      rw [h1, s.symm_apply_apply]

/-! ### Properties of a reading -/

section Props

variable {r : ℕ → V}

theorem r_mod (hr : IsReading G Φ R r) (i : ℕ) : r (i % R.card) = r i := by
  have h : ∀ k j, r (j + R.card * k) = r j := by
    intro k
    induction k with
    | zero => intro j; rfl
    | succ k ih =>
      intro j
      rw [Nat.mul_succ, ← Nat.add_assoc, hr.period, ih]
  conv_rhs => rw [← Nat.mod_add_div i R.card]
  exact (h _ _).symm

theorem r_mem (h3 : 3 ≤ R.card) (hr : IsReading G Φ R r) (i : ℕ) : r i ∈ R := by
  have h := Finset.mem_image_of_mem r (Finset.mem_range.2 (Nat.mod_lt i (by omega : 0 < R.card)))
  rwa [hr.image, r_mod hr] at h

theorem r_eq_iff (h3 : 3 ≤ R.card) (hr : IsReading G Φ R r) (i j : ℕ) :
    r i = r j ↔ i % R.card = j % R.card := by
  constructor
  · intro h
    have hinj : Set.InjOn r (Finset.range R.card : Set ℕ) :=
      Finset.card_image_iff.1 (by rw [hr.image, Finset.card_range])
    rw [← r_mod hr i, ← r_mod hr j] at h
    exact hinj (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by omega))))
      (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))) h
  · intro h
    rw [← r_mod hr i, ← r_mod hr j, h]

/-- A numbering of `R` with period `R.card` that moves along `Φ` and is injective is a reading. -/
theorem reading_of_injOn {r : ℕ → V} (hmem : ∀ i, r i ∈ R)
    (hinj : ∀ i < R.card, ∀ j < R.card, r i = r j → i = j) (hper : ∀ i, r (i + R.card) = r i)
    (hstep : ∀ i, ∃ e ∈ Φ, G.Joins e (r i) (r (i + 1))) : IsReading G Φ R r := by
  refine ⟨Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ ↦ hmem i) ?_, hper,
    hstep⟩
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact hinj i (Finset.mem_range.1 (Finset.mem_coe.1 hi)) j
    (Finset.mem_range.1 (Finset.mem_coe.1 hj)) h

theorem reading_shift (h3 : 3 ≤ R.card) (hr : IsReading G Φ R r) (s : ℕ) :
    IsReading G Φ R fun i ↦ r (i + s) := by
  refine reading_of_injOn (fun i ↦ r_mem h3 hr _) (fun i hi j hj h ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_
  · have h' : i ≡ j [MOD R.card] := Nat.ModEq.add_right_cancel' s ((r_eq_iff h3 hr _ _).1 h)
    exact Nat.ModEq.eq_of_lt_of_lt h' hi hj
  · rw [Nat.add_right_comm, hr.period]
  · rw [Nat.add_right_comm]
    exact hr.step _

theorem reading_reverse (h3 : 3 ≤ R.card) (hr : IsReading G Φ R r) :
    IsReading G Φ R fun i ↦ r (R.card - i % R.card) := by
  have hn : 0 < R.card := by omega
  refine reading_of_injOn (fun i ↦ r_mem h3 hr _) (fun i hi j hj h ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_
  · have h' := (r_eq_iff h3 hr _ _).1 h
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h'
      omega
    · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h'
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      omega
  · rw [Nat.add_mod_right]
  · have hlt := Nat.mod_lt i hn
    by_cases h : i % R.card + 1 = R.card
    · have h1 : (i + 1) % R.card = 0 := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < R.card),
        h, Nat.mod_self]
      obtain ⟨e, he, hj⟩ := hr.step 0
      refine ⟨e, he, ?_⟩
      have h2 : r R.card = r 0 := by rw [← hr.period 0, Nat.zero_add]
      rw [h1, Nat.sub_zero, h2, show R.card - i % R.card = 0 + 1 by omega]
      exact joins_symm hj
    · have h1 : (i + 1) % R.card = i % R.card + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < R.card), Nat.mod_eq_of_lt (by omega)]
      obtain ⟨e, he, hj⟩ := hr.step (R.card - (i % R.card + 1))
      refine ⟨e, he, ?_⟩
      rw [h1, show R.card - i % R.card = R.card - (i % R.card + 1) + 1 by omega]
      exact joins_symm hj

/-- The two neighbours on the circuit. -/
theorem reading_nbr (hs : G.IsSimple) (h2 : ∀ v ∈ R, G.degreeIn Φ v = 2) (h3 : 3 ≤ R.card)
    (hr : IsReading G Φ R r) (i : ℕ) {e : E} (he : e ∈ Φ) {x : V} (hx : G.Joins e (r i) x) :
    x = r (i + 1) ∨ x = r (i + (R.card - 1)) := by
  obtain ⟨f, hf, hfj⟩ := hr.step i
  obtain ⟨g, hg, hgj⟩ := hr.step (i + (R.card - 1))
  rw [show i + (R.card - 1) + 1 = i + R.card by omega, hr.period] at hgj
  have hgj := joins_symm hgj
  have hne : r (i + 1) ≠ r (i + (R.card - 1)) := by
    intro h
    have h' : 1 ≡ R.card - 1 [MOD R.card] :=
      Nat.ModEq.add_left_cancel' i ((r_eq_iff h3 hr _ _).1 h)
    have := Nat.ModEq.eq_of_lt_of_lt h' (by omega) (by omega)
    omega
  have hfg : f ≠ g := by
    rintro rfl
    exact hne (joins_right_unique hfj hgj)
  have hd := h2 _ (r_mem h3 hr i)
  rw [degreeIn_eq_card hs.loopless] at hd
  have hset : ({f, g} : Finset E) = Φ ∩ star G (r i) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [hd, Finset.card_pair hfg])
    rw [Finset.mem_inter, mem_star]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨hf, atVertex_of_joins hfj⟩
    · rw [Finset.mem_singleton.1 hy]
      exact ⟨hg, atVertex_of_joins hgj⟩
  have hmem : e ∈ ({f, g} : Finset E) := by
    rw [hset, Finset.mem_inter, mem_star]
    exact ⟨he, atVertex_of_joins hx⟩
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact .inl (joins_right_unique hx hfj)
  · rw [Finset.mem_singleton.1 hmem] at hx
    exact .inr (joins_right_unique hx hgj)

/-- Two readings with the same first two vertices are equal. -/
theorem reading_unique (hs : G.IsSimple) (h2 : ∀ v ∈ R, G.degreeIn Φ v = 2) (h3 : 3 ≤ R.card)
    (hr : IsReading G Φ R r) {r' : ℕ → V} (hr' : IsReading G Φ R r') (h0 : r' 0 = r 0)
    (h1 : r' 1 = r 1) : r' = r := by
  have key : ∀ i, r' i = r i ∧ r' (i + 1) = r (i + 1) := by
    intro i
    induction i with
    | zero => exact ⟨h0, h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨e, he, hj⟩ := hr'.step (i + 1)
      rw [ih.2] at hj
      refine (reading_nbr hs h2 h3 hr (i + 1) he hj).resolve_right fun h ↦ ?_
      rw [show i + 1 + (R.card - 1) = i + R.card by omega, hr.period, ← ih.1] at h
      have h' : 2 ≡ 0 [MOD R.card] :=
        Nat.ModEq.add_left_cancel' i ((r_eq_iff h3 hr' _ _).1 h)
      have := Nat.ModEq.eq_of_lt_of_lt h' (by omega) (by omega)
      omega
  exact funext fun i ↦ (key i).1

end Props

theorem reading : ReadingStatement.{u, v} := by
  intro V E _ _ _ _ G Φ R hs hR h2
  have h3 := three_le hs hR h2
  refine ⟨h3, fun m hm e he x hx ↦ exists_reading hs hR h2 hm he hx, fun r hr ↦
    ⟨r_eq_iff h3 hr, reading_shift h3 hr, reading_reverse h3 hr, fun r' hr' h0 ↦ ?_,
      fun i e he x hx ↦ reading_nbr hs h2 h3 hr i he hx⟩⟩
  obtain ⟨e, he, hj⟩ := hr'.step 0
  rw [h0] at hj
  rcases reading_nbr hs h2 h3 hr 0 he hj with h | h
  · exact .inl (reading_unique hs h2 h3 hr hr' h0 h)
  · refine .inr (reading_unique hs h2 h3 (reading_reverse h3 hr) hr' ?_ ?_)
    · rw [h0]
      rw [Nat.zero_mod, Nat.sub_zero, ← hr.period 0, Nat.zero_add]
    · rw [Nat.mod_eq_of_lt (by omega : 1 < R.card), ← Nat.zero_add (R.card - 1)]
      exact h

end Pre
end FrankNonStrong
end GraphPuzzles
