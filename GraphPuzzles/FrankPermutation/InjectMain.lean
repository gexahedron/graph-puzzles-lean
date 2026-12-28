module

public import GraphPuzzles.FrankPermutation.InjectBasic

@[expose] public section

/-!
# Lemma 9.2 of *Graph Puzzles IV.9*, part 2: the injection

Every west pair of positive weight contains a good slot, and good slots are mapped injectively to
east pairs of at least the same weight.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Inject

open StepData

/-! ### The counting argument for abstract finite sets -/

section Abstract

variable {A : Type*} {U L : Finset A} {τ τ' ε ε' : A → A} {w w' e e' lu ll : A → ℕ}
  {GU GL : A → Prop}

/-- `U`, `L` are the upper and the lower slots, `τ`, `ε` the west and the east partners, `w`, `e` the
weights, `lu`, `ll` the lengths of the edges, `GU`, `GL` the good slots. -/
theorem abstract_le (hτ : ∀ s ∈ U, τ s ∈ L ∧ τ' (τ s) = s ∧ w' (τ s) = w s)
    (hτ' : ∀ s ∈ L, τ' s ∈ U ∧ τ (τ' s) = s)
    (hε : ∀ s ∈ U, ε s ∈ L ∧ ε' (ε s) = s ∧ e' (ε s) = e s)
    (hε' : ∀ s ∈ L, ε' s ∈ U ∧ ε (ε' s) = s)
    (hGU : ∀ s ∈ U, GU s → w s ≤ e s ∧ lu s < ll (ε s))
    (hGL : ∀ s ∈ L, GL s → w' s ≤ e' s ∧ ll s < lu (ε' s))
    (hpos : ∀ s ∈ U, 0 < w s → GU s ∨ GL (τ s)) :
    ∑ s ∈ U, w s ≤ ∑ s ∈ U, e s ∧
      ((∃ s ∈ U, 0 < w s ∧ GU s ∧ GL (τ s)) → ∑ s ∈ U, w s < ∑ s ∈ U, e s) := by
  classical
  have h1 : ∑ s ∈ U, ((if GU s then w s else 0) + if GL (τ s) then w s else 0) =
      ∑ s ∈ U, (if GU s then w s else 0) + ∑ s ∈ L, if GL s then w' s else 0 := by
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_nbij' τ τ' (fun s hs ↦ (hτ s hs).1) (fun s hs ↦ (hτ' s hs).1)
      (fun s hs ↦ (hτ s hs).2.1) (fun s hs ↦ (hτ' s hs).2) fun s hs ↦ ?_
    rw [(hτ s hs).2.2]
  have h2 : ∑ s ∈ U, ((if GU s then e s else 0) + if GL (ε s) then e s else 0) =
      ∑ s ∈ U, (if GU s then e s else 0) + ∑ s ∈ L, if GL s then e' s else 0 := by
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_nbij' ε ε' (fun s hs ↦ (hε s hs).1) (fun s hs ↦ (hε' s hs).1)
      (fun s hs ↦ (hε s hs).2.1) (fun s hs ↦ (hε' s hs).2) fun s hs ↦ ?_
    rw [(hε s hs).2.2]
  have h3 : ∑ s ∈ U, (if GU s then w s else 0) ≤ ∑ s ∈ U, (if GU s then e s else 0) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    split_ifs with hg
    · exact (hGU s hs hg).1
    · exact le_rfl
  have h4 : ∑ s ∈ L, (if GL s then w' s else 0) ≤ ∑ s ∈ L, (if GL s then e' s else 0) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    split_ifs with hg
    · exact (hGL s hs hg).1
    · exact le_rfl
  have h5 : ∑ s ∈ U, ((if GU s then e s else 0) + if GL (ε s) then e s else 0) ≤
      ∑ s ∈ U, e s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    by_cases hg : GU s
    · have hn : ¬ GL (ε s) := by
        intro hl
        have h6 := (hGU s hs hg).2
        have h7 := (hGL _ (hε s hs).1 hl).2
        rw [(hε s hs).2.1] at h7
        omega
      simp [hg, hn]
    · split_ifs <;> simp
  have hterm : ∀ s ∈ U, w s ≤ (if GU s then w s else 0) + if GL (τ s) then w s else 0 := by
    intro s hs
    rcases Nat.eq_zero_or_pos (w s) with h0 | h0
    · omega
    · rcases hpos s hs h0 with hg | hg
      · simp [hg]
      · simp [hg]
  constructor
  · have := Finset.sum_le_sum hterm
    omega
  · rintro ⟨s, hs, h0, hg, hg'⟩
    have : ∑ s ∈ U, w s < _ := Finset.sum_lt_sum hterm ⟨s, hs, by simp [hg, hg', h0]⟩
    omega

end Abstract

/-! ### The slots of a frame -/

variable {n : ℕ}

/-- The upper slots of a frame. -/
def slots (D : StepData n) : Finset (Fin n × ℕ) :=
  (Finset.univ ×ˢ Finset.range D.q).filter fun s ↦ s.2 < D.hl s.1

theorem mem_slots {D : StepData n} (h : D.Valid) (s : Fin n × ℕ) :
    s ∈ slots D ↔ s.2 < D.hl s.1 := by
  have := h.hl_le s.1
  simp only [slots, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    true_and]
  omega

theorem sum_slots {D : StepData n} (h : D.Valid) (f : Fin n → ℕ → ℕ) :
    ∑ s ∈ slots D, f s.1 s.2 = ∑ x, ∑ i ∈ Finset.range (D.hl x), f x i := by
  rw [slots, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  have := h.hl_le x
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The other numbering of the slots of an edge. -/
def flip (D : StepData n) (s : Fin n × ℕ) : Fin n × ℕ := (s.1, D.hl s.1 - 1 - s.2)

theorem flip_flip {D : StepData n} {s : Fin n × ℕ} (hs : s.2 < D.hl s.1) :
    flip D (flip D s) = s := by
  refine Prod.ext rfl ?_
  change D.hl s.1 - 1 - (D.hl s.1 - 1 - s.2) = s.2
  omega

theorem flip_lt {D : StepData n} {s : Fin n × ℕ} (hs : s.2 < D.hl s.1) :
    (flip D s).2 < D.hl (flip D s).1 := by
  change D.hl s.1 - 1 - s.2 < D.hl s.1
  omega

/-- The east partner when the slots of both edges are numbered as for west windows. -/
def eastFlip (D : StepData n) (s : Fin n × ℕ) : Fin n × ℕ :=
  flip D.half (D.eastPartner (flip D s).1 (flip D s).2)

/-- The rise of the east window in the same numbering. -/
def riseFlip (D : StepData n) (s : Fin n × ℕ) : ℕ := D.eastRise (flip D s).1 (flip D s).2

theorem eastFlip_spec (hw : WindowStatement) {D : StepData n} (h : D.Valid) {s : Fin n × ℕ}
    (hs : s.2 < D.hl s.1) :
    (eastFlip D s).2 < D.half.hl (eastFlip D s).1 ∧ riseFlip D.half (eastFlip D s) = riseFlip D s ∧
      flip D.half.half (D.half.eastPartner (flip D.half (eastFlip D s)).1
        (flip D.half (eastFlip D s)).2) = flip D.half.half (flip D s) := by
  obtain ⟨-, h1, h2, h3⟩ := hw n D h _ _ (flip_lt hs)
  refine ⟨flip_lt h1, ?_, ?_⟩
  · rw [riseFlip, eastFlip, flip_flip h1, h2, riseFlip]
  · rw [eastFlip, flip_flip h1, h3]

theorem sum_flip {D : StepData n} (h : D.Valid) :
    ∑ s ∈ slots D, (D.p - riseFlip D s) = D.deltaE := by
  rw [deltaE]
  refine (sum_slots h fun x i ↦ D.p - D.eastRise x (D.hl x - 1 - i)).trans ?_
  exact Finset.sum_congr rfl fun x _ ↦
    Finset.sum_range_reflect (fun i ↦ D.p - D.eastRise x i) (D.hl x)

theorem half_half (ht : TurnValidStatement) (D : StepData n) : D.half.half = D := (ht n D).1

theorem half_valid (ht : TurnValidStatement) {D : StepData n} (h : D.Valid) : D.half.Valid :=
  (ht n _).2 ((ht n D).2 h)

/-- The partner of a slot of positive weight is good if its edge is longer, or if the slot has the
number `0`. -/
theorem good_partner (hw : WindowStatement) (ht : TurnValidStatement) {D : StepData n}
    (h : D.Valid) {x : Fin n} {i : ℕ} (hi : i < D.hl x) (hr : D.westRise x i < D.p)
    (hc : D.hl x ≤ D.half.hl (D.westPartner x i).1 ∨ i = 0) :
    Good D.half (D.westPartner x i) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hw n D h x i hi
  generalize D.westPartner x i = s at h1 h2 h3 hc ⊢
  obtain ⟨y, j⟩ := s
  dsimp only at h1 h2 h3 hc
  refine good_of (half_valid ht h) h1 (h2.trans_lt hr) ?_
  rw [h3, half_half ht]
  exact hc

/-- **Lemma 9.2** (`bm:lem:injection`). -/
theorem injectionStatement (hw : WindowStatement) (ht : TurnValidStatement) :
    InjectionStatement := by
  intro n D h hu hu'
  have hh := half_valid ht h
  have hhh := half_half ht D
  have key := abstract_le (U := slots D) (L := slots D.half)
    (τ := fun s ↦ D.westPartner s.1 s.2) (τ' := fun s ↦ D.half.westPartner s.1 s.2)
    (ε := eastFlip D) (ε' := eastFlip D.half)
    (w := fun s ↦ D.p - D.westRise s.1 s.2) (w' := fun s ↦ D.p - D.half.westRise s.1 s.2)
    (e := fun s ↦ D.p - riseFlip D s) (e' := fun s ↦ D.p - riseFlip D.half s)
    (lu := fun s ↦ D.hl s.1) (ll := fun s ↦ D.half.hl s.1) (GU := Good D) (GL := Good D.half)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sum_flip h, sum_slots h fun x i ↦ D.p - D.westRise x i] at key
    refine ⟨key.1, fun hpos ↦ key.2 ?_⟩
    obtain ⟨y, t, hy⟩ : ∃ y t, D.westRise y t < D.p := by
      by_contra hc
      push Not at hc
      refine hpos.ne' (Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_)
      exact Nat.sub_eq_zero_of_le (hc x i)
    obtain ⟨x, hx⟩ := exists_good_zero h hy
    have h0 : 0 < D.hl x := h.hl_pos x
    have hr : D.westRise x 0 < D.p := hx.1
    exact ⟨(x, 0), (mem_slots h _).2 h0, Nat.sub_pos_of_lt hr, hx,
      good_partner hw ht h h0 hr (Or.inr rfl)⟩
  · intro s hs
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hw n D h s.1 s.2 ((mem_slots h s).1 hs)
    exact ⟨(mem_slots hh _).2 h1, h3, by simp only [h2]⟩
  · intro s hs
    obtain ⟨⟨h1, -, h3⟩, -⟩ := hw n D.half hh s.1 s.2 ((mem_slots hh s).1 hs)
    rw [hhh] at h1 h3
    exact ⟨(mem_slots h _).2 h1, h3⟩
  · intro s hs
    have hs' := (mem_slots h s).1 hs
    obtain ⟨h1, h2, h3⟩ := eastFlip_spec hw h hs'
    rw [hhh, flip_flip hs'] at h3
    refine ⟨(mem_slots hh _).2 h1, ?_, by simp only [h2]⟩
    rw [eastFlip, hhh]
    exact h3
  · intro s hs
    have hs' := (mem_slots hh s).1 hs
    obtain ⟨h1, -, h3⟩ := eastFlip_spec hw hh hs'
    rw [hhh] at h1 h3
    rw [flip_flip hs'] at h3
    exact ⟨(mem_slots h _).2 h1, h3⟩
  · intro s hs hg
    have h1 := good_east h (hu s.1) (flip_lt ((mem_slots h s).1 hs)) hg
    exact ⟨Nat.sub_le_sub_left h1.1 _, h1.2⟩
  · intro s hs hg
    have h1 := good_east hh (hu' s.1) (flip_lt ((mem_slots hh s).1 hs)) hg
    refine ⟨Nat.sub_le_sub_left h1.1 _, ?_⟩
    have h2 := h1.2
    rw [hhh] at h2
    rw [eastFlip, hhh]
    exact h2
  · intro s hs h0
    have hs' := (mem_slots h s).1 hs
    have hr : D.westRise s.1 s.2 < D.p := Nat.lt_of_sub_pos h0
    rcases le_total (D.half.hl (D.westPartner s.1 s.2).1) (D.hl s.1) with hc | hc
    · exact Or.inl (good_of h hs' hr (Or.inl hc))
    · exact Or.inr (good_partner hw ht h hs' hr (Or.inl hc))

end Inject
end FrankPermutation
end GraphPuzzles
