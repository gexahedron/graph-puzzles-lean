module

public import GraphPuzzles.FrankNonStrong.CutsEnv

@[expose] public section

/-!
# Lane `cuts`: the counting behind Lemmas 5.20 and 5.21
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {g k : ℕ}

omit [DecidableEq E] in
/-- If every vertex of `X` has at most one edge to `Y` and there are `|X|` edges, every vertex has
one. -/
theorem all_pos {X Y : Finset V} (h : ∀ x ∈ X, ee G {x} Y ≤ 1) (hc : X.card ≤ ee G X Y) :
    ∀ x ∈ X, 0 < ee G {x} Y := by
  intro x hx
  by_contra h0
  have h1 := Finset.sum_sdiff (f := fun y ↦ ee G {y} Y) (Finset.singleton_subset_iff.mpr hx)
  have h2 : ∑ y ∈ X \ {x}, ee G {y} Y ≤ ∑ y ∈ X \ {x}, 1 :=
    Finset.sum_le_sum fun y hy ↦ h y (Finset.mem_sdiff.mp hy).1
  have h3 := Finset.card_pos.mpr ⟨x, hx⟩
  have h4 := ec_sum_left (G := G) (F := Finset.univ) X Y
  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx),
    Finset.card_singleton] at h2
  simp only [Finset.sum_singleton, smul_eq_mul] at h1 h2
  unfold ee at *
  omega

omit [DecidableEq E] in
theorem ec_triple (T : Finset V) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ee G T {a, b, c} = ee G T {a} + ee G T {b} + ee G T {c} := by
  rw [ee, ec_sum, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  unfold ee
  omega

omit [DecidableEq E] in
theorem exists_nbr {x : V} {X : Finset V} (h : 0 < ee G {x} X) : ∃ y ∈ X, 0 < ee G {x} {y} := by
  rw [ee, ec_sum, Finset.sum_pos_iff] at h
  exact h

/-- The ports of `A` and of its complement are distinct, and the ports of `A` are pairwise
non-adjacent. -/
structure Sparse (G : LoopMultigraph V E) (A : Finset V) : Prop where
  inner : ∀ x ∈ A, ee G {x} Aᶜ ≤ 1
  outer : ∀ x, x ∉ A → ee G {x} A ≤ 1
  indep : ∀ x ∈ A, ∀ y ∈ A, 0 < ee G {x} Aᶜ → 0 < ee G {y} Aᶜ → ee G {x} {y} = 0

omit [DecidableEq E] in
/-- A part of `A` that consists of ports. -/
theorem Sparse.full (h : Env G g k) {A X : Finset V} (hA : Sparse G A) (hX : X ⊆ A)
    (hc : X.card ≤ ee G X Aᶜ) :
    ee G X X = 0 ∧ cutCard G X = 3 * X.card ∧ ee G X Aᶜ = X.card := by
  have h1 : ∀ x ∈ X, ee G {x} Aᶜ ≤ 1 := fun x hx ↦ hA.inner x (hX hx)
  have h2 := ec_le_mul h1
  have h3 := all_pos h1 hc
  have h4 : ee G X X = 0 := by
    rw [ee, ec_sum_left, Finset.sum_eq_zero_iff]
    intro x hx
    rw [ec_sum, Finset.sum_eq_zero_iff]
    exact fun y hy ↦ hA.indep x (hX hx) y (hX hy) (h3 x hx) (h3 y hy)
  have h5 := h.three X
  unfold ee at *
  omega

omit [DecidableEq E] in
theorem subset_compl_of_disjoint {A B : Finset V} (h : Disjoint A B) : A ⊆ Bᶜ :=
  fun _ hz ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp h hz)

omit [DecidableEq E] in
/-- A vertex of `B` with a neighbour in `A` is a port of `B`: its other neighbours are in `B` and
are not ports. -/
theorem Sparse.port_nbr {A B : Finset V} (hB : Sparse G B) (hd : Disjoint A B) {x y : V}
    (hx : x ∈ B) (hy : y ∉ A) (hxA : 0 < ee G {x} A) (hxy : 0 < ee G {x} {y}) :
    y ∈ B ∧ ee G {y} Bᶜ = 0 := by
  have hAB := subset_compl_of_disjoint hd
  have h1 := ec_mono (G := G) (F := Finset.univ) {x} hAB
  have hyB : y ∈ B := by
    by_contra hyB
    have h3 := ec_mono (G := G) (F := Finset.univ) {x} (Y := Bᶜ) (Z := A ∪ {y})
      (Finset.union_subset hAB (by simpa using hyB))
    rw [ec_union _ (Finset.disjoint_singleton_right.mpr hy)] at h3
    have := hB.inner x hx
    unfold ee at *
    omega
  refine ⟨hyB, ?_⟩
  by_contra h2
  have := hB.indep x hx y hyB (by unfold ee at *; omega) (by omega)
  omega

/-- A minimal shore of a cyclic 5-edge cut. -/
structure MinFive (G : LoopMultigraph V E) (A : Finset V) : Prop extends Sparse G A where
  five : cutCard G A = 5
  cyc : HasCycle G A
  cycCompl : HasCycle G Aᶜ
  min : ∀ X ⊆ A, IsShore G X 5 → X = A

omit [DecidableEq E] in
/-- A proper part of `A`. -/
theorem MinFive.part (h : Env G 6 5) {A X : Finset V} (hA : MinFive G A) (hX : X ⊂ A)
    (hn : X.Nonempty) : 6 ≤ cutCard G X ∨ (¬ HasCycle G X ∧ X.card + 2 ≤ cutCard G X) := by
  have hc : HasCycle G Xᶜ :=
    Shore.HasCycle.mono hA.cycCompl (Finset.compl_subset_compl.mpr hX.1)
  rcases h.dich hn hc with ⟨h1, -, h2⟩ | h1
  · left
    by_contra h3
    exact hX.ne (hA.min X hX.1 ⟨⟨h1, hc⟩, by omega⟩)
  · exact .inr h1

omit [DecidableEq E] in
/-- The claim `λ ≥ c + 1` in the proof of Lemma 5.21. -/
theorem MinFive.claim (h : Env G 6 5) {A X : Finset V} (hA : MinFive G A) (hX : X ⊂ A)
    (hn : X.Nonempty) (hc : ee G X Aᶜ ≤ 2) : 2 * ee G X Aᶜ + 1 ≤ cutCard G X := by
  have h1 := hA.part h hX hn
  have h2 := Finset.card_pos.mpr hn
  by_cases h3 : X.card ≤ ee G X Aᶜ
  · have := hA.toSparse.full h hX.1 h3
    omega
  · omega

omit [Fintype V] in
theorem parts_nonempty {A C : Finset V} (h : Splits C A) :
    (A ∩ C).Nonempty ∧ A ∩ C ⊂ A := by
  refine ⟨h.1, Finset.inter_subset_left, fun h1 ↦ ?_⟩
  obtain ⟨x, hx⟩ := h.2
  have := h1 (Finset.mem_sdiff.mp hx).1
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp this).2

theorem splits_compl {A C : Finset V} (h : Splits C A) : Splits Cᶜ A := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  exact ⟨⟨y, by simpa using hy⟩, x, by simpa using hx⟩

omit [DecidableEq E] in
theorem shore_compl {C : Finset V} {n : ℕ} (h : IsShore G C n) : IsShore G Cᶜ n :=
  ⟨⟨h.1.2, by rw [compl_compl]; exact h.1.1⟩, by rw [Shore.cutCard_compl]; exact h.2⟩

omit [DecidableEq E] in
/-- One of the two shores contains at most two ports of `A`. -/
theorem MinFive.few {A : Finset V} (hA : MinFive G A) (C : Finset V) :
    ee G (A ∩ C) Aᶜ ≤ 2 ∨ ee G (A ∩ Cᶜ) Aᶜ ≤ 2 := by
  obtain ⟨⟨h1, -⟩, -, ⟨h2, h3, -⟩, -⟩ := quad G (A := A) (C := C) rfl rfl rfl rfl
  have : A ∩ Cᶜ = A \ C := by ext x; simp
  rw [this]
  have := hA.five
  omega

omit [DecidableEq E] in
/-- Lemma 5.21(i) for the shore with at most two ports of `A`. -/
theorem MinFive.no_split_aux (h : Env G 6 5) {A : Finset V} (hA : MinFive G A) {C : Finset V}
    (hC : IsShore G C 5) (hs : Splits C A) (hc : ee G (A ∩ C) Aᶜ ≤ 2) : False := by
  obtain ⟨hn, hss⟩ := parts_nonempty hs
  have h1 := hA.claim h hss hn hc
  have h2 := hA.part h hss hn
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, d1, d2, d3, d4⟩ :=
    quad G (A := A) (C := C) rfl rfl rfl rfl
  have hCc := h.girth C hC.1.1
  have hC5 := hC.2
  have hE : ee G (C \ A) A ≤ 1 * (C \ A).card :=
    ec_le_mul fun x hx ↦ hA.outer x (Finset.mem_sdiff.mp hx).2
  by_cases h0 : (C \ A).card = 0
  · have hCA : C ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have := hA.min C hCA hC
    obtain ⟨x, hx⟩ := hs.2
    rw [this] at hx
    simp at hx
  · have hR := h.dich (S := C \ A) (Finset.card_pos.mp (by omega))
      (Shore.HasCycle.mono hA.cyc fun x hx ↦ by simp [hx])
    omega

omit [DecidableEq E] in
/-- Lemma 5.21(i). -/
theorem MinFive.no_split (h : Env G 6 5) {A : Finset V} (hA : MinFive G A) {C : Finset V}
    (hC : IsShore G C 5) : ¬ Splits C A := fun hs ↦ by
  rcases hA.few C with h1 | h1
  · exact hA.no_split_aux h hC hs h1
  · exact hA.no_split_aux h (shore_compl hC) (splits_compl hs) h1

omit [DecidableEq E] in
/-- Three vertices with two edges between them form a path. -/
theorem path_three (hs : G.IsSimple) {X : Finset V} (h3 : X.card = 3) (h4 : ee G X X = 4) :
    ∃ x y z, X = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ee G {x} {y} = 1 ∧ ee G {y} {z} = 1 ∧
      ee G {x} {z} = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  rw [ec_triple _ hab hac hbc, ee, ee, ee, ec_comm _ {a}, ec_comm _ {b}, ec_comm _ {c}] at h4
  have k1 := ec_triple (G := G) {a} hab hac hbc
  have k2 := ec_triple (G := G) {b} hab hac hbc
  have k3 := ec_triple (G := G) {c} hab hac hbc
  have s1 := ec_self (F := Finset.univ) hs a
  have s2 := ec_self (F := Finset.univ) hs b
  have s3 := ec_self (F := Finset.univ) hs c
  have o1 := ec_le_one (F := Finset.univ) hs a b
  have o2 := ec_le_one (F := Finset.univ) hs a c
  have o3 := ec_le_one (F := Finset.univ) hs b c
  have c1 := ec_comm (G := G) (F := Finset.univ) {b} {a}
  have c2 := ec_comm (G := G) (F := Finset.univ) {c} {a}
  have c3 := ec_comm (G := G) (F := Finset.univ) {c} {b}
  unfold ee at *
  by_cases h6 : ec G Finset.univ {a} {b} = 0
  · exact ⟨a, c, b, by rw [Finset.pair_comm], hac, hab, hbc.symm, by omega, by omega, by omega⟩
  · by_cases h7 : ec G Finset.univ {a} {c} = 0
    · exact ⟨a, b, c, rfl, hab, hac, hbc, by omega, by omega, by omega⟩
    · exact ⟨b, a, c, by rw [Finset.insert_comm], hab.symm, hbc, hac, by omega, by omega,
        by omega⟩

omit [DecidableEq E] in
/-- The sizes in the proof of Lemma 5.21(ii). -/
theorem MinFive.sizes (h : Env G 6 5) {A B : Finset V} (hA : MinFive G A) (hB : MinFive G B)
    (hd : Disjoint A B) {C : Finset V} (hC : IsShore G C 6) (hs : Splits C A) (hsB : Splits C B)
    (hc : ee G (A ∩ C) Aᶜ ≤ 2) :
    (C \ A).card = 3 ∧ (A ∩ C).card = 3 ∧ cutCard G (C \ A) = 5 := by
  obtain ⟨hn, hss⟩ := parts_nonempty hs
  have h1 := hA.claim h hss hn hc
  have h2 := hA.part h hss hn
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, d1, d2, d3, d4⟩ :=
    quad G (A := A) (C := C) rfl rfl rfl rfl
  have hCc := h.girth C hC.1.1
  have hC6 := hC.2
  have ho : ∀ x ∈ C \ A, ee G {x} A ≤ 1 := fun x hx ↦ hA.outer x (Finset.mem_sdiff.mp hx).2
  have hE := ec_le_mul ho
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hsB
  have hxB := (Finset.mem_inter.mp hx).1
  have hxR : x ∈ C \ A := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_inter.mp hx).2, Finset.disjoint_right.mp hd hxB⟩
  have hcR : HasCycle G (C \ A)ᶜ := Shore.HasCycle.mono hA.cyc fun x hx ↦ by simp [hx]
  have hp := h.parity (C \ A)
  obtain ⟨m, hm⟩ := hp
  rcases h.dich ⟨x, hxR⟩ hcR with ⟨h3, -, h4⟩ | ⟨h3, h4⟩
  · refine absurd ?_ (hB.no_split h (C := C \ A) ⟨⟨h3, hcR⟩, by omega⟩)
    exact ⟨⟨x, Finset.mem_inter.mpr ⟨hxB, hxR⟩⟩, y, by
      have := Finset.mem_sdiff.mp hy
      simp [this.1, this.2]⟩
  · have hpos := Finset.card_pos.mpr ⟨x, hxR⟩
    have key : ¬ ((C \ A).card ≤ ee G (C \ A) A ∧ cutCard G (C \ A) = (C \ A).card + 2 ∧
        2 ≤ (C \ A).card) := by
      rintro ⟨k1, k2, k3⟩
      have k4 := all_pos ho k1
      obtain ⟨z, hz, hxz⟩ := exists_nbr (h.tree h3 k2 k3 hxR)
      have hzA := (Finset.mem_sdiff.mp hz).2
      obtain ⟨-, k6⟩ := hB.port_nbr hd hxB hzA (k4 x hxR) hxz
      have k7 := ec_mono (G := G) (F := Finset.univ) {z} (subset_compl_of_disjoint hd)
      have k8 := k4 z hz
      unfold ee at *
      omega
    unfold ee at *
    omega

omit [DecidableEq E] in
/-- Lemma 5.21(ii) for the shore with at most two ports of `A`. -/
theorem MinFive.split_six (h : Env G 6 5) {A B : Finset V} (hA : MinFive G A) (hB : MinFive G B)
    (hd : Disjoint A B) {C : Finset V} (hC : IsShore G C 6) (hs : Splits C A) (hsB : Splits C B)
    (hc : ee G (A ∩ C) Aᶜ ≤ 2) :
    C.card = 6 ∧ HasCircuitOn G C ∧ (C ∩ A).card = 3 ∧ (C ∩ B).card = 3 ∧
      ∃ x y z, C ∩ B = {x, y, z} ∧ IsNbr G x y ∧ IsNbr G y z ∧ x ∈ portEnds G B ∧
        z ∈ portEnds G B := by
  obtain ⟨s1, s2, s3⟩ := hA.sizes h hB hd hC hs hsB hc
  have h6 : C.card = 6 := by
    obtain ⟨-, -, -, -, d2, -⟩ := quad G (A := A) (C := C) rfl rfl rfl rfl
    omega
  have hex := h.hexagon h6 hC.2
  have h4 : ee G (C \ A) (C \ A) = 4 := by have := h.three (C \ A); omega
  obtain ⟨x, y, z, hR, hxy, hxz, hyz, e1, e2, e3⟩ := path_three h.simple s1 h4
  have hmem : ∀ t, t ∈ C \ A ↔ t = x ∨ t = y ∨ t = z := fun t ↦ by rw [hR]; simp
  have hx := (hmem x).mpr (.inl rfl)
  have hy := (hmem y).mpr (.inr (.inl rfl))
  have hz := (hmem z).mpr (.inr (.inr rfl))
  have hsplit : ∀ t ∈ C \ A, ee G {t} (C \ A) = 1 → 0 < ee G {t} A := by
    intro t ht ht1
    have k1 := hex t (Finset.mem_sdiff.mp ht).1
    have k2 := ec_split (G := G) (F := Finset.univ) {t} C A
    have k3 := ec_mono (G := G) (F := Finset.univ) {t} (Finset.inter_subset_right (s₁ := C)
      (s₂ := A))
    unfold ee at *
    omega
  have sx := ec_self (F := Finset.univ) h.simple x
  have sz := ec_self (F := Finset.univ) h.simple z
  have czx := ec_comm (G := G) (F := Finset.univ) {z} {x}
  have czy := ec_comm (G := G) (F := Finset.univ) {z} {y}
  have cyx := ec_comm (G := G) (F := Finset.univ) {y} {x}
  have hxA : 0 < ee G {x} A := hsplit x hx (by
    rw [hR, ec_triple _ hxy hxz hyz]; unfold ee at *; omega)
  have hzA : 0 < ee G {z} A := hsplit z hz (by
    rw [hR, ec_triple _ hxy hxz hyz]; unfold ee at *; omega)
  have hyA := (Finset.mem_sdiff.mp hy).2
  have far : ∀ t, ee G {y} Bᶜ = 0 → 0 < ee G {y} {t} → t ∈ B := by
    intro t h0 ht
    by_contra htB
    have := ec_mono (G := G) (F := Finset.univ) {y} (Y := Bᶜ) (Z := {t}) (by simpa using htB)
    unfold ee at *
    omega
  have hall : x ∈ B ∧ y ∈ B ∧ z ∈ B := by
    by_cases hxB : x ∈ B
    · obtain ⟨k1, k2⟩ := hB.port_nbr hd hxB hyA hxA (by omega)
      exact ⟨hxB, k1, far z k2 (by omega)⟩
    · by_cases hzB : z ∈ B
      · obtain ⟨k1, k2⟩ := hB.port_nbr hd hzB hyA hzA (by unfold ee at *; omega)
        exact absurd (far x k2 (by unfold ee at *; omega)) hxB
      · exfalso
        obtain ⟨t, ht⟩ := hsB.1
        have htB := (Finset.mem_inter.mp ht).1
        have htR : t ∈ C \ A := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp ht).2, Finset.disjoint_right.mp hd htB⟩
        have hyB : y ∈ B := by
          rcases (hmem t).mp htR with rfl | rfl | rfl
          · exact absurd htB hxB
          · exact htB
          · exact absurd htB hzB
        have k1 := hB.inner y hyB
        have k2 := ec_mono (G := G) (F := Finset.univ) {y} (Y := Bᶜ) (Z := {x} ∪ {z})
          (Finset.union_subset (by simpa using hxB) (by simpa using hzB))
        rw [ec_union _ (by simpa using hxz)] at k2
        unfold ee at *
        omega
  have hCB : C ∩ B = {x, y, z} := by
    rw [← hR]
    ext t
    constructor
    · intro ht
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ht).1,
        Finset.disjoint_right.mp hd (Finset.mem_inter.mp ht).2⟩
    · intro ht
      refine Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ht).1, ?_⟩
      rcases (hmem t).mp ht with rfl | rfl | rfl
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
  have hAB := subset_compl_of_disjoint hd
  refine ⟨h6, h.circuitOn h6 hC.1.1, by rw [Finset.inter_comm]; exact s2,
    by rw [hCB, ← hR]; exact s1, x, y, z, hCB, isNbr_iff.mpr (by unfold ee at *; omega),
    isNbr_iff.mpr (by unfold ee at *; omega), mem_portEnds.mpr ⟨hall.1, ?_⟩,
    mem_portEnds.mpr ⟨hall.2.2, ?_⟩⟩
  · exact lt_of_lt_of_le hxA (ec_mono _ hAB)
  · exact lt_of_lt_of_le hzA (ec_mono _ hAB)

end Cuts
end FrankNonStrong
end GraphPuzzles
