module

public import GraphPuzzles.FrankNonStrong.CutsFive
public import GraphPuzzles.FrankNonStrong.CutsSix

@[expose] public section

/-!
# Lane `cuts`: Lemma 5.22
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- The neighbours of `x`. -/
def nb (G : LoopMultigraph V E) (x : V) : Finset V :=
  Finset.univ.filter fun y ↦ 0 < ee G {y} {x}

omit [DecidableEq E] in
theorem card_nb_inter {g k : ℕ} (h : Env G g k) (x : V) (P : Finset V) :
    (nb G x).card = 3 ∧ (nb G x ∩ P).card = ee G {x} P := by
  have h1 := (card_nbrs (G := G) (Y := Finset.univ) (Z := {x}) fun y _ ↦
    ec_le_one h.simple y x).1
  have h2 := (card_nbrs (G := G) (Y := P) (Z := {x}) fun y _ ↦ ec_le_one h.simple y x).1
  have h3 : nb G x ∩ P = P.filter fun y ↦ 0 < ee G {y} {x} := by
    ext y; simp [nb, and_comm]
  rw [h3, h2]
  refine ⟨?_, ec_comm _ _⟩
  unfold nb
  rw [h1, ee, ec_comm]
  exact h.deg x

omit [DecidableEq E] in
/-- The vertex `v` in the proof of Lemma 5.22 and the properties of its closed neighbourhood. -/
theorem MinFive.exists_far (h : Env G 6 5) {B : Finset V} (hB : MinFive G B)
    (h25 : 25 ≤ B.card) : ∃ v ∈ B, ∀ x, (x = v ∨ 0 < ee G {v} {x}) → x ∈ B ∧ x ∉ portEnds G B ∧
      ∀ a, 0 < ee G {x} {a} → ee G {a} (portEnds G B) ≤ 1 := by
  obtain ⟨P, hP⟩ : ∃ P, P = portEnds G B := ⟨_, rfl⟩
  rw [← hP]
  have hPm : ∀ x, x ∈ P ↔ x ∈ B ∧ 0 < ee G {x} Bᶜ := fun x ↦ by rw [hP]; exact mem_portEnds
  have hPB : P ⊆ B := fun x hx ↦ ((hPm x).mp hx).1
  have hPf : P = B.filter fun x ↦ 0 < ee G {x} Bᶜ := by ext x; rw [hPm, Finset.mem_filter]
  obtain ⟨p1, p2⟩ := card_nbrs (G := G) (Y := B) (Z := Bᶜ) hB.inner
  rw [← hPf] at p1 p2
  have p0 : ee G B Bᶜ = 5 := (ec_compl B).trans hB.five
  rw [p0] at p1 p2
  have p3 := (hB.toSparse.full h hPB (by omega)).1
  have p4 := h.add_compl P B
  have p5 := ec_sub (G := G) (F := Finset.univ) P hPB
  have hnp : ∀ x ∈ B, x ∉ P → ee G {x} Bᶜ = 0 := fun x hx hxP ↦ by
    by_contra h0
    exact hxP ((hPm x).mpr ⟨hx, Nat.pos_of_ne_zero h0⟩)
  obtain ⟨L, hL⟩ : ∃ L, L = (B \ P).filter fun x ↦ 2 ≤ ee G {x} P := ⟨_, rfl⟩
  have hLB : L ⊆ B \ P := hL ▸ Finset.filter_subset _ _
  have hL2 : ∀ x ∈ L, 2 ≤ ee G {x} P := fun x hx ↦ by
    rw [hL] at hx; exact (Finset.mem_filter.mp hx).2
  have l1 := ec_ge_mul (G := G) (F := Finset.univ) hL2
  have l2 := ec_sub (G := G) (F := Finset.univ) P hLB
  rw [ec_comm P L] at l2
  have cB := Finset.card_sdiff_of_subset hPB
  have cB' := Finset.card_sdiff_of_subset hLB
  have cL := Finset.card_le_card hLB
  -- at most four vertices have two neighbours among the ports
  have hL4 : L.card ≤ 4 := by
    by_contra h5
    have hL5 : L.card = 5 := by unfold ee at *; omega
    obtain ⟨B', hB'⟩ : ∃ B', B' = (B \ P) \ L := ⟨_, rfl⟩
    rw [← hB'] at l2 cB'
    have hs : B' ⊆ B := hB' ▸ Finset.sdiff_subset.trans Finset.sdiff_subset
    have e1 : ee G B' Bᶜ = 0 := by
      rw [ee, ec_sum_left, Finset.sum_eq_zero_iff]
      intro x hx
      refine hnp x (hs hx) fun h1 ↦ ?_
      rw [hB'] at hx
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 h1
    have e2 := h.add_compl B' B
    have e3 := ec_sub (G := G) (F := Finset.univ) B' hPB
    have e4 := ec_sub (G := G) (F := Finset.univ) B' hLB
    rw [← hB'] at e4
    have e5 := h.three B'
    have e6 := h.add_compl L B
    have e7 := ec_sub (G := G) (F := Finset.univ) L hPB
    have e8 := ec_sub (G := G) (F := Finset.univ) L hLB
    rw [← hB'] at e8
    rw [ec_comm B' P, ec_comm B' L] at *
    have e9 : cutCard G B' ≤ 5 := by unfold ee at *; omega
    have c1 := h.cyc (S := B') (by omega) (by omega)
    have c2 := Shore.HasCycle.mono hB.cycCompl (Finset.compl_subset_compl.mpr hs)
    have c3 := h.cut _ c1 c2
    have c4 := hB.min B' hs ⟨⟨c1, c2⟩, by omega⟩
    rw [c4] at cB'
    omega
  obtain ⟨M, hM⟩ : ∃ M, M = (B \ P).filter fun x ↦ 0 < ee G {x} P := ⟨_, rfl⟩
  have hMB : M ⊆ B \ P := hM ▸ Finset.filter_subset _ _
  have hLM : L ⊆ M := by
    intro x hx
    rw [hM]
    exact Finset.mem_filter.mpr ⟨hLB hx, by have := hL2 x hx; omega⟩
  have hMc : M.card + L.card ≤ 10 := by
    have e1 := ec_sub (G := G) (F := Finset.univ) P hMB
    have e2 := ec_sub (G := G) (F := Finset.univ) P hLM
    have e3 := ec_ge_mul (G := G) (F := Finset.univ) (X := M \ L) (Y := P) (k := 1) fun x hx ↦ by
      have := (Finset.mem_sdiff.mp hx).1
      rw [hM] at this
      exact (Finset.mem_filter.mp this).2
    have e4 := Finset.card_sdiff_of_subset hLM
    have e5 := Finset.card_le_card hLM
    rw [ec_comm P L] at e2
    rw [ec_comm P (M \ L)] at e2
    unfold ee at *
    omega
  obtain ⟨L', hL'⟩ : ∃ L', L' = L.biUnion fun x ↦ nb G x \ P := ⟨_, rfl⟩
  have hL'c : L'.card ≤ L.card * 1 := by
    rw [hL']
    refine Finset.card_biUnion_le_card_mul _ _ _ fun x hx ↦ ?_
    have e1 := card_nb_inter h x P
    have e2 := Finset.card_inter_add_card_sdiff (nb G x) P
    have e3 := hL2 x hx
    omega
  obtain ⟨W, hW⟩ : ∃ W, W = L'.biUnion fun y ↦ nb G y \ L := ⟨_, rfl⟩
  have hWc : W.card ≤ L'.card * 2 := by
    rw [hW]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun y hy ↦ ?_
    rw [hL'] at hy
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
    have e0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have e1 := card_nb_inter h y L
    have e2 := Finset.card_inter_add_card_sdiff (nb G y) L
    have e3 := ee_mem (G := G) (a := y) hx
    omega
  obtain ⟨v, hv, hvn⟩ : ∃ v ∈ B, v ∉ (P ∪ M) ∪ (L' ∪ W) := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    have e1 := Finset.card_union_le (P ∪ M) (L' ∪ W)
    have e2 := Finset.card_union_le P M
    have e3 := Finset.card_union_le L' W
    omega
  simp only [Finset.mem_union, not_or] at hvn
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hvn
  refine ⟨v, hv, fun x hx ↦ ?_⟩
  have hx' : x ∈ B ∧ x ∉ P ∧ x ∉ L' := by
    rcases hx with rfl | hx
    · exact ⟨hv, v1, v3⟩
    · have hxB : x ∈ B := by
        by_contra hxB
        have e1 := ee_mem (G := G) (a := v) (Finset.mem_compl.mpr hxB)
        have e2 := hnp v hv v1
        omega
      refine ⟨hxB, fun hxP ↦ v2 ?_, fun hxL ↦ v4 ?_⟩
      · rw [hM]
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, v1⟩, ?_⟩
        have := ee_mem (G := G) (a := v) hxP
        omega
      · rw [hW]
        exact Finset.mem_biUnion.mpr ⟨x, hxL, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩, fun hvL ↦ v2 (hLM hvL)⟩⟩
  obtain ⟨x1, x2, x3⟩ := hx'
  refine ⟨x1, x2, fun a ha ↦ ?_⟩
  by_contra h2
  have haB : a ∈ B := by
    by_contra haB
    have e1 := ee_mem (G := G) (a := x) (Finset.mem_compl.mpr haB)
    have e2 := hnp x x1 x2
    omega
  have haP : a ∉ P := by
    intro haP
    have e1 := ec_mono (G := G) (F := Finset.univ) P (Finset.singleton_subset_iff.mpr haP)
    rw [ec_comm P {a}] at e1
    unfold ee at *
    omega
  refine x3 ?_
  rw [hL']
  refine Finset.mem_biUnion.mpr ⟨a, ?_, Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, ha⟩, x2⟩⟩
  rw [hL]
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haB, haP⟩, by omega⟩

/-- `A` is entered by the reading `r` only at an end, and then all its vertices follow. -/
def Runs (r : ℕ → V) (A : Finset V) : Prop :=
  ∀ j, r j ∉ A → r (j + 1) ∈ A → ∀ t < A.card, r (j + 1 + t) ∈ A

omit [Fintype V] in
theorem runs_of_block {r : ℕ → V} {A : Finset V} {n : ℕ} (hb : IsBlock r A)
    (hinj : ∀ i j, r i = r j ↔ i % n = j % n) : Runs r A := by
  have hm : ∀ i, 1 ≤ i → i ≤ A.card → r i ∈ A := fun i h1 h2 ↦ by
    rw [← hb]; exact Finset.mem_image_of_mem r (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  intro j hj hj' t ht
  rw [← hb] at hj'
  obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj'
  obtain ⟨i1, i2⟩ := Finset.mem_Icc.mp hi
  have h1 : i ≡ j + 1 [MOD n] := (hinj _ _).mp hij
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have h2 : m ≡ j [MOD n] := Nat.ModEq.add_right_cancel' 1 h1
  have h3 : m = 0 := by
    by_contra h0
    exact hj (by rw [← (hinj _ _).mpr h2]; exact hm m (by omega) (by omega))
  subst h3
  rw [← (hinj _ _).mpr (h1.add_right t)]
  exact hm _ (by omega) (by omega)

omit [Fintype V] [DecidableEq V] in
/-- The reversed reading takes at `a` the value of `r` at `b` if `a + b` is a multiple of `n`. -/
theorem reverse_eq {r : ℕ → V} {n : ℕ} (h0 : 0 < n) (hinj : ∀ i j, r i = r j ↔ i % n = j % n)
    (a b : ℕ) : r (n - a % n) = r b ↔ (a + b) % n = 0 := by
  rw [hinj]
  have h1 := Nat.mod_lt a h0
  have h2 := Nat.mod_lt b h0
  rw [Nat.add_mod]
  generalize a % n = q at *
  generalize b % n = s at *
  by_cases hq : q = 0
  · subst hq
    rw [Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h2]
    exact eq_comm
  · rw [Nat.mod_eq_of_lt (by omega : n - q < n)]
    constructor
    · intro h3
      rw [← h3, Nat.add_sub_cancel' h1.le, Nat.mod_self]
    · intro h3
      by_contra h4
      rcases Nat.lt_or_ge (q + s) n with h5 | h5
      · rw [Nat.mod_eq_of_lt h5] at h3; omega
      · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega)] at h3
        omega

omit [Fintype V] in
theorem runs_reverse {r : ℕ → V} {A : Finset V} {n : ℕ} (h0 : 0 < n) (hb : IsBlock r A)
    (hinj : ∀ i j, r i = r j ↔ i % n = j % n) : Runs (fun i ↦ r (n - i % n)) A := by
  have hm : ∀ i, 1 ≤ i → i ≤ A.card → r i ∈ A := fun i h1 h2 ↦ by
    rw [← hb]; exact Finset.mem_image_of_mem r (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  intro j hj hj' t ht
  dsimp only at *
  rw [← hb] at hj'
  obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj'
  obtain ⟨i1, i2⟩ := Finset.mem_Icc.mp hi
  have h1 := (reverse_eq h0 hinj (j + 1) i).mp hij.symm
  have h2 : i = A.card := by
    by_contra h3
    refine hj ?_
    rw [(reverse_eq h0 hinj j (i + 1)).mpr (by rw [← h1]; congr 1; omega)]
    exact hm _ (by omega) (by omega)
  rw [(reverse_eq h0 hinj (j + 1 + t) (i - t)).mpr (by rw [← h1]; congr 1; omega)]
  exact hm _ (by omega) (by omega)

/-- The proof of Lemma 5.22(iv) for a reading in which the type is odd. -/
theorem no_odd_pair (hRe : RepairStatement.{u, v}) (hHe : HexShoreStatement.{u, v})
    (hSp : SplitStatement.{u, v}) (hG : IsCounterexample G) (h6 : GirthAtLeast G 6)
    (h : Env G 6 5) {A B : Finset V} (hAB : IsMinimalPair G A B) (cA : 25 ≤ A.card)
    {w : V} {C : Finset E} {r : ℕ → V} (hC : IsRim G w C)
    (hr : IsReading G C (Finset.univ.erase w) r) (hwB : w ∈ B)
    (hanc : ∀ a, IsAnchor G w a → a ∈ B)
    (htwo : ∀ a, IsNbr G w a → ∀ x ∈ portEnds G B, ∀ y ∈ portEnds G B, IsNbr G a x →
      IsNbr G a y → x = y)
    (hrun : Runs r A) (h1 : r 1 ∈ A) (h2 : r 2 ∈ A) (o1 : OddType G w C r 1)
    (o2 : OddType G w C r 2) {p' q' : V} (m1 : IsMate G w C (r 1) p')
    (m2 : IsMate G w C (r 2) q') (hp : p' ∈ A) (hq : q' ∈ A) : False := by
  have hnA : ∀ a, a ∈ B → a ∉ A := fun a ha ↦ Finset.disjoint_right.mp hAB.disj ha
  have hset : IsRepairSetting G w C r p' q' :=
    ⟨hC, hr, fun h3 ↦ hnA _ (hanc _ h3) h1, fun h3 ↦ hnA _ (hanc _ h3) h2, o1, o2, m1, m2⟩
  obtain ⟨-, i, S, hS⟩ := hRe V E G hG.snark hG.five h6 hG.noPair w C r p' q' hset
  have sA : Splits S A := ⟨⟨p', Finset.mem_inter.mpr ⟨hp, hS.memP⟩⟩, q',
    Finset.mem_sdiff.mpr ⟨hq, hS.notMemQ⟩⟩
  obtain ⟨sp5, sp6⟩ := hSp V E G hG A B hAB
  rcases hS.size with h5 | hS6
  · exact (sp5 S ⟨hS.cyclic, h5⟩).1 sA
  have hwS := (hS.six hS6).1
  have haB := hanc _ hS.anchor
  have sB : Splits S B := ⟨⟨w, Finset.mem_inter.mpr ⟨hwB, hwS⟩⟩, r i,
    Finset.mem_sdiff.mpr ⟨haB, hS.notMemA⟩⟩
  obtain ⟨D, hD, d6, -, dA, dB, x, y, z, hxyz, nxy, nyz, px, pz⟩ :=
    sp6 S ⟨hS.cyclic, hS6⟩ sA sB
  obtain ⟨c6, k, -, him, -, hi1, hq3⟩ := hHe V E G hG.snark hG.five h6 hG.noPair w C r p' q'
    hset i S hS hS6 (by rcases hD with rfl | rfl <;> simp [d6])
  have hDS : D = Sᶜ := by
    rcases hD with rfl | rfl
    · exfalso
      have e1 := Finset.card_add_card_compl D
      have e2 := Finset.card_le_univ A
      omega
    · rfl
  subst hDS
  have hinj : Set.InjOn (fun j ↦ r (k + j)) (Finset.range 6 : Finset ℕ) := by
    rw [← Finset.card_image_iff, ← him, c6, Finset.card_range]
  have hne : ∀ a < 6, ∀ b < 6, a ≠ b → r (k + a) ≠ r (k + b) := fun a ha b hb hab he ↦
    hab (hinj (by simpa using ha) (by simpa using hb) he)
  have hmS : ∀ a < 6, r (k + a) ∈ Sᶜ := fun a ha ↦ by
    rw [him]; exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩
  rw [hi1] at haB
  have v1 : r (k + 1) ∉ A := hnA _ haB
  rw [hq3] at hq
  have v2 : r (k + 2) ∉ A := by
    intro v2
    have k1 : ∀ t < 25, r (k + 2 + t) ∈ A := fun t ht ↦ hrun (k + 1) v1 v2 t (by omega)
    have k2 : ({2, 3, 4, 5} : Finset ℕ).image (fun j ↦ r (k + j)) ⊆ Sᶜ ∩ A := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      have hj' : 2 ≤ j ∧ j < 6 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega
      refine Finset.mem_inter.mpr ⟨hmS j hj'.2, ?_⟩
      have := k1 (j - 2) (by omega)
      rwa [show k + 2 + (j - 2) = k + j by omega] at this
    have k3 := Finset.card_le_card k2
    rw [Finset.card_image_of_injOn (hinj.mono (by
      intro j hj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hj
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)), dA] at k3
    simp at k3
  have k1 : ∀ t < 25, r (k + 3 + t) ∈ A := fun t ht ↦ hrun (k + 2) v2 hq t (by omega)
  have k2 : Sᶜ ∩ B ⊆ (Finset.range 3).image fun j ↦ r (k + j) := by
    intro a ha
    obtain ⟨a1, a2⟩ := Finset.mem_inter.mp ha
    rw [him] at a1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp a1
    have hj := Finset.mem_range.mp hj
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    by_contra h3
    have := k1 (j - 3) (by omega)
    rw [show k + 3 + (j - 3) = k + j by omega] at this
    exact hnA _ a2 this
  have k3 : Sᶜ ∩ B = (Finset.range 3).image fun j ↦ r (k + j) :=
    Finset.eq_of_subset_of_card_le k2 (Finset.card_image_le.trans (by simp [dB]))
  have hB : ∀ j < 3, r (k + j) ∈ B := fun j hj ↦ by
    have : r (k + j) ∈ Sᶜ ∩ B := by
      rw [k3]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact (Finset.mem_inter.mp this).2
  have hrw : ∀ j, r j ≠ w := fun j ↦ by
    obtain ⟨e, he, hj⟩ := hr.step j
    intro hw
    have h0 := hC.zero
    rw [← ec_single_univ] at h0
    exact ec_zero h0 he (by rw [hw]; exact Finset.mem_singleton_self w) (Finset.mem_univ _) hj
  -- all neighbours of `r (k + 1)` are in `B`
  have hin : r (k + 1) ∉ portEnds G B := by
    intro h3
    have e0 := (mem_portEnds.mp h3).2
    have e1 : 0 < ee G {r (k + 1)} {w} := by
      rw [ee, ec_comm]; exact isNbr_iff.mp (hi1 ▸ hS.anchor)
    have e2 : 0 < ee G {r (k + 1)} {r (k + 0)} := by
      obtain ⟨e, -, he⟩ := hr.step k
      exact isNbr_iff.mp ⟨e, Or.symm he⟩
    have e3 : 0 < ee G {r (k + 1)} {r (k + 2)} := by
      obtain ⟨e, -, he⟩ := hr.step (k + 1)
      exact isNbr_iff.mp ⟨e, he⟩
    have e4 := ec_triple (G := G) {r (k + 1)} (hrw (k + 0)).symm (hrw (k + 2)).symm
      (hne 0 (by omega) 2 (by omega) (by omega))
    have e5 := ec_mono (G := G) (F := Finset.univ) {r (k + 1)}
      (Y := B) (Z := {w, r (k + 0), r (k + 2)}) (by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact hwB
        · exact hB 0 (by omega)
        · exact hB 2 (by omega))
    have e6 := h.add_compl {r (k + 1)} B
    rw [Finset.card_singleton] at e6
    unfold ee at *
    omega
  have hy : r (k + 1) = y := by
    have : r (k + 1) ∈ Sᶜ ∩ B := Finset.mem_inter.mpr ⟨hmS 1 (by omega), haB⟩
    rw [hxyz] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h3 | h3 | h3
    · exact absurd (h3 ▸ px) hin
    · exact h3
    · exact absurd (h3 ▸ pz) hin
  have hxz : x = z := htwo y (by rw [← hy, ← hi1]; exact hS.anchor) x px z pz
    (by obtain ⟨e, he⟩ := nxy; exact ⟨e, Or.symm he⟩) nyz
  rw [hxyz, hxz] at dB
  have : ({z, y, z} : Finset V).card ≤ 2 := by
    rw [Finset.insert_comm, Finset.pair_eq_singleton]
    exact Finset.card_le_two
  omega

end

/-- **Lemma 5.22** (`nh:choice`). -/
theorem choiceProof (hBa : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hPo : PortsStatement.{u, v}) (h25 : TwentyFiveStatement.{u, v})
    (h6 : GirthSixStatement.{u, v}) (hPa : PassageStatement.{u, v})
    (hRe : RepairStatement.{u, v}) (hHe : HexShoreStatement.{u, v})
    (hSp : SplitStatement.{u, v}) : ChoiceStatement.{u, v} := by
  intro V E _ _ _ _ G hG A B hAB
  have h := envOf hBa hG.snark (h6 V E G hG) hG.five
  have cA := h25 V E G hG A hAB.shoreA
  have cB := h25 V E G hG B hAB.shoreB
  have mB := minFive hPo hG.snark hG.five h hAB.shoreB hAB.minB cB
  obtain ⟨v, hv, hfar⟩ := mB.exists_far h cB
  have hcl : ∀ x ∈ closedNbhd G v, x = v ∨ 0 < ee G {v} {x} := by
    intro x hx
    simp only [closedNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx.imp_right isNbr_iff.mp
  have hAB' := subset_compl_of_disjoint hAB.disj
  obtain ⟨w, hw, C, r, hrim⟩ := hPa V E G hG.snark hG.five hG.near hG.noPair A v hAB.shoreA
    (Finset.disjoint_right.mp hAB.disj hv) (by
      intro x hx y hy hxy
      obtain ⟨x1, x2, -⟩ := hfar x (hcl x hx)
      have e1 := (inner_nbr x1 x2).1
      have e2 := ee_mem (G := G) (a := x) (hAB' hy)
      have e3 := isNbr_iff.mp hxy
      unfold ee at *
      omega)
  obtain ⟨w1, w2, w3⟩ := hfar w (hcl w hw)
  have hanc := (inner_nbr w1 w2).2
  have htwo : ∀ a, IsNbr G w a → ∀ x ∈ portEnds G B, ∀ y ∈ portEnds G B, IsNbr G a x →
      IsNbr G a y → x = y := by
    intro a ha x hx y hy hax hay
    by_contra hxy
    have e1 := w3 a (isNbr_iff.mp ha)
    have e2 := ec_mono (G := G) (F := Finset.univ) {a} (Y := portEnds G B) (Z := {x} ∪ {y})
      (Finset.union_subset (by simpa using hx) (by simpa using hy))
    rw [ec_union _ (Finset.disjoint_singleton.mpr hxy)] at e2
    have e3 := isNbr_iff.mp hax
    have e4 := isNbr_iff.mp hay
    unfold ee at *
    omega
  refine ⟨w, w1, C, r, hrim.rim, hrim.reading, ⟨w2, hanc⟩, htwo, hrim.block, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V - 1 := ⟨_, rfl⟩
  have hRn : (Finset.univ.erase w).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hn]
  obtain ⟨-, -, hall⟩ := hR V E G C (Finset.univ.erase w) hG.snark.simple
    (by rw [hrim.rim.conn]; simp) fun x hx ↦ hrim.rim.two x (Finset.ne_of_mem_erase hx)
  obtain ⟨hinj, hshift, hrev, -, -⟩ := hall r hrim.reading
  obtain ⟨-, hshift', -, -, -⟩ := hall _ hrev
  rw [hRn] at hinj hrev hshift'
  have hVc : A.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hAB.disj]; exact Finset.card_le_univ _
  have hAn : A.card < n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨c, hc⟩ := ((hBa V E G).2 hG.snark).1
  intro i hi hi' htype p' q' hp hq
  by_contra hcon
  push Not at hcon
  obtain ⟨hpA, hqA⟩ := hcon
  rcases htype with ⟨⟨l, l1, l2⟩, l', l1', l2'⟩ | ⟨⟨l, l0, l1, l2⟩, l', l0', l1', l2'⟩
  · have hper : ∀ a b, a = b + n → r a = r b := fun a b hab ↦ by
      rw [hinj, hab, Nat.add_mod_right]
    have r1 : r (1 + (i + (n - 1))) = r i := hper _ _ (by omega)
    have r2 : r (2 + (i + (n - 1))) = r (i + 1) := hper _ _ (by omega)
    refine no_odd_pair hRe hHe hSp hG (h6 V E G hG) h hAB cA hrim.rim (hshift (i + (n - 1)))
      w1 hanc htwo ?_ (p' := p') (q' := q') ?_ ?_ ⟨l, l1, ?_⟩ ⟨l', l1', ?_⟩ ?_ ?_ hpA hqA
    · intro j a1 a2 t ht
      have := runs_of_block hrim.block hinj (j + (i + (n - 1))) a1
        (by rwa [show j + (i + (n - 1)) + 1 = j + 1 + (i + (n - 1)) by omega]) t ht
      rwa [show j + (i + (n - 1)) + 1 + t = j + 1 + t + (i + (n - 1)) by omega] at this
    · rw [r1]; exact hi
    · rw [r2]; exact hi'
    · dsimp only
      rw [r1, hper (1 + (2 * l + 1) + (i + (n - 1))) (i + (2 * l + 1)) (by omega)]
      exact l2
    · dsimp only
      rw [r2, hper (2 + (2 * l' + 1) + (i + (n - 1))) (i + 1 + (2 * l' + 1)) (by omega)]
      exact l2'
    · rw [r1]; exact hp
    · rw [r2]; exact hq
  · obtain ⟨s, hs⟩ : ∃ s, (s + (i + 2)) % n = 0 := by
      refine ⟨(i + 2) * (n - 1), ?_⟩
      have : (i + 2) * (n - 1) + (i + 2) = (i + 2) * n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      rw [this, Nat.mul_mod_left]
    have hrv : ∀ a b, a + b = i + 2 ∨ a + b = i + 2 + n → r (n - (a + s) % n) = r b := by
      intro a b hab
      refine (reverse_eq hn0 hinj _ _).mpr ?_
      rcases hab with hab | hab
      · rw [show a + s + b = s + (i + 2) by omega]; exact hs
      · rw [show a + s + b = s + (i + 2) + n by omega, Nat.add_mod_right]; exact hs
    have r1 := hrv 1 (i + 1) (by omega)
    have r2 := hrv 2 i (by omega)
    refine no_odd_pair hRe hHe hSp hG (h6 V E G hG) h hAB cA hrim.rim (hshift' s)
      w1 hanc htwo ?_ (p' := q') (q' := p') ?_ ?_ ⟨c - 1 - l', by omega, ?_⟩
      ⟨c - 1 - l, by omega, ?_⟩ ?_ ?_ hqA hpA
    · intro j a1 a2 t ht
      have := runs_reverse hn0 hrim.block hinj (j + s) a1
        (by rwa [show j + s + 1 = j + 1 + s by omega]) t ht
      rwa [show j + s + 1 + t = j + 1 + t + s by omega] at this
    · rw [r1]; exact hi'
    · rw [r2]; exact hi
    · dsimp only
      rw [r1, hrv (1 + (2 * (c - 1 - l') + 1)) (i + 1 + 2 * l') (by omega)]
      exact l2'
    · dsimp only
      rw [r2, hrv (2 + (2 * (c - 1 - l) + 1)) (i + 2 * l) (by omega)]
      exact l2
    · rw [r1]; exact hq
    · rw [r2]; exact hp

end Cuts
end FrankNonStrong
end GraphPuzzles
