module

public import GraphPuzzles.EvenCycles.AlgoCycle3

@[expose] public section

/-!
# Lemma 7.1, part 4: step (i), the exchange steps of Thomassen–Toft

The paper's step (i): `R` is the component of `G - V(C)` containing `B` (here: containing the
vertex `0 ∈ V(B)`). While `C` has a chord `xy`, or `G - V(C)` has a component `R' ≠ R`,
replace `C` by the cycle `C₀'` of the proof of Lemma 5.1 (with `C₀ = C`):

* a chord `xy` (`chordStep`): `C₀' = A₂ + xy`, where `A₂` is the `x`–`y` arc of `C` avoiding a
  vertex `w` of `C` with a neighbour in `R`;
* a second component `R'` (`compStep`): `C₀' = A₂ ∪ P`, where `P` is a path from `x` to `y`
  through `R'` for two vertices `x ≠ y` of `C` with neighbours in `R'`.

In both cases the component of `G - V(C₀')` containing `0` contains `V(R) ∪ {w}`
(`step1V_some`). When neither occurs, `C` is induced and `G - V(C)` is connected
(`step1V_none`). `loop1V` repeats the step with fuel `n + 1` (`loop1V_spec`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

/-! ### The programs -/

/-- The cyclic successor of position `i`. -/
def sucP (L i : ℕ) : ℕ := (i + 1) % L

/-- The cyclic predecessor of position `i`. -/
def preP (L i : ℕ) : ℕ := (i + L - 1) % L

/-- The neighbours of `c[i]` on the cycle other than its two cyclic neighbours. -/
def chordM (adj c : List ℕ) (Z i : ℕ) : ℕ :=
  sd (sd (nb adj (c.getD i 0) &&& Z) (2 ^ c.getD (sucP c.length i) 0)) (2 ^ c.getD (preP c.length i) 0)

/-- The first position at which the cycle has a chord. -/
def findChordV (adj c : List ℕ) (Z : ℕ) : Option ℕ :=
  (List.range c.length).find? fun i => chordM adj c Z i != 0

/-- The first position of a vertex with a neighbour in `S`. -/
def firstPos (adj c : List ℕ) (S : ℕ) : ℕ := c.findIdx fun v => nb adj v &&& S != 0

/-- The vertices outside the cycle. -/
def outV (n : ℕ) (c : List ℕ) : ℕ := sd (2 ^ n - 1) (cmask c)

/-- The component of `G - V(C)` containing `0`. -/
def Rv (n : ℕ) (adj c : List ℕ) : ℕ := cyCompV n adj (outV n c) n n 0

/-- `C₀' = A₂ + xy` for the chord at position `i`; `t` is the position of `w`. -/
def chordStep (adj c : List ℕ) (Z t i : ℕ) : List ℕ :=
  if min i (c.idxOf (chordM adj c Z i).log2) < t ∧ t < max i (c.idxOf (chordM adj c Z i).log2) then
    arcOut c (min i (c.idxOf (chordM adj c Z i).log2)) (max i (c.idxOf (chordM adj c Z i).log2))
  else arcIn c (min i (c.idxOf (chordM adj c Z i).log2)) (max i (c.idxOf (chordM adj c Z i).log2))

/-- The second position (after `p`) of a vertex with a neighbour in `S`. -/
def secondPos (adj c : List ℕ) (S p : ℕ) : ℕ := p + 1 + firstPos adj (c.drop (p + 1)) S

/-- `C₀' = A₂ ∪ P` for the component `R'` of `G - V(C)` through `r = max (O ∖ R)`. -/
def compStep (n : ℕ) (adj c : List ℕ) (O R t : ℕ) : List ℕ :=
  let R' := cyCompV n adj O n n (sd O R).log2
  let p := firstPos adj c R'
  let q := secondPos adj c R' p
  let P := pathV n adj R' (nb adj (c.getD p 0) &&& R').log2 (nb adj (c.getD q 0) &&& R').log2
  if p < t ∧ t < q then arcOut c p q ++ P else arcIn c p q ++ P.reverse

/-- **One exchange of step (i)**; `none` when `C` is induced with connected complement. -/
def step1V (n : ℕ) (adj c : List ℕ) : Option (List ℕ) :=
  match findChordV adj c (cmask c) with
  | some i => some (chordStep adj c (cmask c) (firstPos adj c (Rv n adj c)) i)
  | none =>
    if Rv n adj c = outV n c then none
    else some (compStep n adj c (outV n c) (Rv n adj c) (firstPos adj c (Rv n adj c)))

/-- **Step (i)**: the exchanges repeated, with fuel. -/
def loop1V (n : ℕ) (adj : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, c => c
  | f + 1, c =>
    match step1V n adj c with
    | none => c
    | some c' => loop1V n adj f c'

/-! ### Positions modulo the length -/

theorem preP_eq_iff {L i j : ℕ} (hi : i < L) (hj : j < L) : preP L i = j ↔ sucP L j = i := by
  unfold preP sucP
  constructor
  · rintro rfl
    by_cases h0 : i = 0
    · subst h0
      have e : (0 + L - 1) % L = L - 1 := by
        rw [show 0 + L - 1 = L - 1 by omega]; exact Nat.mod_eq_of_lt (show L - 1 < L by omega)
      rw [e, show L - 1 + 1 = L by omega, Nat.mod_self]
    · have e : (i + L - 1) % L = i - 1 := by
        rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e, show i - 1 + 1 = i by omega]
      exact Nat.mod_eq_of_lt hi
  · rintro rfl
    by_cases h1 : j + 1 < L
    · have e : (j + 1) % L = j + 1 := Nat.mod_eq_of_lt h1
      rw [e, show j + 1 + L - 1 = j + L by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hj
    · have e : (j + 1) % L = 0 := by rw [show j + 1 = L by omega, Nat.mod_self]
      rw [e, show 0 + L - 1 = j by omega]
      exact Nat.mod_eq_of_lt hj

theorem sucP_lt {L i : ℕ} (hL : 0 < L) : sucP L i < L := Nat.mod_lt _ hL
theorem preP_lt {L i : ℕ} (hL : 0 < L) : preP L i < L := Nat.mod_lt _ hL

/-- Two positions that are not cyclically consecutive, in increasing order. -/
theorem nonconsec {L i j : ℕ} (hi : i < L) (hj : j < L) (hij : i ≠ j) (h1 : j ≠ sucP L i)
    (h2 : j ≠ preP L i) :
    min i j + 2 ≤ max i j ∧ ¬ (min i j = 0 ∧ max i j = L - 1) := by
  unfold sucP at h1; unfold preP at h2
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Nat.mod_eq_of_lt (by omega : i + 1 < L)] at h1
    rw [min_eq_left h.le, max_eq_right h.le]
    refine ⟨by omega, ?_⟩
    rintro ⟨rfl, rfl⟩
    apply h2
    rw [show 0 + L - 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [min_eq_right h.le, max_eq_left h.le]
    have : (i + L - 1) % L = i - 1 := by
      rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this] at h2
    refine ⟨by omega, ?_⟩
    rintro ⟨rfl, rfl⟩
    apply h1
    rw [show L - 1 + 1 = L by omega, Nat.mod_self]

theorem chordM_lt (he : AdjEnc F n adj) (c : List ℕ) (Z i : ℕ) : chordM adj c Z i < 2 ^ n :=
  sd_lt (sd_lt (and_lt (nb_lt he _)))

/-! ### Facts about the current cycle -/

section Facts

variable (he : AdjEnc F n adj) {W : ℕ} (hW0 : 0 ∈ dec n W) {c : List ℕ}
  (hcW : ∀ y ∈ c, y < n ∧ y ∉ dec n W)
include he hW0 hcW

theorem dec_cmask_c : dec n (cmask c) = c.toFinset := dec_cmask fun y hy => (hcW y hy).1

theorem dec_outV : dec n (outV n c) = F.vs \ c.toFinset := by
  rw [outV, dec_sd, dec_full, dec_cmask_c he hW0 hcW, he.vs]

theorem zero_mem_outV : 0 ∈ dec n (outV n c) := by
  rw [dec_outV he hW0 hcW, Finset.mem_sdiff, mem_vs he, List.mem_toFinset]
  exact ⟨(mem_dec.mp hW0).1, fun h => (hcW 0 h).2 hW0⟩

theorem outV_lt : outV n c < 2 ^ n := sd_lt full_lt

theorem Rv_sub : dec n (Rv n adj c) ⊆ F.vs \ c.toFinset := by
  rw [← dec_outV he hW0 hcW]; exact comp_sub he (zero_mem_outV he hW0 hcW)

theorem Rv_disj {y : ℕ} (hy : y ∈ dec n (Rv n adj c)) : y ∉ c := fun h =>
  (Finset.mem_sdiff.mp (Rv_sub he hW0 hcW hy)).2 (List.mem_toFinset.mpr h)

theorem W_sub_Rv (hWt : F.TEC (dec n W)) : dec n W ⊆ dec n (Rv n adj c) := by
  refine comp_max' he (zero_mem_outV he hW0 hcW) ?_ hW0 hWt.rconn
  intro y hy
  rw [dec_outV he hW0 hcW, Finset.mem_sdiff, mem_vs he, List.mem_toFinset]
  exact ⟨(mem_dec.mp hy).1, fun h => (hcW y h).2 hy⟩

theorem Rv_closed : F.drt (dec n (Rv n adj c)) (dec n (outV n c) \ dec n (Rv n adj c)) = ∅ :=
  comp_drt_empty he (zero_mem_outV he hW0 hcW)

/-- A vertex of `C` with a neighbour in `R` exists, and `firstPos` finds one. -/
theorem firstPos_spec (h3 : F.ThreeEC) (hc : CycL F c) :
    ∃ ht : firstPos adj c (Rv n adj c) < c.length,
      ∃ r ∈ dec n (Rv n adj c), fadj F c[firstPos adj c (Rv n adj c)] r := by
  have hcub := he.cub
  set R := dec n (Rv n adj c)
  have hRv : R ⊆ F.vs := (Rv_sub he hW0 hcW).trans Finset.sdiff_subset
  have h0R : 0 ∈ R := comp_mem he (zero_mem_outV he hW0 hcW)
  have hRvs : R ≠ F.vs := by
    obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (by have := hc.2.1; omega : 0 < c.length)
    intro h
    exact Rv_disj he hW0 hcW (h ▸ (mem_vs he).mpr (hcW z hz).1 : z ∈ R) hz
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num)
    (Frame.three_le_drt hcub h3 hRv ⟨0, h0R⟩ hRvs))
  obtain ⟨hd1, hd2⟩ := Frame.mem_drt.mp hd
  have hu : (F.mate d).1 ∈ c := by
    by_contra hnc
    have hmO : (F.mate d).1 ∈ dec n (outV n c) := by
      rw [dec_outV he hW0 hcW]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hd2).1,
        fun h => hnc (List.mem_toFinset.mp h)⟩
    have : d ∈ F.drt R (dec n (outV n c) \ R) :=
      Frame.mem_drt.mpr ⟨hd1, Finset.mem_sdiff.mpr ⟨hmO, (Finset.mem_sdiff.mp hd2).2⟩⟩
    rw [Rv_closed he hW0 hcW] at this; simp at this
  have hpred : ∀ v, (nb adj v &&& Rv n adj c != 0) = true ↔ ∃ r ∈ R, fadj F v r := by
    intro v
    rw [bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_cases hv : v < n
      · have hm := testBit_log2_mem (and_lt (nb_lt he v)) h
        rw [dec_and] at hm
        exact ⟨_, (Finset.mem_inter.mp hm).2, (mem_dec_nb he hv).mp (Finset.mem_inter.mp hm).1⟩
      · exfalso; apply h
        have : nb adj v = 0 := by
          unfold nb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [he.len]; omega)]
          rfl
        rw [this, Nat.zero_and]
    · rintro ⟨r, hr, hvr⟩ h0
      have hv : v < n := fadj_lt he (mem_dec.mp hr).1 (fadj_symm hvr)
      have : r ∈ dec n (nb adj v &&& Rv n adj c) := by
        rw [dec_and]; exact Finset.mem_inter.mpr ⟨(mem_dec_nb he hv).mpr hvr, hr⟩
      rw [h0, dec_zero] at this; simp at this
  have hex : ∃ x ∈ c, (nb adj x &&& Rv n adj c != 0) = true :=
    ⟨_, hu, (hpred _).mpr ⟨d.1, hd1, fadj_symm ⟨d.2, rfl⟩⟩⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, (hpred _).mp ?_⟩
  exact List.findIdx_getElem (w := hlt)

/-- A vertex of `C` with three distinct neighbours on `C` has no neighbour in `R`. -/
theorem no_nbr_R_of_three {v u₁ u₂ u₃ : ℕ} (hv : v ∈ c) (h1 : u₁ ∈ c) (h2 : u₂ ∈ c)
    (h3 : u₃ ∈ c) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (a1 : fadj F v u₁)
    (a2 : fadj F v u₂) (a3 : fadj F v u₃) : ∀ r ∈ dec n (Rv n adj c), ¬ fadj F v r := by
  intro r hr hvr
  have hZv : c.toFinset ⊆ F.vs := fun y hy => (mem_vs he).mpr (hcW y (List.mem_toFinset.mp hy)).1
  have hvv : v ∈ F.vs := (mem_vs he).mpr (hcW v hv).1
  have hge : 3 ≤ F.dg c.toFinset v := by
    have := card_le_dg (F := F) (A := c.toFinset) (S := {u₁, u₂, u₃}) (v := v)
      (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›)
      (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption)
    rwa [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at this
  have hpos : 0 < F.dg (F.vs \ c.toFinset) v :=
    dg_pos_iff.mpr ⟨r, Rv_sub he hW0 hcW hr, hvr⟩
  have := Frame.dg_compl hZv hvv
  omega

/-- The component grows when the new cycle avoids `R` and a vertex `w` of `C` adjacent to `R`. -/
theorem card_Rv_lt {c' : List ℕ} (hc'W : ∀ y ∈ c', y < n ∧ y ∉ dec n W)
    (hR : ∀ y ∈ dec n (Rv n adj c), y ∉ c') {w : ℕ} (hwc : w ∈ c) (hwc' : w ∉ c')
    {r : ℕ} (hr : r ∈ dec n (Rv n adj c)) (hwr : fadj F w r) :
    (dec n (Rv n adj c)).card < (dec n (Rv n adj c')).card := by
  set R := dec n (Rv n adj c)
  have hwR : w ∉ R := fun h => Rv_disj he hW0 hcW h hwc
  have hsub : insert w R ⊆ dec n (Rv n adj c') := by
    refine comp_max' he (zero_mem_outV he hW0 hc'W) ?_ (Finset.mem_insert_of_mem
      (comp_mem he (zero_mem_outV he hW0 hcW))) ((comp_rconn he (zero_mem_outV he hW0 hcW)).insert
      (dg_pos_iff.mpr ⟨r, hr, hwr⟩))
    intro y hy
    rw [dec_outV he hW0 hc'W, Finset.mem_sdiff, List.mem_toFinset]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨(mem_vs he).mpr (hcW _ hwc).1, hwc'⟩
    · exact ⟨(Finset.mem_sdiff.mp (Rv_sub he hW0 hcW hy)).1, hR y hy⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hwR] at this
  omega

/-! ### The chord exchange -/

theorem mem_dec_chordM {i : ℕ} (hi : i < c.length) {m : ℕ} :
    m ∈ dec n (chordM adj c (cmask c) i) ↔
      m ∈ c ∧ fadj F c[i] m ∧ m ≠ c[sucP c.length i]'(sucP_lt (by omega)) ∧
        m ≠ c[preP c.length i]'(preP_lt (by omega)) := by
  have hL : 0 < c.length := by omega
  have hci := (hcW _ (List.getElem_mem hi)).1
  have hs1 := (hcW _ (List.getElem_mem (sucP_lt (i := i) hL))).1
  have hs2 := (hcW _ (List.getElem_mem (preP_lt (i := i) hL))).1
  rw [chordM, dec_sd, dec_sd, dec_and, getD_of_lt hi, getD_of_lt (sucP_lt hL), getD_of_lt (preP_lt hL),
    dec_single hs1, dec_single hs2, dec_cmask_c he hW0 hcW]
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton, List.mem_toFinset,
    mem_dec_nb he hci]
  tauto

theorem chordStep_spec (h3 : F.ThreeEC) (hc : CycL F c) {i : ℕ}
    (hfind : findChordV adj c (cmask c) = some i) :
    CycL F (chordStep adj c (cmask c) (firstPos adj c (Rv n adj c)) i) ∧
      (∀ y ∈ chordStep adj c (cmask c) (firstPos adj c (Rv n adj c)) i, y < n ∧ y ∉ dec n W) ∧
      (dec n (Rv n adj c)).card <
        (dec n (Rv n adj (chordStep adj c (cmask c) (firstPos adj c (Rv n adj c)) i))).card := by
  have hL3 := hc.2.1
  have hL : 0 < c.length := by omega
  have hi : i < c.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hne : chordM adj c (cmask c) i ≠ 0 := by
    have := List.find?_some hfind; simpa using this
  set m := (chordM adj c (cmask c) i).log2 with hm
  have hmd := testBit_log2_mem (chordM_lt he c _ i) hne
  rw [← hm, mem_dec_chordM he hW0 hcW hi] at hmd
  obtain ⟨hmc, hadj, hms, hmp⟩ := hmd
  set j := c.idxOf m with hjdef
  have hj : j < c.length := List.idxOf_lt_length_of_mem hmc
  have hcj : c[j] = m := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h
    have e : c[i] = m := by simp only [h, hcj]
    have h2 := hadj
    rw [← e] at h2
    exact fadj_irrefl he (hcW _ (List.getElem_mem hi)).1 h2
  have hjs : j ≠ sucP c.length i := fun h => hms (by rw [← hcj]; simp only [h])
  have hjp : j ≠ preP c.length i := fun h => hmp (by rw [← hcj]; simp only [h])
  obtain ⟨hgap, hend⟩ := nonconsec hi hj hij hjs hjp
  have hnd := hc.1
  -- the three neighbours of `c[i]` and of `c[j]`
  obtain ⟨hsp, hsi, hpi⟩ := hc.succ_ne i hi
  obtain ⟨hsp', hsj, hpj⟩ := hc.succ_ne j hj
  have hgetne : ∀ a b (ha : a < c.length) (hb : b < c.length), a ≠ b → c[a] ≠ c[b] :=
    fun a b ha hb hab h => hab ((List.Nodup.getElem_inj_iff hnd).mp h)
  obtain ⟨ht, r, hr, htr⟩ := firstPos_spec he hW0 hcW h3 hc
  set t := firstPos adj c (Rv n adj c) with htdef
  have hti : t ≠ i := by
    intro h
    refine no_nbr_R_of_three he hW0 hcW (List.getElem_mem hi) (List.getElem_mem (sucP_lt (i := i) hL))
      (List.getElem_mem (preP_lt (i := i) hL)) hmc (hgetne _ _ _ _ hsp) (fun h' => hms h'.symm)
      (fun h' => hmp h'.symm) (hc.adj_succ i hi) (hc.adj_pred i hi) hadj r hr ?_
    simp only [← h]; exact htr
  have htj : t ≠ j := by
    intro h
    have h1 : i ≠ sucP c.length j := fun h' => hjp ((preP_eq_iff hi hj).mpr h'.symm).symm
    have h2 : i ≠ preP c.length j := fun h' => hjs ((preP_eq_iff hj hi).mp h'.symm).symm
    refine no_nbr_R_of_three he hW0 hcW (List.getElem_mem hj) (List.getElem_mem (sucP_lt (i := j) hL))
      (List.getElem_mem (preP_lt (i := j) hL)) (List.getElem_mem hi) (hgetne _ _ _ _ hsp')
      (hgetne _ _ _ _ (Ne.symm h1)) (hgetne _ _ _ _ (Ne.symm h2)) (hc.adj_succ j hj)
      (hc.adj_pred j hj) (by rw [hcj]; exact fadj_symm hadj) r hr ?_
    simp only [← h]; exact htr
  -- the chord, in increasing order
  set i' := min i j
  set j' := max i j
  have hi' : i' < c.length := lt_of_le_of_lt (min_le_left _ _) hi
  have hj' : j' < c.length := max_lt hi hj
  have hadj' : fadj F c[i'] c[j'] := by
    rcases le_total i j with h | h
    · have e1 : i' = i := min_eq_left h
      have e2 : j' = j := max_eq_right h
      simp only [e1, e2, hcj]; exact hadj
    · have e1 : i' = j := min_eq_right h
      have e2 : j' = i := max_eq_left h
      simp only [e1, e2, hcj]; exact fadj_symm hadj
  have hti' : t ≠ i' := by rcases le_total i j with h | h <;> simp [i', h, hti, htj]
  have htj' : t ≠ j' := by rcases le_total i j with h | h <;> simp [j', h, hti, htj]
  have hsub : ∀ c' : List ℕ, (∀ y ∈ c', y ∈ c) → ∀ y ∈ c', y < n ∧ y ∉ dec n W :=
    fun c' h y hy => hcW y (h y hy)
  unfold chordStep
  rw [← hjdef]
  split
  · next hin =>
    have hC : CycL F (arcOut c i' j') :=
      cycL_of_path (nodup_arcOut hnd (by omega)) (by rw [length_arcOut (by omega) hj']; omega)
        (chain_arcOut hc hj') (getLast?_arcOut hi') (head?_arcOut hj') hadj'
    have hW' := hsub (arcOut c i' j') fun y hy => arcOut_sub hy
    exact ⟨hC, hW', card_Rv_lt he hW0 hcW hW' (fun y hy h => Rv_disj he hW0 hcW hy (arcOut_sub h))
      (List.getElem_mem ht) (not_mem_arcOut hnd ht hin) hr htr⟩
  · next hin =>
    have hC : CycL F (arcIn c i' j') :=
      cycL_of_path (nodup_arcIn hnd) (by rw [length_arcIn (by omega) hj']; omega)
        (chain_arcIn hc) (getLast?_arcIn (by omega) hj') (head?_arcIn hi') (fadj_symm hadj')
    have hW' := hsub (arcIn c i' j') fun y hy => arcIn_sub hy
    have hout : t < i' ∨ j' < t := by omega
    exact ⟨hC, hW', card_Rv_lt he hW0 hcW hW' (fun y hy h => Rv_disj he hW0 hcW hy (arcIn_sub h))
      (List.getElem_mem ht) (not_mem_arcIn hnd (by omega) ht hout) hr htr⟩

/-! ### No chord: the cycle is induced -/

theorem induced_of_noChord (hs : F.Simple) (hc : CycL F c)
    (hnone : findChordV adj c (cmask c) = none) : F.ICyc c.toFinset := by
  have hL : 0 < c.length := by have := hc.2.1; omega
  have h0 : ∀ i < c.length, chordM adj c (cmask c) i = 0 := by
    intro i hi
    have := List.find?_eq_none.mp hnone i (List.mem_range.mpr hi)
    simpa using this
  refine ⟨?_, hc.rconn, fun v hv => le_antisymm ?_ (hc.two_le_dg (List.mem_toFinset.mp hv))⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hL
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    refine (dg_le_card hs ((mem_vs he).mpr (hcW _ (List.getElem_mem hi)).1)
      (S := {c[sucP c.length i]'(sucP_lt hL), c[preP c.length i]'(preP_lt hL)}) ?_).trans
      (Finset.card_le_two)
    intro u hu hadj
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have : u ∈ dec n (chordM adj c (cmask c) i) :=
      (mem_dec_chordM he hW0 hcW hi).mpr ⟨List.mem_toFinset.mp hu, hadj, hnot.1, hnot.2⟩
    rw [h0 i hi, dec_zero] at this; simp at this

end Facts

end GraphPuzzles.EvenCycles.Algo
