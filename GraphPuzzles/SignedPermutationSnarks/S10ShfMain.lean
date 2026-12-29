module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 10.1: the shifts of a failed test

`s10ShiftStatement`. For part (a) every path of `C_B` between the labels of the test is a chain for
the relation "different values of `R + ω`"; the paths are glued to the cyclic row of `C_B`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Shf

variable {ι : Type} [DecidableEq ι]

/-! ## Cyclic rows -/

theorem cons_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hk : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr h
  have h2 : l.rotate (l.idxOf r) = r :: (l.drop (l.idxOf r + 1) ++ l.take (l.idxOf r)) := by
    rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk]
    simp
  rw [labelsAfter, h2, List.tail_cons]

theorem cons_labelsAfter_perm {l : List ι} {r : ι} (h : r ∈ l) :
    (r :: labelsAfter l r).Perm l := by
  rw [cons_labelsAfter h]; exact List.rotate_perm _ _

theorem nodup_cons_labelsAfter {l : List ι} (hl : l.Nodup) {r : ι} (h : r ∈ l) :
    (r :: labelsAfter l r).Nodup :=
  (cons_labelsAfter_perm h).nodup_iff.mpr hl

/-- The first label after `r` is the next label. -/
theorem labelsAfter_eq_cons {l : List ι} {r : ι} (h : r ∈ l) (h2 : 2 ≤ l.length) :
    labelsAfter l r = cycNext l r :: (labelsAfter l r).tail := by
  have h1 : (r :: labelsAfter l r)[1]? = l[(1 + l.idxOf r) % l.length]? := by
    rw [cons_labelsAfter h, List.getElem?_rotate (by omega)]
  have hlen : (labelsAfter l r).length + 1 = l.length := by
    simpa using (cons_labelsAfter_perm h).length_eq
  rw [cycNext, List.getD_eq_getElem?_getD, Nat.add_comm (l.idxOf r) 1, ← h1]
  cases hL : labelsAfter l r with
  | nil => simp [hL] at hlen; omega
  | cons a L => simp

theorem cycAdj_rotate {l : List ι} (hl : l.Nodup) {i j : ι} (k : ℕ) :
    Strip.CycAdj (l.rotate k) i j ↔ Strip.CycAdj l i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, Strip.cycAdj_rotate_one (List.nodup_rotate.mpr hl), ih]

omit [DecidableEq ι] in
theorem chain_get {R : ι → ι → Prop} {l : List ι} (h : l.IsChain R) {k : ℕ} {a b : ι}
    (ha : l[k]? = some a) (hb : l[k + 1]? = some b) : R a b := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.isChain_iff_getElem.mp h k h2

/-- A chain along the closed walk `r, L, r` relates all cyclic neighbours. -/
theorem chain_cycAdj {R : ι → ι → Prop} (hs : ∀ a b, R a b → R b a) {r : ι} {L : List ι}
    (h : (r :: L ++ [r]).IsChain R) {i j : ι} (hij : Strip.CycAdj (r :: L) i j) : R i j := by
  have key : ∀ i j : ι, i ∈ r :: L → j ∈ r :: L →
      ((r :: L).idxOf i + 1) % (r :: L).length = (r :: L).idxOf j → R i j := by
    intro i j hi hj e
    have hi' := List.idxOf_lt_length_iff.mpr hi
    have hj' := List.idxOf_lt_length_iff.mpr hj
    have gi : (r :: L)[(r :: L).idxOf i]? = some i := by
      rw [List.getElem?_eq_getElem hi', List.getElem_idxOf hi']
    have gj : (r :: L)[(r :: L).idxOf j]? = some j := by
      rw [List.getElem?_eq_getElem hj', List.getElem_idxOf hj']
    refine chain_get h (k := (r :: L).idxOf i) ?_ ?_
    · rw [List.getElem?_append_left hi', gi]
    · by_cases hlt : (r :: L).idxOf i + 1 < (r :: L).length
      · rw [Nat.mod_eq_of_lt hlt] at e
        rw [List.getElem?_append_left hlt, e, gj]
      · have e2 : (r :: L).idxOf i + 1 = (r :: L).length := by omega
        rw [e2, Nat.mod_self] at e
        rw [← e] at gj
        rw [e2, List.getElem?_append_right le_rfl]
        simpa using gj
  obtain ⟨hi, hj, -, e | e⟩ := hij
  · exact key i j hi hj e
  · exact hs _ _ (key j i hj hi e)

/-! ## The chain on one path -/

omit [DecidableEq ι] in
/-- Lemma 9.11 (e) for one path, with one more entry at each end. `w` is `R + ω`, and the entry at a
label is `w + c + 1`. -/
theorem chain_path {P : List ι} {S K : Finset (TV ι)} {g g' : Bool} (hne : P ≠ [])
    (h : TestGraph.AltPath .v P S K g g') (N : ι → Prop) (hN : ∀ i ∈ P, N i → TV.v i ∉ K)
    (w : ι → Bool) (c : Bool) (hw : ∀ i ∈ P, (TV.v i ∈ S ↔ w i = c)) {x y : ι}
    (hx : g = true ↔ w x ≠ c) (hy : g' = true ↔ w y ≠ c) :
    (x :: P ++ [y]).IsChain fun i j ↦ N i → N j → w i ≠ w j := by
  obtain ⟨h1, h2, h3⟩ := h
  have hP : P.IsChain fun i j ↦ N i → N j → w i ≠ w j := by
    refine List.isChain_iff_getElem.mpr fun k hk hi hj e ↦ ?_
    have mi : P[k] ∈ P := List.getElem_mem _
    have mj : P[k + 1] ∈ P := List.getElem_mem _
    rcases h1 k P[k] P[k + 1] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) with a | a
    · exact hN _ mi hi a.1
    · rw [hw _ mi, hw _ mj, e] at a
      tauto
  have hc : (x :: P).IsChain fun i j ↦ N i → N j → w i ≠ w j := by
    refine List.isChain_cons.mpr ⟨fun a ha _ _ e ↦ ?_, hP⟩
    have ha : P.head? = some a := ha
    have := h2 a ha
    rw [hw a (List.mem_of_mem_head? ha), hx, e] at this
    tauto
  refine List.isChain_append.mpr ⟨hc, List.isChain_singleton _, ?_⟩
  intro a ha b hb _ _ e
  have hb : y = b := by simpa using hb
  subst hb
  have ha : P.getLast? = some a := by
    rw [List.getLast?_cons_of_ne_nil hne] at ha
    exact ha
  have := h3 a ha
  rw [hw a (List.mem_of_getLast? ha), hy, e] at this
  tauto

/-! ## The labels and bits of a test -/

theorem test_t {T : Strip ι} {Θ : TestGraph ι} (h : T.S10Test Θ) (i : ι) :
    Θ.t i = true ↔
      Odd (Θ.A.idxOf i + 1 + (T.bitR i).toNat + if i ∈ Θ.F then 1 else 0) := by
  rcases h with ⟨d, r, -, -, rfl⟩ | ⟨x, -, -, rfl⟩
  · simp [Strip.testR]
  · exact decide_eq_true_iff

/-! ## Part (a) -/

theorem w_eq {T : Strip ι} {Θ : TestGraph ι} {S : Finset (TV ι)} {i : ι} (hi : i ∈ Θ.A) :
    (T.bitR i != T.S10shift Θ S i) = (decide (TV.v i ∈ S) != !decide (i ∈ Θ.F)) := by
  unfold Strip.S10shift
  cases T.bitR i <;> cases decide (TV.v i ∈ S) <;> cases decide (i ∈ Θ.F) <;> simp [hi]

theorem w_eq_out {T : Strip ι} {Θ : TestGraph ι} {S : Finset (TV ι)} {i : ι} (hi : i ∉ Θ.A) :
    (T.bitR i != T.S10shift Θ S i) = T.bitR i := by
  simp [Strip.S10shift, hi]

theorem notMem_K {Θ : TestGraph ι} {K : Finset (TV ι)} {i : ι} (hi : i ∈ Θ.A)
    (h : i ∉ Θ.S10LB K) : TV.v i ∉ K := by
  intro hK
  exact h (by simp [TestGraph.S10LB, hi, hK])

/-- `R + ω` takes different values at `B`-adjacent labels outside `L_B`. -/
theorem alternate (hArc : S9ArcStatement) {T : Strip ι} {Θ : TestGraph ι} {S K : Finset (TV ι)}
    (h : T.S10Fail Θ S K) {i j : ι} (hij : T.BAdj i j) (hi : i ∉ Θ.S10LB K)
    (hj : j ∉ Θ.S10LB K) :
    (T.bitR i != T.S10shift Θ S i) ≠ (T.bitR j != T.S10shift Θ S j) := by
  have hs : ∀ a b : ι, (a ∉ Θ.S10LB K → b ∉ Θ.S10LB K →
      (T.bitR a != T.S10shift Θ S a) ≠ (T.bitR b != T.S10shift Θ S b)) →
      (b ∉ Θ.S10LB K → a ∉ Θ.S10LB K →
      (T.bitR b != T.S10shift Θ S b) ≠ (T.bitR a != T.S10shift Θ S a)) :=
    fun a b h h1 h2 e ↦ h h2 h1 e.symm
  have hval := h.good.toValid
  have mE : ∀ a ∈ Θ.E, a ∈ Θ.A := fun a ha ↦ hval.perm.mem_iff.mp (by simp [ha])
  have mF : ∀ a ∈ Θ.F, a ∈ Θ.A := fun a ha ↦ hval.perm.mem_iff.mp (by simp [ha])
  have nEF : ∀ a ∈ Θ.E, a ∉ Θ.F := fun a ha hb ↦
    (List.nodup_append.mp (hval.perm.nodup_iff.mpr hval.nodup)).2.2 a ha a hb rfl
  have hnd : T.β.Nodup := T.nodup_β
  have cE : ∀ x y, (Θ.e = true ↔ (T.bitR x != T.S10shift Θ S x) ≠ false) →
      (Θ.e' = true ↔ (T.bitR y != T.S10shift Θ S y) ≠ false) → _ := fun x y hx hy ↦
    chain_path hval.E_ne h.bar.altE (fun a ↦ a ∉ Θ.S10LB K) (fun a ha hb ↦ notMem_K (mE a ha) hb)
      (fun a ↦ T.bitR a != T.S10shift Θ S a) false
      (fun a ha ↦ by simp only [w_eq (mE a ha), nEF a ha]; simp) (x := x) (y := y) hx hy
  suffices hc : ∃ r ∈ T.β, (r :: labelsAfter T.β r ++ [r]).IsChain fun a b ↦
      a ∉ Θ.S10LB K → b ∉ Θ.S10LB K →
        (T.bitR a != T.S10shift Θ S a) ≠ (T.bitR b != T.S10shift Θ S b) by
    obtain ⟨r, hr, hc⟩ := hc
    refine chain_cycAdj hs hc (i := i) (j := j) ?_ hi hj
    rw [cons_labelsAfter hr]
    exact (cycAdj_rotate hnd _).mpr hij
  rcases h.test with ⟨d, r, hr, hb, hΘ⟩ | ⟨x, hx, hadj, hΘ⟩
  · have hrA : r ∉ Θ.A := by
      have : r ∈ dirRow d T.α := by cases d <;> simpa [dirRow] using hr
      have nd : (dirRow d T.α).Nodup := by
        cases d
        · simpa [dirRow] using T.nodup
        · simpa [dirRow] using T.nodup
      rw [hΘ]
      exact (List.nodup_cons.mp (nodup_cons_labelsAfter nd this)).1
    have hE : Θ.E = labelsAfter T.β r := by rw [hΘ]; rfl
    refine ⟨r, T.mem_β_iff.mpr hr, ?_⟩
    rw [← hE]
    refine cE r r ?_ ?_ <;> rw [w_eq_out hrA, hb, hΘ] <;> simp [Strip.testR]
  · have h5 := h.five
    have hA := labelsAfter_eq_cons hx (by have : T.α.length = T.len := rfl; omega)
    have nd := nodup_cons_labelsAfter T.nodup hx
    have hy : cycNext T.α x ∈ T.α := by
      refine (cons_labelsAfter_perm hx).mem_iff.mp ?_
      rw [hA]; simp
    have hAA : Θ.A = (labelsAfter T.α x).tail := by rw [hΘ]; rfl
    rw [hA, ← hAA] at nd
    generalize hyy : cycNext T.α x = y at *
    have hxA : x ∉ Θ.A := fun h ↦ by simp [h] at nd
    have hyA : y ∉ Θ.A := fun h ↦ by simp [h] at nd
    have hxy : x ≠ y := fun h ↦ by simp [h] at nd
    obtain ⟨-, hF0, hrow, -⟩ := hArc ι T x y h.odd hx hy hxy hadj
    have hE : Θ.E = T.arcE x y := by rw [hΘ, ← hyy]; rfl
    have hF : Θ.F = T.arcF x y := by rw [hΘ, ← hyy]; rfl
    rw [← hE, ← hF] at hrow
    have c1 := cE x y (by rw [w_eq_out hxA, hΘ]; simp [Strip.testE])
      (by rw [w_eq_out hyA, hΘ, ← hyy]; simp [Strip.testE])
    have c2 := chain_path (hF ▸ hF0) h.bar.altF (fun a ↦ a ∉ Θ.S10LB K)
      (fun a ha hb ↦ notMem_K (mF a ha) hb) (fun a ↦ T.bitR a != T.S10shift Θ S a) true
      (fun a ha ↦ by simp only [w_eq (mF a ha), ha]; simp) (x := x) (y := y)
      (by rw [w_eq_out hxA, hΘ]; simp [Strip.testE])
      (by rw [w_eq_out hyA, hΘ, ← hyy]; simp [Strip.testE])
    refine ⟨x, T.mem_β_iff.mpr hx, ?_⟩
    have glue : ∀ {R : ι → ι → Prop} (_ : ∀ a b, R a b → R b a) {P P' : List ι},
        (x :: P ++ [y]).IsChain R → (x :: P' ++ [y]).IsChain R →
        (x :: (P ++ y :: P'.reverse) ++ [x]).IsChain R := by
      intro R hR P P' h1 h2
      have h3 : (y :: (P'.reverse ++ [x])).IsChain R := by
        have := List.isChain_reverse.mpr (h2.imp fun a b h ↦ hR a b h)
        simpa using this
      have := List.isChain_split (R := R) (c := y) (l₁ := x :: P) (l₂ := P'.reverse ++ [x])
      simpa using this.mpr ⟨h1, h3⟩
    rcases hrow with e | e <;> rw [e]
    · exact glue hs c1 c2
    · exact glue hs c2 c1

/-! ## Part (b) -/

theorem shift_iff {T : Strip ι} {Θ : TestGraph ι} {S K : Finset (TV ι)} (h : T.S10Fail Θ S K)
    {i : ι} (hi : i ∈ Θ.A) (hA : i ∉ Θ.S10LA K) (hB : i ∉ Θ.S10LB K) :
    T.S10shift Θ S i = true ↔ Odd (Θ.A.idxOf i + 1 + if TV.u i ∈ S then 1 else 0) := by
  have hu : TV.u i ∉ K := fun hK ↦ hA (by simp [TestGraph.S10LA, hi, hK])
  have hs := h.bar.spoke i hi hu (notMem_K hi hB)
  rw [test_t h.test] at hs
  unfold Strip.S10shift
  by_cases h1 : TV.u i ∈ S <;> by_cases h2 : TV.v i ∈ S <;> by_cases h3 : i ∈ Θ.F <;>
    cases h4 : T.bitR i <;>
    simp [h1, h2, h3, h4, hi, Nat.odd_iff] at hs ⊢ <;> omega

/-! ## Parts (c), (d) -/

/-- The labels between two `A`-runs, by positions. -/
theorem mem_W {Θ : TestGraph ι} {K : Finset (TV ι)} (hnd : Θ.A.Nodup) {p ℓ p' ℓ' : ℕ}
    (h : TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ') {i : ι} (hi : i ∈ Θ.A) (hu : TV.u i ∉ K) :
    i ∈ Θ.S10W K ↔ p + ℓ ≤ Θ.A.idxOf i ∧ Θ.A.idxOf i < p' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have pos : ∀ a ∈ Θ.A, Θ.A[Θ.A.idxOf a]? = some a := fun a ha ↦ by
    have := List.idxOf_lt_length_iff.mpr ha
    rw [List.getElem?_eq_getElem this, List.getElem_idxOf this]
  have hi' := h5 _ i (pos i hi)
  have at' : ∀ k, k < Θ.A.length → ∃ a ∈ Θ.A, Θ.A.idxOf a = k ∧ Θ.A[k]? = some a := fun k hk ↦
    ⟨Θ.A[k], List.getElem_mem _, hnd.idxOf_getElem k hk, List.getElem?_eq_getElem hk⟩
  simp only [TestGraph.S10W, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨-, -, ⟨a, ha, la, ka⟩, b, hb, lb, kb⟩
    rw [h5 _ a (pos a ha)] at ka
    rw [h5 _ b (pos b hb)] at kb
    have := mt hi'.mpr hu
    omega
  · rintro ⟨l1, l2⟩
    obtain ⟨a, ha, ea, ga⟩ := at' p (by omega)
    obtain ⟨b, hb, eb, gb⟩ := at' p' (by omega)
    exact ⟨hi, hu, ⟨a, ha, by omega, (h5 _ a ga).mpr (by omega)⟩, b, hb, by omega,
      (h5 _ b gb).mpr (by omega)⟩

/-- **Lemma 10.1.** -/
theorem s10ShiftStatement (hArc : S9ArcStatement) (hRuns : S9RunsStatement)
    (hRank : S9RankStatement) : S10ShiftStatement := by
  intro ι _ T Θ S K h
  have pos : ∀ a ∈ Θ.A, Θ.A[Θ.A.idxOf a]? = some a := fun a ha ↦ by
    have := List.idxOf_lt_length_iff.mpr ha
    rw [List.getElem?_eq_getElem this, List.getElem_idxOf this]
  have nu : ∀ i ∈ Θ.A, i ∉ Θ.S10LA K → TV.u i ∉ K := fun i hi hA hK ↦
    hA (by simp [TestGraph.S10LA, hi, hK])
  obtain ⟨rZ, rN⟩ := hRank ι Θ S K h.good h.bar
  refine ⟨fun i j hij hi hj ↦ ?_, fun i hi hA hB ↦ shift_iff h hi hA hB,
    fun hz i _ hA hB ↦ ?_, fun hz i hi j hj hA hB hA' hB' ↦ ?_⟩
  · have := alternate hArc h hij hi hj
    revert this
    cases T.bitR i <;> cases T.bitR j <;> cases T.S10shift Θ S i <;>
      cases T.S10shift Θ S j <;> simp
  · obtain ⟨-, r1, r2, r3⟩ := rN hz
    by_cases hi : i ∈ Θ.A
    · have hs := shift_iff h hi hA hB
      have hu := nu i hi hA
      refine ⟨fun p ℓ ho hℓ ↦ ?_, fun p ℓ p' ℓ' ho hℓ hℓ' ↦ ?_, fun p ℓ p' ℓ' ho hℓ hℓ' ↦ ?_⟩
      · have := r1 p ℓ ho hℓ _ i (pos i hi) hu
        rw [← Bool.not_eq_true, hs]
        split_ifs with hS <;> simp only [hS, Nat.odd_iff, true_iff, false_iff] at this ⊢ <;> omega
      · have := r2 p ℓ p' ℓ' ho hℓ hℓ' _ i (pos i hi) hu
        rw [← Bool.not_eq_true, hs]
        split_ifs with hS <;> simp only [hS, Nat.odd_iff, true_iff, false_iff] at this ⊢ <;> omega
      · have := r3 p ℓ p' ℓ' ho hℓ hℓ' _ i (pos i hi) hu
        rw [hs, mem_W h.good.nodup ho hi hu]
        by_cases hm : p + ℓ ≤ Θ.A.idxOf i ∧ Θ.A.idxOf i < p' <;> by_cases hS : TV.u i ∈ S <;>
          simp only [hm, hS, Nat.odd_iff, Nat.even_iff, true_iff, false_iff, iff_true, iff_false,
            and_self, ↓reduceIte] at this ⊢ <;> omega
    · have h0 : T.S10shift Θ S i = false := by simp [Strip.S10shift, hi]
      have hW : i ∉ Θ.S10W K := by simp [TestGraph.S10W, hi]
      exact ⟨fun _ _ _ _ ↦ h0, fun _ _ _ _ _ _ _ ↦ h0, fun _ _ _ _ _ _ _ ↦ by simp [h0, hW]⟩
  · obtain ⟨p, q, k, ℓ, hZ⟩ := (hRuns ι Θ S K h.good h.bar).1 hz
    have key : ∀ i ∈ Θ.A, i ∉ Θ.S10LA K → i ∉ Θ.S10LB K →
        (T.S10shift Θ S i = true ↔ Odd p) := fun i hi hA hB ↦ by
      have := (rZ p q k ℓ hZ).2 _ i (pos i hi) (nu i hi hA)
      rw [shift_iff h hi hA hB]
      split_ifs with hS <;> simp only [hS, Nat.odd_iff, true_iff, false_iff] at this ⊢ <;> omega
    exact Bool.eq_iff_iff.mpr ((key i hi hA hB).trans (key j hj hA' hB').symm)

end S10Shf
end SignedPermutationSnarks
end GraphPuzzles
