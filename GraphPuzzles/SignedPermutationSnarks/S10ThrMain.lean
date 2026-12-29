module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Displays with three breaks

Proposition 10.3 of *Graph Puzzles V.8* (`ThreeStatement`) from the statements of Sections 9 and
10. The lemma `failed` collects what a failed test at `r` gives: the set `X` of Lemma 10.2 (c), and
the alternative (A), (B). The two cases `d₁ = 1` and `d₁ = 3` follow.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Thr

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- A label `s` has a `B`-neighbour different from the given label `r`. -/
theorem exists_other (h3 : 3 ≤ T.len) {s : ι} (hs : s ∈ T.α) (r : ι) :
    ∃ q, T.BAdj s q ∧ q ≠ r := by
  have hsβ : s ∈ T.β := T.perm.mem_iff.mp hs
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  have hnd : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hk : T.β.idxOf s < T.β.length := List.idxOf_lt_length_iff.mpr hsβ
  set k := T.β.idxOf s with hkdef
  have key : ∀ a (ha : a < T.β.length), a ≠ k →
      ((k + 1) % T.β.length = a ∨ (a + 1) % T.β.length = k) → T.BAdj s T.β[a] := by
    intro a ha hak hadj
    have hidx : T.β.idxOf T.β[a] = a := hnd.idxOf_getElem a ha
    refine ⟨hsβ, List.getElem_mem ha, fun he ↦ hak ?_, ?_⟩
    · rw [← hidx, ← he]
    · rw [hidx, ← hkdef]
      exact hadj
  obtain ⟨a, b, ha, hb, hab, hak, hbk, h1, h2⟩ : ∃ a b, a < T.β.length ∧ b < T.β.length ∧
      a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ (k + 1) % T.β.length = a ∧ (b + 1) % T.β.length = k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · refine ⟨k + 1, T.β.length - 1, by omega, by omega, by omega, by omega, by omega,
        Nat.mod_eq_of_lt (by omega), ?_⟩
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h0]
    · by_cases hl : k + 1 = T.β.length
      · refine ⟨0, k - 1, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
        · rw [hl, Nat.mod_self]
        · rw [Nat.sub_add_cancel h0]
          exact Nat.mod_eq_of_lt hk
      · refine ⟨k + 1, k - 1, by omega, by omega, by omega, by omega, by omega,
          Nat.mod_eq_of_lt (by omega), ?_⟩
        rw [Nat.sub_add_cancel h0]
        exact Nat.mod_eq_of_lt hk
  by_cases hr : T.β[a] = r
  · refine ⟨T.β[b], key b hb hbk (Or.inr h2), fun h ↦ hab ?_⟩
    exact (hnd.getElem_inj_iff).mp (hr.trans h.symm)
  · exact ⟨T.β[a], key a ha hak (Or.inl h1), hr⟩

/-- A test at a label is a test of `(G, σ)` if there are three breaks. -/
theorem isTest (hD : T.breaks = 3) {r s : ι} (hrs : T.BAdj r s) (hr : T.bitR r = true)
    (hs : T.bitR s = true) (d : Bool) : T.IsTest (T.testR d r) :=
  Or.inl ⟨d, r, ⟨T.perm.mem_iff.mpr hrs.1, hr, Or.inr ⟨hD, s, hrs, hs⟩⟩, rfl⟩

/-- *Notation*, *The set `W`* and *Transitions*: a failed test at `r`. -/
theorem failed (hGood : S9TestGoodStatement) (hOpen : S10OpenStatement)
    (hShift : S10ShiftStatement) (hArcs : S10ArcsRStatement) (hB : S10BGeoStatement)
    (hW : S10ThreeWStatement) (hTrans : S10TransStatement) (h1 : T.H1) (h3 : T.H3) (h4 : T.H4)
    (hD : T.breaks = 3) {r s : ι} (hrs : T.BAdj r s) (hr : T.bitR r = true)
    (hs : T.bitR s = true) (d : Bool) (hf : ¬ (T.testR d r).Succeeds) :
    ∃ X, Strip.IsCycArc T.α X ∧ r ∈ X ∧ Even X.card ∧
      (∃ c, Even c ∧ S10ArcPos (dirRow d T.α) X r c) ∧
      (T.IsPosRun X ∨
        ((∀ q, T.BAdj s q → T.bitR q = true) ∧
          ∀ q, T.BAdj r q → q ≠ s → T.bitR q = false)) := by
  have hrα : r ∈ T.α := T.perm.mem_iff.mpr hrs.1
  have hnc := ((hGood ι T h1.odd h1.five).1 d r hrα hr).2
  obtain ⟨S, K, hF, -, hz⟩ := hOpen ι T (T.testR d r) h1 h3 h4 (isTest hD hrs hr hs d) hnc
    fun h ↦ hf ⟨hnc, h⟩
  have hzK : TV.z ∉ K := by
    intro h
    have := (Finset.mem_sdiff.mp (hF.bar.comp.2.1 h)).1
    simp [TestGraph.verts, Strip.testR] at this
  have hsh := hz hzK
  obtain ⟨hXα, hrX, -, hXe, hpos⟩ := hArcs ι T d r S K hrα hF hsh
  obtain ⟨hIβ, hI2, W, hV, hXW, hXI, hWI, hsW, hWo, hWα, hω, hor⟩ :=
    hW ι T d r s S K hF hsh hrs hr hs
  obtain ⟨-, -, hn, hp⟩ := (hB ι T (T.testR d r) S K hF).2.2.1 d r hrα rfl
  refine ⟨_, hXα, hrX, hXe, hpos, hTrans ι T _ W _ r s h1 h3 h4 hD hrs hr hs hV hXW hXI hWI hrX hsW
    hIβ hI2 hXα hXe hWα hWo hn hp ?_ hor⟩
  intro i j hij hi hj
  rw [(hShift ι T (T.testR d r) S K hF).1 i j hij hi hj, ne_eq, Bool.eq_iff_iff,
    hω i (T.perm.mem_iff.mpr hij.1) hi, hω j (T.perm.mem_iff.mpr hij.2.1) hj]

/-- **Proposition 10.3.** -/
theorem threeStatement (hBits : S9ThreeBitsStatement) (hGood : S9TestGoodStatement)
    (hFlow : S9TestFlowStatement) (hOpen : S10OpenStatement) (hShift : S10ShiftStatement)
    (hArcs : S10ArcsRStatement) (hB : S10BGeoStatement) (hW : S10ThreeWStatement)
    (hTrans : S10TransStatement) (hRun : S10BitRunStatement) (hPos : S10ArcPosStatement) :
    ThreeStatement := by
  intro ι _ T h1 _ h3 h4 hD
  obtain ⟨hsum, -, hcase⟩ := hBits ι T h1.odd
  obtain ⟨hd, hex⟩ := hcase hD
  have h5 := h1.five
  obtain ⟨r, s, hrs, hr, hs⟩ := hex (by omega)
  obtain ⟨hR1, hR2, hR3⟩ := hRun ι T h1.odd h1.five
  have hsα : s ∈ T.α := T.perm.mem_iff.mpr hrs.2.1
  obtain ⟨q, hsq, hqr⟩ := exists_other (T := T) (by omega) hsα r
  by_contra hcl
  have hfail : ∀ {r s : ι}, T.BAdj r s → T.bitR r = true → T.bitR s = true → ∀ d,
      ¬ (T.testR d r).Succeeds := fun hrs hr hs d h ↦
    hcl (hFlow ι T _ h1 h3 h4 (isTest hD hrs hr hs d) h)
  have key := fun {r s : ι} (hrs : T.BAdj r s) (hr : T.bitR r = true) (hs : T.bitR s = true) d ↦
    failed hGood hOpen hShift hArcs hB hW hTrans h1 h3 h4 hD hrs hr hs d (hfail hrs hr hs d)
  rcases hd with hd | hd
  · have hA : ∀ d, ∃ X, T.IsPosRun X ∧ Strip.IsCycArc T.α X ∧ r ∈ X ∧ Even X.card ∧
        ∃ c, Even c ∧ S10ArcPos (dirRow d T.α) X r c := by
      intro d
      obtain ⟨X, hXα, hrX, hXe, hpos, hX | ⟨hq, -⟩⟩ := key hrs hr hs d
      · exact ⟨X, hX, hXα, hrX, hXe, hpos⟩
      · exact absurd (hR2 hd r s q hrs hsq hr hs (hq q hsq)) hqr
    obtain ⟨X, hX, hXα, hrX, hXe, c, hc, hXc⟩ := hA true
    obtain ⟨X', hX', -, hrX', -, c', hc', hXc'⟩ := hA false
    obtain rfl : X = X' := hR1 X X' r hX hX' hrX hrX'
    simp only [dirRow, ↓reduceIte, Bool.false_eq_true] at hXc hXc'
    have hrev := ((hPos ι T.α X r T.nodup hXα).2.2 c hXc).2
    have harc : Strip.IsCycArc T.α.reverse X := by
      obtain ⟨-, k, hk, -⟩ := hXc'
      exact ⟨hXα.1, by simpa using hXα.2.1, k, hk⟩
    have heq := (hPos ι T.α.reverse X r (List.nodup_reverse.mpr T.nodup) harc).2.1 _ _ hrev hXc'
    have hlt := hXc.1
    obtain ⟨a, ha⟩ := hXe
    obtain ⟨b, hb⟩ := hc
    obtain ⟨e, he⟩ := hc'
    omega
  · have h0 : T.breaksOfBit false = 0 := by omega
    have hBB : ∀ {r s : ι}, T.BAdj r s → T.bitR r = true → T.bitR s = true →
        (∀ q, T.BAdj s q → T.bitR q = true) ∧ ∀ q, T.BAdj r q → q ≠ s → T.bitR q = false := by
      intro r s hrs hr hs
      obtain ⟨X, -, -, hXe, -, hX | h⟩ := key hrs hr hs true
      · exact absurd hXe (Nat.not_even_iff_odd.mpr (hR3 h0 X hX))
      · exact h
    have e1 := (hBB hrs hr hs).1 q hsq
    have e2 := (hBB hrs.symm hs hr).2 q hsq hqr
    rw [e1] at e2
    exact Bool.noConfusion e2

end S10Thr
end SignedPermutationSnarks
end GraphPuzzles
