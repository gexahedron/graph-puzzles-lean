module

public import GraphPuzzles.NineHalves.Cells
public import GraphPuzzles.NineHalves.S6ExpMain
public import GraphPuzzles.NineHalves.S4ShpMain
public import GraphPuzzles.NineHalves.S3TwoMain

@[expose] public section

/-! # On the far side of the minimal cut

An obstruction can be read on the shore disjoint from the chosen atom. This
shore must contain a hole and a matched full spoke. No marked edge, and no
edge incident with a hole, can leave it. This form packages the three rules
for where a hole may be left in Section 3. -/

namespace GraphPuzzles.NineHalves.Frame
open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] {F : Frame n} {X U : Finset (Vertex n)} {I : Finset (Fin n)}
  {w : Vertex n → Cell}

structure Trap (F : Frame n) (w : Vertex n → Cell) (X U : Finset (Vertex n)) : Prop where
  disj : Disjoint X U
  hole : ∃ v ∈ U, (w v).wt = 0
  matchSpoke : ∃ u, (false,u) ∈ U ∧ (true,u) ∈ U ∧ (w (false,u)).s = true
  lock : ∀ e : Edge n, e ∈ marking w ∨ (∃ i, (w (F.graph.endAt e i)).wt = 0) →
    (F.graph.endAt e 0 ∈ U ↔ F.graph.endAt e 1 ∈ U)

theorem Trap.rim (h : F.Trap w X U) (c : Bool) (u : Fin n)
    (hu : (w (c,u)).r = true ∨ (w (c,u)).wt = 0 ∨ (w (c,F.succ c u)).wt = 0) :
    (c,u) ∈ U ↔ (c,F.succ c u) ∈ U := by
  apply h.lock (.inl (c,u))
  rcases hu with hm | hl | hr
  · exact .inl (rim_mark.mpr hm)
  · exact .inr ⟨0,hl⟩
  · exact .inr ⟨1,hr⟩

theorem Trap.spoke (h : F.Trap w X U) (u : Fin n)
    (hu : (w (false,u)).s = true ∨ (w (false,u)).wt = 0 ∨ (w (true,u)).wt = 0) :
    (false,u) ∈ U ↔ (true,u) ∈ U := by
  apply h.lock (.inr u)
  rcases hu with hm | hl | hr
  · exact .inl (spoke_mark.mpr hm)
  · exact .inr ⟨0,hl⟩
  · exact .inr ⟨1,hr⟩

/-- If all full spokes on this shore are kept, its sum has absolute value at
most the number of split spokes. The sign of an absent endpoint is immaterial. -/
theorem sum_spokes {s : Vertex n → ℤ} (hs : IsSigning s)
    (ha : ∀ u, (false,u) ∈ U → (true,u) ∈ U → s (false,u) = -s (true,u)) :
    |∑ v ∈ U, s v| ≤ (F.spokeCut U : ℤ) := by
  let σ : Fin n → ℤ := fun i ↦ if (false,i) ∈ U then s (false,i) else -s (true,i)
  have hσ : IsSigning σ := by
    intro i
    dsimp [σ]
    split
    · exact hs _
    · rcases hs (true,i) with h | h <;> simp [h]
  have he : ∑ v ∈ U, s v = ∑ v ∈ U, rootSigning σ v := by
    apply Finset.sum_congr rfl
    rintro ⟨c,i⟩ h
    cases c
    · simp [rootSigning,σ,h]
    · by_cases hf : (false,i) ∈ U
      · simp [rootSigning,σ,hf,ha i hf h]
      · simp [rootSigning,σ,hf]
  rw [he]
  exact S3Two.abs_sum_le_spokeCut F hσ U

theorem IsRegion.trap (hR : F.IsRegion X I) (hw : F.Valid w) (h2 : (holes w).card = 2) :
    ∃ U, F.Trap w X U := by
  have hF := hR.counter
  have hn := hF.seven
  have hn' : 2 ≤ n := by omega
  let s : Vertex n → ℤ := fun v ↦ valSign (w v).z
  have ha : IsAlternating F.graph (marking w) s := hw.alt hn' h2
  obtain ⟨hb,hv⟩ := S6Exp.locExposedStatement1 n F hF _ _ ha
  obtain ⟨hc,hex⟩ := S3Arith.sgComplementStatement _ _ F.graph s 9 5 (by norm_num) hb.2.1
  obtain ⟨Z,hp,hz⟩ := hex (fun h ↦ hF.none ⟨s,ha.sign,h⟩)
  obtain ⟨-, -,hcut,hmiss,-⟩ :=
    S3Viol.sgViolatingStatement (S3Ineq.sgIneqStatement S3Arith.sgArithStatement)
      _ _ _ (S2Num.degree_graph F) hF.cyc _ _ ha Z hp hz
  have hl : ∀ e : Edge n, e ∈ marking w ∨ (∃ i, (w (F.graph.endAt e i)).wt = 0) →
      (F.graph.endAt e 0 ∈ Z ↔ F.graph.endAt e 1 ∈ Z) := by
    intro e he
    have hh : ¬ Crosses F.graph Z e := by
      intro hx
      rcases he with he | ⟨i,hi⟩
      · exact (hcut e hx).1 he
      · exact hmiss _ (by rw [hw.missed hn']; simp [holes,hi]) e hx i rfl
    unfold Crosses at hh
    tauto
  have hsub := S6Reg.locSubstantialStatement S4Shp.acSevenStatement
  have hchoice : ∃ U, Disjoint X U ∧ Violates F.graph 9 5 s U ∧ (U = Z ∨ U = Zᶜ) := by
    rcases (S6Spl.locLabelStatement hsub n F X I hR Z (hv Z hz).1).2 with hx | hx
    · exact ⟨Zᶜ,Finset.disjoint_left.mpr fun _ h h' ↦ (Finset.mem_compl.mp h') (hx h),
        (hc Z).2.mpr hz,.inr rfl⟩
    · exact ⟨Z,hx,hz,.inl rfl⟩
  obtain ⟨U,hd,hu,hu'⟩ := hchoice
  obtain ⟨hU,h1⟩ := hv U hu
  refine ⟨U,hd,?_,?_,?_⟩
  · obtain ⟨v,hv'⟩ := Finset.card_pos.mp (h1.symm ▸ Nat.one_pos)
    rw [hw.missed hn'] at hv'
    simp only [holes, Finset.mem_filter,Finset.mem_univ,true_and] at hv'
    exact ⟨v,hv'.2,hv'.1⟩
  · by_contra! hno
    have hi : |∑ v ∈ U, s v| ≤ (F.spokeCut U : ℤ) := sum_spokes ha.sign (by
      intro i h0 h1'
      exact ha.alt (.inr i) (fun h ↦ hno i h0 h1' (spoke_mark.mp h)))
    have he := (S2Five.preFivecutStatement n F hF.cyc hn U hU.1 hU.2.1).2.1.2
    rw [he] at hi
    unfold Violates at hu
    rw [hU.2.1] at hu
    omega
  · intro e he
    rcases hu' with rfl | rfl
    · exact hl e he
    · simpa only [Finset.mem_compl] using not_congr (hl e he)

/-- A counterexample must have a proper minimal shore. -/
theorem IsRegion.substantial (hR : F.IsRegion X I) : F.IsSubstantial X := by
  rcases hR.cases with h | ⟨-,rfl⟩
  · exact h.1
  have hn := hR.counter.seven
  obtain ⟨w, hw, h2⟩ := F.obtain_two (by omega) (by omega)
  obtain ⟨U,ht⟩ := hR.trap hw h2
  obtain ⟨v,hv,-⟩ := ht.hole
  exact False.elim (Finset.disjoint_left.mp ht.disj (Finset.mem_univ v) hv)

end GraphPuzzles.NineHalves.Frame
