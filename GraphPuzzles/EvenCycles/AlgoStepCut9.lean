module

public import GraphPuzzles.EvenCycles.AlgoStepCut8
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Lemma 3.1 step, part 9: gluing the returned cycles

For the parts `L = cutParts I`:

* Case 1 (`isCase1`: every `σ(H_k) = 0` and no cut edge is marked): the sub-instances are the
  graphs `B_k` (`openI`); the output is the union of the returned decompositions (`glue1`).
* Case 2: the sub-instances are the graphs `K_k` (`closedI`, mark of parity `s_k = σ(H_k)` and
  middle vertex `w = nmI I`); from each returned decomposition the two paths through `H_k`
  are read off (`trackOf`), extended by the two tracks of the mark on the cut edge at `b_k`
  (`pieceOf`); if the first paths have total parity `1`, the two paths of the first flexible
  piece `k₀` are exchanged (`flexIdx`); the output is the ring `L₁, L₂` and the remaining cycles
  (`glue2`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame Pres

open scoped BigOperators

/-! ### The programs -/

/-- The mark on the edge of `d`, as a chain (`edgeChain` read from the records). -/
def edgeChainI (I : Inst) (d : Dart ℕ) : List (F₂ × F₂ × ℕ) :=
  if mkI I d = true then
    (if kpI I d = 0 then [(0, 1, midI I d), (0, 1, nuI I (mateI I d))]
      else [(epI I d, epI I (mateI I d), nuI I (mateI I d))])
  else []

theorem edgeChainI_eq {I : Inst} (hok : FrameOK I) (d : Dart ℕ) :
    edgeChainI I d = edgeChain (frameI I) (presI I) d := by
  simp only [edgeChainI, edgeChain, frameI_mkd hok, frameI_mate hok]
  rfl

/-- Case 1: every `σ(H_k)` is `0` and no edge of the cut is marked. -/
def isCase1 (I : Inst) (L : List Part) : Bool :=
  L.all fun p => sgnPart I p == 0 && !mkI I p.2.2

/-- **The sub-instances.** -/
def subsOf (I : Inst) (L : List Part) : List Inst :=
  if isCase1 I L then L.map (openI I) else L.map fun p => closedI I p (sgnPart I p) (nmI I)

/-- The two paths through `H_k`. -/
def trackOf (I : Inst) (p : Part) (o : Out) : List (ℕ × F₂) × List (ℕ × F₂) × Out :=
  if sgnPart I p = 1 then ext1 o (nuI I p.2.1) (nuI I p.2.2) else ext0 o (nuI I p.2.1) (nmI I)

/-- The piece `k`: the two paths through `H_k` extended by the mark at `b_k`; `fl` exchanges
their parities. -/
def pieceOf (I : Inst) (p : Part) (o : Out) (fl : Bool) : List (ℕ × F₂) × List (ℕ × F₂) × Out :=
  if fl then
    (if mkI I p.2.2 = true then
      ((trackOf I p o).1 ++ chainSteps (nuI I p.2.2) (flipFirst (edgeChainI I p.2.2)),
        (trackOf I p o).2.1 ++
          chainSteps (nuI I p.2.2) (chainSwap (flipFirst (edgeChainI I p.2.2))),
        (trackOf I p o).2.2)
    else
      ((trackOf I p o).2.1 ++ chainSteps (nuI I p.2.2) (edgeChainI I p.2.2),
        (trackOf I p o).1 ++ chainSteps (nuI I p.2.2) (chainSwap (edgeChainI I p.2.2)),
        (trackOf I p o).2.2))
  else
    ((trackOf I p o).1 ++ chainSteps (nuI I p.2.2) (edgeChainI I p.2.2),
      (trackOf I p o).2.1 ++ chainSteps (nuI I p.2.2) (chainSwap (edgeChainI I p.2.2)),
      (trackOf I p o).2.2)

/-- The first flexible part (`σ(H_k) = 1` or a marked cut edge). -/
def flexIdx (I : Inst) (L : List Part) : ℕ :=
  L.findIdx fun p => sgnPart I p == 1 || mkI I p.2.2

/-- The parity of the first paths. -/
def firstPar (I : Inst) (L : List Part) (outs : List Out) : F₂ :=
  ((List.range L.length).map fun k =>
    ((pieceOf I (L.getD k dfltP) (outs.getD k []) false).1.map Prod.snd).sum).sum

/-- Whether the piece `k` is flipped. -/
def flipAt (I : Inst) (L : List Part) (outs : List Out) (k : ℕ) : Bool :=
  decide (firstPar I L outs = 1) && decide (k = flexIdx I L)

/-- **Case 2: the ring.** -/
def glue2 (I : Inst) (L : List Part) (outs : List Out) : Out :=
  ((List.range L.length).flatMap fun k =>
      (pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).1) ::
    ((List.range L.length).flatMap fun k =>
      (pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).2.1) ::
    (List.range L.length).flatMap fun k =>
      (pieceOf I (L.getD k dfltP) (outs.getD k []) (flipAt I L outs k)).2.2

/-- **Case 1: the union.** -/
def glue1 (L : List Part) (outs : List Out) : Out :=
  (List.range L.length).flatMap fun k => outs.getD k []

/-- **The output of the step.** -/
def glue (I : Inst) (L : List Part) (outs : List Out) : Out :=
  if isCase1 I L then glue1 L outs else glue2 I L outs

/-! ### Sums over lists -/

theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n,
      Finset.sum_range_succ]; simp

theorem sum_map_getD {α M : Type*} [AddCommMonoid M] (f : α → M) (d : α) :
    ∀ L : List α, (L.map f).sum = ∑ k ∈ Finset.range L.length, f (L.getD k d)
  | [] => by simp
  | x :: L => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', sum_map_getD f d L]
    simp [add_comm]

theorem edges_flat (rs : ℕ → List (SCycle ℕ)) :
    ∀ j, (((List.range j).flatMap rs).map SCycle.edges).sum =
      ∑ k ∈ Finset.range j, ((rs k).map SCycle.edges).sum
  | 0 => by simp
  | j + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, edges_flat rs j,
      Finset.sum_range_succ]
    simp

theorem mem_of_getD {α : Type*} {L : List α} {d : α} {k : ℕ} (hk : k < L.length) :
    L.getD k d ∈ L := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

theorem exists_getD {α : Type*} {L : List α} {d x : α} (hx : x ∈ L) :
    ∃ k < L.length, L.getD k d = x := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]⟩

/-! ### The context -/

section Ctx

variable {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) (h3 : ¬ (frameI I).ThreeEC)

include hI hcub h3 in
theorem inv_cutParts : Inv I (cutParts I) := (cutParts_spec hI hcub h3).1

include hI hcub h3 in
theorem partHyp_k {k : ℕ} (hk : k < (cutParts I).length) :
    (frameI I).PartHyp (pXp I ((cutParts I).getD k dfltP)) ((cutParts I).getD k dfltP).2.1
      ((cutParts I).getD k dfltP).2.2 :=
  (inv_cutParts hI hcub h3).partHyp hcub hI.2.2.1 hk

include hI hcub h3 in
theorem con_k {k : ℕ} (hk : k < (cutParts I).length) :
    ∀ Y ⊆ pXp I ((cutParts I).getD k dfltP), Y.Nonempty → Y ≠ pXp I ((cutParts I).getD k dfltP) →
      ((frameI I).openCut Y ((cutParts I).getD k dfltP).2.1
        ((cutParts I).getD k dfltP).2.2).Nonempty :=
  fun _ hY hne hYX => (inv_cutParts hI hcub h3).open_conn hI.2.1 hI.2.2.1 hk hY hne hYX

include hI hcub h3 in
theorem br_k {k : ℕ} (hk : k < (cutParts I).length) :
    ∀ Y ⊆ pXp I ((cutParts I).getD k dfltP),
      ((frameI I).openCut Y ((cutParts I).getD k dfltP).2.1
        ((cutParts I).getD k dfltP).2.2).card ≠ 1 :=
  (cutParts_spec hI hcub h3).2 k hk

end Ctx

/-! ### One piece -/

section Piece

variable {I : Inst} (hI : ValidI I) {p : Part} (h : (frameI I).PartHyp (pXp I p) p.2.1 p.2.2)

include hI h in
theorem nu_ab_ne : nuI I p.2.1 ≠ nuI I p.2.2 := by
  intro e
  have hP := hI.2.2.2.1
  rcases (hP.ν_eq _ _ (h.sub h.a_mem) (h.sub h.b_mem)).mp e with e' | ⟨e', -, -⟩
  · exact h.ab e'
  · exact h.a_out (e' ▸ h.b_mem)

include hI h in
theorem fresh_partH : ¬ VMem (nmI I) (partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2) := by
  have hw := fresh_nmI hI.1
  intro hvm
  rcases vmem_partH hvm with he | he | ⟨d, hd, hown⟩
  · exact (hw _ (h.sub h.a_mem)).1 he
  · exact (hw _ (h.sub h.b_mem)).1 he
  · have hdv := h.sub hd.1
    rcases hown with he | ⟨-, -, he⟩ | ⟨-, he⟩
    · exact (hw d hdv).1 he
    · exact (hw d hdv).2 he
    · exact (hw _ ((frameI I).mate_vs _ hdv)).1 he

include hI h in
/-- **The two paths through `H_k`** read off from a correct output for `K_k`. -/
theorem track_of {o : Out} (ho : GoodI (closedI I p (sgnPart I p) (nmI I)) o) :
    Track (partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2) (nuI I p.2.1) (nuI I p.2.2)
      (trackOf I p o).1 (trackOf I p o).2.1 (trackOf I p o).2.2 := by
  obtain ⟨cs, rfl, hE⟩ := ho
  rw [HHI_closedI hI h, HH_closedPart h, HH_openPart h] at hE
  set s := sgnPart I p
  have hmA := closedPart_mkd_a h
  have hmB := closedPart_mkd_b h
  have hmtA := closedPart_mate_a h
  have hmtB := closedPart_mate_b h
  have hba : p.2.2 ≠ p.2.1 := Ne.symm h.ab
  by_cases hs : s = 1
  · have e1 : hm (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s (nmI I)) p.2.1 =
        (s(nuI I p.2.1, nuI I p.2.2), 0) ::ₘ 0 := by
      simp only [hm, hmA, ite_true, closedPres, true_or, hs, one_ne_zero, ite_false, hmtA]; rfl
    have e2 : hm (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s (nmI I)) p.2.2 =
        (s(nuI I p.2.1, nuI I p.2.2), 1) ::ₘ 0 := by
      simp only [hm, hmB, ite_true, closedPres, or_true, hs, one_ne_zero, ite_false, hmtB, hba]
      rw [Sym2.eq_swap]; rfl
    rw [e1, e2] at hE
    have : partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2 + (s(nuI I p.2.1, nuI I p.2.2), 0) ::ₘ 0 +
        (s(nuI I p.2.1, nuI I p.2.2), 1) ::ₘ 0 = (s(nuI I p.2.1, nuI I p.2.2), 0) ::ₘ
          (s(nuI I p.2.1, nuI I p.2.2), 1) ::ₘ partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2 := by
      mabel
    rw [this] at hE
    have := ext1_spec (nu_ab_ne hI h) hE
    simp only [trackOf, show sgnPart I p = 1 from hs, ite_true]
    exact this
  · have hs0 : s = 0 := by
      have : ∀ x : F₂, x ≠ 1 → x = 0 := by decide
      exact this s hs
    have e1 : hm (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s (nmI I)) p.2.1 =
        (s(nuI I p.2.1, nmI I), 0) ::ₘ (s(nuI I p.2.1, nmI I), 1) ::ₘ 0 := by
      simp only [hm, hmA, ite_true, closedPres, true_or, hs0]; rfl
    have e2 : hm (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s (nmI I)) p.2.2 =
        (s(nmI I, nuI I p.2.2), 0) ::ₘ (s(nmI I, nuI I p.2.2), 1) ::ₘ 0 := by
      simp only [hm, hmB, ite_true, closedPres, or_true, hs0, digon]
      rw [Sym2.eq_swap]; rfl
    rw [e1, e2] at hE
    have : partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2 +
        (s(nuI I p.2.1, nmI I), 0) ::ₘ (s(nuI I p.2.1, nmI I), 1) ::ₘ 0 +
        (s(nmI I, nuI I p.2.2), 0) ::ₘ (s(nmI I, nuI I p.2.2), 1) ::ₘ 0 =
        (s(nuI I p.2.1, nmI I), 0) ::ₘ (s(nuI I p.2.1, nmI I), 1) ::ₘ (s(nmI I, nuI I p.2.2), 0) ::ₘ
          (s(nmI I, nuI I p.2.2), 1) ::ₘ partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2 := by
      mabel
    rw [this] at hE
    have hAw : nuI I p.2.1 ≠ nmI I := fun e => (fresh_nmI hI.1 _ (h.sub h.a_mem)).1 e.symm
    have := ext0_spec (nu_ab_ne hI h) hAw (fresh_partH hI h) hE
    simp only [trackOf, show sgnPart I p ≠ 1 from hs, ite_false]
    exact this

include hI h in
/-- **The piece**: the paths extended by the mark at `b_k`, flipped or not. -/
theorem track_piece {o : Out} (ho : GoodI (closedI I p (sgnPart I p) (nmI I)) o) (fl : Bool)
    (hfl : fl = true → (sgnPart I p = 1 ∨ mkI I p.2.2 = true)) :
    Track (partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2 +
        chainFrom ((presI I).ν p.2.2) (edgeChain (frameI I) (presI I) p.2.2))
      ((presI I).ν p.2.1) ((presI I).ν ((frameI I).mate p.2.2)) (pieceOf I p o fl).1
      (pieceOf I p o fl).2.1 (pieceOf I p o fl).2.2 := by
  have hok := hI.1
  have hP := hI.2.2.2.1
  have hT := track_of hI h ho
  have hbv : p.2.2.1 ∈ (frameI I).vs := h.sub h.b_mem
  have hnd : ((presI I).ν p.2.2 :: chainTail (edgeChain (frameI I) (presI I) p.2.2)).Nodup :=
    nodes_nodup hP hbv h.b_nd
  have hend : chainEnd (nuI I p.2.2) (edgeChain (frameI I) (presI I) p.2.2) =
      nuI I ((frameI I).mate p.2.2) := chainEnd_edgeChain hP hbv h.b_nd
  have hdis : ∀ (Q : List (ℕ × F₂)), (∀ v ∈ Q.map Prod.fst, VMem v
      (partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2)) →
      ∀ v ∈ chainTail (edgeChain (frameI I) (presI I) p.2.2), v ∉ Q.map Prod.fst :=
    fun Q hQ v hv hvQ => chain_avoids hP h hv (hQ v hvQ)
  have hE := edgeChainI_eq hok p.2.2
  cases fl with
  | false =>
    simp only [pieceOf, Bool.false_eq_true, ite_false, hE]
    have := hT.extend (edgeChain (frameI I) (presI I) p.2.2) hnd (hdis _ fun v hv => hT.verts₁ hv)
      (hdis _ fun v hv => hT.verts₂ hv)
    rw [hend] at this
    exact this
  | true =>
    by_cases hmk : mkI I p.2.2 = true
    · simp only [pieceOf, ite_true, hmk, hE]
      have := hT.extend (flipFirst (edgeChain (frameI I) (presI I) p.2.2))
        (by rw [chainTail_flipFirst]; exact hnd)
        (by rw [chainTail_flipFirst]; exact hdis _ fun v hv => hT.verts₁ hv)
        (by rw [chainTail_flipFirst]; exact hdis _ fun v hv => hT.verts₂ hv)
      rw [chainEnd_flipFirst, hend, chainFrom_flipFirst] at this
      exact this
    · simp only [pieceOf, ite_true, hmk, hE, Bool.false_eq_true, ite_false]
      have := hT.swap.extend (edgeChain (frameI I) (presI I) p.2.2) hnd
        (hdis _ fun v hv => hT.verts₂ hv) (hdis _ fun v hv => hT.verts₁ hv)
      rw [hend] at this
      exact this

include hI h in
/-- **Flipping a flexible piece changes the parity of its first path.** -/
theorem par_flip {o : Out} (ho : GoodI (closedI I p (sgnPart I p) (nmI I)) o)
    (hfl : sgnPart I p = 1 ∨ mkI I p.2.2 = true) :
    ((pieceOf I p o true).1.map Prod.snd).sum = ((pieceOf I p o false).1.map Prod.snd).sum + 1 := by
  have hok := hI.1
  have hP := hI.2.2.2.1
  have hE := edgeChainI_eq hok p.2.2
  by_cases hmk : mkI I p.2.2 = true
  · simp only [pieceOf, ite_true, hmk, Bool.false_eq_true, ite_false, List.map_append,
      List.sum_append, chainSteps_snd_sum, hE]
    have hmk' : (frameI I).mkd p.2.2 = true := by rw [frameI_mkd hok]; exact hmk
    have hbv : p.2.2.1 ∈ (frameI I).vs := h.sub h.b_mem
    by_cases hk : (presI I).kp p.2.2 = 0
    · simp only [edgeChain, hmk', ite_true, hk]
      rw [chainFirst_flipFirst]; ring
    · have hk1 : (presI I).kp p.2.2 = 1 := by
        have : (presI I).kp p.2.2 = 0 ∨ (presI I).kp p.2.2 = 1 := by
          have : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
          exact this _
        exact this.resolve_left hk
      simp only [edgeChain, hmk', ite_true, hk, ite_false]
      rw [chainFirst_flipFirst, hP.ε_mate _ hbv hmk' hk1]
      ring
  · have hs : sgnPart I p = 1 := hfl.resolve_right hmk
    have hmk' : mkI I p.2.2 = false := by simpa using hmk
    have hL : edgeChainI I p.2.2 = [] := by simp [edgeChainI, hmk']
    simp only [pieceOf, ite_true, hmk', Bool.false_eq_true, ite_false, hL, chainSteps, chainSwap,
      List.map_nil, List.append_nil]
    have hsg := (track_of hI h ho).sgn
    rw [← sgnPart_eq hok, hs] at hsg
    linear_combination (norm := f2norm) hsg

end Piece

end GraphPuzzles.EvenCycles.Algo.StepCut
