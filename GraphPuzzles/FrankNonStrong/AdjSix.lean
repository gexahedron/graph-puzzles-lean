module

public import GraphPuzzles.FrankNonStrong.AdjCriterion

@[expose] public section

/-!
# Six terminals: Lemmas 3.2 and 3.3
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Adj

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation FrankPermutation.FMarks

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- Restoring `t`, where only the new terminal `d` gets a new colour. -/
theorem restore1 {S : Finset V} {c : E → Fin 3} {t : V} {a b d : E} (hc : IsShoreColouring G S c)
    (ht : Star G t a b d) (hd : ¬ Meets G S d) (hab : c a ≠ c b) {x : Fin 3} (ha : x ≠ c a)
    (hb : x ≠ c b) : IsShoreColouring G (insert t S) (Function.update c d x) := by
  refine restore hc ht (fun f hf ↦ Function.update_of_ne (fun h ↦ hd (by rw [← h]; exact hf)) _ _) ?_ fun f hf ↦ ?_
  · rw [Function.update_of_ne ht.ad, Function.update_of_ne ht.bd, Function.update_self]
    exact ⟨hab, ha.symm, hb.symm⟩
  · have h1 : f ≠ d := fun h ↦ hf (by rw [h]; exact meets_of_at ht.atD (Finset.mem_insert_self _ _))
    rw [Function.update_of_ne h1]
    exact hc.2 f fun h ↦ hf (h.imp (Finset.mem_insert_of_mem ·) (Finset.mem_insert_of_mem ·))

/-- The two shores of the section "Six terminals" and their terminals. -/
structure Six (G : LoopMultigraph V E) (u v p r : V) (e eP eQ eR eS eA eB eC eD : E) : Prop where
  starP : Star G p eA eB eP
  starR : Star G r eC eD eR
  nodup : [eA, eB, eQ, eS, eC, eD].Nodup
  ports : ports G ({p, u, v, r} : Finset V)ᶜ = [eA, eB, eQ, eS, eC, eD].toFinset
  nodup' : [eA, eB, eQ, eS, eR].Nodup
  ports' : FiveFlowOddness.ports G ({p, u, v} : Finset V)ᶜ = [eA, eB, eQ, eS, eR].toFinset
  insR : insert r ({p, u, v, r} : Finset V)ᶜ = ({p, u, v} : Finset V)ᶜ
  insP : insert p ({p, u, v} : Finset V)ᶜ = ({u, v} : Finset V)ᶜ
  insV : insert v ({p, u, v} : Finset V)ᶜ = ({u, p} : Finset V)ᶜ
  outR : ¬ Meets G ({p, u, v, r} : Finset V)ᶜ eR
  outP : ¬ Meets G ({p, u, v, r} : Finset V)ᶜ eP
  outP' : ¬ Meets G ({p, u, v} : Finset V)ᶜ eP
  outE : ¬ Meets G ({p, u, v} : Finset V)ᶜ e

variable {e : E} {u v p q r s : V} {eP eQ eR eS eA eB eC eD : E}

theorem six (hb : SnarkBasicStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD) :
    Six G u v p r e eP eQ eR eS eA eB eC eD := by
  have hN := h.nbhd
  have hF := Nbhd.facts hCr hG hN
  have hU := Nbhd.starU hG hN
  have hV := Nbhd.starV hG hN
  have huv := joins_ne hG.simple hN.mid
  have hP := star_of (hG.cubic p) h.atA h.atB (at_right hN.up) h.neAB h.neAP h.neBP
  have hR := star_of (hG.cubic r) h.atC h.atD (at_right hN.vr) h.neCD h.neCR h.neDR
  have hp := hF.up.symm
  have hp' := hF.vp.symm
  have key : ∀ T : Finset V, ∀ f, Crosses G T f → ∃ w ∈ T, AtVertex G f w := fun T f hf ↦ by
    rcases hf with ⟨h1, -⟩ | ⟨-, h1⟩
    exacts [⟨_, h1, 0, rfl⟩, ⟨_, h1, 1, rfl⟩]
  have c4 : ({p, u, v, r} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hp, hp', hF.pr]),
      Finset.card_insert_of_notMem (by simp [huv, hF.ur]),
      Finset.card_insert_of_notMem (by simp [hF.vr]), Finset.card_singleton]
  have c3 : ({p, u, v} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hp, hp']),
      Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  have n4 := small_cut hb hG (S := {p, u, v, r}) ⟨p, by simp⟩ (by omega)
  have n3 := small_cut hb hG (S := {p, u, v}) ⟨p, by simp⟩ (by omega)
  rw [c4] at n4
  rw [c3] at n3
  have h6 := ports_eq (G := G) (S := {p, u, v, r}) (L := [eA, eB, eQ, eS, eC, eD]) (fun f hf ↦ by
    have h1 : f ≠ e := by rintro rfl; rw [crosses_joins hN.mid] at hf; simp at hf
    have h2 : f ≠ eP := by rintro rfl; rw [crosses_joins hN.up] at hf; simp at hf
    have h3 : f ≠ eR := by rintro rfl; rw [crosses_joins hN.vr] at hf; simp at hf
    obtain ⟨w, hw, hfw⟩ := key _ f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with rfl | rfl | rfl | rfl
    · rcases hP.only f hfw with h | h | h <;> simp_all
    · rcases hU.only f hfw with h | h | h <;> simp_all
    · rcases hV.only f hfw with h | h | h <;> simp_all
    · rcases hR.only f hfw with h | h | h <;> simp_all) (by simpa using n4)
  have h5 := ports_eq (G := G) (S := {p, u, v}) (L := [eA, eB, eQ, eS, eR]) (fun f hf ↦ by
    have h1 : f ≠ e := by rintro rfl; rw [crosses_joins hN.mid] at hf; simp at hf
    have h2 : f ≠ eP := by rintro rfl; rw [crosses_joins hN.up] at hf; simp at hf
    obtain ⟨w, hw, hfw⟩ := key _ f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with rfl | rfl | rfl
    · rcases hP.only f hfw with h | h | h <;> simp_all
    · rcases hU.only f hfw with h | h | h <;> simp_all
    · rcases hV.only f hfw with h | h | h <;> simp_all) (by simpa using n3)
  refine ⟨hP, hR, h6.1, (ports_compl _).trans h6.2, h5.1, (ports_compl _).trans h5.2, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton, not_or]
    constructor
    · rintro (rfl | h)
      exacts [⟨hF.pr.symm, hF.ur.symm, hF.vr.symm⟩, ⟨h.1, h.2.1, h.2.2.1⟩]
    · intro h
      by_cases hx : x = r
      exacts [.inl hx, .inr ⟨h.1, h.2.1, h.2.2, hx⟩]
  · ext x
    simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton, not_or]
    constructor
    · rintro (rfl | h)
      exacts [⟨hp, hp'⟩, h.2]
    · intro h
      by_cases hx : x = p
      exacts [.inl hx, .inr ⟨hx, h⟩]
  · ext x
    simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton, not_or]
    constructor
    · rintro (rfl | h)
      exacts [⟨huv.symm, hF.vp⟩, ⟨h.2.1, h.1⟩]
    · intro h
      by_cases hx : x = v
      exacts [.inl hx, .inr ⟨h.2, h.1, hx⟩]
  · rw [meets_joins hN.vr]; simp
  · rw [meets_joins hN.up]; simp
  · rw [meets_joins hN.up]; simp
  · rw [meets_joins hN.mid]; simp

theorem card_filter_five {a b c d f : E} (h : [a, b, c, d, f].Nodup) (col : E → Fin 3) (k : Fin 3) :
    ([a, b, c, d, f].toFinset.filter fun e ↦ col e = k).card =
      (if col a = k then 1 else 0) + (if col b = k then 1 else 0) + (if col c = k then 1 else 0) +
        (if col d = k then 1 else 0) + (if col f = k then 1 else 0) := by
  rw [Finset.card_filter, List.sum_toFinset _ h]
  simp [add_assoc]

theorem parity_five : ∀ x y z w : Fin 3, (∀ k : Fin 3,
    ((if x = k then 1 else 0) + (if x = k then 1 else 0) + (if y = k then 1 else 0) +
        (if z = k then 1 else 0) + (if w = k then 1 else 0)) % 2 =
    ((if x = 0 then 1 else 0) + (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) +
        (if z = 0 then 1 else 0) + (if w = 0 then 1 else 0)) % 2) → w ≠ z := by
  decide

theorem exists_third (x y : Fin 3) : ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by revert x y; decide

/-- **Lemma 3.2** (`adj:restriction`). -/
theorem restriction_core (hb : SnarkBasicStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) : RestrictionStatement.{u, v} := by
  intro V E _ _ _ _ G hG e u v p q r s eP eQ eR eS eA eB eC eD h c hc hcd
  have hN := h.nbhd
  have hS := six hb hCr hG h
  have hF := Nbhd.facts hCr hG hN
  obtain ⟨t, htC, htD⟩ := exists_third (c eC) (c eD)
  have h1 := restore1 hc hS.starR hS.outR hcd htC htD
  rw [hS.insR] at h1
  have hn := hS.nodup'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨-, -, -, nAR⟩, ⟨-, -, nBR⟩, ⟨-, nQR⟩, nSR, -⟩ := hn
  have hpar := hPa V E G _ _ hG.cubic hG.simple h1
  simp only [hS.ports', card_filter_five hS.nodup', Function.update_self,
    Function.update_of_ne nAR, Function.update_of_ne nBR, Function.update_of_ne nQR,
    Function.update_of_ne nSR] at hpar
  have hAB : c eA ≠ c eB := by
    intro hAB
    have h2 := parity_five (c eA) (c eQ) (c eS) t (fun k ↦ by
      have := (hpar k).trans (hpar 0).symm
      rw [← hAB] at this
      exact this)
    have hV := (Nbhd.starV hG hN).rot
    obtain ⟨x, hx1, hx2⟩ := exists_third (Function.update c eR t eR) (Function.update c eR t eS)
    have h3 := restore1 h1 hV hS.outE
      (by rw [Function.update_self, Function.update_of_ne nSR]; exact h2) hx1 hx2
    rw [hS.insV] at h3
    exact h.nonCritical ((critical_iff hr hG hN.up).2 ⟨_, h3⟩)
  obtain ⟨x, hx1, hx2⟩ := exists_third (c eA) (c eB)
  have h3 := restore1 h1 hS.starP hS.outP' (x := x)
    (by rw [Function.update_of_ne nAR, Function.update_of_ne nBR]; exact hAB)
    (by rw [Function.update_of_ne nAR]; exact hx1) (by rw [Function.update_of_ne nBR]; exact hx2)
  rw [hS.insP] at h3
  have h4 := (((hCr V E G hG e u v p q r s eP eQ eR eS hN).2 h.critical).1 _ h3).1
  rw [Function.update_self, Function.update_of_ne hN.nePQ.symm, Function.update_of_ne nQR] at h4
  rw [← h4]
  exact ⟨hAB, hx1.symm, hx2.symm⟩

/-! ### Lemma 3.3 -/

theorem mem_six {N : Finset V} {X Y i : Fin 3} {c : E → Fin 3} :
    c ∈ sixClass G N eA eB eQ eS eC eD X Y i ↔ IsShoreColouring G N c ∧ c eQ = X ∧ c eS = X ∧
      c eA = Y ∧ c eB = Y ∧ c eC = i ∧ c eD = i := by
  simp [sixClass]

theorem kempe_colour {S : Finset V} {c : E → Fin 3} {a b : Fin 3} {f g : E}
    (h : SameKempe G S c a b f g) (hne : g ≠ f) : c g = a ∨ c g = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, -, -, h, -⟩
  exacts [absurd h.symm (Ne.symm hne), h]

theorem swap_facts : ∀ X i Y : Fin 3, i ≠ X → (Y ≠ X → Equiv.swap X i Y = Y ∨ Equiv.swap X i Y = X) ∧
    ((Y = X ∨ Y = i) → Equiv.swap X i Y ≠ Y) := by decide

/-- The terminals of `N`. -/
theorem Six.mem (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {f : E} :
    f ∈ FiveFlowOddness.ports G ({p, u, v, r} : Finset V)ᶜ ↔
      f = eA ∨ f = eB ∨ f = eQ ∨ f = eS ∨ f = eC ∨ f = eD := by
  rw [hS.ports]; simp

/-- The path of `c` ends at `d`. -/
theorem path_cd (hRe : RestrictionStatement.{u, v}) (hK : KempeStatement.{u, v}) (hG : IsSnark G)
    (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {X Y i j : Fin 3} (hXY : X ≠ Y) (hXi : X ≠ i)
    (hj : j = X ∨ j = i) {c : E → Fin 3}
    (hc : c ∈ sixClass G ({p, u, v, r} : Finset V)ᶜ eA eB eQ eS eC eD X Y j) :
    SameKempe G ({p, u, v, r} : Finset V)ᶜ c X i eC eD := by
  obtain ⟨hc, hQ, -, hA, hB, hC, hD⟩ := mem_six.1 hc
  obtain ⟨-, h1, h2⟩ := hK V E G _ c X i hG.cubic hG.simple hc hXi
  have pC := hS.mem.2 (.inr (.inr (.inr (.inr (.inl rfl)))))
  have pD := hS.mem.2 (.inr (.inr (.inr (.inr (.inr rfl)))))
  obtain ⟨f, ⟨hf, hfC, hCf⟩, -⟩ := h1 eC pC (by rw [hC]; exact hj)
  by_cases hfD : f = eD
  · rwa [hfD] at hCf
  exfalso
  obtain ⟨hs, -, -, h3⟩ := h2 eC
  obtain ⟨h4, h5, h6⟩ := h3 f pC hf hfC hCf
  have hn := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨nAB, nAQ, nAS, nAC, -⟩, ⟨nBQ, nBS, nBC, -⟩, ⟨nQS, nQC, -⟩, -, nCD, -⟩ := hn
  have h7 := hRe V E G hG e u v p q r s eP eQ eR eS eA eB eC eD h _ hs (by
    rw [h4, h6 eD pD (Ne.symm nCD) (Ne.symm hfD), hC, hD]
    exact (swap_facts X i j hXi.symm).2 hj)
  have pA := hS.mem.2 (.inl rfl)
  have pB := hS.mem.2 (.inr (.inl rfl))
  have pQ := hS.mem.2 (.inr (.inr (.inl rfl)))
  have h8 := (swap_facts X i Y hXi.symm).1 hXY.symm
  rcases hS.mem.1 hf with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h5, h6 eB pB nBC (Ne.symm nAB), h6 eQ pQ nQC (Ne.symm nAQ), hA, hB, hQ] at h7
    exact h8.elim h7.1 h7.2.1
  · rw [h5, h6 eA pA nAC nAB, h6 eQ pQ nQC (Ne.symm nBQ), hA, hB, hQ] at h7
    exact h8.elim (fun h ↦ h7.1 h.symm) h7.2.2
  · rw [h6 eA pA nAC nAQ, h6 eB pB nBC nBQ, hA, hB] at h7
    exact h7.1 rfl
  · rw [h6 eA pA nAC nAS, h6 eB pB nBC nBS, hA, hB] at h7
    exact h7.1 rfl
  · exact hfC rfl
  · exact hfD rfl

/-- Switching the path from `c` to `d`. -/
theorem switch_mem (hK : KempeStatement.{u, v}) (hG : IsSnark G)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {X Y a b j : Fin 3} (hab : a ≠ b)
    {c : E → Fin 3} (hc : c ∈ sixClass G ({p, u, v, r} : Finset V)ᶜ eA eB eQ eS eC eD X Y j)
    (hp : SameKempe G ({p, u, v, r} : Finset V)ᶜ c a b eC eD) :
    switchAt G ({p, u, v, r} : Finset V)ᶜ c a b eC ∈
      sixClass G ({p, u, v, r} : Finset V)ᶜ eA eB eQ eS eC eD X Y (Equiv.swap a b j) := by
  obtain ⟨hc, hQ, hS', hA, hB, hC, hD⟩ := mem_six.1 hc
  obtain ⟨-, -, h2⟩ := hK V E G _ c a b hG.cubic hG.simple hc hab
  obtain ⟨hs, -, -, h3⟩ := h2 eC
  have hn := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨-, -, -, nAC, nAD⟩, ⟨-, -, nBC, nBD⟩, ⟨-, nQC, nQD⟩, ⟨nSC, nSD⟩, nCD, -⟩ := hn
  obtain ⟨h4, h5, h6⟩ := h3 eD (hS.mem.2 (by simp)) (hS.mem.2 (by simp)) (Ne.symm nCD) hp
  exact mem_six.2 ⟨hs, by rw [h6 eQ (hS.mem.2 (by simp)) nQC nQD, hQ],
    by rw [h6 eS (hS.mem.2 (by simp)) nSC nSD, hS'],
    by rw [h6 eA (hS.mem.2 (by simp)) nAC nAD, hA],
    by rw [h6 eB (hS.mem.2 (by simp)) nBC nBD, hB], by rw [h4, hC], by rw [h5, hD]⟩

/-- If the colouring is not crossing, a `YZ`-path joins `c` and `d`. -/
theorem path_noncross (hK : KempeStatement.{u, v}) (hG : IsSnark G)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {X Y Z j : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) (hj : j = Y ∨ j = Z) {c : E → Fin 3}
    (hc : c ∈ sixClass G ({p, u, v, r} : Finset V)ᶜ eA eB eQ eS eC eD X Y j)
    (hnc : ¬ IsCrossing G ({p, u, v, r} : Finset V)ᶜ eA eB eC eD Y Z c) :
    SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eC eD := by
  obtain ⟨hc, hQ, hS', hA, hB, hC, hD⟩ := mem_six.1 hc
  obtain ⟨hsym, h1, -⟩ := hK V E G _ c Y Z hG.cubic hG.simple hc hYZ
  have hn := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨nAB, -, -, nAC, nAD⟩, ⟨-, -, nBC, nBD⟩, -, -, nCD, -⟩ := hn
  have pA := hS.mem.2 (.inl rfl)
  have pB := hS.mem.2 (.inr (.inl rfl))
  have pC := hS.mem.2 (.inr (.inr (.inr (.inr (.inl rfl)))))
  have pD := hS.mem.2 (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hX : ∀ {f g : E}, SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z f g → g ≠ f → c g ≠ X :=
    fun h1 h2 h3 ↦ by
      rcases kempe_colour h1 h2 with h | h
      exacts [hXY (h3.symm.trans h), hXZ (h3.symm.trans h)]
  obtain ⟨f, ⟨hf, hfC, hCf⟩, huC⟩ := h1 eC pC (by rw [hC]; exact hj)
  rcases hS.mem.1 hf with h | h | h | h | h | h
  · subst h
    obtain ⟨g, ⟨hg, hgB, hBg⟩, -⟩ := h1 eB pB (.inl hB)
    have hA' : ∀ y, (y ∈ ports G ({p, u, v, r} : Finset V)ᶜ ∧ y ≠ f ∧
        SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z f y) → eC = y := fun y hy ↦
      (h1 f pA (.inl hA)).unique ⟨pC, Ne.symm nAC, hsym _ _ hCf⟩ hy
    rcases hS.mem.1 hg with h | h | h | h | h | h
    · subst h; exact absurd (hA' _ ⟨pB, Ne.symm nAB, hsym _ _ hBg⟩) (Ne.symm nBC)
    · exact absurd h hgB
    · exact absurd (h ▸ hQ) (hX hBg hgB)
    · exact absurd (h ▸ hS') (hX hBg hgB)
    · subst h; exact absurd (huC eB ⟨pB, nBC, hsym _ _ hBg⟩) (Ne.symm nAB)
    · subst h; exact absurd (.inl ⟨hsym _ _ hCf, hBg⟩) hnc
  · subst h
    obtain ⟨g, ⟨hg, hgA, hAg⟩, -⟩ := h1 eA pA (.inl hA)
    have hB' : ∀ y, (y ∈ ports G ({p, u, v, r} : Finset V)ᶜ ∧ y ≠ f ∧
        SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z f y) → eC = y := fun y hy ↦
      (h1 f pB (.inl hB)).unique ⟨pC, Ne.symm nBC, hsym _ _ hCf⟩ hy
    rcases hS.mem.1 hg with h | h | h | h | h | h
    · exact absurd h hgA
    · subst h; exact absurd (hB' _ ⟨pA, nAB, hsym _ _ hAg⟩) (Ne.symm nAC)
    · exact absurd (h ▸ hQ) (hX hAg hgA)
    · exact absurd (h ▸ hS') (hX hAg hgA)
    · subst h; exact absurd (huC eA ⟨pA, nAC, hsym _ _ hAg⟩) nAB
    · subst h; exact absurd (.inr ⟨hAg, hsym _ _ hCf⟩) hnc
  · exact absurd (h ▸ hQ) (hX hCf hfC)
  · exact absurd (h ▸ hS') (hX hCf hfC)
  · exact absurd h hfC
  · rwa [h] at hCf

/-- A crossing colouring stays crossing after a switch. -/
theorem crossing_switch (hK : KempeStatement.{u, v}) (hG : IsSnark G) {N : Finset V}
    {Y Z : Fin 3} (hYZ : Y ≠ Z) {c : E → Fin 3} (hc : IsShoreColouring G N c) (f : E) :
    IsCrossing G N eA eB eC eD Y Z (switchAt G N c Y Z f) ↔
      IsCrossing G N eA eB eC eD Y Z c := by
  have h := ((hK V E G _ c Y Z hG.cubic hG.simple hc hYZ).2.2 f).2.1
  simp only [IsCrossing, h]

open Classical in
/-- **Lemma 3.3** (`adj:count`). -/
theorem crossingCount_core (hb : SnarkBasicStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) :
    CrossingCountStatement.{u, v} := by
  have hRe := restriction_core hb hr hPa hCr
  intro V E _ _ _ _ G hG e u v p q r s eP eQ eR eS eA eB eC eD h X Y Z hXY hXZ hYZ N cl
  have hS := six hb hCr hG h
  have hinv : ∀ {a b : Fin 3} {j : Fin 3} {c : E → Fin 3}, a ≠ b → c ∈ cl j →
      switchAt G N (switchAt G N c a b eC) a b eC = c := fun hab hc ↦
    ((hK V E G _ _ _ _ hG.cubic hG.simple (mem_six.1 hc).1 hab).2.2 eC).2.2.1
  have hX : ∀ i, X ≠ i → (cl X).card = (cl i).card := fun i hi ↦ by
    refine Finset.card_bij' (fun c _ ↦ switchAt G N c X i eC) (fun c _ ↦ switchAt G N c X i eC)
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ hinv hi hc) fun c hc ↦ hinv hi hc
    · have := switch_mem hK hG hS hi hc (path_cd hRe hK hG h hS hXY hi (.inl rfl) hc)
      rwa [Equiv.swap_apply_left] at this
    · have := switch_mem hK hG hS hi hc (path_cd hRe hK hG h hS hXY hi (.inr rfl) hc)
      rwa [Equiv.swap_apply_right] at this
  have hYZ' : (cl Y).card = (cl Z).card := (hX Y hXY).symm.trans (hX Z hXZ)
  have hnon : ((cl Y).filter fun c ↦ ¬ IsCrossing G N eA eB eC eD Y Z c).card =
      ((cl Z).filter fun c ↦ ¬ IsCrossing G N eA eB eC eD Y Z c).card := by
    refine Finset.card_bij' (fun c _ ↦ switchAt G N c Y Z eC) (fun c _ ↦ switchAt G N c Y Z eC)
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ hinv hYZ (Finset.mem_filter.1 hc).1)
      fun c hc ↦ hinv hYZ (Finset.mem_filter.1 hc).1
    · obtain ⟨hc, hn⟩ := Finset.mem_filter.1 hc
      have := switch_mem hK hG hS hYZ hc (path_noncross hK hG hS hXY hXZ hYZ (.inl rfl) hc hn)
      rw [Equiv.swap_apply_left] at this
      exact Finset.mem_filter.2 ⟨this, by rwa [crossing_switch hK hG hYZ (mem_six.1 hc).1]⟩
    · obtain ⟨hc, hn⟩ := Finset.mem_filter.1 hc
      have := switch_mem hK hG hS hYZ hc (path_noncross hK hG hS hXY hXZ hYZ (.inr rfl) hc hn)
      rw [Equiv.swap_apply_right] at this
      exact Finset.mem_filter.2 ⟨this, by rwa [crossing_switch hK hG hYZ (mem_six.1 hc).1]⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := cl Y)
    (fun c ↦ IsCrossing G N eA eB eC eD Y Z c)
  have h2 := Finset.card_filter_add_card_filter_not (s := cl Z)
    (fun c ↦ IsCrossing G N eA eB eC eD Y Z c)
  refine ⟨hX Y hXY, hYZ', ?_⟩
  change ((cl Y).filter fun c ↦ IsCrossing G N eA eB eC eD Y Z c).card =
    ((cl Z).filter fun c ↦ IsCrossing G N eA eB eC eD Y Z c).card
  omega

end Adj
end FrankNonStrong
end GraphPuzzles
