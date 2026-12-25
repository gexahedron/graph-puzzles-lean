module

public import GraphPuzzles.EvenCycles.SubStep

@[expose] public section

/-!
# Lemma 2.4, the path through `v` contains an odd digon (case A)

The new edge `uw` is marked; its mark has the parity of the chain it replaces and consists of
one digon (parity `1`) or two digons through the former private vertex `p_v` (parity `0`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

/-- The presentation after suppressing `v` with the new edge `m₁ m₂` marked (case A). -/
def presA (P : Pres V N) (p : N) (m₁ m₂ : Dart V) (par : F₂) : Pres V N where
  ν := P.ν
  μ d := if d = m₁ ∨ d = m₂ then p else P.μ d
  τ := P.τ
  kp d := if d = m₁ ∨ d = m₂ then par else P.kp d
  ε d := if d = m₁ then 0 else if d = m₂ then 1 else P.ε d

section Step

variable {v : V} {k : Fin 3} {u w : V} {j l : Fin 3}
variable (hP : WF F P) (h : F.SuppHyp v k (u, j) (w, l))
include h

omit [DecidableEq N] in
theorem suppress_mate_of_ne (b : Bool) {d : Dart V} (hd : d.1 ≠ v) (h1 : d ≠ (u, j))
    (h2 : d ≠ (w, l)) : (F.suppress h b).mate d = F.mate d := by
  rw [Frame.suppress_mate, Frame.supMate_of_ne hd h1 h2]

omit [DecidableEq N] in
theorem suppress_mkd_of_ne (b : Bool) {d : Dart V} (hd : d.1 ≠ v) (h1 : d ≠ (u, j))
    (h2 : d ≠ (w, l)) : (F.suppress h b).mkd d = F.mkd d := by
  rw [Frame.suppress_mkd]; simp [hd, h1, h2]

omit [DecidableEq N] in
theorem suppress_mate_u (b : Bool) : (F.suppress h b).mate (u, j) = (w, l) := by
  rw [Frame.suppress_mate, Frame.supMate_m₁ h]

omit [DecidableEq N] in
theorem suppress_mate_w (b : Bool) : (F.suppress h b).mate (w, l) = (u, j) := by
  rw [Frame.suppress_mate, Frame.supMate_m₂ h]

omit [DecidableEq N] in
theorem suppress_mkd_u (b : Bool) : (F.suppress h b).mkd (u, j) = b := by
  rw [Frame.suppress_mkd]; simp [huv h]

omit [DecidableEq N] in
theorem suppress_mkd_w (b : Bool) : (F.suppress h b).mkd (w, l) = b := by
  rw [Frame.suppress_mkd]; simp [hwv h]

omit [DecidableEq N] in
theorem wl_ne_uj : (w, l) ≠ (u, j) := fun he ↦ huw h (congrArg Prod.fst he).symm

omit [DecidableEq N] in
theorem mem_suppress_vs {b : Bool} {d : Dart V} (hd : d.1 ∈ (F.suppress h b).vs) :
    d.1 ≠ v ∧ d.1 ∈ F.vs := by
  simpa [Frame.suppress_vs, Finset.mem_erase] using hd

include hP

theorem wf_presA (par : F₂) :
    WF (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l) par) where
  ν_eq := by
    intro d d' hd hd'
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    obtain ⟨hdv', hd'⟩ := mem_suppress_vs h hd'
    show P.ν d = P.ν d' ↔ _
    rw [hP.ν_eq d d' hd hd']
    by_cases h1 : d = (u, j)
    · subst h1
      rw [suppress_mate_u h, suppress_mkd_u h, mate_u h]
      constructor
      · rintro (h' | ⟨rfl, -⟩)
        · exact Or.inl h'
        · exact absurd rfl hdv'
      · rintro (h' | ⟨-, -, h'⟩)
        · exact Or.inl h'
        · exact absurd h' (by decide)
    · by_cases h2 : d = (w, l)
      · subst h2
        rw [suppress_mate_w h, suppress_mkd_w h, mate_w h]
        constructor
        · rintro (h' | ⟨rfl, -⟩)
          · exact Or.inl h'
          · exact absurd rfl hdv'
        · rintro (h' | ⟨-, -, h'⟩)
          · exact Or.inl h'
          · exact absurd h' (by decide)
      · rw [suppress_mate_of_ne h true hdv h1 h2, suppress_mkd_of_ne h true hdv h1 h2]
  kp_mate := by
    intro d hd hmk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    by_cases h1 : d = (u, j)
    · subst h1; rw [suppress_mate_u h]; simp [presA]
    · by_cases h2 : d = (w, l)
      · subst h2; rw [suppress_mate_w h]; simp [presA]
      · rw [suppress_mate_of_ne h true hdv h1 h2]
        rw [suppress_mkd_of_ne h true hdv h1 h2] at hmk
        obtain ⟨n1, n2⟩ := mate_ne_of_ne_v h hdv
        simp only [presA, n1, n2, h1, h2, or_self, ite_false]
        exact hP.kp_mate d hd hmk
  μ_mate := by
    intro d hd hmk hk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    by_cases h1 : d = (u, j)
    · subst h1; rw [suppress_mate_u h]; simp [presA]
    · by_cases h2 : d = (w, l)
      · subst h2; rw [suppress_mate_w h]; simp [presA]
      · rw [suppress_mate_of_ne h true hdv h1 h2]
        rw [suppress_mkd_of_ne h true hdv h1 h2] at hmk
        obtain ⟨n1, n2⟩ := mate_ne_of_ne_v h hdv
        simp only [presA, n1, n2, h1, h2, or_self, ite_false] at hk ⊢
        exact hP.μ_mate d hd hmk hk
  μ_eq := by
    intro d d' hd hd' hmk hmk' hk hk' he
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    obtain ⟨hdv', hd'⟩ := mem_suppress_vs h hd'
    by_cases h1 : d = (u, j) ∨ d = (w, l)
    · by_cases h1' : d' = (u, j) ∨ d' = (w, l)
      · rcases h1 with rfl | rfl <;> rcases h1' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (suppress_mate_u h true).symm
        · exact Or.inr (suppress_mate_w h true).symm
        · exact Or.inl rfl
      · exfalso
        have h1a : ¬ d' = (u, j) := fun e ↦ h1' (Or.inl e)
        have h1b : ¬ d' = (w, l) := fun e ↦ h1' (Or.inr e)
        simp only [presA, h1, h1', ite_true, ite_false] at he hk'
        rw [suppress_mkd_of_ne h true hdv' h1a h1b] at hmk'
        exact hP.μ_ne_ν d' (v, k) hd' h.hv hmk' hk' he.symm
    · have h1a : ¬ d = (u, j) := fun e ↦ h1 (Or.inl e)
      have h1b : ¬ d = (w, l) := fun e ↦ h1 (Or.inr e)
      rw [suppress_mkd_of_ne h true hdv h1a h1b] at hmk
      simp only [presA, h1, ite_false] at hk
      by_cases h1' : d' = (u, j) ∨ d' = (w, l)
      · exfalso
        simp only [presA, h1, h1', ite_true, ite_false] at he
        exact hP.μ_ne_ν d (v, k) hd h.hv hmk hk he
      · have h1a' : ¬ d' = (u, j) := fun e ↦ h1' (Or.inl e)
        have h1b' : ¬ d' = (w, l) := fun e ↦ h1' (Or.inr e)
        rw [suppress_mkd_of_ne h true hdv' h1a' h1b'] at hmk'
        simp only [presA, h1, h1', ite_false] at he hk'
        rw [suppress_mate_of_ne h true hdv h1a h1b]
        exact hP.μ_eq d d' hd hd' hmk hmk' hk hk' he
  μ_ne_ν := by
    intro d d' hd hd' hmk hk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    obtain ⟨hdv', hd'⟩ := mem_suppress_vs h hd'
    show (if d = (u, j) ∨ d = (w, l) then P.ν (v, k) else P.μ d) ≠ P.ν d'
    split_ifs with h1
    · exact p_ne_ν hP h hd' hdv'
    · have h1a : ¬ d = (u, j) := fun e ↦ h1 (Or.inl e)
      have h1b : ¬ d = (w, l) := fun e ↦ h1 (Or.inr e)
      rw [suppress_mkd_of_ne h true hdv h1a h1b] at hmk
      simp only [presA, h1, ite_false] at hk
      exact hP.μ_ne_ν d d' hd hd' hmk hk
  ε_mate := by
    intro d hd hmk hk
    obtain ⟨hdv, hd⟩ := mem_suppress_vs h hd
    have hne := wl_ne_uj h
    by_cases h1 : d = (u, j)
    · subst h1; rw [suppress_mate_u h]; simp [presA, hne]
    · by_cases h2 : d = (w, l)
      · subst h2; rw [suppress_mate_w h]; simp [presA, hne]
      · rw [suppress_mate_of_ne h true hdv h1 h2]
        rw [suppress_mkd_of_ne h true hdv h1 h2] at hmk
        obtain ⟨n1, n2⟩ := mate_ne_of_ne_v h hdv
        simp only [presA, n1, n2, h1, h2, or_self, ite_false] at hk ⊢
        exact hP.ε_mate d hd hmk hk

omit hP in
theorem hm_presA_eq (par : F₂) {d : Dart V} (hd : d.1 ≠ v) (h1 : d ≠ (u, j)) (h2 : d ≠ (w, l)) :
    hm (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l) par) d = hm F P d :=
  hm_congr (suppress_mkd_of_ne h true hd h1 h2) rfl (by simp [presA, h1, h2])
    (by simp [presA, h1, h2]) (by simp [presA, h1, h2])
    (by rw [suppress_mate_of_ne h true hd h1 h2]; rfl)

omit hP in
theorem sum_rest_eq {F' : Frame V} {P' : Pres V N}
    (hb : ∀ x ∈ restV F v u w, block F' P' x = block F P x) :
    ∑ x ∈ restV F v u w, block F' P' x = ∑ x ∈ restV F v u w, block F P x :=
  Finset.sum_congr rfl hb

theorem HH_presA (par : F₂) :
    HH (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l) par) =
      chainFrom (P.ν (u, j)) (edgeChain (F.suppress h true)
        (presA P (P.ν (v, k)) (u, j) (w, l) par) (u, j)) + outer F P v u w j l := by
  have hP' := wf_presA hP h par
  have hu' : u ∈ (F.suppress h true).vs := by simp [huv h, hu h]
  have hw' : w ∈ (F.suppress h true).vs := by simp [hwv h, hw h]
  have hnd : (F.suppress h true).mate (u, j) ≠ (u, j) := by rw [suppress_mate_u h]; exact wl_ne_uj h
  have e1 : chainFrom (P.ν (u, j)) (edgeChain (F.suppress h true)
        (presA P (P.ν (v, k)) (u, j) (w, l) par) (u, j)) =
      hm (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l) par) (u, j) +
        hm (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l) par) (w, l) := by
    have := chainFrom_edgeChain hP' (d := (u, j)) hu' hnd
    rw [suppress_mate_u h] at this
    exact this
  rw [e1, HH, Frame.suppress_vs, finset_sum_two (Finset.mem_erase.mpr ⟨huv h, hu h⟩)
    (Finset.mem_erase.mpr ⟨hwv h, hw h⟩) (Ne.symm (huw h)),
    block_rot _ _ u j, block_rot _ _ w l]
  have hne := Pres.fin3_ne j; have hne' := Pres.fin3_ne l
  have huw' := huw h
  rw [hm_presA_eq h par (d := (u, j + 1)) (huv h) (by simp) (by simp [huw']),
    hm_presA_eq h par (d := (u, j + 2)) (huv h) (by simp) (by simp [huw']),
    hm_presA_eq h par (d := (w, l + 1)) (hwv h) (by simp [Ne.symm huw']) (by simp),
    hm_presA_eq h par (d := (w, l + 2)) (hwv h) (by simp [Ne.symm huw']) (by simp)]
  have hrest : ∑ x ∈ (F.vs.erase v).erase u |>.erase w,
      block (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l) par) x =
      ∑ x ∈ restV F v u w, block F P x := by
    refine sum_rest_eq h fun x hx ↦ ?_
    obtain ⟨-, hxv, hxu, hxw⟩ := mem_restV h hx
    exact block_congr (fun i ↦ hm_presA_eq h par hxv (by simp [hxu]) (by simp [hxw])) rfl
  rw [hrest]
  have ht : ∀ x, tri (presA P (P.ν (v, k)) (u, j) (w, l) par) x = tri P x := fun _ ↦ rfl
  rw [ht, ht, outer]
  abel

/-- **Lemma 2.4, case A.** -/
theorem stepA (hodd : HasOddDigon (pathChain F P v k u j)) :
    WF (F.suppress h true) (presA P (P.ν (v, k)) (u, j) (w, l) (chainParity (pathChain F P v k u j))) ∧
    sgn (HH (F.suppress h true)
      (presA P (P.ν (v, k)) (u, j) (w, l) (chainParity (pathChain F P v k u j)))) =
      sgn (HH F P) ∧
    (HasECD (HH (F.suppress h true)
      (presA P (P.ν (v, k)) (u, j) (w, l) (chainParity (pathChain F P v k u j)))) →
      HasECD (HH F P)) := by
  set par := chainParity (pathChain F P v k u j) with hpar
  set P' := presA P (P.ν (v, k)) (u, j) (w, l) par with hP'def
  have hP' : WF (F.suppress h true) P' := wf_presA hP h par
  have hu' : (u, j).1 ∈ (F.suppress h true).vs := by simp [huv h, hu h]
  have hnd : (F.suppress h true).mate (u, j) ≠ (u, j) := by
    rw [suppress_mate_u h]; exact wl_ne_uj h
  have hmk : (F.suppress h true).mkd (u, j) = true := suppress_mkd_u h true
  have hpar' : chainParity (edgeChain (F.suppress h true) P' (u, j)) = par := by
    rw [chainParity_edgeChain hP' hu', hmk]; simp [hP'def, presA]
  refine ⟨hP', ?_, ?_⟩
  · rw [hP'def, HH_presA hP h par, HH_decomp h, sgn_add, sgn_add, sgn_chainFrom, ← hP'def, hpar',
      sgn_pathPart hP h]
  · intro hH
    rw [hP'def, HH_presA hP h par, ← hP'def] at hH
    apply hasECD_of_pathChain hP h
    refine HasECD.chain_restore hH (hasOddDigon_edgeChain hP' hu' hmk)
      (nodes_nodup hP' hu' hnd) ?_ hodd (pathChain_nodup hP h) (pathChain_internal hP h) ?_ ?_
    · intro n hn
      rw [chainTail_edgeChain, hmk, ite_eq_left rfl] at hn
      split_ifs at hn with hk
      · simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.mem_singleton] at hn
        subst hn
        simp only [hP'def, presA, true_or, ite_true]
        exact p_not_vmem_outer hP h
      · simp at hn
    · rw [pathChain_end hP h]
      have := chainEnd_edgeChain hP' hu' hnd
      rw [suppress_mate_u h] at this
      exact this.symm
    · rw [hpar']

end Step

end Pres

end GraphPuzzles.EvenCycles
