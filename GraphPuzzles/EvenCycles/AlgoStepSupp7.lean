module

public import GraphPuzzles.EvenCycles.AlgoStepSupp6

@[expose] public section

/-!
# Step `supp`: the sub-instances of cases A and B

* `suppAI` (case A, `stepA`): the new edge `uw` carries a mark of parity `par` through
  `p = ν (v, k)`, with `ε (u, a) = 0`, `ε (w, b) = 1`; its decoded presentation agrees with
  `presA` on the active darts.
* `suppBI` (case B, `stepB`): the new edge is unmarked, `ν (w, b) := ν (u, a)` and
  `c = τ_v(k)` is added to the two other signs of `T_u`; it agrees with `presB`.

Both are valid instances (`validI_suppAI`, `validI_suppBI`) with the signed graphs of
`stepA`/`stepB`, measure one less, and no new names.
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles Pres

open scoped BigOperators

set_option linter.unusedSectionVars false

/-- The dart record of an end of the new marked edge (case A). -/
def fA (w : ℕ) (b : Fin 3) (p : ℕ) (par e : F₂) (d : DR) : DR :=
  { d with mv := w, mi := b, mark := true, mu := p, kp := par, ep := e }

/-- **The sub-instance of case A.** -/
def suppAI (I : Inst) (v u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (p : ℕ) (par : F₂) : Inst :=
  suppI I v u a w b (fA w b p par 0) (fA u a p par 1) 0

/-- The dart record of `(u, a)` (case B). -/
def fB (w : ℕ) (b : Fin 3) (d : DR) : DR := { d with mv := w, mi := b, mark := false }

/-- The dart record of `(w, b)` (case B): its incidence vertex is that of `(u, a)`. -/
def fB' (u : ℕ) (a : Fin 3) (n : ℕ) (d : DR) : DR :=
  { d with mv := u, mi := a, mark := false, nu := n }

/-- **The sub-instance of case B.** -/
def suppBI (I : Inst) (v u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (n : ℕ) (c : F₂) : Inst :=
  suppI I v u a w b (fB w b) (fB' u a n) c

theorem drMax_le_of {x : DR} {B : ℕ} (h1 : x.mv < B) (h2 : x.nu < B) (h3 : x.mu < B) :
    VR.drMax x ≤ B := by
  simp only [VR.drMax]; omega

theorem mu_lt_nmI' {I : Inst} {r : VR} (hr : r ∈ I) (j : Fin 3) : (r.dr j).mu < nmI I := by
  have h1 := drMax_dr_le' r j
  have h2 := recMax_le_nmI hr
  have : (r.dr j).mu + 1 ≤ VR.drMax (r.dr j) := by simp only [VR.drMax]; omega
  omega

section Cases

variable {I : Inst} (hF : FrameOK I) {v u w : ℕ} {k a b : Fin 3}
  (h : (frameI I).SuppHyp v k (u, a) (w, b))
include hF h

/-! ### Case A -/

theorem frameI_suppAI (p : ℕ) (par : F₂) :
    frameI (suppAI I v u a w b p par) = (frameI I).suppress h true :=
  frameI_suppI hF h (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)

theorem agree_suppAI (p : ℕ) (par : F₂) :
    PAgree ((frameI I).suppress h true) (presA (presI I) p (u, a) (w, b) par)
      (presI (suppAI I v u a w b p par)) where
  ν d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show nuI _ d = nuI I d
    rw [nuI_def, nuI_def, suppAI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    split_ifs <;> cases drI I d <;> rfl
  μ d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show midI _ d = if d = (u, a) ∨ d = (w, b) then p else midI I d
    rw [midI_def, suppAI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    by_cases h1 : d = (u, a)
    · subst h1
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hu_vsI hF h) a
      simp [he, fA]
    by_cases h2 : d = (w, b)
    · subst h2
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hw_vsI hF h) b
      simp [he, fA, h1]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), midI_def]
  kp d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show kpI _ d = if d = (u, a) ∨ d = (w, b) then par else kpI I d
    rw [kpI_def, suppAI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    by_cases h1 : d = (u, a)
    · subst h1
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hu_vsI hF h) a
      simp [he, fA]
    by_cases h2 : d = (w, b)
    · subst h2
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hw_vsI hF h) b
      simp [he, fA, h1]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto), kpI_def]
  ε d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show epI _ d = if d = (u, a) then 0 else if d = (w, b) then 1 else epI I d
    rw [epI_def, suppAI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    by_cases h1 : d = (u, a)
    · subst h1
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hu_vsI hF h) a
      simp [he, fA]
    by_cases h2 : d = (w, b)
    · subst h2
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hw_vsI hF h) b
      simp [he, fA, h1]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, epI_def]
  τ x hx := by
    obtain ⟨hxv, -⟩ := active_supp hF h (d := (x, 0)) hx
    funext i
    show tauI _ x i = tauI I x i
    rw [suppAI, tauI_suppI _ _ _ h.huw (hu_vsI hF h), ite_eq_right hxv]
    split_ifs <;> simp

theorem HHI_suppAI (p : ℕ) (par : F₂) :
    HHI (suppAI I v u a w b p par) =
      HH ((frameI I).suppress h true) (presA (presI I) p (u, a) (w, b) par) := by
  rw [HHI, frameI_suppAI hF h, HH_agree (agree_suppAI hF h p par)]

theorem validI_suppAI (hI : ValidI I) (hodd : HasOddDigon (pathChain (frameI I) (presI I) v k u a)) :
    ValidI (suppAI I v u a w b (nuI I (v, k))
      (chainParity (pathChain (frameI I) (presI I) v k u a))) := by
  obtain ⟨-, hc, hb, hP, hs⟩ := hI
  obtain ⟨hW, hsg, -⟩ := stepA hP h hodd
  refine ⟨frameOK_suppI (bm := true) hF h (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩),
    ?_, ?_, ?_, ?_⟩
  · rw [frameI_suppAI hF h]; exact Frame.suppress_connected h true hc
  · rw [frameI_suppAI hF h]; exact Frame.suppress_bridgeless h true hb
  · rw [frameI_suppAI hF h]; exact WF_agree (agree_suppAI hF h _ _) hW
  · rw [HHI_suppAI hF h]; exact hsg.trans hs

theorem μI_suppAI (p : ℕ) (par : F₂) : μI (suppAI I v u a w b p par) + 1 = μI I :=
  μI_suppI hF h (bm := true) (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)

theorem nmI_suppAI (par : F₂) : nmI (suppAI I v u a w b (nuI I (v, k)) par) ≤ nmI I := by
  have hu := lt_nmI_of_vsI (hu_vsI hF h)
  have hw := lt_nmI_of_vsI (hw_vsI hF h)
  have hv : v ∈ vsI I := by rw [← frameI_vs hF]; exact h.hv
  have hp := nuI_lt_nmI hF.nodup (d := (v, k)) hv
  apply nmI_suppI_le
  · intro r hr
    exact drMax_le_of hw (nu_lt_nmI' hr a) hp
  · intro r hr
    exact drMax_le_of hu (nu_lt_nmI' hr b) hp

/-! ### Case B -/

theorem frameI_suppBI (n : ℕ) (c : F₂) :
    frameI (suppBI I v u a w b n c) = (frameI I).suppress h false :=
  frameI_suppI hF h (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)

theorem agree_suppBI (c : F₂) :
    PAgree ((frameI I).suppress h false) (presB (presI I) (u, a) (w, b) c)
      (presI (suppBI I v u a w b (nuI I (u, a)) c)) where
  ν d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show nuI _ d = if d = (w, b) then nuI I (u, a) else nuI I d
    rw [nuI_def, suppBI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    have hne : (u, a) ≠ (w, b) := fun e => h.huw (congrArg Prod.fst e)
    by_cases h1 : d = (u, a)
    · subst h1
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hu_vsI hF h) a
      simp [he, fB, hne, nuI_def]
    by_cases h2 : d = (w, b)
    · subst h2
      obtain ⟨e, he⟩ := exists_drI hF.nodup (hw_vsI hF h) b
      simp [he, fB', h1]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, nuI_def]
  μ d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show midI _ d = midI I d
    rw [midI_def, midI_def, suppBI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    split_ifs <;> cases drI I d <;> rfl
  kp d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show kpI _ d = kpI I d
    rw [kpI_def, kpI_def, suppBI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    split_ifs <;> cases drI I d <;> rfl
  ε d hd := by
    obtain ⟨hdv, -⟩ := active_supp hF h hd
    show epI _ d = epI I d
    rw [epI_def, epI_def, suppBI, drI_suppI I _ _ _ h.huw, ite_eq_right hdv]
    split_ifs <;> cases drI I d <;> rfl
  τ x hx := by
    obtain ⟨hxv, -⟩ := active_supp hF h (d := (x, 0)) hx
    funext i
    show tauI _ x i = if x = u ∧ i ≠ a then tauI I x i + c else tauI I x i
    rw [suppBI, tauI_suppI _ _ _ h.huw (hu_vsI hF h), ite_eq_right hxv]

theorem HHI_suppBI (c : F₂) :
    HHI (suppBI I v u a w b (nuI I (u, a)) c) =
      HH ((frameI I).suppress h false) (presB (presI I) (u, a) (w, b) c) := by
  rw [HHI, frameI_suppBI hF h, HH_agree (agree_suppBI hF h c)]

theorem validI_suppBI (hI : ValidI I)
    (hev : ¬ HasOddDigon (pathChain (frameI I) (presI I) v k u a)) :
    ValidI (suppBI I v u a w b (nuI I (u, a)) (tauI I v k)) := by
  obtain ⟨-, hc, hb, hP, hs⟩ := hI
  obtain ⟨hW, hsg, -⟩ := stepB hP h hev
  refine ⟨frameOK_suppI (bm := false) hF h (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl, rfl⟩), ?_, ?_, ?_, ?_⟩
  · rw [frameI_suppBI hF h]; exact Frame.suppress_connected h false hc
  · rw [frameI_suppBI hF h]; exact Frame.suppress_bridgeless h false hb
  · rw [frameI_suppBI hF h]; exact WF_agree (agree_suppBI hF h _) hW
  · rw [HHI_suppBI hF h]; exact hsg.trans hs

theorem μI_suppBI (n : ℕ) (c : F₂) : μI (suppBI I v u a w b n c) + 1 = μI I :=
  μI_suppI hF h (bm := false) (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩)

theorem nmI_suppBI (c : F₂) : nmI (suppBI I v u a w b (nuI I (u, a)) c) ≤ nmI I := by
  have hu := lt_nmI_of_vsI (hu_vsI hF h)
  have hw := lt_nmI_of_vsI (hw_vsI hF h)
  have hn := nuI_lt_nmI hF.nodup (d := (u, a)) (hu_vsI hF h)
  apply nmI_suppI_le
  · intro r hr
    exact drMax_le_of hw (nu_lt_nmI' hr a) (mu_lt_nmI' hr a)
  · intro r hr
    exact drMax_le_of hu hn (mu_lt_nmI' hr b)

end Cases

end GraphPuzzles.EvenCycles.Algo.Supp
