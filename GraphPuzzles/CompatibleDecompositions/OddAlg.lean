module

public import GraphPuzzles.CompatibleDecompositions.OddWeights
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Algebra of slice forms (Section 4)

Linear forms on `D = F³` are written as coefficient vectors `f : Fin 3 → F`, with values
`ev f (pc p)` on the palettes and potentials `pot f`.  This file contains the algebraic steps of
the proofs of Lemma 4.3 (`lem:all-full`) and Proposition 4.1 (`prop:odd-local`) that only
involve the transfer identity (4.1) at one move:

* `alg_case1`: Case 1 of Lemma 4.3 (`i` strong and not full, `j` full ⇒ `f_j = λ χ_j`);
* `alg_case2a`, `alg_case2b`: the two uses of (4.1) in Case 2 of Lemma 4.3;
* `aligned_of_ratio`: the last paragraph of the proof of Proposition 4.1.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset

variable {F : Type*} [Field F]

theorem oddAlg_ev_single (c : Fin 3 → F) (a : Fin 3) : ev c (Pi.single a 1) = c a := by
  simp [ev, Pi.single_apply]

theorem oddEv_add_left (c c' v : Fin 3 → F) : ev (c + c') v = ev c v + ev c' v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

theorem oddEv_smul_left (t : F) (c v : Fin 3 → F) : ev (t • c) v = t * ev c v := by
  simp [ev, Finset.mul_sum, mul_assoc]

theorem eq_smul_of_pot {f c : Fin 3 → F} {t ε : F} (h : ∀ a : Fin 4, pot f a = t * pot c a + ε) :
    f = t • c := by
  have hε : ε = 0 := by
    have := h (Fin.last 3); rw [pot_last, pot_last, mul_zero, zero_add] at this; exact this.symm
  funext k
  have := h k.castSucc
  rw [pot_castSucc, pot_castSucc, hε, add_zero] at this
  simpa using this

theorem char2_eq_of_add_eq_zero [CharP F 2] {a b : F} (h : a + b = 0) : a = b := by
  rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h

theorem char2_add_ne_zero [CharP F 2] {a b : F} (h : a ≠ b) : a + b ≠ 0 :=
  fun e ↦ h (char2_eq_of_add_eq_zero e)

theorem pal_compl_eq {a b x y : Fin 4} (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) : (pal a b hab).compl = pal x y hxy := by
  apply Subtype.ext
  simp only [Palette.compl_val, pal]
  revert a b x y; decide

theorem palette_mem_pair (q : Palette) (d : Fin 4) (hd : d ∈ q.1) :
    ∃ u, u ≠ d ∧ q.1 = {u, d} := by
  revert q d; decide

theorem exists_ne_fin4 (d : Fin 4) : ∃ r : Fin 4, r ≠ d := by revert d; decide

/-- Four points `(ξ_z, η_z)` with two collinear triples through `a, b` lie on one line. -/
theorem line_of_collinear {ξ η : Fin 4 → F} {a b x y : Fin 4}
    (cover : ∀ z, z = a ∨ z = b ∨ z = x ∨ z = y) (hξ : ξ a ≠ ξ b)
    (h1 : (η b - η y) * (ξ a - ξ y) = (η a - η y) * (ξ b - ξ y))
    (h2 : (η b - η x) * (ξ a - ξ x) = (η a - η x) * (ξ b - ξ x)) :
    ∃ t ε : F, ∀ z, η z = t * ξ z + ε := by
  have hD : ξ a - ξ b ≠ 0 := sub_ne_zero.mpr hξ
  refine ⟨(η a - η b) / (ξ a - ξ b), η a - (η a - η b) / (ξ a - ξ b) * ξ a, fun z ↦ ?_⟩
  have key : ∀ z, (η z - η a) * (ξ a - ξ b) + (η a - η b) * (ξ a - ξ z) = 0 →
      η z = (η a - η b) / (ξ a - ξ b) * ξ z + (η a - (η a - η b) / (ξ a - ξ b) * ξ a) := by
    intro z hz
    have : η z - ((η a - η b) / (ξ a - ξ b) * ξ z + (η a - (η a - η b) / (ξ a - ξ b) * ξ a)) =
        ((η z - η a) * (ξ a - ξ b) + (η a - η b) * (ξ a - ξ z)) / (ξ a - ξ b) := by
      field_simp; ring
    rw [hz, zero_div, sub_eq_zero] at this
    exact this
  apply key
  rcases cover z with rfl | rfl | rfl | rfl
  · ring
  · ring
  · linear_combination -h2
  · linear_combination -h1

/-- **Lemma 4.3, Case 1** (the algebra): `i` strong and not full, `j` full, and the transfer
identity (4.1) for the move `i → j`.  Then `f_j` is a multiple of `χ_j`. -/
theorem alg_case1 [CharP F 2] {ci cj fi fj : Fin 3 → F} (hi : IsStrong ci) (hni : ¬ IsFull ci)
    (hj : IsFull cj)
    (hT : ∀ p : Palette, ev cj (pc p.compl) * ev fi (pc p) = ev ci (pc p) * ev fj (pc p.compl)) :
    ∃ t : F, fj = t • cj := by
  obtain ⟨a, b, x, y, hab, hax, hay, hbx, hby, hxy, he, hne1, hne2⟩ := hi.not_full hni
  have T : ∀ (u v w z : Fin 4) (huv : u ≠ v) (hwz : w ≠ z), u ≠ w → u ≠ z → v ≠ w → v ≠ z →
      (pot cj w + pot cj z) * (pot fi u + pot fi v) =
        (pot ci u + pot ci v) * (pot fj w + pot fj z) := by
    intro u v w z huv hwz h1 h2 h3 h4
    have := hT (pal u v huv)
    rwa [pal_compl_eq huv hwz h1 h2 h3 h4, ev_pal, ev_pal, ev_pal, ev_pal] at this
  have cover := fin4_cover hab hax hay hbx hby hxy
  -- `f_i(ab) = 0`
  have hφ : pot fi a = pot fi b := by
    have h := T a b x y hab hxy hax hay hbx hby
    rw [he, CharTwo.add_self_eq_zero, zero_mul] at h
    exact char2_eq_of_add_eq_zero
      ((mul_eq_zero.mp h).resolve_left (char2_add_ne_zero (hj.pot_ne hxy)))
  have T2 := T a x b y hax hby hab hay (Ne.symm hbx) hxy
  have T3 := T b x a y hbx hay (Ne.symm hab) hby (Ne.symm hax) hxy
  have T4 := T a y b x hay hbx hab hax (Ne.symm hby) (Ne.symm hxy)
  have T5 := T b y a x hby hax (Ne.symm hab) hbx (Ne.symm hay) (Ne.symm hxy)
  rw [← he, ← hφ] at T3 T5
  have hw1 : pot ci a + pot ci x ≠ 0 := char2_add_ne_zero hne1
  have hw2 : pot ci a + pot ci y ≠ 0 := char2_add_ne_zero hne2
  have c1 : (pot fj b + pot fj y) * (pot cj a + pot cj y) =
      (pot fj a + pot fj y) * (pot cj b + pot cj y) := by
    apply mul_left_cancel₀ hw1
    linear_combination (pot cj b + pot cj y) * T3 - (pot cj a + pot cj y) * T2
  have c2 : (pot fj b + pot fj x) * (pot cj a + pot cj x) =
      (pot fj a + pot fj x) * (pot cj b + pot cj x) := by
    apply mul_left_cancel₀ hw2
    linear_combination (pot cj b + pot cj x) * T5 - (pot cj a + pot cj x) * T4
  simp only [← CharTwo.sub_eq_add] at c1 c2
  obtain ⟨t, ε, hl⟩ := line_of_collinear cover (hj.pot_ne hab) c1 c2
  exact ⟨t, eq_smul_of_pot hl⟩

/-- **Lemma 4.3, Case 2**, first step: `χ_0` weak with distinguished colour `d`, `χ_1` full, and
(4.1) for the move `1 → 0`.  Then `f_1 = λ χ_1` on the palettes avoiding `d`. -/
theorem alg_case2a [CharP F 2] {c0 c1 f0 f1 : Fin 3 → F} {d : Fin 4}
    (hw1 : ∀ a b, a ≠ d → b ≠ d → pot c0 a = pot c0 b) (hw2 : ∀ a, a ≠ d → pot c0 a ≠ pot c0 d)
    (h1 : IsFull c1)
    (hT : ∀ p : Palette, ev c0 (pc p.compl) * ev f1 (pc p) = ev c1 (pc p) * ev f0 (pc p.compl)) :
    ∃ t : F, ∀ p : Palette, d ∉ p.1 → ev f1 (pc p) = t * ev c1 (pc p) := by
  -- `f_0` vanishes on `K_0`
  have hf0 : ∀ u v, u ≠ d → v ≠ d → pot f0 u = pot f0 v := by
    intro u v hu hv
    by_cases huv : u = v
    · rw [huv]
    have h := hT (pal u v huv).compl
    rw [Palette.compl_compl, ev_pal, ev_pal, hw1 u v hu hv, CharTwo.add_self_eq_zero,
      zero_mul] at h
    exact char2_eq_of_add_eq_zero ((mul_eq_zero.mp h.symm).resolve_left (h1 _))
  obtain ⟨r, hr⟩ := exists_ne_fin4 d
  have hden : pot c0 r + pot c0 d ≠ 0 := char2_add_ne_zero (hw2 r hr)
  refine ⟨(pot f0 r + pot f0 d) / (pot c0 r + pot c0 d), fun p hp ↦ ?_⟩
  have hdq : d ∈ p.compl.1 := Palette.mem_compl.mpr hp
  obtain ⟨u, hud, hq⟩ := palette_mem_pair _ d hdq
  have h := hT p
  rw [ev_pc c0, ev_pc f0, hq, sum_pair hud, sum_pair hud, hw1 u r hud hr, hf0 u r hud hr] at h
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination h

/-- **Lemma 4.3, Case 2**, second step: `χ_1` full, `f_1 = λ χ_1` on the palettes avoiding `d`,
and (4.1) for the move `1 → 2`.  Then `f_2 = λ χ_2`. -/
theorem alg_case2b [CharP F 2] {c1 c2 f1 f2 : Fin 3 → F} {d : Fin 4} {t : F} (h1 : IsFull c1)
    (hf1 : ∀ p : Palette, d ∉ p.1 → ev f1 (pc p) = t * ev c1 (pc p))
    (hT : ∀ p : Palette, ev c1 (pc p.compl) * ev f2 (pc p) = ev c2 (pc p) * ev f1 (pc p.compl)) :
    f2 = t • c2 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  refine eq_smul_of_pot (ε := pot f2 d - t * pot c2 d) fun z ↦ ?_
  by_cases hz : z = d
  · rw [hz]; ring
  have hd : d ∈ (pal z d hz).1 := by simp [pal]
  have hdn : d ∉ (pal z d hz).compl.1 := by rw [Palette.mem_compl]; exact not_not.mpr hd
  have h := hT (pal z d hz)
  rw [hf1 _ hdn] at h
  have hne := h1 (pal z d hz).compl
  have E : pot f2 z + pot f2 d = t * (pot c2 z + pot c2 d) := by
    rw [← ev_pal f2 hz, ← ev_pal c2 hz]
    apply mul_left_cancel₀ hne
    linear_combination h
  linear_combination E + (t * pot c2 d - pot f2 d) * h2

/-! ### The last step of Proposition 4.1 -/

theorem fin3_eq_of_ne {a b k k' : Fin 3} (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b)
    (hk'a : k' ≠ a) (hk'b : k' ≠ b) : k' = k := by
  revert a b k k'; decide

theorem exists_hub {β : Type*} (r : Fin 3 → β) (h : ∃ a b, r a ≠ r b) :
    ∃ h : Fin 3, ∀ k, k ≠ h → r k ≠ r h := by
  classical
  obtain ⟨a, b, hab⟩ := h
  by_cases H : ∀ k, k ≠ a → r k ≠ r a
  · exact ⟨a, H⟩
  push Not at H
  obtain ⟨k, hka, hk⟩ := H
  refine ⟨b, fun k' hk' ↦ ?_⟩
  by_cases hk'a : k' = a
  · rw [hk'a]; exact hab
  have hab' : a ≠ b := fun e ↦ hab (by rw [e])
  have hkb : k ≠ b := fun e ↦ hab (by rw [← hk, e])
  have : k' = k := fin3_eq_of_ne hab' hka hkb hk'a hk'
  rw [this, hk]; exact hab

/-- The palette `{a, 4}`, with coordinates `e_a`. -/
abbrev ePal (a : Fin 3) : Palette := palOf (some a)

theorem ev_ePal (c : Fin 3 → F) (a : Fin 3) : ev c (pc (ePal a)) = c a := by
  rw [pc_palOf, oddAlg_ev_single]

theorem castSucc_ne_of_ne {a b : Fin 3} (h : a ≠ b) : a.castSucc ≠ b.castSucc :=
  fun e ↦ h (Fin.castSucc_injective _ e)

theorem ev_pal_castSucc (c : Fin 3 → F) {a b : Fin 3} (h : a ≠ b) :
    ev c (pc (pal a.castSucc b.castSucc (castSucc_ne_of_ne h))) = c a + c b := by
  rw [ev_pal, pot_castSucc, pot_castSucc]

/-- **Proposition 4.1**, last paragraph: if a nonconstant function `ρ` on the palettes makes every
`p ↦ ρ(p) χ_i(p)` linear, and all `χ_i` are full, then the `χ_i` are proportional. -/
theorem aligned_of_ratio [CharP F 2] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (cs : ι → Fin 3 → F) (hfull : ∀ i ∈ s, IsFull (cs i)) (ρ : Palette → F)
    (hρ : ∀ i ∈ s, ∃ f : Fin 3 → F, ∀ p, ρ p * ev (cs i) (pc p) = ev f (pc p))
    (hnc : ∃ p q, ρ p ≠ ρ q) : ∃ c : Fin 3 → F, ∀ i ∈ s, ∃ t : F, cs i = t • c := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hne : ∀ i ∈ s, ∀ a, cs i a ≠ 0 := fun i hi a ↦ by
    have := hfull i hi (ePal a); rwa [ev_ePal] at this
  -- the identity `(ρ(ab) + ρ(a)) χ(a) = (ρ(ab) + ρ(b)) χ(b)`
  have key : ∀ i ∈ s, ∀ a b (h : a ≠ b),
      (ρ (pal a.castSucc b.castSucc (castSucc_ne_of_ne h)) + ρ (ePal a)) * cs i a =
        (ρ (pal a.castSucc b.castSucc (castSucc_ne_of_ne h)) + ρ (ePal b)) * cs i b := by
    intro i hi a b h
    obtain ⟨f, hf⟩ := hρ i hi
    have ha := hf (ePal a)
    have hb := hf (ePal b)
    have hab := hf (pal a.castSucc b.castSucc (castSucc_ne_of_ne h))
    rw [ev_ePal, ev_ePal] at ha hb
    rw [ev_pal_castSucc (cs i) h, ev_pal_castSucc f h, ← ha, ← hb] at hab
    linear_combination hab + (ρ (ePal a) * cs i a -
      ρ (pal a.castSucc b.castSucc (castSucc_ne_of_ne h)) * cs i b) * h2
  -- `ρ` is not constant on `e_1, e_2, e_3`
  have hnc' : ∃ a b, ρ (ePal a) ≠ ρ (ePal b) := by
    by_contra H
    push Not at H
    obtain ⟨i, hi⟩ := hs
    obtain ⟨f, hf⟩ := hρ i hi
    have hfi : f = ρ (ePal 0) • cs i := by
      funext k
      have := hf (ePal k)
      rw [ev_ePal, ev_ePal, H k 0] at this
      simpa using this.symm
    obtain ⟨p, q, hpq⟩ := hnc
    have hc : ∀ p, ρ p = ρ (ePal 0) := fun p ↦ by
      have := hf p
      rw [hfi, oddEv_smul_left] at this
      exact mul_right_cancel₀ (hfull i hi p) this
    exact hpq (by rw [hc p, hc q])
  obtain ⟨h, hh⟩ := exists_hub (fun a ↦ ρ (ePal a)) hnc'
  have hrat : ∀ k, ∃ r : F, k ≠ h → ∀ i ∈ s, cs i k = r * cs i h := by
    intro k
    by_cases hk : k = h
    · exact ⟨0, fun e ↦ absurd hk e⟩
    set P := pal h.castSucc k.castSucc (castSucc_ne_of_ne (Ne.symm hk))
    have hB : ρ P + ρ (ePal k) ≠ 0 := by
      intro hB
      obtain ⟨i, hi⟩ := hs
      have hk' := key i hi h k (Ne.symm hk)
      rw [hB, zero_mul] at hk'
      have hA := (mul_eq_zero.mp hk').resolve_right (hne i hi h)
      apply hh k hk
      have : ρ (ePal h) + ρ (ePal k) = 0 := by
        linear_combination hA + hB - ρ P * h2
      exact (char2_eq_of_add_eq_zero this).symm
    refine ⟨(ρ P + ρ (ePal h)) / (ρ P + ρ (ePal k)), fun _ i hi ↦ ?_⟩
    have hk' := key i hi h k (Ne.symm hk)
    rw [div_mul_eq_mul_div, eq_div_iff hB]
    linear_combination -hk'
  choose r hr using hrat
  refine ⟨fun k ↦ if k = h then 1 else r k, fun i hi ↦ ⟨cs i h, ?_⟩⟩
  funext k
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = h
  · rw [ite_eq_left hk, hk, mul_one]
  · rw [ite_eq_right hk, hr k hk i hi, mul_comm]

end CompatibleDecompositions
end GraphPuzzles
