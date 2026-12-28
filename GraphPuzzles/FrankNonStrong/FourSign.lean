module

public import GraphPuzzles.FrankNonStrong.FourHole

@[expose] public section

/-!
# Cyclic 4-edge cuts: Lemma 6.5

* `hole_exists`: deletion of the vertex that carries the terminal `p`;
* `realize`: a member of `𝒩_Z'` or `𝒩_Y'` gives a colouring of `C` with a direction and the sign;
* `split_cases`: conversely, a colouring of `C` has the vertex on a circuit or comes from `𝒩_Z'` or
  `𝒩_Y'`;
* `sign`: Lemma 6.5.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {C C' : Finset V} {v : V} {p q r s a b : E} {j : Fin 4 → E}

theorem hole_exists (hG : IsSnark G) (hd : DistinctPorts G C) (hj : IsNumbering G C j)
    (hiso : ∀ c, IsShoreColouring G C c → c (j 2) = c (j 3)) {a b : E}
    (hat : ∀ f, AtVertex G f (innerEnd G C (j 0)) ↔ f = j 0 ∨ f = a ∨ f = b)
    (hpa : j 0 ≠ a) (hpb : j 0 ≠ b) (hab : a ≠ b) :
    Hole G C (C.erase (innerEnd G C (j 0))) (innerEnd G C (j 0)) (j 0) (j 1) (j 2) (j 3) a b := by
  set v := innerEnd G C (j 0) with hv
  have hp := num_port hj 0
  have hvC : v ∈ C := innerEnd_mem hp
  have hl := hG.simple.loopless
  -- the edges at `v` other than `p` are not terminals of `C`
  have hnot : ∀ e, AtVertex G e v → e ≠ j 0 → e ∉ ports G C := fun e he hne hpe ↦
    hd e hpe _ hp hne (eq_innerEnd hpe hvC he).symm
  have hpc : ¬ Meets G (C.erase v) (j 0) := by
    intro h
    obtain ⟨w, hw, hw'⟩ := exists_at_of_meets h
    exact (Finset.mem_erase.1 hw).1 (eq_innerEnd hp (Finset.mem_erase.1 hw).2 hw')
  have hat' : ∀ e, ¬ AtVertex G e v → G.endAt e 0 ≠ v ∧ G.endAt e 1 ≠ v := fun e he ↦ by
    rw [at_iff] at he
    exact not_or.1 he
  have hcross : ∀ e, AtVertex G e v → e ≠ j 0 → e ∈ ports G (C.erase v) := by
    intro e he hne
    have h1 := hnot e he hne
    have h2 := (port_or_inside (meets_of_at hvC he)).resolve_left h1
    have h3 := hl e
    rw [mem_ports]
    unfold Inside at h2
    unfold Crosses
    simp only [Finset.mem_erase]
    rcases at_iff.1 he with h | h
    · exact .inr ⟨fun h' ↦ h'.1 h, fun h' ↦ h3 (h.trans h'.symm), h2.2⟩
    · exact .inl ⟨⟨fun h' ↦ h3 (h'.trans h.symm), h2.1⟩, fun h' ↦ h'.1 h⟩
  have hsame : ∀ e, ¬ AtVertex G e v → (e ∈ ports G (C.erase v) ↔ e ∈ ports G C) := by
    intro e he
    have := hat' e he
    rw [mem_ports, mem_ports]
    unfold Crosses
    simp [Finset.mem_erase, this.1, this.2]
  have hportsC : ∀ e, e ∈ ports G C ↔ e = j 0 ∨ e = j 1 ∨ e = j 2 ∨ e = j 3 := by
    intro e
    rw [← hj.2, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Fin.exists_fin_succ, eq_comm (a := e)]
    simp
  have hnj : ∀ i, i ≠ 0 → ¬ AtVertex G (j i) v := fun i hi h ↦
    hnot _ h (fun h' ↦ hi (hj.1 h')) (num_port hj i)
  have ha : AtVertex G a v := (hat a).2 (by tauto)
  have hb : AtVertex G b v := (hat b).2 (by tauto)
  have hja : ∀ i, i ≠ 0 → j i ≠ a := fun i hi h ↦ hnj i hi (h ▸ ha)
  have hjb : ∀ i, i ≠ 0 → j i ≠ b := fun i hi h ↦ hnj i hi (h ▸ hb)
  refine ⟨hvC, rfl, hat, fun e ↦ ?_, hportsC, ?_, hpc, fun e ↦ ?_, fun d hd' hne ↦ ?_⟩
  · by_cases he : AtVertex G e v
    · by_cases h0 : e = j 0
      · subst h0
        refine ⟨fun h ↦ absurd (meets_of_port h) hpc, fun h ↦ ?_⟩
        rcases h with h | h | h | h | h
        · exact absurd (hj.1 h) (by decide)
        · exact absurd (hj.1 h) (by decide)
        · exact absurd (hj.1 h) (by decide)
        · exact absurd h hpa
        · exact absurd h hpb
      · refine ⟨fun _ ↦ ?_, fun _ ↦ hcross e he h0⟩
        have := (hat e).1 he
        tauto
    · rw [hsame e he, hportsC]
      have h0 : e ≠ j 0 := fun h ↦ he (h ▸ innerEnd_at _)
      have h1 : e ≠ a := fun h ↦ he (h ▸ ha)
      have h2 : e ≠ b := fun h ↦ he (h ▸ hb)
      tauto
  · have h1 : ∀ i i', i ≠ i' → j i ≠ j i' := fun i i' h h' ↦ h (hj.1 h')
    simp [hpa, hpb, hab, hja, hjb, hj.1.eq_iff]
  · constructor
    · intro he
      by_cases h : AtVertex G e v
      · by_cases h0 : e = j 0
        · exact .inr h0
        · exact .inl (meets_of_port (hcross e h h0))
      · obtain ⟨w, hw, hw'⟩ := exists_at_of_meets he
        exact .inl (meets_of_at (Finset.mem_erase.2 ⟨fun h' ↦ h (h' ▸ hw'), hw⟩) hw')
    · rintro (h | h)
      · exact meets_mono (Finset.erase_subset _ _) h
      · exact h ▸ meets_of_port hp
  · -- restoring `v`
    obtain ⟨x, hxa, hxb⟩ := exists_third (d a) (d b)
    have hc : IsShoreColouring G C fun e ↦ if e = j 0 then x else d e := by
      constructor
      · intro w hw e f hef he hf
        beta_reduce
        by_cases hwv : w = v
        · subst hwv
          have he' := (hat e).1 he
          have hf' := (hat f).1 hf
          rcases he' with rfl | rfl | rfl <;> rcases hf' with rfl | rfl | rfl
          · exact absurd rfl hef
          · simpa [hpa.symm] using hxa.symm
          · simpa [hpb.symm] using hxb.symm
          · simpa [hpa.symm] using hxa
          · exact absurd rfl hef
          · simpa [hpa.symm, hpb.symm] using hne
          · simpa [hpb.symm] using hxb
          · simpa [hpa.symm, hpb.symm] using hne.symm
          · exact absurd rfl hef
        · have hw' : w ∈ C.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
          have hne : ∀ g, AtVertex G g w → g ≠ j 0 := fun g hg h' ↦
            hpc (h' ▸ meets_of_at hw' hg)
          simp only [hne e he, hne f hf, ↓reduceIte]
          exact hd'.1 w hw' e f hef he hf
      · intro e he
        have h0 : e ≠ j 0 := fun h ↦ he (h ▸ meets_of_port hp)
        simp only [h0, ↓reduceIte]
        exact hd'.2 e fun h ↦ he (meets_mono (Finset.erase_subset _ _) h)
    have := hiso _ hc
    have h2 : j 2 ≠ j 0 := fun h ↦ absurd (hj.1 h) (by decide)
    have h3 : j 3 ≠ j 0 := fun h ↦ absurd (hj.1 h) (by decide)
    simpa [h2, h3] using this

/-- The conclusion of Lemma 6.5. -/
def HasSign (G : LoopMultigraph V E) (C : Finset V) (v : V) (p q r s : E) (X Y Z : Fin 3) (y : ℤ) :
    Prop :=
  ∃ (c : E → Fin 3) (U : E → ℤ), IsShoreColouring G C c ∧ c p = X ∧ c q = X ∧ c r = Z ∧ c s = Z ∧
    Directs G C c Y Z U ∧ valueAt G U r (innerEnd G C r) = -1 ∧ valueAt G U s (innerEnd G C s) = 1 ∧
    ∃ e, AtVertex G e v ∧ c e = Y ∧ valueAt G U e v = y

/-- Restoring `v` in a colouring of `C'` with a direction. -/
theorem hasSign_of (h : Hole G C C' v p q r s a b) (hG : IsSnark G) {X Y Z : Fin 3} (hXY : X ≠ Y)
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {d : E → Fin 3} (hc : IsShoreColouring G C' d) (hq : d q = X)
    (hr : d r = Z) (hs : d s = Z) (ha : d a = Y) (hb : d b = Z) {U : E → ℤ}
    (hU : Directs G C' d Y Z U) (h1 : valueAt G U r (innerEnd G C' r) = -1)
    (h2 : valueAt G U s (innerEnd G C' s) = 1)
    (h3 : valueAt G U a v + valueAt G U b v = 0) : HasSign G C v p q r s X Y Z (valueAt G U a v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpq, hpr, hps, hpa, -⟩ := h.ne
  refine ⟨_, U, h.extend_colouring hc (x := X) (by rw [ha, hb]; exact hYZ) (by rw [ha]; exact hXY)
    (by rw [hb]; exact hXZ), ?_, ?_, ?_, ?_, h.extend_directs hG.simple.loopless hXY hXZ hU h3,
    ?_, ?_, a, (h.at_v a).2 (by tauto), ?_, rfl⟩
  · simp
  · simpa [hpq.symm] using hq
  · simpa [hpr.symm] using hr
  · simpa [hps.symm] using hs
  · rwa [h.inner_eq ((h.portsC r).2 (by tauto)) ((h.ports' r).2 (by tauto))]
  · rwa [h.inner_eq ((h.portsC s).2 (by tauto)) ((h.ports' s).2 (by tauto))]
  · simpa [hpa.symm] using ha

/-- In a colouring of `C'` with the colours `X, Z, Z, Y, Z` on `q, r, s, a, b` for which the
`YZ`-path from `r` does not end at `s`: if `a` is joined to `s`, the sign is `1`, and if `a` is joined
to `r`, it is `-1`. -/
theorem realize_aux (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v})
    (hkd : KempeDirectStatement.{u, v}) (hG : IsSnark G)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {d : E → Fin 3}
    (hc : IsShoreColouring G C' d) (hq : d q = X) (hr : d r = Z) (hs : d s = Z) (ha : d a = Y)
    (hb : d b = Z) (hrs : ¬ SameKempe G C' d Y Z r s) :
    (SameKempe G C' d Y Z s a ∧ HasSign G C v p q r s X Y Z 1) ∨
      (SameKempe G C' d Y Z r a ∧ HasSign G C v p q r s X Y Z (-1)) := by
  obtain ⟨hqr, hqs, hqa, hqb, nrs, hra, hrb, hsa, hsb, hab, -⟩ := h.ne
  have pr : r ∈ ports G C' := (h.ports' r).2 (by tauto)
  have ps : s ∈ ports G C' := (h.ports' s).2 (by tauto)
  have pa : a ∈ ports G C' := (h.ports' a).2 (by tauto)
  have pb : b ∈ ports G C' := (h.ports' b).2 (by tauto)
  have hsymm := (hk V E G C' d Y Z hG.cubic hG.simple hc hYZ).1
  have hqc : ¬ (d q = Y ∨ d q = Z) := by rw [hq]; tauto
  obtain ⟨U, hU, h1, h2⟩ := direct_two hkd hG hc hYZ (innerEnd_at (S := C') r)
    (innerEnd_at (S := C') s) (meets_of_port pr) (meets_of_port ps) (.inr hr) (.inr hs) hrs
    (fun h' ↦ hrs (hsymm _ _ h')) (y := -1) (z := 1) (.inr rfl) (.inl rfl)
  obtain ⟨f, hf, hfr, hfc, e1, e2, -⟩ := kempe_end hk hG hc hYZ pr (.inr hr)
  obtain ⟨g, hg, hgs, hgc, e3, e4, -⟩ := kempe_end hk hG hc hYZ ps (.inr hs)
  have hf' : f = a ∨ f = b := by
    rcases (h.ports' f).1 hf with h' | h' | h' | h' | h'
    · exact absurd (h' ▸ hfc) hqc
    · exact absurd h' hfr
    · exact absurd (h' ▸ e1) hrs
    · exact .inl h'
    · exact .inr h'
  have hg' : g = a ∨ g = b := by
    rcases (h.ports' g).1 hg with h' | h' | h' | h' | h'
    · exact absurd (h' ▸ hgc) hqc
    · exact absurd (h' ▸ e4) hrs
    · exact absurd h' hgs
    · exact .inl h'
    · exact .inr h'
  have hfg : f ≠ g := fun h' ↦ hrs (e1.trans (h' ▸ e4))
  have o1 := direct_opp hkd hG hc hYZ hU pr hf hfr.symm (.inr hr) e1
  have o2 := direct_opp hkd hG hc hYZ hU ps hg hgs.symm (.inr hs) e3
  have va := h.value_v U
  have vb := h.swap_ab.value_v U
  rcases hf' with rfl | rfl <;> rcases hg' with rfl | rfl
  · exact absurd rfl hfg
  · refine .inr ⟨e1, ?_⟩
    have := hasSign_of h hG hXY hXZ hYZ hc hq hr hs ha hb hU h1 h2 (by omega)
    rwa [show valueAt G U f v = -1 by omega] at this
  · refine .inl ⟨e3, ?_⟩
    have := hasSign_of h hG hXY hXZ hYZ hc hq hr hs ha hb hU h1 h2 (by omega)
    rwa [show valueAt G U g v = 1 by omega] at this
  · exact absurd rfl hfg

/-- `|𝒩_Z'| > 0` gives `n⁺ > 0`, and `|𝒩_Y'| > 0` gives `n⁻ > 0`. -/
theorem realize (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v})
    (hkd : KempeDirectStatement.{u, v}) (hG : IsSnark G)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {d : E → Fin 3} :
    ((IsN G C' q r s a b X Y Z Z d ∧ ¬ SameKempe G C' d Y Z r s) → HasSign G C v p q r s X Y Z 1) ∧
      ((IsN G C' q r s a b X Y Z Y d ∧ ¬ SameKempe G C' d Y Z r s) →
        HasSign G C v p q r s X Y Z (-1)) := by
  -- the switch on the path of `s`, whose other end is `a`
  have key : ∀ a b, Hole G C C' v p q r s a b → ∀ i, (i = Y ∨ i = Z) →
      IsN G C' q r s a b X Y Z i d → ¬ SameKempe G C' d Y Z r s → SameKempe G C' d Y Z s a →
      (i = Z → HasSign G C v p q r s X Y Z 1) ∧ (i = Y → HasSign G C v p q r s X Y Z (-1)) := by
    intro a b h i hi ⟨hc, hq, hr, hs, ha, hb⟩ hrs hsa'
    obtain ⟨hqr, hqs, hqa, hqb, nrs, hra, hrb, hsa, hsb, hab, -⟩ := h.ne
    have pq : q ∈ ports G C' := (h.ports' q).2 (by tauto)
    have pr : r ∈ ports G C' := (h.ports' r).2 (by tauto)
    have ps : s ∈ ports G C' := (h.ports' s).2 (by tauto)
    have pa : a ∈ ports G C' := (h.ports' a).2 (by tauto)
    have pb : b ∈ ports G C' := (h.ports' b).2 (by tauto)
    obtain ⟨f, -, hfs, -, -, e2, huniq, c', hc', c1, c2, c3, hsame⟩ :=
      kempe_end hk hG hc hYZ ps (.inl hs)
    have hf : a = f := (huniq a pa hsa').resolve_left hsa.symm
    subst hf
    rw [hs, Equiv.swap_apply_left] at c1
    have c4 := (c3 q pq hqs hqa).trans hq
    have c5 := (c3 r pr nrs hra).trans hr
    have c6 := (c3 b pb hsb.symm hab.symm).trans hb
    rw [ha] at c2
    have hrs' : ¬ SameKempe G C' c' Y Z r s := fun h' ↦ hrs ((hsame _ _).1 h')
    have hra' : ¬ SameKempe G C' c' Y Z r a := fun h' ↦ hrs (((hsame _ _).1 h').trans e2)
    constructor
    · rintro rfl
      rw [Equiv.swap_apply_right] at c2
      rcases realize_aux h hk hkd hG hXY hXZ hYZ hc' c4 c5 c1 c2 c6 hrs' with h' | h'
      · exact h'.2
      · exact absurd h'.1 hra'
    · rintro rfl
      rw [Equiv.swap_apply_left] at c2
      rcases realize_aux h.swap_ab hk hkd hG hXY hXZ hYZ hc' c4 c5 c1 c6 c2 hrs' with h' | h'
      · exfalso
        exact (huniq b pb ((hsame _ _).1 h'.1)).elim hsb.symm hab.symm
      · exact h'.2
  have main : ∀ i, (i = Y ∨ i = Z) → IsN G C' q r s a b X Y Z i d → ¬ SameKempe G C' d Y Z r s →
      (i = Z → HasSign G C v p q r s X Y Z 1) ∧ (i = Y → HasSign G C v p q r s X Y Z (-1)) := by
    intro i hi hd hrs
    have hc := hd.1
    obtain ⟨hqr, hqs, hqa, hqb, nrs, hra, hrb, hsa, hsb, hab, -⟩ := h.ne
    have ps : s ∈ ports G C' := (h.ports' s).2 (by tauto)
    obtain ⟨f, hf, hfs, hfc, e1, e2, -⟩ := kempe_end hk hG hc hYZ ps (.inl hd.2.2.2.1)
    rcases (h.ports' f).1 hf with h' | h' | h' | h' | h'
    · rw [h', hd.2.1] at hfc
      exact absurd hfc (by tauto)
    · exact absurd (h' ▸ e2) hrs
    · exact absurd h' hfs
    · exact key a b h i hi hd hrs (h' ▸ e1)
    · exact key b a h.swap_ab i hi
        ⟨hc, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2, hd.2.2.2.2.1⟩ hrs (h' ▸ e1)
  exact ⟨fun hd ↦ (main Z (.inr rfl) hd.1 hd.2).1 rfl, fun hd ↦ (main Y (.inl rfl) hd.1 hd.2).2 rfl⟩

/-- A colouring of `C'` with the colours `X, Z, Z, Y, Z` on `q, r, s, a, b`: either both signs are
possible, because `v` is on a circuit, or one of `𝒩_Z'`, `𝒩_Y'` is not empty. -/
theorem split_cases (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v})
    (hkd : KempeDirectStatement.{u, v}) (hG : IsSnark G)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {d : E → Fin 3}
    (hc : IsShoreColouring G C' d) (hq : d q = X) (hr : d r = Z) (hs : d s = Z) (ha : d a = Y)
    (hb : d b = Z) :
    (∀ y : ℤ, y = 1 ∨ y = -1 → HasSign G C v p q r s X Y Z y) ∨
      (∃ d, IsN G C' q r s a b X Y Z Z d ∧ ¬ SameKempe G C' d Y Z r s) ∨
      ∃ d, IsN G C' q r s a b X Y Z Y d ∧ ¬ SameKempe G C' d Y Z r s := by
  obtain ⟨hqr, hqs, hqa, hqb, nrs, hra, hrb, hsa, hsb, hab, -⟩ := h.ne
  have pq : q ∈ ports G C' := (h.ports' q).2 (by tauto)
  have pr : r ∈ ports G C' := (h.ports' r).2 (by tauto)
  have ps : s ∈ ports G C' := (h.ports' s).2 (by tauto)
  have pa : a ∈ ports G C' := (h.ports' a).2 (by tauto)
  have pb : b ∈ ports G C' := (h.ports' b).2 (by tauto)
  have hsymm := (hk V E G C' d Y Z hG.cubic hG.simple hc hYZ).1
  have hqc : ¬ (d q = Y ∨ d q = Z) := by rw [hq]; tauto
  by_cases hrs : SameKempe G C' d Y Z r s
  · left
    intro y hy
    obtain ⟨f, -, -, -, -, -, huniq, -⟩ := kempe_end hk hG hc hYZ pr (.inr hr)
    have hf : s = f := (huniq s ps hrs).resolve_left nrs.symm
    subst hf
    have hra' : ¬ SameKempe G C' d Y Z r a := fun h' ↦ (huniq a pa h').elim hra.symm hsa.symm
    obtain ⟨g, hg, hga, hgc, e3, e4, -⟩ := kempe_end hk hG hc hYZ pa (.inl ha)
    have hg' : g = b := by
      rcases (h.ports' g).1 hg with h' | h' | h' | h' | h'
      · exact absurd (h' ▸ hgc) hqc
      · exact absurd (h' ▸ e4) hra'
      · exact absurd (hrs.trans (h' ▸ e4)) hra'
      · exact absurd h' hga
      · exact h'
    subst hg'
    obtain ⟨U, hU, h1, h2⟩ := direct_two hkd hG hc hYZ (innerEnd_at (S := C') r)
      ((h.at_v a).2 (by tauto)) (meets_of_port pr) (meets_of_port pa) (.inr hr) (.inl ha) hra'
      (fun h' ↦ hra' (hsymm _ _ h')) (y := -1) (z := y) (.inr rfl) hy
    have o1 := direct_opp hkd hG hc hYZ hU pr ps nrs (.inr hr) hrs
    have o2 := direct_opp hkd hG hc hYZ hU pa hg hga.symm (.inl ha) e3
    have va := h.value_v U
    have vb := h.swap_ab.value_v U
    have := hasSign_of h hG hXY hXZ hYZ hc hq hr hs ha hb hU h1 (by omega) (by omega)
    rwa [h2] at this
  · right
    obtain ⟨f, hf, hfs, hfc, e1, e2, -, c', hc', c1, c2, c3, hsame⟩ :=
      kempe_end hk hG hc hYZ ps (.inr hs)
    have hrs' : ¬ SameKempe G C' c' Y Z r s := fun h' ↦ hrs ((hsame _ _).1 h')
    rw [hs, Equiv.swap_apply_right] at c1
    rcases (h.ports' f).1 hf with h' | h' | h' | h' | h'
    · exact absurd (h' ▸ hfc) hqc
    · exact absurd (h' ▸ e2) hrs
    · exact absurd h' hfs
    · subst h'
      rw [ha, Equiv.swap_apply_left] at c2
      exact .inl ⟨c', ⟨hc', (c3 q pq hqs hqa).trans hq, (c3 r pr nrs hra).trans hr, c1, c2,
        (c3 b pb hsb.symm hab.symm).trans hb⟩, hrs'⟩
    · subst h'
      rw [hb, Equiv.swap_apply_right] at c2
      exact .inr ⟨c', ⟨hc', (c3 q pq hqs hqb).trans hq, (c3 r pr nrs hrb).trans hr, c1,
        (c3 a pa hsa.symm hab).trans ha, c2⟩, hrs'⟩

/-- **Lemma 6.5** (`fc:lem:sign`). -/
theorem sign (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v})
    (hP : PatternsStatement.{u, v}) (hG : IsSnark G) (hcrit : IsCritical G) (hC : IsShore G C 4)
    (hd : DistinctPorts G C) (hj : IsNumbering G C j) (hiso : IsIsochromatic G C)
    (h1 : HasPattern G C j 1) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {y : ℤ}
    (hy : y = 1 ∨ y = -1) :
    HasSign G C (innerEnd G C (j 0)) (j 0) (j 1) (j 2) (j 3) X Y Z y := by
  have h0 := (isochromatic_iff hj).1 hiso
  have hpat : Pat ![X, X, Z, Z] 1 :=
    (by decide : ∀ X Z : Fin 3, X ≠ Z → Pat ![X, X, Z, Z] 1) X Z hXZ
  obtain ⟨c, hc, hcol⟩ := recolour hj h1 hpat
  obtain ⟨t, ht, hu, -⟩ := star hG.simple.loopless hG.cubic hc (innerEnd_mem (num_port hj 0))
  have c0 : c (j 0) = X := hcol 0
  have t0 : j 0 = t X := by
    have := hu (j 0) (innerEnd_at _)
    rwa [c0] at this
  have hinj : ∀ {A B : Fin 3}, A ≠ B → t A ≠ t B := fun {A B} hAB h ↦
    hAB ((ht A).2.symm.trans ((congrArg c h).trans (ht B).2))
  have hole := hole_exists hG hd hj (fun c hc ↦ (iso_eq hP hG hcrit hC hj h0 h1 hc).2)
    (a := t Y) (b := t Z) (fun f ↦ ⟨fun hf ↦ ?_, ?_⟩) (t0 ▸ hinj hXY) (t0 ▸ hinj hXZ) (hinj hYZ)
  · have hr := restrict (Finset.erase_subset (innerEnd G C (j 0)) C) hc
    have hm : ∀ e, e ∈ ports G (C.erase (innerEnd G C (j 0))) →
        (if Meets G (C.erase (innerEnd G C (j 0))) e then c e else 0) = c e := fun e he ↦
      ite_eq_left (meets_of_port he)
    have hsp := split_cases hole hk hkd hG hXY hXZ hYZ hr
      ((hm _ ((hole.ports' _).2 (by tauto))).trans (hcol 1))
      ((hm _ ((hole.ports' _).2 (by tauto))).trans (hcol 2))
      ((hm _ ((hole.ports' _).2 (by tauto))).trans (hcol 3))
      ((hm _ ((hole.ports' _).2 (by tauto))).trans (ht Y).2)
      ((hm _ ((hole.ports' _).2 (by tauto))).trans (ht Z).2)
    have hpr := primes hole hk hG hXY hXZ hYZ
    rcases hsp with h | h
    · exact h y hy
    · have hZ : ∃ d, IsN G _ (j 1) (j 2) (j 3) (t Y) (t Z) X Y Z Z d ∧ _ := h.elim id hpr.2
      obtain ⟨d, hd⟩ := hZ
      obtain ⟨d', hd'⟩ := hpr.1 ⟨d, hd⟩
      rcases hy with rfl | rfl
      · exact (realize hole hk hkd hG hXY hXZ hYZ).1 hd
      · exact (realize hole hk hkd hG hXY hXZ hYZ).2 hd'
  · have := hu f hf
    rcases colour_cases hXY hXZ hYZ (c f) with h | h | h <;> rw [h] at this
    · exact .inl (this.trans t0.symm)
    · exact .inr (.inl this)
    · exact .inr (.inr this)
  · rintro (rfl | rfl | rfl)
    · exact innerEnd_at _
    · exact (ht _).1
    · exact (ht _).1

end Four
end FrankNonStrong
end GraphPuzzles
