module

public import GraphPuzzles.FrankNonStrong.AdjSix

@[expose] public section

/-!
# Lemma 3.4: a colouring in which `p` and `r` are at odd distance

The parity of the arcs of a `YZ`-circuit is replaced by the directions of the edges: if a direction
of the `YZ`-circuits is given, the `Y`-edges leave the vertices of one class and enter those of the
other (`exists_chi`).
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Adj

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation FrankPermutation.FMarks

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The two-colouring given by a direction of the `YZ`-circuits: the vertices that the `Y`-edge
leaves. -/
theorem exists_chi (hG : IsSnark G) {S : Finset V} {c : E → Fin 3} (hc : IsShoreColouring G S c)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {U : E → ℤ}
    (h0 : ∀ f, Meets G S f → c f = X → U f = 0) (h1 : ∀ f, Inside G S f → c f ≠ X → U f ≠ 0)
    (hd : ∀ w ∈ S, divergence G U w = 0) :
    ∃ χ : V → Bool, (∀ f, Inside G S f → c f ≠ X → χ (G.endAt f 0) ≠ χ (G.endAt f 1)) ∧
      ∀ w ∈ S, ∀ f, AtVertex G f w → c f = Y → (χ w = true ↔ 0 < ov G U f w) := by
  classical
  have hs := hG.simple
  let χ : V → Bool := fun w ↦ decide (∃ f, AtVertex G f w ∧ c f = Y ∧ 0 < ov G U f w)
  have hY : ∀ w ∈ S, ∀ f, AtVertex G f w → c f = Y → (χ w = true ↔ 0 < ov G U f w) := by
    intro w hw f hf hfY
    simp only [χ, decide_eq_true_eq]
    constructor
    · rintro ⟨g, hg, hgY, h⟩
      by_cases hgf : g = f
      · rwa [← hgf]
      · exact absurd (hgY.trans hfY.symm) (hc.1 w hw g f hgf hg hf)
    · exact fun h ↦ ⟨f, hf, hfY, h⟩
  have hZ : ∀ w ∈ S, ∀ f, AtVertex G f w → c f = Z → (χ w = true ↔ ov G U f w < 0) := by
    intro w hw f hf hfZ
    obtain ⟨a, b, d, h, ha, hb, hd'⟩ := cstar hG hc hw hXY hXZ hYZ
    have hfd : f = d := by
      by_contra hne
      exact hc.1 w hw f d hne hf h.atD (hfZ.trans hd'.symm)
    have h2 := hd w hw
    rw [h.div, ov_zero (h0 a (meets_of_at h.atA hw) ha)] at h2
    rw [hY w hw b h.atB hb, hfd]
    omega
  have h3 : ∀ x X Y Z : Fin 3, X ≠ Y → X ≠ Z → Y ≠ Z → x ≠ X → x = Y ∨ x = Z := by decide
  refine ⟨χ, fun f hf hfX heq ↦ ?_, hY⟩
  have h4 := ov_opp hs U (e := f) (x := G.endAt f 0) (y := G.endAt f 1) (.inl ⟨rfl, rfl⟩)
  have h5 : ov G U f (G.endAt f 0) ≠ 0 := by
    have := h1 f hf hfX
    rcases ov_cases hs U (e := f) ⟨0, rfl⟩ with h | h <;> rw [h] <;> omega
  rw [Bool.eq_iff_iff] at heq
  rcases h3 (c f) X Y Z hXY hXZ hYZ hfX with h | h
  · rw [hY _ hf.1 f ⟨0, rfl⟩ h, hY _ hf.2 f ⟨1, rfl⟩ h] at heq
    omega
  · rw [hZ _ hf.1 f ⟨0, rfl⟩ h, hZ _ hf.2 f ⟨1, rfl⟩ h] at heq
    omega

/-- The values of a direction at the outer ends of a path between two terminals. -/
theorem path_opp (hKD : KempeDirectStatement.{u, v}) (hG : IsSnark G) {S : Finset V}
    {c : E → Fin 3} (hc : IsShoreColouring G S c) {Y Z : Fin 3} (hYZ : Y ≠ Z) {U : E → ℤ}
    (hU : Directs G S c Y Z U) {f g : E} (hf : f ∈ ports G S) (hg : g ∈ ports G S) (hfg : f ≠ g)
    (hcf : c f = Y ∨ c f = Z) (h : SameKempe G S c Y Z f g) {x y : V} (hx : x ∉ S) (hy : y ∉ S)
    (hfx : AtVertex G f x) (hgy : AtVertex G g y) : ov G U f x = -ov G U g y := by
  have hs := hG.simple
  have h1 := ((hKD V E G S c Y Z hG.cubic hs hc hYZ).2 U hU).2.2 f hf g hg hfg hcf h
  obtain ⟨x', hx'⟩ := joins_of_at hfx
  obtain ⟨y', hy'⟩ := joins_of_at hgy
  have h2 : x' ∈ S := by
    have := (crosses_joins hx').1 (mem_ports.1 hf); tauto
  have h3 : y' ∈ S := by
    have := (crosses_joins hy').1 (mem_ports.1 hg); tauto
  rw [valueAt_eq hs, valueAt_eq hs, innerEnd_eq (joins_symm hx') h2 hx,
    innerEnd_eq (joins_symm hy') h3 hy] at h1
  rw [ov_opp hs U hx', ov_opp hs U hy', h1]

variable {e : E} {u v p q r s : V} {eP eQ eR eS eA eB eC eD : E}

/-- The names of `c` and `d` exchanged. -/
theorem SixTerminals.swapCD (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD) :
    SixTerminals G e u v p q r s eP eQ eR eS eA eB eD eC :=
  ⟨h.nbhd, h.critical, h.nonCritical, h.atA, h.atB, h.atD, h.atC, h.neAP, h.neBP, h.neAB, h.neDR,
    h.neCR, h.neCD.symm⟩

/-- Restoring `p` and `r`: a direction of the `YZ`-paths of `N` that continues through `p` and `r`,
and in which the `Y`-edges have opposite directions at `p` and at `r`, gives the colouring of
Lemma 3.4. -/
theorem odd_of_directs (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {c : E → Fin 3} (hc : IsShoreColouring G ({p, u, v, r} : Finset V)ᶜ c)
    (hQ : c eQ = X) (hS' : c eS = X) (hAB : c eA ≠ c eB) (hA : c eA ≠ X) (hB : c eB ≠ X)
    (hCD : c eC ≠ c eD) (hC : c eC ≠ X) (hD : c eD ≠ X) {U : E → ℤ}
    (hU : Directs G ({p, u, v, r} : Finset V)ᶜ c Y Z U)
    (h1 : ov G U eA p + ov G U eB p = 0) (h2 : ov G U eC r + ov G U eD r = 0)
    (h3 : (c eA = c eC ∧ ov G U eA p = 1 ∧ ov G U eC r = -1) ∨
      (c eA = c eD ∧ ov G U eA p = 1 ∧ ov G U eC r = 1)) :
    ∃ c', IsOddColouring G u v p r eP eQ eR eS X c' := by
  have hN := h.nbhd
  have hF := Nbhd.facts hCr hG hN
  have hs := hG.simple
  have hn := hS.nodup'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨-, -, -, nAR⟩, ⟨-, -, nBR⟩, ⟨-, nQR⟩, nSR, -⟩ := hn
  have c1 := restore1 hc hS.starR hS.outR hCD hC.symm hD.symm
  rw [hS.insR] at c1
  have c2 := restore1 c1 hS.starP hS.outP' (x := X)
    (by rw [Function.update_of_ne nAR, Function.update_of_ne nBR]; exact hAB)
    (by rw [Function.update_of_ne nAR]; exact hA.symm)
    (by rw [Function.update_of_ne nBR]; exact hB.symm)
  rw [hS.insP] at c2
  set c' := Function.update (Function.update c eR X) eP X with hc'
  have cP : c' eP = X := Function.update_self ..
  have cR : c' eR = X := by rw [hc', Function.update_of_ne hF.ePR.symm, Function.update_self]
  have cc : ∀ f, f ≠ eP → f ≠ eR → c' f = c f := fun f h1 h2 ↦ by
    rw [hc', Function.update_of_ne h1, Function.update_of_ne h2]
  have cQ : c' eQ = X := by rw [cc eQ hN.nePQ.symm nQR, hQ]
  have cS : c' eS = X := by rw [cc eS hF.ePS.symm nSR, hS']
  have h4 : ∀ x X Y Z : Fin 3, X ≠ Y → X ≠ Z → Y ≠ Z → x ≠ X → x = Y ∨ x = Z := by decide
  have uP : U eP = 0 := hU.1.1 eP fun h ↦ hS.outP (Finset.mem_filter.1 h).2.1
  have uR : U eR = 0 := hU.1.1 eR fun h ↦ hS.outR (Finset.mem_filter.1 h).2.1
  have hin : ∀ f, Inside G ({u, v} : Finset V)ᶜ f → c' f ≠ X →
      Meets G ({p, u, v, r} : Finset V)ᶜ f := by
    intro f hf hfX
    have hfP : f ≠ eP := fun h ↦ hfX (h ▸ cP)
    have hfR : f ≠ eR := fun h ↦ hfX (h ▸ cR)
    have hport : ∀ {g}, g ∈ ports G ({p, u, v, r} : Finset V)ᶜ →
        Meets G ({p, u, v, r} : Finset V)ᶜ g := fun hg ↦ by
      rcases mem_ports.1 hg with h | h
      exacts [.inl h.1, .inr h.2]
    by_cases hp : G.endAt f 0 = p
    · rcases hS.starP.only f ⟨0, hp⟩ with h | h | h
      · exact hport (hS.mem.2 (.inl h))
      · exact hport (hS.mem.2 (.inr (.inl h)))
      · exact absurd h hfP
    by_cases hr : G.endAt f 0 = r
    · rcases hS.starR.only f ⟨0, hr⟩ with h | h | h
      · exact hport (hS.mem.2 (.inr (.inr (.inr (.inr (.inl h))))))
      · exact hport (hS.mem.2 (.inr (.inr (.inr (.inr (.inr h))))))
      · exact absurd h hfR
    · have := Nbhd.mem_compl.1 hf.1
      refine .inl ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hp, this.1, this.2, hr⟩
  obtain ⟨χ, hχ, hχY⟩ := exists_chi hG c2 hXY hXZ hYZ (U := U) (fun f _ hf ↦ by
      by_cases hfP : f = eP
      · rw [hfP, uP]
      by_cases hfR : f = eR
      · rw [hfR, uR]
      rw [cc f hfP hfR] at hf
      refine hU.1.1 f fun h ↦ ?_
      rcases (Finset.mem_filter.1 h).2.2 with h | h
      exacts [hXY (hf.symm.trans h), hXZ (hf.symm.trans h)]) (fun f hf hfX ↦ by
      have hm := hin f hf hfX
      rw [cc f (fun h ↦ hfX (h ▸ cP)) fun h ↦ hfX (h ▸ cR)] at hfX
      rcases hU.1.2 f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, h4 _ X Y Z hXY hXZ hYZ hfX⟩)
        with h | h <;> rw [h] <;> decide) (fun w hw ↦ by
      by_cases hp : w = p
      · rw [hp, hS.starP.div, ov_zero uP, h1]; rfl
      by_cases hr : w = r
      · rw [hr, hS.starR.div, ov_zero uR, h2]; rfl
      · have := Nbhd.mem_compl.1 hw
        refine hU.2 w ?_
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hp, this.1, this.2, hr⟩)
  refine ⟨c', c2, cP, cQ, cR, cS, χ, hχ, fun heq ↦ ?_⟩
  rw [Bool.eq_iff_iff] at heq
  have cA := cc eA h.neAP nAR
  have cB := cc eB h.neBP nBR
  have cC := cc eC (fun h' ↦ hS.outP (h' ▸ ?_)) h.neCR
  have cD := cc eD (fun h' ↦ hS.outP (h' ▸ ?_)) h.neDR
  · have hA' := h4 _ X Y Z hXY hXZ hYZ hA
    have hB' := h4 _ X Y Z hXY hXZ hYZ hB
    have hC' := h4 _ X Y Z hXY hXZ hYZ hC
    have hD' := h4 _ X Y Z hXY hXZ hYZ hD
    have hp : c eA = Y ∧ (χ p = true ↔ 0 < ov G U eA p) ∨
        c eA = Z ∧ (χ p = true ↔ 0 < ov G U eB p) := by
      rcases hA' with h | h
      · exact .inl ⟨h, hχY p hF.hp eA hS.starP.atA (cA.trans h)⟩
      · refine .inr ⟨h, hχY p hF.hp eB hS.starP.atB (cB.trans (hB'.resolve_right fun h' ↦ ?_))⟩
        exact hAB (h.trans h'.symm)
    have hr : c eC = Y ∧ (χ r = true ↔ 0 < ov G U eC r) ∨
        c eC = Z ∧ (χ r = true ↔ 0 < ov G U eD r) := by
      rcases hC' with h | h
      · exact .inl ⟨h, hχY r hF.hr eC hS.starR.atA (cC.trans h)⟩
      · refine .inr ⟨h, hχY r hF.hr eD hS.starR.atB (cD.trans (hD'.resolve_right fun h' ↦ ?_))⟩
        exact hCD (h.trans h'.symm)
    rcases h3 with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ <;> rcases hp with ⟨h8, h9⟩ | ⟨h8, h9⟩ <;>
      rcases hr with ⟨h10, h11⟩ | ⟨h10, h11⟩
    · rw [h9, h11] at heq; omega
    · exact hYZ (h8.symm.trans (h5.trans h10))
    · exact hYZ (h10.symm.trans (h5.symm.trans h8))
    · rw [h9, h11] at heq; omega
    · exact hCD (h10.trans (h8.symm.trans h5))
    · rw [h9, h11] at heq; omega
    · rw [h9, h11] at heq; omega
    · exact hCD (h10.trans (h8.symm.trans h5))
  · rcases mem_ports.1 (hS.mem.2 (.inr (.inr (.inr (.inr (.inr rfl))))) :
      eD ∈ ports G ({p, u, v, r} : Finset V)ᶜ) with h | h
    exacts [.inl h.1, .inr h.2]
  · rcases mem_ports.1 (hS.mem.2 (.inr (.inr (.inr (.inr (.inl rfl))))) :
      eC ∈ ports G ({p, u, v, r} : Finset V)ᶜ) with h | h
    exacts [.inl h.1, .inr h.2]

/-- The last step of the proof of Lemma 3.4: two paths from `a` to `c` and from `b` to `d`, each
with equal colours at its ends. -/
theorem odd_same (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {c : E → Fin 3} (hc : IsShoreColouring G ({p, u, v, r} : Finset V)ᶜ c)
    (hQ : c eQ = X) (hS' : c eS = X) (hA : c eA = Y ∨ c eA = Z) (hB : c eB = Y ∨ c eB = Z)
    (hAB : c eA ≠ c eB) (hAC : c eA = c eC) (hBD : c eB = c eD)
    (pAC : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eA eC)
    (pBD : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eB eD) :
    ∃ c', IsOddColouring G u v p r eP eQ eR eS X c' := by
  have hs := hG.simple
  have hn := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨nAB, -, -, nAC, -⟩, ⟨-, -, nBC, nBD⟩, -, -, nCD, -⟩ := hn
  have mA := hS.mem.2 (.inl rfl)
  have mB := hS.mem.2 (.inr (.inl rfl))
  have mC := hS.mem.2 (.inr (.inr (.inr (.inr (.inl rfl)))))
  have mD := hS.mem.2 (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hm : ∀ {f}, f ∈ ports G ({p, u, v, r} : Finset V)ᶜ →
      Meets G ({p, u, v, r} : Finset V)ᶜ f := fun hf ↦ by
    rcases mem_ports.1 hf with h | h
    exacts [.inl h.1, .inr h.2]
  obtain ⟨hsym, h1, -⟩ := hK V E G _ c Y Z hG.cubic hs hc hYZ
  have pAB : ¬ SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eA eB := fun h ↦
    nBC ((h1 eA mA hA).unique ⟨mB, Ne.symm nAB, h⟩ ⟨mC, Ne.symm nAC, pAC⟩)
  obtain ⟨U, hU, hUA⟩ := (hKD V E G _ c Y Z hG.cubic hs hc hYZ).1 {eA, eB}
    (fun f ↦ if f = eA then sg G eA p else -1 * sg G eB p)
    (by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact ⟨hm mA, hA⟩
      · rw [Finset.mem_singleton.1 hf]; exact ⟨hm mB, hB⟩)
    (by
      intro f hf g hg hfg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf hg
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
      · rfl
      · exact absurd hfg pAB
      · exact absurd (hsym _ _ hfg) pAB
      · rfl)
    (by
      intro f _
      split_ifs
      · exact sg_cases _ _
      · rcases sg_cases (G := G) eB p with h | h <;> simp [h])
  have vA : ov G U eA p = 1 := ov_sg hs h.atA 1 (by rw [hUA eA (by simp)]; simp)
  have vB : ov G U eB p = -1 :=
    ov_sg hs h.atB (-1) (by rw [hUA eB (by simp)]; simp [Ne.symm nAB])
  have hp : p ∉ ({p, u, v, r} : Finset V)ᶜ := by simp
  have hr : r ∉ ({p, u, v, r} : Finset V)ᶜ := by simp
  have vC := path_opp hKD hG hc hYZ hU mA mC nAC hA pAC hp hr h.atA h.atC
  have vD := path_opp hKD hG hc hYZ hU mB mD nBD hB pBD hp hr h.atB h.atD
  have hne : ∀ x, x = Y ∨ x = Z → x ≠ X := fun x h h' ↦ by
    rcases h with h | h
    exacts [hXY (h'.symm.trans h), hXZ (h'.symm.trans h)]
  exact odd_of_directs hCr hG h hS hXY hXZ hYZ hc hQ hS' hAB (hne _ hA) (hne _ hB)
    (hAC ▸ hBD ▸ hAB) (hAC ▸ hne _ hA) (hBD ▸ hne _ hB) hU (by omega) (by omega)
    (.inl ⟨hAC, vA, by omega⟩)

/-- If the `YZ`-path of `a` ends at `b`, then `p` and `r` are on different circuits. -/
theorem odd_apart (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {c : E → Fin 3} (hc : IsShoreColouring G ({p, u, v, r} : Finset V)ᶜ c)
    (hQ : c eQ = X) (hS' : c eS = X) (hA : c eA = Y ∨ c eA = Z) (hB : c eB = Y ∨ c eB = Z)
    (hC : c eC = Y ∨ c eC = Z) (hD : c eD = Y ∨ c eD = Z) (hAB : c eA ≠ c eB) (hCD : c eC ≠ c eD)
    (pAB : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eA eB) :
    ∃ c', IsOddColouring G u v p r eP eQ eR eS X c' := by
  have hs := hG.simple
  have hn := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨nAB, -, -, nAC, nAD⟩, ⟨-, -, nBC, nBD⟩, -, -, nCD, -⟩ := hn
  have mA := hS.mem.2 (.inl rfl)
  have mB := hS.mem.2 (.inr (.inl rfl))
  have mC := hS.mem.2 (.inr (.inr (.inr (.inr (.inl rfl)))))
  have mD := hS.mem.2 (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hm : ∀ {f}, f ∈ ports G ({p, u, v, r} : Finset V)ᶜ →
      Meets G ({p, u, v, r} : Finset V)ᶜ f := fun hf ↦ by
    rcases mem_ports.1 hf with h | h
    exacts [.inl h.1, .inr h.2]
  have hne : ∀ x, x = Y ∨ x = Z → x ≠ X := fun x h h' ↦ by
    rcases h with h | h
    exacts [hXY (h'.symm.trans h), hXZ (h'.symm.trans h)]
  obtain ⟨hsym, h1, -⟩ := hK V E G _ c Y Z hG.cubic hs hc hYZ
  have pAC : ¬ SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eA eC := fun h ↦
    nBC ((h1 eA mA hA).unique ⟨mB, Ne.symm nAB, pAB⟩ ⟨mC, Ne.symm nAC, h⟩)
  have pCD : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eC eD := by
    obtain ⟨f, ⟨hf, hfC, hCf⟩, -⟩ := h1 eC mC hC
    have hfX := hne _ (kempe_colour hCf hfC)
    rcases hS.mem.1 hf with h | h | h | h | h | h
    · exact absurd (hsym _ _ (h ▸ hCf)) pAC
    · exact absurd (pAB.trans (hsym _ _ (h ▸ hCf))) pAC
    · exact absurd (h ▸ hQ) hfX
    · exact absurd (h ▸ hS') hfX
    · exact absurd h hfC
    · exact h ▸ hCf
  let k : ℤ := if c eA = c eC then -1 else 1
  have hk : k = 1 ∨ k = -1 := by simp only [k]; split_ifs <;> simp
  obtain ⟨U, hU, hUA⟩ := (hKD V E G _ c Y Z hG.cubic hs hc hYZ).1 {eA, eC}
    (fun f ↦ if f = eA then sg G eA p else k * sg G eC r)
    (by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact ⟨hm mA, hA⟩
      · rw [Finset.mem_singleton.1 hf]; exact ⟨hm mC, hC⟩)
    (by
      intro f hf g hg hfg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf hg
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
      · rfl
      · exact absurd hfg pAC
      · exact absurd (hsym _ _ hfg) pAC
      · rfl)
    (by
      intro f _
      split_ifs
      · exact sg_cases _ _
      · rcases sg_cases (G := G) eC r with h | h <;> rcases hk with h' | h' <;> simp [h, h'])
  have vA : ov G U eA p = 1 := ov_sg hs h.atA 1 (by rw [hUA eA (by simp)]; simp)
  have vC : ov G U eC r = k := ov_sg hs h.atC k (by rw [hUA eC (by simp)]; simp [Ne.symm nAC])
  have hp : p ∉ ({p, u, v, r} : Finset V)ᶜ := by simp
  have hr : r ∉ ({p, u, v, r} : Finset V)ᶜ := by simp
  have vB := path_opp hKD hG hc hYZ hU mA mB nAB hA pAB hp hp h.atA h.atB
  have vD := path_opp hKD hG hc hYZ hU mC mD nCD hC pCD hr hr h.atC h.atD
  refine odd_of_directs hCr hG h hS hXY hXZ hYZ hc hQ hS' hAB (hne _ hA) (hne _ hB)
    hCD (hne _ hC) (hne _ hD) hU (by omega) (by omega) ?_
  have h2 : ∀ a c d Y Z : Fin 3, (a = Y ∨ a = Z) → (c = Y ∨ c = Z) → (d = Y ∨ d = Z) → c ≠ d →
      a ≠ c → a = d := by decide
  by_cases hAC : c eA = c eC
  · exact .inl ⟨hAC, vA, by rw [vC]; simp [k, hAC]⟩
  · exact .inr ⟨h2 _ _ _ Y Z hA hC hD hCD hAC, vA, by rw [vC]; simp [k, hAC]⟩

/-- Two paths join `a` to `c` and `b` to `d`, and all four terminals have the colour `Y`: switch one
path. -/
theorem odd_crossing (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {c : E → Fin 3}
    (hc : c ∈ sixClass G ({p, u, v, r} : Finset V)ᶜ eA eB eQ eS eC eD X Y Y)
    (pAC : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eA eC)
    (pBD : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eB eD) :
    ∃ c', IsOddColouring G u v p r eP eQ eR eS X c' := by
  obtain ⟨hc, hQ, hS', hA, hB, hC, hD⟩ := mem_six.1 hc
  have hn := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨nAB, nAQ, nAS, nAC, nAD⟩, ⟨-, -, nBC, -⟩, ⟨-, nQC, -⟩, ⟨nSC, -⟩, nCD, -⟩ := hn
  obtain ⟨hs, h2, -, h3⟩ := (hK V E G _ c Y Z hG.cubic hG.simple hc hYZ).2.2 eA
  obtain ⟨h4, h5, h6⟩ := h3 eC (hS.mem.2 (by simp)) (hS.mem.2 (by simp)) (Ne.symm nAC) pAC
  have h7 := h6 eB (hS.mem.2 (by simp)) (Ne.symm nAB) nBC
  have h8 := h6 eD (hS.mem.2 (by simp)) (Ne.symm nAD) (Ne.symm nCD)
  have h9 := h6 eQ (hS.mem.2 (by simp)) (Ne.symm nAQ) nQC
  have h10 := h6 eS (hS.mem.2 (by simp)) (Ne.symm nAS) nSC
  rw [hA, Equiv.swap_apply_left] at h4
  rw [hC, Equiv.swap_apply_left] at h5
  rw [hB] at h7
  rw [hD] at h8
  exact odd_same hK hKD hCr hG h hS hXY hXZ hYZ hs (h9.trans hQ) (h10.trans hS') (.inr h4)
    (.inl h7) (by rw [h4, h7]; exact hYZ.symm) (h4.trans h5.symm) (h7.trans h8.symm)
    ((h2 _ _).2 pAC) ((h2 _ _).2 pBD)

open Classical in
/-- The colouring of `N` has two paths from `a` to `c` and from `b` to `d`. -/
theorem odd_through (hCo : CrossingCountStatement.{u, v}) (hK : KempeStatement.{u, v})
    (hKD : KempeDirectStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD)
    (hS : Six G u v p r e eP eQ eR eS eA eB eC eD)
    (hS2 : Six G u v p r e eP eQ eR eS eA eB eD eC) {X Y Z : Fin 3} (hXY : X ≠ Y)
    (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {c : E → Fin 3} (hc : IsShoreColouring G ({p, u, v, r} : Finset V)ᶜ c)
    (hQ : c eQ = X) (hS' : c eS = X) (hA : c eA = Y ∨ c eA = Z) (hB : c eB = Y ∨ c eB = Z)
    (hC : c eC = Y ∨ c eC = Z) (hD : c eD = Y ∨ c eD = Z) (hAB : c eA ≠ c eB) (hCD : c eC ≠ c eD)
    (pAC : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eA eC)
    (pBD : SameKempe G ({p, u, v, r} : Finset V)ᶜ c Y Z eB eD) :
    ∃ c', IsOddColouring G u v p r eP eQ eR eS X c' := by
  have hcol : ∀ a b c d Y Z : Fin 3, (a = Y ∨ a = Z) → (b = Y ∨ b = Z) → (c = Y ∨ c = Z) →
      (d = Y ∨ d = Z) → a ≠ b → c ≠ d →
      (a = c ∧ b = d) ∨ (a = Z ∧ b = Y ∧ c = Y ∧ d = Z) ∨ (a = Y ∧ b = Z ∧ c = Z ∧ d = Y) := by
    decide
  have hn := hS.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨nAB, nAQ, nAS, nAC, nAD⟩, ⟨nBQ, nBS, nBC, nBD⟩, ⟨-, nQC, nQD⟩, ⟨nSC, nSD⟩, nCD, -⟩ := hn
  have hsw := (hK V E G _ c Y Z hG.cubic hG.simple hc hYZ).2.2
  -- a crossing colouring in `N_Z`
  have key : (∃ c ∈ sixClass G ({p, u, v, r} : Finset V)ᶜ eA eB eQ eS eC eD X Y Z,
      IsCrossing G ({p, u, v, r} : Finset V)ᶜ eA eB eC eD Y Z c) →
      ∃ c', IsOddColouring G u v p r eP eQ eR eS X c' := by
    rintro ⟨c1, h1, h2⟩
    have h3 := (hCo V E G hG e u v p q r s eP eQ eR eS eA eB eC eD h X Y Z hXY hXZ hYZ).2.2
    have h4 := Finset.card_pos.2 ⟨c1, Finset.mem_filter.2 ⟨h1, h2⟩⟩
    rw [← h3] at h4
    obtain ⟨c2, h5⟩ := Finset.card_pos.1 h4
    obtain ⟨h5, h6 | h6⟩ := Finset.mem_filter.1 h5
    · exact odd_crossing hK hKD hCr hG h hS hXY hXZ hYZ h5 h6.1 h6.2
    · refine odd_crossing hK hKD hCr hG (SixTerminals.swapCD h) hS2 hXY hXZ hYZ ?_ h6.1 h6.2
      have := mem_six.1 h5
      exact mem_six.2 ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1,
        this.2.2.2.2.2.2, this.2.2.2.2.2.1⟩
  rcases hcol _ _ _ _ Y Z hA hB hC hD hAB hCD with ⟨h1, h2⟩ | ⟨a1, b1, c1, d1⟩ | ⟨a1, b1, c1, d1⟩
  · exact odd_same hK hKD hCr hG h hS hXY hXZ hYZ hc hQ hS' hA hB hAB h1 h2 pAC pBD
  · obtain ⟨hs, -, -, h3⟩ := hsw eA
    obtain ⟨h4, h5, h6⟩ := h3 eC (hS.mem.2 (by simp)) (hS.mem.2 (by simp)) (Ne.symm nAC) pAC
    refine key ⟨switchAt G _ c Y Z eA, mem_six.2 ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (crossing_switch hK hG hYZ hc eA).2 (.inl ⟨pAC, pBD⟩)⟩
    · exact (h6 eQ (hS.mem.2 (by simp)) (Ne.symm nAQ) nQC).trans hQ
    · exact (h6 eS (hS.mem.2 (by simp)) (Ne.symm nAS) nSC).trans hS'
    · rw [h4, a1, Equiv.swap_apply_right]
    · exact (h6 eB (hS.mem.2 (by simp)) (Ne.symm nAB) nBC).trans b1
    · rw [h5, c1, Equiv.swap_apply_left]
    · exact (h6 eD (hS.mem.2 (by simp)) (Ne.symm nAD) (Ne.symm nCD)).trans d1
  · obtain ⟨hs, -, -, h3⟩ := hsw eB
    obtain ⟨h4, h5, h6⟩ := h3 eD (hS.mem.2 (by simp)) (hS.mem.2 (by simp)) (Ne.symm nBD) pBD
    refine key ⟨switchAt G _ c Y Z eB, mem_six.2 ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (crossing_switch hK hG hYZ hc eB).2 (.inl ⟨pAC, pBD⟩)⟩
    · exact (h6 eQ (hS.mem.2 (by simp)) (Ne.symm nBQ) nQD).trans hQ
    · exact (h6 eS (hS.mem.2 (by simp)) (Ne.symm nBS) nSD).trans hS'
    · exact (h6 eA (hS.mem.2 (by simp)) nAB nAD).trans a1
    · rw [h4, b1, Equiv.swap_apply_right]
    · exact (h6 eC (hS.mem.2 (by simp)) (Ne.symm nBC) nCD).trans c1
    · rw [h5, d1, Equiv.swap_apply_left]

/-- **Lemma 3.4** (`adj:odd`). -/
theorem oddDistance_core (hb : SnarkBasicStatement.{u, v})
    (hr : ColourRestrictStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) : OddDistanceStatement.{u, v} := by
  have hCo := crossingCount_core hb hr hPa hK hCr
  intro V E _ _ _ _ G hG e u v p q r s eP eQ eR eS hN hcrit hnon X
  obtain ⟨Y, Z, hXY, hXZ, hYZ⟩ := compl_nonempty_colours X
  have hF := Nbhd.facts hCr hG hN
  obtain ⟨φ, hφ, φP, φQ, φR, φS⟩ :=
    (((hCr V E G hG e u v p q r s eP eQ eR eS hN).2 hcrit).2 X Y hXY).1
  obtain ⟨eA, eB, sP, φA, φB⟩ := starT hG hφ hF.hp (at_right hN.up) φP hXY hXZ hYZ
  obtain ⟨eC, eD, sR, φC, φD⟩ := starT hG hφ hF.hr (at_right hN.vr) φR hXY hXZ hYZ
  have h : SixTerminals G e u v p q r s eP eQ eR eS eA eB eC eD :=
    ⟨hN, hcrit, hnon, sP.atB, sP.atD, sR.atB, sR.atD, sP.ab.symm, sP.ad.symm, sP.bd, sR.ab.symm,
      sR.ad.symm, sR.bd⟩
  have hS := six hb hCr hG h
  have hS2 := six hb hCr hG (SixTerminals.swapCD h)
  have hsub : ({p, u, v, r} : Finset V)ᶜ ⊆ ({u, v} : Finset V)ᶜ := by
    refine Finset.compl_subset_compl.2 fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hc := cutDown_shore hφ hsub
  have hcol : ∀ {f}, f ∈ ports G ({p, u, v, r} : Finset V)ᶜ →
      cutDown G ({p, u, v, r} : Finset V)ᶜ φ f = φ f := fun hf ↦ cutDown_of φ (by
    rcases mem_ports.1 hf with h | h
    exacts [.inl h.1, .inr h.2])
  have cA := (hcol (hS.mem.2 (.inl rfl))).trans φA
  have cB := (hcol (hS.mem.2 (.inr (.inl rfl)))).trans φB
  have cQ := (hcol (hS.mem.2 (.inr (.inr (.inl rfl))))).trans φQ
  have cS := (hcol (hS.mem.2 (.inr (.inr (.inr (.inl rfl)))))).trans φS
  have cC := (hcol (hS.mem.2 (.inr (.inr (.inr (.inr (.inl rfl))))))).trans φC
  have cD := (hcol (hS.mem.2 (.inr (.inr (.inr (.inr (.inr rfl))))))).trans φD
  have hAB := cA.trans_ne (hYZ.trans_eq cB.symm)
  have hCD := cC.trans_ne (hYZ.trans_eq cD.symm)
  by_cases pAB : SameKempe G ({p, u, v, r} : Finset V)ᶜ
      (cutDown G ({p, u, v, r} : Finset V)ᶜ φ) Y Z eA eB
  · exact odd_apart hK hKD hCr hG h hS hXY hXZ hYZ hc cQ cS (.inl cA) (.inr cB) (.inl cC) (.inr cD)
      hAB hCD pAB
  · obtain ⟨hsym, h1, -⟩ := hK V E G _ _ Y Z hG.cubic hG.simple hc hYZ
    have hn := hS.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨nAB, -, -, nAC, nAD⟩, ⟨-, -, nBC, nBD⟩, -, -, nCD, -⟩ := hn
    have mA := hS.mem.2 (.inl rfl)
    have mB := hS.mem.2 (.inr (.inl rfl))
    have hX : ∀ {f g : E}, SameKempe G ({p, u, v, r} : Finset V)ᶜ
        (cutDown G ({p, u, v, r} : Finset V)ᶜ φ) Y Z f g → g ≠ f →
        cutDown G ({p, u, v, r} : Finset V)ᶜ φ g ≠ X := fun h1 h2 h3 ↦ by
      rcases kempe_colour h1 h2 with h | h
      exacts [hXY (h3.symm.trans h), hXZ (h3.symm.trans h)]
    obtain ⟨f, ⟨hf, hfA, hAf⟩, huA⟩ := h1 eA mA (.inl cA)
    obtain ⟨g, ⟨hg, hgB, hBg⟩, huB⟩ := h1 eB mB (.inr cB)
    have hfg : f ≠ g := fun h' ↦ pAB (hAf.trans (hsym _ _ (h' ▸ hBg)))
    have hf' : f = eC ∨ f = eD := by
      rcases hS.mem.1 hf with h | h | h | h | h | h
      · exact absurd h hfA
      · exact absurd (h ▸ hAf) pAB
      · exact absurd (h ▸ cQ) (hX hAf hfA)
      · exact absurd (h ▸ cS) (hX hAf hfA)
      · exact .inl h
      · exact .inr h
    have hg' : g = eC ∨ g = eD := by
      rcases hS.mem.1 hg with h | h | h | h | h | h
      · exact absurd (hsym _ _ (h ▸ hBg)) pAB
      · exact absurd h hgB
      · exact absurd (h ▸ cQ) (hX hBg hgB)
      · exact absurd (h ▸ cS) (hX hBg hgB)
      · exact .inl h
      · exact .inr h
    rcases hf' with rfl | rfl <;> rcases hg' with rfl | rfl
    · exact absurd rfl hfg
    · exact odd_through hCo hK hKD hCr hG h hS hS2 hXY hXZ hYZ hc cQ cS (.inl cA) (.inr cB)
        (.inl cC) (.inr cD) hAB hCD hAf hBg
    · exact odd_through hCo hK hKD hCr hG (SixTerminals.swapCD h) hS2 hS hXY hXZ hYZ hc cQ cS
        (.inl cA) (.inr cB) (.inr cD) (.inl cC) hAB hCD.symm hAf hBg
    · exact absurd rfl hfg

/-- **Theorem 3.5** (`thm:adjacent`) from Lemmas 3.1 and 3.4. -/
theorem adjacent_of (hb : SnarkBasicStatement.{u, v}) (hCri : CriterionStatement.{u, v})
    (hOdd : OddDistanceStatement.{u, v}) : AdjacentStatement.{u, v} := by
  intro V E _ _ _ _ G hG e f i j hij he hf
  obtain ⟨w, hw⟩ := joins_of_at (G := G) (e := e) ⟨i, rfl⟩
  obtain ⟨p, q, r, s, eP, eQ, eR, eS, hN, h1, -⟩ := ((hb V E G).2 hG).2.2.2.1 e _ w hw
  rcases (h1 f).1 ⟨j, hij.symm⟩ with rfl | rfl | rfl
  · exact absurd he hf
  · obtain ⟨c, hc⟩ := hOdd V E G hG e _ w p q r s f eQ eR eS hN he hf 0
    exact hCri V E G hG e _ w p q r s f eQ eR eS hN he 0 c hc
  · obtain ⟨c, hc⟩ := hOdd V E G hG e _ w q p r s f eP eR eS (Nbhd.swapP hN) he hf 0
    exact hCri V E G hG e _ w q p r s f eP eR eS (Nbhd.swapP hN) he 0 c hc

end Adj
end FrankNonStrong
end GraphPuzzles
