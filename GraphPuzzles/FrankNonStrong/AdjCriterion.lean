module

public import GraphPuzzles.FrankNonStrong.AdjExtend

@[expose] public section

/-!
# Lemma 3.1: the orientation criterion
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Adj

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation FrankPermutation.FMarks

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-! ### The surroundings of an edge -/

namespace Nbhd

variable {e : E} {u v p q r s : V} {eP eQ eR eS : E}

/-- The same edge with the names of its ends exchanged. -/
theorem flip (h : EdgeNbhd G e u v p q r s eP eQ eR eS) : EdgeNbhd G e v u r s p q eR eS eP eQ :=
  ⟨joins_symm h.mid, h.vr, h.vs, h.up, h.uq, h.neR, h.neS, h.neP, h.neQ, h.neRS, h.nePQ⟩

/-- The names of `p` and `q` exchanged. -/
theorem swapP (h : EdgeNbhd G e u v p q r s eP eQ eR eS) : EdgeNbhd G e u v q p r s eQ eP eR eS :=
  ⟨h.mid, h.uq, h.up, h.vr, h.vs, h.neQ, h.neP, h.neR, h.neS, h.nePQ.symm, h.neRS⟩

theorem starU (hG : IsSnark G) (h : EdgeNbhd G e u v p q r s eP eQ eR eS) : Star G u e eP eQ :=
  star_of (hG.cubic u) (at_left h.mid) (at_left h.up) (at_left h.uq) h.neP.symm h.neQ.symm h.nePQ

theorem starV (hG : IsSnark G) (h : EdgeNbhd G e u v p q r s eP eQ eR eS) : Star G v e eR eS :=
  starU hG (flip h)

theorem mem_compl {x : V} : x ∈ ({u, v} : Finset V)ᶜ ↔ x ≠ u ∧ x ≠ v := by simp

/-- An edge other than `e` that is not one of the four terminals has both ends in the shore. -/
theorem inside (hG : IsSnark G) (h : EdgeNbhd G e u v p q r s eP eQ eR eS) {f : E} (h0 : f ≠ e)
    (h1 : f ≠ eP) (h2 : f ≠ eQ) (h3 : f ≠ eR) (h4 : f ≠ eS) : Inside G ({u, v} : Finset V)ᶜ f := by
  have key : ∀ i, G.endAt f i ∈ ({u, v} : Finset V)ᶜ := fun i ↦ by
    rw [mem_compl]
    constructor <;> intro h'
    · rcases (starU hG h).only f ⟨i, h'⟩ with h | h | h <;> contradiction
    · rcases (starV hG h).only f ⟨i, h'⟩ with h | h | h <;> contradiction
  exact ⟨key 0, key 1⟩

theorem not_meets (h : EdgeNbhd G e u v p q r s eP eQ eR eS) :
    ¬ Meets G ({u, v} : Finset V)ᶜ e := by
  rw [meets_joins h.mid, mem_compl, mem_compl]; tauto

/-- The four neighbours, the four terminals and the shore `V \ {u, v}`. -/
structure Facts (G : LoopMultigraph V E) (u v p q r s : V) (eP eQ eR eS : E) : Prop where
  up : u ≠ p
  uq : u ≠ q
  ur : u ≠ r
  us : u ≠ s
  vp : v ≠ p
  vq : v ≠ q
  vr : v ≠ r
  vs : v ≠ s
  pq : p ≠ q
  pr : p ≠ r
  ps : p ≠ s
  qr : q ≠ r
  qs : q ≠ s
  rs : r ≠ s
  ePR : eP ≠ eR
  ePS : eP ≠ eS
  eQR : eQ ≠ eR
  eQS : eQ ≠ eS
  hp : p ∈ ({u, v} : Finset V)ᶜ
  hq : q ∈ ({u, v} : Finset V)ᶜ
  hr : r ∈ ({u, v} : Finset V)ᶜ
  hs : s ∈ ({u, v} : Finset V)ᶜ
  hu : u ∉ ({u, v} : Finset V)ᶜ
  hv : v ∉ ({u, v} : Finset V)ᶜ
  portP : eP ∈ ports G ({u, v} : Finset V)ᶜ
  portQ : eQ ∈ ports G ({u, v} : Finset V)ᶜ
  portR : eR ∈ ports G ({u, v} : Finset V)ᶜ
  portS : eS ∈ ports G ({u, v} : Finset V)ᶜ

theorem facts (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) : Facts G u v p q r s eP eQ eR eS := by
  obtain ⟨⟨hV, hE, hports⟩, -⟩ := hCr V E G hG e u v p q r s eP eQ eR eS h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hV hE
  obtain ⟨⟨-, a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1, -⟩ := hV
  obtain ⟨-, ⟨-, f1, f2⟩, ⟨f3, f4⟩, -, -⟩ := hE
  constructor
  all_goals first
    | assumption
    | (rw [mem_compl]; exact ⟨Ne.symm (by assumption), Ne.symm (by assumption)⟩)
    | (rw [hports]; simp)
    | simp

/-- Every edge but `e` meets the shore. -/
theorem meets (hG : IsSnark G) (h : EdgeNbhd G e u v p q r s eP eQ eR eS)
    (hf : Facts G u v p q r s eP eQ eR eS) {f : E} (h0 : f ≠ e) :
    Meets G ({u, v} : Finset V)ᶜ f := by
  by_cases hfP : f = eP
  · subst hfP; exact meets_of_at (at_right h.up) hf.hp
  by_cases hfQ : f = eQ
  · subst hfQ; exact meets_of_at (at_right h.uq) hf.hq
  by_cases hfR : f = eR
  · subst hfR; exact meets_of_at (at_right h.vr) hf.hr
  by_cases hfS : f = eS
  · subst hfS; exact meets_of_at (at_right h.vs) hf.hs
  exact .inl (inside hG h h0 hfP hfQ hfR hfS).1

end Nbhd

/-! ### The direction of the `YZ`-circuits from a two-colouring -/

/-- The `Y`-edges lead from the vertices with `χ = b` to the others, the `Z`-edges back. -/
def alt (G : LoopMultigraph V E) (e : E) (c : E → Fin 3) (X Y : Fin 3) (χ : V → Bool) (b : Bool)
    (f : E) : ℤ :=
  if f = e ∨ c f = X then 0 else if (c f = Y ↔ χ (G.endAt f 0) = b) then 1 else -1

theorem ov_alt (hs : G.IsSimple) {e f : E} {c : E → Fin 3} {X Y : Fin 3} {χ : V → Bool} {b : Bool}
    (hf : f ≠ e) (hX : c f ≠ X) (hχ : χ (G.endAt f 0) ≠ χ (G.endAt f 1)) {w : V}
    (hw : AtVertex G f w) :
    ov G (alt G e c X Y χ b) f w = if (c f = Y ↔ χ w = b) then 1 else -1 := by
  have h' := hs.loopless f
  have hb : (χ (G.endAt f 1) = b) ↔ ¬ χ (G.endAt f 0) = b := by
    revert hχ; cases χ (G.endAt f 0) <;> cases χ (G.endAt f 1) <;> cases b <;> simp
  have ha : alt G e c X Y χ b f = if (c f = Y ↔ χ (G.endAt f 0) = b) then 1 else -1 := by
    simp [alt, hf, hX]
  unfold ov
  rw [ha]
  rcases at_iff.1 hw with h | h
  · subst h; simp [h'.symm]
  · subst h
    simp only [h', ↓reduceIte, hb]
    by_cases h1 : c f = Y <;> by_cases h2 : χ (G.endAt f 0) = b <;> simp [h1, h2]

theorem alt_cases (e : E) (c : E → Fin 3) (X Y : Fin 3) (χ : V → Bool) (b : Bool) (f : E) :
    alt G e c X Y χ b f = 0 ∨ alt G e c X Y χ b f = 1 ∨ alt G e c X Y χ b f = -1 := by
  unfold alt; split_ifs <;> simp

theorem alt_ne {e : E} {c : E → Fin 3} {X Y : Fin 3} {χ : V → Bool} {b : Bool} {f : E}
    (hf : f ≠ e) (hX : c f ≠ X) : alt G e c X Y χ b f ≠ 0 := by
  unfold alt; simp only [hf, hX, or_self, ↓reduceIte]; split_ifs <;> simp

theorem not_at_ov {w : E → ℤ} {f : E} {x : V} (h : ov G w f x ≠ 0) : AtVertex G f x := by
  by_contra h'
  rw [at_iff, not_or] at h'
  simp [ov, h'.1, h'.2] at h

/-- The three edges at `p`, when the terminal `eP` has the colour `X`. -/
theorem starT (hG : IsSnark G) {S : Finset V} {c : E → Fin 3} (hc : IsShoreColouring G S c) {p : V}
    (hp : p ∈ S) {eP : E} (hP : AtVertex G eP p) {X Y Z : Fin 3} (hcP : c eP = X) (hXY : X ≠ Y)
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) : ∃ b d, Star G p eP b d ∧ c b = Y ∧ c d = Z := by
  obtain ⟨a, b, d, h, h1, h2, h3⟩ := cstar hG hc hp hXY hXZ hYZ
  have : eP = a := by
    rcases h.only eP hP with h' | h' | h'
    · exact h'
    · exact absurd (hcP.symm.trans (h' ▸ h2)) hXY
    · exact absurd (hcP.symm.trans (h' ▸ h3)) hXZ
  subst this
  exact ⟨b, d, h, h2, h3⟩

theorem compl_nonempty_colours (X : Fin 3) : ∃ Y Z : Fin 3, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z := by
  revert X; decide

/-- Lemma 2.9 in the form used here: no zeros, and one of the two weights is one. -/
theorem weights_or {F U : ℤ} (hF : F = 0 ∨ F = 1 ∨ F = -1) (hU : U = 0 ∨ U = 1 ∨ U = -1)
    (h : F ≠ 0 ∨ U ≠ 0) :
    F + 2 * U ≠ 0 ∧ 2 * F - U ≠ 0 ∧ (|F + 2 * U| = 1 ∨ |2 * F - U| = 1) := by
  rcases hF with rfl | rfl | rfl <;> rcases hU with rfl | rfl | rfl <;> simp at h ⊢

section Flows

variable {e : E} {u v p q r s : V} {eP eQ eR eS : E}

/-- If `eP` and `eQ` have the colour `X`, the `XY`-path of `eP` ends at `eQ`, and it does not
contain `eR` or `eS`. -/
theorem pathPQ (hK : KempeStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (hN : EdgeNbhd G e u v p q r s eP eQ eR eS) (hcrit : IsCriticalEdge G e) {c : E → Fin 3}
    (hc : IsShoreColouring G ({u, v} : Finset V)ᶜ c) {X Y : Fin 3} (hXY : X ≠ Y) (hP : c eP = X) :
    SameKempe G ({u, v} : Finset V)ᶜ c X Y eP eQ ∧
      ¬ SameKempe G ({u, v} : Finset V)ᶜ c X Y eP eR ∧
      ¬ SameKempe G ({u, v} : Finset V)ᶜ c X Y eP eS := by
  have hF := Nbhd.facts hCr hG hN
  have h3 := ((hCr V E G hG e u v p q r s eP eQ eR eS hN).2 hcrit).1 c hc
  have hPQ := h3.2.2.1 Y (by rw [hP]; exact hXY.symm)
  rw [hP] at hPQ
  have hu := (hK V E G _ c X Y hG.cubic hG.simple hc hXY).2.1 eP hF.portP (.inl hP)
  have h1 : eQ ∈ ports G ({u, v} : Finset V)ᶜ ∧ eQ ≠ eP ∧ _ := ⟨hF.portQ, hN.nePQ.symm, hPQ⟩
  exact ⟨hPQ, fun h ↦ hF.eQR (hu.unique h1 ⟨hF.portR, hF.ePR.symm, h⟩),
    fun h ↦ hF.eQS (hu.unique h1 ⟨hF.portS, hF.ePS.symm, h⟩)⟩

/-- The circulation `F`: the `XY`-circuits with the directions `p → u → q` and `s → v → r`. -/
theorem exists_F (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (hN : EdgeNbhd G e u v p q r s eP eQ eR eS) (hcrit : IsCriticalEdge G e) {c : E → Fin 3}
    (hc : IsShoreColouring G ({u, v} : Finset V)ᶜ c) {X Y : Fin 3} (hXY : X ≠ Y) (hP : c eP = X)
    (hR : c eR = X) : ∃ F : E → ℤ, (∀ w, divergence G F w = 0) ∧
      (∀ f, F f = 0 ∨ F f = 1 ∨ F f = -1) ∧ F e = 0 ∧ (∀ f, f ≠ e → (c f = X ∨ c f = Y) → F f ≠ 0) ∧
      (∀ f, c f ≠ X → c f ≠ Y → F f = 0) ∧ ov G F eP p = 1 ∧ ov G F eQ u = 1 ∧ ov G F eR v = 1 ∧
      ov G F eS v = -1 := by
  have hs := hG.simple
  have hF := Nbhd.facts hCr hG hN
  obtain ⟨hPQ, hPR, -⟩ := pathPQ hK hCr hG hN hcrit hc hXY hP
  obtain ⟨hRS, hRP, -⟩ := pathPQ hK hCr hG (Nbhd.flip hN) hcrit
    (by rwa [Finset.pair_comm]) hXY hR
  rw [Finset.pair_comm] at hRS hRP
  have hmeets : ∀ f, f ≠ e → Meets G ({u, v} : Finset V)ᶜ f := fun f h0 ↦ Nbhd.meets hG hN hF h0
  have hne := Nbhd.not_meets hN
  have hU := Nbhd.starU hG hN
  have hV' := Nbhd.starV hG hN
  obtain ⟨hdir, hdir'⟩ := hKD V E G _ c X Y hG.cubic hs hc hXY
  obtain ⟨F, hF1, hFA⟩ := hdir {eP, eR} (fun f ↦ if f = eP then sg G eP p else -1 * sg G eR r)
    (by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact ⟨hmeets _ hN.neP, .inl hP⟩
      · rw [Finset.mem_singleton.1 hf]; exact ⟨hmeets _ hN.neR, .inl hR⟩)
    (by
      intro f hf g hg hfg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf hg
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> first | rfl | contradiction)
    (by
      intro f _
      split_ifs
      · exact sg_cases _ _
      · rcases sg_cases (G := G) eR r with h | h <;> simp [h])
  have hFPp : ov G F eP p = 1 :=
    ov_sg hs (at_right hN.up) 1 (by rw [hFA eP (by simp)]; simp)
  have hFRr : ov G F eR r = -1 :=
    ov_sg hs (at_right hN.vr) (-1) (by rw [hFA eR (by simp)]; simp [hF.ePR.symm])
  have hFPu : ov G F eP u = -1 := by rw [ov_opp hs F hN.up, hFPp]
  have hFRv : ov G F eR v = 1 := by rw [ov_opp hs F hN.vr, hFRr]; rfl
  have hFQu : ov G F eQ u = 1 := by
    have := (hdir' F hF1).2.2 eP hF.portP eQ hF.portQ hN.nePQ (.inl hP) hPQ
    rw [valueAt_eq hs, valueAt_eq hs, innerEnd_eq (joins_symm hN.up) hF.hp hF.hu,
      innerEnd_eq (joins_symm hN.uq) hF.hq hF.hu, hFPp] at this
    rw [ov_opp hs F hN.uq]; omega
  have hFSv : ov G F eS v = -1 := by
    have := (hdir' F hF1).2.2 eR hF.portR eS hF.portS hN.neRS (.inl hR) hRS
    rw [valueAt_eq hs, valueAt_eq hs, innerEnd_eq (joins_symm hN.vr) hF.hr hF.hv,
      innerEnd_eq (joins_symm hN.vs) hF.hs hF.hv, hFRr] at this
    rw [ov_opp hs F hN.vs]; omega
  have hFe : F e = 0 := hF1.1.1 e fun h ↦ hne (Finset.mem_filter.1 h).2.1
  refine ⟨F, fun w ↦ ?_, fun f ↦ ?_, hFe, fun f h0 h1 ↦ ?_, fun f h0 h1 ↦ ?_, hFPp, hFQu, hFRv, hFSv⟩
  · by_cases hwu : w = u
    · subst hwu; rw [hU.div, ov_zero hFe, hFPu, hFQu]; rfl
    by_cases hwv : w = v
    · subst hwv; rw [hV'.div, ov_zero hFe, hFRv, hFSv]; rfl
    · exact hF1.2 w (Nbhd.mem_compl.2 ⟨hwu, hwv⟩)
  · by_cases h : f ∈ Finset.univ.filter fun e ↦
        Meets G ({u, v} : Finset V)ᶜ e ∧ (c e = X ∨ c e = Y)
    · exact .inr (hF1.1.2 f h)
    · exact .inl (hF1.1.1 f h)
  · rcases hF1.1.2 f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmeets f h0, h1⟩) with h | h <;>
      rw [h] <;> decide
  · exact hF1.1.1 f fun h ↦ (Finset.mem_filter.1 h).2.2.elim h0 h1

/-- The circulation `U`: the `Y`-edge leaves `p` and enters `r`, so the `Z`-edges enter `p` and
leave `r`. -/
theorem exists_U (hG : IsSnark G) (hN : EdgeNbhd G e u v p q r s eP eQ eR eS)
    (hF : Nbhd.Facts G u v p q r s eP eQ eR eS) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {c : E → Fin 3} (h : IsOddColouring G u v p r eP eQ eR eS X c) :
    ∃ U : E → ℤ, (∀ w, divergence G U w = 0) ∧ (∀ f, U f = 0 ∨ U f = 1 ∨ U f = -1) ∧ U e = 0 ∧
      (∀ f, f ≠ e → c f ≠ X → U f ≠ 0) ∧ (∀ f, c f = X → U f = 0) ∧
      (∀ f, c f = Z → AtVertex G f p → ov G U f p = -1) ∧
      ∀ f, c f = Z → AtVertex G f r → ov G U f r = 1 := by
  obtain ⟨hc, hP, hQ, hR, hS, χ, hχ, hpr⟩ := h
  have hs := hG.simple
  have hU := Nbhd.starU hG hN
  have hV' := Nbhd.starV hG hN
  have hne := Nbhd.not_meets hN
  have hin : ∀ f, f ≠ e → c f ≠ X → Inside G ({u, v} : Finset V)ᶜ f := fun f h0 h1 ↦
    Nbhd.inside hG hN h0 (by rintro rfl; exact h1 hP) (by rintro rfl; exact h1 hQ)
      (by rintro rfl; exact h1 hR) (by rintro rfl; exact h1 hS)
  have hUe : alt G e c X Y χ (χ p) e = 0 := by simp [alt]
  have hUX : ∀ f, c f = X → alt G e c X Y χ (χ p) f = 0 := fun f h ↦ by simp [alt, h]
  have hov : ∀ f w, w ∈ ({u, v} : Finset V)ᶜ → c f ≠ X → AtVertex G f w →
      ov G (alt G e c X Y χ (χ p)) f w = if (c f = Y ↔ χ w = χ p) then 1 else -1 :=
    fun f w hw h1 h ↦ by
      have h0 : f ≠ e := fun h' ↦ hne (h' ▸ meets_of_at h hw)
      exact ov_alt hs h0 h1 (hχ f (hin f h0 h1) h1) h
  refine ⟨alt G e c X Y χ (χ p), fun w ↦ ?_, alt_cases _ _ _ _ _ _, hUe, fun f ↦ alt_ne, hUX,
    fun f h1 h2 ↦ ?_, fun f h1 h2 ↦ ?_⟩
  · by_cases hwu : w = u
    · subst hwu; rw [hU.div, ov_zero hUe, ov_zero (hUX _ hP), ov_zero (hUX _ hQ)]; rfl
    by_cases hwv : w = v
    · subst hwv; rw [hV'.div, ov_zero hUe, ov_zero (hUX _ hR), ov_zero (hUX _ hS)]; rfl
    · have hw : w ∈ ({u, v} : Finset V)ᶜ := Nbhd.mem_compl.2 ⟨hwu, hwv⟩
      obtain ⟨a, b, d, h, h1, h2, h3⟩ := cstar hG hc hw hXY hXZ hYZ
      rw [h.div, ov_zero (hUX _ h1), hov b w hw (by rw [h2]; exact hXY.symm) h.atB,
        hov d w hw (by rw [h3]; exact hXZ.symm) h.atD, h2, h3]
      by_cases h4 : χ w = χ p <;> simp [h4, hYZ.symm]
  · rw [hov f p hF.hp (by rw [h1]; exact hXZ.symm) h2, h1]; simp [hYZ.symm]
  · rw [hov f r hF.hr (by rw [h1]; exact hXZ.symm) h2, h1]; simp [hYZ.symm, hpr.symm]

end Flows

/-- **Lemma 3.1** (`adj:criterion`). -/
theorem criterion_core (hC : CutsStatement.{u, v}) (hSt : StrongStatement.{u, v})
    (hW : WeightStatement.{u, v}) (hK : KempeStatement.{u, v}) (hKD : KempeDirectStatement.{u, v})
    (hCr : CriticalEdgeStatement.{u, v}) : CriterionStatement.{u, v} := by
  intro V E _ _ _ _ G hG e u v p q r s eP eQ eR eS hN hcrit X c hcX
  obtain ⟨Y, Z, hXY, hXZ, hYZ⟩ := compl_nonempty_colours X
  have hs := hG.simple
  have hFa := Nbhd.facts hCr hG hN
  have hU := Nbhd.starU hG hN
  have hV' := Nbhd.starV hG hN
  obtain ⟨U, hUdiv, hUc, hUe, hUne, hUX, hUp, hUr⟩ := exists_U hG hN hFa hXY hXZ hYZ hcX
  obtain ⟨hc, hP, hQ, hR, hS, -⟩ := hcX
  obtain ⟨F, hFdiv, hFc, hFe, hFne, hFZ, hFP, hFQ, hFR, hFS⟩ :=
    exists_F hK hKD hCr hG hN hcrit hc hXY hP hR
  have h4 : ∀ x X Y Z : Fin 3, X ≠ Y → X ≠ Z → Y ≠ Z → x = X ∨ x = Y ∨ x = Z := by decide
  have hFZ' : ∀ f, c f = Z → F f = 0 := fun f h ↦
    hFZ f (by rw [h]; exact hXZ.symm) (by rw [h]; exact hYZ.symm)
  have hor : ∀ f, f ≠ e → F f ≠ 0 ∨ U f ≠ 0 := fun f h0 ↦ by
    rcases h4 (c f) X Y Z hXY hXZ hYZ with h | h | h
    · exact .inl (hFne f h0 (.inl h))
    · exact .inl (hFne f h0 (.inr h))
    · exact .inr (hUne f h0 (by rw [h]; exact hXZ.symm))
  have hw := fun f h0 ↦ weights_or (hFc f) (hUc f) (hor f h0)
  have hf : IsCirc G e (fOf F U) := ⟨fun w ↦ by rw [div_fOf, hFdiv, hUdiv]; rfl,
    by simp [fOf, hFe, hUe], fun f h0 ↦ (hw f h0).1⟩
  have hg : IsCirc G e (gOf F U) := ⟨fun w ↦ by rw [div_gOf, hFdiv, hUdiv]; rfl,
    by simp [gOf, hFe, hUe], fun f h0 ↦ (hw f h0).2.1⟩
  have hF1 : ∀ f, f ≠ e → c f = X → |fOf F U f| = 1 ∧ |gOf F U f| = 2 := fun f h0 h1 ↦ by
    have h4 := hFne f h0 (.inl h1)
    unfold fOf gOf
    rw [hUX f h1]
    rcases hFc f with h | h | h
    · exact absurd h h4
    · rw [h]; decide
    · rw [h]; decide
  have hSe : ∀ w ∈ ({u, v} : Finset V)ᶜ, ∀ f, AtVertex G f w → f ≠ e := fun w hw f h h' ↦
    Nbhd.not_meets hN (h' ▸ meets_of_at h hw)
  refine ⟨orientationOf (ext G (fOf F U) e u), orientationOf (ext G (gOf F U) e v),
    strong_ext hC hSt hG hf u, strong_ext hC hSt hG hg v, fun a ↦ ?_⟩
  by_cases hae : a = e
  · rw [hae]; exact .inl (del_ext hC hSt hG hf u)
  by_cases haP : a = eP
  · rw [haP]
    right
    obtain ⟨b, d, h, -, h2⟩ := starT hG hc hFa.hp (at_right hN.up) hP hXY hXZ hYZ
    refine del_two hC hSt hW hG (joins_symm hN.mid) hg hN.neP (hF1 eP hN.neP hP).2
      (joins_symm hN.up) ?_ h.ad.symm (hSe p hFa.hp d h.atD) ?_
    · rw [ov_gOf, hFP, ov_zero (hUX _ hP)]; norm_num
    · rw [ov_gOf, ov_zero (hFZ' d h2), hUp d h2 h.atD]; norm_num
  by_cases haR : a = eR
  · rw [haR]
    right
    obtain ⟨b, d, h, -, h2⟩ := starT hG hc hFa.hr (at_right hN.vr) hR hXY hXZ hYZ
    refine del_two' hC hSt hW hG (joins_symm hN.mid) hg hN.neR (hF1 eR hN.neR hR).2 hN.vr ?_
      h.ad.symm (hSe r hFa.hr d h.atD) ?_
    · rw [ov_gOf, hFR, ov_zero (hUX _ hR)]; norm_num
    · rw [ov_gOf, ov_zero (hFZ' d h2), hUr d h2 h.atD]; norm_num
  by_cases haQ : a = eQ
  · rw [haQ]
    left
    refine del_unit hC hSt hW hG hN.mid hf hN.neQ (hF1 eQ hN.neQ hQ).1 (fun _ ↦ ?_) fun h ↦ ?_
    · rw [ov_fOf, hFQ, ov_zero (hUX _ hQ)]; norm_num
    · rcases (at_joins hN.uq).1 h with h | h
      · exact absurd h.symm (joins_ne hs hN.mid)
      · exact absurd h hFa.vq
  by_cases haS : a = eS
  · rw [haS]
    left
    refine del_unit hC hSt hW hG hN.mid hf hN.neS (hF1 eS hN.neS hS).1 (fun h ↦ ?_) fun _ ↦ ?_
    · rcases (at_joins hN.vs).1 h with h | h
      · exact absurd h (joins_ne hs hN.mid)
      · exact absurd h hFa.us
    · rw [ov_fOf, hFS, ov_zero (hUX _ hS)]; norm_num
  have hau : ¬ AtVertex G a u := fun h ↦ by
    rcases hU.only a h with h | h | h <;> contradiction
  have hav : ¬ AtVertex G a v := fun h ↦ by
    rcases hV'.only a h with h | h | h <;> contradiction
  rcases (hw a hae).2.2 with h | h
  · exact .inl (del_unit hC hSt hW hG hN.mid hf hae h (fun h ↦ absurd h hau) fun h ↦ absurd h hav)
  · exact .inr (del_unit hC hSt hW hG (joins_symm hN.mid) hg hae h (fun h ↦ absurd h hav)
      fun h ↦ absurd h hau)

end Adj
end FrankNonStrong
end GraphPuzzles
