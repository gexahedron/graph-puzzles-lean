module

public import GraphPuzzles.EvenCycles.TwoCut2
public import GraphPuzzles.EvenCycles.Owners

@[expose] public section

/-!
# Lemma 3.1: the graphs `B_i` and `K_i`

For a part `X` of a cubic frame left by the darts `a, b` (at distinct vertices), the proof of
Lemma 3.1 uses two frames on `X`:

* `openPart`: the graph `B_i`, in which `a` and `b` are dangling (the vertices `a_i, b_i` of
  `H_i` become the private vertices of `u_i, v_i`);
* `closedPart`: the graph `K_i = B_i + f_i`, in which the new edge `f_i = u_i v_i` joins the
  darts `a` and `b` and is marked; `closedPres` gives its mark the parity `s` and the middle
  vertex `w`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- A part `X` of the cubic frame `F`, left by the darts `a` and `b` at distinct vertices. -/
structure PartHyp (F : Frame V) (X : Finset V) (a b : Dart V) : Prop where
  sub : X ⊆ F.vs
  cut : F.cut X = {a, b}
  ends : a.1 ≠ b.1
  cub : F.Cubic

namespace PartHyp

variable {X : Finset V} {a b : Dart V} (h : F.PartHyp X a b)
include h

theorem ab : a ≠ b := fun e ↦ h.ends (by rw [e])

theorem a_cut : a ∈ F.cut X := by rw [h.cut]; simp
theorem b_cut : b ∈ F.cut X := by rw [h.cut]; simp
theorem a_mem : a.1 ∈ X := ((mem_cut F).mp h.a_cut).1
theorem b_mem : b.1 ∈ X := ((mem_cut F).mp h.b_cut).1
theorem a_out : (F.mate a).1 ∉ X := ((mem_cut F).mp h.a_cut).2.2
theorem b_out : (F.mate b).1 ∉ X := ((mem_cut F).mp h.b_cut).2.2
theorem a_nd : F.mate a ≠ a := ((mem_cut F).mp h.a_cut).2.1
theorem b_nd : F.mate b ≠ b := ((mem_cut F).mp h.b_cut).2.1

/-- The edges of inner darts stay inside the part. -/
theorem inner {d : Dart V} (hd : d.1 ∈ X) (hda : d ≠ a) (hdb : d ≠ b) :
    (F.mate d).1 ∈ X ∧ F.mate d ≠ a ∧ F.mate d ≠ b ∧ F.mate d ≠ d := by
  have hnd : F.mate d ≠ d := h.cub d (h.sub hd)
  refine ⟨?_, ?_, ?_, hnd⟩
  · by_contra hc
    have : d ∈ F.cut X := (mem_cut F).mpr ⟨hd, hnd, hc⟩
    rw [h.cut] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  · intro e; rw [F.mate_eq_iff] at e; exact h.a_out (e ▸ hd)
  · intro e; rw [F.mate_eq_iff] at e; exact h.b_out (e ▸ hd)

end PartHyp

/-- Whether a dart is an inner dart of the part. -/
def Inner (X : Finset V) (a b : Dart V) (d : Dart V) : Prop := d.1 ∈ X ∧ d ≠ a ∧ d ≠ b

instance (X : Finset V) (a b d : Dart V) : Decidable (Inner X a b d) := by
  unfold Inner; infer_instance

variable {X : Finset V} {a b : Dart V}

theorem PartHyp.inner' (h : F.PartHyp X a b) {d : Dart V} (hd : Inner X a b d) :
    Inner X a b (F.mate d) :=
  ⟨(h.inner hd.1 hd.2.1 hd.2.2).1, (h.inner hd.1 hd.2.1 hd.2.2).2.1,
    (h.inner hd.1 hd.2.1 hd.2.2).2.2.1⟩

/-- The graph `B_i`: the part with `a` and `b` dangling. -/
def openPart (h : F.PartHyp X a b) : Frame V where
  vs := X
  mate d := if Inner X a b d then F.mate d else d
  mate_mate d := by
    by_cases hd : Inner X a b d
    · simp only [hd, ite_true, h.inner' hd, F.mate_mate]
    · simp only [hd, ite_false]
  mate_vs d hd := by
    by_cases hi : Inner X a b d
    · simp only [hi, ite_true]; exact (h.inner hi.1 hi.2.1 hi.2.2).1
    · simp only [hi, ite_false]; exact hd
  loopless d hd hnd := by
    by_cases hi : Inner X a b d
    · simp only [hi, ite_true] at hnd ⊢; exact F.loopless d (h.sub hd) hnd
    · simp only [hi, ite_false] at hnd; exact absurd rfl hnd
  one_dangling v hv i j hi hj := by
    have key : ∀ k : Fin 3, (if Inner X a b (v, k) then F.mate (v, k) else (v, k)) = (v, k) →
        (v, k) = a ∨ (v, k) = b := by
      intro k hk
      by_cases hin : Inner X a b (v, k)
      · simp only [hin, ite_true] at hk; exact absurd hk (h.cub _ (h.sub hv))
      · simp only [Inner, not_and_or, not_not] at hin
        rcases hin with hin | hin | hin
        · exact absurd hv hin
        · exact Or.inl hin
        · exact Or.inr hin
    rcases key i hi with hi' | hi' <;> rcases key j hj with hj' | hj'
    · exact (Prod.mk.inj (hi'.trans hj'.symm)).2
    · exact absurd (by rw [← hi', ← hj']) h.ends
    · exact absurd (by rw [← hi', ← hj']) h.ends
    · exact (Prod.mk.inj (hi'.trans hj'.symm)).2
  mkd d := if Inner X a b d then F.mkd d else false
  mkd_mate d := by
    by_cases hd : Inner X a b d
    · simp only [hd, ite_true, h.inner' hd, F.mkd_mate]
    · simp only [hd, ite_false]
  mkd_dangling d hd := by
    by_cases hi : Inner X a b d
    · simp only [hi, ite_true] at hd ⊢; exact F.mkd_dangling d hd
    · simp [hi] at hd

/-- The graph `K_i`: the part with the new edge `f_i` joining `a` and `b`, marked. -/
def closedPart (h : F.PartHyp X a b) : Frame V where
  vs := X
  mate d := if d = a then b else if d = b then a else if d.1 ∈ X then F.mate d else d
  mate_mate d := by
    have hab := h.ab
    by_cases hda : d = a
    · subst hda; simp [hab.symm]
    by_cases hdb : d = b
    · subst hdb; simp
    by_cases hd : d.1 ∈ X
    · have hi := h.inner hd hda hdb
      simp [hda, hdb, hd, hi.1, hi.2.1, hi.2.2.1, F.mate_mate]
    · simp [hda, hdb, hd]
  mate_vs d hd := by
    by_cases hda : d = a
    · simp [hda, h.b_mem]
    by_cases hdb : d = b
    · simp [hdb, h.ab.symm, h.a_mem]
    simp only [hda, hdb, hd, ite_false, ite_true]
    exact (h.inner hd hda hdb).1
  loopless d hd hnd := by
    by_cases hda : d = a
    · subst hda; simp only [ite_true]; exact Ne.symm h.ends
    by_cases hdb : d = b
    · subst hdb; simp only [h.ab.symm, ite_true, ite_false]; exact h.ends
    simp only [hda, hdb, hd, ite_false, ite_true] at hnd ⊢
    exact F.loopless d (h.sub hd) hnd
  one_dangling v hv i j hi hj := by
    exfalso
    by_cases hda : (v, i) = a
    · rw [ite_eq_left hda] at hi; exact h.ab (hda.symm.trans hi.symm)
    by_cases hdb : (v, i) = b
    · rw [ite_eq_right hda, ite_eq_left hdb] at hi; exact h.ab (hi.trans hdb)
    rw [ite_eq_right hda, ite_eq_right hdb, ite_eq_left hv] at hi
    exact h.cub _ (h.sub hv) hi
  mkd d := if d = a ∨ d = b then true else if d.1 ∈ X then F.mkd d else false
  mkd_mate d := by
    have hab := h.ab
    by_cases hda : d = a
    · subst hda; simp
    by_cases hdb : d = b
    · subst hdb; simp
    by_cases hd : d.1 ∈ X
    · have hi := h.inner hd hda hdb
      simp [hda, hdb, hd, hi.1, hi.2.1, hi.2.2.1, F.mkd_mate]
    · simp [hda, hdb, hd]
  mkd_dangling d hd := by
    by_cases hda : d = a
    · subst hda; simp only [ite_true]; exact Ne.symm h.ab
    by_cases hdb : d = b
    · subst hdb; simp only [h.ab.symm, ite_true, ite_false]; exact h.ab
    by_cases hX : d.1 ∈ X
    · simp only [hda, hdb, hX, or_self, ite_false, ite_true] at hd ⊢
      exact F.mkd_dangling d hd
    · simp [hda, hdb, hX] at hd

variable (h : F.PartHyp X a b)

@[simp] theorem openPart_vs : (openPart h).vs = X := rfl
@[simp] theorem closedPart_vs : (closedPart h).vs = X := rfl

theorem openPart_mate_inner {d : Dart V} (hd : Inner X a b d) : (openPart h).mate d = F.mate d := by
  simp [openPart, hd]

theorem openPart_mkd_inner {d : Dart V} (hd : Inner X a b d) : (openPart h).mkd d = F.mkd d := by
  simp [openPart, hd]

theorem openPart_mate_a : (openPart h).mate a = a := by simp [openPart, Inner]
theorem openPart_mate_b : (openPart h).mate b = b := by simp [openPart, Inner]
theorem openPart_mkd_a : (openPart h).mkd a = false := by simp [openPart, Inner]
theorem openPart_mkd_b : (openPart h).mkd b = false := by simp [openPart, Inner]

theorem closedPart_mate_inner {d : Dart V} (hd : Inner X a b d) :
    (closedPart h).mate d = F.mate d := by
  simp [closedPart, hd.1, hd.2.1, hd.2.2]

theorem closedPart_mkd_inner {d : Dart V} (hd : Inner X a b d) :
    (closedPart h).mkd d = F.mkd d := by
  simp [closedPart, hd.1, hd.2.1, hd.2.2]

theorem closedPart_mate_a : (closedPart h).mate a = b := by simp [closedPart]
theorem closedPart_mate_b : (closedPart h).mate b = a := by simp [closedPart, h.ab.symm]
theorem closedPart_mkd_a : (closedPart h).mkd a = true := by simp [closedPart]
theorem closedPart_mkd_b : (closedPart h).mkd b = true := by simp [closedPart]

theorem closedPart_cubic : (closedPart h).Cubic := by
  intro d hd
  by_cases hda : d = a
  · subst hda; rw [closedPart_mate_a]; exact Ne.symm h.ab
  by_cases hdb : d = b
  · subst hdb; rw [closedPart_mate_b]; exact h.ab
  rw [closedPart_mate_inner h ⟨hd, hda, hdb⟩]
  exact h.cub d (h.sub hd)

/-! ### Cuts -/

theorem mem_cut_openPart {Y : Finset V} (hY : Y ⊆ X) {d : Dart V} :
    d ∈ (openPart h).cut Y ↔ d ∈ F.openCut Y a b := by
  simp only [mem_cut, openCut, Finset.mem_filter]
  constructor
  · rintro ⟨hdY, hnd, hout⟩
    have hi : Inner X a b d := by
      by_contra hi
      simp only [openPart, hi, ite_false] at hnd
      exact hnd rfl
    rw [openPart_mate_inner h hi] at hnd hout
    exact ⟨⟨hdY, hnd, hout⟩, hi.2.1, hi.2.2⟩
  · rintro ⟨⟨hdY, hnd, hout⟩, hda, hdb⟩
    have hi : Inner X a b d := ⟨hY hdY, hda, hdb⟩
    rw [openPart_mate_inner h hi]
    exact ⟨hdY, hnd, hout⟩

theorem cut_openPart {Y : Finset V} (hY : Y ⊆ X) : (openPart h).cut Y = F.openCut Y a b := by
  ext d; exact mem_cut_openPart h hY

theorem mem_cut_closedPart {Y : Finset V} (hY : Y ⊆ X) {d : Dart V} :
    d ∈ (closedPart h).cut Y ↔ d ∈ F.openCut Y a b ∨ (d = a ∧ a.1 ∈ Y ∧ b.1 ∉ Y) ∨
      (d = b ∧ b.1 ∈ Y ∧ a.1 ∉ Y) := by
  simp only [mem_cut, openCut, Finset.mem_filter]
  by_cases hda : d = a
  · subst hda
    rw [closedPart_mate_a]
    have := h.ab
    simp only [this, false_and, or_false, true_and, ne_eq, not_true_eq_false, and_false,
      false_or]
    exact ⟨fun h' ↦ ⟨h'.1, h'.2.2⟩, fun h' ↦ ⟨h'.1, Ne.symm this, h'.2⟩⟩
  by_cases hdb : d = b
  · subst hdb
    rw [closedPart_mate_b]
    have := h.ab
    simp only [hda, false_and, false_or, true_and, ne_eq, not_true_eq_false, and_false]
    exact ⟨fun h' ↦ ⟨h'.1, h'.2.2⟩, fun h' ↦ ⟨h'.1, this, h'.2⟩⟩
  simp only [hda, hdb, false_and, or_false, ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hdY, hnd, hout⟩
    rw [closedPart_mate_inner h ⟨hY hdY, hda, hdb⟩] at hnd hout
    exact ⟨hdY, hnd, hout⟩
  · rintro ⟨hdY, hnd, hout⟩
    rw [closedPart_mate_inner h ⟨hY hdY, hda, hdb⟩]
    exact ⟨hdY, hnd, hout⟩

/-! ### Connectivity -/

variable (hcon : ∀ Y ⊆ X, Y.Nonempty → Y ≠ X → (F.openCut Y a b).Nonempty)
  (hbr : ∀ Y ⊆ X, (F.openCut Y a b).card ≠ 1)

include hcon in
theorem openPart_connected : (openPart h).Connected := by
  refine ⟨⟨a.1, h.a_mem⟩, fun Y hY hne hYX ↦ ?_⟩
  rw [cut_openPart h hY]
  exact hcon Y hY hne hYX

include hbr in
theorem openPart_bridgeless : (openPart h).Bridgeless := by
  intro Y hY
  rw [cut_openPart h hY]
  exact hbr Y hY

include hcon in
theorem closedPart_connected : (closedPart h).Connected := by
  refine ⟨⟨a.1, h.a_mem⟩, fun Y hY hne hYX ↦ ?_⟩
  obtain ⟨d, hd⟩ := hcon Y hY hne hYX
  exact ⟨d, (mem_cut_closedPart h hY).mpr (Or.inl hd)⟩

include hcon hbr in
theorem closedPart_bridgeless : (closedPart h).Bridgeless := by
  intro Y hY h1
  have hsub : F.openCut Y a b ⊆ (closedPart h).cut Y := fun d hd ↦
    (mem_cut_closedPart h hY).mpr (Or.inl hd)
  have hle := Finset.card_le_card hsub
  have h0 : F.openCut Y a b = ∅ := by
    have := hbr Y hY
    rw [← Finset.card_eq_zero]; omega
  have hYX : Y = ∅ ∨ Y = X := by
    by_contra hc
    push Not at hc
    have := hcon Y hY hc.1 hc.2
    rw [h0] at this
    exact Finset.not_nonempty_empty this
  have hempty : (closedPart h).cut Y = ∅ := by
    ext d
    rw [mem_cut_closedPart h hY, h0]
    simp only [Finset.notMem_empty, false_or, iff_false, not_or, not_and, not_not]
    rcases hYX with rfl | rfl
    · simp
    · exact ⟨fun _ _ ↦ h.b_mem, fun _ _ ↦ h.a_mem⟩
  rw [hempty] at h1
  simp at h1

theorem openPart_deg3 : (openPart h).deg3 ⊆ X.erase a.1 := by
  intro v hv
  simp only [deg3, Finset.mem_filter, openPart_vs] at hv
  refine Finset.mem_erase.mpr ⟨fun e ↦ ?_, hv.1⟩
  have := hv.2 a.2
  rw [show ((v, a.2) : Dart V) = a by rw [e]] at this
  exact this (openPart_mate_a h)

end Frame

/-! ### Presentations -/

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- The presentation of `K_i`: the mark on `f_i` has parity `s` and middle vertex `w`. -/
def closedPres (P : Pres V N) (a b : Dart V) (s : F₂) (w : N) : Pres V N where
  ν := P.ν
  μ d := if d = a ∨ d = b then w else P.μ d
  τ := P.τ
  kp d := if d = a ∨ d = b then s else P.kp d
  ε d := if d = a then 0 else if d = b then 1 else P.ε d

variable {F : Frame V} {P : Pres V N} {X : Finset V} {a b : Dart V} (h : F.PartHyp X a b)

open Frame

theorem wf_openPart (hP : WF F P) : WF (openPart h) P where
  ν_eq d d' hd hd' := by
    rw [hP.ν_eq d d' (h.sub hd) (h.sub hd')]
    by_cases hi : Inner X a b d
    · rw [openPart_mate_inner h hi, openPart_mkd_inner h hi]
    · simp only [openPart, hi, ite_false, ne_eq, not_true_eq_false, false_and, and_false,
        or_false]
      constructor
      · rintro (h' | ⟨h', hnd, -⟩)
        · exact h'
        · exfalso
          simp only [Inner, not_and_or, not_not] at hi
          rcases hi with hi | rfl | rfl
          · exact hi hd
          · exact h.a_out (h' ▸ hd')
          · exact h.b_out (h' ▸ hd')
      · exact Or.inl
  kp_mate d hd hm := by
    have hi : Inner X a b d := by by_contra hi; simp [openPart, hi] at hm
    rw [openPart_mkd_inner h hi] at hm
    rw [openPart_mate_inner h hi]
    exact hP.kp_mate d (h.sub hd) hm
  μ_mate d hd hm hk := by
    have hi : Inner X a b d := by by_contra hi; simp [openPart, hi] at hm
    rw [openPart_mkd_inner h hi] at hm
    rw [openPart_mate_inner h hi]
    exact hP.μ_mate d (h.sub hd) hm hk
  μ_eq d d' hd hd' hm hm' hk hk' he := by
    have hi : Inner X a b d := by by_contra hi; simp [openPart, hi] at hm
    have hi' : Inner X a b d' := by by_contra hi; simp [openPart, hi] at hm'
    rw [openPart_mkd_inner h hi] at hm
    rw [openPart_mkd_inner h hi'] at hm'
    rw [openPart_mate_inner h hi]
    exact hP.μ_eq d d' (h.sub hd) (h.sub hd') hm hm' hk hk' he
  μ_ne_ν d d' hd hd' hm hk := by
    have hi : Inner X a b d := by by_contra hi; simp [openPart, hi] at hm
    rw [openPart_mkd_inner h hi] at hm
    exact hP.μ_ne_ν d d' (h.sub hd) (h.sub hd') hm hk
  ε_mate d hd hm hk := by
    have hi : Inner X a b d := by by_contra hi; simp [openPart, hi] at hm
    rw [openPart_mkd_inner h hi] at hm
    rw [openPart_mate_inner h hi]
    exact hP.ε_mate d (h.sub hd) hm hk

theorem closedPres_ν (s : F₂) (w : N) : (closedPres P a b s w).ν = P.ν := rfl

theorem closedPres_inner {s : F₂} {w : N} {d : Dart V} (hd : Inner X a b d) :
    (closedPres P a b s w).μ d = P.μ d ∧ (closedPres P a b s w).kp d = P.kp d ∧
      (closedPres P a b s w).ε d = P.ε d := by
  simp [closedPres, hd.2.1, hd.2.2]

theorem wf_closedPart (hP : WF F P) (s : F₂) {w : N}
    (hw : ∀ d : Dart V, d.1 ∈ F.vs → w ≠ P.ν d ∧ w ≠ P.μ d) :
    WF (closedPart h) (closedPres P a b s w) where
  ν_eq d d' hd hd' := by
    rw [closedPres_ν, hP.ν_eq d d' (h.sub hd) (h.sub hd')]
    by_cases hi : Inner X a b d
    · rw [closedPart_mate_inner h hi, closedPart_mkd_inner h hi]
    · have hab : d = a ∨ d = b := by
        simp only [Inner, not_and_or, not_not] at hi
        rcases hi with hi | hi | hi
        · exact absurd hd hi
        · exact Or.inl hi
        · exact Or.inr hi
      have hmk : (closedPart h).mkd d = true := by
        rcases hab with rfl | rfl
        · exact closedPart_mkd_a h
        · exact closedPart_mkd_b h
      rw [hmk]
      simp only [Bool.true_eq_false, and_false, or_false]
      constructor
      · rintro (h' | ⟨h', -, -⟩)
        · exact h'
        · exfalso
          rcases hab with rfl | rfl
          · exact h.a_out (h' ▸ hd')
          · exact h.b_out (h' ▸ hd')
      · exact Or.inl
  kp_mate d hd hm := by
    by_cases hda : d = a
    · subst hda; rw [closedPart_mate_a]; simp [closedPres]
    by_cases hdb : d = b
    · subst hdb; rw [closedPart_mate_b]; simp [closedPres]
    have hi : Inner X a b d := ⟨hd, hda, hdb⟩
    rw [closedPart_mkd_inner h hi] at hm
    rw [closedPart_mate_inner h hi, (closedPres_inner (hd := h.inner' hi)).2.1,
      (closedPres_inner (hd := hi)).2.1]
    exact hP.kp_mate d (h.sub hd) hm
  μ_mate d hd hm hk := by
    by_cases hda : d = a
    · subst hda; rw [closedPart_mate_a]; simp [closedPres]
    by_cases hdb : d = b
    · subst hdb; rw [closedPart_mate_b]; simp [closedPres]
    have hi : Inner X a b d := ⟨hd, hda, hdb⟩
    rw [closedPart_mkd_inner h hi] at hm
    rw [(closedPres_inner (hd := hi)).2.1] at hk
    rw [closedPart_mate_inner h hi, (closedPres_inner (hd := h.inner' hi)).1,
      (closedPres_inner (hd := hi)).1]
    exact hP.μ_mate d (h.sub hd) hm hk
  μ_eq d d' hd hd' hm hm' hk hk' he := by
    by_cases hd₀ : d = a ∨ d = b
    · by_cases hd₀' : d' = a ∨ d' = b
      · rcases hd₀ with rfl | rfl <;> rcases hd₀' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (closedPart_mate_a h).symm
        · exact Or.inr (closedPart_mate_b h).symm
        · exact Or.inl rfl
      · have hi' : Inner X a b d' := ⟨hd', fun e ↦ hd₀' (Or.inl e), fun e ↦ hd₀' (Or.inr e)⟩
        exfalso
        simp only [closedPres, hd₀, ite_true, hd₀', ite_false] at he
        exact (hw d' (h.sub hd')).2 he
    · have hi : Inner X a b d := ⟨hd, fun e ↦ hd₀ (Or.inl e), fun e ↦ hd₀ (Or.inr e)⟩
      by_cases hd₀' : d' = a ∨ d' = b
      · exfalso
        simp only [closedPres, hd₀, ite_false, hd₀', ite_true] at he
        exact (hw d (h.sub hd)).2 he.symm
      · have hi' : Inner X a b d' := ⟨hd', fun e ↦ hd₀' (Or.inl e), fun e ↦ hd₀' (Or.inr e)⟩
        rw [closedPart_mkd_inner h hi] at hm
        rw [closedPart_mkd_inner h hi'] at hm'
        rw [(closedPres_inner (hd := hi)).2.1] at hk
        rw [(closedPres_inner (hd := hi')).2.1] at hk'
        rw [(closedPres_inner (hd := hi)).1, (closedPres_inner (hd := hi')).1] at he
        rw [closedPart_mate_inner h hi]
        exact hP.μ_eq d d' (h.sub hd) (h.sub hd') hm hm' hk hk' he
  μ_ne_ν d d' hd hd' hm hk := by
    rw [closedPres_ν]
    by_cases hd₀ : d = a ∨ d = b
    · simp only [closedPres, hd₀, ite_true]
      exact (hw d' (h.sub hd')).1
    · have hi : Inner X a b d := ⟨hd, fun e ↦ hd₀ (Or.inl e), fun e ↦ hd₀ (Or.inr e)⟩
      rw [closedPart_mkd_inner h hi] at hm
      rw [(closedPres_inner (hd := hi)).2.1] at hk
      rw [(closedPres_inner (hd := hi)).1]
      exact hP.μ_ne_ν d d' (h.sub hd) (h.sub hd') hm hk
  ε_mate d hd hm hk := by
    have hab := h.ab
    by_cases hda : d = a
    · subst hda; rw [closedPart_mate_a]; simp [closedPres, hab.symm]
    by_cases hdb : d = b
    · subst hdb; rw [closedPart_mate_b]; simp [closedPres, hab.symm]
    have hi : Inner X a b d := ⟨hd, hda, hdb⟩
    rw [closedPart_mkd_inner h hi] at hm
    rw [(closedPres_inner (hd := hi)).2.1] at hk
    rw [closedPart_mate_inner h hi, (closedPres_inner (hd := h.inner' hi)).2.2,
      (closedPres_inner (hd := hi)).2.2]
    exact hP.ε_mate d (h.sub hd) hm hk

/-! ### The graphs `H_i` -/

/-- Exchanging the halves of marks at two darts at distinct vertices of a set of blocks. -/
theorem sum_block_swap {F₁ F₂ : Frame V} {P₁ P₂ : Pres V N} {X : Finset V} {a b : Dart V}
    (ha : a.1 ∈ X) (hb : b.1 ∈ X) (hab : a.1 ≠ b.1) (htri : ∀ v ∈ X, tri P₁ v = tri P₂ v)
    (hhm : ∀ d : Dart V, Inner X a b d → hm F₁ P₁ d = hm F₂ P₂ d) :
    ∑ v ∈ X, block F₁ P₁ v + hm F₂ P₂ a + hm F₂ P₂ b =
      ∑ v ∈ X, block F₂ P₂ v + hm F₁ P₁ a + hm F₁ P₁ b := by
  have key : ∀ v ∈ X, block F₁ P₁ v + (if v = a.1 then hm F₂ P₂ a else 0) +
      (if v = b.1 then hm F₂ P₂ b else 0) = block F₂ P₂ v + (if v = a.1 then hm F₁ P₁ a else 0) +
      (if v = b.1 then hm F₁ P₁ b else 0) := by
    intro v hv
    have hne : ∀ i : Fin 3, (v, i) ≠ a → (v, i) ≠ b → hm F₁ P₁ (v, i) = hm F₂ P₂ (v, i) :=
      fun i h1 h2 ↦ hhm _ ⟨hv, h1, h2⟩
    by_cases hva : v = a.1
    · subst hva
      have hvb : a.1 ≠ b.1 := hab
      simp only [ite_true, hvb, ite_false, add_zero]
      rw [block_rot F₁ P₁ a.1 a.2, block_rot F₂ P₂ a.1 a.2, htri _ hv]
      have h1 := hne (a.2 + 1) (fun e ↦ (fin3_ne a.2).1 (congrArg Prod.snd e))
        (fun e ↦ hab (by rw [← e]))
      have h2 := hne (a.2 + 2) (fun e ↦ (fin3_ne a.2).2.1 (congrArg Prod.snd e))
        (fun e ↦ hab (by rw [← e]))
      rw [h1, h2]
      abel
    · by_cases hvb : v = b.1
      · subst hvb
        simp only [hva, ite_false, ite_true, add_zero]
        rw [block_rot F₁ P₁ b.1 b.2, block_rot F₂ P₂ b.1 b.2, htri _ hv]
        have h1 := hne (b.2 + 1) (fun e ↦ hab (by rw [← e])) (fun e ↦ (fin3_ne b.2).1 (congrArg Prod.snd e))
        have h2 := hne (b.2 + 2) (fun e ↦ hab (by rw [← e]))
          (fun e ↦ (fin3_ne b.2).2.1 (congrArg Prod.snd e))
        rw [h1, h2]
        abel
      · simp only [hva, hvb, ite_false, add_zero]
        have hd : ∀ i : Fin 3, hm F₁ P₁ (v, i) = hm F₂ P₂ (v, i) := fun i ↦
          hne i (fun e ↦ hva (by rw [← e])) (fun e ↦ hvb (by rw [← e]))
        simp only [block, hd, htri v hv]
  have := Finset.sum_congr rfl key
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', ha, hb, ite_true] at this
  exact this

theorem sum_block_open (_hP : WF F P) :
    ∑ v ∈ X, block F P v = HH (openPart h) P + hm F P a + hm F P b := by
  have := sum_block_swap (F₁ := F) (F₂ := openPart h) (P₁ := P) (P₂ := P) h.a_mem h.b_mem h.ends
    (fun _ _ ↦ rfl) (fun d hd ↦ by
      refine (hm_congr (openPart_mkd_inner h hd) rfl rfl rfl rfl ?_).symm
      rw [openPart_mate_inner h hd])
  rw [hm_of_not_mk P (openPart_mkd_a h), hm_of_not_mk P (openPart_mkd_b h), add_zero,
    add_zero] at this
  rw [this]; rfl

theorem HH_closedPart (s : F₂) (w : N) :
    HH (closedPart h) (closedPres P a b s w) =
      HH (openPart h) P + hm (closedPart h) (closedPres P a b s w) a +
        hm (closedPart h) (closedPres P a b s w) b := by
  have := sum_block_swap (F₁ := closedPart h) (F₂ := openPart h) (P₁ := closedPres P a b s w)
    (P₂ := P) h.a_mem h.b_mem h.ends (fun _ _ ↦ rfl) (fun d hd ↦ by
      refine hm_congr ?_ rfl (closedPres_inner hd).2.1 (closedPres_inner hd).1
        (closedPres_inner hd).2.2 ?_
      · rw [closedPart_mkd_inner h hd, openPart_mkd_inner h hd]
      · rw [closedPart_mate_inner h hd, openPart_mate_inner h hd]; rfl)
  rw [hm_of_not_mk P (openPart_mkd_a h), hm_of_not_mk P (openPart_mkd_b h), add_zero,
    add_zero] at this
  exact this

end Pres

end GraphPuzzles.EvenCycles
