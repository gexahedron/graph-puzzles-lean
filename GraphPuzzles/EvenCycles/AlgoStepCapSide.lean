module

public import GraphPuzzles.EvenCycles.AlgoRec3

@[expose] public section

/-!
# §6 step: the separation test for the attachments `u_a`, `u_b`

In §6 of the paper the frame `S` is cubic, simple and `3`-edge-connected, `Z` is an induced
cycle with `O = V \ Z` connected, and the two attachments `u_a, u_b ∈ O` are chosen so that
*every bridge of `G[O]` separates `u_a` from `u_b`* (`BridgePath5.attach_pair`). The proofs of
§6 use this property in the form `∀ X, F.IsSide O X → (u_a ∈ X ↔ u_b ∉ X)`, where
`F.IsSide O X` says that `X ⊆ O` is one side of a bridge of `G[O]` (`BridgePath4`): it is the
hypothesis `hsep` of `Cap6.tA_fst_ne`, `Cap6.inactive_unique` and `Cap7.S2_bridgeless`.

This file gives a first-order, computable test of the property on an instance `I : Inst`,
with `Z` given by a list `zs`:

* `oList I zs`: the vertices of `O`;
* `passO I ol d Rl`: one pass of a closure inside `O` from the vertex list `Rl`, not using the
  edge of the dart `d`; `reachO I ol d N Rl`: `N` passes;
* `sideOK I zs ua ub`: for every edge of `G[O]` (a dart `d` at a vertex of `O`, not dangling,
  with its mate at a vertex of `O`), with `R` the closure of `{d.1}` in `G[O]` minus that edge,
  either the other end of the edge is in `R` (the edge is no bridge of `G[O]`), or exactly one
  of `ua, ub` is in `R`.

`sideOK_iff`: when `G[O]` is connected, the test holds if and only if every side `X` of a
bridge of `G[O]` contains exactly one of `ua, ub`. The proof: after `|O| + 1` passes the
closure `R` is stable (`iter_stable`), so it is closed under the edges of `G[O]` other than the
edge of `d` (`reachO_closed`), and it lies in every set containing `d.1` closed in this sense
(`reachO_min`). A side `X` with leaving dart `d` is such a closed set, and `X \ R` has no
leaving dart, so `R = X` by connectivity of `G[O]` (`reachO_eq_side`). Conversely, if the
other end of the edge of `d` is not in `R`, then `R` is a side, `d` being its only leaving
dart (`reachO_isSide`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles

/-! ### The programs -/

/-- The vertices of `O = V \ Z`, `Z` given by the list `zs`. -/
def oList (I : Inst) (zs : List ℕ) : List ℕ := (I.map VR.v).filter fun v => !(zs.contains v)

/-- One pass of the closure inside `O` from the vertex list `Rl`, not using the edge of the dart `d`:
`w ∈ O` is added if one of its darts `(w, j)` (not dangling, different from `d` and from the mate
of `d`) has its mate at a vertex of `Rl`. -/
def passO (I : Inst) (ol : List ℕ) (d : Dart ℕ) (Rl : List ℕ) : List ℕ :=
  ol.filter fun w => Rl.contains w || (List.finRange 3).any fun j =>
    Rl.contains (mateI I (w, j)).1 && (w, j) != d && (w, j) != mateI I d && mateI I (w, j) != (w, j)

/-- `N` passes. -/
def reachO (I : Inst) (ol : List ℕ) (d : Dart ℕ) : ℕ → List ℕ → List ℕ
  | 0, Rl => Rl
  | N + 1, Rl => reachO I ol d N (passO I ol d Rl)

/-- **The test**: for every edge of `O` (a dart `d` at a vertex of `O`, not dangling, with mate in
`O`), with `R` the closure of `{d.1}` in `O` minus that edge (`|O| + 1` passes): either the mate's
vertex is in `R` (no bridge) or exactly one of `ua, ub` is in `R`. -/
def sideOK (I : Inst) (zs : List ℕ) (ua ub : ℕ) : Bool :=
  (oList I zs).all fun v => (List.finRange 3).all fun i =>
    let d : Dart ℕ := (v, i)
    let m := mateI I d
    !((oList I zs).contains m.1) || m == d ||
      let R := reachO I (oList I zs) d ((oList I zs).length + 1) [v]
      R.contains m.1 || (R.contains ua != R.contains ub)

/-! ### Lists as sets -/

theorem mem_oList {I : Inst} {zs : List ℕ} {v : ℕ} :
    v ∈ oList I zs ↔ v ∈ I.map VR.v ∧ v ∉ zs := by
  simp [oList, List.mem_filter]

theorem mem_oList_iff {I : Inst} (hF : FrameOK I) {zs : List ℕ} {v : ℕ} :
    v ∈ oList I zs ↔ v ∈ (frameI I).vs \ zs.toFinset := by
  rw [mem_oList, Finset.mem_sdiff, frameI_vs hF, vsI, List.mem_toFinset, List.mem_toFinset]

theorem mem_passO {I : Inst} {ol : List ℕ} {d : Dart ℕ} {Rl : List ℕ} {w : ℕ} :
    w ∈ passO I ol d Rl ↔ w ∈ ol ∧ (w ∈ Rl ∨ ∃ j : Fin 3, (mateI I (w, j)).1 ∈ Rl ∧
      (w, j) ≠ d ∧ (w, j) ≠ mateI I d ∧ mateI I (w, j) ≠ (w, j)) := by
  simp [passO, List.mem_filter, List.any_eq_true, bne_iff_ne, and_assoc]

theorem bne_contains {l : List ℕ} {a b : ℕ} :
    (l.contains a != l.contains b) = true ↔ (a ∈ l ↔ b ∉ l) := by
  rw [← List.contains_iff_mem, ← List.contains_iff_mem]
  cases l.contains a <;> cases l.contains b <;> simp

theorem reachO_eq (I : Inst) (ol : List ℕ) (d : Dart ℕ) :
    ∀ N Rl, reachO I ol d N Rl = (passO I ol d)^[N] Rl
  | 0, _ => rfl
  | N + 1, Rl => by rw [reachO, reachO_eq I ol d N, Function.iterate_succ_apply]

/-! ### Stability of the iteration -/

/-- A monotone map on lists, inflationary below `ol` and with values in `ol`, is stable after
`|ol| + 1` iterations from a list in `ol`. -/
theorem iter_stable {g : List ℕ → List ℕ} {ol : List ℕ}
    (hmono : ∀ A B : List ℕ, A ⊆ B → g A ⊆ g B) (hext : ∀ A : List ℕ, A ⊆ ol → A ⊆ g A)
    (hbd : ∀ A : List ℕ, g A ⊆ ol) {A : List ℕ} (hA : A ⊆ ol) :
    g (g^[ol.length + 1] A) ⊆ g^[ol.length + 1] A := by
  have hsub : ∀ k, g^[k] A ⊆ ol := by
    intro k
    cases k with
    | zero => exact hA
    | succ k => rw [Function.iterate_succ_apply']; exact hbd _
  have hinc : ∀ k, g^[k] A ⊆ g^[k + 1] A := by
    intro k
    rw [Function.iterate_succ_apply']
    exact hext _ (hsub k)
  have hpers : ∀ k, g^[k + 1] A ⊆ g^[k] A → g^[k + 2] A ⊆ g^[k + 1] A := by
    intro k h
    have e1 : g^[k + 2] A = g (g^[k + 1] A) := Function.iterate_succ_apply' g (k + 1) A
    have e2 : g^[k + 1] A = g (g^[k] A) := Function.iterate_succ_apply' g k A
    have := hmono _ _ h
    rwa [← e2, ← e1] at this
  have hcard : ∀ k, (g^[k] A).toFinset.card ≤ ol.length := fun k =>
    (Finset.card_le_card fun x hx =>
      List.mem_toFinset.mpr (hsub k (List.mem_toFinset.mp hx))).trans (List.toFinset_card_le ol)
  have hgrow : ∀ k, g^[k + 1] A ⊆ g^[k] A ∨ k ≤ (g^[k] A).toFinset.card := by
    intro k
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      by_cases hk : g^[k + 1] A ⊆ g^[k] A
      · exact Or.inl (hpers k hk)
      · right
        have h := ih.resolve_left hk
        have hss : (g^[k] A).toFinset ⊂ (g^[k + 1] A).toFinset := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun he => hk fun x hx => ?_⟩
          · exact List.mem_toFinset.mpr (hinc k (List.mem_toFinset.mp hx))
          · rw [← List.mem_toFinset, he]
            exact List.mem_toFinset.mpr hx
        have := Finset.card_lt_card hss
        omega
  rcases hgrow (ol.length + 1) with h | h
  · have e := Function.iterate_succ_apply' g (ol.length + 1) A
    rwa [e] at h
  · have := hcard (ol.length + 1)
    omega

/-! ### The closure -/

section Closure

variable {I : Inst} {ol : List ℕ} {d : Dart ℕ}

theorem passO_mono {A B : List ℕ} (h : A ⊆ B) : passO I ol d A ⊆ passO I ol d B := by
  intro w hw
  rw [mem_passO] at hw ⊢
  obtain ⟨hwo, hw | ⟨j, hj, h1, h2, h3⟩⟩ := hw
  · exact ⟨hwo, Or.inl (h hw)⟩
  · exact ⟨hwo, Or.inr ⟨j, h hj, h1, h2, h3⟩⟩

theorem passO_ext {A : List ℕ} (h : A ⊆ ol) : A ⊆ passO I ol d A := fun _ hw =>
  mem_passO.mpr ⟨h hw, Or.inl hw⟩

theorem passO_sub (A : List ℕ) : passO I ol d A ⊆ ol := fun _ hw => (mem_passO.mp hw).1

theorem reachO_sub : ∀ (N : ℕ) {Rl : List ℕ}, Rl ⊆ ol → reachO I ol d N Rl ⊆ ol
  | 0, _, h => h
  | N + 1, _, _ => reachO_sub N (passO_sub _)

theorem reachO_ext : ∀ (N : ℕ) {Rl : List ℕ}, Rl ⊆ ol → Rl ⊆ reachO I ol d N Rl
  | 0, _, _ => fun _ hw => hw
  | N + 1, _, h => fun _ hw => reachO_ext N (passO_sub _) (passO_ext h hw)

/-- The closedness of a vertex set inside `ol` under the edges other than the edge of `d`. -/
def Closed (I : Inst) (ol : List ℕ) (d : Dart ℕ) (X : ℕ → Prop) : Prop :=
  ∀ (w : ℕ) (j : Fin 3), w ∈ ol → X (mateI I (w, j)).1 → (w, j) ≠ d → (w, j) ≠ mateI I d →
    mateI I (w, j) ≠ (w, j) → X w

/-- **Minimality**: the closure lies in every closed set containing the start. -/
theorem reachO_min {X : ℕ → Prop} (hX : Closed I ol d X) :
    ∀ (N : ℕ) {Rl : List ℕ}, (∀ w ∈ Rl, X w) → ∀ w ∈ reachO I ol d N Rl, X w
  | 0, _, h => h
  | N + 1, Rl, h => by
    refine reachO_min hX N fun w hw => ?_
    obtain ⟨hwo, hw | ⟨j, hj, h1, h2, h3⟩⟩ := mem_passO.mp hw
    · exact h w hw
    · exact hX w j hwo (h _ hj) h1 h2 h3

/-- **Closedness** of the closure after `|ol| + 1` passes. -/
theorem reachO_closed {Rl : List ℕ} (hRl : Rl ⊆ ol) :
    Closed I ol d (· ∈ reachO I ol d (ol.length + 1) Rl) := by
  intro w j hw hm h1 h2 h3
  simp only [reachO_eq] at hm ⊢
  exact iter_stable (fun _ _ h => passO_mono h) (fun _ h => passO_ext h) passO_sub hRl
    (mem_passO.mpr ⟨hw, Or.inr ⟨j, hm, h1, h2, h3⟩⟩)

theorem sing_sub {v : ℕ} (hv : v ∈ ol) : [v] ⊆ ol := List.cons_subset.mpr ⟨hv, List.nil_subset _⟩

theorem mem_reachO_self {v : ℕ} (hv : v ∈ ol) (N : ℕ) : v ∈ reachO I ol d N [v] :=
  reachO_ext N (sing_sub hv) (List.mem_singleton_self v)

end Closure

/-! ### Sides of the bridges of `G[O]` -/

section Sides

variable {I : Inst} (hF : FrameOK I) {zs : List ℕ}
include hF

theorem mem_drt_iff {A B : Finset ℕ} {e : Dart ℕ} :
    e ∈ (frameI I).drt A B ↔ e.1 ∈ A ∧ (mateI I e).1 ∈ B := by
  rw [Frame.mem_drt, frameI_mate hF]

/-- If `X` is a side of a bridge of `G[O]` with leaving dart `d`, then the closure of `{d.1}`
in `G[O]` minus the edge of `d` is `X`. -/
theorem reachO_eq_side (hOc : (frameI I).RConn ((frameI I).vs \ zs.toFinset)) {X : Finset ℕ}
    {d : Dart ℕ} (hXO : X ⊆ (frameI I).vs \ zs.toFinset)
    (hd : (frameI I).drt X (((frameI I).vs \ zs.toFinset) \ X) = {d}) (w : ℕ) :
    w ∈ reachO I (oList I zs) d ((oList I zs).length + 1) [d.1] ↔ w ∈ X := by
  set O := (frameI I).vs \ zs.toFinset with hO
  set ol := oList I zs with hol
  set R := reachO I ol d (ol.length + 1) [d.1] with hR
  have hmem : ∀ e, e.1 ∈ X → (mateI I e).1 ∈ O → (mateI I e).1 ∉ X → e = d := by
    intro e h1 h2 h3
    have : e ∈ (frameI I).drt X (O \ X) :=
      (mem_drt_iff hF).mpr ⟨h1, Finset.mem_sdiff.mpr ⟨h2, h3⟩⟩
    rw [hd] at this
    exact Finset.mem_singleton.mp this
  have hdm : d ∈ (frameI I).drt X (O \ X) := by rw [hd]; exact Finset.mem_singleton_self d
  rw [mem_drt_iff hF, Finset.mem_sdiff] at hdm
  obtain ⟨hdX, hmO, hmX⟩ := hdm
  have hdo : d.1 ∈ ol := (mem_oList_iff hF).mpr (hXO hdX)
  have hdR : d.1 ∈ R := mem_reachO_self hdo _
  have hcl := reachO_closed (I := I) (d := d) (sing_sub hdo)
  -- `R ⊆ X`
  have hRX : ∀ w ∈ R, w ∈ X := by
    refine reachO_min (X := (· ∈ X)) ?_ _ ?_
    · intro w j hw hmX' _ h2 _
      by_contra hwX
      have hwO : (mateI I (mateI I (w, j))).1 ∈ O := by
        rw [hF.mate_mate]; exact (mem_oList_iff hF).mp hw
      have hwX' : (mateI I (mateI I (w, j))).1 ∉ X := by rw [hF.mate_mate]; exact hwX
      have he := hmem _ hmX' hwO hwX'
      apply h2
      rw [← he, hF.mate_mate]
    · intro w hw
      rw [List.mem_singleton] at hw
      rw [hw]; exact hdX
  -- `X ⊆ R`
  have hXR : ∀ w ∈ X, w ∈ R := by
    by_contra hc
    push Not at hc
    obtain ⟨w₀, hw₀X, hw₀R⟩ := hc
    set Y := X.filter fun w => w ∉ R with hY
    have hYO : Y ⊆ O := fun w hw => hXO (Finset.mem_filter.mp hw).1
    have hYne : Y.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨hw₀X, hw₀R⟩⟩
    have hdY : d.1 ∉ Y := fun h => (Finset.mem_filter.mp h).2 hdR
    have hYO' : Y ≠ O := fun h => hdY (h ▸ hXO hdX)
    obtain ⟨e, he⟩ := hOc Y hYO hYne hYO'
    rw [mem_drt_iff hF, Finset.mem_sdiff] at he
    obtain ⟨heY, hmeO, hmeY⟩ := he
    obtain ⟨heX, heR⟩ := Finset.mem_filter.mp heY
    by_cases hmeX : (mateI I e).1 ∈ X
    · have hmeR : (mateI I e).1 ∈ R := by
        by_contra hmR
        exact hmeY (Finset.mem_filter.mpr ⟨hmeX, hmR⟩)
      have h1 : (e.1, e.2) ≠ d := by
        intro h; rw [Prod.mk.eta] at h; exact heR (h ▸ hdR)
      have h2 : (e.1, e.2) ≠ mateI I d := by
        intro h; rw [Prod.mk.eta] at h; exact hmX (h ▸ heX)
      have h3 : mateI I (e.1, e.2) ≠ (e.1, e.2) := by
        rw [Prod.mk.eta]; intro h; rw [h] at hmeR; exact heR hmeR
      have hm' : (mateI I (e.1, e.2)).1 ∈ R := by rw [Prod.mk.eta]; exact hmeR
      exact heR (hcl e.1 e.2 ((mem_oList_iff hF).mpr (hXO heX)) hm' h1 h2 h3)
    · have := hmem e heX hmeO hmeX
      exact heR (this ▸ hdR)
  exact ⟨hRX w, hXR w⟩

/-- If the other end of the edge of `d` is not in the closure `R` of `{d.1}` in `G[O]` minus
that edge, then `R` is a side of a bridge of `G[O]`. -/
theorem reachO_isSide {d : Dart ℕ} (hd1 : d.1 ∈ oList I zs)
    (hm1 : (mateI I d).1 ∈ oList I zs)
    (hnot : (mateI I d).1 ∉ reachO I (oList I zs) d ((oList I zs).length + 1) [d.1]) :
    (frameI I).IsSide ((frameI I).vs \ zs.toFinset)
      (reachO I (oList I zs) d ((oList I zs).length + 1) [d.1]).toFinset := by
  set O := (frameI I).vs \ zs.toFinset with hO
  set ol := oList I zs with hol
  set R := reachO I ol d (ol.length + 1) [d.1] with hR
  have hsub : R ⊆ ol := reachO_sub _ (sing_sub hd1)
  have hdR : d.1 ∈ R := mem_reachO_self hd1 _
  have hcl := reachO_closed (I := I) (d := d) (sing_sub hd1)
  refine ⟨fun w hw => (mem_oList_iff hF).mp (hsub (List.mem_toFinset.mp hw)),
    ⟨d.1, List.mem_toFinset.mpr hdR⟩, Finset.card_eq_one.mpr ⟨d, ?_⟩⟩
  ext e
  rw [mem_drt_iff hF, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset,
    Finset.mem_singleton]
  constructor
  · rintro ⟨heR, hmeO, hmeR⟩
    by_contra hed
    apply hmeR
    have h1 : ((mateI I e).1, (mateI I e).2) ≠ d := by
      rw [Prod.mk.eta]
      intro h
      apply hnot
      rw [← h, hF.mate_mate]
      exact heR
    have h2 : ((mateI I e).1, (mateI I e).2) ≠ mateI I d := by
      rw [Prod.mk.eta]
      intro h
      apply hed
      have := congrArg (mateI I) h
      rwa [hF.mate_mate, hF.mate_mate] at this
    have h3 : mateI I ((mateI I e).1, (mateI I e).2) ≠ ((mateI I e).1, (mateI I e).2) := by
      rw [Prod.mk.eta, hF.mate_mate]
      intro h
      apply hmeR
      rw [← h]
      exact heR
    have hm' : (mateI I ((mateI I e).1, (mateI I e).2)).1 ∈ R := by
      rw [Prod.mk.eta, hF.mate_mate]; exact heR
    exact hcl _ _ ((mem_oList_iff hF).mpr hmeO) hm' h1 h2 h3
  · rintro rfl
    exact ⟨hdR, (mem_oList_iff hF).mp hm1, hnot⟩

end Sides

/-! ### The test -/

theorem sideOK_eq_true {I : Inst} {zs : List ℕ} {ua ub : ℕ} :
    sideOK I zs ua ub = true ↔ ∀ v ∈ oList I zs, ∀ i : Fin 3,
      (mateI I (v, i)).1 ∈ oList I zs → mateI I (v, i) ≠ (v, i) →
      (mateI I (v, i)).1 ∈ reachO I (oList I zs) (v, i) ((oList I zs).length + 1) [v] ∨
      (ua ∈ reachO I (oList I zs) (v, i) ((oList I zs).length + 1) [v] ↔
        ub ∉ reachO I (oList I zs) (v, i) ((oList I zs).length + 1) [v]) := by
  simp only [sideOK, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, bne_contains, List.contains_iff_mem]
  refine forall₂_congr fun v _ => forall_congr' fun i => ?_
  have hc : (oList I zs).contains (mateI I (v, i)).1 = false ↔ (mateI I (v, i)).1 ∉ oList I zs := by
    rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  rw [hc]
  tauto

/-- **The separation test**: when `G[O]` is connected, `sideOK` holds if and only if every side
of a bridge of `G[O]` contains exactly one of `ua, ub`. -/
theorem sideOK_iff {I : Inst} (hF : FrameOK I) (zs : List ℕ)
    (hOc : (frameI I).RConn ((frameI I).vs \ zs.toFinset)) (ua ub : ℕ) :
    sideOK I zs ua ub = true ↔
      ∀ X, (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X → (ua ∈ X ↔ ub ∉ X) := by
  rw [sideOK_eq_true]
  constructor
  · rintro h X ⟨hXO, -, hX1⟩
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hX1
    have hdm : d ∈ (frameI I).drt X (((frameI I).vs \ zs.toFinset) \ X) := by
      rw [hd]; exact Finset.mem_singleton_self d
    rw [mem_drt_iff hF, Finset.mem_sdiff] at hdm
    obtain ⟨hdX, hmO, hmX⟩ := hdm
    have heq := reachO_eq_side hF hOc hXO hd
    obtain ⟨v, i⟩ := d
    have hmd : mateI I (v, i) ≠ (v, i) := fun he => hmX (by rw [he]; exact hdX)
    rcases h v ((mem_oList_iff hF).mpr (hXO hdX)) i ((mem_oList_iff hF).mpr hmO) hmd with h1 | h1
    · exact absurd ((heq _).mp h1) hmX
    · rwa [heq, heq] at h1
  · intro h v hv i hm hmd
    by_cases hR : (mateI I (v, i)).1 ∈ reachO I (oList I zs) (v, i) ((oList I zs).length + 1) [v]
    · exact Or.inl hR
    · right
      have hs := reachO_isSide hF (d := (v, i)) hv hm hR
      have := h _ hs
      simpa only [List.mem_toFinset] using this

end GraphPuzzles.EvenCycles.Algo.StepCap
