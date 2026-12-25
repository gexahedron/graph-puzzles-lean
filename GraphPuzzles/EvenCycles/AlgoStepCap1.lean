module

public import GraphPuzzles.EvenCycles.AlgoStepCapRepl
public import GraphPuzzles.EvenCycles.AlgoStepCapSide
public import GraphPuzzles.EvenCycles.AlgoStepCapUnsplit

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 1: general tools

* `PresAgree`: two presentations that agree on the active darts (and, at marked darts, on the
  mark data) give the same signed marked line graph (`HH_congr`) and the same well-formedness
  (`wf_congr`). The sub-instances of §6 are records whose decoded presentation agrees in this
  sense with the presentations `pres2odd`, `pres2even`, `pres3` of `Cap7`–`Cap9`.
* `frameI_of_eq`: an instance whose decoded data are those of a given frame decodes to it.
* `look_filterMap`: looking up a record in an instance built by `List.filterMap`.
* `OutECD H o`: `o` is the list of step lists of an even-cycle decomposition of `H`; its
  behaviour under adding a cycle, and `replOut_spec` in this form.
* Splitting a list of steps at a vertex name (`takeWhile`/`dropWhile`), and the edges of a
  closed walk split into two paths.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres

open scoped BigOperators

/-! ### Congruence of `HH` and `WF` -/

section Congr

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P P' : Pres V N}

/-- Two presentations agree on the active darts of `F` (the mark data only at marked darts). -/
structure PresAgree (F : Frame V) (P P' : Pres V N) : Prop where
  ν : ∀ d : Dart V, d.1 ∈ F.vs → P.ν d = P'.ν d
  τ : ∀ v ∈ F.vs, ∀ i, P.τ v i = P'.τ v i
  kp : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true → P.kp d = P'.kp d
  μ : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true → P.μ d = P'.μ d
  ε : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true → P.ε d = P'.ε d

/-- Agreement without marks: names and signs suffice. -/
theorem PresAgree.of_unmarked (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
    (hν : ∀ d : Dart V, d.1 ∈ F.vs → P.ν d = P'.ν d)
    (hτ : ∀ v ∈ F.vs, ∀ i, P.τ v i = P'.τ v i) : PresAgree F P P' where
  ν := hν
  τ := hτ
  kp d hd h := by rw [hM d hd] at h; exact absurd h (by decide)
  μ d hd h := by rw [hM d hd] at h; exact absurd h (by decide)
  ε d hd h := by rw [hM d hd] at h; exact absurd h (by decide)

theorem tri_congr (h : PresAgree F P P') {v : V} (hv : v ∈ F.vs) : tri P v = tri P' v := by
  simp only [tri, h.ν (v, 0) hv, h.ν (v, 1) hv, h.ν (v, 2) hv, h.τ v hv]

theorem hm_congr (h : PresAgree F P P') {d : Dart V} (hd : d.1 ∈ F.vs) :
    hm F P d = hm F P' d := by
  unfold hm
  by_cases hmk : F.mkd d = true
  · simp only [hmk, ite_true, h.kp d hd hmk, h.μ d hd hmk, h.ε d hd hmk, h.ν d hd,
      h.ν _ (F.mate_vs d hd)]
  · simp [hmk]

/-- **Congruence of the signed marked line graph.** -/
theorem HH_congr (h : PresAgree F P P') : HH F P = HH F P' := by
  unfold HH
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [block, tri_congr h hv, hm_congr h (d := (v, 0)) hv, hm_congr h (d := (v, 1)) hv,
    hm_congr h (d := (v, 2)) hv]

/-- **Congruence of well-formedness.** -/
theorem wf_congr (hP : WF F P) (h : PresAgree F P P') : WF F P' where
  ν_eq d d' hd hd' := by rw [← h.ν d hd, ← h.ν d' hd']; exact hP.ν_eq d d' hd hd'
  kp_mate d hd hmk := by
    have hm' : F.mkd (F.mate d) = true := by rw [F.mkd_mate]; exact hmk
    rw [← h.kp _ (F.mate_vs d hd) hm', ← h.kp d hd hmk]
    exact hP.kp_mate d hd hmk
  μ_mate d hd hmk hk := by
    have hm' : F.mkd (F.mate d) = true := by rw [F.mkd_mate]; exact hmk
    rw [← h.kp d hd hmk] at hk
    rw [← h.μ _ (F.mate_vs d hd) hm', ← h.μ d hd hmk]
    exact hP.μ_mate d hd hmk hk
  μ_eq d d' hd hd' hm hm' hk hk' hμ := by
    rw [← h.kp d hd hm] at hk
    rw [← h.kp d' hd' hm'] at hk'
    rw [← h.μ d hd hm, ← h.μ d' hd' hm'] at hμ
    exact hP.μ_eq d d' hd hd' hm hm' hk hk' hμ
  μ_ne_ν d d' hd hd' hm hk := by
    rw [← h.kp d hd hm] at hk
    rw [← h.μ d hd hm, ← h.ν d' hd']
    exact hP.μ_ne_ν d d' hd hd' hm hk
  ε_mate d hd hmk hk := by
    have hm' : F.mkd (F.mate d) = true := by rw [F.mkd_mate]; exact hmk
    rw [← h.kp d hd hmk] at hk
    rw [← h.ε d hd hmk, ← h.ε _ (F.mate_vs d hd) hm']
    exact hP.ε_mate d hd hmk hk

end Congr

/-! ### Decoding an instance to a given frame -/

section Decode

theorem frameOK_of_eq {y : Inst} (G : Frame ℕ) (hnd : (y.map VR.v).Nodup) (hvs : vsI y = G.vs)
    (hmate : ∀ d, mateI y d = G.mate d) (hmk : ∀ d, mkI y d = G.mkd d) : FrameOK y where
  nodup := hnd
  mate_mate d := by simp only [hmate]; exact G.mate_mate d
  mate_vs d hd := by rw [hvs] at hd ⊢; rw [hmate]; exact G.mate_vs d hd
  loopless d hd hne := by rw [hvs] at hd; rw [hmate] at hne ⊢; exact G.loopless d hd hne
  one_dangling v hv i j hi hj := by
    rw [hvs] at hv; rw [hmate] at hi hj; exact G.one_dangling v hv i j hi hj
  mkd_mate d := by rw [hmate, hmk, hmk]; exact G.mkd_mate d
  mkd_dangling d hd := by rw [hmk] at hd; rw [hmate]; exact G.mkd_dangling d hd

/-- **An instance with the data of a frame decodes to that frame.** -/
theorem frameI_of_eq {y : Inst} (G : Frame ℕ) (hnd : (y.map VR.v).Nodup) (hvs : vsI y = G.vs)
    (hmate : ∀ d, mateI y d = G.mate d) (hmk : ∀ d, mkI y d = G.mkd d) :
    frameI y = G := by
  rw [frameI_eq (frameOK_of_eq G hnd hvs hmate hmk)]
  have e1 : mateI y = G.mate := funext hmate
  have e2 : mkI y = G.mkd := funext hmk
  cases G
  simp only [mkFrame, Frame.mk.injEq]
  exact ⟨hvs, e1, e2⟩

/-- Looking up a record in an instance built by `filterMap` with a map keeping the vertex. -/
theorem look_filterMap {I : Inst} (hnd : (I.map VR.v).Nodup) (g : VR → Option VR)
    (hg : ∀ r r', g r = some r' → r'.v = r.v) (v : ℕ) :
    look (I.filterMap g) v = (look I v).bind g := by
  induction I with
  | nil => rfl
  | cons r I ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have ih' := ih hnd.2
    rw [List.filterMap_cons]
    cases hgr : g r with
    | none =>
      simp only
      rw [ih']
      simp only [look, List.find?_cons]
      by_cases hv : r.v = v
      · subst hv
        have : List.find? (fun r' => r'.v == r.v) I = none := by
          rw [List.find?_eq_none]
          intro x hx hxv
          exact hnd.1 ⟨x, hx, by simpa using hxv⟩
        simp [this, hgr]
      · have : (r.v == v) = false := by simpa using hv
        simp [this]
    | some r' =>
      have hr' := hg r r' hgr
      simp only [look, List.find?_cons]
      by_cases hv : r.v = v
      · have h1 : (r'.v == v) = true := by simp [hr', hv]
        have h2 : (r.v == v) = true := by simp [hv]
        simp [h1, h2, hgr]
      · have h1 : (r'.v == v) = false := by simp [hr', hv]
        have h2 : (r.v == v) = false := by simpa using hv
        simp only [h1, h2]
        exact ih'

theorem nmI_le_of {y : Inst} {B : ℕ} (h : ∀ r ∈ y, r.recMax ≤ B) : nmI y ≤ B := by
  induction y with
  | nil => simp [nmI]
  | cons r y ih =>
    simp only [nmI, List.foldr_cons] at ih ⊢
    exact max_le (h r (by simp)) (ih fun r' hr' => h r' (by simp [hr']))

theorem recMax_le_iff {r : VR} {B : ℕ} : r.recMax ≤ B ↔ r.v + 1 ≤ B ∧ VR.drMax r.d0 ≤ B ∧
    VR.drMax r.d1 ≤ B ∧ VR.drMax r.d2 ≤ B := by
  simp only [VR.recMax, max_le_iff]

theorem drMax_le_iff {d : DR} {B : ℕ} : VR.drMax d ≤ B ↔ d.mv + 1 ≤ B ∧ d.nu + 1 ≤ B ∧
    d.mu + 1 ≤ B := by
  simp only [VR.drMax, max_le_iff]

theorem dr_max_le {r : VR} (i : Fin 3) : VR.drMax (r.dr i) ≤ r.recMax := by
  have h := recMax_le_iff.mp (le_refl r.recMax)
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem mateI_fst_lt {I : Inst} {d : Dart ℕ} (hd : d.1 ∈ vsI I) :
    (mateI I d).1 + 1 ≤ nmI I := by
  obtain ⟨r, hr, hrI, -⟩ := exists_look hd
  simp only [mateI, hr]
  have h1 := dr_max_le (r := r) d.2
  have h2 := recMax_le_nmI hrI
  rw [drMax_le_iff] at h1
  omega

theorem nuI_lt {I : Inst} {d : Dart ℕ} (hd : d.1 ∈ vsI I) : nuI I d + 1 ≤ nmI I := by
  obtain ⟨r, hr, hrI, -⟩ := exists_look hd
  simp only [nuI, hr]
  have h1 := dr_max_le (r := r) d.2
  have h2 := recMax_le_nmI hrI
  rw [drMax_le_iff] at h1
  omega

theorem midI_lt {I : Inst} {d : Dart ℕ} (hd : d.1 ∈ vsI I) : midI I d + 1 ≤ nmI I := by
  obtain ⟨r, hr, hrI, -⟩ := exists_look hd
  simp only [midI, hr]
  have h1 := dr_max_le (r := r) d.2
  have h2 := recMax_le_nmI hrI
  rw [drMax_le_iff] at h1
  omega

theorem v_lt {I : Inst} {v : ℕ} (hv : v ∈ vsI I) : v + 1 ≤ nmI I := by
  obtain ⟨r, -, hrI, rfl⟩ := exists_look hv
  have h2 := recMax_le_nmI hrI
  have : r.v + 1 ≤ r.recMax := le_max_left _ _
  omega

end Decode

/-! ### Outputs that are even-cycle decompositions -/

section Out

/-- `o` is the list of step lists of an even-cycle decomposition of `H`. -/
def OutECD (H : SGraph ℕ) (o : Out) : Prop :=
  ∃ cs : List (SCycle ℕ), cs.map SCycle.steps = o ∧ IsECD H cs

theorem goodI_iff {I : Inst} {o : Out} : GoodI I o ↔ OutECD (HHI I) o := Iff.rfl

theorem OutECD.congr {H H' : SGraph ℕ} {o : Out} (h : OutECD H o) (e : H = H') :
    OutECD H' o := e ▸ h

/-- Adding an even cycle. -/
theorem OutECD.cons {H : SGraph ℕ} {o : Out} (h : OutECD H o) (c : SCycle ℕ)
    (hc : c.parity = 0) : OutECD (c.edges + H) (c.steps :: o) := by
  obtain ⟨cs, rfl, hcs, hcs0⟩ := h
  refine ⟨c :: cs, rfl, ?_, ?_⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons]
    rw [hcs]
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs0 d hd

/-- Two even cycles. -/
theorem outECD_pair (c₁ c₂ : SCycle ℕ) (h₁ : c₁.parity = 0) (h₂ : c₂.parity = 0) :
    OutECD (c₁.edges + c₂.edges) [c₁.steps, c₂.steps] := by
  have h0 : OutECD 0 [] := ⟨[], rfl, by simp [IsDecomp], by simp⟩
  have := (h0.cons c₂ h₂).cons c₁ h₁
  simpa using this

/-- `replOut_spec` for outputs. -/
theorem OutECD.repl {a b : ℕ} {t : F₂} {P : List (ℕ × F₂)} {R : SGraph ℕ} {o : Out}
    (h : OutECD ((s(a, b), t) ::ₘ R) o) (hP : P ≠ []) (ha : firstOr P b = a)
    (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, ¬ VMem v ((s(a, b), t) ::ₘ R))
    (hpar : (P.map Prod.snd).sum = t) :
    OutECD ((pathEdges P b : Multiset (SEdge ℕ)) + R) (replOut a b t P o) := by
  obtain ⟨cs, rfl, hcs⟩ := h
  exact replOut_spec hcs hP ha hnd hfresh hpar

/-- `unsplitOut_spec` for outputs. -/
theorem OutECD.unsplit {x Y a b a' b' : ℕ} {α₁ β₁ γ δ c : F₂} {R : SGraph ℕ} {o : Out}
    (h : OutECD ((s(x, a), α₁ + c) ::ₘ (s(x, b), β₁ + c) ::ₘ (s(x, a'), γ) ::ₘ
      (s(x, b'), δ) ::ₘ R) o)
    (hxR : ¬ VMem x R) (hYR : ¬ VMem Y R) (hYx : Y ≠ x)
    (ha : a ≠ x) (hb : b ≠ x) (ha' : a' ≠ x) (hb' : b' ≠ x)
    (hYa : Y ≠ a) (hYb : Y ≠ b) (hYa' : Y ≠ a') (hYb' : Y ≠ b') :
    OutECD ((s(x, a), α₁) ::ₘ (s(x, b), β₁) ::ₘ (s(Y, a'), γ) ::ₘ (s(Y, b'), δ) ::ₘ
      (digon x Y c c + R)) (unsplitOut x Y a b a' b' α₁ β₁ γ δ c o) := by
  obtain ⟨cs, rfl, hcs⟩ := h
  exact unsplitOut_spec hcs hxR hYR hYx ha hb ha' hb' hYa hYb hYa' hYb'

/-- The total length of an output. -/
def outSize (o : Out) : ℕ := (o.map List.length).sum

end Out

/-! ### Splitting steps at a vertex -/

section Split

variable {α : Type*} [DecidableEq α]

/-- The part before the first step at `y`. -/
def preAt (y : α) (l : List (α × F₂)) : List (α × F₂) := l.takeWhile fun p => p.1 != y

/-- The part from the first step at `y` on. -/
def postAt (y : α) (l : List (α × F₂)) : List (α × F₂) := l.dropWhile fun p => p.1 != y

theorem preAt_append_postAt (y : α) (l : List (α × F₂)) : preAt y l ++ postAt y l = l :=
  List.takeWhile_append_dropWhile

theorem split_at_mem {y : α} {l : List (α × F₂)} (hy : y ∈ l.map Prod.fst) :
    y ∉ (preAt y l).map Prod.fst ∧ ∃ t rest, postAt y l = (y, t) :: rest := by
  induction l with
  | nil => simp at hy
  | cons p l ih =>
    by_cases hp : p.1 = y
    · subst hp
      refine ⟨by simp [preAt], p.2, l, by simp [postAt]⟩
    · have : (p.1 != y) = true := by simpa using hp
      have hy' : y ∈ l.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hy
        rcases hy with h | h
        · exact absurd h.symm hp
        · exact h
      obtain ⟨h1, t, rest, h2⟩ := ih hy'
      refine ⟨?_, t, rest, ?_⟩
      · simp only [preAt, List.takeWhile_cons, this, ite_true, List.map_cons, List.mem_cons,
          not_or]
        exact ⟨Ne.symm hp, h1⟩
      · simp only [postAt, List.dropWhile_cons, this, ite_true]
        exact h2

/-- A closed walk cut into two paths at two of its vertices. -/
theorem cycEdges_split (x y : α) (s t : F₂) (m m' : List (α × F₂)) :
    (cycEdges ((x, s) :: m ++ (y, t) :: m') : Multiset (SEdge α)) =
      (pathEdges ((x, s) :: m) y : Multiset (SEdge α)) + pathEdges ((y, t) :: m') x := by
  have : cycEdges ((x, s) :: m ++ (y, t) :: m') = pathEdges ((x, s) :: m ++ (y, t) :: m') x :=
    rfl
  rw [this, pathEdges_append]
  simp

end Split

end GraphPuzzles.EvenCycles.Algo.StepCap
