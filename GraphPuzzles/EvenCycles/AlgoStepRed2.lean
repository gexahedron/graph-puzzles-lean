module

public import GraphPuzzles.EvenCycles.AlgoStepRed1

@[expose] public section

/-!
# Step `red` of Theorem 1.3 (Lemma 4.2), II: the identification of `p_u` and `p_v` as a program

`identOut p w y₂ y₃ a b g mode o` is the construction of `HasECD.identify` (`Identify.lean`,
proof of Lemma 4.2) on the step lists `o` of an even-cycle decomposition of
`H_S = y₂p (a) + py₃ (b) + y₂y₃ (g) + R`, where `w` has degree two:

* if no cycle passes through both `p` and `w`, rename `w` to `p` in every cycle;
* otherwise let `C` be the first cycle through `p` and `w` and `C'` the first other cycle
  containing the edge `d_u = y₂y₃` of sign `g`; exchange the path `q_u = y₂ p y₃` and `d_u`
  between `C` and `C'` (`delV`, `replE`); if `z_u = 1` (`mode = some m`, `y₂` on the odd digon
  `y₂ m` of a mark) exchange in addition the two edges of that digon (change the sign of
  `y₂y₃` and of the digon edge in the first cycle, and of the digon edge in the second);
  then rename `w` to `p`.

`identOut_spec` is `HasECD.identify` with the decomposition given by the program.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepRed

open GraphPuzzles GraphPuzzles.EvenCycles

variable {α : Type*} [DecidableEq α]

/-- The step list passes through `p` and `w`. -/
def hasPW (p w : α) (s : List (α × F₂)) : Bool :=
  s.any (fun q => decide (q.1 = p)) && s.any (fun q => decide (q.1 = w))

/-- The closed walk with the step list `s` contains the edge `e`. -/
def hasE (e : SEdge α) (s : List (α × F₂)) : Bool := (cycEdges s).contains e

theorem hasPW_iff (p w : α) (c : SCycle α) :
    hasPW p w c.steps = true ↔ p ∈ c.verts ∧ w ∈ c.verts := by
  simp [hasPW, SCycle.verts, List.any_eq_true]

theorem hasE_iff (e : SEdge α) (c : SCycle α) : hasE e c.steps = true ↔ e ∈ c.edges := by
  rw [hasE, List.contains_iff_mem, SCycle.mem_edges_iff]

/-- **The identification of `p_u` and `p_v`** (proof of Lemma 4.2) on step lists. -/
def identOut (p w y₂ y₃ : α) (a b g : F₂) (mode : Option α) (o : List (List (α × F₂))) :
    List (List (α × F₂)) :=
  match pickL (hasPW p w) o with
  | none => o.map (renS w p)
  | some (sC, o₁) =>
    match pickL (hasE (s(y₂, y₃), g)) o₁ with
    | none => o.map (renS w p)
    | some (sC', rest) =>
      match mode with
      | none => (delV p sC :: replE y₂ y₃ g [(y₂, a), (p, b)] sC' :: rest).map (renS w p)
      | some m =>
        (replE y₂ m (if hasE (s(y₂, m), 0) (replE y₂ y₃ (a + b) [(y₂, g)] (delV p sC))
            then 0 else 1)
          [(y₂, (if hasE (s(y₂, m), 0) (replE y₂ y₃ (a + b) [(y₂, g)] (delV p sC))
            then 0 else 1) + 1)] (replE y₂ y₃ (a + b) [(y₂, g)] (delV p sC)) ::
          replE y₂ m ((if hasE (s(y₂, m), 0) (replE y₂ y₃ (a + b) [(y₂, g)] (delV p sC))
            then 0 else 1) + 1)
            [(y₂, if hasE (s(y₂, m), 0) (replE y₂ y₃ (a + b) [(y₂, g)] (delV p sC))
              then 0 else 1)] (replE y₂ y₃ g [(y₂, a), (p, b)] sC') :: rest).map (renS w p)

/-- `SCycle.remove_path` with the steps given by `delV`. -/
theorem remove_pathC (C : SCycle α) {p y₂ y₃ : α} {a b : F₂} (hpC : p ∈ C.verts)
    (hst : star C.edges p = {(s(y₂, p), a), (s(p, y₃), b)}) (h3 : 3 ≤ C.verts.length)
    (hp2 : p ≠ y₂) (hp3 : p ≠ y₃) :
    ∃ (c₁ : SCycle α) (RC : SGraph α), c₁.steps = delV p C.steps ∧
      C.edges = (s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ RC ∧
      c₁.edges = (s(y₂, y₃), a + b) ::ₘ RC ∧ c₁.parity = C.parity ∧
      (∀ v, v ∈ c₁.verts ↔ v ∈ C.verts ∧ v ≠ p) ∧ (∀ e ∈ RC, p ∉ e.1) := by
  obtain ⟨y, z, s, s', R, c', hsteps, hC, hc', hpar, hv, hR, -⟩ := removeVertexC C hpC h3
  have hst' : star C.edges p = {(s(y, p), s), (s(p, z), s')} := by
    rw [hC, star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_eq_zero_of_forall hR]
    rfl
  rw [hst] at hst'
  have mem_ne : ∀ {u v q : α}, u ∈ s(v, q) → u ≠ q → u = v := by
    intro u v q h hu
    rcases Sym2.mem_iff.mp h with h | h
    · exact h
    · exact absurd h hu
  rcases pair_eq_pair hst' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k1, rfl⟩ := Prod.mk.inj h1
    obtain ⟨k2, rfl⟩ := Prod.mk.inj h2
    have hy : y₂ = y := mem_ne (k1 ▸ Sym2.mem_mk_left y₂ p) (Ne.symm hp2)
    have hz : y₃ = z := by
      have := k2 ▸ Sym2.mem_mk_right p y₃
      rw [Sym2.eq_swap] at this
      exact mem_ne this (Ne.symm hp3)
    subst hy; subst hz
    exact ⟨c', R, hsteps, hC, hc', hpar, hv, hR⟩
  · obtain ⟨k1, rfl⟩ := Prod.mk.inj h1
    obtain ⟨k2, rfl⟩ := Prod.mk.inj h2
    have hz : y₂ = z := by
      have := k1 ▸ Sym2.mem_mk_left y₂ p
      rw [Sym2.eq_swap] at this
      exact mem_ne this (Ne.symm hp2)
    have hy : y₃ = y := mem_ne (k2 ▸ Sym2.mem_mk_right p y₃) (Ne.symm hp3)
    subst hy; subst hz
    refine ⟨c', R, hsteps, ?_, ?_, hpar, hv, hR⟩
    · rw [hC, Multiset.cons_swap, Sym2.eq_swap (a := y₃), Sym2.eq_swap (a := p) (b := y₂)]
    · rw [hc', Sym2.eq_swap, add_comm]

/-- **`HasECD.identify` with the decomposition computed by `identOut`.** -/
theorem identOut_spec {R : SGraph α} {p w y₂ y₃ : α} {a b g : F₂} {mode : Option α}
    {cs : List (SCycle α)}
    (h : IsECD ((s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R) cs)
    (hpR : ¬ VMem p R) (hw : Multiset.card (star R w) = 2) (hwp : w ≠ p) (hw2 : w ≠ y₂)
    (hw3 : w ≠ y₃) (hp2 : p ≠ y₂) (hp3 : p ≠ y₃) (h23 : y₂ ≠ y₃)
    (hz : (mode = none ∧ g = a + b) ∨ ∃ m, mode = some m ∧ g = a + b + 1 ∧
      ∃ (ζ : F₂) (R' : SGraph α), R = (s(y₂, m), ζ) ::ₘ (s(y₂, m), ζ + 1) ::ₘ R' ∧
        (∀ e ∈ R', y₂ ∉ e.1) ∧ m ≠ p ∧ m ≠ y₃ ∧ m ≠ y₂) :
    ∃ cs' : List (SCycle α),
      cs'.map SCycle.steps = identOut p w y₂ y₃ a b g mode (cs.map SCycle.steps) ∧
      IsECD (((s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R).map
        (emap fun x ↦ if x = w then p else x)) cs' := by
  set G := (s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R with hG
  have hcs := h
  cases hpick : pickL (hasPW p w ∘ SCycle.steps) cs with
  | none =>
    have hsep : ∀ c ∈ cs, ¬ (p ∈ c.verts ∧ w ∈ c.verts) := by
      intro c hc hpw
      have h0 := pickL_none hpick c hc
      simp only [Function.comp] at h0
      rw [(hasPW_iff p w c).mpr hpw] at h0
      exact absurd h0 (by decide)
    obtain ⟨cs', h1, h2⟩ := IsECD.identify_of_sep_steps hcs hsep
    refine ⟨cs', ?_, h2⟩
    rw [h1]
    simp only [identOut, pickL_map, hpick, Option.map_none]
  | some Cr =>
  obtain ⟨C, rest₀⟩ := Cr
  obtain ⟨hPC, l₁, l₂, hcsl, hrest₀⟩ := pickL_some hpick
  obtain ⟨hpC, hwC⟩ := (hasPW_iff p w C).mp hPC
  have hC : C ∈ cs := by rw [hcsl]; simp
  have hperm₀ : cs.Perm (C :: rest₀) := by rw [hcsl, hrest₀]; exact List.perm_middle
  have hpR' : ∀ e ∈ R, p ∉ e.1 := fun e he hpe ↦ hpR ⟨e, he, hpe⟩
  have hstp : star G p = {(s(y₂, p), a), (s(p, y₃), b)} := by
    rw [hG, star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_cons_of_not_mem _ (by simp [hp2, hp3]), star_eq_zero_of_forall hpR']
    rfl
  have hstw : star G w = star R w := by
    rw [hG, star_cons_of_not_mem _ (by simp [hwp, hw2]), star_cons_of_not_mem _ (by simp [hwp, hw3]),
      star_cons_of_not_mem _ (by simp [hw2, hw3])]
  -- `C` contains the path `q_u`
  have hstC : star C.edges p = {(s(y₂, p), a), (s(p, y₃), b)} := by
    obtain ⟨e, he, hpe⟩ := C.exists_edge_of_mem_verts hpC
    have heG : e ∈ star G p := Multiset.mem_filter.mpr ⟨Multiset.mem_of_le (hcs.1.le hC) he, hpe⟩
    rw [hstp] at heG
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at heG
    rcases heG with rfl | rfl
    · exact (hcs.1.deg_two hstp hC he).2.2
    · rw [Multiset.pair_comm]
      exact (hcs.1.deg_two (by rw [hstp, Multiset.pair_comm]) hC he).2.2
  have hlen : 3 ≤ C.verts.length := by
    have hy₂C : y₂ ∈ C.verts := by
      have : (s(y₂, p), a) ∈ star C.edges p := by rw [hstC]; simp
      exact C.verts_mem_of_mem_edges (Multiset.mem_of_le (star_le _ _) this) (Sym2.mem_mk_left _ _)
    have hsub : ({p, w, y₂} : Finset α) ⊆ C.verts.toFinset := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [List.mem_toFinset]
      rcases hv with rfl | rfl | rfl <;> assumption
    have h3 : ({p, w, y₂} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨p, w, y₂, hwp.symm, hp2, hw2, rfl⟩
    have := Finset.card_le_card hsub
    have hc := List.toFinset_card_of_nodup (show C.verts.Nodup from C.nodup)
    rw [hc, h3] at this
    exact this
  obtain ⟨c₁, RC, hc₁s, hCe, hc₁e, hc₁p, hc₁v, hRC⟩ := remove_pathC C hpC hstC hlen hp2 hp3
  -- `d_u` lies on another cycle
  obtain ⟨C₀, hC₀, hdC₀⟩ := hcs.1.exists_mem
    (show (s(y₂, y₃), g) ∈ G by simp [hG])
  have hdC : (s(y₂, y₃), g) ∉ C.edges := by
    intro hd
    have hdR : (s(y₂, y₃), g) ∈ RC := by
      rw [hCe] at hd
      simp only [Multiset.mem_cons, Prod.mk.injEq] at hd
      rcases hd with ⟨h1, -⟩ | ⟨h1, -⟩ | hd
      · exact absurd (Sym2.eq_iff.mp h1) (by tauto)
      · exact absurd (Sym2.eq_iff.mp h1) (by tauto)
      · exact hd
    obtain ⟨R₁, hR₁⟩ := Multiset.exists_cons_of_mem hdR
    have hle : (s(y₂, y₃), a + b) ::ₘ (s(y₂, y₃), g) ::ₘ 0 ≤ c₁.edges := by
      rw [hc₁e, hR₁]; simp
    obtain ⟨hdg, -⟩ := c₁.eq_digon_of_two_parallel hle
    have hwc₁ : w ∈ c₁.verts := (hc₁v w).mpr ⟨hwC, hwp⟩
    obtain ⟨e, he, hwe⟩ := c₁.exists_edge_of_mem_verts hwc₁
    rw [hdg] at he
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at he
    rcases he with rfl | rfl <;> simp only [Sym2.mem_iff] at hwe <;> tauto
  have hC₀C : C₀ ≠ C := by rintro rfl; exact hdC hdC₀
  have hC₀rest : C₀ ∈ rest₀ := by
    have := hperm₀.subset hC₀
    rcases List.mem_cons.mp this with h | h
    · exact absurd h hC₀C
    · exact h
  -- the second pick: the first such cycle `C'`
  cases hpick₂ : pickL (hasE (s(y₂, y₃), g) ∘ SCycle.steps) rest₀ with
  | none =>
    exfalso
    have h0 := pickL_none hpick₂ C₀ hC₀rest
    simp only [Function.comp] at h0
    rw [(hasE_iff _ C₀).mpr hdC₀] at h0
    exact absurd h0 (by decide)
  | some Dr =>
  obtain ⟨C', rest⟩ := Dr
  obtain ⟨hPD, m₁, m₂, hrl, hrest⟩ := pickL_some hpick₂
  have hdC' : (s(y₂, y₃), g) ∈ C'.edges := (hasE_iff _ C').mp hPD
  have hperm : cs.Perm (C :: C' :: rest) :=
    hperm₀.trans (List.Perm.cons _ (by rw [hrl, hrest]; exact List.perm_middle))
  have hH : G = C.edges + C'.edges + (rest.map SCycle.edges).sum := by
    rw [hcs.1.eq_add_of_perm hperm]; simp [add_assoc]
  -- `p` and `w` lie on `C` only
  have hp_only := hcs.1.not_mem_rest hperm (by rw [hstp]; simp) hpC
  have hw_only := hcs.1.not_mem_rest hperm (by rw [hstw, hw]) hwC
  have hpC' : p ∉ C'.verts := hp_only C' (by simp)
  have hwC' : w ∉ C'.verts := hw_only C' (by simp)
  have hrestp : ∀ c ∈ rest, p ∉ c.verts := fun c hc ↦ hp_only c (by simp [hc])
  have hpar : ∀ c ∈ C :: C' :: rest, c.parity = 0 := fun c hc ↦ hcs.2 c (hperm.symm.subset hc)
  -- the path `q_u` replacing `d_u` in `C'`
  obtain ⟨c₂, hc₂s, hc₂e, hc₂p, hc₂v⟩ := replaceEdgeC C' hdC' [(y₂, a), (p, b)] (by simp) rfl
    (by simp) (by simpa using hpC')
  have hc₂e' : (s(y₂, y₃), g) ::ₘ c₂.edges =
      (s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ C'.edges := by
    rw [hc₂e]; rfl
  have hc₂p' : c₂.parity + g = a + b + C'.parity := by rw [hc₂p]; simp [add_assoc]
  have hc₂v' : ∀ v, v ∈ c₂.verts ↔ v ∈ C'.verts ∨ v = p := by
    intro v; rw [hc₂v]; simp
  -- the new decomposition separates `p` and `w`
  have finish : ∀ D₁ D₂ : SCycle α, D₁.edges + D₂.edges = C.edges + C'.edges →
      D₁.parity = 0 → D₂.parity = 0 → p ∉ D₁.verts → w ∉ D₂.verts →
      ∃ cs' : List (SCycle α), cs'.map SCycle.steps =
          (D₁.steps :: D₂.steps :: rest.map SCycle.steps).map (renS w p) ∧
        IsECD (G.map (emap fun x ↦ if x = w then p else x)) cs' := by
    intro D₁ D₂ hE hD₁ hD₂ hpD₁ hwD₂
    have hdec : IsECD G (D₁ :: D₂ :: rest) := by
      refine ⟨?_, ?_⟩
      · simp only [IsDecomp, List.map_cons, List.sum_cons]
        rw [hH, ← add_assoc, hE, add_assoc]
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact hD₁
        · exact hD₂
        · exact hpar c (by simp [hc])
    obtain ⟨cs', h1, h2⟩ := IsECD.identify_of_sep_steps hdec (p := p) (w := w) fun c hc ↦ by
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact fun h' ↦ hpD₁ h'.1
      · exact fun h' ↦ hwD₂ h'.2
      · exact fun h' ↦ hrestp c hc h'.1
    exact ⟨cs', by rw [h1]; rfl, h2⟩
  have hpc₁ : p ∉ c₁.verts := fun h' ↦ ((hc₁v p).mp h').2 rfl
  have hwc₂ : ∀ D : SCycle α, (∀ v, v ∈ D.verts ↔ v ∈ c₂.verts) → w ∉ D.verts := by
    intro D hD hwD
    rcases (hc₂v' w).mp ((hD w).mp hwD) with h' | h'
    · exact hwC' h'
    · exact hwp h'
  rcases hz with ⟨hmode, hg⟩ | ⟨m, hmode, hg, ζ, R', hR, hR', hmp, hm3, hm2⟩
  · -- `z_u = 0`: exchange `q_u` and `d_u`
    subst hmode
    have hE1 : c₁.edges + c₂.edges = C.edges + C'.edges := by
      simp only [← Multiset.singleton_add] at hc₂e' hc₁e hCe ⊢
      apply add_left_cancel (a := ({(s(y₂, y₃), g)} : SGraph α))
      calc ({(s(y₂, y₃), g)} : SGraph α) + (c₁.edges + c₂.edges)
          = c₁.edges + ({(s(y₂, y₃), g)} + c₂.edges) := by abel
        _ = _ := by rw [hc₂e', hc₁e, hCe, hg]; abel
    have hP2 : c₂.parity = 0 := by
      have := hpar C' (by simp)
      rw [this, hg] at hc₂p'
      linear_combination (norm := f2norm) hc₂p'
    obtain ⟨cs', h1, h2⟩ := finish c₁ c₂ hE1 (by rw [hc₁p]; exact hpar C (by simp)) hP2 hpc₁
      (hwc₂ c₂ fun _ ↦ Iff.rfl)
    refine ⟨cs', ?_, h2⟩
    rw [h1, hc₁s, hc₂s]
    simp only [identOut, pickL_map, hpick, hpick₂, Option.map_some]
  · -- `z_u = 1`: exchange also the two edges of the odd digon at `y₂`
    subst hmode
    have hstG2 : star G y₂ = {(s(y₂, p), a), (s(y₂, y₃), g), (s(y₂, m), ζ), (s(y₂, m), ζ + 1)} := by
      rw [hG, hR, star_cons_of_mem _ (Sym2.mem_mk_left _ _),
        star_cons_of_not_mem _ (by simp [hp2.symm, h23]), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
        star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
        star_eq_zero_of_forall hR']
      rfl
    have hy₂C : y₂ ∈ C.verts := C.verts_mem_of_mem_edges
      (show (s(y₂, p), a) ∈ C.edges by rw [hCe]; simp) (Sym2.mem_mk_left _ _)
    have hy₂C' : y₂ ∈ C'.verts := C'.verts_mem_of_mem_edges hdC' (Sym2.mem_mk_left _ _)
    -- the stars of `C` and `C'` at `y₂`
    obtain ⟨yc, zc, sc, sc', Rc, hCe2, hstC2, hRc, -⟩ := C.star_edges hy₂C
    obtain ⟨yd, zd, sd, sd', Rd, hCe2', hstC2', hRd, -⟩ := C'.star_edges hy₂C'
    have hsplit : star C.edges y₂ + star C'.edges y₂ = star G y₂ := by
      have h1 : star G y₂ = star C.edges y₂ + star C'.edges y₂ +
          star (rest.map SCycle.edges).sum y₂ := by rw [hH]; simp
      have h2 : Multiset.card (star (rest.map SCycle.edges).sum y₂) = 0 := by
        have := congrArg Multiset.card h1
        rw [hstG2, Multiset.card_add, Multiset.card_add, C.card_star_edges, ite_eq_left hy₂C,
          C'.card_star_edges, ite_eq_left hy₂C'] at this
        simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
        omega
      rw [h1, Multiset.card_eq_zero.mp h2, add_zero]
    have hqC : (s(y₂, p), a) ∈ star C.edges y₂ := by
      refine Multiset.mem_filter.mpr ⟨?_, Sym2.mem_mk_left _ _⟩
      rw [hCe]; simp
    have hdC'' : (s(y₂, y₃), g) ∈ star C'.edges y₂ :=
      Multiset.mem_filter.mpr ⟨hdC', Sym2.mem_mk_left _ _⟩
    obtain ⟨eC, heC⟩ : ∃ eC, star C.edges y₂ = {(s(y₂, p), a), eC} := by
      rw [hstC2] at hqC ⊢
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hqC
      rcases hqC with h' | h'
      · exact ⟨_, by rw [← h']⟩
      · exact ⟨_, by rw [← h', Multiset.pair_comm]⟩
    obtain ⟨eD, heD⟩ : ∃ eD, star C'.edges y₂ = {(s(y₂, y₃), g), eD} := by
      rw [hstC2'] at hdC'' ⊢
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hdC''
      rcases hdC'' with h' | h'
      · exact ⟨_, by rw [← h']⟩
      · exact ⟨_, by rw [← h', Multiset.pair_comm]⟩
    rw [heC, heD, hstG2] at hsplit
    have hpair : eC ::ₘ eD ::ₘ 0 = (s(y₂, m), ζ) ::ₘ (s(y₂, m), ζ + 1) ::ₘ 0 := by
      have h' : ({(s(y₂, p), a)} + {(s(y₂, y₃), g)} : SGraph α) + ({eC} + {eD}) =
          {(s(y₂, p), a)} + {(s(y₂, y₃), g)} + ({(s(y₂, m), ζ)} + {(s(y₂, m), ζ + 1)}) := by
        have := hsplit
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at this
        convert this using 1 <;> abel
      have h'' := add_left_cancel h'
      rw [Multiset.singleton_add, Multiset.singleton_add] at h''
      exact h''
    -- the digon edge `eC = (y₂m, ζC)` of `C` and `eD = (y₂m, ζC + 1)` of `C'`
    obtain ⟨ζC, heCe, heDe⟩ : ∃ ζC, eC = (s(y₂, m), ζC) ∧ eD = (s(y₂, m), ζC + 1) := by
      rcases pair_eq_pair hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ζ, h1, h2⟩
      · refine ⟨ζ + 1, h1, ?_⟩
        rw [h2]; congr 1; linear_combination (norm := f2norm)
    subst heCe; subst heDe
    have heCmem : (s(y₂, m), ζC) ∈ C.edges :=
      Multiset.mem_of_le (star_le _ _) (by rw [heC]; simp)
    have heDmem : (s(y₂, m), ζC + 1) ∈ C'.edges :=
      Multiset.mem_of_le (star_le _ _) (by rw [heD]; simp)
    have heRC : (s(y₂, m), ζC) ∈ RC := by
      rw [hCe] at heCmem
      simp only [Multiset.mem_cons, Prod.mk.injEq] at heCmem
      rcases heCmem with ⟨h1, -⟩ | ⟨h1, -⟩ | h'
      · rcases Sym2.eq_iff.mp h1 with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact absurd h1 hmp
        · exact absurd h1 hp2.symm
      · rcases Sym2.eq_iff.mp h1 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd h1 hp2.symm
        · exact absurd h1 h23
      · exact h'
    -- the new cycle in place of `C`
    have hdc₁ : (s(y₂, y₃), a + b) ∈ c₁.edges := by rw [hc₁e]; simp
    obtain ⟨c₁', hc₁'s, hc₁'e, hc₁'p, hc₁'v⟩ := resignC c₁ hdc₁ g
    have hec₁' : (s(y₂, m), ζC) ∈ c₁'.edges := by
      have : (s(y₂, m), ζC) ∈ (s(y₂, y₃), a + b) ::ₘ c₁'.edges := by
        rw [hc₁'e, hc₁e]; simp [heRC]
      simp only [Multiset.mem_cons, Prod.mk.injEq] at this
      rcases this with ⟨h1, -⟩ | h'
      · rcases Sym2.eq_iff.mp h1 with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact absurd h1 hm3
        · exact absurd h1 h23
      · exact h'
    have E1 : c₁'.edges = (s(y₂, y₃), g) ::ₘ RC := by
      have := hc₁'e
      rw [hc₁e, Multiset.cons_swap] at this
      exact (Multiset.cons_inj_right _).mp this
    -- the sign computed by the program is `ζC`
    have hζ : (if hasE (s(y₂, m), 0) c₁'.steps = true then (0 : F₂) else 1) = ζC := by
      by_cases hz0 : ζC = 0
      · rw [ite_eq_left ((hasE_iff _ c₁').mpr (hz0 ▸ hec₁')), hz0]
      · have hz1 : ζC = 1 := F₂_eq_add_one_of_ne _ _ hz0 |>.trans (by decide)
        rw [ite_eq_right, hz1]
        intro hm0
        have hm0' := (hasE_iff _ c₁').mp hm0
        rw [E1] at hm0'
        simp only [Multiset.mem_cons, Prod.mk.injEq] at hm0'
        rcases hm0' with ⟨h1, -⟩ | h'
        · rcases Sym2.eq_iff.mp h1 with ⟨-, h1⟩ | ⟨h1, -⟩
          · exact hm3 h1
          · exact h23 h1
        · have hmC : (s(y₂, m), (0 : F₂)) ∈ star C.edges y₂ :=
            Multiset.mem_filter.mpr ⟨by rw [hCe]; simp [h'], Sym2.mem_mk_left _ _⟩
          rw [heC] at hmC
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
            Prod.mk.injEq] at hmC
          rcases hmC with ⟨h1, -⟩ | ⟨-, h1⟩
          · exact hmp (Sym2.congr_right.mp h1)
          · exact hz0 h1.symm
    obtain ⟨c₁'', hc₁''s, hc₁''e, hc₁''p, hc₁''v⟩ := resignC c₁' hec₁' (ζC + 1)
    -- the new cycle in place of `C'`
    have hec₂ : (s(y₂, m), ζC + 1) ∈ c₂.edges := by
      have : (s(y₂, m), ζC + 1) ∈ (s(y₂, y₃), g) ::ₘ c₂.edges := by
        rw [hc₂e']; simp [heDmem]
      simp only [Multiset.mem_cons, Prod.mk.injEq] at this
      rcases this with ⟨h1, -⟩ | h'
      · rcases Sym2.eq_iff.mp h1 with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact absurd h1 hm3
        · exact absurd h1 h23
      · exact h'
    obtain ⟨c₂', hc₂'s, hc₂'e, hc₂'p, hc₂'v⟩ := resignC c₂ hec₂ ζC
    have hE2 : c₁''.edges + c₂'.edges = C.edges + C'.edges := by
      simp only [← Multiset.singleton_add] at hc₁''e hc₂'e hc₂e' E1 hCe ⊢
      apply add_left_cancel (a := (({(s(y₂, m), ζC)} : SGraph α) + {(s(y₂, m), ζC + 1)}))
      calc ({(s(y₂, m), ζC)} : SGraph α) + {(s(y₂, m), ζC + 1)} + (c₁''.edges + c₂'.edges)
          = ({(s(y₂, m), ζC)} + c₁''.edges) + ({(s(y₂, m), ζC + 1)} + c₂'.edges) := by abel
        _ = ({(s(y₂, m), ζC + 1)} + c₁'.edges) + ({(s(y₂, m), ζC)} + c₂.edges) := by
          rw [hc₁''e, hc₂'e]
        _ = {(s(y₂, m), ζC)} + {(s(y₂, m), ζC + 1)} + RC + ({(s(y₂, y₃), g)} + c₂.edges) := by
          rw [E1]; abel
        _ = _ := by rw [hc₂e', hCe]; abel
    have hP1 : c₁''.parity = 0 := by
      have hC0 := hpar C (by simp)
      rw [hc₁p] at hc₁'p
      linear_combination (norm := f2norm) hc₁''p + hc₁'p + hC0 + hg
    have hP2 : c₂'.parity = 0 := by
      have hC0 := hpar C' (by simp)
      linear_combination (norm := f2norm) hc₂'p + hc₂p' + hC0 + hg
    have hp1 : p ∉ c₁''.verts := fun h' ↦ hpc₁ ((hc₁'v p).mp ((hc₁''v p).mp h'))
    obtain ⟨cs', h1, h2⟩ := finish c₁'' c₂' hE2 hP1 hP2 hp1 (hwc₂ c₂' hc₂'v)
    refine ⟨cs', ?_, h2⟩
    rw [h1]
    simp only [identOut, pickL_map, hpick, hpick₂, Option.map_some]
    rw [← hc₁s, ← hc₁'s, hζ, hc₁''s, hc₂'s, hc₂s]

end GraphPuzzles.EvenCycles.Algo.StepRed
