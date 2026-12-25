module

public import GraphPuzzles.EvenCycles.Local

@[expose] public section

/-!
# Identifying two private vertices (proof of Lemma 4.2)

In the proof of Lemma 4.2 the vertex `x_e` of `H` is split into `p_u` and `p_v`, Lemma 2.4
decomposes the resulting graph, and the two vertices are identified again. Here `p = p_u`
lies on the triangle `T_u = y₂ p y₃` (edges `y₂p`, `py₃` of the path `q_u` and the edge
`d_u = y₂y₃`), and `w = p_v` has degree `2`. If a cycle contains both, the decomposition is
modified as in the paper:

* `z_u = 0` (`g = a + b`): exchange `q_u` and `d_u` between the two cycles through them
  (LWCY21, proof of Lemma 4.2, Case 1);
* `z_u = 1` (`g = a + b + 1`) and `y₂` lies on an odd digon `y₂ m` of a mark: exchange in
  addition the two edges of that digon.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

/-- Change the sign of one edge of a cycle. -/
theorem SCycle.resign (c : SCycle α) {a b : α} {t : F₂} (hx : (s(a, b), t) ∈ c.edges)
    (t' : F₂) : ∃ c' : SCycle α, (s(a, b), t) ::ₘ c'.edges = (s(a, b), t') ::ₘ c.edges ∧
      c'.parity + t = t' + c.parity ∧ ∀ v, v ∈ c'.verts ↔ v ∈ c.verts := by
  obtain ⟨c', h1, h2, h3⟩ := c.replaceEdge hx [(a, t')] (by simp) rfl (by simp) (by simp)
  refine ⟨c', ?_, ?_, fun v ↦ by simpa using h3 v⟩
  · rw [h1]; rfl
  · rw [h2]; simp

/-- Identification of two vertices that lie on no common cycle. -/
theorem IsECD.identify_of_sep {H : SGraph α} {cs : List (SCycle α)} (h : IsECD H cs)
    {p w : α} (hsep : ∀ c ∈ cs, ¬ (p ∈ c.verts ∧ w ∈ c.verts)) :
    HasECD (H.map (emap fun x ↦ if x = w then p else x)) := by
  refine h.map _ fun c hc x hx y hy hxy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx hy
  by_cases hxw : x = w <;> by_cases hyw : y = w
  · rw [hxw, hyw]
  · simp only [hxw, hyw, ite_true, ite_false] at hxy
    subst hxw; subst hxy
    exact absurd ⟨hy, hx⟩ (hsep c hc)
  · simp only [hxw, hyw, ite_true, ite_false] at hxy
    subst hyw; subst hxy
    exact absurd ⟨hx, hy⟩ (hsep c hc)
  · simpa [hxw, hyw] using hxy

theorem IsDecomp.eq_add_of_perm {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs)
    {C : SCycle α} {rest : List (SCycle α)} (hperm : cs.Perm (C :: rest)) :
    H = C.edges + (rest.map SCycle.edges).sum := by
  unfold IsDecomp at h
  rw [← h, (hperm.map SCycle.edges).sum_eq]
  simp

/-- A vertex of degree at most two lying on `C` lies on no other cycle. -/
theorem IsDecomp.not_mem_rest {H : SGraph α} {cs : List (SCycle α)} (h : IsDecomp H cs)
    {C : SCycle α} {rest : List (SCycle α)} (hperm : cs.Perm (C :: rest)) {x : α}
    (hx : Multiset.card (EvenCycles.star H x) ≤ 2) (hxC : x ∈ C.verts) :
    ∀ c ∈ rest, x ∉ c.verts := by
  intro c hc hxc
  have hH := h.eq_add_of_perm hperm
  have hrest : IsDecomp (rest.map SCycle.edges).sum rest := rfl
  have h1 := congrArg (fun K ↦ Multiset.card (EvenCycles.star K x)) hH
  simp only [star_add, Multiset.card_add, C.card_star_edges, ite_eq_left hxC] at h1
  have h2 := Multiset.card_le_card (hrest.star_le hc x)
  rw [c.card_star_edges, ite_eq_left hxc] at h2
  omega

/-- Removing the vertex `p` of a cycle through the path `y₂ p y₃`. -/
theorem SCycle.remove_path (C : SCycle α) {p y₂ y₃ : α} {a b : F₂} (hpC : p ∈ C.verts)
    (hst : star C.edges p = {(s(y₂, p), a), (s(p, y₃), b)}) (h3 : 3 ≤ C.verts.length)
    (hp2 : p ≠ y₂) (hp3 : p ≠ y₃) :
    ∃ (c₁ : SCycle α) (RC : SGraph α), C.edges = (s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ RC ∧
      c₁.edges = (s(y₂, y₃), a + b) ::ₘ RC ∧ c₁.parity = C.parity ∧
      (∀ v, v ∈ c₁.verts ↔ v ∈ C.verts ∧ v ≠ p) ∧ (∀ e ∈ RC, p ∉ e.1) := by
  obtain ⟨y, z, s, s', R, c', hC, hc', hpar, hv, hR, -⟩ := C.removeVertex hpC h3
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
    exact ⟨c', R, hC, hc', hpar, hv, hR⟩
  · obtain ⟨k1, rfl⟩ := Prod.mk.inj h1
    obtain ⟨k2, rfl⟩ := Prod.mk.inj h2
    have hz : y₂ = z := by
      have := k1 ▸ Sym2.mem_mk_left y₂ p
      rw [Sym2.eq_swap] at this
      exact mem_ne this (Ne.symm hp2)
    have hy : y₃ = y := mem_ne (k2 ▸ Sym2.mem_mk_right p y₃) (Ne.symm hp3)
    subst hy; subst hz
    refine ⟨c', R, ?_, ?_, hpar, hv, hR⟩
    · rw [hC, Multiset.cons_swap, Sym2.eq_swap (a := y₃), Sym2.eq_swap (a := p) (b := y₂)]
    · rw [hc', Sym2.eq_swap, add_comm]

/-- **Identification of `p_u` and `p_v`** (proof of Lemma 4.2). -/
theorem HasECD.identify {R : SGraph α} {p w y₂ y₃ : α} {a b g : F₂}
    (h : HasECD ((s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R))
    (hpR : ¬ VMem p R) (hw : Multiset.card (star R w) = 2) (hwp : w ≠ p) (hw2 : w ≠ y₂)
    (hw3 : w ≠ y₃) (hp2 : p ≠ y₂) (hp3 : p ≠ y₃) (h23 : y₂ ≠ y₃)
    (hz : g = a + b ∨ (g = a + b + 1 ∧ ∃ (m : α) (ζ : F₂) (R' : SGraph α),
      R = (s(y₂, m), ζ) ::ₘ (s(y₂, m), ζ + 1) ::ₘ R' ∧ (∀ e ∈ R', y₂ ∉ e.1) ∧ m ≠ p ∧
        m ≠ y₃ ∧ m ≠ y₂)) :
    HasECD (((s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R).map
      (emap fun x ↦ if x = w then p else x)) := by
  set G := (s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R with hG
  obtain ⟨cs, hcs⟩ := h
  by_cases hsep : ∀ c ∈ cs, ¬ (p ∈ c.verts ∧ w ∈ c.verts)
  · exact hcs.identify_of_sep hsep
  push Not at hsep
  obtain ⟨C, hC, hpC, hwC⟩ := hsep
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
  obtain ⟨c₁, RC, hCe, hc₁e, hc₁p, hc₁v, hRC⟩ := C.remove_path hpC hstC hlen hp2 hp3
  -- `d_u` lies on another cycle `C'`
  obtain ⟨C', hC', hdC'⟩ := hcs.1.exists_mem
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
  have hCC' : C' ≠ C := by rintro rfl; exact hdC hdC'
  obtain ⟨rest₀, hperm₀, -⟩ := hcs.1.pick hC
  have hC'rest : C' ∈ rest₀ := by
    have := hperm₀.subset hC'
    rcases List.mem_cons.mp this with h | h
    · exact absurd h hCC'
    · exact h
  obtain ⟨rest, hperm, hH⟩ := hcs.1.pick₂ hperm₀ hC'rest
  -- `p` and `w` lie on `C` only
  have hp_only := hcs.1.not_mem_rest hperm (by rw [hstp]; simp) hpC
  have hw_only := hcs.1.not_mem_rest hperm (by rw [hstw, hw]) hwC
  have hpC' : p ∉ C'.verts := hp_only C' (by simp)
  have hwC' : w ∉ C'.verts := hw_only C' (by simp)
  have hrestp : ∀ c ∈ rest, p ∉ c.verts := fun c hc ↦ hp_only c (by simp [hc])
  have hpar : ∀ c ∈ C :: C' :: rest, c.parity = 0 := fun c hc ↦ hcs.2 c (hperm.symm.subset hc)
  -- the path `q_u` replacing `d_u` in `C'`
  obtain ⟨c₂, hc₂e, hc₂p, hc₂v⟩ := C'.replaceEdge hdC' [(y₂, a), (p, b)] (by simp) rfl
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
      HasECD (G.map (emap fun x ↦ if x = w then p else x)) := by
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
    refine hdec.identify_of_sep fun c hc ↦ ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact fun h' ↦ hpD₁ h'.1
    · exact fun h' ↦ hwD₂ h'.2
    · exact fun h' ↦ hrestp c hc h'.1
  have hpc₁ : p ∉ c₁.verts := fun h' ↦ ((hc₁v p).mp h').2 rfl
  have hwc₂ : ∀ D : SCycle α, (∀ v, v ∈ D.verts ↔ v ∈ c₂.verts) → w ∉ D.verts := by
    intro D hD hwD
    rcases (hc₂v' w).mp ((hD w).mp hwD) with h' | h'
    · exact hwC' h'
    · exact hwp h'
  rcases hz with hg | ⟨hg, m, ζ, R', hR, hR', hmp, hm3, hm2⟩
  · -- `z_u = 0`: exchange `q_u` and `d_u`
    refine finish c₁ c₂ ?_ (by rw [hc₁p]; exact hpar C (by simp)) ?_ hpc₁ (hwc₂ c₂ fun _ ↦ Iff.rfl)
    · simp only [← Multiset.singleton_add] at hc₂e' hc₁e hCe ⊢
      apply add_left_cancel (a := ({(s(y₂, y₃), g)} : SGraph α))
      calc ({(s(y₂, y₃), g)} : SGraph α) + (c₁.edges + c₂.edges)
          = c₁.edges + ({(s(y₂, y₃), g)} + c₂.edges) := by abel
        _ = _ := by rw [hc₂e', hc₁e, hCe, hg]; abel
    · have := hpar C' (by simp)
      rw [this, hg] at hc₂p'
      linear_combination (norm := f2norm) hc₂p'
  · -- `z_u = 1`: exchange also the two edges of the odd digon at `y₂`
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
    obtain ⟨c₁', hc₁'e, hc₁'p, hc₁'v⟩ := c₁.resign hdc₁ g
    have hec₁' : (s(y₂, m), ζC) ∈ c₁'.edges := by
      have : (s(y₂, m), ζC) ∈ (s(y₂, y₃), a + b) ::ₘ c₁'.edges := by
        rw [hc₁'e, hc₁e]; simp [heRC]
      simp only [Multiset.mem_cons, Prod.mk.injEq] at this
      rcases this with ⟨h1, -⟩ | h'
      · rcases Sym2.eq_iff.mp h1 with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact absurd h1 hm3
        · exact absurd h1 h23
      · exact h'
    obtain ⟨c₁'', hc₁''e, hc₁''p, hc₁''v⟩ := c₁'.resign hec₁' (ζC + 1)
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
    obtain ⟨c₂', hc₂'e, hc₂'p, hc₂'v⟩ := c₂.resign hec₂ ζC
    have E1 : c₁'.edges = (s(y₂, y₃), g) ::ₘ RC := by
      have := hc₁'e
      rw [hc₁e, Multiset.cons_swap] at this
      exact (Multiset.cons_inj_right _).mp this
    refine finish c₁'' c₂' ?_ ?_ ?_ ?_ (hwc₂ c₂' hc₂'v)
    · -- edges
      simp only [← Multiset.singleton_add] at hc₁''e hc₂'e hc₂e' E1 hCe ⊢
      apply add_left_cancel (a := (({(s(y₂, m), ζC)} : SGraph α) + {(s(y₂, m), ζC + 1)}))
      calc ({(s(y₂, m), ζC)} : SGraph α) + {(s(y₂, m), ζC + 1)} + (c₁''.edges + c₂'.edges)
          = ({(s(y₂, m), ζC)} + c₁''.edges) + ({(s(y₂, m), ζC + 1)} + c₂'.edges) := by abel
        _ = ({(s(y₂, m), ζC + 1)} + c₁'.edges) + ({(s(y₂, m), ζC)} + c₂.edges) := by
          rw [hc₁''e, hc₂'e]
        _ = {(s(y₂, m), ζC)} + {(s(y₂, m), ζC + 1)} + RC + ({(s(y₂, y₃), g)} + c₂.edges) := by
          rw [E1]; abel
        _ = _ := by rw [hc₂e', hCe]; abel
    · have hC0 := hpar C (by simp)
      rw [hc₁p] at hc₁'p
      linear_combination (norm := f2norm) hc₁''p + hc₁'p + hC0 + hg
    · have hC0 := hpar C' (by simp)
      linear_combination (norm := f2norm) hc₂'p + hc₂p' + hC0 + hg
    · intro h'
      exact hpc₁ ((hc₁'v p).mp ((hc₁''v p).mp h'))

end GraphPuzzles.EvenCycles
