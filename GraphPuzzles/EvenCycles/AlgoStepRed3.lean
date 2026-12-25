module

public import GraphPuzzles.EvenCycles.AlgoStepRed2
public import GraphPuzzles.EvenCycles.SplitId

@[expose] public section

/-!
# Step `red` of Theorem 1.3 (Lemma 4.2), III: the identification in a frame

`identAt S Q u k e` is the program of `Pres.hasECD_identify_at` (`SplitId.lean`, proof of
Lemma 4.2): `(u, k)` and `e` are dangling darts at distinct vertices of a subcubic frame `S`
(the private vertices `p_u`, `p_v` of the deleted edge), and the decomposition of `H_S` is
transported to the graph in which `p_v` is renamed `p_u`. The three cases of the existential
proof: `z_u = 0` (exchange of `q_u` and `d_u`), `z_u = 1` with the dart `(u, k + 1)` marked
(the odd digon at `y₂`), `z_u = 1` with only `(u, k + 2)` marked (the odd digon at `y₃`;
`HasECD.identify_sym`). The middle vertex of the first digon of the mark at `c` is
`mOf S Q c` (`μ c` for a mark of parity `0`, `ν (mate c)` for a mark of parity `1`).

`identAt_spec` is `hasECD_identify_at` with the decomposition given by `identAt`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepRed

open GraphPuzzles GraphPuzzles.EvenCycles Pres Frame

open scoped BigOperators

set_option linter.unusedSectionVars false

/-- `identOut_spec` with the odd digon at `y₃` (`HasECD.identify_sym`). -/
theorem identOut_spec_sym {α : Type*} [DecidableEq α] {R : SGraph α} {p w y₂ y₃ : α}
    {a b g : F₂} {cs : List (SCycle α)}
    (h : IsECD ((s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R) cs)
    (hpR : ¬ VMem p R) (hw : Multiset.card (star R w) = 2) (hwp : w ≠ p) (hw2 : w ≠ y₂)
    (hw3 : w ≠ y₃) (hp2 : p ≠ y₂) (hp3 : p ≠ y₃) (h23 : y₂ ≠ y₃) (hg : g = a + b + 1)
    {m : α} {ζ : F₂} {R' : SGraph α} (hR : R = (s(y₃, m), ζ) ::ₘ (s(y₃, m), ζ + 1) ::ₘ R')
    (hR' : ∀ e ∈ R', y₃ ∉ e.1) (hmp : m ≠ p) (hm2 : m ≠ y₂) (hm3 : m ≠ y₃) :
    ∃ cs' : List (SCycle α),
      cs'.map SCycle.steps = identOut p w y₃ y₂ b a g (some m) (cs.map SCycle.steps) ∧
      IsECD (((s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R).map
        (emap fun x ↦ if x = w then p else x)) cs' := by
  have hE : (s(y₂, p), a) ::ₘ (s(p, y₃), b) ::ₘ (s(y₂, y₃), g) ::ₘ R =
      (s(y₃, p), b) ::ₘ (s(p, y₂), a) ::ₘ (s(y₃, y₂), g) ::ₘ R := by
    rw [Multiset.cons_swap, Sym2.eq_swap (a := p) (b := y₃), Sym2.eq_swap (a := y₂) (b := p),
      Sym2.eq_swap (a := y₂) (b := y₃)]
  rw [hE] at h ⊢
  exact identOut_spec h hpR hw hwp hw3 hw2 hp3 hp2 (Ne.symm h23)
    (Or.inr ⟨m, rfl, by rw [hg]; ring, ζ, R', hR, hR', hmp, hm2, hm3⟩)

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {S : Frame V} {Q : Pres V N}

/-- The middle vertex of the first odd digon of the mark at the dart `c`. -/
def mOf (S : Frame V) (Q : Pres V N) (c : Dart V) : N :=
  if Q.kp c = 0 then Q.μ c else Q.ν (S.mate c)

/-- **The identification of Lemma 4.2 at the dangling darts `(u, k)` and `e`**, on step lists. -/
def identAt (S : Frame V) (Q : Pres V N) (u : V) (k : Fin 3) (e : Dart V)
    (o : List (List (N × F₂))) : List (List (N × F₂)) :=
  if z Q u = 0 then
    identOut (Q.ν (u, k)) (Q.ν e) (Q.ν (u, k + 1)) (Q.ν (u, k + 2)) (Q.τ u (k + 2))
      (Q.τ u (k + 1)) (Q.τ u k) none o
  else if S.mkd (u, k + 1) = true then
    identOut (Q.ν (u, k)) (Q.ν e) (Q.ν (u, k + 1)) (Q.ν (u, k + 2)) (Q.τ u (k + 2))
      (Q.τ u (k + 1)) (Q.τ u k) (some (mOf S Q (u, k + 1))) o
  else
    identOut (Q.ν (u, k)) (Q.ν e) (Q.ν (u, k + 2)) (Q.ν (u, k + 1)) (Q.τ u (k + 1))
      (Q.τ u (k + 2)) (Q.τ u k) (some (mOf S Q (u, k + 2))) o

/-- The first digon of a mark, with its middle vertex `mOf`. -/
theorem edgeChain_firstC (hQ : WF S Q) {c : Dart V} (hc : c.1 ∈ S.vs) (hm : S.mkd c = true) :
    ∃ (ζ : F₂) (L' : List (F₂ × F₂ × N)), edgeChain S Q c = (ζ, ζ + 1, mOf S Q c) :: L' ∧
      ((Q.kp c = 0 ∧ mOf S Q c = Q.μ c) ∨ mOf S Q c = Q.ν (S.mate c)) := by
  by_cases hk : Q.kp c = 0
  · refine ⟨0, [(0, 1, Q.ν (S.mate c))], ?_, Or.inl ⟨hk, by simp [mOf, hk]⟩⟩
    simp [edgeChain, hm, hk, mOf]
  · have hk1 : Q.kp c = 1 := F₂_eq_add_one_of_ne _ _ hk |>.trans (by decide)
    have he := hQ.ε_mate c hc hm hk1
    refine ⟨Q.ε c, [], ?_, Or.inr (by simp [mOf, hk])⟩
    simp only [edgeChain, hm, hk, ite_true, ite_false, mOf]
    congr 3
    linear_combination (norm := f2norm) he

/-- **`hasECD_identify_at` with the decomposition computed by `identAt`.** -/
theorem identAt_spec (hQ : WF S Q) {u : V} {k : Fin 3} (hu : u ∈ S.vs)
    (hdang : S.mate (u, k) = (u, k)) {e : Dart V} (he : e.1 ∈ S.vs) (he' : S.mate e = e)
    (heu : e.1 ≠ u)
    (hz : z Q u = 0 ∨ S.mkd (u, k + 1) = true ∨ S.mkd (u, k + 2) = true)
    {cs : List (SCycle N)} (h : IsECD (HH S Q) cs) :
    ∃ cs' : List (SCycle N), cs'.map SCycle.steps = identAt S Q u k e (cs.map SCycle.steps) ∧
      IsECD ((HH S Q).map (emap fun y ↦ if y = Q.ν e then Q.ν (u, k) else y)) cs' := by
  unfold identAt
  have hk := fin3_ne k
  have hnd1 : S.mate (u, k + 1) ≠ (u, k + 1) := fun h' ↦ hk.1 (S.one_dangling u hu _ _ h' hdang)
  have hnd2 : S.mate (u, k + 2) ≠ (u, k + 2) := fun h' ↦ hk.2.1 (S.one_dangling u hu _ _ h' hdang)
  have hmk0 : S.mkd (u, k) = false := by
    by_contra hc; exact S.mkd_dangling _ (by simpa using hc) hdang
  have hmke : S.mkd e = false := by
    by_contra hc; exact S.mkd_dangling _ (by simpa using hc) he'
  have hm1 : (S.mate (u, k + 1)).1 ≠ u := S.loopless _ hu hnd1
  have hm2 : (S.mate (u, k + 2)).1 ≠ u := S.loopless _ hu hnd2
  set p := Q.ν (u, k)
  set y₂ := Q.ν (u, k + 1)
  set y₃ := Q.ν (u, k + 2)
  set w := Q.ν e
  have hek : e ≠ (u, k) := fun h' ↦ heu (by rw [h'])
  have hek1 : (u, k + 1) ≠ e := fun h' ↦ heu (by rw [← h'])
  have hek2 : (u, k + 2) ≠ e := fun h' ↦ heu (by rw [← h'])
  have hwp : w ≠ p := fun h'' ↦ (dang_ne hQ he he' hu (Ne.symm hek)) h''
  have hw2 : w ≠ y₂ := dang_ne hQ he he' hu hek1
  have hw3 : w ≠ y₃ := dang_ne hQ he he' hu hek2
  have hp2 : p ≠ y₂ := dang_ne hQ hu hdang hu (fun h' ↦ hk.1 (Prod.mk.inj h').2)
  have hp3 : p ≠ y₃ := dang_ne hQ hu hdang hu (fun h' ↦ hk.2.1 (Prod.mk.inj h').2)
  have h23 : y₂ ≠ y₃ := by
    intro h'
    rcases ν_eq_imp hQ hu hu h' with h'' | h''
    · exact hk.2.2 (Prod.mk.inj h'').2
    · exact hm1 (by rw [← h''])
  -- the shape of `H_S` at `u`
  set R : SGraph N := hm S Q (u, k + 1) + hm S Q (u, k + 2) + ∑ x ∈ S.vs.erase u, block S Q x
    with hRdef
  have hHH : HH S Q = (s(y₂, p), Q.τ u (k + 2)) ::ₘ (s(p, y₃), Q.τ u (k + 1)) ::ₘ
      (s(y₂, y₃), Q.τ u k) ::ₘ R := by
    rw [HH, ← Finset.add_sum_erase _ _ hu, block_rot S Q u k, tri_rot, hm_of_not_mk Q hmk0,
      hRdef, Sym2.eq_swap (a := p) (b := y₂)]
    simp only [Multiset.cons_add, Multiset.zero_add, add_zero]
    rw [Multiset.cons_swap (s(y₂, y₃), Q.τ u k), Multiset.cons_swap (s(y₂, y₃), Q.τ u k),
      Multiset.cons_swap (s(p, y₃), Q.τ u (k + 1))]
  rw [hHH] at h ⊢
  -- `p_u` occurs only in `T_u`
  have hpR : ¬ VMem p R := by
    intro hv
    simp only [hRdef, vmem_add] at hv
    rcases hv with (hv | hv) | hv
    · rcases owns_ν hQ hu hu (owns_of_vmem_hm hv) with h' | h'
      · exact hk.1 (Prod.mk.inj h').2
      · rw [hdang] at h'; exact hk.1 (Prod.mk.inj h').2
    · rcases owns_ν hQ hu hu (owns_of_vmem_hm hv) with h' | h'
      · exact hk.2.1 (Prod.mk.inj h').2
      · rw [hdang] at h'; exact hk.2.1 (Prod.mk.inj h').2
    · obtain ⟨x, hx, i, hown⟩ := owners_of_vmem_sum hv
      have hxu := Finset.ne_of_mem_erase hx
      rcases owns_ν hQ hu (Finset.mem_of_mem_erase hx) hown with h' | h'
      · exact hxu (Prod.mk.inj h').1
      · rw [hdang] at h'; exact hxu (Prod.mk.inj h').1
  -- `p_v` has degree two
  have hwR : Multiset.card (star R w) = 2 := by
    have hev : e.1 ∈ S.vs.erase u := Finset.mem_erase.mpr ⟨heu, he⟩
    have hnot : ∀ x : Dart V, x.1 ∈ S.vs → x ≠ e → ¬ VMem w (hm S Q x) := fun x hx hxe ↦
      dang_not_vmem_hm hQ he he' hx hxe
    have hsplit : ∑ x ∈ S.vs.erase u, block S Q x =
        tri Q e.1 + (hm S Q (e.1, e.2 + 1) + hm S Q (e.1, e.2 + 2) +
          ∑ x ∈ (S.vs.erase u).erase e.1, block S Q x) := by
      rw [← Finset.add_sum_erase _ _ hev, block_rot S Q e.1 e.2,
        show ((e.1, e.2) : Dart V) = e from rfl, hm_of_not_mk Q hmke]
      abel
    have hrest : ¬ VMem w (hm S Q (u, k + 1) + hm S Q (u, k + 2) + (hm S Q (e.1, e.2 + 1) +
        hm S Q (e.1, e.2 + 2) + ∑ x ∈ (S.vs.erase u).erase e.1, block S Q x)) := by
      simp only [vmem_add, not_or]
      refine ⟨⟨hnot _ hu hek1, hnot _ hu hek2⟩, ⟨hnot _ he ?_, hnot _ he ?_⟩, ?_⟩
      · intro h'; exact (fin3_ne e.2).1 (Prod.mk.inj h').2
      · intro h'; exact (fin3_ne e.2).2.1 (Prod.mk.inj h').2
      · intro hv
        obtain ⟨x, hx, i, hown⟩ := owners_of_vmem_sum hv
        have hxe : x ≠ e.1 := Finset.ne_of_mem_erase hx
        have hxv := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
        rcases owns_ν hQ he hxv hown with h' | h'
        · exact hxe (congrArg Prod.fst h')
        · rw [he'] at h'; exact hxe (congrArg Prod.fst h')
    have hR' : R = tri Q e.1 + (hm S Q (u, k + 1) + hm S Q (u, k + 2) + (hm S Q (e.1, e.2 + 1) +
        hm S Q (e.1, e.2 + 2) + ∑ x ∈ (S.vs.erase u).erase e.1, block S Q x)) := by
      rw [hRdef, hsplit]; abel
    rw [hR', star_add, star_eq_zero_of_forall (fun f hf hwf ↦ hrest ⟨f, hf, hwf⟩), add_zero,
      tri_rot Q e.1 e.2]
    have hw1 : w ≠ Q.ν (e.1, e.2 + 1) := dang_ne hQ he he' he
      (fun h' ↦ (fin3_ne e.2).1 (Prod.mk.inj h').2)
    have hw2' : w ≠ Q.ν (e.1, e.2 + 2) := dang_ne hQ he he' he
      (fun h' ↦ (fin3_ne e.2).2.1 (Prod.mk.inj h').2)
    rw [star_cons_of_not_mem _ (by simp [hw1, hw2']), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_cons_of_mem _ (Sym2.mem_mk_left _ _)]
    simp
  -- the parity condition
  have hzu : z Q u = Q.τ u k + Q.τ u (k + 1) + Q.τ u (k + 2) := z_rot Q u k
  by_cases hz0 : z Q u = 0
  · rw [ite_eq_left hz0]
    refine identOut_spec h hpR hwR hwp hw2 hw3 hp2 hp3 h23 (Or.inl ⟨rfl, ?_⟩)
    rw [hz0] at hzu
    linear_combination (norm := f2norm) hzu
  rw [ite_eq_right hz0]
  have hz1 : Q.τ u k = Q.τ u (k + 2) + Q.τ u (k + 1) + 1 := by
    have : z Q u = 1 := F₂_eq_add_one_of_ne _ _ hz0 |>.trans (by decide)
    rw [this] at hzu
    linear_combination (norm := f2norm) hzu
  have hzm : S.mkd (u, k + 1) = true ∨ S.mkd (u, k + 2) = true := hz.resolve_left hz0
  -- the odd digon at the marked dart `c = (u, i)`; `(u, i')` is the third dart
  have digon_at : ∀ i i' : Fin 3, i ≠ k → i' ≠ k → i ≠ i' →
      S.mkd (u, i) = true → ∃ m : N, m = mOf S Q (u, i) ∧ ∃ (ζ : F₂) (R' : SGraph N),
        hm S Q (u, i) + hm S Q (u, i') + ∑ x ∈ S.vs.erase u, block S Q x =
          (s(Q.ν (u, i), m), ζ) ::ₘ (s(Q.ν (u, i), m), ζ + 1) ::ₘ R' ∧
        (∀ f ∈ R', Q.ν (u, i) ∉ f.1) ∧ m ≠ p ∧ m ≠ Q.ν (u, i') ∧ m ≠ Q.ν (u, i) := by
    intro i i' hik hi'k hii' hmk
    set c : Dart V := (u, i)
    have hcv : c.1 ∈ S.vs := hu
    have hnc : S.mate c ≠ c := S.mkd_dangling c hmk
    have hcu : (S.mate c).1 ≠ u := S.loopless c hu hnc
    have hx' : (S.mate c).1 ∈ S.vs.erase u := Finset.mem_erase.mpr ⟨hcu, S.mate_vs c hu⟩
    obtain ⟨ζ, L', hL, hmcase⟩ := edgeChain_firstC hQ hcv hmk
    obtain ⟨m, hm_def⟩ : ∃ m, mOf S Q c = m := ⟨_, rfl⟩
    rw [hm_def] at hL hmcase
    have hchain := chainFrom_edgeChain hQ hcv hnc
    rw [hL, chainFrom_cons] at hchain
    have hnodes := nodes_nodup hQ hcv hnc
    simp only [nodes, hL, chainTail_cons, List.nodup_cons, List.mem_cons, not_or] at hnodes
    obtain ⟨⟨hcm, hcL'⟩, -, -⟩ := hnodes
    set x' := (S.mate c).1
    set j' := (S.mate c).2
    have hsum : ∑ x ∈ S.vs.erase u, block S Q x = hm S Q (S.mate c) +
        (tri Q x' + hm S Q (x', j' + 1) + hm S Q (x', j' + 2) +
          ∑ x ∈ (S.vs.erase u).erase x', block S Q x) := by
      rw [← Finset.add_sum_erase _ _ hx', block_rot S Q x' j',
        show ((x', j') : Dart V) = S.mate c from rfl]
      abel
    set R' : SGraph N := chainFrom m L' + hm S Q (u, i') + (tri Q x' + hm S Q (x', j' + 1) +
      hm S Q (x', j' + 2) + ∑ x ∈ (S.vs.erase u).erase x', block S Q x) with hR'def
    refine ⟨m, hm_def.symm, ζ, R', ?_, ?_, ?_, ?_, fun h' ↦ hcm h'.symm⟩
    · rw [hsum, hR'def]
      have : hm S Q (u, i) + hm S Q (S.mate c) = digon (Q.ν c) m ζ (ζ + 1) + chainFrom m L' :=
        hchain.symm
      calc hm S Q (u, i) + hm S Q (u, i') + (hm S Q (S.mate c) + (tri Q x' +
            hm S Q (x', j' + 1) + hm S Q (x', j' + 2) +
            ∑ x ∈ (S.vs.erase u).erase x', block S Q x))
          = (hm S Q (u, i) + hm S Q (S.mate c)) + hm S Q (u, i') + (tri Q x' +
            hm S Q (x', j' + 1) + hm S Q (x', j' + 2) +
            ∑ x ∈ (S.vs.erase u).erase x', block S Q x) := by abel
        _ = _ := by rw [this]; simp [digon, add_assoc]
    · -- `y = ν c` does not occur in `R'`
      intro f hf hcf
      have hv : VMem (Q.ν c) R' := ⟨f, hf, hcf⟩
      have hown_c : ∀ x : Dart V, x.1 ∈ S.vs → Owns S Q x (Q.ν c) → x = c ∨ x = S.mate c :=
        fun x hx hown ↦ owns_ν hQ hcv hx hown
      simp only [hR'def, vmem_add] at hv
      rcases hv with ((hv | hv) | (((hv | hv) | hv) | hv))
      · rcases vmem_chainFrom hv with h' | h'
        · exact hcm h'
        · exact hcL' h'
      · rcases hown_c _ hu (owns_of_vmem_hm hv) with h' | h'
        · exact hii' (Prod.mk.inj h').2.symm
        · exact (S.loopless c hu hnc) (by rw [← h'])
      · obtain ⟨i₀, hi₀⟩ := vmem_tri hv
        by_cases hx0 : (x', i₀) = S.mate c
        · rw [hx0] at hi₀
          rcases ν_eq_imp hQ hcv (S.mate_vs c hu) hi₀ with h' | h'
          · exact hnc h'
          · -- the edge of `c` is marked, so its two names differ
            have := (hQ.ν_eq c (S.mate c) hcv (S.mate_vs c hu)).mp hi₀
            rcases this with h'' | ⟨-, -, h''⟩
            · exact hnc h''.symm
            · rw [hmk] at h''; exact absurd h'' (by decide)
        · rcases hown_c (x', i₀) (S.mate_vs c hu) (Or.inl hi₀) with h' | h'
          · exact hcu (congrArg Prod.fst h')
          · exact hx0 h'
      · rcases hown_c (x', j' + 1) (S.mate_vs c hu) (owns_of_vmem_hm hv) with h' | h'
        · exact hcu (congrArg Prod.fst h')
        · exact (fin3_ne j').1 (Prod.mk.inj h').2
      · rcases hown_c (x', j' + 2) (S.mate_vs c hu) (owns_of_vmem_hm hv) with h' | h'
        · exact hcu (congrArg Prod.fst h')
        · exact (fin3_ne j').2.1 (Prod.mk.inj h').2
      · obtain ⟨x, hx, i₀, hown⟩ := owners_of_vmem_sum hv
        have hxx' : x ≠ x' := Finset.ne_of_mem_erase hx
        have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        rcases hown_c (x, i₀) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) hown with
          h' | h'
        · exact hxu (Prod.mk.inj h').1
        · exact hxx' (congrArg Prod.fst h')
    · rcases hmcase with ⟨hk0, rfl⟩ | rfl
      · exact hQ.μ_ne_ν c (u, k) hcv hu hmk hk0
      · intro h'
        rcases ν_eq_imp hQ (S.mate_vs c hu) hu h' with h'' | h''
        · exact hcu (congrArg Prod.fst h''.symm)
        · rw [S.mate_mate] at h''; exact hik (Prod.mk.inj h'').2.symm
    · rcases hmcase with ⟨hk0, rfl⟩ | rfl
      · exact hQ.μ_ne_ν c (u, i') hcv hu hmk hk0
      · intro h'
        rcases ν_eq_imp hQ (S.mate_vs c hu) hu h' with h'' | h''
        · exact hcu (congrArg Prod.fst h''.symm)
        · rw [S.mate_mate] at h''
          exact hii' (Prod.mk.inj h'').2.symm
  by_cases hmk1 : S.mkd (u, k + 1) = true
  · rw [ite_eq_left hmk1]
    obtain ⟨m, hmdef, ζ, R', hR, hR', hmp, hm3, hm2'⟩ :=
      digon_at (k + 1) (k + 2) hk.1 hk.2.1 hk.2.2.symm hmk1
    rw [← hmdef]
    exact identOut_spec h hpR hwR hwp hw2 hw3 hp2 hp3 h23
      (Or.inr ⟨m, rfl, hz1, ζ, R', by rw [hRdef]; exact hR, hR', hmp, hm3, hm2'⟩)
  · rw [ite_eq_right hmk1]
    have hmk : S.mkd (u, k + 2) = true := hzm.resolve_left hmk1
    obtain ⟨m, hmdef, ζ, R', hR, hR', hmp, hm2', hm3⟩ :=
      digon_at (k + 2) (k + 1) hk.2.1 hk.1 hk.2.2 hmk
    rw [← hmdef]
    refine identOut_spec_sym (ζ := ζ) h hpR hwR hwp hw2 hw3 hp2 hp3 h23 hz1 ?_ hR' hmp hm2' hm3
    rw [hRdef, add_comm (hm S Q (u, k + 1))]
    exact hR

end GraphPuzzles.EvenCycles.Algo.StepRed
