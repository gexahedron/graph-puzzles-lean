module

public import GraphPuzzles.Planarity.Arrange
public import GraphPuzzles.Planarity.Split

@[expose] public section

/-!
# The induction step of Thomassen's proof

Let `G` be simple and 3-connected, `e = xy` an edge with `G / e` 3-connected and planar.  Delete
the merged vertex `v` from a planar map of `G / e`: the face around it is a cycle `C` through all
neighbours of `v` (`exists_linkData`).  Comparing the neighbours of `x` and of `y` on `C`
(`position_trichotomy`) gives a `K₃,₃` minor, a `K₅` minor, or a planar map of `G` (after
flipping at most two pairs of parallel edges at `v`, split `v` back into `x` and `y`)
(Diestel, *Graph Theory*, Lemma 4.4.3; Thomassen 1981).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {e : E} {he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0)}

/-! ### The merged vertex -/

theorem mergeVertex_eq_merged (g : V) :
    mergeVertex he g = ⟨G.endAt e 0, he⟩ ↔ g = G.endAt e 0 ∨ g = G.endAt e (Fin.rev 0) := by
  unfold mergeVertex
  by_cases hg : g = G.endAt e (Fin.rev 0)
  · simp [hg]
  · rw [dite_eq_right hg]
    simp only [Subtype.ext_iff]
    exact ⟨Or.inl, fun h ↦ h.resolve_right hg⟩

theorem val_mergeVertex {g : V} (hg : mergeVertex he g ≠ ⟨G.endAt e 0, he⟩) :
    (mergeVertex he g).1 = g := by
  unfold mergeVertex at hg ⊢
  by_cases h : g = G.endAt e (Fin.rev 0)
  · rw [dite_eq_left h] at hg; exact absurd rfl hg
  · rw [dite_eq_right h]

theorem vertex_lift_of_ne {h : HalfEdge {f // f ≠ e}}
    (hv : (contract G e 0 he).vertex h ≠ ⟨G.endAt e 0, he⟩) :
    G.vertex (liftDart e h) = ((contract G e 0 he).vertex h).1 := by
  rw [contract_vertex] at hv ⊢
  exact (val_mergeVertex hv).symm

theorem vertex_lift_of_eq {h : HalfEdge {f // f ≠ e}}
    (hv : (contract G e 0 he).vertex h = ⟨G.endAt e 0, he⟩) :
    G.vertex (liftDart e h) = G.endAt e 0 ∨ G.vertex (liftDart e h) = G.endAt e (Fin.rev 0) := by
  rw [contract_vertex] at hv
  exact (mergeVertex_eq_merged _).mp hv

theorem vertex_lift_eq_of_ne {h h' : HalfEdge {f // f ≠ e}}
    (hv : (contract G e 0 he).vertex h ≠ ⟨G.endAt e 0, he⟩)
    (heq : (contract G e 0 he).vertex h = (contract G e 0 he).vertex h') :
    G.vertex (liftDart e h) = G.vertex (liftDart e h') := by
  rw [vertex_lift_of_ne hv, vertex_lift_of_ne (heq ▸ hv), heq]

/-! ### Splitting when the darts from `y` form one run -/

/-- **Splitting along a run.**  If, listing the darts at the merged vertex in rotation order
(`ρ (dv (k+1)) = dv k`), the darts from `y` are exactly those strictly between `ka` and `kb`,
then `G` is planar. -/
theorem isPlanar_of_run (ρ : RotationSystem (contract G e 0 he))
    (hρ : IsPlanarMap ρ.rot (endFlip _)) (dv : ℕ → HalfEdge {f // f ≠ e}) {m : ℕ}
    (hm : 0 < m) (hdv : ∀ k, ρ.rot (dv (k + 1)) = dv k) (hper : ∀ k, dv (k + m) = dv k)
    (hsurj : ∀ h, (contract G e 0 he).vertex h = ⟨G.endAt e 0, he⟩ → ∃ k, dv k = h)
    {ka kb : ℕ} (h1 : ka + 1 < kb) (h2 : kb ≤ ka + m)
    (hY : ∀ k, ka < k → k < kb → G.vertex (liftDart e (dv k)) = G.endAt e (Fin.rev 0))
    (hX : ∀ k, kb ≤ k → k ≤ ka + m → G.vertex (liftDart e (dv k)) = G.endAt e 0) :
    IsPlanar G := by
  refine isPlanar_of_split ρ hρ (dv (ka + 1)) (dv kb) (hY _ (by omega) h1) ?_
    (hX _ le_rfl h2) ?_ ?_
  · rw [hdv, ← hper]; exact hX _ h2 le_rfl
  · rw [show kb = kb - 1 + 1 by omega, hdv]
    exact hY _ (by omega) (by omega)
  · intro h hu hw
    by_cases hv : (contract G e 0 he).vertex h = ⟨G.endAt e 0, he⟩
    · obtain ⟨k₀, rfl⟩ := hsurj h hv
      obtain ⟨k, hk1, hk2, hk⟩ := exists_window dv hm hper (ka + 1) k₀
      rw [← hk] at hu hw ⊢
      have hk1' : k ≠ ka + 1 := fun h' ↦ hu (by rw [h'])
      have hkb : k ≠ kb := fun h' ↦ hw (by rw [h'])
      rw [show k = k - 1 + 1 by omega, hdv, show k - 1 + 1 = k by omega]
      rcases lt_or_gt_of_ne hkb with hlt | hgt
      · rw [hY _ (by omega) (by omega), hY _ (by omega) hlt]
      · rw [hX _ (by omega) (by omega), hX _ (by omega) (by omega)]
    · exact vertex_lift_eq_of_ne (by rwa [ρ.vertex_rot]) (ρ.vertex_rot h)

/-- Splitting along a run after conjugating the rotation by two vertex-preserving permutations
commuting with the end reversal (flips of parallel edges). -/
theorem isPlanar_of_run_conj (ρ : RotationSystem (contract G e 0 he))
    (hρ : IsPlanarMap ρ.rot (endFlip _)) (θa θb : Perm (HalfEdge {f // f ≠ e}))
    (hva : ∀ h, (contract G e 0 he).vertex (θa h) = (contract G e 0 he).vertex h)
    (hfa : ∀ h, θa (endFlip _ h) = endFlip _ (θa h))
    (hvb : ∀ h, (contract G e 0 he).vertex (θb h) = (contract G e 0 he).vertex h)
    (hfb : ∀ h, θb (endFlip _ h) = endFlip _ (θb h))
    (dv : ℕ → HalfEdge {f // f ≠ e}) {m : ℕ}
    (hm : 0 < m) (hdv : ∀ k, ρ.rot (dv (k + 1)) = dv k) (hper : ∀ k, dv (k + m) = dv k)
    (hsurj : ∀ h, (contract G e 0 he).vertex h = ⟨G.endAt e 0, he⟩ → ∃ k, dv k = h)
    {ka kb : ℕ} (h1 : ka + 1 < kb) (h2 : kb ≤ ka + m)
    (hY : ∀ k, ka < k → k < kb →
      G.vertex (liftDart e (θb (θa (dv k)))) = G.endAt e (Fin.rev 0))
    (hX : ∀ k, kb ≤ k → k ≤ ka + m → G.vertex (liftDart e (θb (θa (dv k)))) = G.endAt e 0) :
    IsPlanar G := by
  set ρ₁ := ρ.conj θa hva
  set ρ₂ := ρ₁.conj θb hvb
  have hρ₂ : IsPlanarMap ρ₂.rot (endFlip _) :=
    RotationSystem.isPlanarMap_conj (RotationSystem.isPlanarMap_conj hρ θa hva hfa) θb hvb hfb
  refine isPlanar_of_run ρ₂ hρ₂ (fun k ↦ θb (θa (dv k))) hm (fun k ↦ ?_) (fun k ↦ by
    simp only [hper]) (fun h hv ↦ ?_) h1 h2 hY hX
  · simp only [ρ₂, ρ₁, RotationSystem.conj_rot_apply, hdv]
  · have hv' : (contract G e 0 he).vertex (θa.symm (θb.symm h)) = ⟨G.endAt e 0, he⟩ := by
      rw [← hva, Equiv.apply_symm_apply, ← hvb, Equiv.apply_symm_apply]; exact hv
    obtain ⟨k, hk⟩ := hsurj _ hv'
    exact ⟨k, by simp only [hk, Equiv.apply_symm_apply]⟩

/-- Loops of `G / e` come from loops of `G` and edges parallel to `e`. -/
theorem contract_loopless (hs : IsSimple G) (d : HalfEdge {f // f ≠ e}) :
    (contract G e 0 he).vertex (endFlip _ d) ≠ (contract G e 0 he).vertex d := by
  obtain ⟨⟨f, hf⟩, i⟩ := d
  have key : mergeVertex he (G.endAt f 0) ≠ mergeVertex he (G.endAt f 1) := by
    rw [Ne, mergeVertex_eq_iff]
    rintro (h | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact hs.1 f h
    · exact hf (hs.2 f e 0 0 h0 h1)
    · exact hf (hs.2 f e 0 1 h0 h1)
  change mergeVertex he (G.endAt f (Fin.rev i)) ≠ mergeVertex he (G.endAt f i)
  fin_cases i
  · exact Ne.symm key
  · exact key

/-- Two darts at the merged vertex with the same neighbour and from the same end of `e` are
equal (`G` is simple). -/
theorem eq_of_same_end (hs : IsSimple G) {h h' : HalfEdge {f // f ≠ e}}
    (hv : (contract G e 0 he).vertex h = ⟨G.endAt e 0, he⟩)
    (hz : (contract G e 0 he).vertex (endFlip _ h) = (contract G e 0 he).vertex (endFlip _ h'))
    (hl : G.vertex (liftDart e h) = G.vertex (liftDart e h')) : h = h' := by
  have hz' : G.vertex (liftDart e (endFlip _ h)) = G.vertex (liftDart e (endFlip _ h')) :=
    vertex_lift_eq_of_ne (by rw [← hv]; exact contract_loopless hs h) hz
  obtain ⟨⟨f, hf⟩, i⟩ := h
  obtain ⟨⟨f', hf'⟩, i'⟩ := h'
  change G.endAt f i = G.endAt f' i' at hl
  change G.endAt f (Fin.rev i) = G.endAt f' (Fin.rev i') at hz'
  obtain rfl : f = f' := hs.2 f f' i i' hl hz'
  by_cases hii : i = i'
  · rw [hii]
  · exfalso
    have : i' = Fin.rev i := by revert hii; fin_cases i <;> fin_cases i' <;> simp
    rw [this] at hl
    have hl0 := hs.1 f
    revert hl hl0; fin_cases i <;> simp [eq_comm]

/-! ### The planar case: all neighbours of `y` on one segment of `C` -/

open Classical in
/-- **The segment case.** All darts from `y` at the merged vertex go to positions of `C` inside
a closed segment `[a, b]` between consecutive positions of darts from `x`: flip the blocks of
parallel edges at `a` and `b` if needed, then split. -/
theorem isPlanar_of_segment (hs : IsSimple G) (ρ : RotationSystem (contract G e 0 he))
    (hρ : IsPlanarMap ρ.rot (endFlip _))
    (L : LinkData ρ.rot (endFlip _) (contract G e 0 he).vertex ⟨G.endAt e 0, he⟩)
    (hlab : ∀ k, G.vertex (liftDart e (L.dv k)) = G.endAt e 0 ∨
      G.vertex (liftDart e (L.dv k)) = G.endAt e (Fin.rev 0))
    (hblock : ∀ k k', k < k' → k' < k + L.m → L.s k = L.s k' →
      G.vertex (liftDart e (L.dv k)) ≠ G.vertex (liftDart e (L.dv k')))
    (hYex : ∃ k, G.vertex (liftDart e (L.dv k)) = G.endAt e (Fin.rev 0))
    {a b : ℕ} (hab : a < b) (hba : b ≤ a + L.N)
    (hXa : ∃ k, L.s k = a ∧ G.vertex (liftDart e (L.dv k)) = G.endAt e 0)
    (hXb : ∃ k, L.s k = b ∧ G.vertex (liftDart e (L.dv k)) = G.endAt e 0)
    (hint : ∀ p, a < p → p < b →
      ¬ ∃ k, L.s k = p ∧ G.vertex (liftDart e (L.dv k)) = G.endAt e 0)
    (hYw : ∀ q, a ≤ q → q < a + L.N →
      (∃ k, L.s k = q ∧ G.vertex (liftDart e (L.dv k)) = G.endAt e (Fin.rev 0)) → q ≤ b) :
    IsPlanar G := by
  set m := L.m with hm
  set N := L.N with hN
  set s := L.s with hsdef
  set dv := L.dv with hdvdef
  have hxy : G.endAt e 0 ≠ G.endAt e (Fin.rev 0) := he
  have hm0 : 0 < m := L.m_pos
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) L.s_lt
  have hsurj : ∀ h, (contract G e 0 he).vertex h = ⟨G.endAt e 0, he⟩ → ∃ k, dv k = h :=
    fun h hv ↦ by obtain ⟨k, -, hk⟩ := L.dv_surj h hv; exact ⟨k, hk⟩
  have hdv : ∀ k, ρ.rot (dv (k + 1)) = dv k := L.dv_succ
  have hper : ∀ k, dv (k + m) = dv k := L.dv_period'
  have hsper : ∀ k, s (k + m) = s k + N := L.s_period
  have hmono : Monotone s := L.s_mono
  have hne : ∀ k k', k < k' → k' < k + m → dv k ≠ dv k' := fun k k' h1 h2 heq ↦
    absurd (window_inj (cv := dv) (p₀ := k) hper L.dv_inj ⟨le_rfl, by omega⟩
      ⟨by omega, h2⟩ heq) (by omega)
  have hthree : ∀ k k' k'', k < k' → k' < k'' → k'' < k + m → s k = s k'' → False := by
    intro k k' k'' h1 h2 h3 heq
    have e1 : s k = s k' := le_antisymm (hmono h1.le) (heq ▸ hmono h2.le)
    have b1 := hblock k k' h1 (by omega) e1
    have b2 := hblock k' k'' h2 (by omega) (e1.symm.trans heq)
    have b3 := hblock k k'' (by omega) h3 heq
    rcases hlab k with h | h <;> rcases hlab k' with h' | h' <;> rcases hlab k'' with h'' | h''
    all_goals first
      | exact b1 (h.trans h'.symm)
      | exact b2 (h'.trans h''.symm)
      | exact b3 (h.trans h''.symm)
  have hlowm : ∀ k, N ≤ s k → m ≤ k := by
    intro k hk
    by_contra h
    have := hmono (show k ≤ m - 1 by omega)
    have : s (m - 1) < N := L.s_lt
    omega
  obtain ⟨k₀, hs₀, hl₀⟩ := hXa
  rcases Nat.eq_or_lt_of_le hba with hbaN | hbaN
  · -- a single dart from `x`
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      obtain ⟨ky, hky⟩ := hYex
      have hconst : ∀ k, dv k = dv 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [← ih]; have := hper k; rw [hm1] at this; exact this
      have h1 : G.vertex (liftDart e (dv ky)) = G.vertex (liftDart e (dv k₀)) := by
        rw [hconst ky, hconst k₀]
      exact hxy ((hl₀.symm.trans h1.symm).trans hky)
    refine isPlanar_of_run ρ hρ dv hm0 hdv hper hsurj (ka := k₀) (kb := k₀ + m) (by omega) le_rfl
      (fun k hk1 hk2 ↦ ?_) (fun k hk1 hk2 ↦ ?_)
    · have h1 : a ≤ s k := hs₀ ▸ hmono hk1.le
      have h2 : s k ≤ a + N := by have := hmono hk2.le; rwa [hsper, hs₀] at this
      rcases hlab k with hxk | hyk
      · exfalso
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · exact hblock k₀ k hk1 (by omega) (by rw [hs₀, h]) (by rw [hl₀, hxk])
        rcases Nat.eq_or_lt_of_le h2 with h' | h'
        · exact hblock k (k₀ + m) hk2 (by omega) (by rw [hsper, hs₀, h'])
            (by rw [hper, hxk, hl₀])
        · exact hint (s k) h (by omega) ⟨k, rfl, hxk⟩
      · exact hyk
    · rw [show k = k₀ + m by omega, hper]; exact hl₀
  · -- two different positions `a < b`
    have hexa : ∃ k, a ≤ s k := ⟨k₀, hs₀.ge⟩
    set ka := Nat.find hexa with hkadef
    have hka_min : ∀ k, k < ka → s k < a := fun k hk ↦ not_le.mp (Nat.find_min hexa hk)
    have hka : s ka = a :=
      le_antisymm (hs₀ ▸ hmono (Nat.find_min' hexa hs₀.ge)) (Nat.find_spec hexa)
    obtain ⟨k₁, hs₁, hl₁⟩ := hXb
    have hexb : ∃ k, b < s k := ⟨k₁ + m, by rw [hsper, hs₁]; omega⟩
    set kb' := Nat.find hexb with hkb'def
    have hkb'_min : ∀ k, k < kb' → s k ≤ b := fun k hk ↦ not_lt.mp (Nat.find_min hexb hk)
    have hgt : ∀ k, kb' ≤ k → b < s k := fun k hk ↦
      lt_of_lt_of_le (Nat.find_spec hexb) (hmono hk)
    have hk₁b : k₁ < kb' := by
      by_contra h
      have := hgt k₁ (by omega)
      omega
    set kb := kb' - 1 with hkbdef
    have hkb : s kb = b :=
      le_antisymm (hkb'_min kb (by omega)) (hs₁ ▸ hmono (show k₁ ≤ kb by omega))
    have hle_kb : ∀ k, s k ≤ b → k ≤ kb := fun k hk ↦ by
      by_contra h
      have := hgt k (by omega)
      omega
    have hka_kb : ka < kb := by
      by_contra h
      have := hmono (show kb ≤ ka by omega)
      omega
    have hkb_m : kb < ka + m := by
      by_contra h
      have := hmono (show ka + m ≤ kb by omega)
      rw [hsper, hka] at this
      omega
    have hshift : ∀ k, s k = a + N → ka + m ≤ k := by
      intro k hk
      have hkm : m ≤ k := hlowm k (by omega)
      have : s (k - m) = a := by
        have := hsper (k - m)
        rw [Nat.sub_add_cancel hkm] at this
        omega
      by_contra h
      have := hka_min (k - m) (by omega)
      omega
    have hblockA : ∀ k, s k = a → k = ka ∨ k = ka + 1 := by
      intro k hk
      have h1 : ka ≤ k := by
        by_contra h
        have := hka_min k (by omega)
        omega
      have h2 : k < ka + m := by
        by_contra h
        have := hmono (show ka + m ≤ k by omega)
        rw [hsper, hka] at this
        omega
      by_contra hne'
      exact hthree ka (ka + 1) k (by omega) (by omega) h2 (by rw [hka, hk])
    have hblockB : ∀ k, s k = b → k = kb ∨ k + 1 = kb := by
      intro k hk
      have h1 : k ≤ kb := hle_kb k hk.le
      have h2 : ka ≤ k := by
        by_contra h
        have := hka_min k (by omega)
        omega
      by_contra hne'
      exact hthree k (k + 1) kb (by omega) (by omega) (by omega) (by rw [hk, hkb])
    have hout : ∀ k, kb < k → k < ka + m → G.vertex (liftDart e (dv k)) = G.endAt e 0 := by
      intro k hk1 hk2
      have h1 : b < s k := hgt k (by omega)
      have h2 : s k < a + N := by
        have := hmono hk2.le
        rw [hsper, hka] at this
        rcases Nat.eq_or_lt_of_le this with h | h
        · have := hshift k h
          omega
        · exact h
      rcases hlab k with h | h
      · exact h
      · exfalso
        have := hYw (s k) (by omega) h2 ⟨k, rfl, h⟩
        omega
    have hmidY : ∀ k, a < s k → s k < b → G.vertex (liftDart e (dv k)) = G.endAt e (Fin.rev 0) := by
      intro k h1 h2
      rcases hlab k with h | h
      · exact absurd ⟨k, rfl, h⟩ (hint _ h1 h2)
      · exact h
    have hm2 : ka + 1 < ka + m := by omega
    -- the darts at `v` have one neighbour per position
    have hpar : ∀ k k', k < k' → k' < k + m → s k = s k' → ParallelDarts (contract G e 0 he) (dv k) (dv k') :=
      fun k k' h1 h2 heq ↦
        ⟨hne k k' h1 h2, (L.dv_at k).trans (L.dv_at k').symm,
          by rw [L.s_z, L.s_z]; exact congrArg (fun j ↦ (contract G e 0 he).vertex (L.c j)) heq,
          contract_loopless hs _⟩
    -- the flips
    by_cases fa : G.vertex (liftDart e (dv ka)) = G.endAt e (Fin.rev 0)
    · -- the dart from `x` at `a` is `ka + 1`
      have hka1 : s (ka + 1) = a ∧ G.vertex (liftDart e (dv (ka + 1))) = G.endAt e 0 := by
        rcases hblockA k₀ hs₀ with h | h
        · subst h; exact absurd (hl₀.symm.trans fa) hxy
        · subst h; exact ⟨hs₀, hl₀⟩
      have hPa := hpar ka (ka + 1) (by omega) hm2 (by rw [hka, hka1.1])
      by_cases fb : G.vertex (liftDart e (dv kb)) = G.endAt e (Fin.rev 0)
      · have hkb1 : s (kb - 1) = b ∧ G.vertex (liftDart e (dv (kb - 1))) = G.endAt e 0 := by
          rcases hblockB k₁ hs₁ with h | h
          · subst h; exact absurd (hl₁.symm.trans fb) hxy
          · rw [show kb - 1 = k₁ by omega]; exact ⟨hs₁, hl₁⟩
        have hab' : ka + 1 < kb - 1 := by
          by_contra h
          have := hmono (show kb - 1 ≤ ka + 1 by omega)
          rw [hkb1.1, hka1.1] at this
          omega
        have hPb := hpar (kb - 1) kb (by omega) (by omega) (by rw [hkb1.1, hkb])
        have ta : ∀ k, ka ≤ k → k < ka + m → k ≠ ka → k ≠ ka + 1 →
            dartSwap (dv ka) (dv (ka + 1)) (dv k) = dv k := fun k h1 h2 h3 h4 ↦
          dartSwap_of_ne hPa ((L.dv_at k).trans (L.dv_at ka).symm)
            (fun h ↦ hne ka k (by omega) (by omega) h.symm)
            (fun h ↦ hne (ka + 1) k (by omega) (by omega) h.symm)
        have tb : ∀ k, ka ≤ k → k < ka + m → k ≠ kb - 1 → k ≠ kb →
            dartSwap (dv (kb - 1)) (dv kb) (dv k) = dv k := fun k h1 h2 h3 h4 ↦
          dartSwap_of_ne hPb ((L.dv_at k).trans (L.dv_at (kb - 1)).symm)
            (fun h ↦ by
              rcases lt_or_gt_of_ne h3 with h' | h'
              · exact hne k (kb - 1) h' (by omega) h
              · exact hne (kb - 1) k h' (by omega) h.symm)
            (fun h ↦ by
              rcases lt_or_gt_of_ne h4 with h' | h'
              · exact hne k kb h' (by omega) h
              · exact hne kb k h' (by omega) h.symm)
        refine isPlanar_of_run_conj ρ hρ _ _ hPa.vertex hPa.flip hPb.vertex hPb.flip dv hm0 hdv
          hper hsurj (by omega) hkb_m.le (fun k hk1 hk2 ↦ ?_) (fun k hk1 hk2 ↦ ?_)
        · by_cases hk : k = ka + 1
          · rw [hk, dartSwap_right hPa, tb ka le_rfl (by omega) (by omega) (by omega)]
            exact fa
          by_cases hk' : k = kb - 1
          · rw [ta k (by omega) (by omega) (by omega) hk, hk', dartSwap_left hPb]; exact fb
          rw [ta k (by omega) (by omega) (by omega) hk, tb k (by omega) (by omega) hk' (by omega)]
          have h1 : a ≤ s k := hka ▸ hmono hk1.le
          have h2 : s k ≤ b := hkb ▸ hmono hk2.le
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · rcases hblockA k h.symm with h' | h' <;> omega
          rcases Nat.eq_or_lt_of_le h2 with h' | h'
          · rcases hblockB k h' with h'' | h'' <;> omega
          exact hmidY k h h'
        · rcases Nat.eq_or_lt_of_le hk1 with h | h
          · rw [← h, ta kb (by omega) hkb_m (by omega) (by omega), dartSwap_right hPb]
            exact hkb1.2
          rcases Nat.eq_or_lt_of_le hk2 with h' | h'
          · rw [h', hper, dartSwap_left hPa, tb (ka + 1) (by omega) hm2 (by omega) (by omega)]
            exact hka1.2
          rw [ta k (by omega) h' (by omega) (by omega), tb k (by omega) h' (by omega) (by omega)]
          exact hout k h h'
      · -- no flip at `b`
        have hlkb : G.vertex (liftDart e (dv kb)) = G.endAt e 0 := (hlab kb).resolve_right fb
        have hab' : ka + 1 < kb := by
          rcases Nat.eq_or_lt_of_le (show ka + 1 ≤ kb by omega) with h | h
          · rw [← h, hka1.1] at hkb; omega
          · exact h
        have ta : ∀ k, ka ≤ k → k < ka + m → k ≠ ka → k ≠ ka + 1 →
            dartSwap (dv ka) (dv (ka + 1)) (dv k) = dv k := fun k h1 h2 h3 h4 ↦
          dartSwap_of_ne hPa ((L.dv_at k).trans (L.dv_at ka).symm)
            (fun h ↦ hne ka k (by omega) (by omega) h.symm)
            (fun h ↦ hne (ka + 1) k (by omega) (by omega) h.symm)
        refine isPlanar_of_run_conj ρ hρ _ 1 hPa.vertex hPa.flip (fun _ ↦ rfl) (fun _ ↦ rfl) dv
          hm0 hdv hper hsurj hab' hkb_m.le (fun k hk1 hk2 ↦ ?_) (fun k hk1 hk2 ↦ ?_)
        · rw [Perm.one_apply]
          by_cases hk : k = ka + 1
          · rw [hk, dartSwap_right hPa]; exact fa
          rw [ta k (by omega) (by omega) (by omega) hk]
          have h1 : a ≤ s k := hka ▸ hmono hk1.le
          have h2 : s k ≤ b := hkb ▸ hmono hk2.le
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · rcases hblockA k h.symm with h' | h' <;> omega
          rcases Nat.eq_or_lt_of_le h2 with h' | h'
          · rcases hblockB k h' with h'' | h''
            · omega
            · have := hblock k kb (by omega) (by omega) (by rw [h', hkb])
              rw [hlkb] at this
              exact (hlab k).resolve_left this
          exact hmidY k h h'
        · rw [Perm.one_apply]
          rcases Nat.eq_or_lt_of_le hk1 with h | h
          · rw [← h, ta kb (by omega) hkb_m (by omega) (by omega)]; exact hlkb
          rcases Nat.eq_or_lt_of_le hk2 with h' | h'
          · rw [h', hper, dartSwap_left hPa]; exact hka1.2
          rw [ta k (by omega) h' (by omega) (by omega)]
          exact hout k h h'
    · -- no flip at `a`
      have hlka : G.vertex (liftDart e (dv ka)) = G.endAt e 0 := (hlab ka).resolve_right fa
      by_cases fb : G.vertex (liftDart e (dv kb)) = G.endAt e (Fin.rev 0)
      · have hkb1 : s (kb - 1) = b ∧ G.vertex (liftDart e (dv (kb - 1))) = G.endAt e 0 := by
          rcases hblockB k₁ hs₁ with h | h
          · subst h; exact absurd (hl₁.symm.trans fb) hxy
          · rw [show kb - 1 = k₁ by omega]; exact ⟨hs₁, hl₁⟩
        have hab' : ka < kb - 1 := by
          by_contra h
          have := hmono (show kb - 1 ≤ ka by omega)
          rw [hkb1.1, hka] at this
          omega
        have hPb := hpar (kb - 1) kb (by omega) (by omega) (by rw [hkb1.1, hkb])
        have tb : ∀ k, ka ≤ k → k < ka + m → k ≠ kb - 1 → k ≠ kb →
            dartSwap (dv (kb - 1)) (dv kb) (dv k) = dv k := fun k h1 h2 h3 h4 ↦
          dartSwap_of_ne hPb ((L.dv_at k).trans (L.dv_at (kb - 1)).symm)
            (fun h ↦ by
              rcases lt_or_gt_of_ne h3 with h' | h'
              · exact hne k (kb - 1) h' (by omega) h
              · exact hne (kb - 1) k h' (by omega) h.symm)
            (fun h ↦ by
              rcases lt_or_gt_of_ne h4 with h' | h'
              · exact hne k kb h' (by omega) h
              · exact hne kb k h' (by omega) h.symm)
        refine isPlanar_of_run_conj ρ hρ 1 _ (fun _ ↦ rfl) (fun _ ↦ rfl) hPb.vertex hPb.flip dv
          hm0 hdv hper hsurj (by omega) hkb_m.le (fun k hk1 hk2 ↦ ?_) (fun k hk1 hk2 ↦ ?_)
        · rw [Perm.one_apply]
          by_cases hk' : k = kb - 1
          · rw [hk', dartSwap_left hPb]; exact fb
          rw [tb k (by omega) (by omega) hk' (by omega)]
          have h1 : a ≤ s k := hka ▸ hmono hk1.le
          have h2 : s k ≤ b := hkb ▸ hmono hk2.le
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · rcases hblockA k h.symm with h' | h'
            · omega
            · have := hblock ka k (by omega) (by omega) (by rw [hka, h])
              rw [hlka] at this
              exact (hlab k).resolve_left (Ne.symm this)
          rcases Nat.eq_or_lt_of_le h2 with h' | h'
          · rcases hblockB k h' with h'' | h'' <;> omega
          exact hmidY k h h'
        · rw [Perm.one_apply]
          rcases Nat.eq_or_lt_of_le hk1 with h | h
          · rw [← h, dartSwap_right hPb]; exact hkb1.2
          rcases Nat.eq_or_lt_of_le hk2 with h' | h'
          · rw [h', hper, tb ka le_rfl (by omega) (by omega) (by omega)]; exact hlka
          rw [tb k (by omega) h' (by omega) (by omega)]
          exact hout k h h'
      · -- no flips at all
        have hlkb : G.vertex (liftDart e (dv kb)) = G.endAt e 0 := (hlab kb).resolve_right fb
        -- some dart from `y` lies strictly between `ka` and `kb`
        obtain ⟨ky₀, hky₀⟩ := hYex
        obtain ⟨ky, hky1, hky2, hky⟩ := exists_window dv hm0 hper ka ky₀
        rw [← hky] at hky₀
        have hsy1 : a ≤ s ky := hka ▸ hmono hky1
        have hsy2 : s ky < a + N := by
          have := hmono hky2.le
          rw [hsper, hka] at this
          rcases Nat.eq_or_lt_of_le this with h | h
          · have := hshift ky h; omega
          · exact h
        have hyb : ky ≤ kb := hle_kb ky (hYw (s ky) hsy1 hsy2 ⟨ky, rfl, hky₀⟩)
        have hky_ne_a : ky ≠ ka := fun h ↦ hxy (hlka.symm.trans (h ▸ hky₀))
        have hky_ne_b : ky ≠ kb := fun h ↦ hxy (hlkb.symm.trans (h ▸ hky₀))
        refine isPlanar_of_run_conj ρ hρ 1 1 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl) dv hm0 hdv hper hsurj (ka := ka) (kb := kb) (by omega) hkb_m.le
          (fun k hk1 hk2 ↦ ?_) (fun k hk1 hk2 ↦ ?_)
        · simp only [Perm.one_apply]
          have h1 : a ≤ s k := hka ▸ hmono hk1.le
          have h2 : s k ≤ b := hkb ▸ hmono hk2.le
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · rcases hblockA k h.symm with h' | h'
            · omega
            · have := hblock ka k (by omega) (by omega) (by rw [hka, h])
              rw [hlka] at this
              exact (hlab k).resolve_left (Ne.symm this)
          rcases Nat.eq_or_lt_of_le h2 with h' | h'
          · rcases hblockB k h' with h'' | h''
            · omega
            · have := hblock k kb (by omega) (by omega) (by rw [h', hkb])
              rw [hlkb] at this
              exact (hlab k).resolve_left this
          exact hmidY k h h'
        · simp only [Perm.one_apply]
          rcases Nat.eq_or_lt_of_le hk1 with h | h
          · rw [← h]; exact hlkb
          rcases Nat.eq_or_lt_of_le hk2 with h' | h'
          · rw [h', hper]; exact hlka
          exact hout k h h'

/-! ### The step -/

theorem connectedAvoid_one {V' E' : Type*} [Fintype V'] [Fintype E'] {G' : LoopMultigraph V' E'}
    (h3 : IsThreeConnected G') (w : V') : ConnectedAvoid G' fun z ↦ z = w :=
  fun a b ha hb ↦ eqvGen_mono (fun _ _ h ↦ AdjAvoid.mono (fun z hz ↦ Or.inl hz) h)
    (h3.2 w w a b (by tauto) (by tauto))

/-- **Thomassen's step** (Diestel, Lemma 4.4.3).  Let `G` be simple and 3-connected without
`K₅` and `K₃,₃` minors, and `e` an edge with `G / e` 3-connected and planar.  Then `G` is
planar. -/
theorem isPlanar_of_planar_contract (hs : IsSimple G) (hG3 : IsThreeConnected G)
    (hH3 : IsThreeConnected (contract G e 0 he)) (hHp : IsPlanar (contract G e 0 he))
    (hK33 : IsEmpty (MinorModel K33 G)) (hK5 : IsEmpty (MinorModel K5 G)) : IsPlanar G := by
  classical
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hHp
  have hloopH : ∀ d, (contract G e 0 he).vertex (endFlip _ d) ≠ (contract G e 0 he).vertex d :=
    contract_loopless hs
  have hloopE : ∀ f, (contract G e 0 he).endAt f 0 ≠ (contract G e 0 he).endAt f 1 :=
    fun f h ↦ hloopH (f, 0) h.symm
  have hcardH : 2 < Fintype.card {x // x ≠ G.endAt e (Fin.rev 0)} := by
    have := hH3.1; omega
  have h2H := connectedAvoid_one hH3
  have hfs : ∀ h h', (ρ.rot * endFlip _).SameCycle h h' →
      (contract G e 0 he).vertex h = (contract G e 0 he).vertex h' → h = h' :=
    fun h h' hf hv ↦ ρ.face_simple hρ hloopE h2H hf hv
  set vM : {x // x ≠ G.endAt e (Fin.rev 0)} := ⟨G.endAt e 0, he⟩ with hvM
  have h3' : ∀ w (d d' : HalfEdge {f // f ≠ e}),
      ¬ AtV (endFlip _) (contract G e 0 he).vertex vM d →
      ¬ AtV (endFlip _) (contract G e 0 he).vertex vM d' →
      (contract G e 0 he).vertex d ≠ w → (contract G e 0 he).vertex d' ≠ w →
      EqvGen (fun a b ↦ ∃ c, ¬ AtV (endFlip _) (contract G e 0 he).vertex vM c ∧
        (contract G e 0 he).vertex c = a ∧ (contract G e 0 he).vertex (endFlip _ c) = b ∧
          a ≠ w ∧ b ≠ w) ((contract G e 0 he).vertex d) ((contract G e 0 he).vertex d') := by
    intro w d d' hd hd' hdw hd'w
    have hd1 : (contract G e 0 he).vertex d ≠ vM := fun h ↦ hd (Or.inl h)
    have hd1' : (contract G e 0 he).vertex d' ≠ vM := fun h ↦ hd' (Or.inl h)
    refine eqvGen_mono (fun a b hab ↦ ?_) (hH3.2 vM w _ _ (by tauto) (by tauto))
    obtain ⟨f, ⟨h0, h1⟩, rfl, rfl⟩ := hab
    refine ⟨(f, 0), ?_, rfl, rfl, fun h ↦ h0 (Or.inr h), fun h ↦ h1 (Or.inr h)⟩
    rintro (h | h)
    · exact h0 (Or.inl h)
    · exact h1 (Or.inl h)
  have hnb : ∀ d, (contract G e 0 he).vertex d = vM → ∃ g,
      ¬ AtV (endFlip _) (contract G e 0 he).vertex vM g ∧
        (contract G e 0 he).vertex g = (contract G e 0 he).vertex (endFlip _ d) := by
    intro d hd
    have hz : (contract G e 0 he).vertex (endFlip _ d) ≠ vM := by rw [← hd]; exact hloopH d
    obtain ⟨g, hg, hg'⟩ := exists_dart_avoid (h2H vM) hcardH hz
    exact ⟨g, by rintro (h | h) <;> [exact hz (hg ▸ h); exact hg' h], hg⟩
  have htwo : ∃ d d', (contract G e 0 he).vertex d = vM ∧ (contract G e 0 he).vertex d' = vM ∧
      (contract G e 0 he).vertex (endFlip _ d) ≠ (contract G e 0 he).vertex (endFlip _ d') := by
    obtain ⟨u, hu⟩ : ∃ u, u ≠ vM := by
      by_contra hno
      push Not at hno
      have : Fintype.card {x // x ≠ G.endAt e (Fin.rev 0)} ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hno a).trans (hno b).symm
      omega
    obtain ⟨d, hd, hd'⟩ := exists_dart_avoid (h2H u) hcardH (Ne.symm hu)
    have hz : (contract G e 0 he).vertex (endFlip _ d) ≠ vM := by rw [← hd]; exact hloopH d
    obtain ⟨d', hd2, hd2'⟩ := exists_dart_avoid (h2H _) hcardH (Ne.symm hz)
    exact ⟨d, d', hd, hd2, Ne.symm hd2'⟩
  obtain ⟨L⟩ := exists_linkData endFlip_endFlip ρ.vertex_rot hloopH hfs ρ.sameCycle hρ h3' hnb
    htwo
  -- labels
  have hlab : ∀ k, G.vertex (liftDart e (L.dv k)) = G.endAt e 0 ∨
      G.vertex (liftDart e (L.dv k)) = G.endAt e (Fin.rev 0) :=
    fun k ↦ vertex_lift_of_eq (L.dv_at k)
  have hne : ∀ k k', k < k' → k' < k + L.m → L.dv k ≠ L.dv k' := fun k k' h1 h2 heq ↦
    absurd (window_inj (cv := L.dv) (p₀ := k) L.dv_period' L.dv_inj ⟨le_rfl, by omega⟩
      ⟨by omega, h2⟩ heq) (by omega)
  have hblock : ∀ k k', k < k' → k' < k + L.m → L.s k = L.s k' →
      G.vertex (liftDart e (L.dv k)) ≠ G.vertex (liftDart e (L.dv k')) := by
    intro k k' h1 h2 heq hl
    refine hne k k' h1 h2 (eq_of_same_end hs (L.dv_at k) ?_ hl)
    rw [L.s_z, L.s_z, heq]
  have hdartG : ∀ {u w : V}, u ≠ w → (u = G.endAt e 0 ∨ u = G.endAt e (Fin.rev 0)) →
      (w = G.endAt e 0 ∨ w = G.endAt e (Fin.rev 0)) →
      ∃ k, G.vertex (liftDart e (L.dv k)) = u := by
    intro u w huw hu hw
    obtain ⟨d, hd, hd'⟩ := exists_dart_avoid (connectedAvoid_one hG3 w) (by have := hG3.1; omega)
      huw
    have hd1 : d.1 ≠ e := by
      intro h
      obtain ⟨f, i⟩ := d
      simp only at h
      subst h
      apply hd'
      change G.endAt f (Fin.rev i) = w
      change G.endAt f i = u at hd
      have hx : G.endAt f 0 ≠ G.endAt f (Fin.rev 0) := he
      fin_cases i
      · rcases hu with hu | hu <;> rcases hw with hw | hw
        · exact absurd (hu.trans hw.symm) huw
        · exact hw.symm
        · exact absurd (hd.trans hu) hx
        · exact absurd (hu.trans hw.symm) huw
      · rcases hu with hu | hu <;> rcases hw with hw | hw
        · exact absurd (hu.trans hw.symm) huw
        · exact absurd (hd.trans hu) (Ne.symm hx)
        · exact hw.symm
        · exact absurd (hu.trans hw.symm) huw
    have hv : (contract G e 0 he).vertex (⟨d.1, hd1⟩, d.2) = vM := by
      rw [contract_vertex]
      exact (mergeVertex_eq_merged _).mpr (hd ▸ hu)
    obtain ⟨k, -, hk⟩ := L.dv_surj _ hv
    exact ⟨k, by rw [hk]; exact hd⟩
  obtain ⟨kx, hkx⟩ := hdartG he (Or.inl rfl) (Or.inr rfl)
  obtain ⟨ky, hky⟩ := hdartG (Ne.symm he) (Or.inr rfl) (Or.inl rfl)
  -- positions on the cycle
  set PX : ℕ → Prop := fun p ↦ ∃ k, L.s k = p ∧ G.vertex (liftDart e (L.dv k)) = G.endAt e 0
  set PY : ℕ → Prop := fun p ↦
    ∃ k, L.s k = p ∧ G.vertex (liftDart e (L.dv k)) = G.endAt e (Fin.rev 0)
  have hN0 : 0 < L.N := lt_of_le_of_lt (Nat.zero_le _) L.s_lt
  have hlowm : ∀ k, L.N ≤ L.s k → L.m ≤ k := by
    intro k hk
    by_contra h
    have := L.s_mono (show k ≤ L.m - 1 by omega)
    have := L.s_lt
    omega
  have hper : ∀ (u : V) p, (∃ k, L.s k = p + L.N ∧ G.vertex (liftDart e (L.dv k)) = u) ↔
      ∃ k, L.s k = p ∧ G.vertex (liftDart e (L.dv k)) = u := by
    intro u p
    constructor
    · rintro ⟨k, hk, hl⟩
      have hkm := hlowm k (by omega)
      refine ⟨k - L.m, ?_, ?_⟩
      · have := L.s_period (k - L.m)
        rw [Nat.sub_add_cancel hkm] at this
        omega
      · rw [← hl, ← L.dv_period' (k - L.m), Nat.sub_add_cancel hkm]
    · rintro ⟨k, hk, hl⟩
      exact ⟨k + L.m, by rw [L.s_period, hk], by rw [L.dv_period']; exact hl⟩
  -- the cycle in `G`
  set cd : ℕ → HalfEdge E := fun j ↦ liftDart e (L.c j) with hcd
  have hc_off : ∀ j, (contract G e 0 he).vertex (L.c j) ≠ vM := fun j h ↦ L.c_off j (Or.inl h)
  have hsucc : ∀ j, G.vertex (endFlip E (cd j)) = G.vertex (cd (j + 1)) := fun j ↦
    vertex_lift_eq_of_ne (fun h ↦ L.c_off j (Or.inr h)) (L.c_succ j)
  have hcper : ∀ j, cd (j + L.N) = cd j := fun j ↦ by simp only [hcd, L.c_period]
  have hcinj : ∀ j j', j < L.N → j' < L.N → G.vertex (cd j) = G.vertex (cd j') → j = j' := by
    intro j j' hj hj' h
    refine L.c_inj j j' hj hj' ?_
    rw [contract_vertex, contract_vertex]
    exact congrArg _ h
  have hcx : ∀ j, G.vertex (cd j) ≠ G.endAt e 0 := fun j h ↦ hc_off j (by
    rw [contract_vertex]; exact (mergeVertex_eq_merged _).mpr (Or.inl h))
  have hcy : ∀ j, G.vertex (cd j) ≠ G.endAt e (Fin.rev 0) := fun j h ↦ hc_off j (by
    rw [contract_vertex]; exact (mergeVertex_eq_merged _).mpr (Or.inr h))
  have hz : ∀ k, G.vertex (endFlip E (liftDart e (L.dv k))) = G.vertex (cd (L.s k)) := fun k ↦
    vertex_lift_eq_of_ne (fun h ↦ hloopH (L.dv k) (h.trans (L.dv_at k).symm)) (L.s_z k)
  rcases position_trichotomy hN0 PX PY (hper _) (hper _) ⟨_, kx, rfl, hkx⟩ ⟨_, ky, rfl, hky⟩
    with hA | hB | hC
  · obtain ⟨p₁, p₂, p₃, p₄, h12, h23, h34, h41, ⟨k₁, hs₁, hl₁⟩, ⟨k₂, hs₂, hl₂⟩,
      ⟨k₃, hs₃, hl₃⟩, ⟨k₄, hs₄, hl₄⟩⟩ := hA
    exact (hK33.false (Classical.choice (minorModel_K33_of_hubCycle he (e, 0) rfl rfl cd hsucc
      hcper hcinj hcx hcy h12 h23 h34 h41 _ _ _ _ hl₁ (hs₁ ▸ hz k₁) hl₂ (hs₂ ▸ hz k₂) hl₃
      (hs₃ ▸ hz k₃) hl₄ (hs₄ ▸ hz k₄)))).elim
  · obtain ⟨q₁, q₂, q₃, h12, h23, h31, ⟨⟨k₁, hs₁, hl₁⟩, ⟨k₁', hs₁', hl₁'⟩⟩,
      ⟨⟨k₂, hs₂, hl₂⟩, ⟨k₂', hs₂', hl₂'⟩⟩, ⟨⟨k₃, hs₃, hl₃⟩, ⟨k₃', hs₃', hl₃'⟩⟩⟩ := hB
    exact (hK5.false (Classical.choice (minorModel_K5_of_hubCycle he (e, 0) rfl rfl cd hsucc
      hcper hcinj hcx hcy h12 h23 h31 _ _ _ _ _ _ hl₁ (hs₁ ▸ hz k₁) hl₂ (hs₂ ▸ hz k₂) hl₃
      (hs₃ ▸ hz k₃) hl₁' (hs₁' ▸ hz k₁') hl₂' (hs₂' ▸ hz k₂') hl₃' (hs₃' ▸ hz k₃')))).elim
  · obtain ⟨a, b, hab, hba, hXa, hXb, hint, hYw⟩ := hC
    exact isPlanar_of_segment hs ρ hρ L hlab hblock ⟨ky, hky⟩ hab hba hXa hXb hint hYw

end GraphPuzzles.Planarity
