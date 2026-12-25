module

public import GraphPuzzles.EvenCycles.AlgoStepCap2
public import Mathlib.Data.List.TakeWhile

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 7: cutting `L_2` into arcs and putting the arcs back

`cut ys l` cuts a list of steps after its first step before the next active name (an element of
`ys`). In §6 the cycle `L_2(A)`, rotated to start at `x_{e_a}`, is cut at its active names into
two or three arcs; suppressing the names `x_c` inside the arcs (`SCycle.suppress`, Cap5
`suppress_L2`) gives the digon `D_L` (`|A| = 2`) or the triangle `T_w` (`|A| = 3`). The
restoration (`restore2`, `restore3`) puts the arcs back by `replOut` (`HasECD.subdivide`), one
arc after the other.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles

open scoped BigOperators

/-! ### Cutting -/

theorem cut_cons (ys : List ℕ) (h : ℕ × F₂) (R : List (ℕ × F₂)) :
    cut ys (h :: R) = (h :: R.takeWhile (notAct ys), R.dropWhile (notAct ys)) := rfl

theorem cut_append (ys : List ℕ) (h : ℕ × F₂) (R : List (ℕ × F₂)) :
    (cut ys (h :: R)).1 ++ (cut ys (h :: R)).2 = h :: R := by
  rw [cut_cons]
  simp only [List.cons_append, List.takeWhile_append_dropWhile]

theorem cut_tail_notAct (ys : List ℕ) (R : List (ℕ × F₂)) :
    ∀ p ∈ R.takeWhile (notAct ys), p.1 ∉ ys := by
  intro p hp
  have := List.mem_takeWhile_imp hp
  simpa [notAct] using this

/-- **The second part of a cut starts at an active name**, if one occurs after the first step. -/
theorem cut_snd (ys : List ℕ) (h : ℕ × F₂) (R : List (ℕ × F₂)) {y : ℕ} (hy : y ∈ ys)
    (hyR : y ∈ R.map Prod.fst) :
    ∃ p d, (cut ys (h :: R)).2 = p :: d ∧ p.1 ∈ ys ∧ p ∈ R := by
  rw [cut_cons]
  simp only
  rcases hd : R.dropWhile (notAct ys) with _ | ⟨p, d⟩
  · exfalso
    rw [List.dropWhile_eq_nil_iff] at hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hyR
    have := hd q hq
    simp [notAct, hy] at this
  · refine ⟨p, d, rfl, ?_, ?_⟩
    · have := List.head_dropWhile_not (notAct ys) (l := R) (by rw [hd]; simp)
      simp only [hd, List.head_cons, notAct] at this
      simpa using this
    · have : p ∈ R.dropWhile (notAct ys) := by rw [hd]; simp
      exact (List.dropWhile_sublist _).subset this

/-- The first cut, with its pieces. -/
theorem cut_first {ys : List ℕ} {y₀ y : ℕ} {σ₀ : F₂} {R : List (ℕ × F₂)}
    (hnd : (((y₀, σ₀) :: R).map Prod.fst).Nodup) (hy : y ∈ ys) (hyR : y ∈ R.map Prod.fst) :
    ∃ p d, cut ys ((y₀, σ₀) :: R) = ((y₀, σ₀) :: R.takeWhile (notAct ys), p :: d) ∧
      p.1 ∈ ys ∧ p.1 ≠ y₀ ∧ R = R.takeWhile (notAct ys) ++ p :: d ∧
      (∀ v ∈ (R.takeWhile (notAct ys)).map Prod.fst, v ∉ ys) := by
  obtain ⟨p, d, hd, hp1, hpR⟩ := cut_snd ys (y₀, σ₀) R hy hyR
  have hd' : R.dropWhile (notAct ys) = p :: d := by rw [cut_cons] at hd; exact hd
  refine ⟨p, d, by rw [cut_cons, hd'], hp1, ?_, ?_, ?_⟩
  · intro h
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact hnd.1 (h ▸ List.mem_map_of_mem hpR)
  · rw [← hd']; exact (List.takeWhile_append_dropWhile).symm
  · intro v hv
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    exact cut_tail_notAct ys R q hq

/-- **Two active names**: the cut gives the two arcs. -/
theorem cut_two {ys : List ℕ} {y₀ y' : ℕ} {σ₀ : F₂} {R : List (ℕ × F₂)}
    (hnd : (((y₀, σ₀) :: R).map Prod.fst).Nodup) (hy' : y' ∈ ys) (hne : y' ≠ y₀)
    (hy'l : y' ∈ ((y₀, σ₀) :: R).map Prod.fst) (hys : ∀ y ∈ ys, y = y₀ ∨ y = y') :
    ∃ σ₁ c r, cut ys ((y₀, σ₀) :: R) = ((y₀, σ₀) :: c, (y', σ₁) :: r) ∧
      (∀ v ∈ c.map Prod.fst ++ r.map Prod.fst, v ∉ ys) ∧
      (y₀, σ₀) :: R = (y₀, σ₀) :: c ++ (y', σ₁) :: r := by
  have hy'R : y' ∈ R.map Prod.fst := by
    simp only [List.map_cons, List.mem_cons] at hy'l
    exact hy'l.resolve_left hne
  obtain ⟨p, d, hcut, hp1, hp0, hR, hc⟩ := cut_first hnd hy' hy'R
  have hp : p = (y', p.2) := Prod.ext ((hys _ hp1).resolve_left hp0) rfl
  rw [hp] at hcut hR
  refine ⟨p.2, _, d, hcut, ?_, by
    conv_lhs => rw [hR]
    rfl⟩
  have hnd' := hnd
  rw [hR] at hnd'
  simp only [List.map_cons, List.map_append, List.nodup_cons, List.mem_append, List.mem_cons,
    not_or, List.nodup_append] at hnd'
  intro v hv hvy
  rcases List.mem_append.mp hv with hv | hv
  · exact hc v hv hvy
  · rcases hys v hvy with rfl | rfl
    · exact hnd'.1.2.2 hv
    · exact hnd'.2.2.1.1 hv

/-- **Three active names**: the two cuts give the three arcs. -/
theorem cut_three {ys : List ℕ} {y₀ yb yc : ℕ} {σ₀ : F₂} {R : List (ℕ × F₂)}
    (hnd : (((y₀, σ₀) :: R).map Prod.fst).Nodup) (hyb : yb ∈ ys) (hyc : yc ∈ ys)
    (hb0 : yb ≠ y₀) (hc0 : yc ≠ y₀) (hbc : yb ≠ yc)
    (hybl : yb ∈ ((y₀, σ₀) :: R).map Prod.fst) (hycl : yc ∈ ((y₀, σ₀) :: R).map Prod.fst)
    (hys : ∀ y ∈ ys, y = y₀ ∨ y = yb ∨ y = yc) :
    ∃ y₁ y₂ σ₁ σ₂ c₁ c₂ c₃,
      cut ys ((y₀, σ₀) :: R) = ((y₀, σ₀) :: c₁, (y₁, σ₁) :: (c₂ ++ (y₂, σ₂) :: c₃)) ∧
      cut ys ((y₁, σ₁) :: (c₂ ++ (y₂, σ₂) :: c₃)) = ((y₁, σ₁) :: c₂, (y₂, σ₂) :: c₃) ∧
      ((y₁ = yb ∧ y₂ = yc) ∨ (y₁ = yc ∧ y₂ = yb)) ∧
      (∀ v ∈ c₁.map Prod.fst ++ c₂.map Prod.fst ++ c₃.map Prod.fst, v ∉ ys) ∧
      (y₀, σ₀) :: R = (y₀, σ₀) :: c₁ ++ (y₁, σ₁) :: c₂ ++ (y₂, σ₂) :: c₃ := by
  have hybR : yb ∈ R.map Prod.fst := by
    simp only [List.map_cons, List.mem_cons] at hybl
    exact hybl.resolve_left hb0
  have hycR : yc ∈ R.map Prod.fst := by
    simp only [List.map_cons, List.mem_cons] at hycl
    exact hycl.resolve_left hc0
  obtain ⟨p, d, hcut, hp1, hp0, hR, hc₁⟩ := cut_first hnd hyb hybR
  set c₁ := R.takeWhile (notAct ys)
  -- the other active name
  obtain ⟨y', hy'ys, hy'p, hy'0, hboth⟩ : ∃ y', y' ∈ ys ∧ y' ≠ p.1 ∧ y' ≠ y₀ ∧
      ((p.1 = yb ∧ y' = yc) ∨ (p.1 = yc ∧ y' = yb)) := by
    rcases hys _ hp1 with h | h | h
    · exact absurd h hp0
    · exact ⟨yc, hyc, by rw [h]; exact hbc.symm, hc0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨yb, hyb, by rw [h]; exact hbc, hb0, Or.inr ⟨h, rfl⟩⟩
  have hy'R : y' ∈ R.map Prod.fst := by
    rcases hboth with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have hy'd : y' ∈ d.map Prod.fst := by
    rw [hR, List.map_append, List.mem_append] at hy'R
    rcases hy'R with h | h
    · exact absurd hy'ys (hc₁ _ h)
    · simp only [List.map_cons, List.mem_cons] at h
      exact h.resolve_left hy'p
  have hnd2 : ((p :: d).map Prod.fst).Nodup := by
    have := hnd
    rw [hR] at this
    simp only [List.map_cons, List.map_append, List.nodup_cons, List.nodup_append] at this
    simpa only [List.map_cons, List.nodup_cons] using this.2.2.1
  have hy0d : y₀ ∉ d.map Prod.fst := by
    have := hnd
    rw [hR] at this
    simp only [List.map_cons, List.map_append, List.nodup_cons, List.mem_append, List.mem_cons,
      not_or] at this
    exact this.1.2.2
  obtain ⟨p', d', hcut2, hp'1, hp'p, hd, hc₂⟩ := cut_first (y₀ := p.1) (σ₀ := p.2) hnd2 hy'ys hy'd
  set c₂ := d.takeWhile (notAct ys)
  have hp'R : p'.1 ∈ d.map Prod.fst := by
    rw [hd]; simp
  have hp' : p' = (y', p'.2) := by
    refine Prod.ext ?_ rfl
    rcases hys _ hp'1 with h | h | h
    · exact absurd (h ▸ hp'R) hy0d
    · rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h.trans h1.symm) hp'p
      · exact h.trans h2.symm
    · rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h.trans h2.symm
      · exact absurd (h.trans h1.symm) hp'p
  rw [hp'] at hcut2 hd
  have hpe : p = (p.1, p.2) := rfl
  refine ⟨p.1, y', p.2, p'.2, c₁, c₂, d', ?_, ?_, hboth, ?_, ?_⟩
  · rw [hcut, hd]
  · rw [← hd, ← hpe]; exact hcut2
  · intro v hv hvy
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact hc₁ v hv hvy
    · exact hc₂ v hv hvy
    · -- `v` is in the last arc
      have hnd3 := hnd2
      rw [hd] at hnd3
      simp only [List.map_cons, List.map_append, List.nodup_cons, List.mem_append, List.mem_cons,
        not_or, List.nodup_append] at hnd3
      have hvd : v ∈ d.map Prod.fst := by rw [hd]; simp [hv]
      rcases hys v hvy with rfl | h | h
      · exact hy0d hvd
      · rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnd3.1.2.2 (h.trans h1.symm ▸ hv)
        · exact hnd3.2.2.1.1 (h.trans h2.symm ▸ hv)
      · rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hnd3.2.2.1.1 (h.trans h2.symm ▸ hv)
        · exact hnd3.1.2.2 (h.trans h1.symm ▸ hv)
  · rw [hR, hd, ← hpe]; simp

/-! ### Names of paths -/

theorem vmem_pathEdges {v : ℕ} {P : List (ℕ × F₂)} {z : ℕ}
    (h : VMem v (pathEdges P z : SGraph ℕ)) : v ∈ P.map Prod.fst ∨ v = z := by
  induction P with
  | nil => simp at h
  | cons p P ih =>
    rw [pathEdges_cons, ← Multiset.cons_coe, vmem_cons] at h
    rcases h with h | h
    · rcases Sym2.mem_iff.mp h with rfl | rfl
      · exact Or.inl (by simp)
      · cases P with
        | nil => exact Or.inr rfl
        | cons p' P => exact Or.inl (by simp)
    · rcases ih h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h

theorem firstOr_cons' (p : ℕ × F₂) (l : List (ℕ × F₂)) (z : ℕ) : firstOr (p :: l) z = p.1 := rfl

/-! ### Putting the arcs back -/

section Restore

variable {H₀ : SGraph ℕ}

/-- **One arc**: the edge `(s(a, b), σ(P))` replaced by the path `P = (a, σ) :: c` to `b`. -/
theorem repl1 {o : Out} {a b : ℕ} {σ : F₂} {c : List (ℕ × F₂)} {R : SGraph ℕ}
    (h : OutECD ((s(a, b), par ((a, σ) :: c)) ::ₘ R) o) (hn : ((a, σ) :: c |>.map Prod.fst).Nodup)
    (hb : ∀ v ∈ c.map Prod.fst, v ≠ b) (hR : ∀ v ∈ c.map Prod.fst, ¬ VMem v R) :
    OutECD ((pathEdges ((a, σ) :: c) b : SGraph ℕ) + R)
      (replOut a b (par ((a, σ) :: c)) ((a, σ) :: c) o) := by
  simp only [List.map_cons, List.nodup_cons] at hn
  refine h.repl (by simp) rfl (by simpa using hn.2) ?_ rfl
  intro v hv
  simp only [List.map_cons, List.tail_cons] at hv
  rw [vmem_cons, Sym2.mem_iff]
  rintro ((h | h) | h)
  · exact hn.1 (h ▸ hv)
  · exact hb v hv h
  · exact hR v hv h

theorem not_vmem_path_add {v : ℕ} {P : List (ℕ × F₂)} {z : ℕ} {R : SGraph ℕ}
    (h1 : v ∉ P.map Prod.fst) (h2 : v ≠ z) (h3 : ¬ VMem v R) :
    ¬ VMem v ((pathEdges P z : SGraph ℕ) + R) := by
  rw [vmem_add]
  rintro (h | h)
  · rcases vmem_pathEdges h with h | h
    · exact h1 h
    · exact h2 h
  · exact h3 h

/-- **Two arcs** (`|A| = 2`): from a decomposition of `D_L + H₀` to one of `L_2 + H₀`. -/
theorem restore2 {o : Out} {y₀ y₁ : ℕ} {σ₀ σ₁ : F₂} {c r : List (ℕ × F₂)}
    (hnd : ((((y₀, σ₀) :: c) ++ (y₁, σ₁) :: r).map Prod.fst).Nodup)
    (hfr : ∀ v ∈ c.map Prod.fst ++ r.map Prod.fst, ¬ VMem v H₀)
    (h : OutECD (digon y₀ y₁ (par ((y₀, σ₀) :: c)) (par ((y₁, σ₁) :: r)) + H₀) o) :
    OutECD ((pathEdges ((y₁, σ₁) :: r) y₀ : SGraph ℕ) +
        ((pathEdges ((y₀, σ₀) :: c) y₁ : SGraph ℕ) + H₀))
      (replAll [(y₀, y₁, par ((y₀, σ₀) :: c), (y₀, σ₀) :: c),
        (y₁, y₀, par ((y₁, σ₁) :: r), (y₁, σ₁) :: r)] o) := by
  rw [List.map_append, List.nodup_append] at hnd
  obtain ⟨hn1, hn2, hdisj⟩ := hnd
  have hn1' := hn1
  have hn2' := hn2
  simp only [List.map_cons, List.nodup_cons] at hn1' hn2'
  simp only [List.mem_append] at hfr
  have e1 : digon y₀ y₁ (par ((y₀, σ₀) :: c)) (par ((y₁, σ₁) :: r)) + H₀ =
      (s(y₀, y₁), par ((y₀, σ₀) :: c)) ::ₘ ((s(y₀, y₁), par ((y₁, σ₁) :: r)) ::ₘ H₀) := by
    simp [digon]
  have h1 := repl1 (h.congr e1) hn1
    (fun v hv ↦ hdisj v (by simp [hv]) y₁ (by simp))
    (fun v hv ↦ by
      rw [vmem_cons, Sym2.mem_iff]
      rintro ((h | h) | h)
      · exact hn1'.1 (h ▸ hv)
      · exact hdisj v (by simp [hv]) y₁ (by simp) h
      · exact hfr v (Or.inl hv) h)
  have e2 : (pathEdges ((y₀, σ₀) :: c) y₁ : SGraph ℕ) +
      ((s(y₀, y₁), par ((y₁, σ₁) :: r)) ::ₘ H₀) =
      (s(y₁, y₀), par ((y₁, σ₁) :: r)) ::ₘ ((pathEdges ((y₀, σ₀) :: c) y₁ : SGraph ℕ) + H₀) := by
    rw [Multiset.add_cons, Sym2.eq_swap]
  exact repl1 (h1.congr e2) hn2
    (fun v hv ↦ fun h ↦ hdisj y₀ (by simp) v (by simp [hv]) h.symm)
    (fun v hv ↦ not_vmem_path_add (fun h ↦ hdisj v h v (by simp [hv]) rfl)
      (fun h : v = y₁ ↦ hn2'.1 (h ▸ hv)) (hfr v (Or.inr hv)))

/-- **Three arcs** (`|A| = 3`): from a decomposition of `T_w + H₀` to one of `L_2 + H₀`. -/
theorem restore3 {o : Out} {y₀ y₁ y₂ : ℕ} {σ₀ σ₁ σ₂ : F₂} {c₁ c₂ c₃ : List (ℕ × F₂)}
    (hnd : ((((y₀, σ₀) :: c₁) ++ ((y₁, σ₁) :: c₂) ++ (y₂, σ₂) :: c₃).map Prod.fst).Nodup)
    (hfr : ∀ v ∈ c₁.map Prod.fst ++ c₂.map Prod.fst ++ c₃.map Prod.fst, ¬ VMem v H₀)
    (h : OutECD ((s(y₁, y₂), par ((y₁, σ₁) :: c₂)) ::ₘ (s(y₀, y₂), par ((y₂, σ₂) :: c₃)) ::ₘ
      (s(y₀, y₁), par ((y₀, σ₀) :: c₁)) ::ₘ 0 + H₀) o) :
    OutECD ((pathEdges ((y₂, σ₂) :: c₃) y₀ : SGraph ℕ) +
        ((pathEdges ((y₁, σ₁) :: c₂) y₂ : SGraph ℕ) +
          ((pathEdges ((y₀, σ₀) :: c₁) y₁ : SGraph ℕ) + H₀)))
      (replAll [(y₀, y₁, par ((y₀, σ₀) :: c₁), (y₀, σ₀) :: c₁),
        (y₁, y₂, par ((y₁, σ₁) :: c₂), (y₁, σ₁) :: c₂),
        (y₂, y₀, par ((y₂, σ₂) :: c₃), (y₂, σ₂) :: c₃)] o) := by
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨hn1, hn2, d12⟩, hn3, d3⟩ := hnd
  have d13 : ∀ a ∈ ((y₀, σ₀) :: c₁).map Prod.fst, ∀ b ∈ ((y₂, σ₂) :: c₃).map Prod.fst, a ≠ b :=
    fun a ha b hb ↦ d3 a (List.mem_append_left _ ha) b hb
  have d23 : ∀ a ∈ ((y₁, σ₁) :: c₂).map Prod.fst, ∀ b ∈ ((y₂, σ₂) :: c₃).map Prod.fst, a ≠ b :=
    fun a ha b hb ↦ d3 a (List.mem_append_right _ ha) b hb
  have hn1' := hn1
  have hn2' := hn2
  have hn3' := hn3
  simp only [List.map_cons, List.nodup_cons] at hn1' hn2' hn3'
  simp only [List.mem_append] at hfr
  -- the edge `y₀ y₁`
  have e1 : (s(y₁, y₂), par ((y₁, σ₁) :: c₂)) ::ₘ (s(y₀, y₂), par ((y₂, σ₂) :: c₃)) ::ₘ
      (s(y₀, y₁), par ((y₀, σ₀) :: c₁)) ::ₘ 0 + H₀ =
      (s(y₀, y₁), par ((y₀, σ₀) :: c₁)) ::ₘ ((s(y₁, y₂), par ((y₁, σ₁) :: c₂)) ::ₘ
        (s(y₀, y₂), par ((y₂, σ₂) :: c₃)) ::ₘ H₀) := by
    simp only [Multiset.cons_add, zero_add]
    rw [Multiset.cons_swap _ (s(y₀, y₁), _), Multiset.cons_swap (s(y₁, y₂), _) (s(y₀, y₁), _)]
  have h1 := repl1 (h.congr e1) hn1
    (fun v hv ↦ d12 v (by simp [hv]) y₁ (by simp))
    (fun v hv ↦ by
      rw [vmem_cons, vmem_cons, Sym2.mem_iff, Sym2.mem_iff]
      rintro ((h | h) | (h | h) | h)
      · exact d12 v (by simp [hv]) y₁ (by simp) h
      · exact d13 v (by simp [hv]) y₂ (by simp) h
      · exact hn1'.1 (h ▸ hv)
      · exact d13 v (by simp [hv]) y₂ (by simp) h
      · exact hfr v (Or.inl (Or.inl hv)) h)
  -- the edge `y₁ y₂`
  have e2 : (pathEdges ((y₀, σ₀) :: c₁) y₁ : SGraph ℕ) + ((s(y₁, y₂), par ((y₁, σ₁) :: c₂)) ::ₘ
      (s(y₀, y₂), par ((y₂, σ₂) :: c₃)) ::ₘ H₀) =
      (s(y₁, y₂), par ((y₁, σ₁) :: c₂)) ::ₘ ((s(y₀, y₂), par ((y₂, σ₂) :: c₃)) ::ₘ
        ((pathEdges ((y₀, σ₀) :: c₁) y₁ : SGraph ℕ) + H₀)) := by
    rw [Multiset.add_cons, Multiset.add_cons]
  have h2 := repl1 (h1.congr e2) hn2
    (fun v hv ↦ d23 v (by simp [hv]) y₂ (by simp))
    (fun v hv ↦ by
      rw [vmem_cons, Sym2.mem_iff]
      rintro ((h | h) | h)
      · exact d12 y₀ (by simp) v (by simp [hv]) h.symm
      · exact d23 v (by simp [hv]) y₂ (by simp) h
      · exact not_vmem_path_add (fun h' ↦ d12 v h' v (by simp [hv]) rfl)
          (fun h' : v = y₁ ↦ hn2'.1 (h' ▸ hv)) (hfr v (Or.inl (Or.inr hv))) h)
  -- the edge `y₂ y₀`
  have e3 : (pathEdges ((y₁, σ₁) :: c₂) y₂ : SGraph ℕ) + ((s(y₀, y₂), par ((y₂, σ₂) :: c₃)) ::ₘ
      ((pathEdges ((y₀, σ₀) :: c₁) y₁ : SGraph ℕ) + H₀)) =
      (s(y₂, y₀), par ((y₂, σ₂) :: c₃)) ::ₘ ((pathEdges ((y₁, σ₁) :: c₂) y₂ : SGraph ℕ) +
        ((pathEdges ((y₀, σ₀) :: c₁) y₁ : SGraph ℕ) + H₀)) := by
    rw [Multiset.add_cons, Sym2.eq_swap]
  exact repl1 (h2.congr e3) hn3
    (fun v hv ↦ fun h ↦ d13 y₀ (by simp) v (by simp [hv]) h.symm)
    (fun v hv ↦ not_vmem_path_add (fun h' ↦ d23 v h' v (by simp [hv]) rfl)
      (fun h' : v = y₂ ↦ hn3'.1 (h' ▸ hv))
      (not_vmem_path_add (fun h' ↦ d13 v h' v (by simp [hv]) rfl)
        (fun h' : v = y₁ ↦ d23 y₁ (by simp) v (by simp [hv]) h'.symm) (hfr v (Or.inr hv))))

end Restore

/-! ### Case 1 -/

/-- **Case 1** (Lemma 2.3 for the digon `D_L` and the triangle `T_u`): the two cycles of
`pre1`. -/
theorem outECD_pre1 {xa xb xk : ℕ} (hab : xa ≠ xb) (hak : xa ≠ xk) (hbk : xb ≠ xk)
    {s t τa τb τk : F₂} (hst : s + t = 1) (hz : τk + τb + τa = 1) :
    OutECD (digon xa xb s t + ((s(xa, xb), τk) ::ₘ (s(xa, xk), τb) ::ₘ (s(xk, xb), τa) ::ₘ 0))
      (pre1 xa xb xk s t τa τb τk) := by
  have hn2 : ∀ u v : F₂, ([(xa, u), (xb, v)].map Prod.fst).Nodup := fun _ _ ↦ by simp [hab]
  have hn3 : ∀ u v w : F₂, ([(xa, u), (xb, v), (xk, w)].map Prod.fst).Nodup := fun _ _ _ ↦ by
    simp [hab, hak, hbk]
  unfold pre1
  split_ifs with h
  · have := outECD_pair ⟨[(xa, s), (xb, τk)], by simp, hn2 _ _⟩
      ⟨[(xa, t), (xb, τa), (xk, τb)], by simp, hn3 _ _ _⟩
      (by simpa [SCycle.parity] using h)
      (by
        simp only [SCycle.parity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        linear_combination (norm := f2norm) hst + hz + h)
    refine this.congr ?_
    simp only [SCycle.edges, cycEdges, pathEdges_cons, firstOr_cons, firstOr_nil, pathEdges_nil,
      digon]
    rw [Sym2.eq_swap (a := xb) (b := xa), Sym2.eq_swap (a := xb) (b := xk),
      Sym2.eq_swap (a := xk) (b := xa)]
    mabel
  · have h1 := F₂_eq_add_one_of_ne _ _ h
    rw [zero_add] at h1
    have := outECD_pair ⟨[(xa, t), (xb, τk)], by simp, hn2 _ _⟩
      ⟨[(xa, s), (xb, τa), (xk, τb)], by simp, hn3 _ _ _⟩
      (by
        simp only [SCycle.parity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        linear_combination (norm := f2norm) hst + h1)
      (by
        simp only [SCycle.parity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        linear_combination (norm := f2norm) hz + h1)
    refine this.congr ?_
    simp only [SCycle.edges, cycEdges, pathEdges_cons, firstOr_cons, firstOr_nil, pathEdges_nil,
      digon]
    rw [Sym2.eq_swap (a := xb) (b := xa), Sym2.eq_swap (a := xb) (b := xk),
      Sym2.eq_swap (a := xk) (b := xa)]
    mabel

end GraphPuzzles.EvenCycles.Algo.StepCap
