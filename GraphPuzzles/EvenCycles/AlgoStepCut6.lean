module

public import GraphPuzzles.EvenCycles.AlgoStepCut5
public import GraphPuzzles.EvenCycles.Transfer

@[expose] public section

/-!
# Lemma 3.1 step, part 6: the two paths through a part

* `openAt l x y t`: the rest of the cycle with steps `l` through the edge `xy` of sign `t`, as a
  path from `x` to `y` (`SCycle.exists_path`, with the rotation and the reversal computed);
* `pickE e o`: the first cycle of `o` through the edge `e`, and the others;
* `Track R A B P₁ P₂ rest`: `R` is the union of two `A`–`B` paths `P₁`, `P₂` and of the even
  cycles `rest` (the explicit form of `TwoTrack`);
* `ext1`, `ext0`: the paths `P_{i,1}, P_{i,2}` of the proof of Lemma 3.1 read off from an
  even-cycle decomposition of `H_i + f_i` (the mark `f_i` is one odd digon if `s_i = 1`, two
  odd digons through the middle vertex `w` if `s_i = 0`), as in `TwoTrack.of_chain`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles

open scoped BigOperators

/-! ### Opening a cycle at an edge -/

/-- The first split `l = l₁ ++ p :: l₂` at which the walk `l` (ending at `z`) traverses `e`. -/
def findSplit (z : ℕ) (e : SEdge ℕ) :
    List (ℕ × F₂) → Option (List (ℕ × F₂) × (ℕ × F₂) × List (ℕ × F₂))
  | [] => none
  | p :: l₂ =>
    if (s(p.1, firstOr l₂ z), p.2) = e then some ([], p, l₂)
    else (findSplit z e l₂).map fun q => (p :: q.1, q.2.1, q.2.2)

theorem findSplit_some {z : ℕ} {e : SEdge ℕ} :
    ∀ {l : List (ℕ × F₂)} {l₁ : List (ℕ × F₂)} {p : ℕ × F₂} {l₂ : List (ℕ × F₂)},
      findSplit z e l = some (l₁, p, l₂) → l = l₁ ++ p :: l₂ ∧ (s(p.1, firstOr l₂ z), p.2) = e
  | [], _, _, _, h => by simp [findSplit] at h
  | q :: l, l₁, p, l₂, h => by
    unfold findSplit at h
    split_ifs at h with he
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, he⟩
    · obtain ⟨⟨l₁', p', l₂'⟩, h', he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl, rfl⟩ := he'
      obtain ⟨h1, h2⟩ := findSplit_some h'
      exact ⟨by rw [h1]; rfl, h2⟩

theorem findSplit_isSome {z : ℕ} {e : SEdge ℕ} :
    ∀ {l : List (ℕ × F₂)}, e ∈ pathEdges l z → (findSplit z e l).isSome
  | [], h => by simp at h
  | q :: l, h => by
    unfold findSplit
    split_ifs with he
    · rfl
    · rw [pathEdges_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm he
      · rw [Option.isSome_map]; exact findSplit_isSome h

/-- **The rest of a cycle through the edge `xy` of sign `t`, as a path from `x` to `y`.** -/
def openAt (l : List (ℕ × F₂)) (x y : ℕ) (t : F₂) : List (ℕ × F₂) :=
  match l with
  | [] => []
  | p₀ :: _ =>
    match findSplit p₀.1 (s(x, y), t) l with
    | none => []
    | some (l₁, p, l₂) => if p.1 = y then l₂ ++ l₁ else revPath (l₂ ++ l₁) p.1

theorem firstOr_of_ne_nil {l : List (ℕ × F₂)} (hl : l ≠ []) (z z' : ℕ) :
    firstOr l z = firstOr l z' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

/-- **Specification of `openAt`** (`SCycle.exists_path`). -/
theorem openAt_spec (c : SCycle ℕ) {x y : ℕ} {t : F₂} (hxy : x ≠ y)
    (he : (s(x, y), t) ∈ c.edges) :
    openAt c.steps x y t ≠ [] ∧ firstOr (openAt c.steps x y t) y = x ∧
      c.edges = (s(x, y), t) ::ₘ (pathEdges (openAt c.steps x y t) y : Multiset _) ∧
      (y :: (openAt c.steps x y t).map Prod.fst).Nodup ∧
      (∀ v, v ∈ c.verts ↔ v = y ∨ v ∈ (openAt c.steps x y t).map Prod.fst) ∧
      c.parity = t + ((openAt c.steps x y t).map Prod.snd).sum := by
  obtain ⟨l, h2, hnd⟩ := c
  cases l with
  | nil => simp at h2
  | cons p₀ r₀ =>
    simp only [SCycle.edges, SCycle.verts, SCycle.parity] at he ⊢
    have he' : (s(x, y), t) ∈ pathEdges (p₀ :: r₀) p₀.1 := Multiset.mem_coe.mp he
    obtain ⟨⟨l₁, p, l₂⟩, hs⟩ := Option.isSome_iff_exists.mp (findSplit_isSome he')
    obtain ⟨hl, hpe⟩ := findSplit_some hs
    simp only [openAt, hs]
    set m := l₂ ++ l₁ with hm
    have hmne : m ≠ [] := by
      intro h
      simp only [hm, List.append_eq_nil_iff] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.nil_append] at hl
      rw [hl] at h2; simp at h2
    -- the rotated cycle `p :: m`
    have hz : firstOr l₁ p.1 = p₀.1 := by
      cases l₁ with
      | nil => simp only [List.nil_append, List.cons.injEq] at hl; rw [← hl.1]; rfl
      | cons r l₁ => simp only [List.cons_append, List.cons.injEq] at hl; rw [hl.1]; rfl
    have hf : firstOr m p.1 = firstOr l₂ p₀.1 := by rw [hm, firstOr_append, hz]
    have hE : (cycEdges (p₀ :: r₀) : Multiset (SEdge ℕ)) =
        (s(x, y), t) ::ₘ (pathEdges m p.1 : Multiset _) := by
      rw [hl]
      have := cycEdges_append_perm l₁ (p :: l₂)
      rw [Multiset.coe_eq_coe.mpr this, List.cons_append, cycEdges_eq _ p.1, firstOr_cons,
        pathEdges_cons, hf, hpe]
      rfl
    have hV : ((p₀ :: r₀).map Prod.fst).Perm (p.1 :: m.map Prod.fst) := by
      rw [hl, List.map_append, hm, List.map_append, List.map_cons]
      exact List.perm_append_comm.trans (by simp)
    have hP : ((p₀ :: r₀).map Prod.snd).sum = p.2 + (m.map Prod.snd).sum := by
      rw [hl, hm]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      abel
    have hnd' : (p.1 :: m.map Prod.fst).Nodup := hV.nodup_iff.mp hnd
    have hpt : p.2 = t := (Prod.mk.inj hpe).2
    have hs2 : s(p.1, firstOr m p.1) = s(x, y) := by rw [hf]; exact (Prod.mk.inj hpe).1
    obtain ⟨q, m', hq⟩ := List.exists_cons_of_ne_nil hmne
    have hfq : firstOr m p.1 = q.1 := by rw [hq]; rfl
    split_ifs with hpy
    · -- `p` is at `y`, the path is `m`
      have hx : firstOr m p.1 = x := by
        rcases Sym2.eq_iff.mp hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h1.symm.trans hpy) hxy
        · exact h2
      refine ⟨hmne, by rw [firstOr_of_ne_nil hmne y p.1, hx], ?_, by rw [← hpy]; exact hnd', ?_, ?_⟩
      · rw [hE, hpy]
      · intro v; rw [hV.mem_iff, ← hpy]; simp
      · rw [hP, hpt]
    · -- `p` is at `x`, the path is `m` reversed
      have hpx : p.1 = x ∧ firstOr m p.1 = y := by
        rcases Sym2.eq_iff.mp hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd h1 hpy
      have hQv : ((revPath m p.1).map Prod.fst).Perm (p.1 :: (m.map Prod.fst).tail) :=
        revPath_verts_perm m p.1 hmne
      have hyq : y = q.1 := hpx.2.symm.trans hfq
      have hmv : m.map Prod.fst = q.1 :: m'.map Prod.fst := by rw [hq]; rfl
      have hperm : (y :: (revPath m p.1).map Prod.fst).Perm (p.1 :: m.map Prod.fst) := by
        refine (hQv.cons y).trans ?_
        rw [hmv, List.tail_cons, hyq]
        exact List.Perm.swap _ _ _
      refine ⟨fun h => hmne (by simpa [length_revPath] using congrArg List.length h),
        by rw [firstOr_revPath m p.1 hmne, hpx.1], ?_, hperm.nodup_iff.mpr hnd', ?_, ?_⟩
      · rw [hE]
        congr 1
        have hp := pathEdges_revPath_perm m p.1
        rw [firstOr_of_ne_nil hmne _ p.1, hpx.2] at hp
        exact (Multiset.coe_eq_coe.mpr hp).symm
      · intro v; rw [hV.mem_iff, ← hperm.mem_iff]; simp
      · rw [hP, hpt, map_snd_revPath_sum]

/-! ### Picking a cycle through an edge -/

/-- The first cycle (step list) of `o` through `e`, and the others. -/
def pickE (e : SEdge ℕ) : List (List (ℕ × F₂)) → Option (List (ℕ × F₂) × List (List (ℕ × F₂)))
  | [] => none
  | l :: o => if e ∈ cycEdges l then some (l, o) else (pickE e o).map fun q => (q.1, l :: q.2)

/-- The same on cycles. -/
def pickS (e : SEdge ℕ) : List (SCycle ℕ) → Option (SCycle ℕ × List (SCycle ℕ))
  | [] => none
  | c :: cs => if e ∈ cycEdges c.steps then some (c, cs) else (pickS e cs).map fun q => (q.1, c :: q.2)

theorem pickE_map (e : SEdge ℕ) :
    ∀ cs : List (SCycle ℕ), pickE e (cs.map SCycle.steps) =
      (pickS e cs).map fun q => (q.1.steps, q.2.map SCycle.steps)
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, pickE, pickS]
    split_ifs
    · rfl
    · rw [pickE_map e cs, Option.map_map, Option.map_map]; rfl

theorem pickS_some {e : SEdge ℕ} :
    ∀ {cs : List (SCycle ℕ)} {c : SCycle ℕ} {rs : List (SCycle ℕ)}, pickS e cs = some (c, rs) →
      cs.Perm (c :: rs) ∧ e ∈ c.edges
  | [], _, _, h => by simp [pickS] at h
  | d :: cs, c, rs, h => by
    unfold pickS at h
    split_ifs at h with he
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.Perm.refl _, he⟩
    · obtain ⟨⟨c', rs'⟩, h', he'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      obtain ⟨h1, h2⟩ := pickS_some h'
      exact ⟨(h1.cons d).trans (List.Perm.swap _ _ _), h2⟩

theorem pickS_isSome {e : SEdge ℕ} :
    ∀ {cs : List (SCycle ℕ)}, (∃ c ∈ cs, e ∈ c.edges) → (pickS e cs).isSome
  | [], h => by simp at h
  | d :: cs, ⟨c, hc, he⟩ => by
    unfold pickS
    split_ifs with hd
    · rfl
    · rw [Option.isSome_map]
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd he hd
      · exact pickS_isSome ⟨c, hc, he⟩

theorem pickS_exists {H : SGraph ℕ} {cs : List (SCycle ℕ)} (h : IsDecomp H cs) {e : SEdge ℕ}
    (he : e ∈ H) : ∃ c rs, pickS e cs = some (c, rs) := by
  obtain ⟨⟨c, rs⟩, hp⟩ := Option.isSome_iff_exists.mp (pickS_isSome (h.exists_mem he))
  exact ⟨c, rs, hp⟩

/-! ### Two paths and even cycles -/

/-- **Two `A`–`B` paths `P₁`, `P₂` and even cycles `rest` decompose `R`.** -/
structure Track (R : SGraph ℕ) (A B : ℕ) (P₁ P₂ : List (ℕ × F₂)) (rest : List (List (ℕ × F₂))) :
    Prop where
  ne₁ : P₁ ≠ []
  ne₂ : P₂ ≠ []
  hd₁ : firstOr P₁ B = A
  hd₂ : firstOr P₂ B = A
  nd₁ : (B :: P₁.map Prod.fst).Nodup
  nd₂ : (B :: P₂.map Prod.fst).Nodup
  cyc : ∃ rs : List (SCycle ℕ), rs.map SCycle.steps = rest ∧ (∀ c ∈ rs, c.parity = 0) ∧
    R = (pathEdges P₁ B : SGraph ℕ) + pathEdges P₂ B + (rs.map SCycle.edges).sum

theorem Track.swap {R : SGraph ℕ} {A B : ℕ} {P₁ P₂ : List (ℕ × F₂)} {rest : List (List (ℕ × F₂))}
    (h : Track R A B P₁ P₂ rest) : Track R A B P₂ P₁ rest := by
  obtain ⟨n1, n2, h1, h2, d1, d2, rs, hrs, hz, hR⟩ := h
  exact ⟨n2, n1, h2, h1, d2, d1, rs, hrs, hz, by rw [hR]; abel⟩

theorem sgn_pathEdges (l : List (ℕ × F₂)) (z : ℕ) :
    sgn (pathEdges l z : SGraph ℕ) = (l.map Prod.snd).sum := by
  simp only [sgn, Multiset.map_coe, Multiset.sum_coe, map_snd_pathEdges]

theorem Track.sgn {R : SGraph ℕ} {A B : ℕ} {P₁ P₂ : List (ℕ × F₂)} {rest : List (List (ℕ × F₂))}
    (h : Track R A B P₁ P₂ rest) :
    EvenCycles.sgn R = (P₁.map Prod.snd).sum + (P₂.map Prod.snd).sum := by
  obtain ⟨-, -, -, -, -, -, rs, -, hz, hR⟩ := h
  rw [hR, sgn_add, sgn_add, sgn_pathEdges, sgn_pathEdges, sgn_sum_edges]
  have : (rs.map SCycle.parity).sum = 0 := by
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hz c hc
  rw [this, add_zero]

theorem Track.verts₁ {R : SGraph ℕ} {A B : ℕ} {P₁ P₂ : List (ℕ × F₂)} {rest : List (List (ℕ × F₂))}
    (h : Track R A B P₁ P₂ rest) {v : ℕ} (hv : v ∈ P₁.map Prod.fst) : VMem v R := by
  obtain ⟨-, -, -, -, -, -, rs, -, -, hR⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hq
  refine ⟨(s(q.1, firstOr l₂ B), q.2), ?_, Sym2.mem_mk_left _ _⟩
  rw [hR]
  refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr ?_))))
  rw [hl, pathEdges_append]
  simp

theorem Track.verts₂ {R : SGraph ℕ} {A B : ℕ} {P₁ P₂ : List (ℕ × F₂)} {rest : List (List (ℕ × F₂))}
    (h : Track R A B P₁ P₂ rest) {v : ℕ} (hv : v ∈ P₂.map Prod.fst) : VMem v R :=
  h.swap.verts₁ hv

/-! ### The paths for `s_i = 1`: one odd digon -/

/-- Paths `P₁, P₂` from an even-cycle decomposition of `(AB, 0) + (AB, 1) + R`. -/
def ext1 (o : List (List (ℕ × F₂))) (A B : ℕ) :
    List (ℕ × F₂) × List (ℕ × F₂) × List (List (ℕ × F₂)) :=
  match pickE (s(A, B), 0) o with
  | none => ([], [], [])
  | some (c₁, o₁) =>
    match pickE (s(A, B), 1) o₁ with
    | none => ([], [], [])
    | some (c₂, o₂) => (openAt c₁ A B 0, openAt c₂ A B 1, o₂)

theorem pair_le {β : Type*} [DecidableEq β] {m : Multiset β} {x y : β} (hxy : x ≠ y)
    (hx : x ∈ m) (hy : y ∈ m) : x ::ₘ y ::ₘ 0 ≤ m := by
  rw [← Multiset.cons_erase hx]
  refine Multiset.cons_le_cons _ ?_
  exact Multiset.singleton_le.mpr ((Multiset.mem_erase_of_ne (Ne.symm hxy)).mpr hy)

theorem not_mem_of_odd_pair {c : SCycle ℕ} (hc : c.parity = 0) {A B : ℕ} {t : F₂}
    (h1 : (s(A, B), t) ∈ c.edges) : (s(A, B), t + 1) ∉ c.edges := by
  intro h2
  have hne : (s(A, B), t) ≠ (s(A, B), t + 1) := by
    intro e; have := (Prod.mk.inj e).2
    have : (0 : F₂) = 1 := by linear_combination (norm := f2norm) this
    exact absurd this (by decide)
  have := (c.eq_digon_of_two_parallel (pair_le hne h1 h2)).2
  rw [hc] at this
  have : (0 : F₂) = 1 := by linear_combination (norm := f2norm) this
  exact absurd this (by decide)

/-- **Specification of `ext1`.** -/
theorem ext1_spec {R : SGraph ℕ} {A B : ℕ} (hAB : A ≠ B) {cs : List (SCycle ℕ)}
    (h : IsECD ((s(A, B), 0) ::ₘ (s(A, B), 1) ::ₘ R) cs) :
    Track R A B (ext1 (cs.map SCycle.steps) A B).1 (ext1 (cs.map SCycle.steps) A B).2.1
      (ext1 (cs.map SCycle.steps) A B).2.2 := by
  obtain ⟨c₁, rs₁, hp₁⟩ := pickS_exists h.1 (Multiset.mem_cons_self _ _)
  obtain ⟨hperm₁, he₁⟩ := pickS_some hp₁
  have hz₁ : c₁.parity = 0 := h.2 c₁ (hperm₁.symm.subset (List.mem_cons_self))
  have hH₁ : (s(A, B), 0) ::ₘ (s(A, B), 1) ::ₘ R = c₁.edges + (rs₁.map SCycle.edges).sum := by
    rw [← h.1, (hperm₁.map SCycle.edges).sum_eq]; simp
  have hn₁ : (s(A, B), (1 : F₂)) ∉ c₁.edges := not_mem_of_odd_pair hz₁ he₁
  have hin : (s(A, B), (1 : F₂)) ∈ (rs₁.map SCycle.edges).sum := by
    have : (s(A, B), (1 : F₂)) ∈ c₁.edges + (rs₁.map SCycle.edges).sum := by
      rw [← hH₁]; simp
    rcases Multiset.mem_add.mp this with h' | h'
    · exact absurd h' hn₁
    · exact h'
  have hD₁ : IsDecomp (rs₁.map SCycle.edges).sum rs₁ := rfl
  obtain ⟨c₂, rs₂, hp₂⟩ := pickS_exists hD₁ hin
  obtain ⟨hperm₂, he₂⟩ := pickS_some hp₂
  have hz₂ : c₂.parity = 0 := h.2 c₂ (hperm₁.symm.subset (List.mem_cons_of_mem _
    (hperm₂.symm.subset List.mem_cons_self)))
  have hext : ext1 (cs.map SCycle.steps) A B =
      (openAt c₁.steps A B 0, openAt c₂.steps A B 1, rs₂.map SCycle.steps) := by
    unfold ext1
    rw [pickE_map, hp₁]
    simp only [Option.map_some]
    rw [pickE_map, hp₂]
    rfl
  rw [hext]
  obtain ⟨n1, f1, E1, d1, -, p1⟩ := openAt_spec c₁ hAB he₁
  obtain ⟨n2, f2, E2, d2, -, p2⟩ := openAt_spec c₂ hAB he₂
  refine ⟨n1, n2, f1, f2, d1, d2, rs₂, rfl, fun c hc => h.2 c (hperm₁.symm.subset
    (List.mem_cons_of_mem _ (hperm₂.symm.subset (List.mem_cons_of_mem _ hc)))), ?_⟩
  have hsum₁ : (rs₁.map SCycle.edges).sum = c₂.edges + (rs₂.map SCycle.edges).sum := by
    rw [(hperm₂.map SCycle.edges).sum_eq]; simp
  rw [hsum₁, E1, E2] at hH₁
  have : (s(A, B), (0 : F₂)) ::ₘ (s(A, B), (1 : F₂)) ::ₘ R =
      (s(A, B), (0 : F₂)) ::ₘ (s(A, B), (1 : F₂)) ::ₘ
        ((pathEdges (openAt c₁.steps A B 0) B : SGraph ℕ) + pathEdges (openAt c₂.steps A B 1) B +
          (rs₂.map SCycle.edges).sum) := by
    rw [hH₁]; mabel
  exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp this)

/-! ### The paths for `s_i = 0`: two odd digons through `w` -/

/-- Paths `P₁, P₂` from an even-cycle decomposition of `(Aw,0) + (Aw,1) + (wB,0) + (wB,1) + R`. -/
def ext0 (o : List (List (ℕ × F₂))) (A w : ℕ) :
    List (ℕ × F₂) × List (ℕ × F₂) × List (List (ℕ × F₂)) :=
  match pickE (s(A, w), 0) o with
  | none => ([], [], [])
  | some (c₁, o₁) =>
    match pickE (s(A, w), 1) o₁ with
    | none => ([], [], [])
    | some (c₂, o₂) => ((openAt c₁ A w 0).dropLast, (openAt c₂ A w 1).dropLast, o₂)

theorem filter_pair_add {β : Type*} {p : β → Prop} [DecidablePred p] {e₁ e₂ : β} (h1 : p e₁)
    (h2 : p e₂) (S : Multiset β) :
    (e₁ ::ₘ e₂ ::ₘ 0 + S).filter p = e₁ ::ₘ e₂ ::ₘ S.filter p := by
  rw [Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.filter_cons_of_pos _ h1,
    Multiset.filter_cons_of_pos _ h2]

/-- A cycle through `(Aw, x)` continues from `w` to `B`. -/
theorem lastStep {H : SGraph ℕ} {A w B : ℕ} (hAB : A ≠ B) (hAw : A ≠ w)
    (hw4 : ∀ e ∈ H, w ∈ e.1 → e.1 = s(A, w) ∨ e.1 = s(w, B)) {x : F₂}
    (hcnt : Multiset.count (s(A, w), x) H ≤ 1) {c : SCycle ℕ} (hz : c.parity = 0)
    (hle : c.edges ≤ H) (he : (s(A, w), x) ∈ c.edges) :
    ∃ y : F₂, (openAt c.steps A w x).dropLast ≠ [] ∧
      firstOr (openAt c.steps A w x).dropLast B = A ∧
      (B :: (openAt c.steps A w x).dropLast.map Prod.fst).Nodup ∧
      c.edges = (s(A, w), x) ::ₘ (s(B, w), y) ::ₘ
        (pathEdges (openAt c.steps A w x).dropLast B : Multiset _) ∧
      x + ((openAt c.steps A w x).dropLast.map Prod.snd).sum + y = 0 := by
  obtain ⟨hne, hf, hE, hnd, -, hpar⟩ := openAt_spec c hAw he
  set Q := openAt c.steps A w x
  set P := Q.dropLast
  set q := Q.getLast hne
  have hQ : Q = P ++ [q] := (List.dropLast_append_getLast hne).symm
  have hpe : pathEdges Q w = pathEdges P q.1 ++ [(s(q.1, w), q.2)] := by
    rw [hQ, pathEdges_append]; rfl
  have hfP : firstOr P q.1 = A := by rw [← hf, hQ, firstOr_append]; rfl
  have hndQ : (w :: (P.map Prod.fst ++ [q.1])).Nodup := by
    have : Q.map Prod.fst = P.map Prod.fst ++ [q.1] := by rw [hQ]; simp
    rw [← this]; exact hnd
  have hqw : q.1 ≠ w := fun e => (List.nodup_cons.mp hndQ).1 (by rw [← e]; simp)
  have hmemq : (s(q.1, w), q.2) ∈ H := by
    refine Multiset.mem_of_le hle ?_
    rw [hE, hpe]
    simp
  have hq : q.1 = A ∨ q.1 = B := by
    rcases hw4 _ hmemq (Sym2.mem_mk_right _ _) with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact absurd h1 hqw
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact absurd h1 hqw
      · exact Or.inr h1
  have hpar' : x + (P.map Prod.snd).sum + q.2 = 0 := by
    rw [hz, hQ] at hpar
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero] at hpar
    linear_combination (norm := f2norm) hpar
  rcases hq with hqA | hqB
  · exfalso
    by_cases hP : P = []
    · -- the cycle would be the digon `A w` with the edge `(Aw, x)` twice
      have hq2 : q.2 = x := by
        rw [hP] at hpar'
        simp only [List.map_nil, List.sum_nil, add_zero] at hpar'
        linear_combination (norm := f2norm) hpar'
      have hc : c.edges = (s(A, w), x) ::ₘ (s(A, w), x) ::ₘ 0 := by
        rw [hE, hpe, hP, hqA, hq2]; rfl
      have := Multiset.count_le_of_le (s(A, w), x) hle
      rw [hc] at this
      simp at this
      omega
    · have hA : A ∈ P.map Prod.fst := by
        obtain ⟨r, P', hr⟩ := List.exists_cons_of_ne_nil hP
        rw [hr] at hfP ⊢; simp only [firstOr_cons] at hfP; simp [hfP]
      have := (List.nodup_cons.mp hndQ).2
      rw [List.nodup_append] at this
      exact this.2.2 _ hA _ (List.mem_singleton.mpr hqA.symm) rfl
  · have hPne : P ≠ [] := by
      intro hP
      rw [hP, hqB] at hfP
      exact hAB hfP.symm
    refine ⟨q.2, hPne, by rw [← hqB]; exact hfP, ?_, ?_, hpar'⟩
    · have := (List.nodup_cons.mp hndQ).2
      rw [← hqB]
      exact (List.perm_append_singleton _ _).nodup_iff.mp this
    · rw [hE, hpe, hqB]
      congr 1
      rw [← Multiset.coe_add, Multiset.coe_singleton, add_comm, Multiset.singleton_add]

/-- **Specification of `ext0`.** -/
theorem ext0_spec {R : SGraph ℕ} {A w B : ℕ} (hAB : A ≠ B) (hAw : A ≠ w)
    (hR : ¬ VMem w R) {cs : List (SCycle ℕ)}
    (h : IsECD ((s(A, w), 0) ::ₘ (s(A, w), 1) ::ₘ (s(w, B), 0) ::ₘ (s(w, B), 1) ::ₘ R) cs) :
    Track R A B (ext0 (cs.map SCycle.steps) A w).1 (ext0 (cs.map SCycle.steps) A w).2.1
      (ext0 (cs.map SCycle.steps) A w).2.2 := by
  set H := (s(A, w), (0 : F₂)) ::ₘ (s(A, w), (1 : F₂)) ::ₘ (s(w, B), (0 : F₂)) ::ₘ
    (s(w, B), (1 : F₂)) ::ₘ R with hH
  have hwB : s(w, B) ≠ s(A, w) := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hAw h1.symm
    · exact hAB h2.symm
  have hw4 : ∀ e ∈ H, w ∈ e.1 → e.1 = s(A, w) ∨ e.1 = s(w, B) := by
    intro e he hwe
    simp only [hH, Multiset.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact absurd ⟨e, he, hwe⟩ hR
  have hcR : ∀ x : F₂, Multiset.count (s(A, w), x) R = 0 := by
    intro x
    rw [Multiset.count_eq_zero]
    intro hx
    exact hR ⟨_, hx, Sym2.mem_mk_right _ _⟩
  have hcnt : ∀ x : F₂, Multiset.count (s(A, w), x) H ≤ 1 := by
    intro x
    simp only [hH, Multiset.count_cons, hcR]
    have h01 : (0 : F₂) ≠ 1 := by decide
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl <;> simp [Prod.ext_iff, Ne.symm hwB, h01, Ne.symm h01]
  obtain ⟨c₁, rs₁, hp₁⟩ := pickS_exists h.1 (Multiset.mem_cons_self _ _)
  obtain ⟨hperm₁, he₁⟩ := pickS_some hp₁
  have hz₁ : c₁.parity = 0 := h.2 c₁ (hperm₁.symm.subset (List.mem_cons_self))
  have hH₁ : H = c₁.edges + (rs₁.map SCycle.edges).sum := by
    rw [← h.1, (hperm₁.map SCycle.edges).sum_eq]; simp
  have hn₁ : (s(A, w), (1 : F₂)) ∉ c₁.edges := not_mem_of_odd_pair hz₁ he₁
  have hin : (s(A, w), (1 : F₂)) ∈ (rs₁.map SCycle.edges).sum := by
    have : (s(A, w), (1 : F₂)) ∈ c₁.edges + (rs₁.map SCycle.edges).sum := by
      rw [← hH₁]; simp [hH]
    rcases Multiset.mem_add.mp this with h' | h'
    · exact absurd h' hn₁
    · exact h'
  have hD₁ : IsDecomp (rs₁.map SCycle.edges).sum rs₁ := rfl
  obtain ⟨c₂, rs₂, hp₂⟩ := pickS_exists hD₁ hin
  obtain ⟨hperm₂, he₂⟩ := pickS_some hp₂
  have hc₂ : c₂ ∈ cs :=
    hperm₁.symm.subset (List.mem_cons_of_mem _ (hperm₂.symm.subset List.mem_cons_self))
  have hz₂ : c₂.parity = 0 := h.2 c₂ hc₂
  have hext : ext0 (cs.map SCycle.steps) A w =
      ((openAt c₁.steps A w 0).dropLast, (openAt c₂.steps A w 1).dropLast,
        rs₂.map SCycle.steps) := by
    unfold ext0
    rw [pickE_map, hp₁]
    simp only [Option.map_some]
    rw [pickE_map, hp₂]
    rfl
  rw [hext]
  obtain ⟨y₁, n1, f1, d1, E1, -⟩ := lastStep hAB hAw hw4 (hcnt 0) hz₁
    (h.1.le (hperm₁.symm.subset List.mem_cons_self)) he₁
  obtain ⟨y₂, n2, f2, d2, E2, -⟩ := lastStep hAB hAw hw4 (hcnt 1) hz₂ (h.1.le hc₂) he₂
  refine ⟨n1, n2, f1, f2, d1, d2, rs₂, rfl, fun c hc => h.2 c (hperm₁.symm.subset
    (List.mem_cons_of_mem _ (hperm₂.symm.subset (List.mem_cons_of_mem _ hc)))), ?_⟩
  have hsum₁ : (rs₁.map SCycle.edges).sum = c₂.edges + (rs₂.map SCycle.edges).sum := by
    rw [(hperm₂.map SCycle.edges).sum_eq]; simp
  set S : SGraph ℕ := (pathEdges (openAt c₁.steps A w 0).dropLast B : SGraph ℕ) +
    pathEdges (openAt c₂.steps A w 1).dropLast B + (rs₂.map SCycle.edges).sum with hS
  have h4 : (s(A, w), (0 : F₂)) ::ₘ (s(A, w), (1 : F₂)) ::ₘ
      ((s(B, w), y₁) ::ₘ (s(B, w), y₂) ::ₘ 0 + S) =
      (s(A, w), (0 : F₂)) ::ₘ (s(A, w), (1 : F₂)) ::ₘ
      ((s(w, B), (0 : F₂)) ::ₘ (s(w, B), (1 : F₂)) ::ₘ 0 + R) := by
    have := hH₁
    rw [hsum₁, E1, E2] at this
    rw [hH] at this
    rw [show (s(w, B), (0 : F₂)) ::ₘ (s(w, B), (1 : F₂)) ::ₘ 0 + R =
      (s(w, B), (0 : F₂)) ::ₘ (s(w, B), (1 : F₂)) ::ₘ R by simp, this, hS]
    mabel
  have h2 := (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h4)
  -- edges at `w`
  have hp : ∀ y : F₂, w ∈ (s(B, w), y).1 := fun _ => Sym2.mem_mk_right _ _
  have hp' : ∀ y : F₂, w ∈ (s(w, B), y).1 := fun _ => Sym2.mem_mk_left _ _
  have hfR : Multiset.filter (fun e : SEdge ℕ => w ∈ e.1) R = 0 :=
    Multiset.filter_eq_nil.mpr fun e he hwe => hR ⟨e, he, hwe⟩
  have hf2 := congrArg (Multiset.filter (fun e : SEdge ℕ => w ∈ e.1)) h2
  rw [filter_pair_add (p := fun e : SEdge ℕ => w ∈ e.1) (hp _) (hp _),
    filter_pair_add (p := fun e : SEdge ℕ => w ∈ e.1) (hp' _) (hp' _), hfR] at hf2
  have hfS : Multiset.filter (fun e : SEdge ℕ => w ∈ e.1) S = 0 := by
    have := congrArg Multiset.card hf2
    simp only [Multiset.card_cons, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.mp (by omega)
  have hpair : (s(B, w), y₁) ::ₘ (s(B, w), y₂) ::ₘ 0 =
      (s(w, B), (0 : F₂)) ::ₘ (s(w, B), (1 : F₂)) ::ₘ (0 : SGraph ℕ) := by
    rw [hfS] at hf2; exact hf2
  rw [hpair] at h2
  exact (add_left_cancel h2).symm

end GraphPuzzles.EvenCycles.Algo.StepCut
