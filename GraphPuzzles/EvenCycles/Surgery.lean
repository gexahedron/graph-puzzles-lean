module

public import GraphPuzzles.EvenCycles.Signed

@[expose] public section

/-!
# Surgery on cycles

Elementary operations on the cycles of a signed multigraph, used throughout the paper:

* `revPath`: a walk traversed backwards has the same edges;
* `SCycle.replaceEdge`: replace one edge `ab` of a cycle by an `a`–`b` path through new
  vertices (subdividing an edge is Operation I of LWCY21 read backwards; exchanging the two
  edges of a digon between two cycles is the special case of a path of length one);
* `SCycle.nbhd`: the two edges of a cycle at one of its vertices;
* `SCycle.removeVertex`: suppress a vertex of a cycle of length at least three;
* `SCycle.map`: rename the vertices of a cycle by a map injective on its vertices.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

variable {α β : Type*}

/-! ### Reversed walks -/

/-- The steps of the walk `l` (ending at `z`) traversed backwards; it starts at `z` and ends
at the first vertex of `l`. -/
def revPath : List (α × F₂) → α → List (α × F₂)
  | [], _ => []
  | p :: rest, z => revPath rest z ++ [(firstOr rest z, p.2)]

theorem pathEdges_revPath_perm (l : List (α × F₂)) (z : α) :
    (pathEdges (revPath l z) (firstOr l z)).Perm (pathEdges l z) := by
  induction l with
  | nil => simp [revPath]
  | cons p rest ih =>
    simp only [revPath, firstOr_cons, pathEdges_append, firstOr_nil, pathEdges_cons,
      pathEdges_nil]
    refine (List.perm_append_comm.trans ?_)
    simp only [List.singleton_append, Sym2.eq_swap (a := firstOr rest z)]
    exact List.Perm.cons _ ih

theorem firstOr_revPath (l : List (α × F₂)) (z : α) (hl : l ≠ []) (w : α) :
    firstOr (revPath l z) w = z := by
  induction l generalizing w with
  | nil => exact absurd rfl hl
  | cons p rest ih =>
    cases rest with
    | nil => simp [revPath]
    | cons q rest' =>
      rw [revPath, firstOr_append]
      exact ih (by simp) _

theorem verts_revPath_perm (l : List (α × F₂)) (z : α) :
    ((revPath l z).map Prod.fst ++ [firstOr l z]).Perm (l.map Prod.fst ++ [z]) := by
  induction l with
  | nil => simp [revPath]
  | cons p rest ih =>
    simp only [revPath, List.map_append, List.map_cons, List.map_nil, firstOr_cons,
      List.append_assoc, List.cons_append]
    have h1 := (ih.append_right [p.1])
    simp only [List.append_assoc, List.singleton_append] at h1
    refine h1.trans ?_
    exact List.perm_append_comm.trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.perm_append_singleton _ _).symm))

theorem length_revPath (l : List (α × F₂)) (z : α) : (revPath l z).length = l.length := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [revPath, ih]

theorem map_snd_revPath_sum (l : List (α × F₂)) (z : α) :
    ((revPath l z).map Prod.snd).sum = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [revPath, ih, add_comm]

theorem revPath_verts_perm (P : List (α × F₂)) (z : α) (hP : P ≠ []) :
    ((revPath P z).map Prod.fst).Perm (z :: (P.map Prod.fst).tail) := by
  obtain ⟨p, P', rfl⟩ := List.exists_cons_of_ne_nil hP
  have h := verts_revPath_perm (p :: P') z
  simp only [firstOr_cons, List.map_cons, List.tail_cons] at h ⊢
  have h1 : ((revPath (p :: P') z).map Prod.fst ++ [p.1]).Perm
      ((z :: P'.map Prod.fst) ++ [p.1]) := by
    refine h.trans ?_
    have e1 : List.Perm (p.1 :: P'.map Prod.fst ++ [z]) (P'.map Prod.fst ++ [z] ++ [p.1]) :=
      (List.perm_append_singleton _ _).symm
    have e2 : List.Perm (P'.map Prod.fst ++ [z] ++ [p.1]) (P'.map Prod.fst ++ [p.1] ++ [z]) := by
      simp only [List.append_assoc, List.singleton_append]
      exact List.Perm.append_left _ (List.Perm.swap _ _ _)
    have e3 : List.Perm (P'.map Prod.fst ++ [p.1] ++ [z]) (z :: P'.map Prod.fst ++ [p.1]) :=
      List.perm_append_singleton _ _
    exact e1.trans (e2.trans e3)
  exact (List.perm_append_right_iff _).mp h1

/-! ### Splicing a walk into a cycle -/

theorem cycEdges_cons_cons (p q : α × F₂) (rest : List (α × F₂)) :
    cycEdges (p :: q :: rest) = (s(p.1, q.1), p.2) :: pathEdges (q :: rest) p.1 := rfl

/-- Replace the first step `(x, t)` of a cycle with steps `(x, t) :: q :: rest` by a walk `Q`
from `x` to `q.1`. -/
def SCycle.splice (c : SCycle α) {x : α} {t : F₂} {q : α × F₂} {rest : List (α × F₂)}
    (_hc : c.steps = (x, t) :: q :: rest) (Q : List (α × F₂)) (hQ : Q ≠ [])
    (hnd : (Q.map Prod.fst ++ (q :: rest).map Prod.fst).Nodup) : SCycle α where
  steps := Q ++ q :: rest
  two_le := by
    have : 1 ≤ Q.length := List.length_pos_iff.mpr hQ
    simp; omega
  nodup := by simpa [List.map_append] using hnd

theorem SCycle.splice_edges (c : SCycle α) {x : α} {t : F₂} {q : α × F₂}
    {rest : List (α × F₂)} (hc : c.steps = (x, t) :: q :: rest) (Q : List (α × F₂))
    (hQ : Q ≠ []) (hx : firstOr Q q.1 = x)
    (hnd : (Q.map Prod.fst ++ (q :: rest).map Prod.fst).Nodup) :
    (s(x, q.1), t) ::ₘ (c.splice hc Q hQ hnd).edges =
      (pathEdges Q q.1 : Multiset _) + c.edges := by
  simp only [SCycle.edges, SCycle.splice, hc, cycEdges_cons_cons]
  rw [cycEdges_eq _ x, firstOr_append, firstOr_cons, hx, pathEdges_append, firstOr_cons]
  rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons]

theorem SCycle.splice_parity (c : SCycle α) {x : α} {t : F₂} {q : α × F₂}
    {rest : List (α × F₂)} (hc : c.steps = (x, t) :: q :: rest) (Q : List (α × F₂))
    (hQ : Q ≠ []) (hnd : (Q.map Prod.fst ++ (q :: rest).map Prod.fst).Nodup) :
    (c.splice hc Q hQ hnd).parity + t = (Q.map Prod.snd).sum + c.parity := by
  simp only [SCycle.parity, SCycle.splice, hc, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons]
  abel

theorem SCycle.splice_verts (c : SCycle α) {x : α} {t : F₂} {q : α × F₂}
    {rest : List (α × F₂)} (hc : c.steps = (x, t) :: q :: rest) (Q : List (α × F₂))
    (hQ : Q ≠ []) (hnd : (Q.map Prod.fst ++ (q :: rest).map Prod.fst).Nodup) :
    (c.splice hc Q hQ hnd).verts = Q.map Prod.fst ++ (q :: rest).map Prod.fst := by
  simp [SCycle.verts, SCycle.splice]

/-- **Replace an edge by a path.** The edge `ab` of sign `t` of a cycle is replaced by an
`a`–`b` walk `P` whose further vertices are distinct and not on the cycle. -/
theorem SCycle.replaceEdge (c : SCycle α) {a b : α} {t : F₂}
    (hx : (s(a, b), t) ∈ c.edges) (P : List (α × F₂)) (hP : P ≠ [])
    (ha : firstOr P b = a) (hnd : (P.map Prod.fst).tail.Nodup)
    (hfresh : ∀ v ∈ (P.map Prod.fst).tail, v ∉ c.verts) :
    ∃ c' : SCycle α, (s(a, b), t) ::ₘ c'.edges = (pathEdges P b : Multiset _) + c.edges ∧
      c'.parity + t = (P.map Prod.snd).sum + c.parity ∧
      ∀ v, v ∈ c'.verts ↔ v ∈ c.verts ∨ v ∈ (P.map Prod.fst).tail := by
  obtain ⟨c₁, hc₁, p, q, rest, hst, hpq⟩ := c.exists_rot_first hx
  obtain ⟨hab, rfl⟩ := Prod.mk.inj hpq
  have hv₁ : c₁.verts = p.1 :: q.1 :: rest.map Prod.fst := by simp [SCycle.verts, hst]
  have hnd₁ : (p.1 :: q.1 :: rest.map Prod.fst).Nodup := hv₁ ▸ c₁.nodup
  have hmem : ∀ v, v ∈ c.verts ↔ v ∈ c₁.verts := fun v ↦ hc₁.verts.mem_iff.symm
  obtain ⟨p₀, P', rfl⟩ := List.exists_cons_of_ne_nil hP
  simp only [firstOr_cons] at ha
  subst ha
  simp only [List.map_cons, List.tail_cons] at hnd hfresh ⊢
  have hfresh' : ∀ v ∈ P'.map Prod.fst, v ∉ p.1 :: q.1 :: rest.map Prod.fst := by
    intro v hv
    rw [← hv₁, ← hmem]
    exact hfresh v hv
  rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the cycle traverses `a → b`
    have hnd' : ((p₀ :: P').map Prod.fst ++ (q :: rest).map Prod.fst).Nodup := by
      simp only [List.map_cons, List.cons_append]
      rw [h1]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hfresh' _ hm (List.mem_cons_self)
        · exact (List.nodup_cons.mp hnd₁).1 hm
      · refine List.nodup_append.mpr ⟨hnd, (List.nodup_cons.mp hnd₁).2, ?_⟩
        intro u hu w hw huw
        subst huw
        exact hfresh' u hu (List.mem_cons_of_mem _ hw)
    refine ⟨c₁.splice hst (p₀ :: P') (by simp) hnd', ?_, ?_, ?_⟩
    · have := c₁.splice_edges hst (p₀ :: P') (by simp) (by simp [h1]) hnd'
      rw [hpq, this, h2, hc₁.edges]
    · have := c₁.splice_parity hst (p₀ :: P') (by simp) hnd'
      rw [hc₁.parity] at this
      exact this
    · intro v
      rw [SCycle.splice_verts, hmem, hv₁]
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
      rw [h1]
      tauto
  · -- the cycle traverses `b → a`: splice in the reversed walk
    set Q := revPath (p₀ :: P') b with hQdef
    have hQne : Q ≠ [] := by
      intro h; have := congrArg List.length h; simp [Q, length_revPath] at this
    have hQperm : (Q.map Prod.fst).Perm (b :: P'.map Prod.fst) := by
      have := revPath_verts_perm (p₀ :: P') b (by simp)
      simpa using this
    have hnd' : (Q.map Prod.fst ++ (q :: rest).map Prod.fst).Nodup := by
      refine (List.Perm.nodup_iff (hQperm.append_right _)).mpr ?_
      simp only [List.map_cons, List.cons_append]
      rw [h2]
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hfresh' _ hm (List.mem_cons_self)
        · exact (List.nodup_cons.mp hnd₁).1 hm
      · refine List.nodup_append.mpr ⟨hnd, (List.nodup_cons.mp hnd₁).2, ?_⟩
        intro u hu w hw huw
        subst huw
        exact hfresh' u hu (List.mem_cons_of_mem _ hw)
    refine ⟨c₁.splice hst Q hQne hnd', ?_, ?_, ?_⟩
    · have := c₁.splice_edges hst Q hQne
        (by rw [hQdef, firstOr_revPath _ _ (by simp) _, h2]) hnd'
      rw [hpq, this, hc₁.edges]
      congr 1
      have hp := pathEdges_revPath_perm (p₀ :: P') b
      simp only [firstOr_cons] at hp
      rw [← h1]
      exact Multiset.coe_eq_coe.mpr hp
    · have := c₁.splice_parity hst Q hQne hnd'
      rw [hc₁.parity] at this
      rw [this, hQdef, map_snd_revPath_sum]
      simp
    · intro v
      rw [SCycle.splice_verts, hmem, hv₁, List.mem_append, hQperm.mem_iff]
      simp only [List.map_cons, List.mem_cons]
      rw [h2]
      tauto

/-! ### Vertex neighbourhoods -/

/-- Every vertex of a cycle is the second vertex of a rotation of the cycle. -/
theorem SCycle.exists_rot_second (c : SCycle α) {x : α} (hx : x ∈ c.verts) :
    ∃ c' : SCycle α, Equiv' c c' ∧ ∃ y s s' rest, c'.steps = (y, s) :: (x, s') :: rest := by
  simp only [SCycle.verts, List.mem_map] at hx
  obtain ⟨⟨x', s'⟩, hmem, hx'⟩ := hx
  simp only at hx'
  subst hx'
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₁', ⟨y, s⟩, rfl⟩
  · have h2 := c.two_le
    rw [hl] at h2
    have hl₂ : l₂ ≠ [] := by rintro rfl; simp at h2
    obtain ⟨l₂', ⟨y, s⟩, rfl⟩ := (List.eq_nil_or_concat l₂).resolve_left hl₂
    refine ⟨c.rot ((x', s') :: l₂') [(y, s)] (by simp [hl]), Equiv'.rot _ _ _ _, y, s, s', l₂',
      by simp [SCycle.rot]⟩
  · refine ⟨c.rot l₁' ((y, s) :: (x', s') :: l₂) (by simp [hl]), Equiv'.rot _ _ _ _, y, s, s',
      l₂ ++ l₁', by simp [SCycle.rot]⟩

theorem not_mem_of_mem_pathEdges_tail {rest : List (α × F₂)} {y x : α}
    (hnd : (y :: x :: rest.map Prod.fst).Nodup) {e : SEdge α} (he : e ∈ pathEdges rest y) :
    x ∉ e.1 := by
  intro hxe
  rcases mem_of_mem_pathEdges he hxe with h | h
  · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 h
  · subst h; exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self)

/-- **The two edges of a cycle at a vertex.** -/
theorem SCycle.nbhd (c : SCycle α) {x : α} (hx : x ∈ c.verts) :
    ∃ (y z : α) (s s' : F₂) (R : SGraph α), c.edges = (s(y, x), s) ::ₘ (s(x, z), s') ::ₘ R ∧
      (∀ e ∈ R, x ∉ e.1) ∧ y ≠ x ∧ z ≠ x ∧ y ∈ c.verts ∧ z ∈ c.verts ∧
      (y = z ↔ c.verts.length = 2) ∧ (y = z → R = 0) := by
  obtain ⟨c', hc', y, s, s', rest, hst⟩ := c.exists_rot_second hx
  have hv' : c'.verts = y :: x :: rest.map Prod.fst := by simp [SCycle.verts, hst]
  have hnd : (y :: x :: rest.map Prod.fst).Nodup := hv' ▸ c'.nodup
  have hmem : ∀ v, v ∈ c.verts ↔ v ∈ c'.verts := fun v ↦ hc'.verts.mem_iff.symm
  have hlen : c.verts.length = rest.length + 2 := by
    rw [← hc'.verts.length_eq, hv']; simp
  refine ⟨y, firstOr rest y, s, s', (pathEdges rest y : Multiset _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hc'.edges]
    simp [SCycle.edges, hst, cycEdges_cons_cons]
  · intro e he
    exact not_mem_of_mem_pathEdges_tail hnd (Multiset.mem_coe.mp he)
  · intro h; subst h; exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self)
  · cases rest with
    | nil => intro h; subst h; exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self)
    | cons r rest =>
      intro h
      simp only [firstOr_cons] at h
      subst h
      simp only [List.map_cons] at hnd
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (List.mem_cons_self)
  · rw [hmem, hv']; exact List.mem_cons_self
  · rw [hmem, hv']
    cases rest with
    | nil => exact List.mem_cons_self
    | cons r rest => simp
  · rw [hlen]
    cases rest with
    | nil => simp
    | cons r rest =>
      simp only [firstOr_cons, List.length_cons]
      constructor
      · intro h
        subst h
        simp only [List.map_cons] at hnd
        exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) (List.nodup_cons.mp hnd).1
      · intro h; omega
  · intro h
    cases rest with
    | nil => rfl
    | cons r rest =>
      simp only [firstOr_cons] at h
      subst h
      simp only [List.map_cons] at hnd
      exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) (List.nodup_cons.mp hnd).1

/-- **Suppress a vertex of a cycle** of length at least three: its two edges are replaced by
one edge whose sign is their sum. -/
theorem SCycle.removeVertex (c : SCycle α) {x : α} (hx : x ∈ c.verts)
    (h3 : 3 ≤ c.verts.length) :
    ∃ (y z : α) (s s' : F₂) (R : SGraph α) (c' : SCycle α),
      c.edges = (s(y, x), s) ::ₘ (s(x, z), s') ::ₘ R ∧ c'.edges = (s(y, z), s + s') ::ₘ R ∧
      c'.parity = c.parity ∧ (∀ v, v ∈ c'.verts ↔ v ∈ c.verts ∧ v ≠ x) ∧
      (∀ e ∈ R, x ∉ e.1) ∧ y ≠ z := by
  obtain ⟨c₁, hc₁, y, s, s', rest, hst⟩ := c.exists_rot_second hx
  have hv₁ : c₁.verts = y :: x :: rest.map Prod.fst := by simp [SCycle.verts, hst]
  have hnd : (y :: x :: rest.map Prod.fst).Nodup := hv₁ ▸ c₁.nodup
  have hmem : ∀ v, v ∈ c.verts ↔ v ∈ c₁.verts := fun v ↦ hc₁.verts.mem_iff.symm
  have hlen : c.verts.length = rest.length + 2 := by
    rw [← hc₁.verts.length_eq, hv₁]; simp
  have hrest : rest ≠ [] := by rintro rfl; simp at hlen; omega
  obtain ⟨r, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
  let c' : SCycle α :=
    { steps := (y, s + s') :: r :: rest'
      two_le := by simp
      nodup := by
        simp only [List.map_cons] at hnd ⊢
        refine List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
        intro h
        exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ h) }
  refine ⟨y, r.1, s, s', (pathEdges (r :: rest') y : Multiset _), c', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hc₁.edges]
    simp [SCycle.edges, hst, cycEdges_cons_cons]
  · simp [c', SCycle.edges, cycEdges_cons_cons]
  · rw [← hc₁.parity]
    simp only [c', SCycle.parity, hst, List.map_cons, List.sum_cons]
    abel
  · intro v
    rw [hmem, hv₁]
    simp only [c', SCycle.verts, List.map_cons, List.mem_cons]
    simp only [List.map_cons] at hnd
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have hxr : x ∉ r.1 :: rest'.map Prod.fst := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    constructor
    · rintro (h | h | h)
      · exact ⟨Or.inl h, fun hv ↦ hxy (hv ▸ h)⟩
      · exact ⟨Or.inr (Or.inr (Or.inl h)), fun hv ↦ hxr (hv ▸ h ▸ List.mem_cons_self)⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)),
          fun hv ↦ hxr (List.mem_cons_of_mem _ (hv ▸ h))⟩
    · rintro ⟨h | h | h | h, hne⟩
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro e he
    exact not_mem_of_mem_pathEdges_tail hnd (Multiset.mem_coe.mp he)
  · intro h
    simp only [List.map_cons] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))

/-! ### Renaming vertices -/

/-- The image of a signed edge under a map of vertex labels. -/
def emap (f : α → β) (e : SEdge α) : SEdge β := (e.1.map f, e.2)

theorem pathEdges_map (f : α → β) (l : List (α × F₂)) (z : α) :
    pathEdges (l.map (Prod.map f id)) (f z) = (pathEdges l z).map (emap f) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, pathEdges_cons, ih, emap, Sym2.map_mk]
    congr 2
    cases rest <;> rfl

/-- Rename the vertices of a cycle by a map injective on them. -/
def SCycle.map (f : α → β) (c : SCycle α) (hf : Set.InjOn f {v | v ∈ c.verts}) : SCycle β where
  steps := c.steps.map (Prod.map f id)
  two_le := by simpa using c.two_le
  nodup := by
    rw [List.map_map]
    have : (Prod.fst ∘ Prod.map f (id : F₂ → F₂)) = f ∘ Prod.fst := rfl
    rw [this, ← List.map_map]
    exact c.nodup.map_on fun a ha b hb hab ↦ hf ha hb hab

theorem SCycle.map_edges (f : α → β) (c : SCycle α) (hf : Set.InjOn f {v | v ∈ c.verts}) :
    (c.map f hf).edges = c.edges.map (emap f) := by
  obtain ⟨l, h2, hnd⟩ := c
  cases l with
  | nil => simp at h2
  | cons p rest =>
    simp only [SCycle.map, SCycle.edges, List.map_cons, cycEdges, Multiset.map_coe]
    congr 1
    have := pathEdges_map f (p :: rest) p.1
    simpa using this

theorem SCycle.map_parity (f : α → β) (c : SCycle α) (hf : Set.InjOn f {v | v ∈ c.verts}) :
    (c.map f hf).parity = c.parity := by
  simp [SCycle.map, SCycle.parity, List.map_map]
  rfl

theorem SCycle.map_verts (f : α → β) (c : SCycle α) (hf : Set.InjOn f {v | v ∈ c.verts}) :
    (c.map f hf).verts = c.verts.map f := by
  simp [SCycle.map, SCycle.verts, List.map_map]

end GraphPuzzles.EvenCycles
