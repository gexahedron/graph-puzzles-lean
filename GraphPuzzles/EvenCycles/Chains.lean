module

public import GraphPuzzles.EvenCycles.Reroute

@[expose] public section

/-!
# Chains of digons

A *chain of digons* from `x` is a list of digons `x = w₀, w₁, …, w_r`, the `j`-th joining
`w_{j-1}` to `w_j` (paper, §2, before Lemma 2.3). The marks of Definition 2.1 are chains of
odd digons.

The main result is the replacement lemma `HasECD.of_chain`, which is the content of the
paper's Lemma 2.1 (`lem:mark-traversal`) as it is used in the proofs of Lemmas 2.4 and 3.1:
if two cycles of an even-cycle decomposition pass through a digon whose two edges they
share, the digon can be replaced by any chain of digons of the same parity that contains an
odd digon (`TwoTrack.chain`), distributing the edges of the odd digon last.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {α : Type*}

/-- A digon: two parallel edges joining `x` and `y`, of signs `s` and `t`. -/
def digon (x y : α) (s t : F₂) : SGraph α := (s(x, y), s) ::ₘ (s(x, y), t) ::ₘ 0

theorem digon_comm (x y : α) (s t : F₂) : digon x y s t = digon x y t s :=
  Multiset.cons_swap _ _ _

theorem digon_swap (x y : α) (s t : F₂) : digon x y s t = digon y x s t := by
  simp [digon, Sym2.eq_swap]

@[simp] theorem sgn_digon (x y : α) (s t : F₂) : sgn (digon x y s t) = s + t := by
  simp [digon, sgn]

/-- A chain of digons starting at `x`; the entry `(s, t, w)` is a digon of signs `s, t` from
the current vertex to `w`. -/
def chainFrom : α → List (F₂ × F₂ × α) → SGraph α
  | _, [] => 0
  | x, (s, t, w) :: rest => digon x w s t + chainFrom w rest

/-- The last vertex of a chain. -/
def chainEnd : α → List (F₂ × F₂ × α) → α
  | x, [] => x
  | _, (_, _, w) :: rest => chainEnd w rest

/-- The internal vertices and the last vertex of a chain (all but the first vertex). -/
def chainTail (l : List (F₂ × F₂ × α)) : List α := l.map fun d ↦ d.2.2

/-- The parity of a chain. -/
def chainParity (l : List (F₂ × F₂ × α)) : F₂ := (l.map fun d ↦ d.1 + d.2.1).sum

/-- The sum of the first signs of a chain. -/
def chainFirst (l : List (F₂ × F₂ × α)) : F₂ := (l.map fun d ↦ d.1).sum

/-- The chain contains an odd digon. -/
def HasOddDigon (l : List (F₂ × F₂ × α)) : Prop := ∃ d ∈ l, d.1 ≠ d.2.1

@[simp] theorem chainFrom_nil (x : α) : chainFrom x [] = 0 := rfl
@[simp] theorem chainFrom_cons (x : α) (s t : F₂) (w : α) (rest : List (F₂ × F₂ × α)) :
    chainFrom x ((s, t, w) :: rest) = digon x w s t + chainFrom w rest := rfl

theorem sgn_chainFrom (x : α) (l : List (F₂ × F₂ × α)) :
    sgn (chainFrom x l) = chainParity l := by
  induction l generalizing x with
  | nil => simp [chainParity]
  | cons d rest ih =>
    obtain ⟨s, t, w⟩ := d
    simp [chainParity, ih] at *

/-! ### Two cycles through a digon -/

/-- `TwoTrack R A B t t'`: the graph `R` plus two parallel edges `AB` of signs `t, t'` has an
even-cycle decomposition in which the two displayed edges lie on two distinct cycles. -/
def TwoTrack (R : SGraph α) (A B : α) (t t' : F₂) : Prop :=
  ∃ (c₁ c₂ : SCycle α) (rest : List (SCycle α)) (R₁ R₂ : SGraph α),
    IsECD ((s(A, B), t) ::ₘ (s(A, B), t') ::ₘ R) (c₁ :: c₂ :: rest) ∧
    c₁.edges = (s(A, B), t) ::ₘ R₁ ∧ c₂.edges = (s(A, B), t') ::ₘ R₂

theorem TwoTrack.R_eq {R : SGraph α} {A B : α} {t t' : F₂} {c₁ c₂ : SCycle α}
    {rest : List (SCycle α)} {R₁ R₂ : SGraph α}
    (h : IsECD ((s(A, B), t) ::ₘ (s(A, B), t') ::ₘ R) (c₁ :: c₂ :: rest))
    (h₁ : c₁.edges = (s(A, B), t) ::ₘ R₁) (h₂ : c₂.edges = (s(A, B), t') ::ₘ R₂) :
    R = R₁ + R₂ + (rest.map SCycle.edges).sum := by
  have := h.1
  simp only [IsDecomp, List.map_cons, List.sum_cons, h₁, h₂] at this
  simp only [Multiset.cons_add, Multiset.add_cons] at this
  have h' := Multiset.cons_inj_right _ |>.mp (Multiset.cons_inj_right _ |>.mp
    (this.trans (Multiset.cons_swap _ _ _)))
  rw [← h', add_assoc]

theorem TwoTrack.swap {R : SGraph α} {A B : α} {t t' : F₂} (h : TwoTrack R A B t t') :
    TwoTrack R A B t' t := by
  obtain ⟨c₁, c₂, rest, R₁, R₂, hE, h₁, h₂⟩ := h
  refine ⟨c₂, c₁, rest, R₂, R₁, ⟨?_, ?_⟩, h₂, h₁⟩
  · have := hE.1
    simp only [IsDecomp, List.map_cons, List.sum_cons] at this ⊢
    rw [← add_assoc, add_comm c₂.edges, add_assoc, this, Multiset.cons_swap]
  · intro c hc
    exact hE.2 c (by simp at hc ⊢; tauto)

theorem TwoTrack.finish {R : SGraph α} {A B : α} {t t' : F₂} (h : TwoTrack R A B t t') :
    HasECD (digon A B t t' + R) := by
  obtain ⟨c₁, c₂, rest, R₁, R₂, hE, -, -⟩ := h
  exact ⟨_, hE.1.trans (by simp [digon]), hE.2⟩

/-- An odd digon is always traversed by two distinct cycles. -/
theorem twoTrack_of_odd {R : SGraph α} {A B : α} {t : F₂} [DecidableEq α]
    (h : HasECD (digon A B t (t + 1) + R)) : TwoTrack R A B t (t + 1) := by
  obtain ⟨cs, hcs⟩ := h
  have hne : ((s(A, B), t) : SEdge α) ≠ (s(A, B), t + 1) := by simp
  have hmem : (s(A, B), t) ∈ digon A B t (t + 1) + R := by simp [digon]
  obtain ⟨c₁, hc₁, he₁⟩ := hcs.1.exists_mem hmem
  have hnot : (s(A, B), t + 1) ∉ c₁.edges := by
    intro he₂
    have hle : (s(A, B), t) ::ₘ (s(A, B), t + 1) ::ₘ 0 ≤ c₁.edges := by
      rw [Multiset.le_iff_count]
      intro e
      by_cases h1 : e = (s(A, B), t)
      · subst h1
        simp [hne]
        exact Multiset.count_pos.mpr he₁
      · by_cases h2 : e = (s(A, B), t + 1)
        · subst h2
          simp [hne.symm]
          exact Multiset.count_pos.mpr he₂
        · simp [h1, h2]
    have := (c₁.eq_digon_of_two_parallel hle).2
    rw [hcs.2 c₁ hc₁, ← add_assoc, F₂_add_self, zero_add] at this
    exact zero_ne_one this
  obtain ⟨rest, hperm, hH⟩ := hcs.1.pick hc₁
  have hmem₂ : (s(A, B), t + 1) ∈ (rest.map SCycle.edges).sum := by
    have : (s(A, B), t + 1) ∈ digon A B t (t + 1) + R := by simp [digon]
    rw [hH] at this
    rcases Multiset.mem_add.mp this with h | h
    · exact absurd h hnot
    · exact h
  obtain ⟨m, hm, hem⟩ := mem_list_sum.mp hmem₂
  obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hm
  obtain ⟨rest', hperm', hH'⟩ := hcs.1.pick₂ hperm hc₂
  refine ⟨c₁, c₂, rest', c₁.edges.erase (s(A, B), t), c₂.edges.erase (s(A, B), t + 1),
    ⟨?_, ?_⟩, (Multiset.cons_erase he₁).symm, (Multiset.cons_erase hem).symm⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons]
    rw [← add_assoc, ← hH']
    simp [digon]
  · intro c hc
    exact hcs.2 c (hperm'.symm.subset hc)

/-- **Splitting the digon of two cycles.** A new vertex `w` subdivides both edges `AB`; the
two new edges at `A` form a digon of arbitrary signs `x, y`. -/
theorem TwoTrack.split {R : SGraph α} {A B : α} {t t' : F₂} (h : TwoTrack R A B t t')
    {w : α} (hw : ¬ VMem w R) (hwA : w ≠ A) (hwB : w ≠ B) (x y : F₂) :
    TwoTrack (digon A w x y + R) w B (t + x) (t' + y) := by
  obtain ⟨c₁, c₂, rest, R₁, R₂, hE, h₁, h₂⟩ := h
  have hR := TwoTrack.R_eq hE h₁ h₂
  have fresh : ∀ (c : SCycle α) (u : F₂) (R' : SGraph α), c.edges = (s(A, B), u) ::ₘ R' →
      R' ≤ R → w ∉ c.verts := by
    intro c u R' hc hle hwc
    obtain ⟨e, he, hwe⟩ := c.exists_edge_of_mem_verts hwc
    rw [hc] at he
    rcases Multiset.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hwe with h | h
      · exact hwA h
      · exact hwB h
    · exact hw ⟨e, Multiset.mem_of_le hle he, hwe⟩
  have hle₁ : R₁ ≤ R := by rw [hR, add_assoc]; exact Multiset.le_add_right _ _
  have hle₂ : R₂ ≤ R := by
    rw [hR, add_comm R₁, add_assoc]; exact Multiset.le_add_right _ _
  have hw₁ := fresh c₁ t R₁ h₁ hle₁
  have hw₂ := fresh c₂ t' R₂ h₂ hle₂
  have he₁ : (s(A, B), t) ∈ c₁.edges := by rw [h₁]; exact Multiset.mem_cons_self _ _
  have he₂ : (s(A, B), t') ∈ c₂.edges := by rw [h₂]; exact Multiset.mem_cons_self _ _
  obtain ⟨d₁, hd₁, hp₁, -⟩ := c₁.replaceEdge he₁ [(A, x), (w, t + x)] (by simp) rfl
    (by simp) (by simpa using hw₁)
  obtain ⟨d₂, hd₂, hp₂, -⟩ := c₂.replaceEdge he₂ [(A, y), (w, t' + y)] (by simp) rfl
    (by simp) (by simpa using hw₂)
  have hp₁' : d₁.parity = c₁.parity := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₁
    linear_combination (norm := f2norm) hp₁
  have hp₂' : d₂.parity = c₂.parity := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hp₂
    linear_combination (norm := f2norm) hp₂
  have hd₁' : d₁.edges = (s(w, B), t + x) ::ₘ (s(A, w), x) ::ₘ R₁ := by
    rw [h₁] at hd₁
    simp only [pathEdges, firstOr_cons, firstOr_nil] at hd₁
    refine (Multiset.cons_inj_right (s(A, B), t)).mp (hd₁.trans ?_)
    mabel
  have hd₂' : d₂.edges = (s(w, B), t' + y) ::ₘ (s(A, w), y) ::ₘ R₂ := by
    rw [h₂] at hd₂
    simp only [pathEdges, firstOr_cons, firstOr_nil] at hd₂
    refine (Multiset.cons_inj_right (s(A, B), t')).mp (hd₂.trans ?_)
    mabel
  refine ⟨d₁, d₂, rest, (s(A, w), x) ::ₘ R₁, (s(A, w), y) ::ₘ R₂, ⟨?_, ?_⟩, hd₁', hd₂'⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons, hd₁', hd₂', hR, digon]
    mabel
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [hp₁']; exact hE.2 _ (by simp)
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [hp₂']; exact hE.2 _ (by simp)
    · exact hE.2 c (by simp [hc])

/-! ### Vertices of chains -/

theorem F₂_eq_add_one_of_ne : ∀ a b : F₂, a ≠ b → a = b + 1 := by decide

theorem vmem_add {v : α} {H K : SGraph α} : VMem v (H + K) ↔ VMem v H ∨ VMem v K := by
  simp only [VMem, Multiset.mem_add]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

theorem vmem_cons {v : α} {e : SEdge α} {H : SGraph α} :
    VMem v (e ::ₘ H) ↔ v ∈ e.1 ∨ VMem v H := by
  simp only [VMem, Multiset.mem_cons]
  constructor
  · rintro ⟨e', rfl | he, hv⟩
    · exact Or.inl hv
    · exact Or.inr ⟨e', he, hv⟩
  · rintro (hv | ⟨e', he, hv⟩)
    · exact ⟨e, Or.inl rfl, hv⟩
    · exact ⟨e', Or.inr he, hv⟩

@[simp] theorem not_vmem_zero {v : α} : ¬ VMem v (0 : SGraph α) := by
  rintro ⟨e, he, -⟩; exact Multiset.notMem_zero _ he

theorem vmem_digon {v x y : α} {s t : F₂} (h : VMem v (digon x y s t)) : v = x ∨ v = y := by
  simp only [digon, vmem_cons, not_vmem_zero, or_false] at h
  rcases h with h | h <;> exact Sym2.mem_iff.mp h

@[simp] theorem chainTail_nil : chainTail ([] : List (F₂ × F₂ × α)) = [] := rfl
@[simp] theorem chainTail_cons (s t : F₂) (w : α) (L : List (F₂ × F₂ × α)) :
    chainTail ((s, t, w) :: L) = w :: chainTail L := rfl
@[simp] theorem chainEnd_nil (x : α) : chainEnd x ([] : List (F₂ × F₂ × α)) = x := rfl
@[simp] theorem chainEnd_cons (x : α) (s t : F₂) (w : α) (L : List (F₂ × F₂ × α)) :
    chainEnd x ((s, t, w) :: L) = chainEnd w L := rfl
@[simp] theorem chainParity_nil : chainParity ([] : List (F₂ × F₂ × α)) = 0 := rfl
@[simp] theorem chainParity_cons (s t : F₂) (w : α) (L : List (F₂ × F₂ × α)) :
    chainParity ((s, t, w) :: L) = s + t + chainParity L := by simp [chainParity]
@[simp] theorem chainFirst_nil : chainFirst ([] : List (F₂ × F₂ × α)) = 0 := rfl
@[simp] theorem chainFirst_cons (s t : F₂) (w : α) (L : List (F₂ × F₂ × α)) :
    chainFirst ((s, t, w) :: L) = s + chainFirst L := by simp [chainFirst]

/-- The sum of the second signs of a chain. -/
def chainSecond (l : List (F₂ × F₂ × α)) : F₂ := (l.map fun d ↦ d.2.1).sum

@[simp] theorem chainSecond_nil : chainSecond ([] : List (F₂ × F₂ × α)) = 0 := rfl
@[simp] theorem chainSecond_cons (s t : F₂) (w : α) (L : List (F₂ × F₂ × α)) :
    chainSecond ((s, t, w) :: L) = t + chainSecond L := by simp [chainSecond]

theorem chainFirst_add_chainSecond (L : List (F₂ × F₂ × α)) :
    chainFirst L + chainSecond L = chainParity L := by
  induction L with
  | nil => simp
  | cons d L ih =>
    obtain ⟨s, t, w⟩ := d
    simp only [chainFirst_cons, chainSecond_cons, chainParity_cons, ← ih]
    abel

theorem chainFrom_append (x : α) (L₁ L₂ : List (F₂ × F₂ × α)) :
    chainFrom x (L₁ ++ L₂) = chainFrom x L₁ + chainFrom (chainEnd x L₁) L₂ := by
  induction L₁ generalizing x with
  | nil => simp
  | cons d L ih => obtain ⟨s, t, w⟩ := d; simp [ih, add_assoc]

theorem chainEnd_append (x : α) (L₁ L₂ : List (F₂ × F₂ × α)) :
    chainEnd x (L₁ ++ L₂) = chainEnd (chainEnd x L₁) L₂ := by
  induction L₁ generalizing x with
  | nil => simp
  | cons d L ih => obtain ⟨s, t, w⟩ := d; simp [ih]

theorem chainTail_append (L₁ L₂ : List (F₂ × F₂ × α)) :
    chainTail (L₁ ++ L₂) = chainTail L₁ ++ chainTail L₂ := by simp [chainTail]

theorem chainParity_append (L₁ L₂ : List (F₂ × F₂ × α)) :
    chainParity (L₁ ++ L₂) = chainParity L₁ + chainParity L₂ := by simp [chainParity]

theorem chainEnd_mem_tail (x : α) {L : List (F₂ × F₂ × α)} (h : L ≠ []) :
    chainEnd x L ∈ chainTail L := by
  induction L generalizing x with
  | nil => exact absurd rfl h
  | cons d L ih =>
    obtain ⟨s, t, w⟩ := d
    cases L with
    | nil => simp
    | cons d' L' => simp only [chainEnd_cons, chainTail_cons]; exact List.mem_cons_of_mem _ (ih w (by simp))

theorem chainEnd_eq_getLast (x : α) (L : List (F₂ × F₂ × α)) :
    chainEnd x L = (x :: chainTail L).getLast (List.cons_ne_nil _ _) := by
  induction L generalizing x with
  | nil => simp
  | cons d L ih =>
    obtain ⟨s, t, w⟩ := d
    simp only [chainEnd_cons, chainTail_cons, ih w]
    rw [List.getLast_cons (List.cons_ne_nil _ _)]

theorem vmem_chainFrom {v x : α} {L : List (F₂ × F₂ × α)} (h : VMem v (chainFrom x L)) :
    v = x ∨ v ∈ chainTail L := by
  induction L generalizing x with
  | nil => exact absurd h not_vmem_zero
  | cons d L ih =>
    obtain ⟨s, t, w⟩ := d
    rw [chainFrom_cons, vmem_add] at h
    rcases h with h | h
    · rcases vmem_digon h with h | h
      · exact Or.inl h
      · exact Or.inr (h ▸ List.mem_cons_self)
    · rcases ih h with h | h
      · exact Or.inr (h ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem dropLast_cons_cons (a b : α) (l : List α) :
    (a :: b :: l).dropLast = a :: (b :: l).dropLast := rfl

/-! ### Building two-track decompositions -/

theorem TwoTrack.symm {R : SGraph α} {A B : α} {t t' : F₂} (h : TwoTrack R A B t t') :
    TwoTrack R B A t t' := by
  obtain ⟨c₁, c₂, rest, R₁, R₂, hE, h₁, h₂⟩ := h
  refine ⟨c₁, c₂, rest, R₁, R₂, ?_, ?_, ?_⟩
  · rw [Sym2.eq_swap]; exact hE
  · rw [Sym2.eq_swap]; exact h₁
  · rw [Sym2.eq_swap]; exact h₂

theorem TwoTrack.mk' {R : SGraph α} {A B : α} {t t' : F₂} (c₁ c₂ : SCycle α)
    (rest : List (SCycle α)) (R₁ R₂ : SGraph α) (h₁ : c₁.edges = (s(A, B), t) ::ₘ R₁)
    (h₂ : c₂.edges = (s(A, B), t') ::ₘ R₂) (hR : R₁ + R₂ + (rest.map SCycle.edges).sum = R)
    (hp₁ : c₁.parity = 0) (hp₂ : c₂.parity = 0) (hrest : ∀ c ∈ rest, c.parity = 0) :
    TwoTrack R A B t t' := by
  refine ⟨c₁, c₂, rest, R₁, R₂, ⟨?_, ?_⟩, h₁, h₂⟩
  · simp only [IsDecomp, List.map_cons, List.sum_cons, h₁, h₂, ← hR]
    mabel
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp₁
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp₂
    · exact hrest c hc

variable [DecidableEq α]

theorem star_pair_of_mem (c : SCycle α) {x : α} {e : SEdge α} (he : e ∈ c.edges) (hx : x ∈ e.1) :
    ∃ e', star c.edges x = e ::ₘ e' ::ₘ 0 := by
  have hxc : x ∈ c.verts := c.verts_mem_of_mem_edges he hx
  obtain ⟨y', z', s, s', R', -, hst, -⟩ := c.star_edges hxc
  have hmem : e ∈ star c.edges x := Multiset.mem_filter.mpr ⟨he, hx⟩
  rw [hst] at hmem ⊢
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h | h
  · exact ⟨_, by rw [h]; rfl⟩
  · exact ⟨(s(y', x), s), by rw [h]; exact Multiset.cons_swap _ _ _⟩

/-- Contract a vertex `w` of a cycle whose two edges at `w` go to `A` and `B`. -/
theorem SCycle.contract (c : SCycle α) {A w B : α} {u v : F₂} {Rc : SGraph α}
    (hc : c.edges = (s(w, B), u) ::ₘ Rc) (hst : star c.edges w = (s(w, B), u) ::ₘ (s(A, w), v) ::ₘ 0)
    (hAB : A ≠ B) :
    ∃ (d : SCycle α) (Rc' : SGraph α), Rc = (s(A, w), v) ::ₘ Rc' ∧
      d.edges = (s(A, B), v + u) ::ₘ Rc' ∧ d.parity = c.parity := by
  obtain ⟨Rc', hRc', hw⟩ := c.split_star hst
  have hRc : Rc = (s(A, w), v) ::ₘ Rc' := (Multiset.cons_inj_right _).mp (hc.symm.trans hRc')
  have hc' : c.edges = (s(A, w), v) ::ₘ (s(w, B), u) ::ₘ Rc' := by
    rw [hRc', Multiset.cons_swap]
  obtain ⟨d, hd, hdp, -⟩ := c.reroute hc' hw [(A, v + u)] (by simp) rfl (by simp) (by simp)
    (fun _ ↦ hAB)
  refine ⟨d, Rc', hRc, ?_, ?_⟩
  · rw [hd]; rfl
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hdp
    linear_combination (norm := f2norm) hdp

/-- **Merging two consecutive digons of the two tracks** (the inverse of `TwoTrack.split`). -/
theorem TwoTrack.merge {R : SGraph α} {A w B : α} {x y t t' : F₂}
    (h : TwoTrack (digon A w x y + R) w B t t') (hw : ¬ VMem w R) (_hwA : w ≠ A) (_hwB : w ≠ B)
    (hAB : A ≠ B) :
    TwoTrack R A B (x + t) (y + t') ∨ TwoTrack R A B (y + t) (x + t') := by
  obtain ⟨c₁, c₂, rest, R₁, R₂, hE, h₁, h₂⟩ := h
  have hR := TwoTrack.R_eq hE h₁ h₂
  have hwR : ∀ e ∈ R, w ∉ e.1 := fun e he hwe ↦ hw ⟨e, he, hwe⟩
  have hstG : star ((s(w, B), t) ::ₘ (s(w, B), t') ::ₘ (digon A w x y + R)) w =
      (s(w, B), t) ::ₘ (s(w, B), t') ::ₘ (s(A, w), x) ::ₘ (s(A, w), y) ::ₘ 0 := by
    simp only [digon, Multiset.cons_add, zero_add]
    rw [star_cons_of_mem _ (Sym2.mem_mk_left _ _), star_cons_of_mem _ (Sym2.mem_mk_left _ _),
      star_cons_of_mem _ (Sym2.mem_mk_right _ _), star_cons_of_mem _ (Sym2.mem_mk_right _ _),
      star_eq_zero_of_forall hwR]
  have hsum := hE.1.star w
  rw [hstG] at hsum
  simp only [List.map_cons, List.sum_cons] at hsum
  obtain ⟨e₁, he₁⟩ := star_pair_of_mem c₁ (by rw [h₁]; exact Multiset.mem_cons_self _ _)
    (Sym2.mem_mk_left w B)
  obtain ⟨e₂, he₂⟩ := star_pair_of_mem c₂ (by rw [h₂]; exact Multiset.mem_cons_self _ _)
    (Sym2.mem_mk_left w B)
  rw [he₁, he₂] at hsum
  have hc4 : e₁ ::ₘ e₂ ::ₘ (rest.map fun c ↦ star c.edges w).sum =
      (s(A, w), x) ::ₘ (s(A, w), y) ::ₘ 0 := by
    have := hsum.symm
    simp only [Multiset.cons_add, zero_add] at this
    rw [Multiset.cons_inj_right, Multiset.cons_swap, Multiset.cons_inj_right] at this
    exact this
  have hS : (rest.map fun c ↦ star c.edges w).sum = 0 := by
    have := congrArg Multiset.card hc4
    simp only [Multiset.card_cons, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.mp (by omega)
  rw [hS] at hc4
  have hfin : ∀ (u v u' v' : F₂), star c₁.edges w = (s(w, B), t) ::ₘ (s(A, w), u) ::ₘ 0 →
      star c₂.edges w = (s(w, B), t') ::ₘ (s(A, w), v) ::ₘ 0 →
      (s(A, w), u) ::ₘ (s(A, w), v) ::ₘ R = digon A w x y + R →
      TwoTrack R A B (u + t) (v + t') := by
    intro u v _ _ hs₁ hs₂ hd
    obtain ⟨d₁, R₁', hR₁, hd₁, hp₁⟩ := c₁.contract h₁ hs₁ hAB
    obtain ⟨d₂, R₂', hR₂, hd₂, hp₂⟩ := c₂.contract h₂ hs₂ hAB
    refine TwoTrack.mk' d₁ d₂ rest R₁' R₂' hd₁ hd₂ ?_ (hp₁.trans (hE.2 _ (by simp)))
      (hp₂.trans (hE.2 _ (by simp))) (fun c hc ↦ hE.2 c (by simp [hc]))
    have : (s(A, w), u) ::ₘ (s(A, w), v) ::ₘ R =
        (s(A, w), u) ::ₘ (s(A, w), v) ::ₘ (R₁' + R₂' + (rest.map SCycle.edges).sum) := by
      rw [hd, hR, hR₁, hR₂]; mabel
    exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp this)).symm
  rcases pair_eq_pair hc4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (hfin x y x y he₁ he₂ (by simp only [digon, Multiset.cons_add, zero_add]))
  · exact Or.inr (hfin y x y x he₁ he₂ (by
      rw [digon, Multiset.cons_add, Multiset.cons_add, zero_add, Multiset.cons_swap]))

/-! ### Lemma 2.1: chains are traversed by two cycles -/

/-- Absorbing a chain attached at the end `B` of the two tracks. -/
theorem TwoTrack.absorb {A : α} :
    ∀ (L : List (F₂ × F₂ × α)) {B : α} {R : SGraph α} {t t' : F₂},
    TwoTrack (chainFrom B L + R) A B t t' → (A :: B :: chainTail L).Nodup →
    (∀ v ∈ (B :: chainTail L).dropLast, ¬ VMem v R) →
    ∃ u u', u + u' = t + t' + chainParity L ∧ TwoTrack R A (chainEnd B L) u u'
  | [], B, R, t, t', h, _, _ => ⟨t, t', by simp, by simpa using h⟩
  | (x, y, w) :: L, B, R, t, t', h, hnd, hint => by
    have h' : TwoTrack (digon w B x y + (chainFrom w L + R)) B A t t' := by
      have := h.symm
      rw [chainFrom_cons, add_assoc, digon_swap] at this
      exact this
    simp only [chainTail_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hAB, hAw, hAL⟩, ⟨hBw, hBL⟩, hwL, hL⟩ := hnd
    have hBR : ¬ VMem B (chainFrom w L + R) := by
      rw [vmem_add]
      rintro (h | h)
      · rcases vmem_chainFrom h with h | h
        · exact hBw h
        · exact hBL h
      · exact hint B (by simp [chainTail_cons]) h
    have hint' : ∀ v ∈ (w :: chainTail L).dropLast, ¬ VMem v R := by
      intro v hv
      apply hint v
      rw [chainTail_cons, dropLast_cons_cons]
      exact List.mem_cons_of_mem _ hv
    have hnd' : (A :: w :: chainTail L).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hAw, hAL⟩, hwL, hL⟩
    rcases TwoTrack.merge h' hBR hBw (Ne.symm hAB) (Ne.symm hAw) with h1 | h1
    · obtain ⟨u, u', hu, h2⟩ := absorb L h1.symm hnd' hint'
      refine ⟨u, u', ?_, h2⟩
      rw [hu, chainParity_cons]; abel
    · obtain ⟨u, u', hu, h2⟩ := absorb L h1.symm hnd' hint'
      refine ⟨u, u', ?_, h2⟩
      rw [hu, chainParity_cons]; abel

/-- **Lemma 2.1(i)** (`lem:mark-traversal`). In an even-cycle decomposition, a chain of
digons containing an odd digon is traversed by two distinct cycles, along two paths whose
parities add up to the parity of the chain: replacing the chain by two parallel edges of
the parities of the two paths gives a two-track decomposition. -/
theorem TwoTrack.of_chain :
    ∀ (L : List (F₂ × F₂ × α)) {A : α} {R : SGraph α},
    HasECD (chainFrom A L + R) → HasOddDigon L → (A :: chainTail L).Nodup →
    (∀ v ∈ (chainTail L).dropLast, ¬ VMem v R) →
    ∃ t t', t + t' = chainParity L ∧ TwoTrack R A (chainEnd A L) t t'
  | [], _, _, _, hodd, _, _ => absurd hodd (by simp [HasOddDigon])
  | (s, t, w) :: L, A, R, h, hodd, hnd, hint => by
    have hnd₀ := hnd
    simp only [chainTail_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hAw, hAL⟩, hwL, hL⟩ := hnd
    by_cases hst : s = t
    · subst hst
      have hoddL : HasOddDigon L := by
        obtain ⟨d, hd, hne⟩ := hodd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact absurd rfl hne
        · exact ⟨d, hd, hne⟩
      have hLne : L ≠ [] := by rintro rfl; simp [HasOddDigon] at hoddL
      have hwR : ¬ VMem w R := hint w (by
        obtain ⟨d, L', rfl⟩ := List.exists_cons_of_ne_nil hLne
        obtain ⟨a, b, c⟩ := d
        simp)
      have h' : HasECD (chainFrom w L + (digon A w s s + R)) := by
        rw [chainFrom_cons] at h
        exact h.congr (by abel)
      have hint' : ∀ v ∈ (chainTail L).dropLast, ¬ VMem v (digon A w s s + R) := by
        intro v hv
        have hvL : v ∈ chainTail L := List.mem_of_mem_dropLast hv
        rw [vmem_add]
        rintro (h | h)
        · rcases vmem_digon h with rfl | rfl
          · exact hAL hvL
          · exact hwL hvL
        · refine hint v ?_ h
          obtain ⟨d, L', rfl⟩ := List.exists_cons_of_ne_nil hLne
          obtain ⟨a, b, c⟩ := d
          simp only [chainTail_cons, dropLast_cons_cons] at hv ⊢
          exact List.mem_cons_of_mem _ hv
      obtain ⟨u, u', hu, h2⟩ := of_chain L h' hoddL (List.nodup_cons.mpr ⟨hwL, hL⟩) hint'
      have hend : chainEnd w L ∈ chainTail L := chainEnd_mem_tail w hLne
      rcases TwoTrack.merge h2 hwR (Ne.symm hAw) (fun h ↦ hwL (h ▸ hend))
          (fun h ↦ hAL (h ▸ hend)) with h3 | h3
      · refine ⟨_, _, ?_, h3⟩
        rw [chainParity_cons]; linear_combination (norm := f2norm) hu
      · refine ⟨_, _, ?_, h3⟩
        rw [chainParity_cons]; linear_combination (norm := f2norm) hu
    · have ht : t = s + 1 := F₂_eq_add_one_of_ne t s (Ne.symm hst)
      subst ht
      have h1 : TwoTrack (chainFrom w L + R) A w s (s + 1) := by
        apply twoTrack_of_odd
        rw [chainFrom_cons] at h
        exact h.congr (by abel)
      have hint' : ∀ v ∈ (w :: chainTail L).dropLast, ¬ VMem v R := by
        intro v hv; exact hint v hv
      obtain ⟨u, u', hu, h2⟩ := TwoTrack.absorb L h1 hnd₀ hint'
      exact ⟨u, u', by rw [hu, chainParity_cons], h2⟩

/-- Changing the order of the two signs of some digons of a chain, so that the first signs
add up to a prescribed value; this needs an odd digon (paper, proof of Lemma 2.1(ii)). -/
theorem exists_orient : ∀ (L : List (F₂ × F₂ × α)), HasOddDigon L → ∀ t₀ : F₂,
    ∃ L₀ : List (F₂ × F₂ × α), (∀ x, chainFrom x L₀ = chainFrom x L) ∧
      chainTail L₀ = chainTail L ∧ (∀ x, chainEnd x L₀ = chainEnd x L) ∧
      chainParity L₀ = chainParity L ∧ HasOddDigon L₀ ∧ chainFirst L₀ = t₀
  | [], hodd, _ => absurd hodd (by simp [HasOddDigon])
  | (s, t, w) :: L, hodd, t₀ => by
    by_cases hL : HasOddDigon L
    · obtain ⟨L₀, h1, h2, h3, h4, h5, h6⟩ := exists_orient L hL (t₀ + s)
      refine ⟨(s, t, w) :: L₀, by simp [h1], by simp [h2], by simp [h3], by simp [h4], ?_, ?_⟩
      · obtain ⟨d, hd, hne⟩ := h5; exact ⟨d, List.mem_cons_of_mem _ hd, hne⟩
      · rw [chainFirst_cons, h6]; abel_nf; simp [F₂_two]
    · have hst : s ≠ t := by
        obtain ⟨d, hd, hne⟩ := hodd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hne
        · exact absurd ⟨d, hd, hne⟩ hL
      by_cases h0 : s + chainFirst L = t₀
      · exact ⟨(s, t, w) :: L, fun _ ↦ rfl, rfl, fun _ ↦ rfl, rfl, hodd, by simpa using h0⟩
      · refine ⟨(t, s, w) :: L, fun x ↦ by simp [digon_comm], rfl, fun _ ↦ rfl,
          by simp [add_comm], ⟨(t, s, w), List.mem_cons_self, Ne.symm hst⟩, ?_⟩
        rw [chainFirst_cons]
        have := F₂_eq_add_one_of_ne _ _ h0
        rw [F₂_eq_add_one_of_ne t s (Ne.symm hst)]
        linear_combination (norm := f2norm) this

/-- **Lemma 2.1(ii)**, in the form used in the paper: the two tracks can be extended along
any chain, the digon edges being distributed as prescribed by the order of their signs. -/
theorem TwoTrack.expand :
    ∀ (L : List (F₂ × F₂ × α)) {A : α} {R : SGraph α} {t t' : F₂},
    L ≠ [] → TwoTrack R A (chainEnd A L) t t' → (A :: chainTail L).Nodup →
    (∀ v ∈ (chainTail L).dropLast, ¬ VMem v R) →
    chainFirst L = t → chainSecond L = t' → HasECD (chainFrom A L + R)
  | [], _, _, _, _, h, _, _, _, _, _ => absurd rfl h
  | [(x, y, B)], A, R, t, t', _, h, _, _, h1, h2 => by
      simp only [chainFirst_cons, chainFirst_nil, add_zero, chainSecond_cons, chainSecond_nil]
        at h1 h2
      subst h1 h2
      simpa using h.finish
  | (x, y, w) :: d :: L, A, R, t, t', _, h, hnd, hint, h1, h2 => by
      obtain ⟨a, b, c⟩ := d
      simp only [chainTail_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨hAw, hAc, hAL⟩, ⟨hwc, hwL⟩, hcL, hL⟩ := hnd
      have hwR : ¬ VMem w R := hint w (by simp)
      have hend : chainEnd w ((a, b, c) :: L) ∈ c :: chainTail L :=
        chainEnd_mem_tail w (L := (a, b, c) :: L) (by simp)
      have h' := h.split (w := w) hwR (Ne.symm hAw) (by
        intro hw
        simp only [chainEnd_cons] at hw
        rw [chainEnd_cons] at hend
        rcases List.mem_cons.mp (hw ▸ hend) with h | h
        · exact hwc h
        · exact hwL h) x y
      have hnd' : (w :: chainTail ((a, b, c) :: L)).Nodup := by
        simp only [chainTail_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hwc, hwL⟩, hcL, hL⟩
      have hint' : ∀ v ∈ (chainTail ((a, b, c) :: L)).dropLast, ¬ VMem v (digon A w x y + R) := by
        intro v hv
        have hv' : v ∈ c :: chainTail L := List.mem_of_mem_dropLast hv
        rw [vmem_add]
        rintro (h | h)
        · rcases vmem_digon h with rfl | rfl
          · rcases List.mem_cons.mp hv' with h | h
            · exact hAc h
            · exact hAL h
          · rcases List.mem_cons.mp hv' with h | h
            · exact hwc h
            · exact hwL h
        · refine hint v ?_ h
          simp only [chainTail_cons, dropLast_cons_cons] at hv ⊢
          exact List.mem_cons_of_mem _ hv
      have := expand ((a, b, c) :: L) (by simp) h' hnd' hint'
        (by simp only [chainFirst_cons] at h1 ⊢; rw [← h1]; abel_nf; simp [F₂_two])
        (by simp only [chainSecond_cons] at h2 ⊢; rw [← h2]; abel_nf; simp [F₂_two])
      rw [chainFrom_cons]
      exact this.congr (by abel)

/-- **Replacing a chain by another chain** with the same ends and the same parity, both
containing an odd digon (Lemma 2.1, as used in the proofs of Lemmas 2.4 and 3.1). -/
theorem HasECD.chain_restore {R : SGraph α} {A : α} {L L' : List (F₂ × F₂ × α)}
    (h : HasECD (chainFrom A L + R)) (hodd : HasOddDigon L) (hnd : (A :: chainTail L).Nodup)
    (hint : ∀ v ∈ (chainTail L).dropLast, ¬ VMem v R)
    (hodd' : HasOddDigon L') (hnd' : (A :: chainTail L').Nodup)
    (hint' : ∀ v ∈ (chainTail L').dropLast, ¬ VMem v R)
    (hend : chainEnd A L' = chainEnd A L) (hpar : chainParity L' = chainParity L) :
    HasECD (chainFrom A L' + R) := by
  obtain ⟨t, t', htt, hT⟩ := TwoTrack.of_chain L h hodd hnd hint
  obtain ⟨L₀, h1, h2, h3, h4, -, h6⟩ := exists_orient L' hodd' t
  have hL₀ : L₀ ≠ [] := by
    rintro rfl
    obtain ⟨d, hd, -⟩ := hodd'
    have : chainTail L' = [] := by rw [← h2]; rfl
    simp [chainTail] at this
    subst this
    simp at hd
  rw [← h1]
  refine TwoTrack.expand L₀ hL₀ (by rw [h3, hend]; exact hT) (by rw [h2]; exact hnd')
    (by rw [h2]; exact hint') h6 ?_
  have := chainFirst_add_chainSecond L₀
  rw [h4, hpar, ← htt, h6] at this
  linear_combination (norm := f2norm) this

/-! ### The two paths of a chain -/

/-- The steps of the path through a chain that uses the first edge of every digon. -/
def chainSteps : α → List (F₂ × F₂ × α) → List (α × F₂)
  | _, [] => []
  | x, (s, _, w) :: L => (x, s) :: chainSteps w L

/-- Exchange the two signs of every digon. -/
def chainSwap (L : List (F₂ × F₂ × α)) : List (F₂ × F₂ × α) := L.map fun d ↦ (d.2.1, d.1, d.2.2)

@[simp] theorem chainSwap_nil : chainSwap ([] : List (F₂ × F₂ × α)) = [] := rfl
@[simp] theorem chainSwap_cons (s t : F₂) (w : α) (L : List (F₂ × F₂ × α)) :
    chainSwap ((s, t, w) :: L) = (t, s, w) :: chainSwap L := rfl

@[simp] theorem chainTail_chainSwap (L : List (F₂ × F₂ × α)) : chainTail (chainSwap L) = chainTail L := by
  induction L with
  | nil => rfl
  | cons d L ih => obtain ⟨s, t, w⟩ := d; simp [ih]

@[simp] theorem chainEnd_chainSwap (x : α) (L : List (F₂ × F₂ × α)) :
    chainEnd x (chainSwap L) = chainEnd x L := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih => obtain ⟨s, t, w⟩ := d; simp [ih]

@[simp] theorem chainFirst_chainSwap (L : List (F₂ × F₂ × α)) :
    chainFirst (chainSwap L) = chainSecond L := by
  induction L with
  | nil => rfl
  | cons d L ih => obtain ⟨s, t, w⟩ := d; simp [ih]

@[simp] theorem length_chainSwap (L : List (F₂ × F₂ × α)) : (chainSwap L).length = L.length := by
  simp [chainSwap]

theorem chainSteps_fst (x : α) (L : List (F₂ × F₂ × α)) :
    (chainSteps x L).map Prod.fst = (x :: chainTail L).dropLast := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih =>
    obtain ⟨s, t, w⟩ := d
    simp only [chainSteps, List.map_cons, chainTail_cons, ih w, dropLast_cons_cons]

theorem chainSteps_snd_sum (x : α) (L : List (F₂ × F₂ × α)) :
    ((chainSteps x L).map Prod.snd).sum = chainFirst L := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih => obtain ⟨s, t, w⟩ := d; simp [chainSteps, ih]

theorem length_chainSteps (x : α) (L : List (F₂ × F₂ × α)) : (chainSteps x L).length = L.length := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih => obtain ⟨s, t, w⟩ := d; simp [chainSteps, ih]

theorem firstOr_chainSteps (x : α) (L : List (F₂ × F₂ × α)) :
    firstOr (chainSteps x L) (chainEnd x L) = x := by
  cases L with
  | nil => rfl
  | cons d L => obtain ⟨s, t, w⟩ := d; rfl

theorem firstOr_chainSteps_of_ne (x : α) {L : List (F₂ × F₂ × α)} (h : L ≠ []) (z : α) :
    firstOr (chainSteps x L) z = x := by
  cases L with
  | nil => exact absurd rfl h
  | cons d L => obtain ⟨s, t, w⟩ := d; rfl

theorem chainSteps_edges (x : α) (L : List (F₂ × F₂ × α)) :
    (pathEdges (chainSteps x L) (chainEnd x L) : SGraph α) +
      (pathEdges (chainSteps x (chainSwap L)) (chainEnd x L) : SGraph α) = chainFrom x L := by
  induction L generalizing x with
  | nil => rfl
  | cons d L ih =>
    obtain ⟨s, t, w⟩ := d
    have h1 := firstOr_chainSteps w L
    have h2 := firstOr_chainSteps w (chainSwap L)
    rw [chainEnd_chainSwap] at h2
    simp only [chainSteps, chainSwap_cons, chainEnd_cons, pathEdges, h1, h2, chainFrom_cons,
      ← ih w, digon]
    mabel

theorem nodup_rotate_last {l : List α} (hl : l ≠ []) (hnd : l.Nodup) :
    (l.getLast hl :: l.dropLast).Nodup := by
  have : l = l.dropLast ++ [l.getLast hl] := (List.dropLast_append_getLast hl).symm
  rw [this] at hnd
  exact (List.nodup_append_comm.mp hnd)

/-- The path of a chain closed up into a cycle by the edge `x`–`(end)`. -/
theorem twoTrack_chain {A : α} {L : List (F₂ × F₂ × α)} (hL : L ≠ [])
    (hnd : (A :: chainTail L).Nodup) :
    TwoTrack (chainFrom A L) A (chainEnd A L) (chainFirst L) (chainSecond L) := by
  have hlast : chainEnd A L = (A :: chainTail L).getLast (List.cons_ne_nil _ _) :=
    chainEnd_eq_getLast A L
  have hverts : ∀ L' : List (F₂ × F₂ × α), chainTail L' = chainTail L →
      ((chainSteps A L' ++ [(chainEnd A L, (0 : F₂))]).map Prod.fst).Nodup := by
    intro L' hL'
    rw [List.map_append, chainSteps_fst, hL', hlast]
    simp only [List.map_cons, List.map_nil]
    rw [List.dropLast_append_getLast]
    exact hnd
  have mk : ∀ (L' : List (F₂ × F₂ × α)) (u : F₂), chainTail L' = chainTail L → L' ≠ [] →
      chainEnd A L' = chainEnd A L → chainFirst L' = u →
      ∃ c : SCycle α, c.edges = (s(A, chainEnd A L), u) ::ₘ
        (pathEdges (chainSteps A L') (chainEnd A L) : SGraph α) ∧ c.parity = 0 := by
    intro L' u hL' hne hend hfirst
    have hnd' := hverts L' hL'
    refine ⟨{ steps := chainSteps A L' ++ [(chainEnd A L, u)], two_le := ?_, nodup := ?_ }, ?_, ?_⟩
    · have : 1 ≤ L'.length := List.length_pos_iff.mpr hne
      simp [length_chainSteps]; omega
    · simpa using hnd'
    · simp only [SCycle.edges]
      rw [cycEdges_eq _ A, firstOr_append, firstOr_cons, firstOr_chainSteps_of_ne A hne,
        pathEdges_append, firstOr_cons]
      simp only [pathEdges, firstOr_nil]
      rw [Sym2.eq_swap]
      mabel
    · simp only [SCycle.parity, List.map_append, List.sum_append, chainSteps_snd_sum, hfirst,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact F₂_add_self u
  obtain ⟨c₁, h₁, hp₁⟩ := mk L (chainFirst L) rfl hL rfl rfl
  obtain ⟨c₂, h₂, hp₂⟩ := mk (chainSwap L) (chainSecond L) (by simp)
    (by simpa [chainSwap] using hL) (by simp) (by simp)
  refine TwoTrack.mk' c₁ c₂ [] _ _ h₁ h₂ ?_ hp₁ hp₂ (by simp)
  simp only [List.map_nil, List.sum_nil, add_zero]
  exact chainSteps_edges A L

/-- A chain all of whose digons are even, with consecutive vertices distinct, is a union of
even digons. -/
theorem hasECD_even_chain : ∀ {x : α} {L : List (F₂ × F₂ × α)}, (∀ d ∈ L, d.1 = d.2.1) →
    (x :: chainTail L).IsChain (· ≠ ·) → HasECD (chainFrom x L)
  | _, [], _, _ => hasECD_zero
  | x, (s, t, w) :: L, he, hc => by
    have hst : s = t := he _ List.mem_cons_self
    subst hst
    simp only [chainTail_cons, List.isChain_cons_cons] at hc
    rw [chainFrom_cons]
    refine HasECD.add ?_ (hasECD_even_chain (fun d hd ↦ he d (List.mem_cons_of_mem _ hd)) hc.2)
    let c : SCycle α :=
      { steps := [(x, s), (w, s)]
        two_le := by simp
        nodup := by simpa using hc.1 }
    have := hasECD_cycle c (by simp [c, SCycle.parity, F₂_add_self])
    refine this.congr ?_
    simp only [c, SCycle.edges, cycEdges, pathEdges, firstOr_cons, firstOr_nil, digon]
    rw [Sym2.eq_swap (a := w)]
    rfl

/-- **Lemma 2.3** (`lem:digon-cycle`). A cyclic chain of `r ≥ 2` digons of parity `0` has an
even-cycle decomposition. The cyclic chain is given as a chain from `A` back to `A`. -/
theorem hasECD_cyclic_chain {A : α} {L : List (F₂ × F₂ × α)} (h2 : 2 ≤ L.length)
    (hend : chainEnd A L = A) (hnd : (chainTail L).Nodup) (hpar : chainParity L = 0) :
    HasECD (chainFrom A L) := by
  have hL : L ≠ [] := by rintro rfl; simp at h2
  have htl : chainTail L ≠ [] := by simpa [chainTail] using hL
  have hlast : (chainTail L).getLast htl = A := by
    rw [← hend, chainEnd_eq_getLast, List.getLast_cons htl]
  have hrot : (A :: (chainTail L).dropLast).Nodup := by
    have := nodup_rotate_last htl hnd
    rwa [hlast] at this
  by_cases hodd : HasOddDigon L
  · obtain ⟨L₀, h1, h2', h3, h4, -, h6⟩ := exists_orient L hodd 0
    have hL₀ : L₀ ≠ [] := by
      rintro rfl
      have : chainTail L = [] := by rw [← h2']; rfl
      exact htl this
    have hlen₀ : L₀.length = L.length := by
      have := congrArg List.length h2'
      simpa [chainTail] using this
    have mk : ∀ (L' : List (F₂ × F₂ × α)), chainTail L' = chainTail L → L' ≠ [] →
        L'.length = L.length → chainFirst L' = 0 →
        ∃ c : SCycle α, c.edges = (pathEdges (chainSteps A L') A : SGraph α) ∧ c.parity = 0 := by
      intro L' hL' hne hlen hfirst
      have htwo : 2 ≤ (chainSteps A L').length := by rw [length_chainSteps, hlen]; exact h2
      have hnodup : ((chainSteps A L').map Prod.fst).Nodup := by
        rw [chainSteps_fst, hL', List.dropLast_cons_of_ne_nil htl]; exact hrot
      refine ⟨⟨chainSteps A L', htwo, hnodup⟩, ?_, ?_⟩
      · simp only [SCycle.edges]
        rw [cycEdges_eq _ A, firstOr_chainSteps_of_ne A hne]
      · simp only [SCycle.parity, chainSteps_snd_sum, hfirst]
    obtain ⟨c₁, hc₁, hp₁⟩ := mk L₀ h2' hL₀ hlen₀ h6
    have hsec : chainSecond L₀ = 0 := by
      have := chainFirst_add_chainSecond L₀
      rw [h6, h4, hpar, zero_add] at this
      exact this
    obtain ⟨c₂, hc₂, hp₂⟩ := mk (chainSwap L₀) (by simp [h2'])
      (by simpa [chainSwap] using hL₀) (by simp [hlen₀]) (by simp [hsec])
    refine ⟨[c₁, c₂], ?_, ?_⟩
    · simp only [IsDecomp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        hc₁, hc₂]
      have := chainSteps_edges A L₀
      rw [h3, hend] at this
      rw [this, h1]
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hp₁
      · exact hp₂
  · refine hasECD_even_chain (fun d hd ↦ ?_) ?_
    · by_contra h; exact hodd ⟨d, hd, h⟩
    · have hpw : (chainTail L).Pairwise (· ≠ ·) := hnd
      refine List.isChain_cons.mpr ⟨?_, hpw.isChain⟩
      intro y hy
      have hlen2 : 2 ≤ (chainTail L).length := by simpa [chainTail] using h2
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil htl
      have hy' : y = a := by rw [hal] at hy; simpa [eq_comm] using hy
      subst hy'
      have hl : l ≠ [] := by rintro rfl; rw [hal] at hlen2; simp at hlen2
      have key : ∀ (m : List α) (hm : m ≠ []), m = y :: l → m.getLast hm ∈ l := by
        rintro m hm rfl; rw [List.getLast_cons hl]; exact List.getLast_mem hl
      have hA : A ∈ l := hlast ▸ key _ htl hal
      rw [hal] at hnd
      intro h
      exact (List.nodup_cons.mp hnd).1 (h ▸ hA)

end GraphPuzzles.EvenCycles
