module

public import GraphPuzzles.PrimitiveSnark.JunctionThread

@[expose] public section

/-!
# Basic properties of the junction

Every kept thread is an edge of the junction whose two ends are the two ends at vertices of
the thread.  So the half-edges of `M * N` at a vertex `x` correspond bijectively to the ends at
`x` in the disjoint union (`halfMap`), that is, to the half-edges of `M` or `N` at the vertex.
Consequences: the junction is closed, it is cubic when `M` and `N` are, it has
`|V(M)| + |V(N)|` vertices, and its colourings are the pairs of colourings of `M` and `N` that
agree on matched free ends (`junction_colourable_iff'`); a colouring of a pole of the junction
restricts to the vertices of `M` it contains (`pull_isColouringAt`).
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace JunctionAux

open Finset FinGraph

section Basic

variable {M N : FinGraph} {σ : freeEnds M ≃ freeEnds N}

/-! ## Representatives of threads -/

variable (σ) in
/-- The smallest tagged edge of the thread of `a`. -/
noncomputable def rep (a : ℕ) : ℕ :=
  if h : (thread M N σ a).Nonempty then (thread M N σ a).min' h else a

theorem rep_mem {a : ℕ} (ha : a ∈ unionEdges M N) : rep σ a ∈ thread M N σ a := by
  have h : (thread M N σ a).Nonempty := ⟨a, self_mem_thread ha⟩
  unfold rep
  rw [dite_eq_left h]
  exact min'_mem _ _

theorem rep_le {a b : ℕ} (hb : b ∈ thread M N σ a) : rep σ a ≤ b := by
  have h : (thread M N σ a).Nonempty := ⟨b, hb⟩
  unfold rep
  rw [dite_eq_left h]
  exact min'_le _ _ hb

theorem rep_eq_of_mem {a b : ℕ} (hb : b ∈ thread M N σ a) : rep σ b = rep σ a := by
  have h := thread_eq_of_mem hb
  have hne : (thread M N σ b).Nonempty := ⟨b, by rw [h]; exact hb⟩
  have hne' : (thread M N σ a).Nonempty := ⟨b, hb⟩
  unfold rep
  rw [dite_eq_left hne, dite_eq_left hne']
  simp only [h]

theorem thread_rep {a : ℕ} (ha : a ∈ unionEdges M N) : thread M N σ (rep σ a) = thread M N σ a :=
  thread_eq_of_mem (rep_mem ha)

theorem threadEnds_rep {a : ℕ} (ha : a ∈ unionEdges M N) :
    threadEnds M N σ (rep σ a) = threadEnds M N σ a :=
  threadEnds_eq_of_mem (rep_mem ha)

theorem mem_junction_Es {a : ℕ} :
    a ∈ (junction M N σ).Es ↔
      a ∈ unionEdges M N ∧ (∀ b ∈ thread M N σ a, a ≤ b) ∧ (threadEnds M N σ a).Nonempty := by
  simp only [junction, mem_filter]

theorem junction_Vs : (junction M N σ).Vs = M.Vs.image tagL ∪ N.Vs.image tagR := rfl

theorem junction_Es_subset : (junction M N σ).Es ⊆ unionEdges M N :=
  fun _ ha ↦ (mem_junction_Es.mp ha).1

theorem rep_mem_Es {a : ℕ} (ha : a ∈ unionEdges M N) (hne : (threadEnds M N σ a).Nonempty) :
    rep σ a ∈ (junction M N σ).Es := by
  refine mem_junction_Es.mpr ⟨thread_subset a (rep_mem ha), ?_, ?_⟩
  · intro b hb
    rw [thread_rep ha] at hb
    exact rep_le hb
  · rw [threadEnds_rep ha]
    exact hne

theorem rep_of_mem_Es {a : ℕ} (ha : a ∈ (junction M N σ).Es) : rep σ a = a := by
  obtain ⟨hU, hmin, -⟩ := mem_junction_Es.mp ha
  exact le_antisymm (rep_le (self_mem_thread hU)) (hmin _ (rep_mem hU))

/-! ## The two ends of a kept thread -/

variable (σ) in
/-- The smaller code of an end at a vertex of the thread. -/
noncomputable def lo (a : ℕ) : ℕ :=
  if h : (threadEnds M N σ a).Nonempty then (threadEnds M N σ a).min' h else 0

variable (σ) in
/-- The larger code of an end at a vertex of the thread. -/
noncomputable def hi (a : ℕ) : ℕ :=
  if h : (threadEnds M N σ a).Nonempty then (threadEnds M N σ a).max' h else 0

theorem lo_eq_of {a b : ℕ} (h : threadEnds M N σ a = threadEnds M N σ b) : lo σ a = lo σ b := by
  unfold lo
  simp only [h]

theorem hi_eq_of {a b : ℕ} (h : threadEnds M N σ a = threadEnds M N σ b) : hi σ a = hi σ b := by
  unfold hi
  simp only [h]

theorem junction_ends {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) (i : Fin 2) :
    (junction M N σ).ends a i = codeVertex M N (if i = 0 then lo σ a else hi σ a) := by
  simp only [junction, lo, hi, dite_eq_left hne]

theorem junction_ends_zero {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) :
    (junction M N σ).ends a 0 = codeVertex M N (lo σ a) := by
  rw [junction_ends hne, ite_eq_left rfl]

theorem junction_ends_one {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) :
    (junction M N σ).ends a 1 = codeVertex M N (hi σ a) := by
  rw [junction_ends hne, ite_eq_right (by decide)]

theorem lo_mem {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) : lo σ a ∈ threadEnds M N σ a := by
  unfold lo; rw [dite_eq_left hne]; exact min'_mem _ _

theorem hi_mem {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) : hi σ a ∈ threadEnds M N σ a := by
  unfold hi; rw [dite_eq_left hne]; exact max'_mem _ _

theorem lo_ne_hi {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) : lo σ a ≠ hi σ a := by
  unfold lo hi
  rw [dite_eq_left hne, dite_eq_left hne]
  exact (min'_lt_max'_of_card _ (by rw [card_threadEnds hne]; omega)).ne

theorem threadEnds_eq_pair {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) :
    threadEnds M N σ a = {lo σ a, hi σ a} := by
  symm
  apply eq_of_subset_of_card_le
  · intro c hc
    rw [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact lo_mem hne
    · exact hi_mem hne
  · rw [card_threadEnds hne, card_pair (lo_ne_hi hne)]

theorem mem_threadEnds_iff {a c : ℕ} (hne : (threadEnds M N σ a).Nonempty) :
    c ∈ threadEnds M N σ a ↔ c = lo σ a ∨ c = hi σ a := by
  rw [threadEnds_eq_pair hne, mem_insert, mem_singleton]

/-- Two distinct ends at vertices of a kept thread are its two ends. -/
theorem threadEnds_eq_of_two {a c d : ℕ} (hc : c ∈ threadEnds M N σ a) (hd : d ∈ threadEnds M N σ a)
    (hcd : c ≠ d) : threadEnds M N σ a = {c, d} := by
  apply eq_of_subset_of_card_le
  · intro x hx
    have hne : (threadEnds M N σ a).Nonempty := ⟨c, hc⟩
    rw [mem_threadEnds_iff hne] at hx hc hd
    rw [mem_insert, mem_singleton]
    rcases hx with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      simp_all
  · rw [card_pair hcd, card_threadEnds ⟨c, hc⟩]

theorem codeVertex_code (p : ℕ × Fin 2) :
    codeVertex M N (code p) = (tagEnd M N p.1 p.2).getD 0 := by
  show (tagEnd M N (decode (code p)).1 (decode (code p)).2).getD 0 = _
  rw [decode_code]

theorem tagEnd_mem_Vs {p : ℕ × Fin 2} {x : ℕ} (h : tagEnd M N p.1 p.2 = some x) :
    x ∈ (junction M N σ).Vs := by
  rw [junction_Vs]
  unfold tagEnd at h
  split_ifs at h with h0 hv hv
  · cases h; exact mem_union_left _ (mem_image_of_mem _ hv)
  · cases h; exact mem_union_right _ (mem_image_of_mem _ hv)

theorem getD_of_isSome {o : Option ℕ} (h : o.isSome) : o = some (o.getD 0) := by
  cases o with
  | none => simp at h
  | some x => rfl

/-- The vertex at an end at a vertex of a thread. -/
theorem codeVertex_spec {a c : ℕ} (hc : c ∈ threadEnds M N σ a) :
    tagEnd M N (decode c).1 (decode c).2 = some (codeVertex M N c) := by
  rw [mem_threadEnds] at hc
  rw [← code_decode c, codeVertex_code, decode_code]
  exact getD_of_isSome hc.2

theorem junction_isClosed : (junction M N σ).IsClosed := by
  intro a ha i
  have hne := (mem_junction_Es.mp ha).2.2
  rw [junction_ends hne]
  have hm : (if i = 0 then lo σ a else hi σ a) ∈ threadEnds M N σ a := by
    split_ifs
    · exact lo_mem hne
    · exact hi_mem hne
  exact tagEnd_mem_Vs (codeVertex_spec hm)

theorem junction_card : (junction M N σ).Vs.card = M.Vs.card + N.Vs.card := by
  rw [junction_Vs, card_union_of_disjoint]
  · rw [card_image_of_injective _ (fun _ _ h ↦ tagL_inj h),
      card_image_of_injective _ (fun _ _ h ↦ tagR_inj h)]
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨u, -, rfl⟩ := mem_image.mp hx
    obtain ⟨v, -, h⟩ := mem_image.mp hx'
    exact tagL_ne_tagR u v h.symm

/-! ## Half-edges of the junction -/

variable (M N) in
/-- The ends of the disjoint union at the vertex `x`. -/
def vEnds (x : ℕ) : Finset (ℕ × Fin 2) :=
  (unionEdges M N ×ˢ (univ : Finset (Fin 2))).filter fun p ↦ tagEnd M N p.1 p.2 = some x

theorem mem_vEnds {x : ℕ} {p : ℕ × Fin 2} :
    p ∈ vEnds M N x ↔ p.1 ∈ unionEdges M N ∧ tagEnd M N p.1 p.2 = some x := by
  simp [vEnds]

variable (σ) in
/-- Which end of the junction edge an end at a vertex of the union becomes. -/
noncomputable def slot (p : ℕ × Fin 2) : Fin 2 := if code p = lo σ p.1 then 0 else 1

variable (σ) in
/-- The half-edge of the junction given by an end at a vertex of the union. -/
noncomputable def halfMap (p : ℕ × Fin 2) : ℕ × Fin 2 := (rep σ p.1, slot σ p)

theorem code_mem_of_vEnds {x : ℕ} {p : ℕ × Fin 2} (hp : p ∈ vEnds M N x) :
    code p ∈ threadEnds M N σ p.1 := by
  rw [mem_vEnds] at hp
  rw [code_mem_threadEnds]
  exact ⟨self_mem_thread hp.1, by rw [hp.2]; rfl⟩

theorem halfMap_mem {x : ℕ} {p : ℕ × Fin 2} (hp : p ∈ vEnds M N x) :
    halfMap σ p ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x := by
  have hc := code_mem_of_vEnds (σ := σ) hp
  have hU := (mem_vEnds.mp hp).1
  have hne : (threadEnds M N σ p.1).Nonempty := ⟨_, hc⟩
  have hr := threadEnds_rep (σ := σ) hU
  have hner : (threadEnds M N σ (rep σ p.1)).Nonempty := by rw [hr]; exact hne
  rw [mem_halfEdgesIn]
  refine ⟨rep_mem_Es hU hne, ?_⟩
  unfold halfMap
  simp only
  rw [junction_ends hner, lo_eq_of hr, hi_eq_of hr]
  have hx : codeVertex M N (code p) = x := by
    rw [codeVertex_code, (mem_vEnds.mp hp).2]
    rfl
  unfold slot
  by_cases h : code p = lo σ p.1
  · rw [ite_eq_left h, ite_eq_left rfl, ← h, hx]
  · rw [ite_eq_right h, ite_eq_right (by decide)]
    rcases (mem_threadEnds_iff hne).mp hc with h' | h'
    · exact absurd h' h
    · rw [← h', hx]

theorem halfMap_inj {x y : ℕ} {p q : ℕ × Fin 2} (hp : p ∈ vEnds M N x) (hq : q ∈ vEnds M N y)
    (h : halfMap σ p = halfMap σ q) : p = q := by
  have hpU := (mem_vEnds.mp hp).1
  have hqU := (mem_vEnds.mp hq).1
  have hr : rep σ p.1 = rep σ q.1 := congrArg Prod.fst h
  have hs : slot σ p = slot σ q := congrArg Prod.snd h
  have hth : thread M N σ p.1 = thread M N σ q.1 := by
    rw [← thread_rep hpU, ← thread_rep hqU, hr]
  have hte : threadEnds M N σ p.1 = threadEnds M N σ q.1 := by
    unfold threadEnds; rw [hth]
  have hcp := code_mem_of_vEnds (σ := σ) hp
  have hcq := code_mem_of_vEnds (σ := σ) hq
  have hne : (threadEnds M N σ p.1).Nonempty := ⟨_, hcp⟩
  rw [← hte] at hcq
  have hlo : lo σ q.1 = lo σ p.1 := lo_eq_of hte.symm
  apply code_inj
  unfold slot at hs
  rw [hlo] at hs
  by_cases h1 : code p = lo σ p.1
  · rw [ite_eq_left h1] at hs
    by_cases h2 : code q = lo σ p.1
    · rw [h1, h2]
    · rw [ite_eq_right h2] at hs; exact absurd hs (by decide)
  · rw [ite_eq_right h1] at hs
    by_cases h2 : code q = lo σ p.1
    · rw [ite_eq_left h2] at hs; exact absurd hs (by decide)
    · rcases (mem_threadEnds_iff hne).mp hcp with h' | h'
      · exact absurd h' h1
      rcases (mem_threadEnds_iff hne).mp hcq with h'' | h''
      · exact absurd h'' h2
      rw [h', h'']

theorem halfMap_surj {x : ℕ} {h : ℕ × Fin 2}
    (hh : h ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x) :
    ∃ p ∈ vEnds M N x, halfMap σ p = h := by
  obtain ⟨⟨a, j⟩, hhm⟩ : ∃ q, h = q := ⟨h, rfl⟩
  subst hhm
  rw [mem_halfEdgesIn] at hh
  obtain ⟨ha, hend⟩ := hh
  simp only at ha hend
  have hne := (mem_junction_Es.mp ha).2.2
  have haU := (mem_junction_Es.mp ha).1
  set c := if j = 0 then lo σ a else hi σ a with hcdef
  have hc : c ∈ threadEnds M N σ a := by
    rw [hcdef]; split_ifs
    · exact lo_mem hne
    · exact hi_mem hne
  rw [junction_ends hne, ← hcdef] at hend
  have hspec := codeVertex_spec hc
  rw [hend] at hspec
  have hc' := hc
  rw [mem_threadEnds] at hc'
  refine ⟨decode c, mem_vEnds.mpr ⟨thread_subset a hc'.1, hspec⟩, ?_⟩
  unfold halfMap
  have hrep : rep σ (decode c).1 = a := by
    rw [rep_eq_of_mem hc'.1, rep_of_mem_Es ha]
  have hte : threadEnds M N σ (decode c).1 = threadEnds M N σ a := threadEnds_eq_of_mem hc'.1
  rw [hrep]
  refine Prod.ext rfl ?_
  simp only
  unfold slot
  rw [code_decode, lo_eq_of hte]
  rcases fin2_cases j with rfl | rfl
  · rw [ite_eq_left (by rw [hcdef]; rfl)]
  · rw [ite_eq_right]
    rw [hcdef]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
    exact (lo_ne_hi hne).symm

theorem card_halfEdgesIn_junction (x : ℕ) :
    ((junction M N σ).halfEdgesIn (junction M N σ).Es x).card = (vEnds M N x).card := by
  symm
  apply card_bij (fun p _ ↦ halfMap σ p)
  · intro p hp
    exact halfMap_mem hp
  · intro p hp q hq h
    exact halfMap_inj hp hq h
  · intro h hh
    obtain ⟨p, hp, rfl⟩ := halfMap_surj hh
    exact ⟨p, hp, rfl⟩

theorem mem_vEnds_tagL {w : ℕ} (hw : w ∈ M.Vs) {p : ℕ × Fin 2} :
    p ∈ vEnds M N (tagL w) ↔ ∃ h ∈ M.halfEdgesIn M.Es w, p = (tagL h.1, h.2) := by
  rw [mem_vEnds]
  constructor
  · rintro ⟨hU, hp⟩
    rcases mod_two_cases p.1 with h0 | h1
    · have he : p.1 / 2 ∈ M.Es := by
        rcases (mem_unionEdges.mp hU) with h | h
        · exact h.2
        · omega
      have hp' := hp
      rw [← tagL_of_even h0, tagEnd_tagL] at hp'
      split_ifs at hp' with hv
      refine ⟨(p.1 / 2, p.2), mem_halfEdgesIn.mpr ⟨he, tagL_inj (Option.some_inj.mp hp')⟩, ?_⟩
      exact Prod.ext (tagL_of_even h0).symm rfl
    · exfalso
      rw [← tagR_of_odd h1, tagEnd_tagR] at hp
      split_ifs at hp with hv
      exact tagL_ne_tagR _ _ (Option.some_inj.mp hp).symm
  · rintro ⟨h, hh, rfl⟩
    rw [mem_halfEdgesIn] at hh
    refine ⟨tagL_mem_unionEdges hh.1, ?_⟩
    simp only
    rw [tagEnd_tagL, hh.2, ite_eq_left hw]

theorem mem_vEnds_tagR {w : ℕ} (hw : w ∈ N.Vs) {p : ℕ × Fin 2} :
    p ∈ vEnds M N (tagR w) ↔ ∃ h ∈ N.halfEdgesIn N.Es w, p = (tagR h.1, h.2) := by
  rw [mem_vEnds]
  constructor
  · rintro ⟨hU, hp⟩
    rcases mod_two_cases p.1 with h0 | h1
    · exfalso
      rw [← tagL_of_even h0, tagEnd_tagL] at hp
      split_ifs at hp with hv
      exact tagL_ne_tagR _ _ (Option.some_inj.mp hp)
    · have he : p.1 / 2 ∈ N.Es := by
        rcases (mem_unionEdges.mp hU) with h | h
        · omega
        · exact h.2
      have hp' := hp
      rw [← tagR_of_odd h1, tagEnd_tagR] at hp'
      split_ifs at hp' with hv
      refine ⟨(p.1 / 2, p.2), mem_halfEdgesIn.mpr ⟨he, tagR_inj (Option.some_inj.mp hp')⟩, ?_⟩
      exact Prod.ext (tagR_of_odd h1).symm rfl
  · rintro ⟨h, hh, rfl⟩
    rw [mem_halfEdgesIn] at hh
    refine ⟨tagR_mem_unionEdges hh.1, ?_⟩
    simp only
    rw [tagEnd_tagR, hh.2, ite_eq_left hw]

theorem card_vEnds_tagL {w : ℕ} (hw : w ∈ M.Vs) : (vEnds M N (tagL w)).card = M.deg w := by
  have : vEnds M N (tagL w) = (M.halfEdgesIn M.Es w).image fun h ↦ (tagL h.1, h.2) := by
    ext p
    rw [mem_vEnds_tagL hw, mem_image]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  rw [this, card_image_of_injective]
  · rfl
  · intro h h' heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (tagL_inj heq.1) heq.2

theorem card_vEnds_tagR {w : ℕ} (hw : w ∈ N.Vs) : (vEnds M N (tagR w)).card = N.deg w := by
  have : vEnds M N (tagR w) = (N.halfEdgesIn N.Es w).image fun h ↦ (tagR h.1, h.2) := by
    ext p
    rw [mem_vEnds_tagR hw, mem_image]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  rw [this, card_image_of_injective]
  · rfl
  · intro h h' heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (tagR_inj heq.1) heq.2

theorem junction_isCubic (hM : M.IsCubic) (hN : N.IsCubic) : (junction M N σ).IsCubic := by
  intro x hx
  unfold deg degIn
  rw [card_halfEdgesIn_junction]
  rw [junction_Vs, mem_union] at hx
  rcases hx with hx | hx
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    rw [card_vEnds_tagL hw]
    exact hM w hw
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    rw [card_vEnds_tagR hw]
    exact hN w hw

/-! ## Colourings -/

/-- A function constant on glued pairs is constant on threads. -/
theorem eq_of_eqvGen {β : Type*} {C : ℕ → β} (hC : ∀ a b, Glued M N σ a b → C a = C b) {a b : ℕ}
    (h : Relation.EqvGen (Glued M N σ) a b) : C a = C b := by
  induction h with
  | rel x y hxy => exact hC x y hxy
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- The colour of a tagged edge given colourings of the two sides. -/
def sideColour (c₁ c₂ : ℕ → Color) (a : ℕ) : Color := if a % 2 = 0 then c₁ (a / 2) else c₂ (a / 2)

theorem junction_isColouring_of {c₁ c₂ : ℕ → Color} (h₁ : M.IsColouring c₁) (h₂ : N.IsColouring c₂)
    (hag : ∀ h : freeEnds M, c₁ h.1.1 = c₂ (σ h).1.1) :
    (junction M N σ).IsColouring (sideColour c₁ c₂) := by
  have hC : ∀ a b, Glued M N σ a b → sideColour c₁ c₂ a = sideColour c₁ c₂ b := by
    rintro a b ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp [sideColour, hag q]
    · simp [sideColour, hag q]
  have hrep : ∀ a ∈ unionEdges M N, sideColour c₁ c₂ (rep σ a) = sideColour c₁ c₂ a := by
    intro a ha
    exact (eq_of_eqvGen hC (mem_thread.mp (rep_mem (σ := σ) ha)).2).symm
  refine ⟨fun a ha ↦ ?_, fun x hx h₁m hh₁ h₂m hh₂ heq ↦ ?_⟩
  · have hU := junction_Es_subset ha
    unfold sideColour
    rcases mem_unionEdges.mp hU with ⟨h0, he⟩ | ⟨h1, he⟩
    · rw [ite_eq_left h0]; exact h₁.1 _ he
    · rw [ite_eq_right (by omega)]; exact h₂.1 _ he
  · obtain ⟨p, hp, rfl⟩ := halfMap_surj hh₁
    obtain ⟨q, hq, rfl⟩ := halfMap_surj hh₂
    unfold halfMap at heq
    simp only at heq
    rw [hrep _ (mem_vEnds.mp hp).1, hrep _ (mem_vEnds.mp hq).1] at heq
    congr 1
    rw [junction_Vs, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨h, hh, rfl⟩ := (mem_vEnds_tagL hw).mp hp
      obtain ⟨h', hh', rfl⟩ := (mem_vEnds_tagL hw).mp hq
      simp only [sideColour, tagL_mod, ite_true, tagL_div] at heq
      rw [h₁.2 w hw h hh h' hh' heq]
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨h, hh, rfl⟩ := (mem_vEnds_tagR hw).mp hp
      obtain ⟨h', hh', rfl⟩ := (mem_vEnds_tagR hw).mp hq
      simp only [sideColour, tagR_mod, tagR_div] at heq
      simp only [show (1 : ℕ) ≠ 0 by decide, ite_false] at heq
      rw [h₂.2 w hw h hh h' hh' heq]

variable (σ) in
/-- Pulling a colouring of the junction back to the tagged edges. -/
noncomputable def pull (c : ℕ → Color) (a : ℕ) : Color :=
  if rep σ a ∈ (junction M N σ).Es ∧ c (rep σ a) ≠ 0 then c (rep σ a) else (1, 0)

theorem pull_ne_zero (c : ℕ → Color) (a : ℕ) : pull σ c a ≠ 0 := by
  unfold pull
  split_ifs with h
  · exact h.2
  · decide

theorem pull_eq_of_glued (c : ℕ → Color) {a b : ℕ} (h : Glued M N σ a b) :
    pull σ c a = pull σ c b := by
  have hb : b ∈ thread M N σ a := mem_thread.mpr ⟨glued_mem_right h, Relation.EqvGen.rel _ _ h⟩
  unfold pull
  rw [rep_eq_of_mem hb]

/-- **Restriction of a colouring at a vertex.**  If `c` is nonzero on the junction edges at `x`
and distinguishes the half-edges at `x`, the pulled colouring distinguishes the ends at `x`
in the disjoint union. -/
theorem pull_inj_at (c : ℕ → Color) {x : ℕ}
    (hnz : ∀ h ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x, c h.1 ≠ 0)
    (hinj : ∀ h₁ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x,
      ∀ h₂ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x, c h₁.1 = c h₂.1 → h₁ = h₂)
    {p q : ℕ × Fin 2} (hp : p ∈ vEnds M N x) (hq : q ∈ vEnds M N x)
    (heq : pull σ c p.1 = pull σ c q.1) : p = q := by
  have hpm := halfMap_mem (σ := σ) hp
  have hqm := halfMap_mem (σ := σ) hq
  have hpE : rep σ p.1 ∈ (junction M N σ).Es := (mem_halfEdgesIn.mp hpm).1
  have hqE : rep σ q.1 ∈ (junction M N σ).Es := (mem_halfEdgesIn.mp hqm).1
  have e1 : pull σ c p.1 = c (rep σ p.1) := by
    unfold pull; rw [ite_eq_left ⟨hpE, hnz _ hpm⟩]
  have e2 : pull σ c q.1 = c (rep σ q.1) := by
    unfold pull; rw [ite_eq_left ⟨hqE, hnz _ hqm⟩]
  rw [e1, e2] at heq
  exact halfMap_inj hp hq (hinj _ hpm _ hqm heq)

theorem pull_left_inj (c : ℕ → Color) {w : ℕ} (hw : w ∈ M.Vs)
    (hnz : ∀ h ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es (tagL w), c h.1 ≠ 0)
    (hinj : ∀ h₁ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es (tagL w),
      ∀ h₂ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es (tagL w), c h₁.1 = c h₂.1 → h₁ = h₂) :
    ∀ h₁ ∈ M.halfEdgesIn M.Es w, ∀ h₂ ∈ M.halfEdgesIn M.Es w,
      pull σ c (tagL h₁.1) = pull σ c (tagL h₂.1) → h₁ = h₂ := by
  intro h₁ hh₁ h₂ hh₂ heq
  have e := pull_inj_at c hnz hinj ((mem_vEnds_tagL hw).mpr ⟨h₁, hh₁, rfl⟩)
    ((mem_vEnds_tagL hw).mpr ⟨h₂, hh₂, rfl⟩) heq
  simp only [Prod.mk.injEq] at e
  exact Prod.ext (tagL_inj e.1) e.2

theorem pull_right_inj (c : ℕ → Color) {w : ℕ} (hw : w ∈ N.Vs)
    (hnz : ∀ h ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es (tagR w), c h.1 ≠ 0)
    (hinj : ∀ h₁ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es (tagR w),
      ∀ h₂ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es (tagR w), c h₁.1 = c h₂.1 → h₁ = h₂) :
    ∀ h₁ ∈ N.halfEdgesIn N.Es w, ∀ h₂ ∈ N.halfEdgesIn N.Es w,
      pull σ c (tagR h₁.1) = pull σ c (tagR h₂.1) → h₁ = h₂ := by
  intro h₁ hh₁ h₂ hh₂ heq
  have e := pull_inj_at c hnz hinj ((mem_vEnds_tagR hw).mpr ⟨h₁, hh₁, rfl⟩)
    ((mem_vEnds_tagR hw).mpr ⟨h₂, hh₂, rfl⟩) heq
  simp only [Prod.mk.injEq] at e
  exact Prod.ext (tagR_inj e.1) e.2

theorem junction_colourable_iff' :
    (junction M N σ).Colourable ↔ ∃ c₁ c₂ : ℕ → Color, M.IsColouring c₁ ∧ N.IsColouring c₂ ∧
      ∀ h : freeEnds M, c₁ h.1.1 = c₂ (σ h).1.1 := by
  constructor
  · rintro ⟨c, hc⟩
    have hnz : ∀ x, ∀ h ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x, c h.1 ≠ 0 :=
      fun x h hh ↦ hc.1 _ (mem_halfEdgesIn.mp hh).1
    have hin : ∀ x ∈ (junction M N σ).Vs, ∀ h₁ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x,
        ∀ h₂ ∈ (junction M N σ).halfEdgesIn (junction M N σ).Es x, c h₁.1 = c h₂.1 → h₁ = h₂ :=
      hc.2
    refine ⟨fun e ↦ pull σ c (tagL e), fun e ↦ pull σ c (tagR e), ⟨fun e _ ↦ pull_ne_zero c _,
      fun w hw ↦ pull_left_inj c hw (hnz _) (hin _ ?_)⟩, ⟨fun e _ ↦ pull_ne_zero c _,
      fun w hw ↦ pull_right_inj c hw (hnz _) (hin _ ?_)⟩, fun h ↦ ?_⟩
    · rw [junction_Vs]; exact mem_union_left _ (mem_image_of_mem _ hw)
    · rw [junction_Vs]; exact mem_union_right _ (mem_image_of_mem _ hw)
    · exact pull_eq_of_glued c ⟨h, Or.inl ⟨rfl, rfl⟩⟩
  · rintro ⟨c₁, c₂, h₁, h₂, hag⟩
    exact ⟨_, junction_isColouring_of h₁ h₂ hag⟩

end Basic

end JunctionAux
end PrimitiveSnark
end GraphPuzzles
