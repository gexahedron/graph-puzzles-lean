module

public import GraphPuzzles.FrankPermutation.MatchingStatements
public import GraphPuzzles.FiveFlowOddness.IsoBasic
public import GraphPuzzles.Core.Tactics
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

/-!
# The second matching

Lemma 7.1 of *Graph Puzzles IV.9*. The sizes of the classes come from counting the edges outside
`M` from both sides. The perfect matching comes from Hall's theorem: outside `M` every vertex has
degree at least two, and only one vertex of each class has degree three.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Second

open LoopMultigraph Frank FiveFlowOddness.Iso

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- The degree as a sum over the edges. -/
theorem degreeIn_eq_sum (G : LoopMultigraph V E) (F : Finset E) (w : V) :
    G.degreeIn F w = ∑ e ∈ F,
      ((if G.endAt e 0 = w then 1 else 0) + if G.endAt e 1 = w then 1 else 0) := by
  unfold degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Fin.sum_univ_two]

omit [DecidableEq E] in
/-- The degree sum over a vertex set, counted by edges. -/
theorem sum_degreeIn (G : LoopMultigraph V E) (F : Finset E) (S : Finset V) :
    ∑ w ∈ S, G.degreeIn F w = ∑ e ∈ F,
      ((if G.endAt e 0 ∈ S then 1 else 0) + if G.endAt e 1 ∈ S then 1 else 0) := by
  simp only [degreeIn_eq_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib]

/-- The colour class `b`. -/
def cls (c : V → Bool) (b : Bool) : Finset V := Finset.univ.filter fun v ↦ c v = b

/-- The edges outside `M`, counted at one class. -/
theorem sum_cls {G : LoopMultigraph V E} {M : Finset E} {c : V → Bool}
    (hc : IsBipartition G M c) (b : Bool) : ∑ w ∈ cls c b, G.degreeIn Mᶜ w = Mᶜ.card := by
  rw [sum_degreeIn, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h := hc e (Finset.mem_compl.mp he)
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h0 : c (G.endAt e 0) <;> cases h1 : c (G.endAt e 1) <;> cases b <;> simp_all

/-- The missed vertices of one class. -/
def mis (G : LoopMultigraph V E) (M : Finset E) (c : V → Bool) (b : Bool) : Finset V :=
  (cls c b).filter fun v ↦ G.degreeIn M v = 0

/-- In a set of vertices, the degrees outside `M` are two, and three at the missed vertices. -/
theorem sum_compl {G : LoopMultigraph V E} (h3 : ∀ v, G.degree v = 3) {M : Finset E}
    (hM : IsMatching G M) (S : Finset V) : ∑ w ∈ S, G.degreeIn Mᶜ w =
      2 * S.card + (S.filter fun v ↦ G.degreeIn M v = 0).card := by
  rw [Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 := degreeIn_add_compl G M v
  have h2 := hM v
  rw [h3] at h1
  split_ifs <;> omega

omit [DecidableEq E] in
theorem card_missed {G : LoopMultigraph V E} {M : Finset E} (hM : IsMatching G M) :
    (missed G M).card + 2 * M.card = Fintype.card V := by
  have h := sum_degreeIn G M Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, smul_eq_mul] at h
  have h2 : ∑ v, (G.degreeIn M v + if G.degreeIn M v = 0 then 1 else 0) = Fintype.card V := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have := hM v
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at h2
  unfold missed
  omega

omit [Fintype V] [DecidableEq V] in
theorem card_split (c : V → Bool) (S : Finset V) :
    (S.filter fun v ↦ c v = true).card + (S.filter fun v ↦ c v = false).card = S.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun v ↦ c v = true)]
  simp

/-- The classes have equal size and each contains one missed vertex. -/
theorem counts {G : LoopMultigraph V E} (h3 : ∀ v, G.degree v = 3) {M : Finset E} {c : V → Bool}
    (hM : IsMatching G M) (hn : 2 * M.card + 2 = Fintype.card V) (hc : IsBipartition G M c) :
    (cls c true).card = (cls c false).card ∧ ∀ b, (mis G M c b).card = 1 := by
  have a : ∀ b, 2 * (cls c b).card + (mis G M c b).card = Mᶜ.card :=
    fun b ↦ (sum_compl h3 hM _).symm.trans (sum_cls hc b)
  have h1 := card_split c Finset.univ
  have h2 := card_split c (missed G M)
  have h4 := card_missed hM
  have h5 : ∀ b, (missed G M).filter (fun v ↦ c v = b) = mis G M c b := by
    intro b
    ext v
    simp [missed, mis, cls, and_comm]
  rw [h5, h5] at h2
  rw [Finset.card_univ] at h1
  have at' := a true
  have af := a false
  unfold cls at at' af ⊢
  refine ⟨by omega, ?_⟩
  rintro (_ | _) <;> omega

/-- The edge `e` joins `v` and `w`. -/
def Joins (G : LoopMultigraph V E) (e : E) (v w : V) : Prop :=
  (G.endAt e 0 = v ∧ G.endAt e 1 = w) ∨ (G.endAt e 0 = w ∧ G.endAt e 1 = v)

/-- The neighbours of a vertex outside `M`. -/
noncomputable def nbr (G : LoopMultigraph V E) (M : Finset E) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w ↦ ∃ e, e ∉ M ∧ Joins G e v w

omit [DecidableEq V] in
theorem mem_nbr {G : LoopMultigraph V E} {M : Finset E} {v w : V} :
    w ∈ nbr G M v ↔ ∃ e, e ∉ M ∧ Joins G e v w := by
  simp [nbr]

/-- Hall's condition for a set of vertices of the first class. -/
theorem hall {G : LoopMultigraph V E} (h3 : ∀ v, G.degree v = 3) {M : Finset E} {c : V → Bool}
    (hM : IsMatching G M) (hc : IsBipartition G M c) (h1 : (mis G M c false).card = 1)
    (S : Finset V) (hS : ∀ v ∈ S, c v = true) : S.card ≤ (S.biUnion (nbr G M)).card := by
  set T := S.biUnion (nbr G M) with hT
  have hmem : ∀ e, e ∉ M → ∀ v ∈ S, ∀ w, Joins G e v w → w ∈ T := fun e he v hv w h ↦
    Finset.mem_biUnion.mpr ⟨v, hv, mem_nbr.mpr ⟨e, he, h⟩⟩
  have hTc : ∀ w ∈ T, c w = false := by
    intro w hw
    obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨e, he, h⟩ := mem_nbr.mp hw
    have h2 := hc e he
    have h4 := hS v hv
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hle : ∑ w ∈ S, G.degreeIn Mᶜ w ≤ ∑ w ∈ T, G.degreeIn Mᶜ w := by
    rw [sum_degreeIn, sum_degreeIn]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have he := Finset.mem_compl.mp he
    have h2 := hc e he
    have a : G.endAt e 0 ∈ S → G.endAt e 1 ∈ T := fun h ↦ hmem e he _ h _ (.inl ⟨rfl, rfl⟩)
    have b : G.endAt e 1 ∈ S → G.endAt e 0 ∈ T := fun h ↦ hmem e he _ h _ (.inr ⟨rfl, rfl⟩)
    have d : ¬ (G.endAt e 0 ∈ S ∧ G.endAt e 1 ∈ S) := fun h ↦
      h2 ((hS _ h.1).trans (hS _ h.2).symm)
    split_ifs <;> simp_all
  rw [sum_compl h3 hM, sum_compl h3 hM] at hle
  have : (T.filter fun v ↦ G.degreeIn M v = 0).card ≤ 1 := by
    rw [← h1]
    refine Finset.card_le_card fun v hv ↦ ?_
    rw [Finset.mem_filter] at hv
    simp [mis, cls, hv.2, hTc v hv.1]
  omega

/-- The perfect matching outside `M`. -/
theorem exists_perfect {G : LoopMultigraph V E} (h3 : ∀ v, G.degree v = 3) {M : Finset E}
    {c : V → Bool} (hM : IsMatching G M) (hc : IsBipartition G M c)
    (heq : (cls c true).card = (cls c false).card) (h1 : (mis G M c false).card = 1) :
    ∃ L : Finset E, Disjoint M L ∧ G.IsPerfectMatching L := by
  classical
  obtain ⟨f, hf, hfn⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun v : {v // c v = true} ↦ nbr G M v.1).mp fun S ↦ by
      have h := hall h3 hM hc h1 (S.map (Function.Embedding.subtype _)) (by simp +contextual)
      have h2 : (S.map (Function.Embedding.subtype _)).biUnion (nbr G M) =
          S.biUnion fun v ↦ nbr G M v.1 := by
        ext w
        simp
      rwa [Finset.card_map, h2] at h
  choose g hgM hg using fun v ↦ mem_nbr.mp (hfn v)
  have hcf : ∀ v, c (f v) = false := by
    intro v
    have h2 := hc _ (hgM v)
    have h4 := v.2
    rcases hg v with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at h2 <;> simp_all
  have hginj : Function.Injective g := by
    intro v w hvw
    have hv := hg v
    have hw := hg w
    rw [hvw] at hv
    have cv := v.2
    have cw := w.2
    have fv := hcf v
    have fw := hcf w
    apply Subtype.ext
    rcases hv with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hw with ⟨a', b'⟩ | ⟨a', b'⟩
    · exact a.symm.trans a'
    · rw [← a, a', fw] at cv; cases cv
    · rw [← b, b', fw] at cv; cases cv
    · exact b.symm.trans b'
  have himg : Finset.univ.image f = cls c false := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
      simp [cls, hcf v]
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_subtype, ← heq]
      rfl
  refine ⟨Finset.univ.image g, ?_, fun w ↦ ?_⟩
  · rw [Finset.disjoint_right]
    intro e he
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp he
    exact hgM v
  · rw [degreeIn_eq_sum, Finset.sum_image fun a _ b _ h ↦ hginj h]
    have : ∀ v, ((if G.endAt (g v) 0 = w then 1 else 0) + if G.endAt (g v) 1 = w then 1 else 0) =
        (if v.1 = w then 1 else 0) + if f v = w then 1 else 0 := by
      intro v
      rcases hg v with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      exact Nat.add_comm _ _
    rw [Finset.sum_congr rfl fun v _ ↦ this v, Finset.sum_add_distrib]
    cases hw : c w
    · have hw' : w ∈ Finset.univ.image f := by rw [himg]; simp [cls, hw]
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw'
      have a : ∀ x : {v // c v = true}, x.1 ≠ f v := by
        intro x hx
        have := x.2
        rw [hx, hw] at this
        cases this
      simp [a, hf.eq_iff]
    · have a : ∀ x, f x ≠ w := by
        intro x hx
        have := hcf x
        rw [hx, hw] at this
        cases this
      have b : ∀ x : {v // c v = true}, x.1 = w ↔ x = ⟨w, hw⟩ := fun x ↦
        (Subtype.ext_iff (a2 := ⟨w, hw⟩)).symm
      simp only [a, b, ↓reduceIte, Finset.sum_const_zero, Nat.add_zero, Finset.sum_ite_eq',
        Finset.mem_univ]

/-- **Lemma 7.1.** The second matching. -/
theorem secondStatement : SecondStatement.{u, v} := by
  intro V E _ _ _ _ G h3 M c hM hn hc
  obtain ⟨heq, h1⟩ := counts h3 hM hn hc
  refine ⟨heq, ?_, exists_perfect h3 hM hc heq (h1 false)⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (h1 true)
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (h1 false)
  have mem : ∀ b x, x ∈ mis G M c b ↔ c x = b ∧ G.degreeIn M x = 0 := by
    intro b x
    simp [mis, cls]
  refine ⟨v, w, ((mem true v).mp (by simp [hv])).1, ((mem false w).mp (by simp [hw])).1, ?_⟩
  ext x
  have a := mem true x
  have b := mem false x
  rw [hv, Finset.mem_singleton] at a
  rw [hw, Finset.mem_singleton] at b
  rw [Finset.mem_insert, Finset.mem_singleton, a, b]
  cases c x <;> simp [missed]

end Second
end FrankPermutation
end GraphPuzzles
