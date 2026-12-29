module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.FourTutte

@[expose] public section

/-!
# Section 9: a maximal Tutte set of a test graph

`exists_max_comps`: Tutte's theorem for a relation on a finite set, with a maximal Tutte set and
the true components; `s9TutteStatement` applies it to `Θ - Q`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Tut

variable {V : Type} [DecidableEq V]

/-- `K` is a component of the graph `R` on the finite set `Y`. -/
def Comp (R : V → V → Prop) (Y K : Finset V) : Prop :=
  K.Nonempty ∧ K ⊆ Y ∧ (∀ x ∈ K, ∀ y ∈ Y, R x y → y ∈ K) ∧
    ∀ L ⊆ K, L.Nonempty → (∀ x ∈ L, ∀ y ∈ K, R x y → y ∈ L) → L = K

/-- The components of the graph `R` on the finite set `Y`. -/
noncomputable def compsOf (R : V → V → Prop) (Y : Finset V) : Finset (Finset V) :=
  open Classical in Y.powerset.filter fun K ↦ Comp R Y K

omit [DecidableEq V] in
lemma mem_compsOf {R : V → V → Prop} {Y K : Finset V} : K ∈ compsOf R Y ↔ Comp R Y K := by
  classical
  simp only [compsOf, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.2.1

lemma Comp.eq_of_mem {R : V → V → Prop} {Y K K' : Finset V} (h : Comp R Y K)
    (h' : Comp R Y K') {x : V} (hx : x ∈ K) (hx' : x ∈ K') : K = K' := by
  have hne : (K ∩ K').Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx, hx'⟩⟩
  have h1 : K ∩ K' = K := h.2.2.2 _ Finset.inter_subset_left hne fun a ha b hb hR ↦
    Finset.mem_inter.mpr ⟨hb, h'.2.2.1 a (Finset.mem_inter.mp ha).2 b (h.2.1 hb) hR⟩
  have h2 : K ∩ K' = K' := h'.2.2.2 _ Finset.inter_subset_right hne fun a ha b hb hR ↦
    Finset.mem_inter.mpr ⟨h.2.2.1 a (Finset.mem_inter.mp ha).1 b (h'.2.1 hb) hR, hb⟩
  exact h1.symm.trans h2

/-- Every element of a closed set `M` lies in a component contained in `M`. -/
lemma exists_comp {R : V → V → Prop} (hs : ∀ a b, R a b → R b a) {Y M : Finset V}
    (hM : M ⊆ Y) (hc : ∀ x ∈ M, ∀ y ∈ Y, R x y → y ∈ M) {x : V} (hx : x ∈ M) :
    ∃ K, Comp R Y K ∧ K ⊆ M ∧ x ∈ K := by
  classical
  let P : Finset V → Prop := fun K ↦ x ∈ K ∧ ∀ a ∈ K, ∀ y ∈ Y, R a y → y ∈ K
  have hne : (M.powerset.filter P).Nonempty :=
    ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self M, hx, hc⟩⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hKM, hxK, hKc⟩ := Finset.mem_filter.mp hK
  rw [Finset.mem_powerset] at hKM
  have hmin' : ∀ L ⊆ K, P L → L = K := fun L hL hP ↦
    Finset.eq_of_subset_of_card_le hL (hmin L (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hL.trans hKM), hP⟩))
  refine ⟨K, ⟨⟨x, hxK⟩, hKM.trans hM, hKc, fun L hL hLne hLc ↦ ?_⟩, hKM, hxK⟩
  by_cases hxL : x ∈ L
  · exact hmin' L hL ⟨hxL, fun a ha y hy hR ↦ hLc a ha y (hKc a (hL ha) y hy hR) hR⟩
  · exfalso
    have h1 : K \ L = K := hmin' _ Finset.sdiff_subset
      ⟨Finset.mem_sdiff.mpr ⟨hxK, hxL⟩, fun a ha y hy hR ↦ by
        obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
        exact Finset.mem_sdiff.mpr ⟨hKc a ha1 y hy hR, fun hyL ↦
          ha2 (hLc y hyL a ha1 (hs _ _ hR))⟩⟩
    obtain ⟨b, hb⟩ := hLne
    have h2 := hL hb
    rw [← h1] at h2
    exact (Finset.mem_sdiff.mp h2).2 hb

/-- The components form a partition into closed sets. -/
lemma fam_comps {R : V → V → Prop} (hs : ∀ a b, R a b → R b a) {X S : Finset V} (hS : S ⊆ X) :
    Four.Fam R X S (compsOf R (X \ S)) where
  sub := hS
  ne K hK := (mem_compsOf.mp hK).1
  disj K hK K' hK' x hx hx' := (mem_compsOf.mp hK).eq_of_mem (mem_compsOf.mp hK') hx hx'
  cover x := by
    rw [← Finset.mem_sdiff]
    constructor
    · rintro ⟨K, hK, hx⟩
      exact (mem_compsOf.mp hK).2.1 hx
    · intro hx
      obtain ⟨K, hK, -, hxK⟩ := exists_comp hs (Finset.Subset.refl (X \ S))
        (fun _ _ y hy _ ↦ hy) hx
      exact ⟨K, mem_compsOf.mpr hK, hxK⟩
  closed K hK x hx y hy hyS hR :=
    (mem_compsOf.mp hK).2.2.1 x hx y (Finset.mem_sdiff.mpr ⟨hy, hyS⟩) hR

/-- An odd closed set contains an odd component. -/
lemma exists_odd_comp {R : V → V → Prop} (hs : ∀ a b, R a b → R b a) {Y M : Finset V}
    (hM : M ⊆ Y) (hc : ∀ x ∈ M, ∀ y ∈ Y, R x y → y ∈ M) (hodd : Odd M.card) :
    ∃ K, Comp R Y K ∧ K ⊆ M ∧ Odd K.card := by
  by_contra! hcon
  have h1 : M = ((compsOf R Y).filter fun K ↦ K ⊆ M).biUnion id := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, mem_compsOf, id]
    constructor
    · intro hx
      obtain ⟨K, h1, h2, h3⟩ := exists_comp hs hM hc hx
      exact ⟨K, ⟨h1, h2⟩, h3⟩
    · rintro ⟨K, ⟨-, h2⟩, h3⟩
      exact h2 h3
  have h2 : M.card = ∑ K ∈ (compsOf R Y).filter fun K ↦ K ⊆ M, K.card := by
    conv_lhs => rw [h1]
    refine Finset.card_biUnion fun K hK K' hK' hne ↦ ?_
    have h3 := mem_compsOf.mp (Finset.mem_filter.mp hK).1
    have h4 := mem_compsOf.mp (Finset.mem_filter.mp hK').1
    exact Finset.disjoint_left.mpr fun x hx hx' ↦ hne (h3.eq_of_mem h4 hx hx')
  have h3 : Even M.card := by
    rw [h2]
    refine Finset.even_sum _ fun K hK ↦ ?_
    simp only [Finset.mem_filter, mem_compsOf] at hK
    exact hcon K hK.1 hK.2
  exact Nat.not_odd_iff_even.mpr h3 hodd

/-- A partition into closed sets has at most as many odd members as there are odd components. -/
lemma oddNum_le {R : V → V → Prop} (hs : ∀ a b, R a b → R b a) {X S : Finset V}
    {𝒦 : Finset (Finset V)} (h : Four.Fam R X S 𝒦) :
    Four.oddNum 𝒦 ≤ Four.oddNum (compsOf R (X \ S)) := by
  have key : ∀ K ∈ 𝒦.filter fun K ↦ Odd K.card,
      ∃ C, Comp R (X \ S) C ∧ C ⊆ K ∧ Odd C.card := by
    intro K hK
    obtain ⟨hK, hodd⟩ := Finset.mem_filter.mp hK
    refine exists_odd_comp hs (fun x hx ↦ Finset.mem_sdiff.mpr ((h.cover x).mp ⟨K, hK, hx⟩))
      (fun x hx y hy hR ↦ ?_) hodd
    obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
    exact h.closed K hK x hx y hy1 hy2 hR
  choose! g hg using key
  refine Finset.card_le_card_of_injOn g (fun K hK ↦ ?_) fun K hK K' hK' he ↦ ?_
  · exact Finset.mem_filter.mpr ⟨mem_compsOf.mpr (hg K hK).1, (hg K hK).2.2⟩
  · obtain ⟨x, hx⟩ := (hg K hK).1.1
    have hx' := hx
    rw [he] at hx'
    exact h.disj K (Finset.mem_filter.mp hK).1 K' (Finset.mem_filter.mp hK').1 x
      ((hg K hK).2.1 hx) ((hg K' hK').2.1 hx')

/-- **Maximal Tutte sets, with the true components.** -/
theorem exists_max_comps (R : V → V → Prop) (hs : ∀ a b, R a b → R b a) (hi : ∀ a, ¬ R a a)
    (X : Finset V) (hX : Even X.card)
    (hno : ¬ ∃ f : V → V, ∀ a ∈ X, f a ∈ X ∧ R a (f a) ∧ f (f a) = a) :
    ∃ S ⊆ X, S.card + 2 ≤ Four.oddNum (compsOf R (X \ S)) ∧
      ∀ K, Comp R (X \ S) K → Odd K.card → 1 < K.card → ∀ x ∈ K,
        ∃ y ∈ K, ∃ y' ∈ K, R x y ∧ R x y' ∧ y ≠ y' := by
  classical
  let P : Finset V → Prop := fun S ↦ S.card < Four.oddNum (compsOf R (X \ S))
  have hne : (X.powerset.filter P).Nonempty := by
    obtain ⟨S, 𝒦, h, h'⟩ := Four.exists_fam_lt R hs hi X hno
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.sub,
      h'.trans_le (oddNum_le hs h)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hSX, hlt⟩ := Finset.mem_filter.mp hS
  rw [Finset.mem_powerset] at hSX
  have hF := fam_comps hs hSX
  refine ⟨S, hSX, ?_, fun K hK hodd hone x hx ↦ ?_⟩
  · have h1 := hF.card
    have h3 := Four.oddNum_parity (compsOf R (X \ S))
    have hlt' : S.card < Four.oddNum (compsOf R (X \ S)) := hlt
    rw [h1] at hX
    grind
  · have h1 : ∃ y ∈ K, R x y := by
      by_contra! hcon
      have h2 := hK.2.2.2 {x} (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty x) fun a ha b hb hR ↦ by
          rw [Finset.mem_singleton] at ha
          subst ha
          exact absurd hR (hcon b hb)
      rw [← h2, Finset.card_singleton] at hone
      omega
    obtain ⟨y, hy, hR⟩ := h1
    by_contra! hcon
    obtain ⟨𝒦', g1, g2, g3⟩ := hF.enlarge hi hs (mem_compsOf.mpr hK) hodd hx hy hR
      fun y' hy' hR' ↦ (hcon y hy y' hy' hR hR').symm
    have hlt' : S.card < Four.oddNum (compsOf R (X \ S)) := hlt
    have h4 := oddNum_le hs g1
    have h5 := hmax (insert y S) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr g1.sub, by
        change (insert y S).card < Four.oddNum (compsOf R (X \ insert y S))
        omega⟩)
    omega

/-! ## Test graphs -/

variable {ι : Type}

lemma not_consec_self {l : List ι} (h : l.Nodup) (i : ι) : ¬ TestGraph.Consec l i i := by
  rintro ⟨j, h1, h2⟩
  obtain ⟨hj, h1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨hj', h2⟩ := List.getElem?_eq_some_iff.mp h2
  have := (h.getElem_inj_iff).mp (h1.trans h2.symm)
  omega

variable [DecidableEq ι]

lemma adj_symm (Θ : TestGraph ι) (x y : TV ι) (h : Θ.Adj x y) : Θ.Adj y x := Or.symm h

/-- A test graph has no loops. -/
lemma adj_irrefl {Θ : TestGraph ι} (h : Θ.Valid) (x : TV ι) : ¬ Θ.Adj x x := by
  have hEF : (Θ.E ++ Θ.F).Nodup := h.perm.nodup_iff.mpr h.nodup
  have hE := not_consec_self (List.nodup_append.mp hEF).1
  have hF := not_consec_self (List.nodup_append.mp hEF).2.1
  have hA := not_consec_self h.nodup
  cases x <;> simp [TestGraph.Adj, TestGraph.arcW, hA, hE, hF]

/-- *Counting* and *No leaves* in the proof of Lemma 9.11: a maximal Tutte set of `Θ - Q`. -/
theorem s9TutteStatement : S9TutteStatement := by
  intro ι _ Θ hV hQ hev hno
  obtain ⟨S, hSX, hcard, hdeg⟩ := exists_max_comps Θ.Adj (adj_symm Θ) (adj_irrefl hV)
    (Θ.verts \ Θ.Q) hev hno
  have hdis : Disjoint S Θ.Q := Finset.disjoint_left.mpr fun x hx ↦
    (Finset.mem_sdiff.mp (hSX hx)).2
  have hset : (Θ.verts \ Θ.Q) \ S = Θ.verts \ (S ∪ Θ.Q) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hcomps : Θ.comps (S ∪ Θ.Q) = compsOf Θ.Adj ((Θ.verts \ Θ.Q) \ S) := by
    rw [hset]
    rfl
  refine ⟨S ∪ Θ.Q, Finset.subset_union_right,
    Finset.union_subset (hSX.trans Finset.sdiff_subset) hQ, ?_, fun K hK hodd hone x hx ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, hcomps]
    unfold Four.oddNum at hcard
    omega
  · rw [hcomps, mem_compsOf] at hK
    obtain ⟨y, hy, y', hy', h1, h2, hne⟩ := hdeg K hK hodd hone x hx
    classical
    unfold TestGraph.degIn
    exact Finset.one_lt_card.mpr ⟨y, by simp [hy, h1], y', by simp [hy', h2], hne⟩

end S9Tut
end SignedPermutationSnarks
end GraphPuzzles
