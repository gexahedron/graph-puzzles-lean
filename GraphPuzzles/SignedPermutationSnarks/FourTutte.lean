module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

/-!
# Maximal Tutte sets

Tutte's theorem for a symmetric irreflexive relation `R` on a finite set `X` of even size, in the
form used in Lemma 4.2: if there is no perfect matching, then there are a set `S ⊆ X` and a
partition `𝒦` of `X \ S` into sets closed under `R`, at least `|S| + 2` of them odd, such that no
odd member with more than one element has an element with exactly one neighbour in it.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Four

variable {V : Type} [DecidableEq V]

/-- `𝒦` is a partition of `X \ S` into non-empty sets that are closed under `R` in `X \ S`. -/
structure Fam (R : V → V → Prop) (X S : Finset V) (𝒦 : Finset (Finset V)) : Prop where
  sub : S ⊆ X
  ne : ∀ K ∈ 𝒦, K.Nonempty
  disj : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, ∀ x ∈ K, x ∈ K' → K = K'
  cover : ∀ x, (∃ K ∈ 𝒦, x ∈ K) ↔ x ∈ X ∧ x ∉ S
  closed : ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ X, y ∉ S → R x y → y ∈ K

/-- The number of odd members. -/
def oddNum (𝒦 : Finset (Finset V)) : ℕ := (𝒦.filter fun K ↦ Odd K.card).card

lemma Fam.card {R : V → V → Prop} {X S : Finset V} {𝒦 : Finset (Finset V)}
    (h : Fam R X S 𝒦) : X.card = S.card + ∑ K ∈ 𝒦, K.card := by
  have h1 : X \ S = 𝒦.biUnion id := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, id]
    exact (h.cover x).symm
  have h2 : (𝒦.biUnion id).card = ∑ K ∈ 𝒦, K.card := by
    refine Finset.card_biUnion fun K hK K' hK' hne ↦ ?_
    exact Finset.disjoint_left.mpr fun x hx hx' ↦ hne (h.disj K hK K' hK' x hx hx')
  have h3 := Finset.card_sdiff_add_card_eq_card h.sub
  rw [h1, h2] at h3
  omega

lemma oddNum_parity (𝒦 : Finset (Finset V)) :
    Even (oddNum 𝒦 + ∑ K ∈ 𝒦, K.card) := by
  unfold oddNum
  induction 𝒦 using Finset.induction_on with
  | empty => simp
  | insert K 𝒦 hK ih =>
    rw [Finset.sum_insert hK, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hK])]
      grind
    · grind

omit [DecidableEq V] in
/-- Tutte's theorem for a relation on a finite set. -/
theorem exists_fam_lt (R : V → V → Prop) (hs : ∀ a b, R a b → R b a) (hi : ∀ a, ¬ R a a)
    (X : Finset V)
    (hno : ¬ ∃ f : V → V, ∀ a ∈ X, f a ∈ X ∧ R a (f a) ∧ f (f a) = a) :
    ∃ S 𝒦, Fam R X S 𝒦 ∧ S.card < oddNum 𝒦 := by
  classical
  let G : SimpleGraph X :=
    { Adj := fun a b ↦ R a b
      symm := ⟨fun a b h ↦ hs _ _ h⟩
      loopless := ⟨fun a h ↦ hi _ h⟩ }
  by_cases hM : ∃ M : G.Subgraph, M.IsPerfectMatching
  · exfalso
    obtain ⟨M, hM⟩ := hM
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    choose g hg hg' using hM
    refine hno ⟨fun a ↦ if h : a ∈ X then (g ⟨a, h⟩ : V) else a, fun a ha ↦ ?_⟩
    have h1 : g (g ⟨a, ha⟩) = ⟨a, ha⟩ := (hg' _ _ (hg ⟨a, ha⟩).symm).symm
    simp only [ha, ↓reduceDIte, Subtype.coe_eta, h1, Finset.coe_mem, and_true, true_and]
    exact M.adj_sub (hg ⟨a, ha⟩)
  · rw [SimpleGraph.tutte] at hM
    push Not at hM
    obtain ⟨u, hu⟩ := hM
    unfold SimpleGraph.IsTutteViolator at hu
    set H := ((⊤ : G.Subgraph).deleteVerts u).coe with hH
    have memv : ∀ a : X, a ∈ ((⊤ : G.Subgraph).deleteVerts u).verts ↔ a ∉ u := by
      intro a; simp
    let F : H.ConnectedComponent → Finset V := fun c ↦
      c.supp.toFinset.image fun a : ((⊤ : G.Subgraph).deleteVerts u).verts ↦ ((a : X) : V)
    have hF : ∀ c x, x ∈ F c ↔ ∃ (h : x ∈ X) (h' : ⟨x, h⟩ ∉ u),
        H.connectedComponentMk ⟨⟨x, h⟩, (memv _).mpr h'⟩ = c := by
      intro c x
      simp only [F, Finset.mem_image, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨⟨⟨a, ha⟩, ha'⟩, h1, rfl⟩
        exact ⟨ha, (memv _).mp ha', h1⟩
      · rintro ⟨h, h', h1⟩
        exact ⟨_, h1, rfl⟩
    have hFcard : ∀ c, (F c).card = c.supp.ncard := by
      intro c
      rw [Set.ncard_eq_toFinset_card']
      exact Finset.card_image_of_injective _
        (Subtype.val_injective.comp Subtype.val_injective)
    have hFne : ∀ c, (F c).Nonempty := by
      intro c
      obtain ⟨a, ha⟩ := c.nonempty_supp
      exact ⟨_, Finset.mem_image.mpr ⟨a, by simpa using ha, rfl⟩⟩
    have hFinj : Function.Injective F := by
      intro c c' h
      obtain ⟨x, hx⟩ := hFne c
      have hx' := hx
      rw [h] at hx'
      obtain ⟨_, _, h1⟩ := (hF _ _).mp hx
      obtain ⟨_, _, h2⟩ := (hF _ _).mp hx'
      exact h1.symm.trans h2
    refine ⟨u.toFinset.image (Subtype.val : X → V), Finset.univ.image F, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact a.2
    · intro K hK
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
      exact hFne c
    · intro K hK K' hK' x hx hx'
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hK'
      obtain ⟨_, _, h1⟩ := (hF _ _).mp hx
      obtain ⟨_, _, h2⟩ := (hF _ _).mp hx'
      rw [h1.symm.trans h2]
    · intro x
      constructor
      · rintro ⟨K, hK, hx⟩
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
        obtain ⟨h, h', h1⟩ := (hF _ _).mp hx
        refine ⟨h, fun h2 ↦ h' ?_⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
        simpa using ha
      · rintro ⟨h, h'⟩
        have h3 : (⟨x, h⟩ : X) ∉ u := fun h2 ↦
          h' (Finset.mem_image.mpr ⟨⟨x, h⟩, by simpa using h2, rfl⟩)
        exact ⟨_, Finset.mem_image_of_mem F (Finset.mem_univ (H.connectedComponentMk
          ⟨⟨x, h⟩, (memv _).mpr h3⟩)), (hF _ _).mpr ⟨h, h3, rfl⟩⟩
    · intro K hK x hx y hy hyu hR
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨h, h', h1⟩ := (hF _ _).mp hx
      have hy' : (⟨y, hy⟩ : X) ∉ u := fun h2 ↦
        hyu (Finset.mem_image.mpr ⟨⟨y, hy⟩, by simpa using h2, rfl⟩)
      refine (hF _ _).mpr ⟨hy, hy', ?_⟩
      rw [← h1]
      refine (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ?_).symm
      rw [hH, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj]
      exact ⟨trivial, h', trivial, hy', hR⟩
    · have h1 : (u.toFinset.image (Subtype.val : X → V)).card = u.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have h2 : oddNum (Finset.univ.image F) = H.oddComponents.ncard := by
        unfold oddNum
        rw [Finset.filter_image, Finset.card_image_of_injective _ hFinj,
          Set.ncard_eq_toFinset_card']
        congr 1
        ext c
        simp [hFcard]
      rw [h1, h2]
      exact hu

/-- Splitting an odd member at a vertex with one neighbour in it enlarges a Tutte set. -/
lemma Fam.enlarge {R : V → V → Prop} (hi : ∀ a, ¬ R a a) {X S : Finset V}
    {𝒦 : Finset (Finset V)} (h : Fam R X S 𝒦) (hs : ∀ a b, R a b → R b a)
    {K : Finset V} (hK : K ∈ 𝒦) (hodd : Odd K.card) {x x' : V}
    (hx : x ∈ K) (hx' : x' ∈ K) (hR : R x x') (hu : ∀ y ∈ K, R x y → y = x') :
    ∃ 𝒦', Fam R X (insert x' S) 𝒦' ∧ (insert x' S).card = S.card + 1 ∧
      oddNum 𝒦 + 1 ≤ oddNum 𝒦' := by
  have hxx : x ≠ x' := fun h0 ↦ hi x (by rw [← h0] at hR; exact hR)
  have hXS := fun a (ha : a ∈ K) ↦ (h.cover a).mp ⟨K, hK, ha⟩
  let L := (K.erase x).erase x'
  have hLc : L.card + 2 = K.card := by
    have h1 := Finset.card_erase_add_one hx
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxx.symm, hx'⟩)
    simp only [L]; omega
  have hLodd : Odd L.card := by grind
  have hLne : L.Nonempty := Finset.card_pos.mp hLodd.pos
  have hLK : ∀ a ∈ L, a ∈ K := fun a ha ↦ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
  have hmem : ∀ a, a ∈ L ↔ a ≠ x' ∧ a ≠ x ∧ a ∈ K := by simp [L]
  have key : ∀ K' ∈ insert {x} (insert L (𝒦.erase K)),
      K' = {x} ∨ K' = L ∨ (K' ≠ K ∧ K' ∈ 𝒦) := by
    intro K' hK'
    simpa only [Finset.mem_insert, Finset.mem_erase] using hK'
  have hoff : ∀ K' ∈ 𝒦, K' ≠ K → ∀ a ∈ K', a ∉ K := fun K' h1 h2 a ha ha' ↦
    h2 (h.disj K' h1 K hK a ha ha')
  refine ⟨insert {x} (insert L (𝒦.erase K)), ⟨?_, ?_, ?_, ?_, ?_⟩,
    Finset.card_insert_of_notMem (hXS _ hx').2, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (hXS _ hx').1
    · exact h.sub ha
  · intro K' hK'
    rcases key K' hK' with rfl | rfl | ⟨-, h1⟩
    · exact Finset.singleton_nonempty x
    · exact hLne
    · exact h.ne _ h1
  · intro K1 h1 K2 h2 a ha1 ha2
    rcases key K1 h1 with rfl | rfl | ⟨h5, h1'⟩ <;>
      rcases key K2 h2 with rfl | rfl | ⟨h4, h2'⟩
    · rfl
    · rw [Finset.mem_singleton] at ha1; subst ha1
      exact absurd rfl ((hmem _).mp ha2).2.1
    · rw [Finset.mem_singleton] at ha1; subst ha1
      exact absurd hx (hoff _ h2' h4 _ ha2)
    · rw [Finset.mem_singleton] at ha2; subst ha2
      exact absurd rfl ((hmem _).mp ha1).2.1
    · rfl
    · exact absurd (hLK _ ha1) (hoff _ h2' h4 _ ha2)
    · rw [Finset.mem_singleton] at ha2; subst ha2
      exact absurd hx (hoff _ h1' h5 _ ha1)
    · exact absurd (hLK _ ha2) (hoff _ h1' h5 _ ha1)
    · exact h.disj _ h1' _ h2' a ha1 ha2
  · intro a
    constructor
    · rintro ⟨K', hK', ha⟩
      have : a ∈ X ∧ a ∉ S ∧ a ≠ x' := by
        rcases key K' hK' with rfl | rfl | ⟨h1, h1'⟩
        · rw [Finset.mem_singleton] at ha; subst ha
          exact ⟨(hXS _ hx).1, (hXS _ hx).2, hxx⟩
        · exact ⟨(hXS _ (hLK _ ha)).1, (hXS _ (hLK _ ha)).2, ((hmem _).mp ha).1⟩
        · have h2 := (h.cover a).mp ⟨K', h1', ha⟩
          exact ⟨h2.1, h2.2, fun h3 ↦ hoff _ h1' h1 _ ha (h3 ▸ hx')⟩
      simp [this]
    · rintro ⟨h1, h2⟩
      simp only [Finset.mem_insert, not_or] at h2
      obtain ⟨K', hK', ha⟩ := (h.cover a).mpr ⟨h1, h2.2⟩
      by_cases hKK : K' = K
      · subst hKK
        by_cases hax : a = x
        · exact ⟨{x}, by simp, by simp [hax]⟩
        · exact ⟨L, by simp, (hmem a).mpr ⟨h2.1, hax, ha⟩⟩
      · exact ⟨K', by simp [hKK, hK'], ha⟩
  · intro K' hK' a ha y hy hyS hRy
    simp only [Finset.mem_insert, not_or] at hyS
    rcases key K' hK' with rfl | rfl | ⟨h1, h1'⟩
    · rw [Finset.mem_singleton] at ha; subst ha
      exact absurd (hu y (h.closed K hK _ hx y hy hyS.2 hRy) hRy) hyS.1
    · refine (hmem y).mpr ⟨hyS.1, fun h3 ↦ ?_, h.closed K hK a (hLK _ ha) y hy hyS.2 hRy⟩
      subst h3
      exact ((hmem a).mp ha).1 (hu a (hLK _ ha) (hs _ _ hRy))
    · exact h.closed K' h1' a ha y hy hyS.2 hRy
  · unfold oddNum
    have h1 : (𝒦.filter fun K ↦ Odd K.card).card =
        ((𝒦.erase K).filter fun K ↦ Odd K.card).card + 1 := by
      rw [Finset.filter_erase, Finset.card_erase_add_one (by simp [hK, hodd])]
    have h2 : L ∉ (𝒦.erase K).filter fun K ↦ Odd K.card := by
      intro h3
      obtain ⟨a, ha⟩ := hLne
      simp only [Finset.mem_filter, Finset.mem_erase] at h3
      exact hoff _ h3.1.2 h3.1.1 a ha (hLK _ ha)
    have h3 : ({x} : Finset V) ∉ insert L ((𝒦.erase K).filter fun K ↦ Odd K.card) := by
      intro h3
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase] at h3
      rcases h3 with h3 | h3
      · exact ((hmem x).mp (h3 ▸ Finset.mem_singleton_self x)).2.1 rfl
      · exact hoff _ h3.1.2 h3.1.1 x (Finset.mem_singleton_self x) hx
    rw [Finset.filter_insert, Finset.filter_insert]
    simp only [Finset.card_singleton, odd_one, ↓reduceIte, hLodd]
    rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2]
    omega

/-- **Maximal Tutte sets.** -/
theorem exists_max_fam (R : V → V → Prop) (hs : ∀ a b, R a b → R b a) (hi : ∀ a, ¬ R a a)
    (X : Finset V) (hX : Even X.card)
    (hno : ¬ ∃ f : V → V, ∀ a ∈ X, f a ∈ X ∧ R a (f a) ∧ f (f a) = a) :
    ∃ S 𝒦, Fam R X S 𝒦 ∧ S.card + 2 ≤ oddNum 𝒦 ∧
      ∀ K ∈ 𝒦, Odd K.card → ∀ x ∈ K, ∀ x' ∈ K, R x x' → ∃ y ∈ K, R x y ∧ y ≠ x' := by
  classical
  have h2 : ∀ S 𝒦, Fam R X S 𝒦 → S.card < oddNum 𝒦 → S.card + 2 ≤ oddNum 𝒦 := by
    intro S 𝒦 h hlt
    have h1 := h.card
    have h3 := oddNum_parity 𝒦
    rw [h1] at hX
    grind
  let P : Finset V → Prop := fun S ↦ ∃ 𝒦, Fam R X S 𝒦 ∧ S.card < oddNum 𝒦
  have hne : (X.powerset.filter P).Nonempty := by
    obtain ⟨S, 𝒦, h, h'⟩ := exists_fam_lt R hs hi X hno
    exact ⟨S, by simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨h.sub, 𝒦, h, h'⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨-, 𝒦, h, h'⟩ := Finset.mem_filter.mp hS
  refine ⟨S, 𝒦, h, h2 S 𝒦 h h', fun K hK hodd x hx x' hx' hR ↦ ?_⟩
  by_contra! hcon
  obtain ⟨𝒦', g1, g2, g3⟩ := h.enlarge hi hs hK hodd hx hx' hR hcon
  have := hmax (insert x' S) (by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨g1.sub, 𝒦', g1, by omega⟩)
  omega

end Four
end SignedPermutationSnarks
end GraphPuzzles
