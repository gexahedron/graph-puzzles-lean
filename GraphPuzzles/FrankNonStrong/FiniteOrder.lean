module

public import GraphPuzzles.FrankNonStrong.FinitePath
public import GraphPuzzles.FrankNonStrong.IntervalSpec
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# Lemma 5.11: the directions of the blocks are determined by their order

`slotsOf k ord` is the list of slots with the order `ord` and the directions computed by
`IntervalSpec.directions`; it is the only list of slots with this order that is `Good`.
Lemma 5.11 follows.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

/-- A slot of the path against a slot of the code: the bit of the code counts reversals. -/
def SlotRel (d0 : ℕ → Bool) (j : ℕ) (s s' : ℕ × Bool) : Prop :=
  s.1 = s'.1 ∧ (j ≤ s.1 → s.2 = xor (d0 s.1) s'.2)

theorem SlotRel.succ {d0 : ℕ → Bool} {j : ℕ} {s s' : ℕ × Bool} (h : SlotRel d0 j s s') :
    SlotRel d0 (j + 1) s s' := ⟨h.1, fun h' ↦ h.2 (by omega)⟩

theorem move_rel {d0 : ℕ → Bool} {j : ℕ} : ∀ {L S : List (ℕ × Bool)} {acc acc' : List (ℕ × Bool)},
    List.Forall₂ (SlotRel d0 j) L S → List.Forall₂ (SlotRel d0 (j + 1)) acc acc' →
    List.Forall₂ (SlotRel d0 (j + 1)) (mv j acc L) (IntervalSpec.move j acc' S).2
  | _, _, _, _, .nil, h => h
  | (b, d) :: t, (b', f) :: t', acc, acc', .cons hs ht, h => by
    obtain ⟨e, hd⟩ := hs
    simp only at e hd
    subst e
    by_cases hb : b = j
    · simp only [mv, IntervalSpec.move, hb, ↓reduceIte]
      refine List.rel_append h (.cons ⟨rfl, fun h' ↦ ?_⟩ (ht.imp fun _ _ h ↦ h.succ))
      simp only at h'
      omega
    · simp only [mv, IntervalSpec.move, hb, ↓reduceIte]
      refine move_rel ht (.cons ⟨rfl, fun h' ↦ ?_⟩ h)
      simp only at h' ⊢
      rw [hd (by omega)]
      cases d0 b <;> cases f <;> rfl

theorem move_fst {d0 : ℕ → Bool} {j : ℕ} : ∀ {L S : List (ℕ × Bool)} (acc' : List (ℕ × Bool)),
    List.Forall₂ (SlotRel d0 j) L S → (L.map Prod.fst).Nodup → (∃ s ∈ L, s.1 = j) →
    ((j, false) ∈ L ↔ (IntervalSpec.move j acc' S).1 = d0 j)
  | _, _, _, .nil, _, h => by simp at h
  | (b, d) :: t, (b', f) :: t', acc', .cons hs ht, hn, h => by
    obtain ⟨e, hd⟩ := hs
    simp only at e hd
    subst e
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hb : b = j
    · subst hb
      simp only [IntervalSpec.move, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
      have hnot : (b, false) ∉ t := fun h ↦ hn.1 (List.mem_map_of_mem (f := Prod.fst) h)
      rw [hd le_rfl]
      simp only [hnot, or_false]
      cases d0 b <;> cases f <;> simp
    · simp only [IntervalSpec.move, hb, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      have hb' : ¬ j = b := fun h ↦ hb h.symm
      simp only [hb', false_and, false_or]
      refine move_fst _ ht hn.2 ?_
      simpa [hb] using h

theorem good_iff {d0 : ℕ → Bool} : ∀ (c j : ℕ) (L S : List (ℕ × Bool)),
    List.Forall₂ (SlotRel d0 j) L S → (L.map Prod.fst).Nodup →
    (∀ i, j ≤ i → i < j + c → ∃ s ∈ L, s.1 = i) →
    (Good c j L ↔ ∀ i < c, (IntervalSpec.directions c j S).getD i false = d0 (j + i))
  | 0, _, _, _, _, _, _ => by simp [Good]
  | c + 1, j, L, S, hr, hn, hb => by
    have hp := mv_perm j L []
    have ih := good_iff c (j + 1) (mv j [] L) (IntervalSpec.move j [] S).2 (move_rel hr .nil)
      (hp.nodup_iff.mpr (by simpa using hn)) (by
        intro i h1 h2
        obtain ⟨s, hs, e⟩ := hb i (by omega) (by omega)
        have := (hp.mem_iff (a := i)).mpr (by
          simp only [List.map_nil, List.nil_append, List.mem_map]
          exact ⟨s, hs, e⟩)
        simpa using this)
    simp only [Good, IntervalSpec.directions]
    rw [ih, move_fst [] hr hn (hb j le_rfl (by omega))]
    constructor
    · rintro ⟨h0, h⟩ i hi
      rcases i with _ | i
      · exact h0
      · have := h i (by omega)
        rw [show j + (i + 1) = j + 1 + i by omega]
        exact this
    · intro h
      refine ⟨h 0 (by omega), fun i hi ↦ ?_⟩
      have := h (i + 1) (by omega)
      rw [show j + (i + 1) = j + 1 + i by omega] at this
      exact this

/-- The initial directions computed by the code for the order `ord`. -/
def dirArr (k : ℕ) (ord : List ℕ) : Array Bool :=
  (IntervalSpec.directions k 1 (ord.map fun j ↦ (j, false))).toArray

/-- The slots with the order `ord` and the directions of the code. -/
def slotsOf (k : ℕ) (ord : List ℕ) : List (ℕ × Bool) :=
  ord.map fun i ↦ (i, (dirArr k ord).getD (i - 1) false)

theorem slotsOf_fst (k : ℕ) (ord : List ℕ) : (slotsOf k ord).map Prod.fst = ord := by
  simp [slotsOf, Function.comp_def]

theorem full_slotsOf {k : ℕ} {ord : List ℕ} (h : ord.Perm (List.range' 1 k)) :
    Full k (slotsOf k ord) := by unfold Full; rwa [slotsOf_fst]

theorem rel_map (d0 : ℕ → Bool) (ord : List ℕ) :
    List.Forall₂ (SlotRel d0 1) (ord.map fun i ↦ (i, d0 i)) (ord.map fun j ↦ (j, false)) := by
  induction ord with
  | nil => exact .nil
  | cons a t ih => exact .cons ⟨rfl, fun _ ↦ by simp⟩ ih

theorem good_map_iff {k : ℕ} {ord : List ℕ} (h : ord.Perm (List.range' 1 k)) (d0 : ℕ → Bool) :
    Good k 1 (ord.map fun i ↦ (i, d0 i)) ↔
      ∀ i, 1 ≤ i → i ≤ k → (dirArr k ord).getD (i - 1) false = d0 i := by
  have hf : (ord.map fun i ↦ (i, d0 i)).map Prod.fst = ord := by simp [Function.comp_def]
  rw [good_iff k 1 _ _ (rel_map d0 ord) (by rw [hf]; exact h.nodup_iff.mpr List.nodup_range')]
  · simp only [dirArr]
    constructor
    · intro H i h1 h2
      have := H (i - 1) (by omega)
      rw [show 1 + (i - 1) = i by omega] at this
      rw [← this]
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    · intro H i hi
      have := H (1 + i) (by omega) (by omega)
      rw [← this]
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · intro i h1 h2
    have : i ∈ ord := h.mem_iff.mpr (by rw [List.mem_range'_1]; omega)
    exact ⟨(i, d0 i), List.mem_map.mpr ⟨i, this, rfl⟩, rfl⟩

theorem good_slotsOf {k : ℕ} {ord : List ℕ} (h : ord.Perm (List.range' 1 k)) :
    Good k 1 (slotsOf k ord) :=
  (good_map_iff h _).mpr fun _ _ _ ↦ rfl

/-- **The directions are determined by the order.** -/
theorem eq_slotsOf {k : ℕ} {L : List (ℕ × Bool)} (hf : Full k L) (hg : Good k 1 L) :
    L = slotsOf k (L.map Prod.fst) := by
  have hL : ∃ d0 : ℕ → Bool, L = (L.map Prod.fst).map fun i ↦ (i, d0 i) := by
    refine ⟨fun i ↦ decide ((i, true) ∈ L), ?_⟩
    rw [List.map_map]
    conv_lhs => rw [← List.map_id L]
    refine List.map_congr_left ?_
    rintro ⟨b, d⟩ hs
    simp only [id, Function.comp, Prod.mk.injEq, true_and]
    cases d
    · symm
      rw [decide_eq_false_iff_not]
      intro h
      have := List.inj_on_of_nodup_map hf.nodup hs h rfl
      simp at this
    · simpa using hs
  obtain ⟨d0, hd⟩ := hL
  have hg' := hg
  rw [hd, good_map_iff hf] at hg'
  conv_lhs => rw [hd]
  unfold slotsOf
  refine List.map_congr_left ?_
  intro i hi
  rw [hf.mem_iff, List.mem_range'_1] at hi
  rw [hg' i hi.1 (by omega)]

/-! ### The matching of a list of slots -/

/-- The map given by a list of slots. -/
def mk (j : ℕ) : ℕ → List (ℕ × Bool) → ℕ → ℕ
  | _, [], y => y
  | x, s :: t, y => if y = x then fstS j s else if y = fstS j s then x else mk j (lstS j s) t y

theorem links_congr {μ μ' : ℕ → ℕ} {j : ℕ} : ∀ (L : List (ℕ × Bool)) (x : ℕ),
    (∀ y ∈ verts j x L, μ' y = μ y) → Links μ j x L → Links μ' j x L
  | [], x, h, hl => (h x (by simp [verts])).trans hl
  | s :: t, x, h, hl =>
    ⟨(h x (by simp [verts])).trans hl.1, (h _ (by simp [verts])).trans hl.2.1,
      links_congr t _ (fun y hy ↦ h y (by simp [verts, hy])) hl.2.2⟩

theorem links_mk {j : ℕ} : ∀ (L : List (ℕ × Bool)) (x : ℕ), (verts j x L).Nodup →
    Links (mk j x L) j x L
  | [], _, _ => rfl
  | s :: t, x, h => by
    simp only [verts, List.nodup_cons, List.mem_cons, not_or] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨by simp [mk], by simp [mk, Ne.symm h1], ?_⟩
    refine links_congr t _ (fun y hy ↦ ?_) (links_mk t _ h4)
    have e1 : y ≠ x := fun h ↦ h2 (h ▸ hy)
    have e2 : y ≠ fstS j s := fun h ↦ h3 (h ▸ hy)
    simp only [mk, e1, e2, ↓reduceIte]

theorem nodup_verts {k : ℕ} {L : List (ℕ × Bool)} (hf : Full k L) : (verts 1 1 L).Nodup := by
  have h : (verts 1 1 L).toFinset = Finset.Icc 1 (2 * k + 1) := by
    ext y
    rw [List.mem_toFinset]
    exact hf.mem_verts (j := 1) le_rfl (by omega) y
  have hc : (verts 1 1 L).toFinset.card = (verts 1 1 L).length := by
    rw [h, verts_length, hf.length]; simp
  exact Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp hc)

/-! ### Lemma 5.11 -/

/-- The order as a list of blocks. -/
def ordOf {k : ℕ} (τ : Equiv.Perm (Fin k)) : List ℕ := List.ofFn fun a ↦ (τ a : ℕ) + 1

theorem ordOf_perm {k : ℕ} (τ : Equiv.Perm (Fin k)) : (ordOf τ).Perm (List.range' 1 k) := by
  refine (List.Subperm.perm_of_length_le (List.subperm_of_subset List.nodup_range' ?_) ?_).symm
  · intro i hi
    rw [List.mem_range'_1] at hi
    rw [ordOf, List.mem_ofFn]
    refine ⟨τ.symm ⟨i - 1, by omega⟩, ?_⟩
    simp only [Equiv.apply_symm_apply]
    omega
  · simp [ordOf]

/-- The slots of a matching that meets the blocks in the order `τ`. -/
theorem slots_of_meets {k : ℕ} {μ : ℕ → ℕ} {h : ℕ} (hμ : IsHoled k μ h)
    {τ : Equiv.Perm (Fin k)} (hm : MeetsInOrder k μ τ) :
    ∃ L, Links μ 1 1 L ∧ Full k L ∧ L.map Prod.fst = ordOf τ := by
  obtain ⟨p, h0, hp, ho⟩ := hm
  have he : μ (p (2 * k)) = p (2 * k) := by
    have hk := altPath_mem hp (i := 2 * k) (by omega)
    obtain ⟨n, hn, e⟩ := altPath_surj hp (hμ.1 _ hk).1
    rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
    · by_cases hc : c = k
      · rw [← e, hc]
      · have h1 := hp.2.1 c (by rw [card_pos]; omega)
        rw [e, (hμ.1 _ hk).2] at h1
        have := altPath_inj hp (by omega) (by omega) h1
        omega
    · have h1 := hp.2.1 c (by rw [card_pos]; omega)
      have h2 := (hμ.1 _ (altPath_mem hp (i := 2 * c) (by omega))).2
      rw [h1, e, (hμ.1 _ hk).2] at h2
      have := altPath_inj hp (by omega) (by omega) h2
      omega
  obtain ⟨L, hl, hf, e⟩ := exists_slots (j := 1) le_rfl (fun x hx ↦ (hμ.1 x hx).2) h0 hp he
  refine ⟨L, hl, hf, ?_⟩
  refine List.ext_getElem (by simp [e, ordOf]) ?_
  intro a h1 h2
  have ha : a < k := by simpa [ordOf] using h2
  have := ho ⟨a, ha⟩
  simp only [e, ordOf, List.map_map, List.getElem_map, List.getElem_range, Function.comp,
    List.getElem_ofFn, slotOf]
  simp only at this
  split_ifs <;> simp only <;> omega

theorem meets_of_slots {k : ℕ} {μ : ℕ → ℕ} {L : List (ℕ × Bool)} (hf : Full k L)
    (hl : Links μ 1 1 L) {τ : Equiv.Perm (Fin k)} (ho : L.map Prod.fst = ordOf τ) :
    MeetsInOrder k μ τ := by
  obtain ⟨hp, _⟩ := altPath_of_links (μ := μ) (j := 1) le_rfl (by omega) hf hl
  refine ⟨fun n ↦ (verts 1 1 L).getD n 0, verts_getD_zero _ _ _, hp, fun a ↦ ?_⟩
  have ha : (a : ℕ) < L.length := by rw [hf.length]; exact a.2
  have h1 := (verts_fst (j := 1) L 1 a ha).1
  have h2 : L[(a : ℕ)].1 = τ a + 1 := by
    have : (L.map Prod.fst)[(a : ℕ)]'(by simpa using ha) = (ordOf τ)[(a : ℕ)]'(by simp [ordOf]) := by
      simp only [ho]
    simpa [ordOf] using this
  change (verts 1 1 L).getD (2 * a + 1) 0 = _ ∨ (verts 1 1 L).getD (2 * a + 1) 0 = _
  rw [h1]
  unfold fstS lo
  split_ifs <;> omega

theorem slots_eq {k : ℕ} {μ : ℕ → ℕ} {h : ℕ} (hμ : IsHoled k μ h) (hP : PassesPathTest k μ)
    {L : List (ℕ × Bool)} (hf : Full k L) (hl : Links μ 1 1 L) :
    L = slotsOf k (L.map Prod.fst) :=
  eq_slotsOf hf (good_of_test hμ hP k 1 L le_rfl (by omega) hf hl)

/-- The slots of a matching that passes the path test. -/
theorem slots_of_passing {k : ℕ} {μ : ℕ → ℕ} {h : ℕ} (hμ : IsHoled k μ h)
    (hP : PassesPathTest k μ) :
    ∃ ord : List ℕ, ord.Perm (List.range' 1 k) ∧ Links μ 1 1 (slotsOf k ord) := by
  obtain ⟨p, h0, hp, he, _⟩ := hP 1 (by simp) rfl
  obtain ⟨L, hl, hf, _⟩ := exists_slots (j := 1) le_rfl (fun x hx ↦ (hμ.1 x hx).2) h0 hp he
  exact ⟨L.map Prod.fst, hf, by rw [← slots_eq hμ hP hf hl]; exact hl⟩

/-- **Lemma 5.11** (`nh:count`). The directions of the blocks are determined by their order. -/
theorem blockOrderStatement : BlockOrderStatement := by
  intro k _
  constructor
  · intro τ
    have hf := full_slotsOf (ordOf_perm τ)
    have hl := links_mk _ _ (nodup_verts hf)
    refine ⟨_, ⟨holed_of_links hf hl, test_of_good hf hl (good_slotsOf (ordOf_perm τ))⟩,
      meets_of_slots hf hl (slotsOf_fst k _), ?_⟩
    rintro μ' ⟨⟨h, hμ⟩, hP⟩ hm x hx
    obtain ⟨L, hl', hf', ho⟩ := slots_of_meets hμ hm
    have e := slots_eq hμ hP hf' hl'
    rw [ho] at e
    rw [e] at hl'
    exact links_values _ _ hl hl' x ((hf.mem_verts (j := 1) le_rfl (by omega) x).mpr hx)
  · rintro μ ⟨⟨h, hμ⟩, hP⟩
    obtain ⟨ord, ho, hl⟩ := slots_of_passing hμ hP
    have hf := full_slotsOf ho
    have hlen : ord.length = k := by simpa using ho.length_eq
    have hmem : ∀ a : Fin k, 1 ≤ ord[(a : ℕ)] ∧ ord[(a : ℕ)] < 1 + k := fun a ↦
      List.mem_range'_1.mp (ho.mem_iff.mp (List.getElem_mem _))
    let g : Fin k → Fin k := fun a ↦ ⟨ord[(a : ℕ)] - 1, by have := hmem a; omega⟩
    have hg : Function.Injective g := by
      intro a b hab
      have h1 := hmem a
      have h2 := hmem b
      have h3 : ord[(a : ℕ)] - 1 = ord[(b : ℕ)] - 1 := congrArg Fin.val hab
      have h4 : ord[(a : ℕ)] = ord[(b : ℕ)] := by omega
      exact Fin.ext ((ho.nodup_iff.mpr List.nodup_range').getElem_inj_iff.mp h4)
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have hτ : ordOf τ = ord := by
      refine List.ext_getElem (by simp [ordOf, hlen]) ?_
      intro a h1 h2
      have := hmem ⟨a, by omega⟩
      simp only [ordOf, List.getElem_ofFn, τ, Equiv.ofBijective_apply, g]
      simp only at this
      omega
    refine ⟨τ, meets_of_slots hf hl (by rw [slotsOf_fst, hτ]), ?_⟩
    intro τ' hm
    obtain ⟨L, hl', hf', ho'⟩ := slots_of_meets hμ hm
    have e : L = slotsOf k ord :=
      links_unique _ _ _ (by rw [hf.length, hf'.length]) hf'.pos hf.pos hl' hl
    have e2 : ordOf τ' = ordOf τ := by rw [← ho', e, slotsOf_fst, hτ]
    ext a
    have := congrFun (List.ofFn_injective e2) a
    omega

end Finite
end FrankNonStrong
end GraphPuzzles
