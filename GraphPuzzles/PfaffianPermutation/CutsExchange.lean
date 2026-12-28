module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Exchange of two colours along a path outside a set of vertices

`ed v` lists the three edges at the vertex `v`. For an edge colouring that is proper at the
vertices outside `K` and two colours, every terminal of these colours lies in a set of edges of
the two colours that is closed at the vertices outside `K` and contains exactly one more terminal
(`exists_chain`). Hence in a set of more than half of the terminals of the two colours there are
two terminals that can be exchanged (`Word.step`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Cuts

universe u v

variable {V : Type u} {E : Type v}

/-- The edge `e` has the end `v`. -/
def Inc (ed : V → Fin 3 → E) (e : E) (v : V) : Prop := ∃ i, ed v i = e

/-- Every edge has exactly two ends. -/
structure Good (ed : V → Fin 3 → E) : Prop where
  other : ∀ v i, ∃ w, w ≠ v ∧ Inc ed (ed v i) w
  two : ∀ e u v w, Inc ed e u → Inc ed e v → Inc ed e w → u = v ∨ u = w ∨ v = w

/-- The colouring is proper at every vertex outside `K`. -/
def Proper (ed : V → Fin 3 → E) (K : Set V) (c : E → Fin 3) : Prop :=
  ∀ v, v ∉ K → Function.Injective fun i ↦ c (ed v i)

/-- A terminal: an edge with one end in `K` and one end outside `K`. -/
def Term (ed : V → Fin 3 → E) (K : Set V) (e : E) : Prop :=
  (∃ u ∈ K, Inc ed e u) ∧ ∃ v, v ∉ K ∧ Inc ed e v

/-- `x` is one of the two colours. -/
def AB (a b x : Fin 3) : Prop := x = a ∨ x = b

instance (a b x : Fin 3) : Decidable (AB a b x) := by unfold AB; infer_instance

/-- A set of edges of two colours, closed at the vertices outside `K`, whose terminals are `t`
and `t'`. -/
structure Chain (ed : V → Fin 3 → E) (K : Set V) (c : E → Fin 3) (a b : Fin 3) (C : Set E)
    (t t' : E) : Prop where
  sub : ∀ e ∈ C, AB a b (c e)
  closed : ∀ v, v ∉ K → ∀ i j, AB a b (c (ed v j)) → ed v i ∈ C → ed v j ∈ C
  left : t ∈ C
  right : t' ∈ C
  ends : ∀ e ∈ C, Term ed K e → e = t ∨ e = t'

theorem exists_second : ∀ (a b : Fin 3), a ≠ b → ∀ g : Fin 3 → Fin 3, Function.Injective g →
    ∀ i, AB a b (g i) → ∃ j, j ≠ i ∧ AB a b (g j) ∧ ∀ l, AB a b (g l) → l = i ∨ l = j := by
  intro a b hab g hg i hi
  have hs := Finite.surjective_of_injective hg
  obtain ⟨x, hx⟩ := hs a
  obtain ⟨y, hy⟩ := hs b
  rcases hi with h | h
  · obtain rfl : i = x := hg (h.trans hx.symm)
    refine ⟨y, ?_, Or.inr hy, ?_⟩
    · rintro rfl
      exact hab (hx.symm.trans hy)
    · rintro l (hl | hl)
      · exact Or.inl (hg (hl.trans hx.symm))
      · exact Or.inr (hg (hl.trans hy.symm))
  · obtain rfl : i = y := hg (h.trans hy.symm)
    refine ⟨x, ?_, Or.inl hx, ?_⟩
    · rintro rfl
      exact hab (hx.symm.trans hy)
    · rintro l (hl | hl)
      · exact Or.inr (hg (hl.trans hx.symm))
      · exact Or.inl (hg (hl.trans hy.symm))

/-- Every terminal of the two colours is joined to another one. -/
theorem exists_chain [Finite V] {ed : V → Fin 3 → E} (hG : Good ed) {c : E → Fin 3} {a b : Fin 3}
    (hab : a ≠ b) : ∀ (m : ℕ) (K : Set V), (Kᶜ).ncard = m → Proper ed K c →
      ∀ t, Term ed K t → AB a b (c t) →
        ∃ C t', t' ≠ t ∧ Term ed K t' ∧ Chain ed K c a b C t t' := by
  intro m
  induction m with
  | zero =>
    rintro K hK - t ⟨-, v, hv, -⟩ -
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hK
    exact absurd (show v ∈ Kᶜ from hv) (by rw [hK]; exact Set.notMem_empty v)
  | succ m ih =>
    rintro K hK hc t ⟨⟨u, hu, hut⟩, v, hv, i, rfl⟩ ht
    obtain ⟨j, hji, hj, hl⟩ := exists_second a b hab _ (hc v hv) i ht
    have hne : ed v j ≠ ed v i := fun h ↦ hji (hc v hv (congrArg c h))
    -- the edges of the two colours at `v`
    have hat : ∀ e, Inc ed e v → AB a b (c e) → e = ed v i ∨ e = ed v j := by
      rintro _ ⟨l, rfl⟩ h
      rcases hl l h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- the ends of the edge `ed v i`
    have hends : ∀ x, Inc ed (ed v i) x → x ∉ K → x = v := by
      intro x hx hxK
      rcases hG.two _ u v x hut ⟨i, rfl⟩ hx with rfl | rfl | rfl
      · exact absurd hu hv
      · exact absurd hu hxK
      · rfl
    obtain ⟨w, hwv, hw⟩ := hG.other v j
    by_cases hwK : w ∈ K
    · refine ⟨{ed v i, ed v j}, ed v j, hne, ⟨⟨w, hwK, hw⟩, v, hv, j, rfl⟩, ?_, ?_, Or.inl rfl,
        Or.inr rfl, fun e he _ ↦ he⟩
      · rintro e (rfl | rfl)
        · exact ht
        · exact hj
      · intro x hx i' j' hj' hi'
        obtain rfl : x = v := by
          rcases hi' with h | h
          · exact hends x ⟨i', h⟩ hx
          · rcases hG.two _ w v x hw ⟨j, rfl⟩ ⟨i', h⟩ with rfl | rfl | rfl
            · exact absurd rfl hwv
            · exact absurd hwK hx
            · rfl
        exact hat _ ⟨j', rfl⟩ hj'
    · have hcard : ((insert v K)ᶜ).ncard = m := by
        have h1 : (insert v K)ᶜ = Kᶜ \ {v} := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          tauto
        have h2 := Set.ncard_sdiff_singleton_add_one (show v ∈ Kᶜ from hv) (Set.toFinite _)
        rw [h1]
        omega
      have hwK' : w ∉ insert v K := by
        rintro (h | h)
        · exact hwv h
        · exact hwK h
      obtain ⟨C, t', hne', ⟨⟨x, hx, hxt⟩, y, hy, hyt⟩, hC⟩ := ih (insert v K) hcard
        (fun x hx ↦ hc x fun h ↦ hx (Or.inr h)) (ed v j)
        ⟨⟨v, Or.inl rfl, j, rfl⟩, w, hwK', hw⟩ hj
      have hyK : y ∉ K := fun h ↦ hy (Or.inr h)
      have hyv : y ≠ v := fun h ↦ hy (Or.inl h)
      have hti : t' ≠ ed v i := by
        rintro rfl
        exact hyv (hends y hyt hyK)
      have hxK : x ∈ K := by
        rcases hx with rfl | h
        · rcases hat t' hxt (hC.sub _ hC.right) with h | h
          · exact absurd h hti
          · exact absurd h hne'
        · exact h
      have hjK : ∀ z ∈ K, ¬ Inc ed (ed v j) z := by
        intro z hz h
        rcases hG.two _ z v w h ⟨j, rfl⟩ hw with rfl | rfl | rfl
        · exact hv hz
        · exact hwK hz
        · exact hwv rfl
      refine ⟨insert (ed v i) C, t', hti, ⟨⟨x, hxK, hxt⟩, y, hyK, hyt⟩, ?_, ?_, Or.inl rfl,
        Or.inr hC.right, ?_⟩
      · rintro e (rfl | he)
        · exact ht
        · exact hC.sub e he
      · intro z hz i' j' hj' hi'
        by_cases hzv : z = v
        · subst hzv
          rcases hat _ ⟨j', rfl⟩ hj' with h | h
          · exact Or.inl h
          · rw [h]
            exact Or.inr hC.left
        · rcases hi' with h | h
          · exact absurd (hends z ⟨i', h⟩ hz) hzv
          · refine Or.inr (hC.closed z ?_ i' j' hj' h)
            rintro (h' | h')
            · exact hzv h'
            · exact hz h'
      · rintro e (rfl | he) ⟨⟨p, hp, hpe⟩, r, hr, hre⟩
        · exact Or.inl rfl
        · have hej : e ≠ ed v j := by
            rintro rfl
            exact hjK p hp hpe
          by_cases hrv : r = v
          · subst hrv
            rcases hat e hre (hC.sub e he) with h | h
            · exact Or.inl h
            · exact absurd h hej
          · have hr' : r ∉ insert v K := by
              rintro (h' | h')
              · exact hrv h'
              · exact hr h'
            rcases hC.ends e he ⟨⟨p, Or.inr hp, hpe⟩, r, hr', hre⟩ with h | h
            · exact absurd h hej
            · exact Or.inr h

/-- Two terminals joined to the same third one can be exchanged. -/
theorem Chain.merge {ed : V → Fin 3 → E} {K : Set V} {c : E → Fin 3} {a b : Fin 3} {C₁ C₂ : Set E}
    {t₁ t₂ m : E} (h₁ : Chain ed K c a b C₁ t₁ m) (h₂ : Chain ed K c a b C₂ t₂ m)
    (ht₁ : Term ed K t₁) (ht₂ : Term ed K t₂) (h12 : t₁ ≠ t₂) (h1m : t₁ ≠ m) (h2m : t₂ ≠ m) :
    Chain ed K c a b ((C₁ \ C₂) ∪ (C₂ \ C₁)) t₁ t₂ where
  sub := by
    rintro e (⟨h, -⟩ | ⟨h, -⟩)
    · exact h₁.sub e h
    · exact h₂.sub e h
  closed := by
    rintro v hv i j hj (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h₁.closed v hv i j hj h, fun hh ↦ h' (h₂.closed v hv j i (h₁.sub _ h) hh)⟩
    · exact Or.inr ⟨h₂.closed v hv i j hj h, fun hh ↦ h' (h₁.closed v hv j i (h₂.sub _ h) hh)⟩
  left := Or.inl ⟨h₁.left, fun h ↦ (h₂.ends _ h ht₁).elim h12 h1m⟩
  right := Or.inr ⟨h₂.left, fun h ↦ (h₁.ends _ h ht₂).elim (fun h ↦ h12 h.symm) h2m⟩
  ends := by
    rintro e (⟨h, h'⟩ | ⟨h, h'⟩) he
    · rcases h₁.ends e h he with rfl | rfl
      · exact Or.inl rfl
      · exact absurd h₂.right h'
    · rcases h₂.ends e h he with rfl | rfl
      · exact Or.inr rfl
      · exact absurd h₁.right h'

/-- Exchanging the two colours on a chain. -/
theorem Chain.exchange {ed : V → Fin 3 → E} {K : Set V} {c : E → Fin 3} {a b : Fin 3} {C : Set E}
    {t t' : E} (h : Chain ed K c a b C t t') (hc : Proper ed K c) :
    ∃ c' : E → Fin 3, Proper ed K c' ∧ (∀ e, Term ed K e → (e = t ∨ e = t') →
      c' e = Equiv.swap a b (c e)) ∧ ∀ e, Term ed K e → ¬ (e = t ∨ e = t') → c' e = c e := by
  classical
  refine ⟨fun e ↦ if e ∈ C then Equiv.swap a b (c e) else c e, ?_, ?_, ?_⟩
  · have aux : ∀ v, v ∉ K → ∀ i j, ed v i ∈ C → ed v j ∉ C →
        Equiv.swap a b (c (ed v i)) ≠ c (ed v j) := by
      intro v hv i j hi hj heq
      refine hj (h.closed v hv i j ?_ hi)
      rw [← heq]
      rcases h.sub _ hi with h' | h'
      · rw [h', Equiv.swap_apply_left]
        exact Or.inr rfl
      · rw [h', Equiv.swap_apply_right]
        exact Or.inl rfl
    intro v hv i j hij
    simp only at hij
    split_ifs at hij with hi hj hj
    · exact hc v hv ((Equiv.swap a b).injective hij)
    · exact absurd hij (aux v hv i j hi hj)
    · exact absurd hij.symm (aux v hv j i hj hi)
    · exact hc v hv hij
  · rintro e - (rfl | rfl)
    · simp only [h.left, ↓reduceIte]
    · simp only [h.right, ↓reduceIte]
  · intro e he hne
    have : e ∉ C := fun hC ↦ hne (h.ends e hC he)
    simp only [this, ↓reduceIte]

/-- `w` is the word of an exterior colouring, the terminals being listed by `T`. -/
def Word (ed : V → Fin 3 → E) (K : Set V) {m : ℕ} (T : Fin m → E) (w : Fin m → Fin 3) : Prop :=
  ∃ c, Proper ed K c ∧ ∀ i, c (T i) = w i

/-- The word after the exchange of the colours `a` and `b` at the terminals `i` and `j`. -/
def swapAt {m : ℕ} (a b : Fin 3) (i j : Fin m) (w : Fin m → Fin 3) (k : Fin m) : Fin 3 :=
  if k = i ∨ k = j then Equiv.swap a b (w k) else w k

/-- In a set of more than half of the terminals of two colours, two can be exchanged. -/
theorem Word.step [Finite V] {ed : V → Fin 3 → E} (hG : Good ed) {K : Set V} {m : ℕ}
    {T : Fin m → E} (hT : ∀ i, Term ed K (T i)) (hcov : ∀ e, Term ed K e → ∃ i, T i = e)
    (hinj : Function.Injective T) {w : Fin m → Fin 3} (hw : Word ed K T w) (a b : Fin 3)
    (hab : a ≠ b) (P : Finset (Fin m)) (hP : ∀ i ∈ P, AB a b (w i))
    (hcard : (Finset.univ.filter fun i ↦ i ∉ P ∧ AB a b (w i)).card < P.card) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ Word ed K T (swapAt a b i j w) := by
  obtain ⟨c, hc, hcw⟩ := hw
  have fin : ∀ i j C, Chain ed K c a b C (T i) (T j) → Word ed K T (swapAt a b i j w) := by
    intro i j C hC
    obtain ⟨c', hc', h1, h2⟩ := hC.exchange hc
    refine ⟨c', hc', fun k ↦ ?_⟩
    unfold swapAt
    split_ifs with hk
    · rw [h1 _ (hT k) (hk.imp (congrArg T) (congrArg T)), hcw]
    · rw [h2 _ (hT k) fun h ↦ hk (h.imp (fun h ↦ hinj h) (fun h ↦ hinj h)), hcw]
  have mate : ∀ i, ∃ j, i ∈ P → j ≠ i ∧ AB a b (w j) ∧ ∃ C, Chain ed K c a b C (T i) (T j) := by
    intro i
    by_cases hi : i ∈ P
    · obtain ⟨C, t', hne, ht', hC⟩ := exists_chain hG hab _ K rfl hc (T i) (hT i)
        (by rw [hcw]; exact hP i hi)
      obtain ⟨j, rfl⟩ := hcov t' ht'
      refine ⟨j, fun _ ↦ ⟨fun h ↦ hne (congrArg T h), ?_, C, hC⟩⟩
      rw [← hcw]
      exact hC.sub _ hC.right
    · exact ⟨i, fun h ↦ absurd h hi⟩
  choose g hg using mate
  by_cases hin : ∃ i ∈ P, g i ∈ P
  · obtain ⟨i, hi, hgi⟩ := hin
    obtain ⟨h1, -, C, hC⟩ := hg i hi
    exact ⟨i, hi, g i, hgi, h1.symm, fin _ _ C hC⟩
  · have hmaps : ∀ i ∈ P, g i ∈ Finset.univ.filter fun i ↦ i ∉ P ∧ AB a b (w i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hin ⟨i, hi, h⟩, (hg i hi).2.1⟩
    obtain ⟨i, hi, j, hj, hij, hgij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    obtain ⟨h1, -, C₁, hC₁⟩ := hg i hi
    obtain ⟨h2, -, C₂, hC₂⟩ := hg j hj
    rw [← hgij] at h2 hC₂
    exact ⟨i, hi, j, hj, hij, fin i j _ (hC₁.merge hC₂ (hT i) (hT j) (fun h ↦ hij (hinj h))
      (fun h ↦ h1 (hinj h).symm) (fun h ↦ h2 (hinj h).symm))⟩

end Cuts
end PfaffianPermutation
end GraphPuzzles
