module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Suppressing one vertex of degree two: the smaller graph

Half-edge sums `hsum` express degrees, parities and divergences uniformly. `Deg2 G w e₁ i₁ e₂ i₂`
says that the half-edges at `w` are `(e₁, i₁)` and `(e₂, i₂)`, on two different edges that are not
loops. `supp` contracts `e₂`: the vertex `w` and the edge `e₂` disappear and `e₁` is rerouted to
the other end of `e₂`.
-/

namespace GraphPuzzles.FiveFlowOddness.Suppress

open LoopMultigraph SixFlow
open scoped BigOperators

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

theorem rev_ne (i : Fin 2) : Fin.rev i ≠ i := by revert i; decide

theorem eq_rev_of_ne {i j : Fin 2} (h : i ≠ j) : j = Fin.rev i := by revert i j; decide

/-- The sum of `g` over the half-edges at `x`. -/
def hsum {M : Type*} [AddCommMonoid M] (G : LoopMultigraph V E) (g : E → Fin 2 → M) (x : V) : M :=
  ∑ e, ∑ j, if G.endAt e j = x then g e j else 0

theorem degree_eq_hsum (G : LoopMultigraph V E) (x : V) :
    G.degree x = hsum G (fun _ _ ↦ 1) x := by
  unfold degree halfEdgesAt hsum
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  rfl

theorem incidence_eq_hsum [DecidableEq E] (G : LoopMultigraph V E) (F : Finset E) (x : V) :
    ∑ e ∈ F, G.edgeIncidence x e = hsum G (fun e _ ↦ if e ∈ F then (1 : F₂) else 0) x := by
  unfold hsum edgeIncidence
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)]
  have h0 : ∑ e ∈ Finset.univ.filter (· ∉ F), ∑ j : Fin 2,
      (if G.endAt e j = x then (if e ∈ F then (1 : F₂) else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by simp [(Finset.mem_filter.mp he).2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun e he ↦ by
    simp only [Fin.sum_univ_two, ite_eq_left he]

/-- The sign of an end: the first end counts positively, the second one negatively. -/
def sgn {A : Type*} [AddCommGroup A] (j : Fin 2) (a : A) : A := if j = 0 then a else -a

theorem sgn_sgn {A : Type*} [AddCommGroup A] (j : Fin 2) (a : A) : sgn j (sgn j a) = a := by
  unfold sgn; split_ifs <;> simp

theorem sgn_ne_zero {A : Type*} [AddCommGroup A] (j : Fin 2) {a : A} (h : a ≠ 0) :
    sgn j a ≠ 0 := by
  unfold sgn; split_ifs <;> simpa using h

theorem div_eq_hsum {A : Type*} [AddCommGroup A] (G : LoopMultigraph V E) (f : E → A) (x : V) :
    div G f x = hsum G (fun e j ↦ sgn j (f e)) x := by
  unfold div hsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two, sub_eq_add_neg]
  congr 1
  split_ifs <;> simp [sgn]

/-- The half-edges at `w` are `(e₁, i₁)` and `(e₂, i₂)`, on different edges, neither a loop. -/
structure Deg2 (G : LoopMultigraph V E) (w : V) (e₁ : E) (i₁ : Fin 2) (e₂ : E) (i₂ : Fin 2) :
    Prop where
  ne : e₁ ≠ e₂
  h₁ : G.endAt e₁ i₁ = w
  h₂ : G.endAt e₂ i₂ = w
  o₂ : G.endAt e₂ (Fin.rev i₂) ≠ w
  only : ∀ e j, G.endAt e j = w → (e = e₁ ∧ j = i₁) ∨ (e = e₂ ∧ j = i₂)

/-- A vertex of degree two whose edges all have an end of degree three. -/
theorem exists_deg2 (G : LoopMultigraph V E)
    (hap : ∀ e, G.degree (G.endAt e 0) = 3 ∨ G.degree (G.endAt e 1) = 3) {w : V}
    (hw : G.degree w = 2) : ∃ e₁ i₁ e₂ i₂, Deg2 G w e₁ i₁ e₂ i₂ := by
  classical
  have hloop : ∀ e, G.endAt e 0 = w → G.endAt e 1 = w → False := fun e h0 h1 ↦ by
    have := hap e
    rw [h0, h1, hw] at this
    omega
  have hloop' : ∀ e i, G.endAt e i = w → G.endAt e (Fin.rev i) = w → False := by
    intro e i
    fin_cases i
    · exact fun h h' ↦ hloop e h h'
    · exact fun h h' ↦ hloop e h' h
  have hc : (Finset.univ : Finset ({h : HalfEdge E // G.vertex h = w})).card = 2 := hw
  obtain ⟨⟨⟨e₁, i₁⟩, h₁⟩, ⟨⟨e₂, i₂⟩, h₂⟩, hne, huniv⟩ := Finset.card_eq_two.mp hc
  refine ⟨e₁, i₁, e₂, i₂, ?_, h₁, h₂, fun h ↦ hloop' e₂ i₂ h₂ h, ?_⟩
  · rintro rfl
    have hi : i₁ ≠ i₂ := by rintro rfl; exact hne rfl
    have hr : i₂ = Fin.rev i₁ := eq_rev_of_ne hi
    subst hr
    exact hloop' e₁ i₁ h₁ h₂
  · intro e j h
    have hm : (⟨(e, j), h⟩ : {h : HalfEdge E // G.vertex h = w}) ∈
        (Finset.univ : Finset {h : HalfEdge E // G.vertex h = w}) :=
      Finset.mem_univ _
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · have := congrArg Subtype.val hm
      exact Or.inl ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · have := congrArg Subtype.val hm
      exact Or.inr ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- The projection of the vertices: `w` goes to `y`. -/
def proj {w : V} (y : {x : V // x ≠ w}) (x : V) : {x : V // x ≠ w} :=
  if h : x = w then y else ⟨x, h⟩

omit [Fintype V] in
theorem proj_self {w : V} (y : {x : V // x ≠ w}) : proj y w = y := by simp [proj]

omit [Fintype V] in
theorem proj_of_ne {w : V} (y : {x : V // x ≠ w}) {x : V} (h : x ≠ w) : proj y x = ⟨x, h⟩ := by
  simp [proj, h]

variable [DecidableEq E]

/-- The suppressed graph: `e₂` is removed and `w` is sent to `y`. -/
def supp (G : LoopMultigraph V E) {w : V} (y : {x : V // x ≠ w}) (e₂ : E) :
    LoopMultigraph {x : V // x ≠ w} {e : E // e ≠ e₂} where
  endAt e j := proj y (G.endAt e.1 j)

variable {G : LoopMultigraph V E} {w : V} {e₁ : E} {i₁ : Fin 2} {e₂ : E} {i₂ : Fin 2}

/-- The other end of `e₂`. -/
def Deg2.y (D : Deg2 G w e₁ i₁ e₂ i₂) : {x : V // x ≠ w} := ⟨G.endAt e₂ (Fin.rev i₂), D.o₂⟩

theorem sum_rev {M : Type*} [AddCommMonoid M] (i : Fin 2) (f : Fin 2 → M) :
    ∑ j, f j = f i + f (Fin.rev i) := by
  fin_cases i
  · exact Fin.sum_univ_two f
  · exact (Fin.sum_univ_two f).trans (add_comm _ _)

/-- Half-edge sums are unchanged away from `w`. -/
theorem hsum_supp {M : Type*} [AddCommMonoid M] (D : Deg2 G w e₁ i₁ e₂ i₂) (g : E → Fin 2 → M)
    (hg : g e₁ i₁ = g e₂ (Fin.rev i₂)) (x : {x : V // x ≠ w}) :
    hsum (supp G D.y e₂) (fun e j ↦ g e.1 j) x = hsum G g x.1 := by
  unfold hsum
  rw [Fintype.sum_eq_add_sum_subtype_ne _ e₂]
  have h2 : (∑ j, if G.endAt e₂ j = x.1 then g e₂ j else 0) =
      if D.y = x then g e₁ i₁ else 0 := by
    rw [sum_rev i₂, ite_eq_right (by rw [D.h₂]; exact x.2.symm), zero_add, hg]
    simp only [Deg2.y, Subtype.ext_iff]
  have hterm : ∀ e : {e : E // e ≠ e₂},
      (∑ j, if (supp G D.y e₂).endAt e j = x then g e.1 j else 0) =
        (if e = ⟨e₁, D.ne⟩ then (if D.y = x then g e₁ i₁ else 0) else 0) +
          ∑ j, if G.endAt e.1 j = x.1 then g e.1 j else 0 := by
    rintro ⟨e, he⟩
    have hgood : ∀ j, G.endAt e j ≠ w →
        (if (supp G D.y e₂).endAt ⟨e, he⟩ j = x then g e j else 0) =
          if G.endAt e j = x.1 then g e j else 0 := by
      intro j hj
      simp only [supp, proj_of_ne _ hj, Subtype.ext_iff]
    by_cases h1 : e = e₁
    · subst h1
      have hr : G.endAt e (Fin.rev i₁) ≠ w := fun h ↦ by
        rcases D.only _ _ h with h | h
        · exact absurd h.2 (rev_ne i₁)
        · exact he h.1
      rw [sum_rev i₁, sum_rev i₁ (fun j ↦ if G.endAt e j = x.1 then g e j else 0), hgood _ hr]
      have ha : (if (supp G D.y e₂).endAt ⟨e, he⟩ i₁ = x then g e i₁ else 0) =
          if D.y = x then g e i₁ else 0 := by
        simp only [supp, D.h₁, proj_self]
      have hb : (if G.endAt e i₁ = x.1 then g e i₁ else 0) = 0 :=
        ite_eq_right (by rw [D.h₁]; exact x.2.symm)
      simp only [ha, hb, zero_add, ite_true]
    · have h0 : (⟨e, he⟩ : {e : E // e ≠ e₂}) ≠ ⟨e₁, D.ne⟩ := fun h ↦ h1 (congrArg Subtype.val h)
      rw [ite_eq_right h0, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ hgood j fun h ↦ ?_
      rcases D.only _ _ h with h | h
      · exact h1 h.1
      · exact he h.1
  rw [h2, Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_add_distrib]
  simp

/-- The half-edge sum at `w`. -/
theorem hsum_self {M : Type*} [AddCommMonoid M] (D : Deg2 G w e₁ i₁ e₂ i₂)
    (g : E → Fin 2 → M) : hsum G g w = g e₁ i₁ + g e₂ i₂ := by
  unfold hsum
  rw [← Fintype.sum_prod_type (f := fun p : E × Fin 2 ↦ if G.endAt p.1 p.2 = w then g p.1 p.2 else 0),
    ← Finset.sum_filter]
  have : (Finset.univ.filter fun p : E × Fin 2 ↦ G.endAt p.1 p.2 = w) = {(e₁, i₁), (e₂, i₂)} := by
    ext ⟨e, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨D.only e j, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact D.h₁
    · exact D.h₂
  rw [this, Finset.sum_pair fun h ↦ D.ne (congrArg Prod.fst h)]

theorem degree_supp (D : Deg2 G w e₁ i₁ e₂ i₂) (x : {x : V // x ≠ w}) :
    (supp G D.y e₂).degree x = G.degree x.1 := by
  rw [degree_eq_hsum, degree_eq_hsum]
  exact hsum_supp D (fun _ _ ↦ 1) rfl x

omit [DecidableEq E] in
theorem proj_ends (D : Deg2 G w e₁ i₁ e₂ i₂) :
    proj D.y (G.endAt e₂ 0) = proj D.y (G.endAt e₂ 1) := by
  have h : proj D.y (G.endAt e₂ i₂) = proj D.y (G.endAt e₂ (Fin.rev i₂)) := by
    rw [D.h₂, proj_self, proj_of_ne _ D.o₂, Deg2.y]
  revert h
  generalize D.y = y
  fin_cases i₂
  · exact fun h ↦ h
  · exact fun h ↦ h.symm

theorem bridgeless_supp (D : Deg2 G w e₁ i₁ e₂ i₂) (hG : G.IsBridgeless) :
    (supp G D.y e₂).IsBridgeless := by
  intro e c hc
  refine hG e.1 (fun x ↦ c (proj D.y x)) fun f hf ↦ ?_
  by_cases h : f = e₂
  · subst h
    exact congrArg c (proj_ends D)
  · exact hc ⟨f, h⟩ fun h' ↦ hf (congrArg Subtype.val h')

/-- A nowhere-zero flow of the suppressed graph extends. -/
theorem flow_of_supp (D : Deg2 G w e₁ i₁ e₂ i₂) (h : HasFiveFlow (supp G D.y e₂)) :
    HasFiveFlow G := by
  obtain ⟨φ, hφ, h0⟩ := h
  let ψ : E → ZMod 5 := fun e ↦
    if h : e = e₂ then sgn (Fin.rev i₂) (sgn i₁ (φ ⟨e₁, D.ne⟩)) else φ ⟨e, h⟩
  have hψ : ∀ e : {e : E // e ≠ e₂}, ψ e.1 = φ e := fun e ↦ by simp [ψ, e.2]
  have hψ₂ : ψ e₂ = sgn (Fin.rev i₂) (sgn i₁ (φ ⟨e₁, D.ne⟩)) := by simp [ψ]
  refine ⟨ψ, isFlow_of_forall_ne w fun x hx ↦ ?_, fun e ↦ ?_⟩
  · have := hsum_supp D (fun e j ↦ sgn j (ψ e))
      (by simp only [hψ₂, sgn_sgn]; rw [← hψ ⟨e₁, D.ne⟩]) ⟨x, hx⟩
    rw [div_eq_hsum, ← this]
    simp only [hψ]
    rw [← div_eq_hsum]
    exact hφ _
  · by_cases h : e = e₂
    · subst h
      rw [hψ₂]
      exact sgn_ne_zero _ (sgn_ne_zero _ (h0 _))
    · rw [hψ ⟨e, h⟩]
      exact h0 _

end GraphPuzzles.FiveFlowOddness.Suppress
