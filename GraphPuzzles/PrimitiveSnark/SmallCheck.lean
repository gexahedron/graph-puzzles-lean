module

public import GraphPuzzles.PrimitiveSnark.Defs

@[expose] public section

/-!
# Small lane: kernel-checkable criteria for explicit graphs

Criterion lemmas that turn facts about explicit `FinGraph`s into decidable statements that are
cheap for `decide +kernel`:

* decidability instances (scoped to `GraphPuzzles.PrimitiveSnark.Small`) for colourings, cubicity,
  closedness, even edge sets, simplicity and `2`-pole data;
* **uncolourability** from a verified backtracking search (`noCol`): the search runs over a list of
  edges and tries the three nonzero colours on each, rejecting a colour that repeats at a vertex;
  if every branch fails, no colouring exists (`not_colourable_of_noCol`);
* **connectivity** from a breadth-first reachability computation (`reach`);
* **girth five** from the absence of nonempty even edge sets with at most four edges;
* **bicriticality** from explicit colourings of the poles `G - {x, y}` for `x < y`;
* explicit **bijections of free ends** from lookup tables.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace Small

open Finset FinGraph

/-! ## Decidability instances -/

scoped instance instDecIsColouring (G : FinGraph) (c : ℕ → Color) : Decidable (G.IsColouring c) :=
  inferInstanceAs (Decidable ((∀ e ∈ G.Es, c e ≠ 0) ∧
    ∀ v ∈ G.Vs, ∀ h₁ ∈ G.halfEdgesIn G.Es v, ∀ h₂ ∈ G.halfEdgesIn G.Es v,
      c h₁.1 = c h₂.1 → h₁ = h₂))

scoped instance instDecIsCubic (G : FinGraph) : Decidable G.IsCubic :=
  inferInstanceAs (Decidable (∀ v ∈ G.Vs, G.deg v = 3))

scoped instance instDecIsClosed (G : FinGraph) : Decidable G.IsClosed :=
  inferInstanceAs (Decidable (∀ e ∈ G.Es, ∀ i, G.ends e i ∈ G.Vs))

scoped instance instDecIsEven (G : FinGraph) (F : Finset ℕ) : Decidable (G.IsEven F) :=
  inferInstanceAs (Decidable (∀ v ∈ G.Vs, Even (G.degIn F v)))

scoped instance instDecIsSimple (G : FinGraph) : Decidable (IsSimple G) :=
  inferInstanceAs (Decidable ((∀ e ∈ G.Es, G.ends e 0 ≠ G.ends e 1) ∧
    ∀ e ∈ G.Es, ∀ f ∈ G.Es, e ≠ f →
      ¬ ((G.ends e 0 = G.ends f 0 ∧ G.ends e 1 = G.ends f 1) ∨
        (G.ends e 0 = G.ends f 1 ∧ G.ends e 1 = G.ends f 0))))

scoped instance instDecIsKPole (G : FinGraph) (k : ℕ) : Decidable (IsKPole G k) :=
  inferInstanceAs (Decidable (G.IsCubic ∧ (freeEnds G).card = k))

scoped instance instDecIsCubicGraph (G : FinGraph) : Decidable (IsCubicGraph G) :=
  inferInstanceAs (Decidable (G.IsClosed ∧ G.IsCubic))

/-! ## Colour codes -/

/-- The colour with code `k`: `1 ↦ (1,0)`, `2 ↦ (0,1)`, anything else `↦ (1,1)`. -/
def code (k : ℕ) : Color := if k = 1 then (1, 0) else if k = 2 then (0, 1) else (1, 1)

theorem code_ne_zero (k : ℕ) : code k ≠ 0 := by
  unfold code
  split_ifs <;> decide

/-! ## Uncolourability by a verified backtracking search -/

/-- The numerical code of a colour; it is injective, and the nonzero colours get `1, 2, 3`.  The
search works with codes, so that the kernel never computes in `ZMod 2`. -/
def toCode (κ : Color) : ℕ := κ.1.val + 2 * κ.2.val

theorem toCode_injective : Function.Injective toCode := by
  intro a b h
  revert a b
  decide

theorem toCode_mem {κ : Color} (h : κ ≠ 0) : toCode κ ∈ [1, 2, 3] := by
  revert κ
  decide

/-- The code `k` on the edge `e` repeats at a common end with an earlier coded edge. -/
def clash (G : FinGraph) (e k : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: rest => (p.1 != e && p.2 == k &&
      (G.ends e 0 == G.ends p.1 0 || G.ends e 0 == G.ends p.1 1 ||
        G.ends e 1 == G.ends p.1 0 || G.ends e 1 == G.ends p.1 1)) || clash G e k rest

/-- The backtracking search: `true` if no colouring of the edges of the list extends the partial
colouring `asg` (given by codes; a loop is never colourable). -/
def noCol (G : FinGraph) : List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | e :: rest, asg => [1, 2, 3].all fun k ↦
      (G.ends e 0 == G.ends e 1) || clash G e k asg || noCol G rest ((e, k) :: asg)

variable {G : FinGraph} {c : ℕ → Color}

theorem clash_eq_false (hcl : G.IsClosed) (hc : G.IsColouring c) {e : ℕ} (he : e ∈ G.Es) :
    ∀ asg : List (ℕ × ℕ), (∀ p ∈ asg, p.1 ∈ G.Es ∧ toCode (c p.1) = p.2) →
      clash G e (toCode (c e)) asg = false := by
  intro asg
  induction asg with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro hasg
    have hp := hasg p List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 ∈ G.Es ∧ toCode (c q.1) = q.2 :=
      fun q hq ↦ hasg q (List.mem_cons_of_mem _ hq)
    simp only [clash, ih hrest, Bool.or_false]
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hne, hcol⟩, hshare⟩ := h
    have hsame : c e = c p.1 := toCode_injective (by rw [hp.2, hcol])
    have key : ∀ i j : Fin 2, G.ends e i = G.ends p.1 j → False := by
      intro i j hij
      have hw := hcl e he i
      have h₁ : (e, i) ∈ G.halfEdgesIn G.Es (G.ends e i) := mem_halfEdgesIn.mpr ⟨he, rfl⟩
      have h₂ : (p.1, j) ∈ G.halfEdgesIn G.Es (G.ends e i) :=
        mem_halfEdgesIn.mpr ⟨hp.1, hij.symm⟩
      have := hc.unique_halfEdge hw h₁ h₂ hsame
      exact hne (congrArg Prod.fst this).symm
    rcases hshare with ((h | h) | h) | h
    · exact key 0 0 h
    · exact key 0 1 h
    · exact key 1 0 h
    · exact key 1 1 h

theorem noCol_eq_false (hcl : G.IsClosed) (hc : G.IsColouring c) :
    ∀ (es : List ℕ) (asg : List (ℕ × ℕ)), (∀ e ∈ es, e ∈ G.Es) →
      (∀ p ∈ asg, p.1 ∈ G.Es ∧ toCode (c p.1) = p.2) → noCol G es asg = false := by
  intro es
  induction es with
  | nil => intro _ _ _; rfl
  | cons e rest ih =>
    intro asg hes hasg
    have he : e ∈ G.Es := hes e List.mem_cons_self
    have hrest : ∀ f ∈ rest, f ∈ G.Es := fun f hf ↦ hes f (List.mem_cons_of_mem _ hf)
    simp only [noCol]
    rw [Bool.eq_false_iff]
    intro h
    rw [List.all_eq_true] at h
    have h1 := h (toCode (c e)) (toCode_mem (hc.1 e he))
    have hloop : (G.ends e 0 == G.ends e 1) = false := by
      rw [beq_eq_false_iff_ne]
      exact hc.ends_ne he (hcl e he 0)
    have hasg' : ∀ p ∈ (e, toCode (c e)) :: asg, p.1 ∈ G.Es ∧ toCode (c p.1) = p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨he, rfl⟩
      · exact hasg p hp
    rw [hloop, clash_eq_false hcl hc he asg hasg, ih _ hrest hasg'] at h1
    exact absurd h1 (by decide)

/-- **Uncolourability from the search.** -/
theorem not_colourable_of_noCol (hcl : G.IsClosed) (es : List ℕ) (hes : ∀ e ∈ es, e ∈ G.Es)
    (h : noCol G es [] = true) : ¬ G.Colourable := by
  rintro ⟨c, hc⟩
  rw [noCol_eq_false hcl hc es [] hes (by simp)] at h
  exact absurd h (by decide)

/-! ## Colourings from codes -/

/-- Normalised codes: `1`, `2`, and `3` for everything else. -/
def normCode (k : ℕ) : ℕ := if k = 1 then 1 else if k = 2 then 2 else 3

theorem code_eq_code {a b : ℕ} (h : code a = code b) : normCode a = normCode b := by
  unfold code at h
  unfold normCode
  split_ifs at h ⊢ <;> first | rfl | exact absurd h (by decide)

/-- **A colouring by codes**, checked without computing in `ZMod 2`. -/
theorem isColouring_code (d : ℕ → ℕ)
    (h : ∀ v ∈ G.Vs, ∀ h₁ ∈ G.halfEdgesIn G.Es v, ∀ h₂ ∈ G.halfEdgesIn G.Es v,
      normCode (d h₁.1) = normCode (d h₂.1) → h₁ = h₂) :
    G.IsColouring fun e ↦ code (d e) :=
  ⟨fun _ _ ↦ code_ne_zero _, fun v hv h₁ hh₁ h₂ hh₂ heq ↦ h v hv h₁ hh₁ h₂ hh₂ (code_eq_code heq)⟩

/-- The base-`4` digit `e` of `n`. -/
def digit (n e : ℕ) : ℕ := n / 4 ^ e % 4

/-! ## Connectivity by reachability -/

/-- One breadth-first step inside `X`: add the vertices of `X` joined to `R` by an edge of
`G[X]`. -/
def reachStep (G : FinGraph) (X R : Finset ℕ) : Finset ℕ :=
  R ∪ X.filter fun v ↦ ∃ e ∈ G.edgesIn X,
    (G.ends e 0 ∈ R ∧ G.ends e 1 = v) ∨ (G.ends e 1 ∈ R ∧ G.ends e 0 = v)

/-- `n` breadth-first steps inside `X` from `R`. -/
def reach (G : FinGraph) (X : Finset ℕ) : Finset ℕ → ℕ → Finset ℕ
  | R, 0 => R
  | R, n + 1 => reach G X (reachStep G X R) n

theorem reach_side {X Y : Finset ℕ} (hY : ∀ e ∈ G.edgesIn X, (G.ends e 0 ∈ Y ↔ G.ends e 1 ∈ Y))
    {r : ℕ} : ∀ (n : ℕ) (R : Finset ℕ), (∀ u ∈ R, (u ∈ Y ↔ r ∈ Y)) →
      ∀ u ∈ reach G X R n, (u ∈ Y ↔ r ∈ Y) := by
  intro n
  induction n with
  | zero => intro R hR; exact hR
  | succ n ih =>
    intro R hR
    apply ih
    intro u hu
    simp only [reachStep, Finset.mem_union, Finset.mem_filter] at hu
    rcases hu with hu | ⟨-, e, he, h⟩
    · exact hR u hu
    · rcases h with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
      · rw [← hY e he]; exact hR _ h0
      · rw [hY e he]; exact hR _ h1

/-- **Connectivity from reachability.** -/
theorem inducedConnected_of_reach {X : Finset ℕ} {r : ℕ} (hr : r ∈ X) (n : ℕ)
    (h : X ⊆ reach G X {r} n) : InducedConnected G X := by
  refine ⟨⟨r, hr⟩, fun Y hYX hYne hYne' ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hside : ∀ e ∈ G.edgesIn X, (G.ends e 0 ∈ Y ↔ G.ends e 1 ∈ Y) := hno
  have hall : ∀ u ∈ X, (u ∈ Y ↔ r ∈ Y) := fun u hu ↦
    reach_side hside n {r} (by simp) u (h hu)
  obtain ⟨y, hy⟩ := hYne
  have hrY : r ∈ Y := (hall y (hYX hy)).mp hy
  exact hYne' (Finset.Subset.antisymm hYX fun u hu ↦ (hall u hu).mpr hrY)

/-- **`2`-connectivity from reachability**: `G` is connected, and `G - v` is connected for every
vertex `v` (from the root `root v`). -/
theorem twoConnected_of_reach (root : ℕ → ℕ) (n : ℕ) {r₀ : ℕ} (hr₀ : r₀ ∈ G.Vs)
    (hc : G.Vs ⊆ reach G G.Vs {r₀} n) (h2 : 2 < G.Vs.card)
    (h : ∀ v ∈ G.Vs, root v ∈ G.Vs.erase v ∧ G.Vs.erase v ⊆ reach G (G.Vs.erase v) {root v} n) :
    TwoConnected G :=
  ⟨inducedConnected_of_reach hr₀ n hc, h2, fun v hv ↦
    inducedConnected_of_reach (h v hv).1 n (h v hv).2⟩

/-! ## Girth five -/

/-- **Girth five** from the absence of nonempty even edge sets with at most four edges. -/
theorem girth5_of_check (h : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ F ∈ G.Es.powersetCard k,
    ¬ G.IsEven F) : G.Girth5 := by
  intro F hF hne hev
  by_contra hlt
  push Not at hlt
  have hpos := Finset.card_pos.mpr hne
  have hk : F.card ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact h _ hk F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) hev

/-! ## Bicriticality from certificates -/

/-- Half-edges of a pole at a vertex of the pole are half-edges of the graph. -/
theorem mem_halfEdgesIn_of_pole {X : Finset ℕ} {v : ℕ} {h : ℕ × Fin 2}
    (hh : h ∈ (G.pole X).halfEdgesIn (G.pole X).Es v) : h ∈ G.halfEdgesIn G.Es v := by
  rw [mem_halfEdgesIn, pole_Es, Finset.mem_union] at hh
  refine mem_halfEdgesIn.mpr ⟨?_, hh.2⟩
  rcases hh.1 with h' | h'
  · exact edgesIn_subset X h'
  · exact bd_subset X h'

/-- **Bicriticality from a table of coded colourings.**  `incTbl` lists, for every vertex, a list
containing its half-edges; `tbl` gives, for every pair `x < y` of vertices, a number whose base-`4`
digits colour the pole `G - {x, y}`. -/
theorem isBicritical_of_table (incTbl : List (ℕ × List (ℕ × Fin 2))) (tbl : List (ℕ × ℕ × ℕ))
    (hinc : ∀ v ∈ G.Vs, ∃ q ∈ incTbl, q.1 = v ∧ ∀ h ∈ G.halfEdgesIn G.Es v, h ∈ q.2)
    (hcov : ∀ x ∈ G.Vs, ∀ y ∈ G.Vs, x < y → ∃ p ∈ tbl, p.1 = x ∧ p.2.1 = y)
    (hchk : ∀ p ∈ tbl, ∀ q ∈ incTbl, q.1 ≠ p.1 → q.1 ≠ p.2.1 → ∀ h₁ ∈ q.2, ∀ h₂ ∈ q.2,
      normCode (digit p.2.2 h₁.1) = normCode (digit p.2.2 h₂.1) → h₁ = h₂) :
    G.IsBicritical := by
  have key : ∀ x ∈ G.Vs, ∀ y ∈ G.Vs, x < y → (G.pole (G.Vs \ {x, y})).Colourable := by
    intro x hx y hy hlt
    obtain ⟨p, hp, rfl, rfl⟩ := hcov x hx y hy hlt
    refine ⟨_, isColouring_code (d := digit p.2.2) ?_⟩
    intro v hv h₁ hh₁ h₂ hh₂ heq
    have hv' : v ∈ G.Vs \ {p.1, p.2.1} := hv
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    obtain ⟨q, hq, rfl, hqv⟩ := hinc _ hv'.1
    exact hchk p hp q hq hv'.2.1 hv'.2.2 h₁ (hqv _ (mem_halfEdgesIn_of_pole hh₁))
      h₂ (hqv _ (mem_halfEdgesIn_of_pole hh₂)) heq
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact key x hx y hy hlt
  · rw [Finset.pair_comm]
    exact key y hy x hx hlt

/-! ## Explicit bijections and isomorphisms -/

/-- The map of pairs given by a lookup table (identity outside the table). -/
def tableMap {α : Type} [BEq α] (tbl : List (α × α)) (a : α) : α := (tbl.lookup a).getD a

/-- A bijection between two finite sets of free ends from explicit maps. -/
def equivOfMaps {A B : Finset (ℕ × Fin 2)} (f g : ℕ × Fin 2 → ℕ × Fin 2)
    (hf : ∀ a ∈ A, f a ∈ B) (hg : ∀ b ∈ B, g b ∈ A) (hgf : ∀ a ∈ A, g (f a) = a)
    (hfg : ∀ b ∈ B, f (g b) = b) : A ≃ B where
  toFun a := ⟨f a.1, hf a.1 a.2⟩
  invFun b := ⟨g b.1, hg b.1 b.2⟩
  left_inv a := Subtype.ext (hgf a.1 a.2)
  right_inv b := Subtype.ext (hfg b.1 b.2)

/-- The flip of an edge map: reverse the ends when end `0` is not mapped to end `0`. -/
def flipOf (Γ₁ Γ₂ : FinGraph) (fv fe : ℕ → ℕ) (e : ℕ) : Bool :=
  !(Γ₂.ends (fe e) 0 == fv (Γ₁.ends e 0))

/-- An isomorphism from explicit maps whose conditions are all checked. -/
def isoOfMaps (Γ₁ Γ₂ : FinGraph) (fv gv fe ge : ℕ → ℕ)
    (h : (∀ v ∈ Γ₁.Vs, fv v ∈ Γ₂.Vs) ∧ (∀ v ∈ Γ₂.Vs, gv v ∈ Γ₁.Vs) ∧
      (∀ v ∈ Γ₁.Vs, gv (fv v) = v) ∧ (∀ v ∈ Γ₂.Vs, fv (gv v) = v) ∧
      (∀ e ∈ Γ₁.Es, fe e ∈ Γ₂.Es) ∧ (∀ e ∈ Γ₂.Es, ge e ∈ Γ₁.Es) ∧
      (∀ e ∈ Γ₁.Es, ge (fe e) = e) ∧ (∀ e ∈ Γ₂.Es, fe (ge e) = e) ∧
      (∀ e ∈ Γ₁.Es, ∀ i, Γ₁.ends e i ∈ Γ₁.Vs ↔
        Γ₂.ends (fe e) (sw (flipOf Γ₁ Γ₂ fv fe e) i) ∈ Γ₂.Vs) ∧
      (∀ e ∈ Γ₁.Es, ∀ i, Γ₁.ends e i ∈ Γ₁.Vs →
        fv (Γ₁.ends e i) = Γ₂.ends (fe e) (sw (flipOf Γ₁ Γ₂ fv fe e) i))) : Iso Γ₁ Γ₂ where
  fv := fv
  gv := gv
  fe := fe
  ge := ge
  flip := flipOf Γ₁ Γ₂ fv fe
  fv_mem := h.1
  gv_mem := h.2.1
  gv_fv := h.2.2.1
  fv_gv := h.2.2.2.1
  fe_mem := h.2.2.2.2.1
  ge_mem := h.2.2.2.2.2.1
  ge_fe := h.2.2.2.2.2.2.1
  fe_ge := h.2.2.2.2.2.2.2.1
  ends_iff := h.2.2.2.2.2.2.2.2.1
  map_ends := h.2.2.2.2.2.2.2.2.2

end Small
end PrimitiveSnark
end GraphPuzzles
