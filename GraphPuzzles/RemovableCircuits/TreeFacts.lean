module

public import GraphPuzzles.RemovableCircuits.TreeDefs

@[expose] public section

/-!
# Consequences of an admissible tree

The observations (i), (ii), (iii) on admissible trees and the restriction property.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Tree

variable {N : ℕ} {g : Geo N}

/-- The readings of the tree are increasing along `P`, respectively along `Q`. -/
def Sorted (g : Geo N) (t : T (Fin N)) : Prop :=
  t.rP.Pairwise (· < ·) ∧ t.rQ.Pairwise (fun x y ↦ g.ht x < g.ht y)

theorem Sorted.node {k : Bool} {l r : T (Fin N)} (h : Sorted g (.node k l r)) :
    Sorted g l ∧ Sorted g r ∧ ∀ x ∈ l.rP, ∀ y ∈ r.rP,
      x < y ∧ if k then g.ht y < g.ht x else g.ht x < g.ht y := by
  obtain ⟨h1, h2⟩ := h
  rw [T.rP, List.pairwise_append] at h1
  cases k
  · rw [T.rQ, List.pairwise_append] at h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, fun x hx y hy ↦ ⟨h1.2.2 x hx y hy, by
      simpa using h2.2.2 x ((T.mem_rQ _ _).2 hx) y ((T.mem_rQ _ _).2 hy)⟩⟩
  · rw [T.rQ, List.pairwise_append] at h2
    exact ⟨⟨h1.1, h2.2.1⟩, ⟨h1.2.1, h2.1⟩, fun x hx y hy ↦ ⟨h1.2.2 x hx y hy, by
      simpa using h2.2.2 y ((T.mem_rQ _ _).2 hy) x ((T.mem_rQ _ _).2 hx)⟩⟩

theorem inv_comm (x y : Fin N) : g.Inv x y ↔ g.Inv y x := by
  unfold Geo.Inv; exact or_comm

/-- Across a node, pairs are inverted exactly when the bit is one. -/
theorem Sorted.inv {k : Bool} {l r : T (Fin N)} (h : Sorted g (.node k l r)) {x y : Fin N}
    (hx : x ∈ l.rP) (hy : y ∈ r.rP) : g.Inv x y ↔ k = true := by
  obtain ⟨h1, h2⟩ := h.node.2.2 x hx y hy
  unfold Geo.Inv
  cases k
  · simp only [Bool.false_eq_true, ite_false, iff_false] at h2 ⊢
    exact fun h ↦ h.elim (fun h ↦ absurd h.2 h2.not_gt) (fun h ↦ absurd h.1 h1.not_gt)
  · simp only [ite_true, iff_true] at h2 ⊢
    exact Or.inl ⟨h1, h2⟩

theorem Sorted.inv' {k : Bool} {l r : T (Fin N)} (h : Sorted g (.node k l r)) {x y : Fin N}
    (hx : x ∈ r.rP) (hy : y ∈ l.rP) : g.Inv x y ↔ k = true := by
  rw [inv_comm]; exact h.inv hy hx

/-- The restriction property with a deepest internal node. -/
theorem twin_aux (R : Fin N → Prop) (t : T (Fin N)) (ht : Sorted g t)
    (h : ∃ x y, x ∈ t.rP ∧ y ∈ t.rP ∧ R x ∧ R y ∧ x ≠ y) :
    ∃ x y, x ∈ t.rP ∧ y ∈ t.rP ∧ R x ∧ R y ∧ x ≠ y ∧
      g.AdjOn (fun z ↦ z ∈ t.rP ∧ R z) x y := by
  induction t with
  | leaf a =>
    obtain ⟨x, y, hx, hy, -, -, hne⟩ := h
    simp only [T.rP, List.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  | node k l r hl hr =>
    obtain ⟨sl, sr, hlr⟩ := ht.node
    have hlr' : ∀ x ∈ l.rP, ∀ y ∈ r.rP, x < y ∧ (g.ht y < g.ht x ∨ g.ht x < g.ht y) ∧
        (k = true ↔ g.ht y < g.ht x) := by
      intro x hx y hy
      obtain ⟨h1, h2⟩ := hlr x hx y hy
      cases k <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h2
      · exact ⟨h1, Or.inr h2, by simp [h2.le]⟩
      · exact ⟨h1, Or.inl h2, by simp [h2]⟩
    by_cases h1 : ∃ x y, x ∈ l.rP ∧ y ∈ l.rP ∧ R x ∧ R y ∧ x ≠ y
    · obtain ⟨x, y, hx, hy, rx, ry, hne, had⟩ := hl sl h1
      refine ⟨x, y, by simp [T.rP, hx], by simp [T.rP, hy], rx, ry, hne, ?_⟩
      rintro z ⟨hz, rz⟩
      rw [T.rP, List.mem_append] at hz
      rcases hz with hz | hz
      · exact had z ⟨hz, rz⟩
      · obtain ⟨a1, a2, a3⟩ := hlr' x hx z hz
        obtain ⟨b1, b2, b3⟩ := hlr' y hy z hz
        have := a3.symm.trans b3
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨c1, c2⟩ <;> omega
    by_cases h2 : ∃ x y, x ∈ r.rP ∧ y ∈ r.rP ∧ R x ∧ R y ∧ x ≠ y
    · obtain ⟨x, y, hx, hy, rx, ry, hne, had⟩ := hr sr h2
      refine ⟨x, y, by simp [T.rP, hx], by simp [T.rP, hy], rx, ry, hne, ?_⟩
      rintro z ⟨hz, rz⟩
      rw [T.rP, List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨a1, a2, a3⟩ := hlr' z hz x hx
        obtain ⟨b1, b2, b3⟩ := hlr' z hz y hy
        have := a3.symm.trans b3
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨c1, c2⟩ <;> omega
      · exact had z ⟨hz, rz⟩
    · have hL : ∀ x y, x ∈ l.rP → y ∈ l.rP → R x → R y → x = y := fun x y a b c d ↦
        by_contra fun e ↦ h1 ⟨x, y, a, b, c, d, e⟩
      have hR : ∀ x y, x ∈ r.rP → y ∈ r.rP → R x → R y → x = y := fun x y a b c d ↦
        by_contra fun e ↦ h2 ⟨x, y, a, b, c, d, e⟩
      have main : ∀ x y, x ∈ l.rP → y ∈ r.rP → R x → R y → x ≠ y →
          g.AdjOn (fun z ↦ z ∈ (T.node k l r).rP ∧ R z) x y := by
        rintro x y hx hy rx ry - z ⟨hz, rz⟩
        rw [T.rP, List.mem_append] at hz
        have : z = x ∨ z = y := hz.imp (hL z x · hx rz rx) (hR z y · hy rz ry)
        rcases this with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨c1, c2⟩ <;> omega
      obtain ⟨x, y, hx, hy, rx, ry, hne⟩ := h
      rw [T.rP, List.mem_append] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hL x y hx hy rx ry) hne
      · exact ⟨x, y, by simp [T.rP, hx], by simp [T.rP, hy], rx, ry, hne,
          main x y hx hy rx ry hne⟩
      · exact ⟨y, x, by simp [T.rP, hy], by simp [T.rP, hx], ry, rx, hne.symm,
          main y x hy hx ry rx hne.symm⟩
      · exact absurd (hR x y hx hy rx ry) hne

/-- (i) No induced four-vertex path. -/
theorem p4free_aux (t : T (Fin N)) (ht : Sorted g t) (p₁ p₂ p₃ p₄ : Fin N)
    (h₁ : p₁ ∈ t.rP) (h₂ : p₂ ∈ t.rP) (h₃ : p₃ ∈ t.rP) (h₄ : p₄ ∈ t.rP) :
    ¬ g.InducedPath p₁ p₂ p₃ p₄ := by
  induction t with
  | leaf a =>
    simp only [T.rP, List.mem_singleton] at h₁ h₂
    subst h₁ h₂
    rintro ⟨h, -⟩
    exact h.elim (fun h ↦ lt_irrefl _ h.1) (fun h ↦ lt_irrefl _ h.1)
  | node k l r hl hr =>
    obtain ⟨sl, sr, -⟩ := ht.node
    rintro h
    obtain ⟨a, b, c, d, e, f⟩ := id h
    have hi := @Sorted.inv _ _ _ _ _ ht
    have hi' := @Sorted.inv' _ _ _ _ _ ht
    rw [T.rP, List.mem_append] at h₁ h₂ h₃ h₄
    cases k
    · have q : ∀ x y, (x ∈ l.rP ∨ x ∈ r.rP) → (y ∈ l.rP ∨ y ∈ r.rP) → g.Inv x y →
          (x ∈ l.rP ∧ y ∈ l.rP) ∨ (x ∈ r.rP ∧ y ∈ r.rP) := by
        rintro x y (hx | hx) (hy | hy) hxy
        · exact Or.inl ⟨hx, hy⟩
        · simp [hi hx hy] at hxy
        · simp [hi' hx hy] at hxy
        · exact Or.inr ⟨hx, hy⟩
      have disj : ∀ x, x ∈ l.rP → x ∈ r.rP → False := fun x hx hy ↦
        lt_irrefl _ (ht.node.2.2 x hx x hy).1
      rcases q _ _ h₁ h₂ a with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
      rcases q _ _ h₂ h₃ b with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
      rcases q _ _ h₃ h₄ c with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;>
      first
        | exact hl sl u1 u2 v2 w2 h
        | exact hr sr u1 u2 v2 w2 h
        | exact disj _ u2 v1
        | exact disj _ v1 u2
        | exact disj _ v2 w1
        | exact disj _ w1 v2
    · have q : ∀ x y, (x ∈ l.rP ∨ x ∈ r.rP) → (y ∈ l.rP ∨ y ∈ r.rP) → ¬ g.Inv x y →
          (x ∈ l.rP ∧ y ∈ l.rP) ∨ (x ∈ r.rP ∧ y ∈ r.rP) := by
        rintro x y (hx | hx) (hy | hy) hxy
        · exact Or.inl ⟨hx, hy⟩
        · simp [hi hx hy] at hxy
        · simp [hi' hx hy] at hxy
        · exact Or.inr ⟨hx, hy⟩
      have disj : ∀ x, x ∈ l.rP → x ∈ r.rP → False := fun x hx hy ↦
        lt_irrefl _ (ht.node.2.2 x hx x hy).1
      rcases q _ _ h₁ h₃ d with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;>
      rcases q _ _ h₁ h₄ e with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
      rcases q _ _ h₂ h₄ f with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;>
      first
        | exact hl sl u1 w1 u2 v2 h
        | exact hr sr u1 w1 u2 v2 h
        | exact disj _ u1 v1
        | exact disj _ v1 u1
        | exact disj _ v2 w2
        | exact disj _ w2 v2

/-- A matching leaf of the root is inverted with all the others when the bit is one. -/
theorem universal_aux (t : T (Fin N)) (ht : Sorted g t) (h : t.HasLeaf g.sg true) :
    ∃ u ∈ t.rP, g.sg u = true ∧ ∀ z ∈ t.rP, z ≠ u → g.Inv u z := by
  induction t with
  | leaf a =>
    refine ⟨a, by simp [T.rP], h, fun z hz hne ↦ ?_⟩
    simp only [T.rP, List.mem_singleton] at hz
    exact absurd hz hne
  | node k l r hl hr =>
    obtain ⟨sl, sr, -⟩ := ht.node
    obtain ⟨rfl, h | h⟩ := h
    · obtain ⟨u, hu, hs, h⟩ := hl sl h
      refine ⟨u, by simp [T.rP, hu], hs, fun z hz hne ↦ ?_⟩
      rw [T.rP, List.mem_append] at hz
      exact hz.elim (h z · hne) (fun hz ↦ (ht.inv hu hz).2 rfl)
    · obtain ⟨u, hu, hs, h⟩ := hr sr h
      refine ⟨u, by simp [T.rP, hu], hs, fun z hz hne ↦ ?_⟩
      rw [T.rP, List.mem_append] at hz
      exact hz.elim (fun hz ↦ (ht.inv' hu hz).2 rfl) (h z · hne)

/-- The tree encodes the two orders of the normal form. -/
structure Encodes (g : Geo N) (t : T (Fin N)) : Prop where
  rP : t.rP = List.finRange N
  rQ : t.rQ = (List.finRange N).map g.ht.symm

theorem Encodes.sorted {t : T (Fin N)} (h : Encodes g t) : Sorted g t := by
  refine ⟨by rw [h.rP]; exact List.pairwise_lt_finRange N, ?_⟩
  rw [h.rQ, List.pairwise_map]
  simpa using List.pairwise_lt_finRange N

theorem finRange_split {A B : List (Fin N)} {x y : Fin N}
    (h : List.finRange N = A ++ x :: y :: B) : x.1 = A.length ∧ y.1 = A.length + 1 := by
  have hl : N = A.length + (B.length + 1 + 1) := by simpa using congrArg List.length h
  have h1 : (List.finRange N)[A.length]? = some x := by rw [h]; simp
  have h2 : (List.finRange N)[A.length + 1]? = some y := by
    rw [h, List.getElem?_append_right (by omega)]; simp
  rw [List.getElem?_eq_getElem (by simp; omega)] at h1 h2
  simp only [List.getElem_finRange, Option.some.injEq] at h1 h2
  exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩

theorem finRange_map_split {A B : List (Fin N)} {x y : Fin N}
    (h : (List.finRange N).map g.ht.symm = A ++ x :: y :: B) :
    (g.ht x).1 + 1 = (g.ht y).1 := by
  have h' := congrArg (List.map g.ht) h
  rw [List.map_map] at h'
  simp only [Equiv.self_comp_symm, List.map_id, List.map_append, List.map_cons] at h'
  have := finRange_split h'
  omega

/-- The facts used about reducible pairs follow from an admissible tree. -/
theorem treeFacts_of_admissible {t : T (Fin N)} (he : Encodes g t) (ha : t.Admissible g.sg) :
    g.TreeFacts := by
  have hs := he.sorted
  have hm : ∀ x, x ∈ t.rP := fun x ↦ by rw [he.rP]; exact List.mem_finRange x
  refine ⟨?_, fun _ _ _ _ ↦ p4free_aux t hs _ _ _ _ (hm _) (hm _) (hm _) (hm _), ?_, ?_⟩
  · rintro R ⟨x, y, hx, hy, hne⟩
    obtain ⟨x, y, -, -, hx, hy, hne, h⟩ := twin_aux R t hs ⟨x, y, hm x, hm y, hx, hy, hne⟩
    exact ⟨x, y, hx, hy, hne, fun z hz ↦ h z ⟨hm z, hz⟩⟩
  · intro hN hd
    have nd : ¬ t.Digon g.sg := by
      rintro ⟨A, x, y, B, C, D, h1, h2⟩
      rw [he.rP] at h1
      rw [he.rQ] at h2
      have h1 := finRange_split h1
      exact hd x y ⟨by omega, h2.imp (fun h ↦ ⟨finRange_map_split h.1, h.2⟩)
        (fun h ↦ ⟨finRange_map_split h.1, h.2⟩)⟩
    have hmono := (T.Sub.mono_or_digon ha).resolve_right nd
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · have := hmono.rQ_false
      rw [he.rP, he.rQ] at this
      have := List.map_eq_iff.1 this x.1
      simp only [List.getElem?_eq_getElem (l := List.finRange N) (i := x.1) (by simp),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at this
      have h3 : g.ht.symm x = x := by simpa using this.symm
      rw [Equiv.symm_apply_eq] at h3
      exact h3.symm
    · by_contra hx
      exact nd (hmono.digon ⟨x, hm x, by simpa using hx⟩ (by rw [he.rP]; simpa using hN))
  · intro hN hc
    cases t with
    | leaf a =>
      have := congrArg List.length he.rP
      simp [T.rP] at this; omega
    | node k l r =>
      cases k
      · exfalso
        obtain ⟨x, hx⟩ := T.rP_ne_nil l
        obtain ⟨y, hy⟩ := T.rP_ne_nil r
        have hdisj : ∀ x, x ∈ l.rP → x ∉ r.rP := fun x hx hy ↦
          lt_irrefl _ (hs.node.2.2 x hx x hy).1
        have hor : ∀ x, x ∈ l.rP ∨ x ∈ r.rP := fun x ↦ by simpa [T.rP] using hm x
        have := hc (fun z ↦ decide (z ∈ l.rP)) (fun u v _ _ huv ↦ ?_) x y trivial trivial
        · have hy' : y ∉ l.rP := fun h ↦ hdisj y h hy
          simp [hx, hy'] at this
        · rcases hor u with hu | hu <;> rcases hor v with hv | hv
          · simp [hu, hv]
          · simp [hs.inv hu hv] at huv
          · simp [hs.inv' hu hv] at huv
          · have h1 : u ∉ l.rP := fun h ↦ hdisj u h hu
            have h2 : v ∉ l.rP := fun h ↦ hdisj v h hv
            simp [h1, h2]
      · have h := ha.1.resolve_left (by simp)
        obtain ⟨u, -, h1, h2⟩ := universal_aux _ hs h
        exact ⟨u, h1, fun z hz ↦ h2 z (hm z) hz⟩

end Tree
end RemovableCircuits
end GraphPuzzles
