module

public import GraphPuzzles.NineHalves.BasePairs
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # The two palettes have six free bits apiece

The last row and column of either adjacency matrix are forced by
the base pairs and disjointness. A used stub has at least two neighbours.
-/

namespace GraphPuzzles.NineHalves

abbrev Adj := Stub → Stub → Bool

structure Six where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool
  deriving DecidableEq, Repr

namespace Six

def adj (s : Six) (p : Bool) : Adj :=
  ![![false,s.e01,s.e02,s.e03,!p],![s.e01,false,s.e12,s.e13,!p],
    ![s.e02,s.e12,false,s.e23,p],![s.e03,s.e13,s.e23,false,p],![!p,!p,p,p,false]]

def disjoint (s t : Six) : Bool :=
  !(s.e01 && t.e01 || s.e02 && t.e02 || s.e03 && t.e03 || s.e12 && t.e12 ||
    s.e13 && t.e13 || s.e23 && t.e23)

def regular (s : Six) (p : Bool) : Prop :=
  ∀ i j, s.adj p i j = true → ∃ k, k ≠ j ∧ s.adj p i k = true

instance (s : Six) (p : Bool) : Decidable (s.regular p) := by unfold regular; infer_instance

variable {α : Type*} [DecidableEq α] (X Y : Shore α)

open scoped Classical in
noncomputable def code (r : Stub → Stub → Prop) : Six :=
  ⟨decide (r 0 1),decide (r 0 2),decide (r 0 3),decide (r 1 2),decide (r 1 3),decide (r 2 3)⟩

theorem code_adj {r : Stub → Stub → Prop} {p : Bool} (hd : ∀ i j, r i j → i ≠ j)
    (hs : ∀ i j, r i j → r j i) (h0 : r 0 4 ↔ p = false) (h1 : r 1 4 ↔ p = false)
    (h2 : r 2 4 ↔ p = true) (h3 : r 3 4 ↔ p = true) (i j : Stub) :
    (code r).adj p i j = true ↔ r i j := by
  have hn (i) : ¬r i i := fun h ↦ hd i i h rfl
  have he (i j) : r i j ↔ r j i := ⟨hs i j,hs j i⟩
  fin_cases i <;> fin_cases j <;>
    simp [code,adj,hn,h0,h1,h2,h3] <;> first | exact he _ _ | rw [he]; symm; assumption

noncomputable def P := code Y.P
noncomputable def Q := code X.Pair

variable {X Y} [Fintype α] (h : Clash X Y)

include h

theorem readP (i j : Stub) : (P Y).adj true i j = true ↔ Y.P i j :=
  code_adj (fun _ _ ↦ Shore.P.ne) (fun _ _ ↦ Shore.P.symm)
    (by simp [show ¬ Y.P 0 4 from h.separate X.base04])
    (by simp [show ¬ Y.P 1 4 from h.separate X.base14])
    (by simp [Y.base24]) (by simp [Y.base34]) i j

theorem readQ (i j : Stub) : (Q X).adj false i j = true ↔ X.Pair i j :=
  code_adj (fun _ _ ↦ Shore.Pair.ne) (fun _ _ ↦ Shore.Pair.symm)
    (by simp [X.base04]) (by simp [X.base14])
    (by simp [show ¬ X.Pair 2 4 from fun hx ↦ h.separate hx Y.base24])
    (by simp [show ¬ X.Pair 3 4 from fun hx ↦ h.separate hx Y.base34]) i j

theorem validP : (P Y).regular true := by
  intro i j he
  obtain ⟨k,-,hk,hm,-⟩ := ((readP h i j).mp he).choose
  exact ⟨k,hk,(readP h i k).mpr hm⟩

theorem validQ : (Q X).regular false := by
  intro i j he
  obtain ⟨k,-,hk,hm,-⟩ := ((readQ h i j).mp he).choose
  exact ⟨k,hk,(readQ h i k).mpr hm⟩

theorem separate : (P Y).disjoint (Q X) = true := by
  have he (i j : Stub) : Y.P i j → ¬X.Pair i j := fun y x ↦ h.separate x y
  simp [P,Q,disjoint,code]
  grind

end Six
end GraphPuzzles.NineHalves
