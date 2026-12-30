module

public import GraphPuzzles.NineHalves.Nineteen
public import GraphPuzzles.NineHalves.Forbidden

@[expose] public section

/-! # The finite implication for all parities and palette pairs

The order of the holes is existential in each forward test separately.
Consequently no consistency of the four choices of order is needed.
The complementary shore is used only with stationary holes. -/

namespace GraphPuzzles.NineHalves

structure Bits where
  J : Bool
  p : Bool
  r : Bool
  a : Bool
  b : Bool
  c : Bool
  d : Bool

namespace Bits

variable (x : Bits)

def eligible := (x.J = true → x.r = false) ∧ ¬(x.J = false ∧ x.p = false ∧ x.r = false)

def mate (g e : Bool) :=
  if g then if e then x.d else x.c else if e then x.b else x.a

def rear (g e : Bool) :=
  if g then if e then !x.b else x.a else if e then !x.c else x.d

def forward (g e o : Bool) : Trial := ⟨x.J,x.p,x.r,g,e,x.mate g e,o⟩
def backward (g e : Bool) : Trial := ⟨x.J,x.r,false,g,e,x.rear g e,false⟩

def feasible (s t : Six) :=
  pairTests (s.adj true) x.a x.b x.c x.d ∧
  pairTests t.reverse x.d (!x.c) x.a (!x.b) ∧
  (∀ g e, ∃ o, survive (s.adj true) (rim g e) (x.forward g e o).claimed) ∧
  (∀ g e, survive t.reverse (rim g e) (x.backward g e).fixed)

def tri : Six := ⟨false,false,false,false,false,true⟩
def sq : Six := ⟨false,true,true,false,false,false⟩

def conclusion (s t : Six) :=
  (x.J = false ∧ x.p = true ∧ x.r = false ∧ s = tri) ∨
  (x.J = true ∧ x.p = false ∧ x.r = false ∧ x.b = true ∧ x.c = false ∧ x.d = true ∧
    s = sq ∧ t.e01 = true ∧ t.e02 = false ∧ t.e03 = false)

instance : Decidable x.eligible := by unfold eligible; infer_instance

instance (s t : Six) : Decidable (x.feasible s t) := by unfold feasible; infer_instance

instance (s t : Six) : Decidable (x.conclusion s t) := by unfold conclusion; infer_instance

def certify :=
  decide (x.eligible → ∀ u ∈ Six.choices, x.feasible u.1 u.2 → x.conclusion u.1 u.2)

set_option maxHeartbeats 8000000 in
theorem check : x.certify = true := by
  obtain ⟨J,p,r,a,b,c,d⟩ := x
  revert J p r a b c d
  decide +kernel

theorem classify {s t : Six} (he : x.eligible) (hm : (s,t) ∈ Six.choices) (hf : x.feasible s t) :
    x.conclusion s t := of_decide_eq_true x.check he _ hm hf

end Bits
end GraphPuzzles.NineHalves
