module

public import GraphPuzzles.NineHalves.Pins

@[expose] public section

/-! # Tait colourings of cubic graphs with five free ends

A colour class is a choice of one slot at each vertex, closed under
following an edge. A colouring consists of three disjoint such classes.
The stubs are precisely the fixed points of the edge reversal on darts. -/

namespace GraphPuzzles.NineHalves

structure Patch (V : Type*) where
  edge : Pairing (V × Slot)
  stub : Stub → V × Slot
  inj : Function.Injective stub
  boundary : ∀ d, edge d = d ↔ ∃ i, stub i = d

namespace Patch

variable {V : Type*} (G : Patch V)

abbrev atV (i : Stub) := (G.stub i).1
abbrev atS (i : Stub) := (G.stub i).2

def Valid (w : V → Cell) := ∀ d : V × Slot, G.edge d ≠ d →
  (w d.1).emit d.2 = opp ((w (G.edge d).1).emit (G.edge d).2)

def out (w : V → Cell) (i : Stub) := (w (G.atV i)).emit (G.atS i)

def Full (a : Pattern) := ∃ w, G.Valid w ∧ (∀ v, (w v).wt = 1) ∧ G.out w = a

structure Face (G : Patch V) where
  port : V → Slot
  closed : ∀ v, port (G.edge (v,port v)).1 = (G.edge (v,port v)).2

variable {G}

namespace Face

instance : CoeFun G.Face (fun _ ↦ V → Slot) := ⟨port⟩

variable (A : G.Face)

def Takes (i : Stub) := A (G.atV i) = G.atS i

instance (i : Stub) : Decidable (A.Takes i) := by unfold Takes; infer_instance

def Only (i : Stub) := ∀ j, A.Takes j ↔ j = i

theorem along (d : V × Slot) : A (G.edge d).1 = (G.edge d).2 ↔ A d.1 = d.2 := by
  have move (d : V × Slot) (h : A d.1 = d.2) : A (G.edge d).1 = (G.edge d).2 := by
    obtain ⟨v,i⟩ := d
    change A v = i at h
    subst i
    exact A.closed v
  exact ⟨fun h ↦ by simpa using move _ h,move _⟩

def mate : Pairing V where
  run v := (G.edge (v,A v)).1
  inv := by
    intro v
    dsimp
    rw [A.closed v,Prod.mk.eta,Pairing.back]

theorem edge (v : V) : G.edge (v,A v) = (A.mate v, A (A.mate v)) :=
  Prod.ext rfl (A.closed v).symm

theorem fixed {v : V} : A.mate v = v ↔ ∃ i, A.Takes i ∧ G.atV i = v := by
  constructor
  · intro he
    have hc : G.edge (v,A v) = (v,A v) := by rw [A.edge,he]
    obtain ⟨i,hi⟩ := (G.boundary _).mp hc
    exact ⟨i,by simp [Takes,atV,atS,hi],congrArg Prod.fst hi⟩
  · rintro ⟨i,hi,rfl⟩
    change (G.edge (G.atV i,A (G.atV i))).1 = _
    rw [show A (G.atV i) = G.atS i from hi]
    exact congrArg Prod.fst ((G.boundary _).mpr ⟨i,rfl⟩)

theorem at_fixed {i : Stub} (h : A.Takes i) : A.mate (G.atV i) = G.atV i :=
  A.fixed.mpr ⟨_,h,rfl⟩

variable {A} {i j : Stub}

theorem unique (hi : A.Takes i) (hj : A.Takes j) (he : G.atV i = G.atV j) : i = j := by
  apply G.inj
  exact Prod.ext he ((Eq.symm hi).trans ((congrArg A.port he).trans hj))

theorem Only.takes (h : A.Only i) : A.Takes i := (h i).mpr rfl

theorem Only.ends [Fintype V] [DecidableEq V] (h : A.Only i) :
    A.mate.ends Finset.univ = {G.atV i} := by
  refine Pairing.ends_singleton_iff.mpr ⟨Finset.mem_univ _,A.at_fixed h.takes,?_⟩
  intro v _ hv
  obtain ⟨j,hj,rfl⟩ := A.fixed.mp hv
  rw [(h j).mp hj]

theorem Only.root [Fintype V] [DecidableEq V] (h : A.Only i) (B : G.Face) :
    B.mate.Root A.mate Finset.univ (G.atV i) :=
  ⟨fun _ _ ↦ Finset.mem_univ _,fun _ _ ↦ Finset.mem_univ _,h.ends⟩

end Face

structure Three (A B C : G.Face) : Prop where
  ab : ∀ v, A v ≠ B v
  ac : ∀ v, A v ≠ C v
  bc : ∀ v, B v ≠ C v

def Palette (G : Patch V) (i j : Stub) :=
  ∃ A B C : G.Face, Three A B C ∧ A.Only i ∧ B.Only j

variable {A B C : G.Face} {i j : Stub}

theorem Three.swap (h : Three A B C) : Three B A C := ⟨fun v ↦ (h.ab v).symm,h.bc,h.ac⟩

theorem Three.cycle (h : Three A B C) : Three B C A :=
  ⟨h.bc,fun v ↦ (h.ab v).symm,fun v ↦ (h.ac v).symm⟩

theorem Three.last (h : Three A B C) : Three A C B := h.swap.cycle

theorem Three.disj (h : Three A B C) (ha : A.Takes i) (hb : B.Takes i) : False :=
  h.ab _ (Eq.trans ha (Eq.symm hb))

theorem Three.takes (h : Three A B C) (i : Stub) :
    A.Takes i ∨ B.Takes i ∨ C.Takes i := by
  symm
  have ht := Slot.other (h.ab (G.atV i)) (h.ac _) (h.bc _) (G.atS i)
  unfold Face.Takes
  tauto

theorem Three.remaining (h : Three A B C) (ha : A.Only i) (hb : B.Only j) (k : Stub) :
    C.Takes k ↔ k ≠ i ∧ k ≠ j := by
  constructor
  · intro hc
    exact ⟨fun h' ↦ h.last.disj ((ha _).mpr h') hc,
      fun h' ↦ h.cycle.disj ((hb _).mpr h') hc⟩
  · rintro ⟨hi,hj⟩
    simpa [ha k,hb k,hi,hj] using h.takes k

theorem Palette.symm (h : G.Palette i j) : G.Palette j i := by
  obtain ⟨A,B,C,he,ha,hb⟩ := h
  exact ⟨B,A,C,he.swap,hb,ha⟩

theorem Palette.ne (h : G.Palette i j) : i ≠ j := by
  obtain ⟨A,B,C,he,ha,hb⟩ := h
  rintro rfl
  exact he.disj ha.takes hb.takes

end Patch
end GraphPuzzles.NineHalves
