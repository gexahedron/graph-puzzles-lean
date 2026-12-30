module

public import GraphPuzzles.NineHalves.Patch

@[expose] public section

/-! # Alternating signs and a decomposition into colours

After marking one edge end at every vertex, interchange the two
unmarked slots there. Together with edge reversal these interchanges
form two partial matchings of darts. Alternating bits on them, added
to the vertex bits, give constant colours across unmarked edges. -/

namespace GraphPuzzles.NineHalves.Patch

variable {V : Type*} {G : Patch V} {A B C : G.Face} {z : V → Bool}

def word (A : G.Face) (z : V → Bool) : Pattern := fun t ↦
  if A.Takes t then none else some (z (G.atV t))

theorem Three.sign (h : Three A B C) (hb : B.mate.Changes z) (hc : C.mate.Changes z) :
    G.Full (word A z) := by
  let w (v : V) := Cell.make (z v) (A v)
  have he (d : V × Slot) : (w d.1).emit d.2 =
      if A d.1 = d.2 then none else some (z d.1) :=
    Cell.emit_make _ _ _
  refine ⟨w,?_,fun _ ↦ Cell.make_wt _ _,funext fun i ↦ he (G.stub i)⟩
  intro d hd
  rw [he,he]
  simp only [A.along d]
  by_cases ha : A d.1 = d.2
  · simp [ha,opp]
  have aux (D : G.Face) (hh : D.mate.Changes z) (he : d.2 = D d.1) :
      z (G.edge d).1 = !z d.1 := by
    obtain ⟨v,i⟩ := d
    change i = D v at he
    subst i
    exact hh v (fun hv ↦ hd (by rw [D.edge,hv]))
  have hz : z (G.edge d).1 = !z d.1 := by
    rcases Slot.other (h.ab d.1) (h.ac _) (h.bc _) d.2 with h'|h'|h'
    · exact (ha h'.symm).elim
    · exact aux B hb h'
    · exact aux C hc h'
  simp [ha,opp,hz]

private def pivot (A : G.Face) : Pairing (V × Slot) where
  run d := (d.1,(A d.1).swap d.2)
  inv := by rintro ⟨v,i⟩; simp

private def pick (A : G.Face) (f : V × Slot → Bool) (b : Bool) (v : V) : Slot :=
  if f (v,(A v).next) = b then (A v).next else (A v).next.next

private theorem pick_eq {f : V × Slot → Bool}
    (ho : ∀ v, f (v,(A v).next.next) = !f (v,(A v).next)) (b : Bool) (v : V) (i : Slot) :
    pick A f b v = i ↔ A v ≠ i ∧ f (v,i) = b := by
  rcases Slot.cases_next (A v) i with rfl|rfl|rfl
  · unfold pick; split <;> simp
  · have hn := (A v).next_ne.symm
    unfold pick; split <;> simp_all
  · have hn := (A v).next2_ne.symm
    have hne := (A v).next.next_ne.symm
    rw [ho v]
    unfold pick
    cases h : f (v,(A v).next) <;> cases b <;> simp [hn,hne]

private theorem split_colours [Finite V] (A : G.Face) (z : V → Bool)
    (hz : ∀ d : V × Slot, A d.1 ≠ d.2 → G.edge d ≠ d → z (G.edge d).1 = !z d.1) :
    ∃ B C, Three A B C := by
  obtain ⟨g,hg,hp⟩ := G.edge.signs (pivot A)
  let f (d : V × Slot) := g d ^^ z d.1
  have ho (v : V) : f (v,(A v).next.next) = !f (v,(A v).next) := by
    have h := hp (v,(A v).next) (by simp [pivot])
    simp only [pivot,Slot.swap_next] at h
    simp [f,h]
  have same (d : V × Slot) (h : A d.1 ≠ d.2) : f (G.edge d) = f d := by
    by_cases he : G.edge d = d
    · rw [he]
    simp [f,hg d he,hz d h he]
  have closed (b : Bool) (v : V) :
      pick A f b (G.edge (v,pick A f b v)).1 = (G.edge (v,pick A f b v)).2 := by
    have hv := (pick_eq ho b v _).mp rfl
    apply (pick_eq ho _ _ _).mpr
    exact ⟨fun h ↦ hv.1 ((A.along _).mp h),(same _ hv.1).trans hv.2⟩
  let D (b : Bool) : G.Face := ⟨pick A f b,closed b⟩
  have pickD (b : Bool) (v : V) : A v ≠ D b v ∧ f (v,D b v) = b :=
    (pick_eq ho b v _).mp rfl
  refine ⟨D false,D true,fun v ↦ (pickD false v).1,fun v ↦ (pickD true v).1,?_⟩
  intro v he
  have h := (pickD false v).2
  rw [he,(pickD true v).2] at h
  contradiction

theorem Full.colours [Finite V] {a : Pattern} (h : G.Full a) :
    ∃ (A B C : G.Face) (z : V → Bool), Three A B C ∧ a = word A z ∧
      B.mate.Changes z ∧ C.mate.Changes z := by
  obtain ⟨w,hw,hwt,rfl⟩ := h
  let m (v : V) := (w v).place
  let z (v : V) := (w v).z
  have key (d : V × Slot) (he : G.edge d ≠ d) :
      decide (m d.1 = d.2) = decide (m (G.edge d).1 = (G.edge d).2) ∧
      (decide (m d.1 = d.2) = false → z d.1 ≠ z (G.edge d).1) := by
    have k := pin_opp.mp (hw d he)
    rw [Cell.bit_place (hwt _),Cell.bit_place (hwt _)] at k
    exact k
  have cls (v) : m (G.edge (v,m v)).1 = (G.edge (v,m v)).2 := by
    by_cases he : G.edge (v,m v) = (v,m v)
    · rw [he]
    · simpa using (key (v,m v) he).1
  let A : G.Face := ⟨m,cls⟩
  have hz (d : V × Slot) (h : A d.1 ≠ d.2) (he : G.edge d ≠ d) : z (G.edge d).1 = !z d.1 := by
    have hn := (key _ he).2 (decide_eq_false h)
    cases h1 : z d.1 <;> cases h2 : z (G.edge d).1 <;> simp_all only [Bool.not_true,
      Bool.not_false,ne_eq,not_true_eq_false]
  obtain ⟨B,C,h3⟩ := split_colours A z hz
  have changes (D : G.Face) (hD : ∀ v, A v ≠ D v) : D.mate.Changes z := by
    intro v hv
    exact hz (v,D v) (hD v) (fun he ↦ hv (congrArg Prod.fst he))
  refine ⟨A,B,C,z,h3,?_,changes _ h3.ab,changes _ h3.ac⟩
  funext t
  exact Cell.emit_place (hwt (G.atV t)) (G.atS t)

end GraphPuzzles.NineHalves.Patch
