module

public import GraphPuzzles.NineHalves.ReplacementTables
public import GraphPuzzles.NineHalves.SquareSlides
public import GraphPuzzles.NineHalves.Immediate

@[expose] public section

/-! # Eliminating the last two palette configurations -/

namespace GraphPuzzles.NineHalves

open Replacement

variable {α : Type*} [DecidableEq α] [Fintype α] {X Y : Shore α} {i j k : Stub}

namespace Triangle

variable (s : Triangle X Y)

include s in
theorem pair (h : triangle i j) : Y.Lift 0 (two i j) :=
  ((s.pal i j).mpr h).two.offers

include s in
theorem missing (h : triangle i j) (hn : i ≠ k) (hm : ¬triangle i k) : Y.Lift 0 (four i k) :=
  (((s.pal i j).mpr h).four hn (mt (s.pal i k).mp hm)).offers

include s in
theorem table (h : Clash X Y) : ∀ v ∈ oddTable, Y.Lift v.1 v.2 := by
  intro v hv
  simp only [oddTable,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s.pair (by decide)
  · exact s.pair (by decide)
  · exact s.pair (by decide)
  · exact s.missing (j := 3) (by decide) (by decide) (by decide)
  · exact s.missing (j := 3) (by decide) (by decide) (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.lift234 h
  · exact s.all true true
  · exact s.all true false

include s in
theorem impossible (h : Clash X Y) (hf : 1 < X.tau ∧ X.tau + 2 < (X.row X.J).n) :
    False := by
  have hb := s.big hf
  obtain ⟨w,hw,h2,-⟩ := s.rings.obtain_two (by omega) (by omega)
  apply s.closure.blocks hw h2 (k := cost (w true X.t)) (by simp) h
  rw [s.boundary hw]
  exact lift (s.table h) (odd _ (hw.wt true _ (Finset.mem_insert_self _ _)))

end Triangle

namespace Square

variable (s : Square X Y)

include s in
theorem pair (h : square i j) : Y.Lift 0 (two i j) :=
  ((s.pal i j).mpr h).two.offers

include s in
theorem missing (h : square i j) (hn : i ≠ k) (hm : ¬square i k) : Y.Lift 0 (four i k) :=
  (((s.pal i j).mpr h).four hn (mt (s.pal i k).mp hm)).offers

include s in
theorem table (h : Clash X Y) (hx : Spare X) (hy : Spare Y) :
    ∀ v ∈ evenTable, Y.Lift v.1 v.2 := by
  intro v hv
  simp only [evenTable,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s.pair (by decide)
  · exact s.pair (by decide)
  · exact s.pair (by decide)
  · exact s.pair (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.missing (j := 4) (by decide) (by decide) (by decide)
  · exact s.missing (j := 4) (by decide) (by decide) (by decide)
  · exact s.missing (j := 4) (by decide) (by decide) (by decide)
  · exact s.missing (j := 4) (by decide) (by decide) (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.missing (j := 2) (by decide) (by decide) (by decide)
  · exact s.lift_zero h hx hy (by decide)
  · exact s.lift_zero h hx hy (by decide)
  · exact s.minority (by decide)
  · exact s.minority (by decide)
  · exact s.lift_one h hy (by decide)
  · exact s.lift_one h hy (by decide)
  · exact s.nil_two
  · exact s.lift234 h
  · exact s.all true
  · exact s.all false
  · exact s.last_all h

include s in
theorem impossible (h : Clash X Y) (hx' : Spare X) (hy : Spare Y) : False := by
  obtain ⟨x,hx⟩ := hx'
  have hb := X.large
  obtain ⟨w,hw,h2,ho⟩ := (s.rings hx).obtain_two (by omega) (by omega)
  have ht : X.t ∈ (s.rings hx).set := by simp [rings]
  have hm : x ∈ (s.rings hx).set := Finset.mem_insert_self _ _
  have hn := (s.unused hx).2.symm
  have he : ∑ v ∈ extra X x, cost (w v.1 v.2) =
      cost (w false X.t) + cost (w false x) + cost (w true x) := by
    simp [extra,Finset.sum_insert,hn,add_assoc]
  apply (s.closure hx).blocks hw h2 he h
  obtain ⟨hb1,hb2,hb3⟩ := s.boundary hx hw
  rw [hb1]
  apply lift (s.table h ⟨_,hx⟩ hy)
  refine Replacement.even (hw.wt _ _ ht) (hw.wt _ _ hm) (hw.wt _ _ hm) hb2 hb3 ?_
  intro hu hw'
  exact ho _ _ _ _ ((s.rings hx).mem_holes.mpr ⟨ht,hu⟩)
    ((s.rings hx).mem_holes.mpr ⟨hm,hw'⟩) (by simp)

end Square
end GraphPuzzles.NineHalves
