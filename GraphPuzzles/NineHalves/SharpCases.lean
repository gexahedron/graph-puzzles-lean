module

public import GraphPuzzles.NineHalves.SharpRows

@[expose] public section

/-! # The 78 × 78 pairs of rim sign words

Each group contains six choices for the first rim. Every check
covers all 78 choices on the other rim. -/

namespace GraphPuzzles.NineHalves.Sharp

set_option maxHeartbeats 1800000

theorem part0 : exclude [73,75,77,83,85,89] := by decide +kernel
theorem part1 : exclude [91,101,105,107,109,146] := by decide +kernel
theorem part2 : exclude [147,149,150,153,154,155] := by decide +kernel
theorem part3 : exclude [165,166,169,170,171,173] := by decide +kernel
theorem part4 : exclude [178,179,181,182,201,202] := by decide +kernel
theorem part5 : exclude [203,205,210,211,213,214] := by decide +kernel
theorem part6 : exclude [217,218,219,292,293,294] := by decide +kernel
theorem part7 : exclude [297,298,300,301,306,308] := by decide +kernel
theorem part8 : exclude [309,310,329,330,332,333] := by decide +kernel
theorem part9 : exclude [338,340,341,342,345,346] := by decide +kernel
theorem part10 : exclude [356,357,358,361,362,364] := by decide +kernel
theorem part11 : exclude [365,402,404,406,410,420] := by decide +kernel
theorem part12 : exclude [422,426,428,434,436,438] := by decide +kernel

theorem checked (l : List ℕ) (hl : l ∈ groups) : exclude l := by
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12

theorem incompatible (t : V → Bool) (hq : ∀ b, quiet (fun i ↦ t (b,i))) (ha : across t) :
    ¬respects t := by
  obtain ⟨m,hm,hu⟩ := mem (hq false)
  obtain ⟨n,hn,hv⟩ := mem (hq true)
  have he : combine (read m) (read n) = t := by
    funext ⟨b,i⟩; rw [hu,hv]; cases b <;> rfl
  obtain ⟨l,hl,hml⟩ := List.mem_flatten.mp hm
  have hh := checked l hl m hml n hn
  rw [he] at hh
  exact hh ha

end GraphPuzzles.NineHalves.Sharp
