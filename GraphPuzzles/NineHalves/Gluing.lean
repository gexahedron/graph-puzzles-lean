module

public import GraphPuzzles.NineHalves.TrapEdges

@[expose] public section

/-! # The common exclusion rule for all the local constructions -/

namespace GraphPuzzles.NineHalves.Chart
open Frame

variable {n : ℕ} [NeZero n] (D : Chart n)

theorem hole_count (x y : Board (Fin n)) :
    (Frame.holes (D.join x y)).card = (D.A.holes x).card + (D.B.holes y).card := by
  have he : Frame.holes (D.join x y) =
      D.A.holes x ∪ (D.B.holes y).map (swapV n).toEmbedding := by
    ext ⟨c,u⟩
    rw [Frame.holes,Finset.mem_filter,Finset.mem_union,S2Sym.mem_map_swapV,
      Shore.mem_holes,Shore.mem_holes,D.mem_A,D.mem_B,Bool.not_not,Finset.mem_compl]
    by_cases h : (c,u) ∈ D.X
    · simp [D.join_in x y h,h]
    · simp [D.join_out x y (Finset.mem_compl.mpr h),outer_wt,h]
  have hd : Disjoint (D.A.holes x) ((D.B.holes y).map (swapV n).toEmbedding) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨c,u⟩ hx hy
    rw [S2Sym.mem_map_swapV,Shore.mem_holes,D.mem_B,Bool.not_not,Finset.mem_compl] at hy
    exact hy.1 (D.mem_A.mp (Shore.mem_holes.mp hx).1)
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_map]

theorem clash : Clash D.A D.B := by
  intro k m a h1 h2 hn
  obtain ⟨x,hx,hk,rfl⟩ := h1
  obtain ⟨y,hy,hm,ho,hs⟩ := h2.neg
  have hv := (align ho).valid hx hy
  have hc := D.hole_count x y
  rw [hk,hm] at hc
  rcases hn with h | h
  · have hn := D.region.counter.seven
    exact D.region.counter.none (hv.perfect (by omega) (Finset.card_eq_zero.mp (hc.trans h)))
  · obtain ⟨U,hu⟩ := D.region.trap hv (hc.trans h)
    exact no_trap hu hv hs

end GraphPuzzles.NineHalves.Chart
