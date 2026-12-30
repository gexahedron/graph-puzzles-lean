module

public import GraphPuzzles.NineHalves.Traps

@[expose] public section

/-! # Independence of the five terminals of a minimal substantial shore -/

namespace GraphPuzzles.NineHalves.Frame
open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] {F : Frame n} {X Y : Finset (Vertex n)} {I : Finset (Fin n)}
  {a b : Vertex n}

def Link (F : Frame n) (a b : Vertex n) : Prop :=
  ∃ e, F.graph.endAt e 0 = a ∧ F.graph.endAt e 1 = b ∨
    F.graph.endAt e 0 = b ∧ F.graph.endAt e 1 = a

theorem Link.symm (h : F.Link a b) : F.Link b a := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

theorem rim_link (F : Frame n) (c : Bool) (u : Fin n) : F.Link (c,u) (c,F.succ c u) :=
  ⟨.inl (c,u),.inl ⟨rfl,rfl⟩⟩

theorem spoke_link (F : Frame n) (c : Bool) (u : Fin n) : F.Link (c,u) (!c,u) := by
  cases c
  · exact ⟨.inr u,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inr u,.inr ⟨rfl,rfl⟩⟩

def Terminal (F : Frame n) (X : Finset (Vertex n)) (a : Vertex n) : Prop :=
  a ∈ X ∧ ∃ x ∉ X, F.Link a x

private theorem cut_loss (hy : Y ⊆ X) (K : Finset (Edge n))
    (hk : ∀ e ∈ K, Crosses F.graph X e ∧ Crosses F.graph Y e) :
    cutCard F.graph (X \ Y) + 2 * K.card ≤ cutCard F.graph X + cutCard F.graph Y := by
  have hh : K.card = ∑ e, if e ∈ K then 1 else 0 := by
    rw [← Finset.card_filter]; simp
  rw [hh, Finset.mul_sum]
  simp only [S2Gen.cutCard_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h := hk e
  have h0 := @hy (F.graph.endAt e 0)
  have h1 := @hy (F.graph.endAt e 1)
  simp only [Crosses, Finset.mem_sdiff] at h ⊢
  grind

private theorem cut_singleton (F : Frame n) (a : Vertex n) :
    cutCard F.graph {a} ≤ 3 := by
  rw [← S2Num.degree_graph F a,S3Ineq.degree_eq_sum,S2Gen.cutCard_eq_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  by_cases h : F.graph.endAt e 0 = a <;> by_cases k : F.graph.endAt e 1 = a <;>
    simp [Crosses,h,k]

private theorem cut_pair (hne : a ≠ b) (h : F.Link a b) : cutCard F.graph {a,b} ≤ 4 := by
  have hi : ({b} : Finset (Vertex n)) ⊆ ({a} : Finset _)ᶜ := by simp [hne]
  obtain ⟨e,he⟩ := h
  have hl := cut_loss (F:=F) hi {e} (by
    intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    rcases he with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [Crosses,ha,hb,hne,hne.symm])
  have hd : ({a} : Finset (Vertex n))ᶜ \ {b} = ({a,b} : Finset _)ᶜ := by
    ext x; simp
  have hc := fun W ↦ (S2Gen.preSubmodStatement _ _ F.graph W W).2.2.1
  rw [hd,hc,hc,Finset.card_singleton] at hl
  have h1 := cut_singleton F a
  have h2 := cut_singleton F b
  omega

/-- Deleting an adjacent pair of terminals loses two exit edges and gains at most two.
The resulting set still has more than five vertices on both sides. -/
theorem IsRegion.independent (hr : F.IsRegion X I) (ha : F.Terminal X a) (hb : F.Terminal X b)
    (hne : a ≠ b) (hab : F.Link a b) : False := by
  obtain ⟨ha,x,hx,e,he⟩ := ha
  obtain ⟨hb,y,hy,f,hf⟩ := hb
  have hef : e ≠ f := by
    intro h
    subst f
    rcases he with ⟨h0,h1⟩ | ⟨h1,h0⟩ <;> rcases hf with ⟨k0,k1⟩ | ⟨k1,k0⟩ <;>
      first | exact hne (h0.symm.trans k0) | exact hx ((k0.symm.trans h1) ▸ hb)
  have hi : ({a,b} : Finset _) ⊆ X := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hl := cut_loss (F:=F) hi {e,f} (by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · have hxa : x ≠ a := by rintro rfl; contradiction
      have hxb : x ≠ b := by rintro rfl; contradiction
      rcases he with ⟨he,h'⟩|⟨h',he⟩ <;> simp [Crosses,he,h',ha,hx,hxa,hxb]
    · obtain rfl := Finset.mem_singleton.mp hg
      have hya : y ≠ a := by rintro rfl; contradiction
      have hyb : y ≠ b := by rintro rfl; contradiction
      rcases hf with ⟨hf,h'⟩|⟨h',hf⟩ <;> simp [Crosses,hf,h',hb,hy,hya,hyb])
  rw [Finset.card_pair hef,hr.substantial.2.1] at hl
  have hp := cut_pair hne hab
  obtain ⟨-,-,h9,h9'⟩ := S6Reg.locSubstantialStatement S4Shp.acSevenStatement n F
    hr.counter X hr.substantial
  let Z := X \ {a,b}
  have hc : cutCard F.graph Z ≤ 5 := by dsimp [Z]; omega
  have hz : Z.card = X.card - 2 := by rw [show Z = _ from rfl,Finset.card_sdiff_of_subset hi,
    Finset.card_pair hne]
  have hz' : 9 ≤ Zᶜ.card := h9'.trans (Finset.card_le_card (by
    intro v hv; simp only [Z,Finset.mem_compl,Finset.mem_sdiff] at *; tauto))
  have hyc : IsCyclicCut F.graph Z := by
    have aux : ∀ W, cutCard F.graph W ≤ 5 → 5 < W.card → HasCycle F.graph W := by
      intro W hW hw
      by_contra hno
      have := S2Gen.preForestStatement _ _ F.graph (S2Num.degree_graph F) W hno
      omega
    exact ⟨aux Z hc (by omega), aux _ ((S2Gen.preSubmodStatement _ _ F.graph Z Z).2.2.1.le.trans hc)
      (by omega)⟩
  have hs : F.IsSubstantial Z := ⟨hyc,le_antisymm hc (hr.counter.cyc Z hyc),by omega,by omega⟩
  rcases hr.cases with ⟨-,hmin⟩|⟨hno,-⟩
  · have := hmin Z hs
    omega
  · exact hno Z hs

end GraphPuzzles.NineHalves.Frame
