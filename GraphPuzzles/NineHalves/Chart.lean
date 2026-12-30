module

public import GraphPuzzles.NineHalves.Boundary
public import GraphPuzzles.NineHalves.S6InaMain
public import GraphPuzzles.NineHalves.S2RunBasic

@[expose] public section

/-! # Choosing the two origins and the directions of the rims

The short-interval rim propagates one consistent step rule in the atom.
Choose the odd row first. If the split label is on the even row, the
two remaining simultaneous directions give opposite parities for the
other copy, measured from the first vertex of row zero. -/

namespace GraphPuzzles.NineHalves

open Frame

structure Chart (n : ℕ) [NeZero n] where
  F : Frame n
  X : Finset (Vertex n)
  J : Bool
  t : Fin n
  start : Bool → Fin n
  region : F.IsRegion X (fullLabels X)
  path : IsLongPath X J t
  odd : (onRim false X).card % 2 = 1
  steps : F.OddSteps false (fullLabels X)
  bounds : ∀ c, 0 < (onRim c X).card ∧ (onRim c X).card < n
  interval : ∀ c u, (c,u) ∈ X ↔ F.dist c (start c) u < (onRim c X).card
  chosen : J = true → F.dist false (start false) t % 2 = 0

namespace Chart

variable {n : ℕ} [NeZero n] {F : Frame n} {X : Finset (Vertex n)} {J : Bool} {t : Fin n}

private theorem origin (hr : F.IsRegion X (fullLabels X)) (c : Bool) :
    0 < (onRim c X).card ∧ (onRim c X).card < n ∧
      ∃ a, ∀ v, (c,v) ∈ X ↔ F.dist c a v < (onRim c X).card := by
  have hs := hr.substantial
  have hi := ((S2Five.preFivecutStatement n F hr.counter.cyc hr.counter.seven X
    hs.1 hs.2.1).2.2.1 c).1
  obtain ⟨a,m,h0,hm,he⟩ := (S2Run.isInterval_iff_arc F c).mp hi
  rw [show (onRim c X).card = m by rw [he,S2Run.card_arc F c a hm.le]]
  refine ⟨h0,hm,a,fun v ↦ ?_⟩
  rw [← S2Cut.mem_onRim,he,S2Run.mem_arc F c hm.le]

private theorem backwards (F : Frame n) (c : Bool) (a : Fin n) (m : ℕ) (hm : 0 < m)
    (hn : m < n) (v : Fin n) :
    let b := F.fwd c a (m-1)
    let i := F.dist c a v
    F.dist c v b = if i < m then m-1-i else n+(m-1)-i := by
  have h := S2Dist.dist_add_cases F c a v (F.fwd c a (m-1))
  have h1 := S2Dist.dist_lt F c a v
  have h2 := S2Dist.dist_lt F c v (F.fwd c a (m-1))
  rw [S2Dist.dist_fwd F c a (by omega)] at h
  dsimp
  split <;> omega

private theorem normalize (hr : F.IsRegion X (fullLabels X)) (hp : IsLongPath X J t)
    (ho : (onRim false X).card % 2 = 1) (hs : F.OddSteps false (fullLabels X)) :
    Nonempty (Chart n) := by
  have hb (c) := (origin hr c)
  have bound (c) := And.intro (hb c).1 (hb c).2.1
  choose a ha using fun c ↦ (hb c).2.2
  by_cases h : J = true → F.dist false (a false) t % 2 = 0
  · exact ⟨⟨F,X,J,t,a,hr,hp,ho,hs,bound,ha,h⟩⟩
  push Not at h
  let G := (F.reverse false).reverse true
  let b (c) := F.fwd c (a c) ((onRim c X).card-1)
  have hd (c) (v) : G.dist c (b c) v =
      if F.dist c (a c) v < (onRim c X).card then
        (onRim c X).card-1-F.dist c (a c) v
      else n+((onRim c X).card-1)-F.dist c (a c) v := by
    have hu : G.dist c (b c) v = F.dist c v (b c) := by
      unfold G
      cases c
      · rw [S2Sym.reverse_dist_of_ne _ (by decide : false ≠ true),S2Sym.reverse_dist]
      · rw [S2Sym.reverse_dist,S2Sym.reverse_dist_of_ne _ (by decide : true ≠ false)]
    rw [hu]
    exact backwards F c (a c) _ (bound c).1 (bound c).2 v
  have hr' : G.IsRegion X (fullLabels X) := by
    unfold G
    rwa [S6Reg.isRegion_reverse,S6Reg.isRegion_reverse]
  have hn := hr.counter.odd
  have h7 := hr.counter.seven
  have hs' : G.OddSteps false (fullLabels X) := by
    unfold G
    rw [S6Ina.oddSteps_reverse _ hn (by omega), S6Ina.oddSteps_reverse _ hn (by omega)]
    exact hs
  refine ⟨⟨G,X,J,t,b,hr',hp,ho,hs',bound,?_,?_⟩⟩
  · intro c v
    rw [ha,hd]
    have := S2Dist.dist_lt F c (a c) v
    split <;> omega
  · intro hj
    have hout : (false,t) ∉ X := by
      have hh := hp.2
      rw [hj] at hh
      exact fun he ↦ (hp.1 _).mpr rfl (iff_of_true he hh)
    rw [ha] at hout
    rw [hd,ite_eq_right hout]
    rw [Nat.odd_iff] at hn
    have := S2Dist.dist_lt F false (a false) t
    omega

private theorem orient (hr : F.IsRegion X (fullLabels X))
    (ho : (onRim false X).card % 2 = 1) : Nonempty (Chart n) := by
  obtain ⟨-,c,u,hp,-⟩ := S6Reg.IsSubstantial.shape hr.substantial hr.counter.cyc hr.counter.seven
  have hLabel := S6Spl.locLabelStatement (S6Reg.locSubstantialStatement S4Shp.acSevenStatement)
  rcases (S6Ina.locInactiveStatement hLabel n F X _ hr).2.2.2 false false with hs|hs
  · exact normalize hr hp ho hs
  · exact normalize ((S6Reg.isRegion_reverse _ _ _ _).mpr hr) hp ho hs

theorem exists_chart (h : F.IsCounter) : Nonempty (Chart n) := by
  obtain ⟨X,I,hr⟩ := S6Reg.locExistsStatement n F h
  obtain rfl := hr.full
  by_cases ho : (onRim false X).card % 2 = 1
  · exact orient hr ho
  have hd : (onRim true X).card % 2 = 1 := by
    obtain ⟨-,c,u,_,hu,hc,hd,-⟩ := S6Reg.IsSubstantial.shape hr.substantial h.cyc h.seven
    cases c <;> simp only [Bool.not_false,Bool.not_true] at hd <;>
      simp only [hc,hd,Finset.card_insert_of_notMem hu] at ho ⊢ <;> omega
  have hr' := (S6Reg.isRegion_swap F X (fullLabels X)).mpr hr
  rw [← S6Reg.fullLabels_map_swapV X] at hr'
  exact orient hr' (by rwa [S6Reg.onRim_map_swapV])

end Chart
end GraphPuzzles.NineHalves
