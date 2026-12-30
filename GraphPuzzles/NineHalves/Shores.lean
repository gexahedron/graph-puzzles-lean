module

public import GraphPuzzles.NineHalves.Strips

@[expose] public section

/-! # The two shores and their four rim attachments -/

namespace GraphPuzzles.NineHalves.Chart
open Frame

variable {n : ℕ} [NeZero n] (D : Chart n)

include D in
theorem odd_n : n % 2 = 1 := Nat.odd_iff.mp D.region.counter.odd

theorem path' : IsLongPath D.Xᶜ (!D.J) D.t := (S6Reg.fullLabels_compl D.path).1

omit [NeZero n] in
theorem labels_of {X : Finset (Vertex n)} {c : Bool} {t : Fin n}
    (h : IsLongPath X c t) (b : Bool) (v : Fin n) :
    v ∈ onRim b X ↔ v ∈ fullLabels X ∨ b = c ∧ v = t := by
  obtain ⟨-,he,hf⟩ := S2Five.onRim_of_isLongPath h
  by_cases hb : b = c
  · simp [hb,he,or_comm]
  have h' : b = !c := by cases b <;> cases c <;> first | rfl | contradiction
  simp [h',hf]

theorem parity (c : Bool) : D.len c % 2 = (!c).toNat := by
  cases c
  · exact D.odd
  obtain ⟨h0,h1,h2⟩ := S2Five.onRim_of_isLongPath D.path
  have hh := D.odd
  change (onRim true D.X).card % 2 = 0
  cases h : D.J <;> rw [h] at h1 h2 <;>
    simp only [Bool.not_false,Bool.not_true] at h2 <;>
    simp only [h1,h2,Finset.card_insert_of_notMem h0] at hh ⊢ <;>
    omega

theorem shape {X : Finset (Vertex n)} {c : Bool} {t : Fin n}
    (hs : D.F.IsSubstantial X) (h : IsLongPath X c t) :
    4 ≤ (fullLabels X).card ∧ (c,D.F.succ c t) ∈ X ∧ (c,D.F.pred c t) ∈ X := by
  obtain ⟨hcard,b,u,hb,-,-,-,-,-,hf,ht,-⟩ :=
    S6Reg.IsSubstantial.shape hs D.region.counter.cyc D.region.counter.seven
  obtain ⟨rfl,rfl⟩ := S6Reg.isLongPath_unique h hb
  have hn := S6Reg.IsSubstantial.nine_le S4Shp.acSevenStatement D.region.counter hs
  exact ⟨by omega,S2Cut.mem_onRim.mp ((labels_of h c _).mpr (.inl hf)),
    S2Cut.mem_onRim.mp ((labels_of h c _).mpr (.inl ht))⟩

theorem front_interior :
    0 < D.idx D.J D.t ∧ D.idx D.J D.t + 1 < D.len D.J := by
  obtain ⟨-,hs,hp⟩ := D.shape D.region.substantial D.path
  exact D.in_rows D.path.2 hs hp

theorem back_interior :
    D.len (!D.J) < D.idx (!D.J) D.t ∧ D.idx (!D.J) D.t + 1 < n := by
  obtain ⟨-,hs,hp⟩ := D.shape (S6Reg.IsSubstantial.compl D.region.substantial) D.path'
  exact D.in_back D.path'.2 hs hp

def A : Shore (Fin n) where
  row := D.front
  full := fullLabels D.X
  t := D.t
  J := D.J
  large := (D.shape D.region.substantial D.path).1
  split := (S2Five.onRim_of_isLongPath D.path).1
  labels := labels_of D.path
  parity := D.parity
  inside := D.front_interior

def B : Shore (Fin n) where
  row := D.rear
  full := fullLabels D.Xᶜ
  t := D.t
  J := D.J
  large := (D.shape (S6Reg.IsSubstantial.compl D.region.substantial) D.path').1
  split := (S2Five.onRim_of_isLongPath D.path').1
  labels c v := by rw [D.rear_set,labels_of D.path']; simp
  parity c := by
    rw [D.rear_n]
    have hn := D.odd_n
    have hu := D.lt (!c)
    have h := D.parity (!c)
    cases c <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true]
      at h hu ⊢ <;> omega
  inside := by
    rw [D.rear_n,D.rear_idx D.path'.2]
    have := D.back_interior
    split <;> omega

theorem mem_A {c : Bool} {v : Fin n} :
    v ∈ (D.A.row c).set ↔ (c,v) ∈ D.X := S2Cut.mem_onRim

theorem mem_B {c : Bool} {v : Fin n} :
    v ∈ (D.B.row c).set ↔ (!c,v) ∈ D.Xᶜ := by
  change v ∈ (D.rear c).set ↔ _
  rw [D.rear_set,S2Cut.mem_onRim]

theorem A_left (c : Bool) : (D.A.row c).tip false = D.get c 0 := rfl
theorem A_right (c : Bool) : (D.A.row c).tip true = D.get c (D.len c-1) := rfl

theorem B_left : (D.B.row false).tip false = D.get true (D.len true) := by
  change D.get true (D.len true+0) = _; rfl

theorem B_right : (D.B.row false).tip true = D.get true (n-1) := by
  change D.get true (D.len true+(n-D.len true-1)) = _
  congr 1; have := D.lt true; omega

theorem B_rev_left : (D.B.row true).tip false = D.get false (n-1) := by
  change (D.back false).reverse.tip false = _
  rw [Row.reverse_tip]
  change D.get false (D.len false+(n-D.len false-1)) = _
  congr 1; have := D.lt false; omega

theorem B_rev_right : (D.B.row true).tip true = D.get false (D.len false) := by
  change (D.back false).reverse.tip true = _
  rw [Row.reverse_tip]; rfl

theorem terminal (i : Stub) : D.F.Terminal D.X (D.A.site i) := by
  induction i using by_stub with
  | h c e =>
    rw [Shore.site_rim]
    cases e
    · exact ⟨D.at_start c,_,Finset.mem_compl.mp (D.before c),
        by rw [D.A_left,← D.wrap]; exact (D.F.rim_link c (D.get c (n-1))).symm⟩
    · exact ⟨D.at_end c,_,Finset.mem_compl.mp (D.after c),
        by rw [D.A_right,← D.succ_end]; exact D.F.rim_link c (D.get c (D.len c-1))⟩
  | hs =>
    exact ⟨D.path.2,_,Finset.mem_compl.mp D.path'.2,D.F.spoke_link D.J D.t⟩

/-- Only the chosen minimal shore has this property. -/
theorem tips_unique : Function.Injective (fun i ↦ (D.A.site i).2) := by
  intro i j he
  by_contra hn
  have hne : D.A.site i ≠ D.A.site j := fun h ↦ hn (D.A.site_inj h)
  apply D.region.independent (D.terminal i) (D.terminal j) hne
  have hc : (D.A.site j).1 = !(D.A.site i).1 := by
    have hd : (D.A.site i).1 ≠ (D.A.site j).1 := fun h ↦ hne (Prod.ext h he)
    cases ha : (D.A.site i).1 <;> cases hb : (D.A.site j).1 <;> simp_all
  have h := D.F.spoke_link (D.A.site i).1 (D.A.site i).2
  rw [show (!(D.A.site i).1,(D.A.site i).2) = D.A.site j from Prod.ext hc.symm he] at h
  exact h

end GraphPuzzles.NineHalves.Chart
