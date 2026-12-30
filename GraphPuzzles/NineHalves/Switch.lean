module

public import GraphPuzzles.NineHalves.Tally

@[expose] public section

/-! # Switching two colours on a component -/

namespace GraphPuzzles.NineHalves.Patch

variable {V : Type*} [DecidableEq V] {G : Patch V} {A B C : G.Face} {z : V → Bool}
  {i j k l : Stub} {S : Finset V}

def Face.splice (hb : B.mate.Stable S) (hc : C.mate.Stable S) : G.Face where
  port v := if v ∈ S then B v else C v
  closed v := by
    by_cases h : v ∈ S
    · simp [h,B.edge,hb v h]
    · have h' : C.mate v ∉ S := mt hc.mem.mp h
      simp [h,C.edge,h']

theorem Three.switched (h : Three A B C) (hb : B.mate.Stable S) (hc : C.mate.Stable S) :
    Three A (Face.splice hb hc) (Face.splice hc hb) := by
  constructor <;> intro v <;> by_cases he : v ∈ S <;>
    simp [Face.splice,he,h.ab v,h.ac v,h.bc v,Ne.symm (h.bc v)]

variable [Fintype V]

/-- C has exactly one free end on the component reached from the B stub.
Interchange B and C there. The new B singleton is k. -/
theorem Three.second (h : Three A B C) (ha : A.Only i) (hb : B.Only j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ G.Palette i k ∧ C.Takes k ∧
      (∀ t, C.Takes t → (G.atV t ∈ C.mate.comp B.mate (G.atV j) ↔ t = k)) ∧
      ∀ z, B.mate.Changes z → C.mate.Changes z → z (G.atV k) = z (G.atV j) := by
  have hr := hb.root C
  obtain ⟨k,hk,hv⟩ := C.fixed.mp hr.target_fixed
  obtain ⟨hi,hj⟩ := (h.remaining ha hb _).mp hk
  let K := C.mate.comp B.mate (G.atV j)
  have he (t : Stub) (h' : C.Takes t) : G.atV t ∈ K ↔ t = k := by
    constructor
    · intro hm
      exact Face.unique h' hk ((hr.eq_target hm (C.at_fixed h')).trans hv.symm)
    · rintro rfl; rw [hv]; exact hr.hit
  refine ⟨k,hi,hj,?_,hk,he,fun z b c ↦ by rw [hv]; exact hr.sign c b⟩
  have hc : C.mate.Stable K := C.mate.left _ _
  have hb' : B.mate.Stable K := C.mate.right _ _
  refine ⟨A,Face.splice hc hb',Face.splice hb' hc,h.last.switched hc hb',ha,?_⟩
  intro t
  change (if G.atV t ∈ K then C (G.atV t) else B (G.atV t)) = G.atS t ↔ t = k
  by_cases hm : G.atV t ∈ K
  · rw [ite_eq_left hm]
    exact ⟨fun h' ↦ (he t h').mp hm,by rintro rfl; exact hk⟩
  rw [ite_eq_right hm]
  have hnj : t ≠ j := by rintro rfl; exact hm (C.mate.self _ _)
  have hnk : t ≠ k := by rintro rfl; exact hm ((he _ hk).mpr rfl)
  exact (hb t).trans (iff_of_false hnj hnk)

omit [Fintype V] [DecidableEq V] in
theorem four_eq (ha : A.Only i) (hne : l ≠ i) (hl : z (G.atV l) = false)
    (ht : ∑ t, gain (word A z t) = 2) : word A z = four i l := by
  have le (t : Stub) : gain (word A z t) ≤ gain (four i l t) := by
    by_cases hi : t = i
    · simp [word,hi,four,ha.takes]
    by_cases h : t = l
    · subst t
      simp [word,ha l,hne,four,hl]
    · cases hz : z (G.atV t) <;> simp [word,ha t,hi,h,four,hz,gain,valSign]
  have eq (t : Stub) : gain (word A z t) = gain (four i l t) := by
    by_contra hn
    have hu := Finset.sum_lt_sum (s:=Finset.univ) (fun u _ ↦ le u)
      ⟨t,Finset.mem_univ _,lt_of_le_of_ne (le t) hn⟩
    rw [ht,gain_four _ _ hne.symm] at hu
    omega
  funext t
  have h := eq t
  generalize word A z t = a at h ⊢
  generalize four i l t = b at h ⊢
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> first | rfl | simp [gain,valSign] at h

/-- Each singleton j next to i has a distinct partner k. Every possible
minority outside i, j and k is available after keeping four stubs. -/
theorem Palette.four_full (h : G.Palette i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ G.Palette i k ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → G.Full (four i l) := by
  obtain ⟨A,B,C,h,ha,hb⟩ := h
  obtain ⟨k,hki,hkj,hk,-,he,-⟩ := h.second ha hb
  refine ⟨k,hki,hkj,hk,?_⟩
  intro l hi hj hne
  have hn := mt (he l ((h.remaining ha hb l).mpr ⟨hi,hj⟩)).mp hne
  obtain ⟨z,hc',hb',hz,hl⟩ := Pairing.signs_two C.mate B.mate _ _ hn true false
  rw [← four_eq ha hi hl (h.balance hb' hc' hb hz)]
  exact h.sign hb' hc'

/-- Conversely, the two ends of the odd path are neighbours of the
omission. Neither end can carry the lone minority. -/
theorem Full.four_pair (h : G.Full (four i l)) (hne : l ≠ i) :
    ∃ j k, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ G.Palette i j ∧ G.Palette i k := by
  obtain ⟨A,B,C,z,h3,he,hb,hc⟩ := h.colours
  have ha : A.Only i := by
    intro t; rw [← word_none (z:=z),← he]; simp [four]
  have val (t : Stub) (hi : t ≠ i) : z (G.atV t) = decide (t ≠ l) := by
    have hh := congrFun he t
    rw [four,ite_eq_right hi] at hh
    exact (word_some.mp hh.symm).2
  have ht := h3.total hb hc
  rw [← he,gain_four i l hne.symm] at ht
  have hz : ∑ v, valSign (z v) = 1 := by omega
  have aux (D E : G.Face) (h : Three A D E) (hd : D.mate.Changes z)
      (he' : E.mate.Changes z) (hn : ¬ D.Takes l) :
      ∃ j k, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ G.Palette i j ∧ G.Palette i k := by
    have pos (t : Stub) (ht : D.Takes t) : z (G.atV t) = true := by
      have hi : t ≠ i := fun e ↦ h.disj ((ha _).mpr e) ht
      have htl : t ≠ l := fun e ↦ hn (e ▸ ht)
      simp [val t hi,htl]
    obtain ⟨j,hj⟩ := Face.only_of_positive hd hz pos
    obtain ⟨k,hki,hkj,hk,-,-,heq⟩ := h.second ha hj
    have hkl := (heq z hd he').trans (pos _ hj.takes)
    rw [val k hki] at hkl
    exact ⟨j,k,hkj.symm,fun e ↦ hn (e ▸ hj.takes),of_decide_eq_true hkl,⟨A,D,E,h,ha,hj⟩,hk⟩
  by_cases h' : B.Takes l
  · exact aux C B h3.last hc hb (h3.cycle.disj h')
  · exact aux B C h3 hb hc h'

end GraphPuzzles.NineHalves.Patch
