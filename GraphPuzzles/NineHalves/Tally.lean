module

public import GraphPuzzles.NineHalves.Tait

@[expose] public section

/-! # Signed boundary counts

Each retained colour contributes the sum of all the vertex signs to
the boundary. In particular for the patterns two and four this sum
is one. A colour with no negative stub must then have a single stub. -/

namespace GraphPuzzles.NineHalves

def gain : Pin → ℤ
  | none => 0
  | some b => valSign b

theorem gain_two (i j : Stub) (h : i ≠ j) : ∑ t, gain (two i j t) = 2 := by
  have he (t : Stub) : gain (two i j t) = (if t = i then 1 else 0) + if t = j then 1 else 0 := by
    by_cases h' : t = i
    · simp [two,h',h,gain,valSign]
    by_cases h'' : t = j <;> simp [two,h',h'',gain,valSign,h.symm]
  simp [he,Finset.sum_add_distrib]

theorem gain_four (i l : Stub) (h : i ≠ l) : ∑ t, gain (four i l t) = 2 := by
  have he (t : Stub) : gain (four i l t) =
      1 - (if t = i then 1 else 0) - if t = l then 2 else 0 := by
    by_cases h' : t = i
    · simp [four,h',h,gain]
    by_cases h'' : t = l <;> simp [four,h',h'',gain,valSign,h.symm]
  simp [he,Finset.sum_sub_distrib,Stub]

namespace Patch

variable {V : Type*} {G : Patch V} {A B C : G.Face} {z : V → Bool}
  {i j k l : Stub}

theorem word_none {t : Stub} : word A z t = none ↔ A.Takes t := by simp [word]

theorem word_some {t : Stub} {b : Bool} :
    word A z t = some b ↔ ¬A.Takes t ∧ z (G.atV t) = b := by
  by_cases h : A.Takes t <;> simp [word,h]

variable [Fintype V] [DecidableEq V]

theorem Face.total (h : A.mate.Changes z) :
    ∑ t ∈ Finset.univ.filter A.Takes, valSign (z (G.atV t)) = ∑ v, valSign (z v) := by
  rw [← h.ends_sum (show A.mate.Stable Finset.univ from fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_bij (fun i _ ↦ G.atV i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    exact Pairing.mem_ends.mpr ⟨Finset.mem_univ _,A.at_fixed (Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj
    exact Face.unique (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  · intro v hv
    obtain ⟨i,hi,he⟩ := A.fixed.mp (Pairing.mem_ends.mp hv).2
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,he⟩

theorem Face.only_of_positive (h : A.mate.Changes z)
    (ht : ∑ v, valSign (z v) = 1) (hp : ∀ i, A.Takes i → z (G.atV i) = true) :
    ∃ i, A.Only i := by
  have hc := (Face.total h).trans ht
  have he : ∑ t ∈ Finset.univ.filter A.Takes, valSign (z (G.atV t)) =
      ∑ _t ∈ Finset.univ.filter A.Takes, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hp t (Finset.mem_filter.mp ht).2]; rfl
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp
    (show (Finset.univ.filter A.Takes).card = 1 by exact_mod_cast hc)
  exact ⟨i,fun j ↦ by
    have := Finset.ext_iff.mp hi j
    simpa using this⟩

theorem Three.total (h : Three A B C) (hb : B.mate.Changes z) (hc : C.mate.Changes z) :
    ∑ t, gain (word A z t) = 2 * ∑ v, valSign (z v) := by
  rw [two_mul]
  conv => rhs; lhs; rw [← Face.total hb]
  conv => rhs; rhs; rw [← Face.total hc]
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases h.takes t with ha|hb|hc
  · simp [word,ha,show ¬B.Takes t from h.disj ha,show ¬ C.Takes t from h.last.disj ha,gain]
  · simp [word,hb,show ¬A.Takes t from h.swap.disj hb,show ¬C.Takes t from h.cycle.disj hb,gain]
  · simp [word,hc,show ¬A.Takes t from h.last.swap.disj hc,
      show ¬B.Takes t from h.cycle.swap.disj hc,gain]

theorem Three.balance (h : Three A B C) (hb : B.mate.Changes z) (hc : C.mate.Changes z)
    (ho : B.Only j) (hz : z (G.atV j) = true) :
    ∑ t, gain (word A z t) = 2 := by
  have he := hb.ends_sum (show B.mate.Stable Finset.univ from fun _ _ ↦ Finset.mem_univ _)
  rw [ho.ends,Finset.sum_singleton,hz] at he
  rw [h.total hb hc,← he]; rfl

theorem Full.two_pair (h : G.Full (two i j)) (hne : i ≠ j) : G.Palette i j := by
  obtain ⟨A,B,C,z,h3,he,hb,hc⟩ := h.colours
  have ht := h3.total hb hc
  rw [← he,gain_two i j hne] at ht
  have h1 : ∑ v, valSign (z v) = 1 := by omega
  have hp (t) (ha : ¬A.Takes t) : (t = i ∨ t = j) ∧ z (G.atV t) = true := by
    have h' := congrFun he t
    by_cases hn : t = i ∨ t = j
    · rw [two,ite_eq_left hn] at h'
      exact ⟨hn,(word_some.mp h'.symm).2⟩
    rw [two,ite_eq_right hn] at h'
    exact False.elim (ha (word_none.mp h'.symm))
  obtain ⟨u,hu⟩ := Face.only_of_positive hb h1 (fun t h ↦ (hp t (h3.swap.disj h)).2)
  obtain ⟨v,hv⟩ := Face.only_of_positive hc h1 (fun t h ↦ (hp t (h3.last.swap.disj h)).2)
  have he' : G.Palette u v := ⟨B,C,A,h3.cycle,hu,hv⟩
  have huv := he'.ne
  rcases (hp u (h3.swap.disj hu.takes)).1 with rfl|rfl <;>
    rcases (hp v (h3.last.swap.disj hv.takes)).1 with hu'|hu' <;>
    first | exact (huv hu'.symm).elim | rw [← hu']; exact he' | rw [← hu']; exact he'.symm

theorem Palette.two_full (h : G.Palette i j) : G.Full (two i j) := by
  obtain ⟨A,B,C,h3,ha,hb⟩ := h
  obtain ⟨z,ha',hb',hz⟩ := Pairing.signs_at A.mate B.mate (G.atV i) true
  have hj : z (G.atV j) = true :=
    (Pairing.sign_eq (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      ha.ends hb.ends ha' hb').symm.trans hz
  have he : two i j = word C z := by
    funext t
    by_cases hi : t = i
    · subst t; simp [two,word,h3.remaining ha hb,hz]
    by_cases h' : t = j
    · subst t; simp [two,word,h3.remaining ha hb,hj]
    · simp [two,word,h3.remaining ha hb,hi,h']
  rw [he]
  exact h3.cycle.cycle.sign ha' hb'

end Patch
end GraphPuzzles.NineHalves
