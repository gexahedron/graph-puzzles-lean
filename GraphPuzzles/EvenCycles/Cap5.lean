module

public import GraphPuzzles.EvenCycles.Cap4

@[expose] public section

/-!
# §6 (`sec:cap`), part 5: attachment edges and the suppression of `L_2`

`att p = (wp p, κP p)` is the dart of the attachment edge `e_p` at `C`, and `tA p` its dart
at `O`. Every dart of `O` whose edge goes to `C` is some `tA p` (`exists_tA`). The vertices
`x_{c_p}` of `L_2(A)` do not occur in `H_O = ⋃_{u ∈ O} T_u`; suppressing them turns `L_2(A)`
into a cycle on the active vertices `x_{e_p}`, `p ∈ A` (`suppress_L2`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}
variable {hcub : F.Cubic} {Z : Finset V} {hZv : Z ⊆ F.vs} {hZc : F.ICyc Z}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)

/-- The dart of the attachment edge `e_p` at `C`. -/
noncomputable def att (p : T.Pos) : Dart V := (wp T p, κP T p)

/-- The dart of the attachment edge `e_p` at `O`. -/
noncomputable def tA (p : T.Pos) : Dart V := F.mate (att T p)

theorem att_mem (p : T.Pos) : (att T p).1 ∈ Z := wp_mem T p

theorem tA_not_mem (p : T.Pos) : (tA T p).1 ∉ Z := κP_out T p

theorem tA_vs (p : T.Pos) : (tA T p).1 ∈ F.vs := F.mate_vs _ (hZv (att_mem T p))

theorem tA_mem_O (p : T.Pos) : (tA T p).1 ∈ F.vs \ Z :=
  Finset.mem_sdiff.mpr ⟨tA_vs T p, tA_not_mem T p⟩

theorem mate_tA (p : T.Pos) : F.mate (tA T p) = att T p := F.mate_mate _

theorem att_injective : Function.Injective (att T) := fun _ _ h ↦
  wp_injective T (Prod.mk.inj h).1

theorem tA_injective : Function.Injective (tA T) := fun _ _ h ↦
  att_injective T (F.mate_injective h)

theorem att_of_mem {d : Dart V} (hd : d.1 ∈ Z) (hm : (F.mate d).1 ∉ Z) :
    ∃ p, att T p = d := by
  obtain ⟨p, hp⟩ := wp_surj T hd
  refine ⟨p, Prod.ext hp ?_⟩
  by_contra hne
  have := (mem_Z_iff T p d.2).mpr (Ne.symm hne)
  rw [hp] at this
  exact hm this

/-- Every dart of `O` whose edge goes to `C` is an attachment dart. -/
theorem exists_tA {d : Dart V} (hd : d.1 ∉ Z) (hm : (F.mate d).1 ∈ Z) :
    ∃ p, tA T p = d := by
  obtain ⟨p, hp⟩ := att_of_mem T hm (by rw [F.mate_mate]; exact hd)
  exact ⟨p, by rw [tA, hp, F.mate_mate]⟩

theorem isD_att (p : T.Pos) : F.IsD Z (att T p) := Or.inl (att_mem T p)

theorem isD_tA (p : T.Pos) : F.IsD Z (tA T p) := Or.inr (by rw [mate_tA]; exact att_mem T p)

section Names

variable (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
include hP hM0

theorem ν_tA (p : T.Pos) : P.ν (tA T p) = P.ν (att T p) :=
  ν_mate hcub hP hM0 (hZv (att_mem T p))

/-- A name of a dart of `O` is not one of the vertices `x_{c_p}`. -/
theorem ν_O_ne_xc {d : Dart V} (hd : d.1 ∈ F.vs \ Z) (p : T.Pos) :
    P.ν d ≠ P.ν (δP T p) := by
  intro h
  rcases ν_eq0 hP (Finset.mem_sdiff.mp hd).1 (hZv (δP_mem T p)) h with h | h
  · exact (Finset.mem_sdiff.mp hd).2 (h ▸ δP_mem T p)
  · apply (Finset.mem_sdiff.mp hd).2
    have : d = F.mate (δP T p) := by rw [h, F.mate_mate]
    rw [this, ← αP_eq]; exact αP_mem T p

/-- The vertices `x_{c_p}` do not occur in `H_O`. -/
theorem xc_not_vmem_HO (p : T.Pos) :
    ¬ VMem (P.ν (δP T p)) (∑ u ∈ F.vs \ Z, tri P u) := by
  intro h
  obtain ⟨u, hu, hv⟩ := vmem_finset_sum h
  obtain ⟨i, hi⟩ := vmem_tri hv
  exact ν_O_ne_xc T hP hM0 (d := (u, i)) hu p hi.symm

theorem ν_att_inj {p q : T.Pos} (h : P.ν (att T p) = P.ν (att T q)) : p = q :=
  xe_inj T hP hM0 h

end Names

theorem segL_fst (Q : Finset T.Pos) (p : T.Pos) :
    (segL P T Q p).map Prod.fst =
      if p ∈ Q then [P.ν (δP T p), P.ν (att T p)] else [P.ν (δP T p)] := by
  unfold segL; split_ifs <;> rfl

variable (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) (h1 : 1 ≤ T.n)

theorem mem_Lcyc_verts (Q : Finset T.Pos) {v : N} :
    v ∈ (Lcyc T hP hM0 h1 Q).verts ↔
      (∃ p, v = P.ν (δP T p)) ∨ ∃ p ∈ Q, v = P.ν (att T p) := by
  simp only [SCycle.verts, Lcyc, List.map_flatMap, List.mem_flatMap, List.mem_finRange,
    true_and, segL_fst]
  constructor
  · rintro ⟨p, hp⟩
    split_ifs at hp with hpQ
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨p, hpQ, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      exact Or.inl ⟨p, hp⟩
  · rintro (⟨p, rfl⟩ | ⟨p, hpQ, rfl⟩)
    · exact ⟨p, by split_ifs <;> simp⟩
    · exact ⟨p, by rw [ite_eq_left hpQ]; simp⟩

theorem length_Lcyc_verts (Q : Finset T.Pos) :
    (Lcyc T hP hM0 h1 Q).verts.length = T.n + 1 + Q.card := by
  simp only [SCycle.verts, Lcyc, List.map_flatMap, List.length_flatMap, segL_fst]
  have : ∀ p : T.Pos, (if p ∈ Q then [P.ν (δP T p), P.ν (att T p)] else [P.ν (δP T p)]).length
      = 1 + if p ∈ Q then 1 else 0 := fun p ↦ by split_ifs <;> simp
  simp only [this]
  rw [List.sum_map_add]
  simp only [List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul, mul_one]
  congr 1
  rw [← Fin.sum_univ_def, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- **Suppressing `x_{c_0}, …, x_{c_{k-1}}`** turns `L_2(A)` into a cycle on the active
vertices with the same parity. -/
theorem suppress_L2 (A : Finset T.Pos) (hA : 2 ≤ A.card) :
    ∃ c' : SCycle N, (∀ v, v ∈ c'.verts ↔ ∃ p ∈ A, v = P.ν (att T p)) ∧
      c'.verts.length = A.card ∧ c'.parity = (Lcyc T hP hM0 h1 A).parity ∧
      (HasECD (c'.edges + ∑ u ∈ F.vs \ Z, tri P u) →
        HasECD ((Lcyc T hP hM0 h1 A).edges + ∑ u ∈ F.vs \ Z, tri P u)) := by
  set X := (List.finRange (T.n + 1)).map fun p ↦ P.ν (δP T p) with hXdef
  have hXnd : X.Nodup :=
    (List.nodup_finRange _).map fun p q h ↦ xc_inj T hP hM0 h
  have hmemX : ∀ v, v ∈ X ↔ ∃ p, v = P.ν (δP T p) := fun v ↦ by
    simp only [hXdef, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp.symm⟩⟩
  obtain ⟨c', hv, hl, hpar, himp⟩ := SCycle.suppress (R := ∑ u ∈ F.vs \ Z, tri P u) X
    (Lcyc T hP hM0 h1 A) hXnd
    (fun x hx ↦ (mem_Lcyc_verts T hP hM0 h1 A).mpr (Or.inl ((hmemX x).mp hx)))
    (fun x hx ↦ by
      obtain ⟨p, rfl⟩ := (hmemX x).mp hx
      exact xc_not_vmem_HO T hP hM0 p)
    (by rw [length_Lcyc_verts, hXdef, List.length_map, List.length_finRange]; omega)
  refine ⟨c', fun v ↦ ?_, ?_, hpar, himp⟩
  · rw [hv, mem_Lcyc_verts, hmemX]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact absurd h hn
      · exact h
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Or.inr ⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨q, hq⟩
      exact xc_ne_xe T hP hM0 q p hq.symm
  · have := hl
    rw [length_Lcyc_verts, hXdef, List.length_map, List.length_finRange] at this
    omega

end Pres

end GraphPuzzles.EvenCycles
