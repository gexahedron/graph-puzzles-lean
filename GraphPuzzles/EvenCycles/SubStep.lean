module

public import GraphPuzzles.EvenCycles.Owners

@[expose] public section

/-!
# One step of the proof of Lemma 2.4

Let `v` be a vertex of degree two of the frame with dangling dart `(v, k)`, whose other two
darts `(v, k + 1)`, `(v, k + 2)` are mates of `(u, j)` and `(w, l)` with `u ≠ w`. After the
private vertex `p_v = ν (v, k)` is suppressed, the path `u v w` of the frame is represented by
the chain `pathChain` of digons from `ν (u, j)` to `ν (w, l)`: the mark on `uv`, the digon
`D_v` and the mark on `vw`. We treat it as in the proof of Lemma 2.4:

* if the chain contains an odd digon, the new edge `uw` gets a mark of the same parity
  (one digon if the parity is `1`, two digons if it is `0`), case `A`;
* otherwise both edges are unmarked and `D_v` is even; the new edge is unmarked, the two
  incidence vertices are identified, and `η(u, uw) = c_P` is added to the two edges of `T_u`
  at the new vertex, case `B`.

Decompositions are restored by `HasECD.chain_restore` (Lemma 2.1) in case `A`, by
`HasECD.unsplit` (Operation II) in case `B`, and by `HasECD.subdivide`
([LWCY21, Lemma 3.1]) for `p_v`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

theorem finset_sum_three {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {s : Finset ι}
    {f : ι → M} {a b c : ι} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : b ≠ a) (hac : c ≠ a)
    (hbc : c ≠ b) :
    ∑ x ∈ s, f x = f a + f b + f c + ∑ x ∈ ((s.erase a).erase b).erase c, f x := by
  rw [← Finset.add_sum_erase s f ha,
    ← Finset.add_sum_erase (s.erase a) f (Finset.mem_erase.mpr ⟨hab, hb⟩),
    ← Finset.add_sum_erase ((s.erase a).erase b) f
      (Finset.mem_erase.mpr ⟨hbc, Finset.mem_erase.mpr ⟨hac, hc⟩⟩)]
  simp only [add_assoc]

theorem finset_sum_two {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] {s : Finset ι}
    {f : ι → M} {b c : ι} (hb : b ∈ s) (hc : c ∈ s) (hbc : c ≠ b) :
    ∑ x ∈ s, f x = f b + f c + ∑ x ∈ (s.erase b).erase c, f x := by
  rw [← Finset.add_sum_erase s f hb,
    ← Finset.add_sum_erase (s.erase b) f (Finset.mem_erase.mpr ⟨hbc, hc⟩)]
  simp only [add_assoc]

theorem List.ne_getLast_of_mem_dropLast {α : Type*} {l : List α} (hnd : l.Nodup) (hl : l ≠ [])
    {x : α} (hx : x ∈ l.dropLast) : x ≠ l.getLast hl := by
  intro he
  have h := List.dropLast_append_getLast hl
  rw [← h] at hnd
  exact (List.nodup_append.mp hnd).2.2 x hx _ (List.mem_singleton_self _) he

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

theorem ν_ne_of_fst_eq (hP : WF F P) {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs)
    (h1 : d.1 = d'.1) (hne : d ≠ d') : P.ν d ≠ P.ν d' := by
  intro he
  rcases (hP.ν_eq d d' hd hd').mp he with h | ⟨h, hnd, -⟩
  · exact hne h
  · exact F.loopless d hd hnd (by rw [← h]; exact h1.symm)

theorem mkd_false_of_dangling {d : Dart V} (h : F.mate d = d) : F.mkd d = false := by
  cases hb : F.mkd d
  · rfl
  · exact absurd h (F.mkd_dangling _ hb)

section Step

variable {v : V} {k : Fin 3} {u w : V} {j l : Fin 3}

/-- The vertices of the frame other than `v, u, w`. -/
def restV (F : Frame V) (v u w : V) : Finset V := ((F.vs.erase v).erase u).erase w

/-- The part of `H` away from the path `u v w`. -/
def outer (F : Frame V) (P : Pres V N) (v u w : V) (j l : Fin 3) : SGraph N :=
  (tri P u + hm F P (u, j + 1) + hm F P (u, j + 2)) +
    (tri P w + hm F P (w, l + 1) + hm F P (w, l + 2)) + ∑ x ∈ restV F v u w, block F P x

/-- The part of `H` along the path `u v w`. -/
def pathPart (F : Frame V) (P : Pres V N) (v : V) (k : Fin 3) (u w : V) (j l : Fin 3) :
    SGraph N :=
  hm F P (u, j) + hm F P (v, k + 1) + tri P v + hm F P (v, k + 2) + hm F P (w, l)

/-- The chain of digons representing the path `u v w` once `p_v` is suppressed. -/
def pathChain (F : Frame V) (P : Pres V N) (v : V) (k : Fin 3) (u : V) (j : Fin 3) :
    List (F₂ × F₂ × N) :=
  edgeChain F P (u, j) ++ [(P.τ v k, P.τ v (k + 2) + P.τ v (k + 1), P.ν (v, k + 2))] ++
    edgeChain F P (v, k + 2)

variable (hP : WF F P) (h : F.SuppHyp v k (u, j) (w, l))
include h

theorem HH_decomp : HH F P = pathPart F P v k u w j l + outer F P v u w j l := by
  rw [HH, finset_sum_three h.hv h.m₁_vs h.m₂_vs h.m₁_ne h.m₂_ne (Ne.symm h.huw)]
  have hvk : hm F P (v, k) = 0 := hm_of_not_mk P (mkd_false_of_dangling h.hk)
  rw [block_rot F P v k, block_rot F P u j, block_rot F P w l, hvk]
  simp only [pathPart, outer, restV]
  abel

omit [DecidableEq N] in
theorem mem_restV {x : V} (hx : x ∈ restV F v u w) : x ∈ F.vs ∧ x ≠ v ∧ x ≠ u ∧ x ≠ w := by
  simp only [restV, Finset.mem_erase] at hx
  exact ⟨hx.2.2.2, hx.2.2.1, hx.2.1, hx.1⟩

omit [DecidableEq N] in
theorem huw : u ≠ w := h.huw

omit [DecidableEq N] in
theorem huv : u ≠ v := h.m₁_ne

omit [DecidableEq N] in
theorem hwv : w ≠ v := h.m₂_ne

omit [DecidableEq N] in
theorem hu : u ∈ F.vs := h.m₁_vs

omit [DecidableEq N] in
theorem hw : w ∈ F.vs := h.m₂_vs

omit [DecidableEq N] in
theorem mate_u : F.mate (u, j) = (v, k + 1) := h.mate_m₁

omit [DecidableEq N] in
theorem mate_w : F.mate (w, l) = (v, k + 2) := h.mate_m₂

omit [DecidableEq N] in
theorem mate_ne_of_ne_v {d : Dart V} (hd : d.1 ≠ v) : F.mate d ≠ (u, j) ∧ F.mate d ≠ (w, l) := by
  constructor
  · intro he; rw [F.mate_eq_iff, mate_u h] at he; exact hd (by rw [he])
  · intro he; rw [F.mate_eq_iff, mate_w h] at he; exact hd (by rw [he])

/-- Every vertex of `outer` is a name of a dart away from `v`; except for the incidence
vertices of `(u, j)` and `(w, l)`, the owners are other darts. -/
theorem owner_outer {n : N} (hn : VMem n (outer F P v u w j l)) :
    ∃ d : Dart V, d.1 ∈ F.vs ∧ d.1 ≠ v ∧
      (n = P.ν d ∨ (d ≠ (u, j) ∧ d ≠ (w, l) ∧ Owns F P d n)) := by
  have hu' := hu h; have hw' := hw h
  have huw' := huw h; have huv' := huv h; have hwv' := hwv h
  have hne := Pres.fin3_ne j; have hne' := Pres.fin3_ne l
  simp only [outer, vmem_add] at hn
  rcases hn with ((((h1 | h1) | h1) | ((h1 | h1) | h1)) | h1)
  · obtain ⟨i, hi⟩ := vmem_tri h1; exact ⟨(u, i), hu', huv', Or.inl hi⟩
  · refine ⟨(u, j + 1), hu', huv', Or.inr ⟨?_, ?_, owns_of_vmem_hm h1⟩⟩
    · simp
    · simp [huw']
  · refine ⟨(u, j + 2), hu', huv', Or.inr ⟨?_, ?_, owns_of_vmem_hm h1⟩⟩
    · simp
    · simp [huw']
  · obtain ⟨i, hi⟩ := vmem_tri h1; exact ⟨(w, i), hw', hwv', Or.inl hi⟩
  · refine ⟨(w, l + 1), hw', hwv', Or.inr ⟨?_, ?_, owns_of_vmem_hm h1⟩⟩
    · simp [Ne.symm huw']
    · simp
  · refine ⟨(w, l + 2), hw', hwv', Or.inr ⟨?_, ?_, owns_of_vmem_hm h1⟩⟩
    · simp [Ne.symm huw']
    · simp
  · obtain ⟨x, hx, hxn⟩ := vmem_finset_sum h1
    obtain ⟨hxs, hxv, hxu, hxw⟩ := mem_restV h hx
    obtain ⟨i, hi⟩ := owns_of_vmem_block hxn
    exact ⟨(x, i), hxs, hxv, Or.inr ⟨by simp [hxu], by simp [hxw], hi⟩⟩

include hP

theorem not_vmem_outer {n : N} {e : Dart V} (he : e = (u, j) ∨ e = (w, l))
    (hown : Owns F P e n) (hn : n ≠ P.ν e) : ¬ VMem n (outer F P v u w j l) := by
  intro hv
  have hev : e.1 ∈ F.vs := by rcases he with rfl | rfl; exacts [hu h, hw h]
  have hme : (F.mate e).1 = v := by
    rcases he with rfl | rfl
    · rw [mate_u h]
    · rw [mate_w h]
  obtain ⟨d, hd, hdv, hdn | ⟨hd1, hd2, hdo⟩⟩ := owner_outer h hv
  · rcases owns_unique hP hev hd hown (hdn ▸ owns_ν_self d) with rfl | rfl
    · exact hn hdn
    · exact hdv hme
  · rcases owns_unique hP hev hd hown hdo with rfl | rfl
    · rcases he with rfl | rfl
      · exact hd1 rfl
      · exact hd2 rfl
    · exact hdv hme

theorem p_not_owned {d : Dart V} (hd : d.1 ∈ F.vs) (hown : Owns F P d (P.ν (v, k))) :
    d.1 = v := by
  rcases owns_ν hP h.hv hd hown with rfl | rfl
  · rfl
  · rw [h.hk]

theorem p_not_vmem_outer : ¬ VMem (P.ν (v, k)) (outer F P v u w j l) := by
  intro hv
  obtain ⟨d, hd, hdv, hdn | ⟨-, -, hdo⟩⟩ := owner_outer h hv
  · exact hdv (p_not_owned hP h hd (hdn ▸ owns_ν_self d))
  · exact hdv (p_not_owned hP h hd hdo)

theorem nd_u : F.mate (u, j) ≠ (u, j) := by
  rw [mate_u h]; intro he; exact huv h (congrArg Prod.fst he).symm

theorem nd_d₂ : F.mate (v, k + 2) ≠ (v, k + 2) := h.d₂_nd

theorem pathChain_nodes :
    P.ν (u, j) :: chainTail (pathChain F P v k u j) = nodes F P (u, j) ++ nodes F P (v, k + 2) := by
  simp [pathChain, chainTail_append, nodes]

theorem pathChain_nodup : (P.ν (u, j) :: chainTail (pathChain F P v k u j)).Nodup := by
  rw [pathChain_nodes hP h]
  refine List.nodup_append.mpr ⟨nodes_nodup hP (hu h) (nd_u hP h),
    nodes_nodup hP h.hv (nd_d₂ hP h), ?_⟩
  rintro a ha b hb rfl
  rcases owns_unique hP (hu h) h.hv (owns_of_mem_nodes ha) (owns_of_mem_nodes hb) with he | he
  · exact huv h (congrArg Prod.fst he).symm
  · rw [mate_u h] at he
    exact (Pres.fin3_ne k).2.2 (congrArg Prod.snd he)

theorem pathChain_end : chainEnd (P.ν (u, j)) (pathChain F P v k u j) = P.ν (w, l) := by
  simp only [pathChain, chainEnd_append, chainEnd_edgeChain hP (hu h) (nd_u hP h), mate_u h,
    chainEnd_cons, chainEnd_nil, chainEnd_edgeChain hP h.hv (nd_d₂ hP h), h.h₂]

theorem pathChain_from :
    chainFrom (P.ν (u, j)) (pathChain F P v k u j) =
      hm F P (u, j) + hm F P (v, k + 1) +
        digon (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.τ v k) (P.τ v (k + 2) + P.τ v (k + 1)) +
        hm F P (v, k + 2) + hm F P (w, l) := by
  simp only [pathChain, chainFrom_append, chainEnd_append,
    chainEnd_edgeChain hP (hu h) (nd_u hP h), mate_u h, chainEnd_cons, chainEnd_nil,
    chainFrom_cons, chainFrom_nil, add_zero]
  rw [chainFrom_edgeChain hP (hu h) (nd_u hP h), chainFrom_edgeChain hP h.hv (nd_d₂ hP h),
    mate_u h, h.h₂]
  abel

theorem pathChain_internal :
    ∀ n ∈ (chainTail (pathChain F P v k u j)).dropLast, ¬ VMem n (outer F P v u w j l) := by
  intro n hn
  have hnd := pathChain_nodup hP h
  have htl : chainTail (pathChain F P v k u j) ≠ [] := by simp [pathChain, chainTail_append]
  have hmem : n ∈ chainTail (pathChain F P v k u j) := List.dropLast_subset _ hn
  have hA : n ≠ P.ν (u, j) := by
    rintro rfl; exact (List.nodup_cons.mp hnd).1 hmem
  have hB : n ≠ P.ν (w, l) := by
    have h1 : n ∈ (P.ν (u, j) :: chainTail (pathChain F P v k u j)).dropLast := by
      rw [List.dropLast_cons_of_ne_nil htl]; exact List.mem_cons_of_mem _ hn
    have h2 := List.ne_getLast_of_mem_dropLast hnd (List.cons_ne_nil _ _) h1
    rwa [← chainEnd_eq_getLast, pathChain_end hP h] at h2
  have hmem' : n ∈ nodes F P (u, j) ++ nodes F P (v, k + 2) := by
    rw [← pathChain_nodes hP h]; exact List.mem_cons_of_mem _ hmem
  rcases List.mem_append.mp hmem' with h1 | h1
  · exact not_vmem_outer hP h (Or.inl rfl) (owns_of_mem_nodes h1) hA
  · have hnd' : F.mate (w, l) ≠ (w, l) := by
      rw [mate_w h]; intro he; exact hwv h (congrArg Prod.fst he).symm
    have ho : Owns F P (w, l) n := by
      rw [← owns_mate_iff hP (hw h) hnd', mate_w h]
      exact owns_of_mem_nodes h1
    exact not_vmem_outer hP h (Or.inr rfl) ho hB

theorem p_ne_ν {d : Dart V} (hd : d.1 ∈ F.vs) (hdv : d.1 ≠ v) : P.ν (v, k) ≠ P.ν d := by
  intro he
  exact hdv (p_not_owned hP h hd (he ▸ owns_ν_self (F := F) (P := P) d))

/-- Restoring `p_v`: a decomposition of the chain picture gives one of `H`. -/
theorem hasECD_of_pathChain
    (hH : HasECD (chainFrom (P.ν (u, j)) (pathChain F P v k u j) + outer F P v u w j l)) :
    HasECD (HH F P) := by
  rw [HH_decomp h]
  rw [pathChain_from hP h] at hH
  set X := hm F P (u, j) + hm F P (v, k + 1) + hm F P (v, k + 2) + hm F P (w, l) with hX
  have e1 : hm F P (u, j) + hm F P (v, k + 1) +
        digon (P.ν (v, k + 1)) (P.ν (v, k + 2)) (P.τ v k) (P.τ v (k + 2) + P.τ v (k + 1)) +
        hm F P (v, k + 2) + hm F P (w, l) + outer F P v u w j l =
      (s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v (k + 2) + P.τ v (k + 1)) ::ₘ
        ((s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v k) ::ₘ (X + outer F P v u w j l)) := by
    simp only [hX, digon]; mabel
  rw [e1] at hH
  have hne := Pres.fin3_ne k
  have hp1 : P.ν (v, k) ≠ P.ν (v, k + 1) :=
    ν_ne_of_fst_eq hP h.hv h.hv rfl (by simp)
  have hp2 : P.ν (v, k) ≠ P.ν (v, k + 2) :=
    ν_ne_of_fst_eq hP h.hv h.hv rfl (by simp)
  have hpX : ¬ VMem (P.ν (v, k)) ((s(P.ν (v, k + 1), P.ν (v, k + 2)), P.τ v k) ::ₘ
      (X + outer F P v u w j l)) := by
    simp only [vmem_cons, hX, vmem_add, Sym2.mem_iff, not_or]
    refine ⟨⟨hp1, hp2⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, p_not_vmem_outer hP h⟩
    · intro hv; exact huv h (p_not_owned hP h (hu h) (owns_of_vmem_hm hv))
    · intro hv
      have := owns_of_vmem_hm hv
      rcases owns_ν hP h.hv h.hv this with he | he
      · exact hne.1 (congrArg Prod.snd he)
      · rw [h.hk] at he; exact hne.1 (congrArg Prod.snd he)
    · intro hv
      have := owns_of_vmem_hm hv
      rcases owns_ν hP h.hv h.hv this with he | he
      · exact hne.2.1 (congrArg Prod.snd he)
      · rw [h.hk] at he; exact hne.2.1 (congrArg Prod.snd he)
    · intro hv; exact hwv h (p_not_owned hP h (hw h) (owns_of_vmem_hm hv))
  have := HasECD.subdivide hH hpX hp1 hp2
  refine this.congr ?_
  rw [pathPart, tri_rot P v k, Sym2.eq_swap (a := P.ν (v, k + 1)) (b := P.ν (v, k)), hX]
  mabel

theorem sgn_pathPart : sgn (pathPart F P v k u w j l) = chainParity (pathChain F P v k u j) := by
  rw [← sgn_chainFrom (P.ν (u, j)), pathChain_from hP h]
  simp only [pathPart, sgn_add, sgn_digon, tri_rot P v k, sgn_cons, sgn_zero, add_zero]
  abel

end Step

end Pres

end GraphPuzzles.EvenCycles
