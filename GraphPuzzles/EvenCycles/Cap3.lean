module

public import GraphPuzzles.EvenCycles.Cap1
public import GraphPuzzles.EvenCycles.Cap2
public import GraphPuzzles.EvenCycles.AllMarked4

@[expose] public section

/-!
# §6 (`sec:cap`), part 3: the cycles `L_1(A)` and `L_2(A)`

Let `G` be cubic and unmarked (`H = L(G)`), and let `C = G[Z]` be an induced cycle with Euler
tour `T`. At the vertex `wp p` where position `p` is left, the triangle `T_{wp p}` consists of
the edge `d_p = x_{c_p} x_{c_{p+1}}` and the path `q_p = x_{c_p} x_{e_p} x_{c_{p+1}}`, where
`x_{c_p} = ν (δP p)` and `x_{e_p} = ν (wp p, κP p)`. For a set `Q` of positions, `Lcyc Q` is
the cycle that uses `q_p` for `p ∈ Q` and `d_p` otherwise; so `L_2(A) = Lcyc A` and
`L_1(A) = Lcyc Aᶜ`. The two cycles are edge-disjoint, with union `⋃_{z ∈ Z} E(T_z)`
(`Lcyc_add_compl`), and moving one position out of `Q` changes the parity by `z_{wp p}`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

theorem fin3_perm {M : Type*} (f : Fin 3 → M) :
    ∀ a c : Fin 3, a ≠ c → (f (-(a + c)) ::ₘ f c ::ₘ f a ::ₘ 0 : Multiset M) =
      f 0 ::ₘ f 1 ::ₘ f 2 ::ₘ 0 := by
  intro a c h
  have e1 : (-1 : Fin 3) = 2 := rfl
  have e2 : (-2 : Fin 3) = 1 := rfl
  fin_cases a <;> fin_cases c <;> simp [e1, e2] at h ⊢ <;>
    (simp only [← Multiset.singleton_add]; abel)

theorem fin3_sum3 (f : Fin 3 → F₂) :
    ∀ a c : Fin 3, a ≠ c → f (-(a + c)) + f c + f a = f 0 + f 1 + f 2 := by
  intro a c h
  have := congrArg (fun m : Multiset F₂ ↦ m.sum) (fin3_perm f a c h)
  simpa [add_assoc] using this

theorem fin3_ne_third : ∀ a c : Fin 3, a ≠ c → a ≠ -(a + c) := by decide

theorem fin3_ne_third' : ∀ a c : Fin 3, a ≠ c → -(a + c) ≠ c := by decide

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

/-- The triangle `T_w` through two of its darts. -/
theorem tri_three (P : Pres V N) (w : V) {a c : Fin 3} (hac : a ≠ c) :
    tri P w = (s(P.ν (w, a), P.ν (w, c)), P.τ w (-(a + c))) ::ₘ
      (s(P.ν (w, a), P.ν (w, -(a + c))), P.τ w c) ::ₘ
      (s(P.ν (w, -(a + c)), P.ν (w, c)), P.τ w a) ::ₘ 0 := by
  have h1 := P.triE_third (w := w) hac
  have h2 := P.triE_third (w := w) (fin3_ne_third a c hac)
  have h3 := P.triE_third (w := w) (fin3_ne_third' a c hac)
  have e2 : -(a + -(a + c)) = c := by abel
  have e3 : -(-(a + c) + c) = a := by abel
  rw [e2] at h2
  rw [e3] at h3
  rw [tri_eq_triE, ← fin3_perm (P.triE w) a c hac, h1, h2, h3]

theorem z_three (P : Pres V N) (w : V) {a c : Fin 3} (hac : a ≠ c) :
    z P w = P.τ w (-(a + c)) + P.τ w c + P.τ w a := by
  rw [fin3_sum3 (P.τ w) a c hac]; rfl

/-- In an unmarked cubic frame, the names of an edge are equal. -/
theorem ν_mate (hcub : F.Cubic) (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
    {d : Dart V} (hd : d.1 ∈ F.vs) : P.ν (F.mate d) = P.ν d :=
  ((hP.ν_eq d (F.mate d) hd (F.mate_vs d hd)).mpr (Or.inr ⟨rfl, hcub d hd, hM0 d hd⟩)).symm

theorem ν_eq0 (hP : WF F P)
    {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs) (h : P.ν d = P.ν d') :
    d' = d ∨ d' = F.mate d := by
  rcases (hP.ν_eq d d' hd hd').mp h with h | ⟨h, -, -⟩
  · exact Or.inl h.symm
  · exact Or.inr h

variable {hcub : F.Cubic} {Z : Finset V} {hZv : Z ⊆ F.vs} {hZc : F.ICyc Z}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)

section Names

variable (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
include hP hM0

theorem xc_inj {p q : T.Pos} (h : P.ν (δP T p) = P.ν (δP T q)) : p = q := by
  have hp := hZv (δP_mem T p)
  have hq := hZv (δP_mem T q)
  rcases ν_eq0 hP hp hq h with h | h
  · have := edgeOf_congr h hq hp
    rw [edgeOf_δP hcub, edgeOf_δP hcub] at this
    exact (eP_injective T (congrArg Prod.fst this)).symm
  · rw [← αP_eq] at h
    have := edgeOf_congr h hq (F.ed_vs _ _)
    rw [edgeOf_δP hcub, edgeOf_αP hcub] at this
    exact (eP_injective T (congrArg Prod.fst this)).symm

theorem xe_inj {p q : T.Pos} (h : P.ν (wp T p, κP T p) = P.ν (wp T q, κP T q)) : p = q := by
  rcases ν_eq0 (d := (wp T p, κP T p)) (d' := (wp T q, κP T q)) hP (hZv (wp_mem T p))
    (hZv (wp_mem T q)) h with h | h
  · have h1 : wp T q = wp T p := (Prod.mk.inj h).1
    exact (wp_injective T h1).symm
  · have h1 : (F.mate (wp T p, κP T p)).1 = wp T q := (congrArg Prod.fst h).symm
    exact (κP_out T p (h1 ▸ wp_mem T q)).elim

theorem xc_ne_xe (p q : T.Pos) : P.ν (δP T p) ≠ P.ν (wp T q, κP T q) := by
  intro h
  rcases ν_eq0 (d := δP T p) (d' := (wp T q, κP T q)) hP (hZv (δP_mem T p))
    (hZv (wp_mem T q)) h with h | h
  · apply κP_out T q
    rw [h, ← αP_eq]; exact αP_mem T p
  · apply κP_out T q
    rw [h, F.mate_mate]; exact δP_mem T p

end Names

variable (P)

/-- The steps of `Lcyc Q` at position `p`: the path `q_p` if `p ∈ Q`, the edge `d_p`
otherwise. -/
noncomputable def segL (Q : Finset T.Pos) (p : T.Pos) : List (N × F₂) :=
  if p ∈ Q then
    [(P.ν (δP T p), P.τ (wp T p) (δP T (T.next p)).2),
      (P.ν (wp T p, κP T p), P.τ (wp T p) (αP T p).2)]
  else [(P.ν (δP T p), P.τ (wp T p) (κP T p))]

theorem firstOr_segL (Q : Finset T.Pos) (p : T.Pos) (z : N) :
    firstOr (segL P T Q p) z = P.ν (δP T p) := by
  unfold segL; split_ifs <;> rfl

theorem pathEdges_segL (Q : Finset T.Pos) (p : T.Pos) :
    (pathEdges (segL P T Q p) (P.ν (δP T (T.next p))) : SGraph N) =
      if p ∈ Q then
        (s(P.ν (δP T p), P.ν (wp T p, κP T p)), P.τ (wp T p) (δP T (T.next p)).2) ::ₘ
          (s(P.ν (wp T p, κP T p), P.ν (δP T (T.next p))), P.τ (wp T p) (αP T p).2) ::ₘ 0
      else (s(P.ν (δP T p), P.ν (δP T (T.next p))), P.τ (wp T p) (κP T p)) ::ₘ 0 := by
  unfold segL; split_ifs <;> rfl

variable {P}

/-- **The cycle `Lcyc Q`** (`L_2(Q)`, and `L_1(Qᶜ)`). -/
noncomputable def Lcyc (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false)
    (h1 : 1 ≤ T.n) (Q : Finset T.Pos) : SCycle N where
  steps := (List.finRange (T.n + 1)).flatMap (segL P T Q)
  two_le := by
    have : T.n + 1 ≤ ((List.finRange (T.n + 1)).flatMap (segL P T Q)).length := by
      rw [List.length_flatMap]
      have : ∀ p, 1 ≤ (segL P T Q p).length := fun p ↦ by unfold segL; split_ifs <;> simp
      calc T.n + 1 = ((List.finRange (T.n + 1)).map fun _ ↦ 1).sum := by simp
        _ ≤ _ := List.sum_le_sum fun p _ ↦ this p
    omega
  nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p _ ↦ ?_, (List.nodup_finRange _).pairwise_of_forall_ne fun p _ q _ hpq ↦ ?_⟩
    · unfold segL; split_ifs
      · simpa using xc_ne_xe T hP hM0 p p
      · simp
    · intro x hx hx'
      have hmem : ∀ r, x ∈ (segL P T Q r).map Prod.fst →
          x = P.ν (δP T r) ∨ x = P.ν (wp T r, κP T r) := by
        intro r hr
        unfold segL at hr; split_ifs at hr <;> simp at hr <;> tauto
      rcases hmem p hx with rfl | rfl <;> rcases hmem q hx' with h | h
      · exact hpq (xc_inj T hP hM0 h)
      · exact xc_ne_xe T hP hM0 p q h
      · exact xc_ne_xe T hP hM0 q p h.symm
      · exact hpq (xe_inj T hP hM0 h)

variable (hP : WF F P) (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) (h1 : 1 ≤ T.n)

theorem Lcyc_edges (Q : Finset T.Pos) : (Lcyc T hP hM0 h1 Q).edges =
    ∑ p, (pathEdges (segL P T Q p) (P.ν (δP T (T.next p))) : SGraph N) := by
  simp only [SCycle.edges, Lcyc]
  rw [cycEdges_flatMap_finRange T.n (segL P T Q) (fun p ↦ P.ν (δP T p))
    (fun p z ↦ firstOr_segL P T Q p z)]
  rfl

include hP hM0 in
theorem ν_wα (p : T.Pos) : P.ν (wp T p, (αP T p).2) = P.ν (δP T p) := by
  rw [← αP_eta, αP_eq, ν_mate hcub hP hM0 (hZv (δP_mem T p))]

theorem ν_wδ (p : T.Pos) : P.ν (wp T p, (δP T (T.next p)).2) = P.ν (δP T (T.next p)) := by
  rw [← δP_next]

include hP hM0 in
/-- The triangle `T_{wp p}` is the union of `d_p` and `q_p`. -/
theorem seg_pair (Q : Finset T.Pos) (p : T.Pos) :
    (pathEdges (segL P T Q p) (P.ν (δP T (T.next p))) : SGraph N) +
      (pathEdges (segL P T Qᶜ p) (P.ν (δP T (T.next p))) : SGraph N) = tri P (wp T p) := by
  rw [tri_three P (wp T p) (ne_αδ T p), ν_wα T hP hM0, ν_wδ T, pathEdges_segL, pathEdges_segL]
  have hκ : -((αP T p).2 + (δP T (T.next p)).2) = κP T p := rfl
  rw [hκ]
  by_cases hp : p ∈ Q
  · simp only [hp, Finset.mem_compl, not_true_eq_false, ite_true, ite_false]
    simp only [← Multiset.singleton_add]
    abel
  · simp only [hp, Finset.mem_compl, not_false_eq_true, ite_true, ite_false]
    simp only [← Multiset.singleton_add]
    abel

include hP hM0 in
/-- `L_1(A)` and `L_2(A)` are edge-disjoint with union `⋃_{z ∈ Z} E(T_z)`. -/
theorem Lcyc_add_compl (Q : Finset T.Pos) :
    (Lcyc T hP hM0 h1 Q).edges + (Lcyc T hP hM0 h1 Qᶜ).edges = ∑ z ∈ Z, tri P z := by
  rw [Lcyc_edges, Lcyc_edges, ← Finset.sum_add_distrib]
  simp_rw [seg_pair T hP hM0]
  exact sum_pos T (tri P)

theorem sgn_segL (Q : Finset T.Pos) (p : T.Pos) :
    sgn (pathEdges (segL P T Q p) (P.ν (δP T (T.next p))) : SGraph N) =
      if p ∈ Q then P.τ (wp T p) (δP T (T.next p)).2 + P.τ (wp T p) (αP T p).2
      else P.τ (wp T p) (κP T p) := by
  rw [pathEdges_segL]
  split_ifs <;> simp [sgn]

/-- Moving the position `c` out of `Q` changes the parity of `Lcyc` by `z_{wp c}`. -/
theorem parity_Lcyc_erase (Q : Finset T.Pos) {c : T.Pos} (hc : c ∈ Q) :
    (Lcyc T hP hM0 h1 Q).parity = (Lcyc T hP hM0 h1 (Q.erase c)).parity + z P (wp T c) := by
  rw [← SCycle.sgn_edges, ← SCycle.sgn_edges, Lcyc_edges, Lcyc_edges, sgn_finset_sum, sgn_finset_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c), ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hrest : ∑ p ∈ Finset.univ.erase c,
      sgn (pathEdges (segL P T Q p) (P.ν (δP T (T.next p))) : SGraph N) =
      ∑ p ∈ Finset.univ.erase c,
        sgn (pathEdges (segL P T (Q.erase c) p) (P.ν (δP T (T.next p))) : SGraph N) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpc : p ≠ c := Finset.ne_of_mem_erase hp
    rw [sgn_segL, sgn_segL]
    simp only [Finset.mem_erase, hpc, ne_eq, not_false_eq_true, true_and]
  rw [hrest, sgn_segL, sgn_segL, ite_eq_left hc, ite_eq_right (Finset.notMem_erase c Q),
    z_three P (wp T c) (ne_αδ T c)]
  have hκ : -((αP T c).2 + (δP T (T.next c)).2) = κP T c := rfl
  rw [hκ]
  linear_combination (norm := f2norm)

omit h1 in
include hM0 in
/-- In an unmarked frame, `H = ⋃_{z ∈ Z} T_z ∪ ⋃_{u ∉ Z} T_u`. -/
theorem HH_split_Z {Y : Finset V} (hY : Y ⊆ F.vs) :
    HH F P = ∑ z ∈ Y, tri P z + ∑ u ∈ F.vs \ Y, tri P u := by
  have hb : ∀ v ∈ F.vs, block F P v = tri P v := fun v hv ↦ by
    simp only [block, hm_of_not_mk P (hM0 (v, 0) hv), hm_of_not_mk P (hM0 (v, 1) hv),
      hm_of_not_mk P (hM0 (v, 2) hv), add_zero]
  rw [HH, Finset.sum_congr rfl hb, add_comm, Finset.sum_sdiff hY]

end Pres

end GraphPuzzles.EvenCycles
