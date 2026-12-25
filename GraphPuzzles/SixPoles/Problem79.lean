module

public import GraphPuzzles.SixPoles.SixCycle
public import GraphPuzzles.SixPoles.HexPartition
public import GraphPuzzles.SixPoles.Steffen

@[expose] public section

/-!
# Problem 7.9 of Karabáš–Máčajová–Nedela–Škoviera

The problem is from *Cubic graphs with colouring defect 3*, Electron. J. Combin. 31 (2024),
P2.6.

Let `G` be a snark and `C` a six-cycle of `G` such that `G - V(C)` is `3`-edge-colourable, and
let `P_C` be the complementary pole of `C` (`C.ext`).

* Lemma inducedness (`chordless`): `C` has no chords.  For a cycle with chords, the finite check
  `chordOK_all` says that every boundary word of `P_C` is accepted by the cap `G[V(C)]`, or is
  accepted after a single Kempe switch; then `G` would be colourable.  This check replaces the
  hand analysis of Lemmas one-extra and inducedness (`4`-poles, `2`-poles and the observation
  of Chladný–Škoviera that a colourable cubic `4`-pole has two colour types, whose proof is the
  Kempe switch encoded in `switchGood`).
* Proposition induced-core (`exists_core_colouring`): `P_C` has a colouring with core word
  `aabbcc`.  Otherwise `Col(P_C) ⊆ 𝓔* ∪ 𝒰` by Lemma hex-partition, hence `Col(P_C) ⊆ 𝓔*` by
  Lemma elim-U0, which contradicts Theorem five-obstructions for `𝓔₁₃`.
* The core word gives the optimal `3`-array of Proposition induced-core (`isCore`,
  `isOptimalCore`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem fin2_eq_or_rev' (a : Fin 2) : a = 0 ∨ a = 1 := by
  revert a; decide

namespace SixCycle

section Glue

variable {H : LoopMultigraph V E} {C : SixCycle H} (hc : ∀ w, H.degree w = 3)
  (hl : ∀ e, H.endAt e 0 ≠ H.endAt e 1)
include hc hl

omit hc hl in
private theorem three_distinct : ∀ a b : Color, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
    a ≠ b ∧ a ≠ a + b ∧ b ≠ a + b := by
  decide

/-! ## Gluing a cap colouring to an exterior colouring -/

/-- If the cap accepts the boundary word of an exterior colouring, the graph is colourable. -/
theorem colourable_of_capOK {g : E → Color} (hg : (C.ext hc).IsColouring g)
    (hcap : capOK (C.chord hc) ((C.ext hc).bd g) = true) :
    ∃ col : E → Color, H.ProperOff ∅ col := by
  classical
  obtain ⟨y, z, hyx, hyμ, hval⟩ := capOK_spec (chord_involutive hc hl) hcap
  obtain ⟨hsum, _, hy0, hpz⟩ := capValid_spec hval
  let idx : V → Fin 6 := fun w ↦ if h : ∃ j, C.v j = w then h.choose else 0
  have hidx : ∀ j, idx (C.v j) = j := by
    intro j
    have h : ∃ j', C.v j' = C.v j := ⟨j, rfl⟩
    simp only [idx, dite_eq_left h]
    exact C.v_injective h.choose_spec
  let col : E → Color := fun e ↦
    if hm : ∃ m, C.h m = e then pz z y hm.choose
    else if e ∈ (C.ext hc).Es then g e else y (idx (H.endAt e 0))
  have col_h : ∀ m, col (C.h m) = pz z y m := by
    intro m
    have hm : ∃ m', C.h m' = C.h m := ⟨m, rfl⟩
    simp only [col, dite_eq_left hm]
    rw [C.h_injective hm.choose_spec]
  have not_h : ∀ e, e ∈ (C.ext hc).Es → ¬ ∃ m, C.h m = e := by
    rintro e he ⟨m, rfl⟩
    exact h_not_mem_Es hc m he
  have col_Es : ∀ e, e ∈ (C.ext hc).Es → col e = g e := by
    intro e he
    simp only [col, dite_eq_right (not_h e he), ite_eq_left he]
  have col_third : ∀ i, col (C.third hc i).1 = y i := by
    intro i
    have hn : ¬ ∃ m, C.h m = (C.third hc i).1 := by
      rintro ⟨m, hm⟩
      exact third_edge_ne hc i m hm.symm
    by_cases hi : C.chord hc i = i
    · have hE := (third_mem_Es_iff hc hl i).mpr hi
      rw [col_Es _ hE, ← bd_eq_third hc hl (g := g) hi, hyx i hi]
    · have hE : (C.third hc i).1 ∉ (C.ext hc).Es := fun h ↦ hi ((third_mem_Es_iff hc hl i).mp h)
      simp only [col, dite_eq_right hn, ite_eq_right hE]
      have hex : ∃ j, H.vertex (rv (C.third hc i)) = C.v j := by
        by_contra hne
        exact hi (chord_of_not hc hne)
      have hfar := chord_spec hc hex
      rcases fin2_eq_or_rev' (C.third hc i).2 with h0 | h0
      · have : H.endAt (C.third hc i).1 0 = C.v i := by
          rw [← h0]; exact third_vertex hc i
        rw [this, hidx]
      · have : H.endAt (C.third hc i).1 0 = C.v (C.chord hc i) := by
          rw [← hfar]
          change H.endAt _ 0 = H.endAt _ (Fin.rev (C.third hc i).2)
          rw [h0]; rfl
        rw [this, hidx, hyμ]
  refine ⟨col, fun e _ ↦ ?_, fun w _ h₁ h₂ _ _ heq ↦ ?_⟩
  · by_cases hm : ∃ m, C.h m = e
    · obtain ⟨m, rfl⟩ := hm
      rw [col_h]; exact hpz m
    · by_cases he : e ∈ (C.ext hc).Es
      · rw [col_Es e he]; exact hg.1 e he
      · simp only [col, dite_eq_right hm, ite_eq_right he]; exact hy0 _
  · by_cases hw : w ∈ C.vset
    · obtain ⟨i, rfl⟩ := C.mem_vset.mp hw
      have hcol : ∀ x : H.halfEdgesAt (C.v i),
          (x.1 = C.fwd i ∧ col x.1.1 = pz z y i) ∨ (x.1 = C.bwd i ∧ col x.1.1 = pz z y (i - 1)) ∨
            (x.1 = C.third hc i ∧ col x.1.1 = y i) := by
        intro x
        rcases half_cases hc x.2 with h | h | h
        · exact Or.inl ⟨h, by rw [h]; exact col_h i⟩
        · exact Or.inr (Or.inl ⟨h, by rw [h]; exact col_h (i - 1)⟩)
        · exact Or.inr (Or.inr ⟨h, by rw [h]; exact col_third i⟩)
      have hstep := pz_step (z := z) hsum i
      obtain ⟨d1, d2, d3⟩ := three_distinct (pz z y (i - 1)) (y i) (hpz _) (hy0 i)
        (by rw [← hstep]; exact hpz i)
      rw [← hstep] at d2 d3
      rcases hcol h₁ with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;>
        rcases hcol h₂ with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;>
        rw [c1, c2] at heq <;>
        first
        | exact Subtype.ext (e1.trans e2.symm)
        | exact absurd heq d1 | exact absurd heq.symm d1
        | exact absurd heq d2 | exact absurd heq.symm d2
        | exact absurd heq d3 | exact absurd heq.symm d3
    · have hin : w ∈ (C.ext hc).inner := (mem_ext_inner hc).mpr hw
      have hin1 : H.vertex h₁.1 ∈ (C.ext hc).inner := by rw [h₁.2]; exact hin
      have hin2 : H.vertex h₂.1 ∈ (C.ext hc).inner := by rw [h₂.2]; exact hin
      have h1 : h₁.1.1 ∈ (C.ext hc).Es := (C.ext hc).inner_closed h₁.1 hin1
      have h2 : h₂.1.1 ∈ (C.ext hc).Es := (C.ext hc).inner_closed h₂.1 hin2
      rw [col_Es _ h1, col_Es _ h2] at heq
      exact Subtype.ext (hg.2.2 h₁.1 h₂.1 hin1 (h₂.2.trans h₁.2.symm) heq)

/-! ## Lemma inducedness and Proposition induced-core -/

private theorem wsum_bd {g : E → Color} (hg : (C.ext hc).IsColouring g) :
    wsum ((C.ext hc).bd g) = 0 := by
  rw [wsum_eq_sum]; exact hg.sum_bd

/-- **Lemma inducedness.**  A six-cycle `C` of a non-colourable cubic graph with `G - V(C)`
colourable has no chords. -/
theorem chordless (hn : ¬ ∃ col : E → Color, H.ProperOff ∅ col)
    (hext : ∃ g₀, H.ProperOff C.vset g₀) : ∀ i, C.chord hc i = i := by
  classical
  by_contra hid
  obtain ⟨g₀, hg₀⟩ := exists_ext_colouring hc hext.choose_spec
  have hμ : C.chord hc ∈ invList := mem_invList _ (chord_involutive hc hl)
  have hid' : isId (C.chord hc) = false := by
    by_contra h
    rw [Bool.not_eq_false, isId_iff] at h
    exact hid h
  rcases chordOK_spec hμ hid' (bd_eq_zero_iff hc hl hg₀) (wsum_bd hc hl hg₀) with
    hcap | ⟨γ, hγmem, hsw⟩
  · exact hn (colourable_of_capOK hc hl hg₀ hcap)
  · have hγ : γ ≠ 0 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hγmem
      rcases hγmem with rfl | rfl | rfl <;> decide
    obtain ⟨t, ht, hgood⟩ := switchGood_spec hsw (mem_invList _ (Pole.pairing_involutive hg₀ hγ))
      (Pole.compat_pairing hg₀ hγ)
    have hA : ∀ s ∈ ({t, (C.ext hc).pairing g₀ γ t} : Finset (Fin 6)),
        (C.ext hc).pairing g₀ γ s ∈ ({t, (C.ext hc).pairing g₀ γ t} : Finset (Fin 6)) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl
      · right; rfl
      · left; exact Pole.pairing_involutive hg₀ hγ t
    rw [← Pole.bd_switch hg₀ hγ hA, good_of_not_id hid'] at hgood
    exact hn (colourable_of_capOK hc hl (hg₀.switch hγ _) hgood)

/-- **Proposition induced-core**, colouring form.  Some colouring of the complementary pole of
a non-removable six-cycle of a non-colourable cubic graph has a core word, and the cycle has no
chords. -/
theorem exists_core_colouring (hn : ¬ ∃ col : E → Color, H.ProperOff ∅ col)
    (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    ∃ g, (C.ext hc).IsColouring g ∧ (∀ i, C.chord hc i = i) ∧ isK ((C.ext hc).bd g) = true := by
  classical
  have hid := chordless hc hl hn hext
  by_contra hK
  obtain ⟨g₀, hg₀⟩ := exists_ext_colouring hc hext.choose_spec
  have hall : (C.ext hc).AllLive := fun i ↦ (live_iff hc hl i).mpr (hid i)
  have hsub : (C.ext hc).Col ⊆ Estar ∪ Uset := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := (C.ext hc).mem_Col.mp hy
    obtain ⟨h1, h2⟩ := hex_partition ((C.ext hc).admissible_bd hall hg)
    refine mem_estar_or_uset (fun h ↦ hn ?_) (fun h ↦ hK ⟨g, hg, hid, h2.mpr h⟩)
    exact colourable_of_capOK hc hl hg (by rw [capOK_of_id hid]; exact h1.mpr h)
  exact (C.ext hc).not_isColouring_of_Estar hall ((C.ext hc).elim_U0 hall hsub) g₀ hg₀

end Glue

/-! ## Renumbering the ends of the cycle edges -/

section Relabel

variable {H : LoopMultigraph V E} (C : SixCycle H)

open Classical in
/-- Renumber the ends of the cycle edges so that `h i` runs from `v i` to `v (i + 1)`. -/
noncomputable def cycEnds (e : E) : Fin 2 ≃ Fin 2 :=
  if ∃ m, C.h m = e ∧ C.o m = 1 then Equiv.swap 0 1 else Equiv.refl _

theorem cycEnds_h (m : Fin 6) :
    C.cycEnds (C.h m) 0 = C.o m ∧ C.cycEnds (C.h m) 1 = Fin.rev (C.o m) := by
  rcases fin2_eq_or_rev' (C.o m) with h | h
  · have hn : ¬ ∃ m', C.h m' = C.h m ∧ C.o m' = 1 := by
      rintro ⟨m', hm', ho⟩
      rw [C.h_injective hm', h] at ho
      exact absurd ho (by decide)
    simp only [cycEnds, ite_eq_right hn, h]
    decide
  · have hy : ∃ m', C.h m' = C.h m ∧ C.o m' = 1 := ⟨m, rfl, h⟩
    simp only [cycEnds, ite_eq_left hy, h]
    decide

theorem cycEnds_of_not {e : E} (he : ∀ m, C.h m ≠ e) : C.cycEnds e = Equiv.refl _ := by
  have hn : ¬ ∃ m, C.h m = e ∧ C.o m = 1 := fun ⟨m, hm, _⟩ ↦ he m hm
  simp only [cycEnds, ite_eq_right hn]

end Relabel

/-! ## The core hexagon -/

variable {H : LoopMultigraph V E} {C : SixCycle H} (hc : ∀ w, H.degree w = 3)
  (hl : ∀ e, H.endAt e 0 ≠ H.endAt e 1)

theorem injective_vec3 {p q r : Color} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Function.Injective ![p, q, r] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

theorem isK_spec {x : Word 6} (h : isK x = true) :
    ∃ r : Fin 6, ∃ c : Fin 3 → Color, Function.Injective c ∧ ∀ i, x i = c (hexWord (i + r)) := by
  simp only [isK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, e01⟩, e23⟩, e45⟩, d02⟩, d04⟩, d24⟩ |
    ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, e50⟩, e12⟩, e34⟩, d51⟩, d53⟩, d13⟩
  · refine ⟨0, ![x 0, x 2, x 4], injective_vec3 d02 d04 d24, fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact e01.symm
    · rfl
    · exact e23.symm
    · rfl
    · exact e45.symm
  · rw [e50] at d51 d53
    refine ⟨1, ![x 0, x 1, x 3], injective_vec3 d51 d53 d13, fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · rfl
    · exact e12.symm
    · rfl
    · exact e34.symm
    · exact e50

include hc hl

variable (C) in
/-- A chordless six-cycle, as an induced hexagon of the renumbered graph. -/
noncomputable def hexagon (hno : ∀ i, C.chord hc i = i) : (H.relabelEnds C.cycEnds).Hexagon where
  v := C.v
  h := C.h
  spoke i := (C.third hc i).1
  side i := (C.third hc i).2
  v_injective := C.v_injective
  h_end0 i := by
    change H.endAt (C.h i) (C.cycEnds (C.h i) 0) = C.v i
    rw [(C.cycEnds_h i).1]
    exact C.h_start i
  h_end1 i := by
    change H.endAt (C.h i) (C.cycEnds (C.h i) 1) = C.v (i + 1)
    rw [(C.cycEnds_h i).2]
    exact C.h_finish i
  spoke_end i := by
    change H.endAt _ (C.cycEnds _ _) = _
    rw [C.cycEnds_of_not fun m hm ↦ third_edge_ne hc i m hm.symm]
    exact third_vertex hc i
  spoke_far i j := by
    change H.endAt _ (C.cycEnds _ _) ≠ _
    rw [C.cycEnds_of_not fun m hm ↦ third_edge_ne hc i m hm.symm]
    intro h
    apply (chord_eq_self_iff hc hl i).mp (hno i)
    change H.endAt (C.third hc i).1 (Fin.rev (C.third hc i).2) ∈ C.vset
    rw [show H.endAt (C.third hc i).1 (Fin.rev (C.third hc i).2) = C.v j from h]
    exact C.v_mem_vset j

theorem hexagon_v (hno : ∀ i, C.chord hc i = i) : (C.hexagon hc hl hno).v = C.v := rfl

theorem hexagon_h (hno : ∀ i, C.chord hc i = i) : (C.hexagon hc hl hno).h = C.h := rfl

/-- Without chords, every edge with both ends on the cycle is a cycle edge. -/
theorem induced_of_chord (hno : ∀ i, C.chord hc i = i) {e : E}
    (he : ∀ k, H.endAt e k ∈ C.vset) : ∃ m, C.h m = e := by
  rcases edge_cases hc he with h | ⟨i, _, hi⟩
  · exact h
  · exact absurd hi ((chord_eq_self_iff hc hl i).mp (hno i))

/-- An exterior colouring with a core word is an `ExteriorColoring` of the hexagon. -/
theorem exteriorColoring_of_isK (hno : ∀ i, C.chord hc i = i) {g : E → Color}
    (hg : (C.ext hc).IsColouring g) (hk : isK ((C.ext hc).bd g) = true) :
    Nonempty (C.hexagon hc hl hno).ExteriorColoring := by
  obtain ⟨r, c, hcinj, hrc⟩ := isK_spec hk
  have hnh : ∀ e, (∀ i, e ≠ (C.hexagon hc hl hno).h i) → e ∈ (C.ext hc).Es := by
    intro e he
    by_contra hE
    have hall : ∀ k, H.endAt e k ∈ C.vset := by
      intro k
      by_contra hk'
      exact hE ((mem_ext_Es hc).mpr ⟨k, hk'⟩)
    obtain ⟨m, hm⟩ := induced_of_chord hc hl hno hall
    exact he m hm.symm
  have hvert : ∀ w (x : (H.relabelEnds C.cycEnds).halfEdgesAt w),
      (∀ i, x.1.1 ≠ (C.hexagon hc hl hno).h i) → H.vertex x.1 = w := by
    intro w x hx
    have h := x.2
    change H.endAt x.1.1 (C.cycEnds x.1.1 x.1.2) = w at h
    rwa [C.cycEnds_of_not fun m hm ↦ hx m hm.symm] at h
  refine ⟨{
    color := g
    r := r
    c := fun a ↦ c a
    c_injective := hcinj
    nonzero := fun e he ↦ hg.1 e (hnh e he)
    injective_at := ?_
    spoke_color := ?_ }⟩
  · intro w x y hx hy hxy
    have hxw := hvert w x hx
    have hyw := hvert w y hy
    by_cases hw : w ∈ C.vset
    · obtain ⟨i, rfl⟩ := C.mem_vset.mp hw
      have h1 := eq_third_of_not_h hc hxw fun m hm ↦ hx m hm
      have h2 := eq_third_of_not_h hc hyw fun m hm ↦ hy m hm
      exact Subtype.ext (h1.trans h2.symm)
    · have hin : H.vertex x.1 ∈ (C.ext hc).inner := by rw [hxw]; exact (mem_ext_inner hc).mpr hw
      exact Subtype.ext (hg.2.2 x.1 y.1 hin (hyw.trans hxw.symm) hxy)
  · intro i
    change g (C.third hc i).1 = c (hexWord (i + r))
    rw [← bd_eq_third hc hl (g := g) (hno i)]
    exact hrc i

omit hc hl in
/-- **Problem 7.9 of Karabáš–Máčajová–Nedela–Škoviera.**  A six-cycle `C` of a snark such that
`G - V(C)` is `3`-edge-colourable is induced, and it is a core hexagon: after renumbering the
ends of its edges it is a `Hexagon` with an exterior colouring of spoke word `aabbcc`. -/
theorem isCore (hs : H.IsSnark) (C : SixCycle H) (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    (∀ e, (∀ k, H.endAt e k ∈ C.vset) → ∃ m, C.h m = e) ∧
    ∃ X : (H.relabelEnds C.cycEnds).Hexagon, X.v = C.v ∧ X.h = C.h ∧
      Nonempty X.ExteriorColoring := by
  obtain ⟨g, hg, hno, hk⟩ := exists_core_colouring hs.cubic hs.loopless hs.notColourable hext
  exact ⟨fun e he ↦ induced_of_chord hs.cubic hs.loopless hno he,
    C.hexagon hs.cubic hs.loopless hno, rfl, rfl,
    exteriorColoring_of_isK hs.cubic hs.loopless hno hg hk⟩

omit hc hl in
/-- Perfect matchings do not depend on the numbering of edge ends. -/
theorem isPerfectMatching_relabelEnds {ends : E → (Fin 2 ≃ Fin 2)} {F : Finset E}
    (h : (H.relabelEnds ends).IsPerfectMatching F) : H.IsPerfectMatching F := by
  intro w
  have := (H.relabelEndsIso ends).degreeIn_mapEdges F w
  rw [← this]
  have hF : (H.relabelEndsIso ends).mapEdges F = F := by
    ext e
    simp [EndpointIso.mapEdges, relabelEndsIso]
  rw [hF]
  exact h w

omit hc hl in
/-- The optimal `3`-array of Proposition induced-core: it leaves exactly three (alternate) edges
of `C` uncovered, and its core is `C`. -/
theorem exists_coreTriple (hs : H.IsSnark) (C : SixCycle H)
    (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    ∃ M : H.MatchingTriple, M.uncovered.card = 3 ∧ M.core = Finset.univ.image C.h := by
  obtain ⟨_, X, _, hXh, ⟨g⟩⟩ := C.isCore hs hext
  have hc' : ∀ w, (H.relabelEnds C.cycEnds).degree w = 3 := fun w ↦
    ((H.relabelEndsIso C.cycEnds).degree_eq w).trans (hs.cubic w)
  let M' := g.matchingTriple hc'
  let M : H.MatchingTriple :=
    ⟨M'.matching, fun i ↦ isPerfectMatching_relabelEnds (M'.perfect i)⟩
  refine ⟨M, g.matchingTriple_uncovered_card hc', ?_⟩
  have := g.matchingTriple_core hc'
  change M'.core = _
  rw [this]
  ext e
  simp [Hexagon.mem_edgeSet, hXh]

omit hc hl in
/-- **Theorem problem79.**  Let `G` be a snark and `C` a six-cycle of `G` such that `G - V(C)` is
`3`-edge-colourable.  Then `G` has colouring defect `3`, `C` is induced, and `C` is a core
hexagon: the core of an optimal `3`-array, which leaves exactly three edges uncovered. -/
theorem problem79 (hs : H.IsSnark) (C : SixCycle H) (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    H.HasColoringDefect 3 ∧ (∀ e, (∀ k, H.endAt e k ∈ C.vset) → ∃ m, C.h m = e) ∧
      ∃ M : H.MatchingTriple, M.IsOptimal ∧ M.uncovered.card = 3 ∧
        M.core = Finset.univ.image C.h := by
  obtain ⟨M, hu, hcore⟩ := C.exists_coreTriple hs hext
  obtain ⟨ho, hd⟩ := hasColoringDefect_three hs.cubic hs.loopless hs.notColourable hu
  exact ⟨hd, (C.isCore hs hext).1, M, ho, hu, hcore⟩

omit hc hl in
/-- **Problem 7.9, defect form** (the question as posed).  In a snark of colouring defect `3`,
every six-cycle `C` with `G - V(C)` colourable is the core of an optimal `3`-array. -/
theorem isOptimalCore (hs : H.IsSnark) (C : SixCycle H) (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    ∃ M : H.MatchingTriple, M.IsOptimal ∧ M.uncovered.card = 3 ∧
      M.core = Finset.univ.image C.h :=
  (C.problem79 hs hext).2.2

end SixCycle

end SixPoles
end GraphPuzzles
