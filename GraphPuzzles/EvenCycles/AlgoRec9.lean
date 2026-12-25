module

public import GraphPuzzles.EvenCycles.AlgoRec8

@[expose] public section

/-!
# Theorem 1.3 (b) from the case steps

A subdivision `H = subdivide (lineGraph G) ℓ` with `|E(H)| = ∑ ℓ` even is given by the lengths
`lens` (the length of the edge with code `3v + i` at position `3v + i`). The program `subdivT`
reduces the lengths mod `2` to signs, runs `signingT` (Theorem 1.3 (a)), and expands every
circuit of `L(G)` into the edges of its paths; an edge `⟨x, j⟩` of `H` is the pair
`(code of x, j)` (`decodeH`). Since `σ(C) = ∑_{x ∈ C} ℓ x mod 2`, the expanded circuits are
even (the reduction in the proof of Theorem 1.3 (b) in §7).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles GraphPuzzles.EvenCycles LoopMultigraph Pres Timed

open scoped BigOperators

/-! ### The expansion program -/

/-- The codes of the edges of the path of the edge with code `c`. -/
def pathCodes (lens : List ℕ) (c : ℕ) : List (ℕ × ℕ) :=
  (List.range (lens.getD c 0)).map fun j => (c, j)

/-- **Expanding the cycles.** For every code: read its length (`|lens| + 1`) and write the
codes of its path (`ℓ + 1`). -/
def expandT (lens : List ℕ) (out : List (List ℕ)) : Timed (List (List (ℕ × ℕ))) :=
  charge ((out.map fun cs => (cs.map fun c => lens.length + lens.getD c 0 + 2).sum + 1).sum + 1)
    (out.map fun cs => cs.flatMap (pathCodes lens))

/-- **The program of Theorem 1.3 (b).** Input: `es = encode G`, `n`, and the lengths `lens`.
Output: the cycles of `H`, each as the list of the codes `(code of x, j)` of its edges. -/
def subdivT (S : Steps) (es : List (ℕ × ℕ)) (n : ℕ) (lens : List ℕ) :
    Timed (List (List (ℕ × ℕ))) := do
  let sl ← tmap (fun l => charge 1 ((l : ℕ) : F₂)) lens
  let out ← signingT S es n sl
  expandT lens out

theorem getD_le_sum : ∀ (l : List ℕ) (c : ℕ), l.getD c 0 ≤ l.sum
  | [], _ => by simp
  | a :: l, 0 => by simp
  | a :: l, c + 1 => by
    have := getD_le_sum l c
    simp only [List.getD_cons_succ, List.sum_cons]
    omega

theorem cost_expandT_le (lens : List ℕ) (out : List (List ℕ)) :
    (expandT lens out).cost ≤
      (out.map List.length).sum * (lens.length + lens.sum + 2) + out.length + 1 := by
  unfold expandT
  rw [cost_charge]
  have : ∀ L : List (List ℕ),
      (L.map fun cs => (cs.map fun c => lens.length + lens.getD c 0 + 2).sum + 1).sum ≤
        (L.map List.length).sum * (lens.length + lens.sum + 2) + L.length := by
    intro L
    induction L with
    | nil => simp
    | cons cs L ih =>
      have hcs : (cs.map fun c => lens.length + lens.getD c 0 + 2).sum ≤
          cs.length * (lens.length + lens.sum + 2) := by
        clear ih
        induction cs with
        | nil => simp
        | cons c cs ih' =>
          have := getD_le_sum lens c
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have := this out
  omega

/-! ### Encoding the lengths -/

variable {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)
  (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)

/-- **The input encoding of the lengths**: the length of `lEdgeC v i` at position `3v + i`. -/
noncomputable def lenList (ℓ : LEdge G → ℕ) : List ℕ :=
  (List.finRange n).flatMap fun v => [ℓ (lEdgeC G hcub v 0), ℓ (lEdgeC G hcub v 1),
    ℓ (lEdgeC G hcub v 2)]

theorem signList_len (ℓ : LEdge G → ℕ) :
    (lenList G hcub ℓ).map (fun l => ((l : ℕ) : F₂)) = signList G hcub fun x => ((ℓ x : ℕ) : F₂) := by
  simp [signList, lenList, List.map_flatMap]

theorem getD_lenList (ℓ : LEdge G → ℕ) (v : Fin n) (i : Fin 3) :
    (lenList G hcub ℓ).getD (3 * v + i) 0 = ℓ (lEdgeC G hcub v i) := by
  unfold lenList
  rw [getD_flatMap_three _ _ _ _ _ v (by simp) i i.2]
  simp only [List.getElem_finRange]
  fin_cases i <;> rfl

theorem getD_lenList_of_codeL (ℓ : LEdge G → ℕ) {c : ℕ} {x : LEdge G}
    (h : codeL G hcub c = some x) : (lenList G hcub ℓ).getD c 0 = ℓ x := by
  unfold codeL at h
  split_ifs at h with hc
  rw [← Option.some.inj h, ← getD_lenList G hcub ℓ]
  congr 1
  simp only
  omega

theorem length_lenList (ℓ : LEdge G → ℕ) : (lenList G hcub ℓ).length = 3 * n := by
  simp [lenList]; ring

theorem sum_lenList (ℓ : LEdge G → ℕ) : (lenList G hcub ℓ).sum = ∑ x, ℓ x := by
  rw [← Fintype.sum_bijective _ (lEdgeC_bijective G hcub) _ _ (fun _ => rfl), Fintype.sum_prod_type,
    Fin.sum_univ_def, lenList]
  induction (List.finRange n) with
  | nil => rfl
  | cons v L ih =>
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
    simp [Fin.sum_univ_three, add_assoc]

theorem length_le_sum_of_pos : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum
  | [], _ => le_rfl
  | a :: l, h => by
    have := h a (by simp)
    have := length_le_sum_of_pos l fun b hb => h b (by simp [hb])
    simp only [List.length_cons, List.sum_cons]
    omega

include hcub in
theorem length_le_sum_lenList (ℓ : LEdge G → ℕ) (hℓ : ∀ x, 1 ≤ ℓ x) :
    3 * n ≤ ∑ x, ℓ x := by
  rw [← sum_lenList G hcub ℓ, ← length_lenList G hcub ℓ]
  have : ∀ l ∈ lenList G hcub ℓ, 1 ≤ l := by
    intro l hl
    simp only [lenList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
    obtain ⟨v, -, h | h | h⟩ := hl <;> rw [h] <;> exact hℓ _
  exact length_le_sum_of_pos _ this

/-! ### Decoding the expanded cycles -/

/-- **Decoding an output cycle of `H`**: the pair `(c, j)` is the edge `⟨x, j⟩`, `x` the edge
of `L(G)` with code `c`. -/
noncomputable def decodeH (ℓ : LEdge G → ℕ) (ps : List (ℕ × ℕ)) :
    Finset (Σ x : LEdge G, Fin (ℓ x)) :=
  (ps.filterMap fun p => (codeL G hcub p.1).bind fun x =>
    if h : p.2 < ℓ x then some ⟨x, ⟨p.2, h⟩⟩ else none).toFinset

theorem decodeH_expand (ℓ : LEdge G → ℕ) (cs : List ℕ) :
    decodeH G hcub ℓ (cs.flatMap (pathCodes (lenList G hcub ℓ))) =
      expandC ℓ (decodeL G hcub cs) := by
  ext ⟨x, j⟩
  simp only [decodeH, decodeL, List.mem_toFinset, List.mem_filterMap, List.mem_flatMap,
    pathCodes, List.mem_map, List.mem_range, mem_expandC]
  constructor
  · rintro ⟨p, ⟨c, hc, j', hj', rfl⟩, h⟩
    cases hx : codeL G hcub c with
    | none => simp [hx] at h
    | some y =>
      simp only [hx, Option.bind_some] at h
      split_ifs at h with hy
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
      exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    refine ⟨(c, j.val), ⟨c, hc, j.val, ?_, rfl⟩, ?_⟩
    · rw [getD_lenList_of_codeL G hcub ℓ hx]; exact j.2
    · simp only [hx, Option.bind_some, dite_eq_left j.2]

/-! ### The size of the output of `signingT` -/

theorem length_le_sum_of_one_le {α : Type*} :
    ∀ L : List (List α), (∀ l ∈ L, 1 ≤ l.length) → L.length ≤ (L.map List.length).sum
  | [], _ => le_rfl
  | l :: L, h => by
    have := h l (by simp)
    have := length_le_sum_of_one_le L fun l' hl' => h l' (by simp [hl'])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem one_le_of_forall₂ {f : PEnt → SEdge ℕ} : ∀ {Ps : List (List PEnt)} {ls : List (List (ℕ × F₂))},
    List.Forall₂ (fun ps l => ps.map f = cycEdges l) Ps ls → (∀ l ∈ ls, 1 ≤ l.length) →
      ∀ ps ∈ Ps, 1 ≤ ps.length
  | [], [], _, _ => by simp
  | ps :: Ps, l :: ls, List.Forall₂.cons h hF, hl => by
    intro ps' hps'
    rcases List.mem_cons.mp hps' with rfl | hps'
    · have := congrArg List.length h
      rw [List.length_map, length_cycEdges] at this
      have := hl l (by simp); omega
    · exact one_le_of_forall₂ hF (fun l' hl' => hl l' (by simp [hl'])) ps' hps'

include hloop in
theorem size_signingT {S : Steps} {C k : ℕ} (hS : StepsOK S C k)
    (hcon : G.IsConnected) (hbr : G.IsBridgeless) (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) :
    ((signingT S (encode G) n (signList G hcub σ)).val.map List.length).sum ≤ 3 * n ∧
      (signingT S (encode G) n (signList G hcub σ)).val.length ≤ 3 * n := by
  by_cases hn : n = 0
  · simp [signingT, hn]
  have hI := val_initT G hcub (n := n) (signList G hcub σ)
  have hvalid := validI_instC G hcub hloop (Nat.pos_of_ne_zero hn) hcon hbr σ hσ
  obtain ⟨hgood, -⟩ := solveI_spec hS _ hvalid
  set I := instC G hcub (signList G hcub σ)
  have hval : (signingT S (encode G) n (signList G hcub σ)).val =
      (labelAll (poolOf I) (solveI S I).val).1.map (List.map Prod.fst) := by
    simp only [signingT, ite_eq_right hn, val_bind, hI, labelRecT, val_charge, I]
  rw [hval]
  obtain ⟨cs, hcs, hdec, -⟩ := hgood
  have hpool : (((poolOf I).map poolEdge : List _) : Multiset (SEdge ℕ)) = HHI I :=
    pool_eq_HHI (frameOK_instC G hcub hloop _) (mkI_instC G hcub _)
  have hsum : (((solveI S I).val).map fun l => (cycEdges l : Multiset (SEdge ℕ))).sum = HHI I := by
    rw [← hcs, List.map_map]; exact hdec
  obtain ⟨hF, hperm⟩ := labelAll_spec _ (poolOf I) (by rw [hsum, hpool])
  have hlenP : (poolOf I).length = 3 * n := by
    have : ∀ L : List VR, (L.flatMap VR.pool).length = 3 * L.length := by
      intro L; induction L with
      | nil => rfl
      | cons r L ih => rw [List.flatMap_cons, List.length_append, ih]; simp [VR.pool]; ring
    rw [poolOf, this, length_instC]
  have h1 : (((labelAll (poolOf I) (solveI S I).val).1.map (List.map Prod.fst)).map
      List.length).sum = (labelAll (poolOf I) (solveI S I).val).1.flatten.length := by
    rw [List.length_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ps _
    simp
  have h2 := hperm.length_eq
  rw [List.length_append] at h2
  -- every cycle has an edge
  have hlo : ∀ l ∈ (solveI S I).val, 1 ≤ l.length := by
    intro l hl
    rw [← hcs] at hl
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
    have := c.two_le; omega
  have h3 := one_le_of_forall₂ hF hlo
  have h4 := length_le_sum_of_one_le _ h3
  refine ⟨by rw [h1]; omega, ?_⟩
  rw [List.length_map]
  rw [List.length_flatten] at h2
  omega

/-! ### Theorem 1.3 (b) -/

include hloop in
/-- **Theorem 1.3 (b) from the case steps.** For every set of case steps satisfying `StepsOK`
and lengths `ℓ ≥ 1` with `∑ ℓ` even, the program `subdivT` outputs the circuits (as lists of
edge codes, decoded by `decodeH`) of a partition of the edges of `H = subdivide (lineGraph G) ℓ`
into circuits of even length, in at most `(2C + 6) (20 (|E(H)| + 1))^(k+3)` steps. -/
theorem subdivision_of_steps {S : Steps} {C k : ℕ} (hS : StepsOK S C k)
    (hcon : G.IsConnected) (hbr : G.IsBridgeless) (ℓ : LEdge G → ℕ) (hℓ : ∀ x, 1 ≤ ℓ x)
    (hev : Even (∑ x, ℓ x)) :
    (∃ D : (subdivide (lineGraph G) ℓ).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (subdivT S (encode G) n (lenList G hcub ℓ)).val.map (decodeH G hcub ℓ) ∧
        ∀ C ∈ D.circuits, Even C.edges.card) ∧
      (subdivT S (encode G) n (lenList G hcub ℓ)).cost ≤
        (2 * C + 6) * (20 * (∑ x, ℓ x + 1)) ^ (k + 3) := by
  set σ : LEdge G → F₂ := fun x => ((ℓ x : ℕ) : F₂) with hσdef
  have hσ : ∑ q, σ q = 0 := by
    rw [hσdef, ← Nat.cast_sum]; exact (ZMod.natCast_eq_zero_iff_even).mpr hev
  have hsl : (tmap (fun l => charge 1 ((l : ℕ) : F₂)) (lenList G hcub ℓ)).val =
      signList G hcub σ := by
    rw [val_tmap]; simp only [val_charge]; exact signList_len G hcub ℓ
  obtain ⟨⟨D₀, hD₀, hev₀⟩, hcost₀⟩ := signing_of_steps G hcub hloop hS hcon hbr σ hσ
  obtain ⟨hsz1, hsz2⟩ := size_signingT G hcub hloop hS hcon hbr σ hσ
  set out := (signingT S (encode G) n (signList G hcub σ)).val with hout
  have hval : (subdivT S (encode G) n (lenList G hcub ℓ)).val =
      out.map fun cs => cs.flatMap (pathCodes (lenList G hcub ℓ)) := by
    simp only [subdivT, val_bind, hsl, expandT, val_charge, out]
  obtain ⟨D, hD⟩ := decomposition_expand (lineGraph G) ℓ hℓ D₀
  refine ⟨⟨D, ?_, ?_⟩, ?_⟩
  · rw [hD, hval, List.map_map]
    have : D₀.circuits.map (fun C => expandC ℓ C.edges) =
        (D₀.circuits.map (·.edges)).map (expandC ℓ) := by rw [List.map_map]; rfl
    rw [this, hD₀, List.map_map]
    apply List.map_congr_left
    intro cs _
    simp only [Function.comp_apply, decodeH_expand]
  · intro C' hC'
    have hmem : C'.edges ∈ D.circuits.map (·.edges) := List.mem_map_of_mem hC'
    rw [hD] at hmem
    obtain ⟨C₀, hC₀, he⟩ := List.mem_map.mp hmem
    rw [← he, card_expandC]
    have := hev₀ C₀ hC₀
    rw [hσdef, ← Nat.cast_sum] at this
    exact (ZMod.natCast_eq_zero_iff_even).mp this
  · have hcE : (subdivT S (encode G) n (lenList G hcub ℓ)).cost =
        (tmap (fun l => charge 1 ((l : ℕ) : F₂)) (lenList G hcub ℓ)).cost +
          ((signingT S (encode G) n (signList G hcub σ)).cost +
            (expandT (lenList G hcub ℓ) out).cost) := by
      simp only [subdivT, cost_bind, hsl, out]
    have h1 := cost_tmap_le (fun l => charge 1 ((l : ℕ) : F₂)) 1 (lenList G hcub ℓ)
      (fun _ _ => le_rfl)
    have h3 := cost_expandT_le (lenList G hcub ℓ) out
    rw [length_lenList] at h1 h3
    rw [sum_lenList] at h3
    have hM := length_le_sum_lenList G hcub ℓ hℓ
    set M := ∑ x, ℓ x
    have hpow : (20 * (n + 1)) ^ (k + 3) ≤ (20 * (M + 1)) ^ (k + 3) :=
      Nat.pow_le_pow_left (by omega) _
    have hpow' := Nat.mul_le_mul_left (2 * C + 5) hpow
    have hsq : M * (2 * M + 2) + 5 * M + 1 ≤ (20 * (M + 1)) ^ (k + 3) := by
      have h2 : (20 * (M + 1)) ^ 2 ≤ (20 * (M + 1)) ^ (k + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hprod : (out.map List.length).sum * (3 * n + M + 2) ≤ M * (2 * M + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have : (2 * C + 6) * (20 * (M + 1)) ^ (k + 3) =
        (2 * C + 5) * (20 * (M + 1)) ^ (k + 3) + (20 * (M + 1)) ^ (k + 3) := by ring
    rw [hcE]
    omega

end GraphPuzzles.EvenCycles.Algo
