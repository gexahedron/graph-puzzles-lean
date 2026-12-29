module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.RemovableCircuits.PathBasic
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 2.3 (c): cyclically 5-edge-connected displays

`modelCyc5Statement`: a cyclically 5-edge-connected model display has length at least five and
no nontrivial common interval.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Cyc

open LoopMultigraph SignedFlowSix RemovableCircuits RemovableCircuits.Path

variable {n : ℕ}

/-- The position `k` modulo `n`. -/
def ps (hn : 0 < n) (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩

theorem rot_ps (hn : 0 < n) (k : ℕ) : finRotate n (ps hn k) = ps hn (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : k % (m + 1) < m + 1 := Nat.mod_lt _ hn
  apply Fin.ext
  change (finRotate (m + 1) ⟨k % (m + 1), hk⟩).val = (k + 1) % (m + 1)
  rw [← Nat.mod_add_mod]
  rcases Nat.lt_or_ge (k % (m + 1)) m with h | h
  · rw [finRotate_of_lt h]
    exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ h)).symm
  · have e : k % (m + 1) = m := by omega
    simp only [e, finRotate_last', Nat.mod_self]

theorem ps_inj (hn : 0 < n) (r : ℕ) {k l : ℕ} (hk : k < n) (hl : l < n) :
    ps hn (r + k) = ps hn (r + l) ↔ k = l := by
  constructor
  · intro h
    have h1 : (r + k) % n = (r + l) % n := congrArg Fin.val h
    have h2 : k % n = l % n := Nat.ModEq.add_left_cancel' r h1
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h2
  · rintro rfl
    rfl

theorem ps_surj (hn : 0 < n) (r : ℕ) (j : Fin n) : ∃ k < n, j = ps hn (r + k) := by
  have hinj : Function.Injective fun k : Fin n ↦ ps hn (r + k.1) := fun k l h ↦
    Fin.ext ((ps_inj hn r k.2 l.2).1 h)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj j
  exact ⟨k.1, k.2, hk.symm⟩

/-- The positions `r, …, r + m - 1` form the set given by `P`. -/
def Arc (hn : 0 < n) (P : Fin n → Prop) (r m : ℕ) : Prop :=
  ∀ j, P j ↔ ∃ k < m, j = ps hn (r + k)

theorem Arc.mem_iff {hn : 0 < n} {P : Fin n → Prop} {r m : ℕ} (h : Arc hn P r m) (hm : m ≤ n)
    {k : ℕ} (hk : k < n) : P (ps hn (r + k)) ↔ k < m := by
  rw [h]
  constructor
  · rintro ⟨l, hl, e⟩
    rwa [(ps_inj hn r hk (by omega)).1 e]
  · exact fun h ↦ ⟨k, h, rfl⟩

theorem Arc.compl {hn : 0 < n} {P : Fin n → Prop} {r m : ℕ} (h : Arc hn P r m) (hm : m ≤ n) :
    Arc hn (fun j ↦ ¬ P j) (r + m) (n - m) := by
  intro j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := ps_surj hn r j
    rw [h.mem_iff hm hk] at hj
    exact ⟨k - m, by omega, by congr 1; omega⟩
  · rintro ⟨k, hk, rfl⟩
    rw [add_assoc, h.mem_iff hm (by omega)]
    omega

/-- An arc is left only at its two ends. -/
theorem Arc.leave {hn : 0 < n} {P : Fin n → Prop} {r m : ℕ} (h : Arc hn P r m) (hm : m ≤ n)
    {j : Fin n} (hj : (P j ∧ ¬ P (finRotate n j)) ∨ (¬ P j ∧ P (finRotate n j))) :
    j = ps hn (r + (m - 1)) ∨ j = ps hn (r + (n - 1)) := by
  obtain ⟨k, hk, rfl⟩ := ps_surj hn r j
  by_cases hk' : k + 1 < n
  · rw [rot_ps, add_assoc, h.mem_iff hm hk, h.mem_iff hm hk'] at hj
    left
    congr 2
    omega
  · right
    congr 2
    omega

/-! ### Circuits -/

variable {π : Equiv.Perm (Fin n)}

/-- Every rim contains a circuit. -/
theorem rim_circuit (hn : 0 < n) (b : Bool) : ∃ C : (permGraph π).OrdinaryCircuit,
    ∀ e ∈ C.edges, ∀ i, ((permGraph π).endAt e i).1 = b := by
  let H : Finset (PermEdge n) := Finset.univ.image fun j ↦ Sum.inl (b, j)
  have hH : ∀ v, (permGraph π).degreeIn H v = 0 ∨ (permGraph π).degreeIn H v = 2 := by
    rintro ⟨b', j⟩
    rw [degreeIn_perm]
    by_cases h : b = b' <;> simp [H, h]
  obtain ⟨C, -, hC⟩ := exists_circuit hH (e := Sum.inl (b, ⟨0, hn⟩)) (by simp [H])
  refine ⟨C, fun e he i ↦ ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hC he)
  fin_cases i <;> rfl

/-- The circuit through the spokes of two labels that are consecutive on the first rim. -/
theorem ladder_circuit (hn : 0 < n) (hn2 : 2 ≤ n) (P : Fin n → Prop) {r t m p q : ℕ}
    (hB : Arc hn (fun j ↦ P (π.symm j)) t m) (hm : m ≤ n)
    (hx : P (ps hn r)) (hy : P (ps hn (r + 1))) (hpq : p < q) (hq : q < m)
    (hs : ∀ j, (π.symm j = ps hn r ∨ π.symm j = ps hn (r + 1)) ↔
      (j = ps hn (t + p) ∨ j = ps hn (t + q))) :
    ∃ C : (permGraph π).OrdinaryCircuit,
      ∀ e ∈ C.edges, ∀ i, P (lab π ((permGraph π).endAt e i)) := by
  classical
  have hxy : ps hn r ≠ ps hn (r + 1) := fun h ↦ by
    have := (ps_inj hn r (k := 0) (l := 1) (by omega) (by omega)).1 h
    omega
  let H : Finset (PermEdge n) := Finset.univ.filter fun e ↦
    match e with
    | .inl (false, j) => j = ps hn r
    | .inl (true, j) => ∃ k, p ≤ k ∧ k < q ∧ j = ps hn (t + k)
    | .inr i => i = ps hn r ∨ i = ps hn (r + 1)
  have hA : ∀ j, (Sum.inl (false, j) : PermEdge n) ∈ H ↔ j = ps hn r := by simp [H]
  have hB' : ∀ j, (Sum.inl (true, j) : PermEdge n) ∈ H ↔
      ∃ k, p ≤ k ∧ k < q ∧ j = ps hn (t + k) := by simp [H]
  have hS : ∀ j, (Sum.inr j : PermEdge n) ∈ H ↔ j = ps hn r ∨ j = ps hn (r + 1) := by simp [H]
  have hH : ∀ v, (permGraph π).degreeIn H v = 0 ∨ (permGraph π).degreeIn H v = 2 := by
    rintro ⟨b, j⟩
    rw [degreeIn_perm]
    cases b
    · have h1 : (Sum.inl (false, (finRotate n).symm j) : PermEdge n) ∈ H ↔
          j = ps hn (r + 1) := by
        rw [hA, Equiv.symm_apply_eq, rot_ps]
      have h2 : (Sum.inr (lab π (false, j)) : PermEdge n) ∈ H ↔
          j = ps hn r ∨ j = ps hn (r + 1) := hS j
      simp only [h1, h2]
      simp only [hA]
      by_cases a : j = ps hn r
      · have b : j ≠ ps hn (r + 1) := fun b ↦ hxy (a.symm.trans b)
        simp [a, hxy]
      · by_cases b : j = ps hn (r + 1) <;> simp [a, b, hxy.symm]
    · obtain ⟨K, hK, rfl⟩ := ps_surj hn t j
      have h0 : (Sum.inl (true, ps hn (t + K)) : PermEdge n) ∈ H ↔ p ≤ K ∧ K < q := by
        rw [hB']
        constructor
        · rintro ⟨k, h1, h2, h3⟩
          rw [ps_inj hn t hK (by omega)] at h3
          omega
        · exact fun h ↦ ⟨K, h.1, h.2, rfl⟩
      have h1 : (Sum.inl (true, (finRotate n).symm (ps hn (t + K))) : PermEdge n) ∈ H ↔
          p < K ∧ K ≤ q := by
        rw [hB']
        simp only [Equiv.symm_apply_eq, rot_ps, add_assoc]
        constructor
        · rintro ⟨k, h1, h2, h3⟩
          rw [ps_inj hn t hK (by omega)] at h3
          omega
        · exact fun h ↦ ⟨K - 1, by omega, by omega, by congr 2; omega⟩
      have h2 : (Sum.inr (lab π (true, ps hn (t + K))) : PermEdge n) ∈ H ↔ K = p ∨ K = q := by
        rw [hS]
        refine (hs _).trans ?_
        rw [ps_inj hn t hK (by omega), ps_inj hn t hK (by omega)]
      simp only [h0, h1, h2]
      split_ifs <;> omega
  obtain ⟨C, -, hC⟩ := exists_circuit hH (e := Sum.inl (false, ps hn r)) ((hA _).2 rfl)
  refine ⟨C, fun e he i ↦ ?_⟩
  have he' := hC he
  rcases e with ⟨b, j⟩ | j
  · cases b
    · rw [hA] at he'
      subst he'
      fin_cases i
      · exact hx
      · change P (finRotate n (ps hn r))
        rwa [rot_ps]
    · rw [hB'] at he'
      obtain ⟨k, h1, h2, rfl⟩ := he'
      fin_cases i
      · exact (hB.mem_iff hm (by omega)).2 (by omega)
      · change P (π.symm (finRotate n (ps hn (t + k))))
        rw [rot_ps, add_assoc]
        exact (hB.mem_iff hm (by omega)).2 (by omega)
  · have hj : P j := by
      rcases (hS j).1 he' with rfl | rfl
      · exact hx
      · exact hy
    fin_cases i
    · exact hj
    · change P (π.symm (π j))
      rwa [Equiv.symm_apply_apply]

/-- The vertices of a common interval with at least two labels contain a circuit. -/
theorem interval_circuit (hn : 0 < n) {P : Fin n → Prop} {r t m : ℕ}
    (hA : Arc hn P r m) (hB : Arc hn (fun j ↦ P (π.symm j)) t m) (h2 : 2 ≤ m) (hm : m ≤ n) :
    ∃ C : (permGraph π).OrdinaryCircuit,
      ∀ e ∈ C.edges, ∀ i, P (lab π ((permGraph π).endAt e i)) := by
  have hx : P (ps hn r) := (hA.mem_iff hm (k := 0) (by omega)).2 (by omega)
  have hy : P (ps hn (r + 1)) := (hA.mem_iff hm (k := 1) (by omega)).2 (by omega)
  obtain ⟨p, hp, ep⟩ := (hB (π (ps hn r))).1 (by simpa using hx)
  obtain ⟨q, hq, eq⟩ := (hB (π (ps hn (r + 1)))).1 (by simpa using hy)
  have hs : ∀ j, (π.symm j = ps hn r ∨ π.symm j = ps hn (r + 1)) ↔
      (j = ps hn (t + p) ∨ j = ps hn (t + q)) := by
    intro j
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, ep, eq]
  rcases lt_trichotomy p q with h | h | h
  · exact ladder_circuit hn (by omega) P hB hm hx hy h hq hs
  · subst h
    have := (ps_inj hn r (k := 0) (l := 1) (by omega) (by omega)).1
      (π.injective (ep.trans eq.symm))
    omega
  · exact ladder_circuit hn (by omega) P hB hm hx hy h hp fun j ↦ (hs j).trans or_comm

/-! ### Cuts -/

/-- At most `n` edges join the two rims. -/
theorem card_cut_rims : (cutEdges (permGraph π)
    (Finset.univ.filter fun v : Bool × Fin n ↦ v.1 = false)).card ≤ n := by
  calc _ ≤ ((Finset.univ : Finset (Fin n)).image fun j ↦ (Sum.inr j : PermEdge n)).card := by
        refine Finset.card_le_card fun e he ↦ ?_
        rcases e with ⟨b, j⟩ | j
        · cases b <;> simp [cutEdges, permGraph] at he
        · simp
    _ ≤ n := Finset.card_image_le.trans (by simp)

/-- At most four edges leave the vertices of a common interval. -/
theorem card_cut_interval (hn : 0 < n) (J : Finset (Fin n)) {r t m : ℕ}
    (hA : Arc hn (· ∈ J) r m) (hB : Arc hn (fun j ↦ π.symm j ∈ J) t m) (hm : m ≤ n) :
    (cutEdges (permGraph π)
      (Finset.univ.filter fun v : Bool × Fin n ↦ lab π v ∈ J)).card ≤ 4 := by
  refine (Finset.card_le_card (t := {Sum.inl (false, ps hn (r + (m - 1))),
    Sum.inl (false, ps hn (r + (n - 1))), Sum.inl (true, ps hn (t + (m - 1))),
    Sum.inl (true, ps hn (t + (n - 1)))}) fun e he ↦ ?_).trans Finset.card_le_four
  simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases e with ⟨b, j⟩ | j
  · cases b
    · rcases hA.leave hm (j := j) he with rfl | rfl <;> simp
    · rcases hB.leave hm (j := j) he with rfl | rfl <;> simp
  · have h1 : lab π ((permGraph π).endAt (Sum.inr j) 1) = j := π.symm_apply_apply j
    have h0 : lab π ((permGraph π).endAt (Sum.inr j) 0) = j := rfl
    rw [h0, h1] at he
    tauto

/-! ### Reading arcs from the rows -/

theorem mem_take_rotate {ι : Type} (l : List ι) (r m : ℕ) (hm : m ≤ l.length) (x : ι) :
    x ∈ (l.rotate r).take m ↔ ∃ k < m, l[(r + k) % l.length]? = some x := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨k, hk, e⟩
    rw [List.length_rotate] at hk
    refine ⟨k, by omega, ?_⟩
    rw [List.getElem_rotate] at e
    rw [add_comm r k, List.getElem?_eq_some_iff]
    exact ⟨_, e⟩
  · rintro ⟨k, hk, e⟩
    refine ⟨k, by rw [List.length_rotate]; omega, ?_⟩
    rw [List.getElem_rotate]
    rw [add_comm r k, List.getElem?_eq_some_iff] at e
    exact e.2

theorem arc_A (hn : 0 < n) {J : Finset (Fin n)} (h : Strip.IsCycArc (List.finRange n) J) :
    ∃ r, Arc hn (· ∈ J) r J.card := by
  obtain ⟨-, hc, r, hr⟩ := h
  refine ⟨r, fun j ↦ ?_⟩
  have h1 : j ∈ J ↔ j ∈ ((List.finRange n).rotate r).take J.card := by
    conv_lhs => rw [← hr]
    exact List.mem_toFinset
  refine (h1.trans (mem_take_rotate _ _ _ hc.le _)).trans ?_
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [List.getElem?_eq_some_iff]
  simp [ps, eq_comm, Nat.mod_lt _ hn]

theorem arc_B (hn : 0 < n) {J : Finset (Fin n)}
    (h : Strip.IsCycArc ((List.finRange n).map π.symm) J) :
    ∃ r, Arc hn (fun j ↦ π.symm j ∈ J) r J.card := by
  obtain ⟨-, hc, r, hr⟩ := h
  refine ⟨r, fun j ↦ ?_⟩
  have h1 : π.symm j ∈ J ↔
      π.symm j ∈ (((List.finRange n).map π.symm).rotate r).take J.card := by
    conv_lhs => rw [← hr]
    exact List.mem_toFinset
  refine (h1.trans (mem_take_rotate _ _ _ hc.le _)).trans ?_
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [List.getElem?_eq_some_iff]
  simp [ps, eq_comm, Nat.mod_lt _ hn]

/-- **Lemma 2.3 (c).** -/
theorem modelCyc5Statement : ModelCyc5Statement := by
  intro n π neg hn3 h5
  have hn : 0 < n := by omega
  have h5' : ∀ X : Finset (Bool × Fin n),
      (∃ C : (permGraph π).OrdinaryCircuit, ∀ e ∈ C.edges, ∀ i, (permGraph π).endAt e i ∈ X) →
      (∃ C : (permGraph π).OrdinaryCircuit, ∀ e ∈ C.edges, ∀ i, (permGraph π).endAt e i ∉ X) →
      5 ≤ (cutEdges (permGraph π) X).card := h5
  clear h5
  constructor
  · obtain ⟨C, hC⟩ := rim_circuit (π := π) hn false
    obtain ⟨D, hD⟩ := rim_circuit (π := π) hn true
    refine (h5' _ ⟨C, fun e he i ↦ ?_⟩ ⟨D, fun e he i ↦ ?_⟩).trans (card_cut_rims (π := π))
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC e he i⟩
    · intro h
      have h1 := (Finset.mem_filter.1 h).2
      have h2 := hD e he i
      exact Bool.false_ne_true (h1.symm.trans h2)
  · rintro ⟨J, ⟨hJA, hJB⟩, h2, h2'⟩
    have hlen : (modelStrip π neg).len = n := List.length_finRange
    rw [hlen] at h2'
    obtain ⟨r, hA⟩ := arc_A hn hJA
    obtain ⟨t, hB⟩ := arc_B hn hJB
    have hm : J.card ≤ n := by omega
    obtain ⟨C, hC⟩ := interval_circuit hn hA hB h2 hm
    obtain ⟨D, hD⟩ := interval_circuit (P := fun j ↦ ¬ j ∈ J) hn (hA.compl hm) (hB.compl hm)
      (by omega) (by omega)
    have h4 := card_cut_interval hn J hA hB hm
    have h6 := h5' (Finset.univ.filter fun v : Bool × Fin n ↦ lab π v ∈ J)
      ⟨C, fun e he i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hC e he i⟩⟩
      ⟨D, fun e he i h ↦ hD e he i (Finset.mem_filter.1 h).2⟩
    omega

end Cyc
end SignedPermutationSnarks
end GraphPuzzles
