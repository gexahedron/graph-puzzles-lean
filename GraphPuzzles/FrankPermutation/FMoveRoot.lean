module

public import GraphPuzzles.FrankPermutation.FMoveBasic
public import GraphPuzzles.FiveFlowOddness.FrameMain
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree

@[expose] public section

/-!
# The edge sets of a root and the odd circuits of `K`

The facts on `P, Q, S, J, K` at the beginning of Section 3 and Lemma 3.1 (`fr:odd`) of
*Graph Puzzles IV.9*.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMove

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n}

theorem off_lt (i j : Fin n) : off i j < n := Nat.mod_lt _ i.pos

theorem off_eq_zero {i j : Fin n} : off i j = 0 ↔ j = i := by
  constructor
  · intro h
    rw [← sh_off i j, h, sh_zero]
  · rintro rfl
    have h := off_sh j (k := 0) j.pos
    rwa [sh_zero] at h

/-- The distance of the preceding position. -/
theorem off_pred (s q : Fin n) :
    off s ((finRotate n).symm q) = if off s q = 0 then n - 1 else off s q - 1 := by
  have hn := s.pos
  have hlt := off_lt s q
  have hq := sh_off s q
  obtain h | ⟨j, h⟩ : off s q = 0 ∨ ∃ j, off s q = j + 1 := by
    rcases h : off s q with _ | j
    exacts [.inl rfl, .inr ⟨j, rfl⟩]
  · have h1 : q = sh s (n - 1 + 1) := by
      rw [off_eq_zero.1 h]
      apply Fin.ext
      simp only [sh, Nat.sub_add_cancel hn, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
    simp only [h, ↓reduceIte]
    rw [h1, rot_symm_sh, off_sh _ (by omega)]
  · rw [h] at hq hlt ⊢
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [← hq, rot_symm_sh, off_sh _ (by omega)]

theorem lab_eq (v : Bool × Fin n) : lab π v = r ↔ rank π r v = 0 := by
  obtain ⟨b, q⟩ := v
  unfold lab rank
  rw [off_eq_zero]
  cases b
  · simp
  · simp [Equiv.symm_apply_eq]

theorem spokeAt_eq (v : Bool × Fin n) : spokeAt π v = lab π v := by
  obtain ⟨b, q⟩ := v
  cases b <;> rfl

theorem inl_mem_P {v : Bool × Fin n} : (.inl v : PEdge n) ∈ PSet π r ↔ rank π r v % 2 = 1 := by
  simp only [PSet, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq,
    exists_eq_left']

theorem inl_mem_Q {v : Bool × Fin n} : (.inl v : PEdge n) ∈ QSet π r ↔ rank π r v % 2 = 0 := by
  simp only [QSet, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq,
    exists_eq_left']

theorem inr_mem_P {i : Fin n} : (.inr i : PEdge n) ∉ PSet π r := by simp [PSet]

theorem inr_mem_Q {i : Fin n} : (.inr i : PEdge n) ∉ QSet π r := by simp [QSet]

theorem inl_mem_S {v : Bool × Fin n} : (.inl v : PEdge n) ∉ SSet r := by simp [SSet]

theorem inr_mem_S {i : Fin n} : (.inr i : PEdge n) ∈ SSet r ↔ i ≠ r := by simp [SSet]

theorem K_eq : KSet π r = (JSet π r)ᶜ := by
  ext e
  rcases e with v | i
  · have := inl_mem_P (π := π) (r := r) (v := v)
    simp only [KSet, JSet, Finset.mem_union, Finset.mem_compl, Finset.mem_insert, inl_mem_Q,
      inl_mem_S, inl_mem_P, reduceCtorEq, false_or, or_false]
    omega
  · simp [KSet, JSet, inr_mem_P, inr_mem_Q, inr_mem_S]

theorem disjoint_JK : Disjoint (JSet π r) (KSet π r) := by
  rw [K_eq]; exact disjoint_compl_right

theorem disjoint_QS : Disjoint (QSet π r) (SSet r) := by
  rw [Finset.disjoint_left]
  rintro (v | i)
  · exact fun _ ↦ inl_mem_S
  · exact fun h ↦ absurd h inr_mem_Q

theorem disjoint_PS : Disjoint (PSet π r) (SSet r) := by
  rw [Finset.disjoint_left]
  rintro (v | i)
  · exact fun _ ↦ inl_mem_S
  · exact fun h ↦ absurd h inr_mem_P

theorem rank_pred (b : Bool) (q : Fin n) :
    rank π r (b, (finRotate n).symm q) =
      if rank π r (b, q) = 0 then n - 1 else rank π r (b, q) - 1 := off_pred _ _

theorem degree_Q (hn : n % 2 = 1) (v : Bool × Fin n) :
    (permGraph π).degreeIn (QSet π r) v = if lab π v = r then 2 else 1 := by
  obtain ⟨b, q⟩ := v
  have h := rank_pred (π := π) (r := r) b q
  simp only [degreeIn_perm, ind, inl_mem_Q, inr_mem_Q, ↓reduceIte, lab_eq, h]
  split_ifs <;> omega

theorem degree_P (hn : n % 2 = 1) (v : Bool × Fin n) :
    (permGraph π).degreeIn (PSet π r) v = if lab π v = r then 0 else 1 := by
  obtain ⟨b, q⟩ := v
  have h := rank_pred (π := π) (r := r) b q
  simp only [degreeIn_perm, ind, inl_mem_P, inr_mem_P, ↓reduceIte, lab_eq, h]
  split_ifs <;> omega

theorem degree_S (v : Bool × Fin n) :
    (permGraph π).degreeIn (SSet r) v = if lab π v = r then 0 else 1 := by
  obtain ⟨b, q⟩ := v
  simp only [degreeIn_perm, ind, inl_mem_S, inr_mem_S, ↓reduceIte, spokeAt_eq]
  split_ifs <;> simp_all

theorem degree_K (hn : n % 2 = 1) (v : Bool × Fin n) :
    (permGraph π).degreeIn (KSet π r) v = 2 := by
  rw [KSet, degreeIn_union disjoint_QS, degree_Q hn, degree_S]
  split_ifs <;> rfl

theorem degree_root (v : Bool × Fin n) :
    (permGraph π).degreeIn ({.inr r} : Finset (PEdge n)) v = if lab π v = r then 1 else 0 := by
  obtain ⟨b, q⟩ := v
  simp only [degreeIn_perm, ind, Finset.mem_singleton, reduceCtorEq, ↓reduceIte, spokeAt_eq,
    Sum.inr.injEq, Nat.zero_add]

theorem degree_J (hn : n % 2 = 1) (v : Bool × Fin n) :
    (permGraph π).degreeIn (JSet π r) v = 1 := by
  rw [JSet, Finset.insert_eq, degreeIn_union (by simpa using inr_mem_P), degree_root,
    degree_P hn]
  split_ifs <;> rfl

/-! ### Lemma 3.1 -/

theorem lab_root_iff (v : Bool × Fin n) : lab π v = r ↔ v = (false, r) ∨ v = (true, π r) := by
  obtain ⟨b, q⟩ := v
  cases b <;> simp [lab, Equiv.symm_apply_eq]

/-- The parity of a vertex set that no edge of `K` leaves. -/
theorem closed_parity {W : Finset (Bool × Fin n)}
    (hW : ∀ e ∈ KSet π r, (permGraph π).endAt e 0 ∈ W ↔ (permGraph π).endAt e 1 ∈ W) :
    Odd W.card ↔ ¬ ((false, r) ∈ W ↔ (true, π r) ∈ W) := by
  have h := Frame.even_card_add_missed (G := permGraph π) (N := SSet r) (fun w ↦ by
    rw [degree_S]; split_ifs <;> omega) W fun e he ↦ hW e (Finset.mem_union_right _ he)
  have h1 : (W.filter fun w ↦ (permGraph π).degreeIn (SSet r) w = 0) =
      ({(false, r), (true, π r)} : Finset _).filter fun w ↦ w ∈ W := by
    ext w
    simp only [Finset.mem_filter, degree_S, Finset.mem_insert, Finset.mem_singleton,
      ← lab_root_iff]
    split_ifs with h <;> simp [h]
  rw [h1] at h
  have hne : ((false, r) : Bool × Fin n) ≠ (true, π r) := by simp
  rw [Finset.card_filter, Finset.sum_pair hne] at h
  rw [← Nat.not_even_iff_odd]
  by_cases ha : (false, r) ∈ W <;> by_cases hb : (true, π r) ∈ W <;>
    simp_all [Nat.even_add_one]

theorem comp_parity (v : Bool × Fin n) :
    Odd (comp (permGraph π) (KSet π r) v).card ↔
      ¬ (FConn (permGraph π) (KSet π r) v (false, r) ↔
        FConn (permGraph π) (KSet π r) v (true, π r)) := by
  rw [closed_parity (comp_closed _ v), mem_comp, mem_comp]

theorem no_loop (hn : 3 ≤ n) (e : PEdge n) :
    (permGraph π).endAt e 0 ≠ (permGraph π).endAt e 1 := by
  rcases e with ⟨b, i⟩ | i
  · intro h
    have h1 : i = sh i 1 := by
      rw [← finRotate_eq_sh]; exact congrArg Prod.snd h
    have h2 := off_sh i (k := 1) (by omega)
    rw [← h1, off_eq_zero.2 rfl] at h2
    omega
  · intro h
    exact absurd (congrArg Prod.fst h) (by simp [permGraph])

/-- Three disjoint matchings give an edge colouring. -/
theorem colouring_of {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : LoopMultigraph V E} (c : E → Fin 3)
    (h : ∀ k v, G.degreeIn (Finset.univ.filter fun e ↦ c e = k) v ≤ 1) : IsEdgeColouring G c := by
  intro e e' hne i j hij hc
  refine hne (eq_of_degree (h (c e) (G.endAt e i)) (by simp) (by simp [hc]) (inc_end i) ?_)
  rw [hij]
  exact inc_end j

theorem colourable_of_even (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hev : ∀ v, ¬ Odd (comp (permGraph π) (KSet π r) v).card) : IsColourable (permGraph π) := by
  obtain ⟨N, hN⟩ := Frame.frameExistsStatement _ _ (permGraph π) (no_loop h3) (KSet π r)
    fun w ↦ .inr (degree_K hn w)
  have hone : ∀ v, (permGraph π).degreeIn N v = 1 := by
    intro v
    by_contra hv
    have h0 : (permGraph π).degreeIn N v = 0 := by have := hN.matching v; omega
    have h1 := Frame.even_card_add_missed hN.matching _ fun e he ↦
      comp_closed (KSet π r) v e (hN.sub he)
    have h2 : ((comp (permGraph π) (KSet π r) v).filter fun w ↦
        (permGraph π).degreeIn N w = 0) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_comp]
      constructor
      · rintro ⟨h, h'⟩
        exact (hN.one v w h0 h' h).symm
      · rintro rfl
        exact ⟨.refl, h0⟩
    rw [h2, Finset.card_singleton, Nat.even_add_one] at h1
    exact hev v (Nat.not_even_iff_odd.1 h1)
  have hdis : Disjoint (JSet π r) N := disjoint_JK.mono_right hN.sub
  refine ⟨fun e ↦ if e ∈ JSet π r then 0 else if e ∈ N then 1 else 2, colouring_of _ ?_⟩
  intro k v
  have hsd := degreeIn_union (G := permGraph π) (Finset.sdiff_disjoint (s := N) (t := KSet π r)) v
  rw [Finset.sdiff_union_of_subset hN.sub, degree_K hn, hone] at hsd
  have hk : (Finset.univ.filter fun e ↦
      (if e ∈ JSet π r then (0 : Fin 3) else if e ∈ N then 1 else 2) = k) =
      if k = 0 then JSet π r else if k = 1 then N else KSet π r \ N := by
    ext e
    have hd : e ∈ JSet π r → e ∉ N := fun h1 ↦ Finset.disjoint_left.1 hdis h1
    have hK : e ∈ KSet π r ↔ e ∉ JSet π r := by rw [K_eq, Finset.mem_compl]
    fin_cases k <;> by_cases h1 : e ∈ JSet π r <;> by_cases h2 : e ∈ N <;> simp_all
  rw [hk]
  split_ifs
  · exact (degree_J hn v).le
  · exact (hone v).le
  · omega

end FMove
end FrankPermutation
end GraphPuzzles
