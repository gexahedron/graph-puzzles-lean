module

public import GraphPuzzles.FrankPermutation.JPairGlue
public import GraphPuzzles.FrankPermutation.JPairSigns
public import GraphPuzzles.Circuits.OrdinaryCircuit

@[expose] public section

/-!
# Every signed pair of the reduced graph extends

`extendPairStatement`: the parts "Extension through the even block", "Paths through the block" and
"The signed pair of `G`" of the proof of Lemma 13.6 of *Graph Puzzles IV.9*.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {k m : ℕ}

theorem exists_symbols : ∀ p q : Fin 3, ∃ σ t t' : Fin 3,
    p ≠ σ ∧ q ≠ σ ∧ t ≠ p ∧ t ≠ σ ∧ t' ≠ q ∧ t' ≠ σ := by decide

theorem one_of_three : ∀ X p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
    ((if p = X then 1 else 0) + (if q = X then 1 else 0) + (if r = X then 1 else 0)) = 1 := by
  decide

/-- The edges of the symbol `t`. -/
def cls {n : ℕ} (s : PEdge n → Fin 3) (t : Fin 3) : Finset (PEdge n) :=
  Finset.univ.filter fun e ↦ s e = t

theorem mem_cls {n : ℕ} {s : PEdge n → Fin 3} {t : Fin 3} {e : PEdge n} :
    e ∈ cls s t ↔ s e = t := by simp [cls]

/-- The degrees in a symbol class outside the block are those in `H`. -/
theorem deg_lift {π : Equiv.Perm (Fin (k + m))} {ρ : Equiv.Perm (Fin k)} (hr : Reduces π ρ)
    {s : PEdge (k + m) → Fin 3} {s' : PEdge k → Fin 3} (h : Agrees s s') (t : Fin 3)
    (S : Finset (PEdge k)) (hS : ∀ e, s' e = t ↔ e ∈ S) (x : Bool × Fin k) :
    (permGraph π).degreeIn (cls s t) (liftV m x) = (permGraph ρ).degreeIn S x := by
  obtain ⟨h1, h2, h3⟩ := agrees_at hr h x
  rw [deg_perm, deg_perm]
  simp only [mem_cls, h1, h2, h3, hS]

/-- The degrees in a symbol class at a vertex with three different symbols. -/
theorem deg_full {n : ℕ} (π : Equiv.Perm (Fin n)) (s : PEdge n → Fin 3) (t : Fin 3)
    (x : Bool × Fin n) (h1 : s (.inl x) ≠ s (inE x)) (h2 : s (.inl x) ≠ s (spE π x))
    (h3 : s (inE x) ≠ s (spE π x)) : (permGraph π).degreeIn (cls s t) x = 1 := by
  rw [deg_perm]
  simp only [mem_cls]
  exact one_of_three t _ _ _ h1 h2 h3

/-- The size of an edge set with degree one in the block and the degrees of `S` outside. -/
theorem card_lift {π : Equiv.Perm (Fin (k + m))} {ρ : Equiv.Perm (Fin k)}
    (T : Finset (PEdge (k + m))) (S : Finset (PEdge k))
    (h1 : ∀ x : Bool × Fin k,
      (permGraph π).degreeIn T (liftV m x) = (permGraph ρ).degreeIn S x)
    (h2 : ∀ x : Bool × Fin (k + m), k ≤ x.2.val → (permGraph π).degreeIn T x = 1) :
    T.card = S.card + m := by
  have e1 := (permGraph π).sum_degreeIn T
  have e2 := (permGraph ρ).sum_degreeIn S
  rw [Fintype.sum_prod_type] at e1 e2
  have e3 : ∀ b : Bool, ∑ i : Fin (k + m), (permGraph π).degreeIn T (b, i) =
      ∑ i : Fin k, (permGraph ρ).degreeIn S (b, i) + m := by
    intro b
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ h1 (b, i)
    · rw [Finset.sum_congr rfl fun i _ ↦ h2 (b, Fin.natAdd k i) (by simp)]
      simp
  rw [Finset.sum_congr rfl fun b _ ↦ e3 b, Finset.sum_add_distrib, e2] at e1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul] at e1
  omega

/-- **Extension of signed pairs through the even block.** -/
theorem extendPairStatement (hD : DirectionStatement.{0, 0}) : ExtendPairStatement := by
  intro k m π ρ hB hr M' L' c' F' U' hP
  have hP' := hP
  obtain ⟨hM, hcard, hb, hML, hL, hF0, hF1, hFd, hU0, hU1, hU2⟩ := hP
  obtain ⟨hcol, hodd, -, hm4, hm2, hmn, -, -⟩ := hB
  have hπ := reduces_ge hr
  have hk : k % 2 = 1 := by omega
  have hm0 : 0 < m := by omega
  let d' : Fin k := ⟨k - 1, by omega⟩
  let d : Fin (k + m) := ⟨k - 1, by omega⟩
  let l : Fin (k + m) := ⟨k + m - 1, by omega⟩
  have hd : d.val + 1 = k := by change k - 1 + 1 = k; omega
  have hd' : d'.val + 1 = k := by change k - 1 + 1 = k; omega
  have hl : l.val + 1 = k + m := by change k + m - 1 + 1 = k + m; omega
  have ud : ∀ i : Fin (k + m), i.val + 1 = k → i = d := fun i h ↦ Fin.ext (by omega)
  have ud' : ∀ i : Fin k, i.val + 1 = k → i = d' := fun i h ↦ Fin.ext (by omega)
  have ul : ∀ i : Fin (k + m), i.val + 1 = k + m → i = l := fun i h ↦ Fin.ext (by omega)
  -- the symbols
  let s' := symOf M' L'
  let sc : Bool → Fin 3 := fun b ↦ s' (.inl (b, d'))
  obtain ⟨σ, t, t', a1, a2, a3, a4, a5, a6⟩ := exists_symbols (sc false) (sc true)
  let τ : Bool → Fin 3 := fun b ↦ if b then t' else t
  have h1 : ∀ b, τ b ≠ sc b := by rintro (_ | _); exacts [a3, a5]
  have h2 : ∀ b, τ b ≠ σ := by rintro (_ | _); exacts [a4, a6]
  have h3 : ∀ b, sc b ≠ σ := by rintro (_ | _); exacts [a1, a2]
  obtain ⟨s, hs, hsB⟩ := exists_glue hm0 s' (symB sc τ σ) (by
    intro b i j hi hj
    rw [ud' j hj]
    rcases hi with hi | hi
    · exact symB_before sc τ σ b i hi
    · exact symB_last sc τ σ hm2 hm0 b i hi)
  -- a direction of the edges with symbols other than `X`
  have solve : ∀ (X : Fin 3) (w' : PEdge k → ℤ), (∀ e, Sg X (s' e) (w' e)) →
      ∃ w : PEdge (k + m) → ℤ, Agrees w w' ∧ (∀ e, Sg X (s e) (w e)) ∧
        ∀ x : Bool × Fin (k + m), k ≤ x.2.val → divergence (permGraph π) w x = 0 := by
    intro X w' hw'
    obtain ⟨w₀, hdiv, hval, hsg⟩ := block_solve hD π hπ hk hm2 hm0 hcol sc τ σ h1 h2 h3 X
      (fun b ↦ w' (.inl (b, d'))) (fun b ↦ hw' _) d l hd hl
    obtain ⟨w, hw, hwB⟩ := exists_glue hm0 w' w₀ (by
      intro b i j hi hj
      rw [ud' j hj]
      rcases hi with hi | hi
      · rw [ud i hi]
        exact (hval b).1
      · rw [ul i hi]
        exact (hval b).2)
    refine ⟨w, hw, fun e ↦ ?_, fun x hx ↦ ?_⟩
    · rcases edge_cases e with h | ⟨e', rfl⟩
      · rw [hsB e h, hwB e h]
        exact hsg e h
      · rw [hs.lift, hw.lift]
        exact hw' e'
    · obtain ⟨t1, t2, t3⟩ := touch_at π hπ (by omega) x hx
      have := hdiv x hx
      rw [div_perm] at this ⊢
      rwa [hwB _ t1, hwB _ t2, hwB _ t3]
  obtain ⟨F, hF, hFs, hFB⟩ := solve 1 F' fun e ↦
    ⟨fun h ↦ hF0 e ((symOf_one hML).mp h), fun h ↦ hF1 e fun h' ↦ h ((symOf_one hML).mpr h')⟩
  obtain ⟨U, hU, hUs, hUB⟩ := solve 0 U' fun e ↦ by
    refine ⟨fun h ↦ hU0 e (symOf_zero.mp h), fun h ↦ ?_⟩
    have h4 : e ∉ M' := fun h' ↦ h (symOf_zero.mpr h')
    by_cases h5 : e ∈ L'
    · rw [hU1 e h5]
      split_ifs <;> simp
    · rw [hU2 e h4 h5]
      split_ifs <;> simp
  -- the three symbols at a vertex of the block
  have full : ∀ x : Bool × Fin (k + m), k ≤ x.2.val → s (.inl x) ≠ s (inE x) ∧
      s (.inl x) ≠ s (spE π x) ∧ s (inE x) ≠ s (spE π x) := by
    intro x hx
    obtain ⟨t1, t2, t3⟩ := touch_at π hπ (by omega) x hx
    rw [hsB _ t1, hsB _ t2, hsB _ t3]
    rcases symB_at sc τ σ (by omega) x hx with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨h1 _, h2 _, h3 _⟩
    · exact ⟨(h1 _).symm, h3 _, h2 _⟩
  have dB : ∀ t x, k ≤ x.2.val → (permGraph π).degreeIn (cls s t) x = 1 := fun t x hx ↦
    deg_full π s t x (full x hx).1 (full x hx).2.1 (full x hx).2.2
  have dM : ∀ x, (permGraph π).degreeIn (cls s 0) (liftV m x) = (permGraph ρ).degreeIn M' x :=
    deg_lift hr hs 0 M' fun e ↦ symOf_zero
  have dL : ∀ x, (permGraph π).degreeIn (cls s 1) (liftV m x) = (permGraph ρ).degreeIn L' x :=
    deg_lift hr hs 1 L' fun e ↦ symOf_one hML
  -- the colours
  have hc : ∀ x : Bool × Fin (k + m), ∃ β, Loc π s U x β ∧ ∀ x', liftV m x' = x → β = c' x' := by
    intro x
    rcases vertex_cases x with hx | ⟨x', rfl⟩
    · obtain ⟨β, hβ⟩ := exists_colour π s U x (full x hx).1 (full x hx).2.1 (full x hx).2.2 hUs
        (hUB x hx)
      refine ⟨β, hβ, fun x' h ↦ ?_⟩
      have := liftV_lt (m := m) x'
      rw [h] at this
      omega
    · refine ⟨c' x', ?_, fun x'' h ↦ by rw [liftV_inj h]⟩
      obtain ⟨e1, e2, e3⟩ := agrees_at hr hs x'
      obtain ⟨u1, u2, u3⟩ := agrees_at hr hU x'
      have := loc_of_pair hP' x'
      unfold Loc at this ⊢
      rw [e1, e2, e3, u1, u2, u3]
      exact this
  choose c hloc hc' using hc
  have ends := loc_ends hloc
  have cardM := card_lift (cls s 0) M' dM fun x hx ↦ dB 0 x hx
  have csne : ∀ β β' : Bool, cs β = -cs β' → β' ≠ β := by decide
  refine ⟨cls s 0, cls s 1, c, F, U, ⟨fun x ↦ ?_, ?_, fun e he ↦ ?_, ?_, fun x ↦ ?_, fun e he ↦ ?_,
    fun e he ↦ ?_, fun x ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun e he he' ↦ ?_⟩,
    hF.lift, hU.lift, hF.last, hU.last, fun x ↦ hc' _ x rfl, ?_⟩
  · rcases vertex_cases x with hx | ⟨x', rfl⟩
    · exact (dB 0 x hx).le
    · exact (dM x').trans_le (hM x')
  · rw [cardM]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard ⊢
    omega
  · obtain ⟨p, q⟩ := ends e
    have h0 : s e ≠ 0 := fun h ↦ he (mem_cls.mpr h)
    have h12 : ∀ t : Fin 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
    rcases h12 _ h0 with h | h
    · have r1 := p.1 h
      have r2 := q.1 h
      exact csne _ _ (by rw [← r2, r1])
    · have r1 := p.2 h
      have r2 := q.2 h
      exact csne _ _ (by omega)
  · refine Finset.disjoint_left.mpr fun e h h' ↦ ?_
    have := (mem_cls.mp h).symm.trans (mem_cls.mp h')
    exact absurd this (by decide)
  · rcases vertex_cases x with hx | ⟨x', rfl⟩
    · exact dB 1 x hx
    · exact (dL x').trans (hL x')
  · exact (hFs e).1 (mem_cls.mp he)
  · exact (hFs e).2 fun h ↦ he (mem_cls.mpr h)
  · rcases vertex_cases x with hx | ⟨x', rfl⟩
    · exact hFB x hx
    · obtain ⟨u1, u2, u3⟩ := agrees_at hr hF x'
      have := hFd x'
      rw [div_perm] at this ⊢
      rw [u1, u2, u3]
      exact this
  · exact (hUs e).1 (mem_cls.mp he)
  · exact (ends e).1.1 (mem_cls.mp he)
  · have h12 : ∀ t : Fin 3, t ≠ 0 → t ≠ 1 → t = 2 := by decide
    rw [(ends e).1.2 (h12 _ (fun h ↦ he (mem_cls.mpr h)) fun h ↦ he' (mem_cls.mpr h)), cs]
    split_ifs <;> rfl
  · ext x
    simp only [missed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      rcases vertex_cases x with hx | ⟨x', rfl⟩
      · have := dB 0 x hx
        omega
      · exact ⟨x', (dM x').symm.trans h, rfl⟩
    · rintro ⟨x', h, rfl⟩
      exact (dM x').trans h

end JPair
end FrankPermutation
end GraphPuzzles
