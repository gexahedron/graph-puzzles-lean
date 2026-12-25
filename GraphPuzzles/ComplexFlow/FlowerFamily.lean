module

public import GraphPuzzles.ComplexFlow.Flower
public import GraphPuzzles.ComplexFlow.Attain

@[expose] public section

/-!
# The flower snarks `J_n`: `φ_c(J_n) ≤ 2.387893647 < φ_c(J₃)` for odd `n ≥ 5`

Isaacs' flower snark `J_n` (`flowerJ n`) has vertices `aᵢ`, `bᵢ`, `cᵢ`, `dᵢ` (`i ∈ ℤ/n`), the
claws `aᵢbᵢ, aᵢcᵢ, aᵢdᵢ`, the `n`-cycle `b₀ ⋯ b_{n-1}` and the `2n`-cycle
`c₀ ⋯ c_{n-1} d₀ ⋯ d_{n-1}`.  We write the `2n`-cycle as `z₀ ⋯ z_{2n-1}`, so `cᵢ = zᵢ` and
`dᵢ = z_{n+i}`.  `flowerJ 3` is isomorphic to `flowerJ3` (`j3FamilyIso`).

**Flows from block data.**  Every pair `B : ℤ/n → ℂ`, `Z : ℤ/2n → ℂ` gives an edge function
(`chainFlow`): `B i` on `bᵢb_{i+1}`, `Z m` on `z_m z_{m+1}`, and the differences `B i - B (i-1)`,
`Z m - Z (m-1)` on the claws `aᵢbᵢ`, `aᵢ z_m`.  It is a flow when the three claw values at each
`aᵢ` sum to zero (`isVFlow_chainFlow`).

**The flow.**  The paper uses Corollary 4 of Mattiolo and Rajník (MR26: `φ_c(J_n)` is
nonincreasing in odd `n`) with the numerical flow of MMRT23, Proposition 17, on `J₅`.  That flow
is given only numerically, so we construct our own exact flow instead.  Its data are six triples
`X₀, …, X₅` of Gaussian integers (`XJ`) of the same sum, with `X₅ = (x, z, y)` for
`X₀ = (x, y, z)`; block `i` of `J_n` (`n = 2k + 5`) carries `X_{idx i}` on its incoming and
`X_{idx (i+1)}` on its outgoing edges, where `idx = 0, 1, 0, 1, …, 0, 1, 2, 3, 4, 5`
(`jidx k`).  This is MR26's Lemma 3 (insert a block and its reverse) applied `k` times to a flow
on `J₅`.  All edge values, divided by `√m₀` for `m₀ = 99999983807753`, have lengths in
`[1, 1.387893647]` (`flowJ_norm`), checked in exact integer arithmetic.  Hence
`φ_c(J_n) ≤ 2.387893647 < 1 + √(7/3) = φ_c(J₃)` (`phiC_flowerJ_lt`).
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph

/-! ### The graphs -/

section Family

variable (n : ℕ) [NeZero n]

/-- Vertices of `J_n`: `aᵢ`, `bᵢ` and `z_m` (`cᵢ = zᵢ`, `dᵢ = z_{n+i}`). -/
abbrev JV := Fin n ⊕ Fin n ⊕ Fin (2 * n)

/-- Edges of `J_n`: the claws `aᵢbᵢ`, the claws `aᵢz_{i + n k}` (`k = 0, 1`), the cycle `b`, the
cycle `z`. -/
abbrev JE := Fin n ⊕ (Fin 2 × Fin n) ⊕ Fin n ⊕ Fin (2 * n)

/-- The two ends of each edge. -/
def jEnds : JE n → Fin 2 → JV n
  | .inl i => ![.inl i, .inr (.inl i)]
  | .inr (.inl p) => ![.inl p.2, .inr (.inr (finProdFinEquiv p))]
  | .inr (.inr (.inl i)) => ![.inr (.inl i), .inr (.inl (i + 1))]
  | .inr (.inr (.inr m)) => ![.inr (.inr m), .inr (.inr (m + 1))]

/-- **Isaacs' flower snark `J_n`.** -/
def flowerJ : LoopMultigraph (JV n) (JE n) := ⟨jEnds n⟩

variable {n}

/-- The edge function of block data `B`, `Z`. -/
def chainFlow (B : Fin n → ℂ) (Z : Fin (2 * n) → ℂ) : JE n → ℂ
  | .inl i => B i - B (i - 1)
  | .inr (.inl p) => Z (finProdFinEquiv p) - Z (finProdFinEquiv p - 1)
  | .inr (.inr (.inl i)) => B i
  | .inr (.inr (.inr m)) => Z m

theorem sum_ite_add_one {N : ℕ} [NeZero N] (g : Fin N → ℂ) (j : Fin N) :
    (∑ i : Fin N, if i + 1 = j then g i else 0) = g (j - 1) := by
  rw [Finset.sum_eq_single (j - 1)]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    intro h; apply hb; rw [← h]; simp
  · simp

theorem sum_ite_fpe {N : ℕ} [NeZero N] (g : Fin 2 × Fin N → ℂ) (m : Fin (2 * N)) :
    (∑ p : Fin 2 × Fin N, if finProdFinEquiv p = m then g p else 0) =
      g (finProdFinEquiv.symm m) := by
  simp only [← Equiv.eq_symm_apply]
  simp

theorem sum_ite_snd {N : ℕ} [NeZero N] (g : Fin 2 × Fin N → ℂ) (j : Fin N) :
    (∑ p : Fin 2 × Fin N, if p.2 = j then g p else 0) = g (0, j) + g (1, j) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

/-- **Kirchhoff's law for block data.** If the three claw values at every `aᵢ` sum to zero, the
edge function `chainFlow B Z` is a flow on `J_n`. -/
theorem isVFlow_chainFlow (B : Fin n → ℂ) (Z : Fin (2 * n) → ℂ)
    (h : ∀ i, (B i - B (i - 1)) + (Z (finProdFinEquiv (0, i)) - Z (finProdFinEquiv (0, i) - 1)) +
      (Z (finProdFinEquiv (1, i)) - Z (finProdFinEquiv (1, i) - 1)) = 0) :
    IsVFlow (flowerJ n) (chainFlow B Z) := by
  intro v
  unfold inflowV
  rw [Finset.sum_sub_distrib]
  simp only [Fintype.sum_sum_type]
  rcases v with j | j | m
  · simp only [flowerJ, jEnds, chainFlow, Matrix.cons_val_zero, Matrix.cons_val_one,
      reduceCtorEq, ite_false, Finset.sum_const_zero, Sum.inl.injEq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero]
    rw [sum_ite_snd (fun p ↦ Z (finProdFinEquiv p) - Z (finProdFinEquiv p - 1)) j]
    linear_combination -(h j)
  · simp only [flowerJ, jEnds, chainFlow, Matrix.cons_val_zero, Matrix.cons_val_one,
      reduceCtorEq, ite_false, Finset.sum_const_zero, Sum.inl.injEq,
      Sum.inr.injEq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add, add_zero]
    rw [sum_ite_add_one B j]
    ring
  · simp only [flowerJ, jEnds, chainFlow, Matrix.cons_val_zero, Matrix.cons_val_one,
      reduceCtorEq, ite_false, Finset.sum_const_zero,
      Sum.inr.injEq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add]
    rw [sum_ite_fpe (fun p ↦ Z (finProdFinEquiv p) - Z (finProdFinEquiv p - 1)) m,
      sum_ite_add_one Z m]
    simp only [Equiv.apply_symm_apply]
    ring

end Family

/-! ### `J₃` -/

/-- The vertex map `V(J₃) → Fin 12`: `aᵢ ↦ i`, `bᵢ ↦ 3 + i`, `z_m ↦ 6 + m`. -/
def j3vmap : JV 3 → Fin 12
  | .inl i => ⟨i, by omega⟩
  | .inr (.inl i) => ⟨3 + i, by omega⟩
  | .inr (.inr m) => ⟨6 + m, by have := m.isLt; omega⟩

/-- The edge map `E(J₃) → Fin 18`. -/
def j3emap : JE 3 → Fin 18
  | .inl i => ⟨3 * i, by omega⟩
  | .inr (.inl p) => ⟨3 * p.2 + 1 + p.1, by omega⟩
  | .inr (.inr (.inl i)) => ⟨9 + i, by omega⟩
  | .inr (.inr (.inr m)) => ⟨12 + m, by have := m.isLt; omega⟩

theorem j3vmap_bij : Function.Bijective j3vmap := by decide
theorem j3emap_bij : Function.Bijective j3emap := by decide

theorem j3_family_map : ∀ (e : JE 3) (i : Fin 2),
    j3vmap ((flowerJ 3).endAt e i) = flowerJ3.endAt (j3emap e) i := by
  decide

/-- **`flowerJ 3 ≅ flowerJ3`.** -/
noncomputable def j3FamilyIso : EndpointIso (flowerJ 3) flowerJ3 where
  vertexEquiv := Equiv.ofBijective _ j3vmap_bij
  edgeEquiv := Equiv.ofBijective _ j3emap_bij
  endEquiv _ := Equiv.refl _
  map_endAt e i := j3_family_map e i

theorem phiC_flowerJ_three : phiC (flowerJ 3) = 1 + RR := by
  rw [phiC_congr j3FamilyIso, flower_J3.2.2]

/-! ### The exact flow -/

/-- A Gaussian integer as a complex number. -/
noncomputable def gz (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem gz_sub (p q : ℤ × ℤ) : gz p - gz q = gz (p - q) := by
  simp only [gz, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem normSq_gz (p : ℤ × ℤ) : Complex.normSq (gz p) = ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by
  have := Complex.normSq_add_mul_I (p.1 : ℝ) (p.2 : ℝ)
  simp only [gz]
  push_cast at this ⊢
  exact_mod_cast this

/-- The six triples `X₀, …, X₅`. -/
def XJ : Fin 6 → Fin 3 → ℤ × ℤ :=
  ![![(11354545, -3898767), (-2989258, 13553184), (8819274, -5276330)],
    ![(5200665, 8541258), (8830941, 9352869), (3152955, -13516040)],
    ![(-8458023, 11003923), (13860754, 709897), (11781830, -7335733)],
    ![(1484239, 9930869), (6003690, -7997231), (9696632, 2444449)],
    ![(12497808, 6035665), (-2209503, -13701918), (6896256, 12044340)],
    ![(11354545, -3898767), (8819274, -5276330), (-2989258, 13553184)]]

/-- `X₅` is `X₀` with its last two entries exchanged. -/
theorem XJ_twist : XJ 5 0 = XJ 0 0 ∧ XJ 5 1 = XJ 0 2 ∧ XJ 5 2 = XJ 0 1 := by decide

/-- All six triples have the same sum. -/
theorem XJ_sum : ∀ a b : Fin 6, XJ a 0 + XJ a 1 + XJ a 2 = XJ b 0 + XJ b 1 + XJ b 2 := by
  decide

/-- The block indices `0, 1, 0, 1, …, 0, 1, 2, 3, 4, 5` for `n = 2k + 5`. -/
def jidx (k j : ℕ) : Fin 6 :=
  if j ≤ 2 * k then (if j % 2 = 0 then 0 else 1) else ⟨min (j - 2 * k) 5, by omega⟩

theorem jidx_zero (k : ℕ) : jidx k 0 = 0 := by simp [jidx]

theorem jidx_last (k : ℕ) : jidx k (2 * k + 5) = 5 := by
  unfold jidx; rw [ite_eq_right (by omega)]; ext; simp

/-- The steps of the index sequence. -/
def jsteps : List (Fin 6 × Fin 6) := [(0, 1), (1, 0), (1, 2), (2, 3), (3, 4), (4, 5)]

theorem jidx_step {k j : ℕ} (hj : j < 2 * k + 5) : (jidx k j, jidx k (j + 1)) ∈ jsteps := by
  simp only [jsteps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  unfold jidx
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.isValue] <;>
    first
    | omega
    | (simp; done)
    | (simp; omega)

/-- The squared-length bounds on the possible edge values. -/
def m0 : ℤ := 99999983807753

/-- `ρ = 1.387893647`, as `ρN / 10⁹`. -/
def ρN : ℤ := 1387893647

def goodB (p : ℤ × ℤ) : Bool :=
  decide (m0 ≤ p.1 ^ 2 + p.2 ^ 2) && decide ((p.1 ^ 2 + p.2 ^ 2) * 10 ^ 18 ≤ ρN ^ 2 * m0)

theorem good_conn : ∀ a : Fin 6, ∀ c : Fin 3, goodB (XJ a c) = true := by decide +kernel

theorem good_step : ∀ s ∈ jsteps, ∀ c : Fin 3, goodB (XJ s.2 c - XJ s.1 c) = true := by
  decide +kernel

section Data

variable (k : ℕ)

/-- `n = 2k + 5`. -/
abbrev nk : ℕ := 2 * k + 5

instance : NeZero (nk k) := ⟨by unfold nk; omega⟩

/-- The outgoing values of block `i` on `bᵢb_{i+1}`. -/
noncomputable def BJ (i : Fin (nk k)) : ℂ := gz (XJ (jidx k (i.val + 1)) 0)

/-- The values on the `2n`-cycle. -/
noncomputable def ZJ (m : Fin (2 * nk k)) : ℂ :=
  if m.val < nk k then gz (XJ (jidx k (m.val + 1)) 1) else gz (XJ (jidx k (m.val - nk k + 1)) 2)

theorem val_sub_one {N : ℕ} [NeZero N] (h : 1 < N) (i : Fin N) :
    (i - 1).val = if i.val = 0 then N - 1 else i.val - 1 := by
  rw [Fin.val_sub, Fin.val_one', Nat.mod_eq_of_lt h]
  split_ifs with h0
  · rw [h0, add_zero, Nat.mod_eq_of_lt (by omega)]
  · rw [show N - 1 + i.val = (i.val - 1) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem BJ_prev (i : Fin (nk k)) : BJ k (i - 1) = gz (XJ (jidx k i.val) 0) := by
  have hnk : nk k = 2 * k + 5 := rfl
  unfold BJ
  rw [val_sub_one (by omega)]
  split_ifs with h0
  · rw [h0, jidx_zero, show nk k - 1 + 1 = 2 * k + 5 by omega, jidx_last, XJ_twist.1]
  · rw [show i.val - 1 + 1 = i.val by omega]

theorem fpe_zero (i : Fin (nk k)) : (finProdFinEquiv ((0 : Fin 2), i)).val = i.val := by
  simp [finProdFinEquiv_apply_val]

theorem fpe_one (i : Fin (nk k)) : (finProdFinEquiv ((1 : Fin 2), i)).val = i.val + nk k := by
  simp [finProdFinEquiv_apply_val]

theorem fpe_zero_sub (i : Fin (nk k)) : (finProdFinEquiv ((0 : Fin 2), i) - 1).val =
    if i.val = 0 then 2 * nk k - 1 else i.val - 1 := by
  have hnk : nk k = 2 * k + 5 := rfl
  rw [val_sub_one (by omega), fpe_zero]

theorem fpe_one_sub (i : Fin (nk k)) : (finProdFinEquiv ((1 : Fin 2), i) - 1).val =
    i.val + nk k - 1 := by
  have hnk : nk k = 2 * k + 5 := rfl
  rw [val_sub_one (by omega), fpe_one, ite_eq_right (by omega)]

theorem ZJ_c (i : Fin (nk k)) :
    ZJ k (finProdFinEquiv (0, i)) = gz (XJ (jidx k (i.val + 1)) 1) ∧
      ZJ k (finProdFinEquiv (0, i) - 1) = gz (XJ (jidx k i.val) 1) := by
  have hnk : nk k = 2 * k + 5 := rfl
  constructor
  · unfold ZJ
    rw [fpe_zero, ite_eq_left i.isLt]
  · unfold ZJ
    rw [fpe_zero_sub]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega), h0, jidx_zero,
        show 2 * nk k - 1 - nk k + 1 = 2 * k + 5 by omega, jidx_last, XJ_twist.2.2]
    · rw [ite_eq_right h0, ite_eq_left (by omega), show i.val - 1 + 1 = i.val by omega]

theorem ZJ_d (i : Fin (nk k)) :
    ZJ k (finProdFinEquiv (1, i)) = gz (XJ (jidx k (i.val + 1)) 2) ∧
      ZJ k (finProdFinEquiv (1, i) - 1) = gz (XJ (jidx k i.val) 2) := by
  have hnk : nk k = 2 * k + 5 := rfl
  constructor
  · unfold ZJ
    rw [fpe_one, ite_eq_right (by omega), show i.val + nk k - nk k + 1 = i.val + 1 by omega]
  · unfold ZJ
    rw [fpe_one_sub]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left (by omega), h0, jidx_zero, show 0 + nk k - 1 + 1 = 2 * k + 5 by omega,
        jidx_last, XJ_twist.2.1]
    · rw [ite_eq_right (by omega), show i.val + nk k - 1 - nk k + 1 = i.val by omega]

/-- The flow on `J_{2k+5}`, before scaling. -/
noncomputable def gJ : JE (nk k) → ℂ := chainFlow (BJ k) (ZJ k)

theorem isVFlow_gJ : IsVFlow (flowerJ (nk k)) (gJ k) := by
  apply isVFlow_chainFlow
  intro i
  rw [BJ_prev, (ZJ_c k i).1, (ZJ_c k i).2, (ZJ_d k i).1, (ZJ_d k i).2]
  unfold BJ
  rw [gz_sub, gz_sub, gz_sub]
  have h := XJ_sum (jidx k (i.val + 1)) (jidx k i.val)
  have : XJ (jidx k (i.val + 1)) 0 - XJ (jidx k i.val) 0 +
      (XJ (jidx k (i.val + 1)) 1 - XJ (jidx k i.val) 1) +
      (XJ (jidx k (i.val + 1)) 2 - XJ (jidx k i.val) 2) = 0 := by
    rw [← sub_eq_zero] at h; rw [← h]; abel
  have e := congrArg gz this
  simp only [gz, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at e ⊢
  push_cast at e ⊢
  linear_combination e

/-- Every value of `gJ` is a good Gaussian integer. -/
theorem gJ_good (e : JE (nk k)) : ∃ p : ℤ × ℤ, gJ k e = gz p ∧ goodB p = true := by
  rcases e with i | ⟨c, i⟩ | i | m
  · refine ⟨XJ (jidx k (i.val + 1)) 0 - XJ (jidx k i.val) 0, ?_, ?_⟩
    · simp only [gJ, chainFlow]; rw [BJ_prev]; unfold BJ; rw [gz_sub]
    · exact good_step _ (jidx_step i.isLt) 0
  · fin_cases c
    · refine ⟨XJ (jidx k (i.val + 1)) 1 - XJ (jidx k i.val) 1, ?_, ?_⟩
      · simp only [gJ, chainFlow, Fin.zero_eta]; rw [(ZJ_c k i).1, (ZJ_c k i).2, gz_sub]
      · exact good_step _ (jidx_step i.isLt) 1
    · refine ⟨XJ (jidx k (i.val + 1)) 2 - XJ (jidx k i.val) 2, ?_, ?_⟩
      · simp only [gJ, chainFlow, Fin.mk_one]; rw [(ZJ_d k i).1, (ZJ_d k i).2, gz_sub]
      · exact good_step _ (jidx_step i.isLt) 2
  · exact ⟨_, rfl, good_conn _ 0⟩
  · simp only [gJ, chainFlow, ZJ]
    split_ifs
    · exact ⟨_, rfl, good_conn _ 1⟩
    · exact ⟨_, rfl, good_conn _ 2⟩

/-- The scaled flow `gJ / √m₀`. -/
noncomputable def fJ (e : JE (nk k)) : ℂ := ((Real.sqrt (m0 : ℝ))⁻¹ : ℝ) * gJ k e

theorem flowJ_norm (e : JE (nk k)) :
    1 ≤ ‖fJ k e‖ ∧ ‖fJ k e‖ ≤ (ρN : ℝ) / 10 ^ 9 := by
  obtain ⟨p, hp, hg⟩ := gJ_good k e
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨h1, h2⟩ := hg
  have hm : (0 : ℝ) < m0 := by norm_num [m0]
  have hs : Real.sqrt (m0 : ℝ) ^ 2 = m0 := Real.sq_sqrt hm.le
  have hsp : 0 < Real.sqrt (m0 : ℝ) := Real.sqrt_pos.mpr hm
  have hN : ‖gz p‖ ^ 2 = ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by rw [Complex.sq_norm, normSq_gz]
  have hf : ‖fJ k e‖ * Real.sqrt (m0 : ℝ) = ‖gz p‖ := by
    rw [fJ, hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsp)]
    field_simp
  have h1' : ((m0 : ℤ) : ℝ) ≤ ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) * 10 ^ 18 ≤ (ρN : ℝ) ^ 2 * (m0 : ℝ) := by
    exact_mod_cast h2
  have hx := norm_nonneg (fJ k e)
  have hsq : ‖fJ k e‖ ^ 2 * (m0 : ℝ) = ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by
    rw [← hN, ← hf, mul_pow, hs]
  have hρ : (0 : ℝ) < ρN := by norm_num [ρN]
  have hge : 1 ≤ ‖fJ k e‖ ^ 2 :=
    le_of_mul_le_mul_right (by rw [one_mul, hsq]; exact h1') hm
  constructor
  · nlinarith
  · have : ‖fJ k e‖ ^ 2 ≤ ((ρN : ℝ) / 10 ^ 9) ^ 2 := by
      rw [div_pow]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [sq_nonneg (‖fJ k e‖ - ρN / 10 ^ 9), sq_nonneg (‖fJ k e‖ + ρN / 10 ^ 9)]

theorem isRFlow_fJ : IsRFlow (flowerJ (nk k)) (1 + (ρN : ℝ) / 10 ^ 9) (fJ k) := by
  refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
  · have := inflowV_map (AddMonoidHom.mulLeft ((((Real.sqrt (m0 : ℝ))⁻¹ : ℝ)) : ℂ))
      (flowerJ (nk k)) (gJ k) v
    simp only [AddMonoidHom.coe_mulLeft] at this
    change inflowV (flowerJ (nk k)) (fun e ↦ _ * gJ k e) v = 0
    rw [this, isVFlow_gJ k v, mul_zero]
  · obtain ⟨h1, h2⟩ := flowJ_norm k e
    exact ⟨h1, by linarith⟩

end Data

theorem phiC_flowerJ_congr {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    phiC (flowerJ n) = phiC (flowerJ m) := by
  subst h; rfl

/-- **`φ_c(J_n) ≤ 2.387893647`** for every odd `n ≥ 5`. -/
theorem phiC_flowerJ_le (n : ℕ) [NeZero n] (hn : Odd n) (h5 : 5 ≤ n) :
    phiC (flowerJ n) ≤ 2387893647 / 10 ^ 9 := by
  obtain ⟨j, rfl⟩ := hn
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hn : 2 * (k + 2) + 1 = nk k := by unfold nk; ring
  rw [phiC_flowerJ_congr hn]
  have hmem : (1 + (ρN : ℝ) / 10 ^ 9) ∈ {r : ℝ | ∃ f : JE (nk k) → ℂ,
      IsRFlow (flowerJ (nk k)) r f} := ⟨fJ k, isRFlow_fJ k⟩
  have hle := (flowNum_isLeast (M := ℂ) (flowerJ (nk k)) ⟨_, _, isRFlow_fJ k⟩).2 hmem
  unfold phiC
  calc flowNum ℂ (flowerJ (nk k)) ≤ 1 + (ρN : ℝ) / 10 ^ 9 := hle
    _ = 2387893647 / 10 ^ 9 := by norm_num [ρN]

/-- **`φ_c(J₃) > φ_c(J_n)`** for every odd `n ≥ 5`: `φ_c(J_n) ≤ 2.387893647 < 1 + √(7/3)`. -/
theorem phiC_flowerJ_lt (n : ℕ) [NeZero n] (hn : Odd n) (h5 : 5 ≤ n) :
    phiC (flowerJ n) ≤ 2387893647 / 10 ^ 9 ∧ (2387893647 / 10 ^ 9 : ℝ) < 1 + RR ∧
      phiC (flowerJ n) < phiC (flowerJ 3) := by
  have h1 := phiC_flowerJ_le n hn h5
  have h2 : (2387893647 / 10 ^ 9 : ℝ) < 1 + RR := by
    have := RR_pos; have := RR_sq
    nlinarith
  exact ⟨h1, h2, by rw [phiC_flowerJ_three]; linarith⟩

end GraphPuzzles.ComplexFlow
