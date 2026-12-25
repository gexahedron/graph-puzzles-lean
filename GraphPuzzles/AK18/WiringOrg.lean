module

public import GraphPuzzles.AK18.WiringEnds

@[expose] public section

/-!
# Strands of a wiring diagram and the degrees of its configured graphs

`org c p` is the initial position of the strand at position `p` after `c` crossings.  The vertex
map `psi` sends every vertex of the uncrossed configuration `κ ≡ U` to the star where its strand
starts (`psi_segV`); `rk` is a rank that grows along each strand (`rk_segV`).

The degrees of the configured graph: stars `|star⁻¹ s|`, segments `2`, caps `|capOf⁻¹ t|`,
gadget vertices `2` in the configuration `U` (`degree_wU`), by lower bounds and the handshake
count.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function Equiv GraphPuzzles.Planarity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace Wiring

variable {m N : ℕ} (W : Wiring m N) {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
  [DecidableEq T] (star : Fin m → S) (capOf : Fin m → T)

/-- The initial position of the strand at position `p` after `c` crossings. -/
def org : ℕ → Fin m → Fin m
  | 0, p => p
  | c + 1, p => if h : c < N then org c (swap (W.low ⟨c, h⟩) (W.up ⟨c, h⟩) p) else org c p

theorem org_succ (c : Fin N) (p : Fin m) :
    W.org (c.val + 1) p = W.org c.val (swap (W.low c) (W.up c) p) := by
  rw [org, dite_eq_left c.isLt]

theorem org_succ_low (c : Fin N) : W.org (c.val + 1) (W.low c) = W.org c.val (W.up c) := by
  rw [org_succ, swap_apply_left]

theorem org_succ_up (c : Fin N) : W.org (c.val + 1) (W.up c) = W.org c.val (W.low c) := by
  rw [org_succ, swap_apply_right]

theorem org_succ_skip (c : Fin N) {p : Fin m} (h : ¬ W.hit c p) :
    W.org (c.val + 1) p = W.org c.val p := by
  rw [org_succ, swap_apply_of_ne_of_ne (fun h' ↦ h (Or.inl h'.symm)) (fun h' ↦ h (Or.inr h'.symm))]

/-- The vertex type of the configured graphs. -/
abbrev WVt (_m N : ℕ) (S T : Type*) := WV S T N ⊕ (Fin N × Fin 3)

/-- The star vertex of the strand from position `x`. -/
def sv (x : Fin m) : WVt m N S T := Sum.inl (Sum.inl (star x))

/-- Every vertex goes to the star where its strand starts; `capPos t` is the final position at
the first end of the cap `t`. -/
def psi (capPos : T → Fin m) : WVt m N S T → WVt m N S T
  | Sum.inl (Sum.inl s) => Sum.inl (Sum.inl s)
  | Sum.inl (Sum.inr (Sum.inl (c, j))) =>
      sv (N := N) (T := T) star (W.org (c.val + 1) (if j = 0 then W.low c else W.up c))
  | Sum.inl (Sum.inr (Sum.inr t)) => sv (N := N) (T := T) star (W.org N (capPos t))
  | Sum.inr (c, j) => sv (N := N) (T := T) star (W.org c.val (if j = 0 then W.low c else W.up c))

/-- The rank: stars `0`, gadget `c` at `3c+1`, `3c+2`, its segments at `3c+3`, caps at `3N+4`. -/
def rk : WVt m N S T → ℕ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr (Sum.inl (c, _))) => 3 * c.val + 3
  | Sum.inl (Sum.inr (Sum.inr _)) => 3 * N + 4
  | Sum.inr (c, j) => if j = 2 then 3 * c.val + 2 else 3 * c.val + 1

theorem segV_zero (p : Fin m) : W.segV (T := T) star 0 p = Sum.inl (star p) := rfl

theorem psi_segV (capPos : T → Fin m) : ∀ c, c ≤ N → ∀ p : Fin m,
    W.psi star capPos (Sum.inl (W.segV star c p)) = sv (N := N) (T := T) star (W.org c p) := by
  intro c
  induction c with
  | zero => intro _ p; rfl
  | succ c ih =>
    intro hc p
    set c' : Fin N := ⟨c, by omega⟩
    by_cases hh : W.hit c' p
    · by_cases hl : W.low c' = p
      · subst hl
        rw [show c + 1 = c'.val + 1 from rfl, W.segV_low]
        simp [psi]
      · have hu : W.up c' = p := hh.resolve_left hl
        subst hu
        rw [show c + 1 = c'.val + 1 from rfl, W.segV_up]
        simp [psi]
    · rw [show c + 1 = c'.val + 1 from rfl, W.segV_skip star c' hh, W.org_succ_skip c' hh]
      exact ih (by omega) p

theorem rk_segV : ∀ c, c ≤ N → ∀ p : Fin m,
    rk (m := m) (S := S) (T := T) (Sum.inl (W.segV star c p)) ≤ 3 * c := by
  intro c
  induction c with
  | zero => intro _ p; simp [segV_zero, rk]
  | succ c ih =>
    intro hc p
    set c' : Fin N := ⟨c, by omega⟩
    by_cases hh : W.hit c' p
    · by_cases hl : W.low c' = p
      · subst hl
        rw [show c + 1 = c'.val + 1 from rfl, W.segV_low]
        simp [rk, c']; omega
      · have hu : W.up c' = p := hh.resolve_left hl
        subst hu
        rw [show c + 1 = c'.val + 1 from rfl, W.segV_up]
        simp [rk, c']; omega
    · rw [show c + 1 = c'.val + 1 from rfl, W.segV_skip star c' hh]
      exact le_trans (ih (by omega) p) (by show 3 * c ≤ 3 * (c + 1); omega)

/-! ### Degrees -/

variable (κ : Fin N → Cfg)

theorem card_le_degree_star (s : S) :
    Fintype.card {p // star p = s} ≤ (W.wG star capOf κ).degree (Sum.inl (Sum.inl s)) := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  refine Fintype.card_le_of_injective (fun p ↦ ⟨(W.next 0 p.1, 0), ?_⟩) ?_
  · rw [W.vertex_next_zero star capOf κ 0 (Nat.zero_le _), segV_zero, p.2]
  · intro p q h
    exact Subtype.ext (W.next_injective 0 (congrArg (fun x ↦ x.1.1) h))

theorem card_le_degree_cap (t : T) :
    Fintype.card {p // capOf p = t} ≤ (W.wG star capOf κ).degree (Sum.inl (Sum.inr (Sum.inr t))) := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  refine Fintype.card_le_of_injective (fun p ↦ ⟨(Sum.inl p.1, 1), ?_⟩) ?_
  · rw [W.vertex_hub, p.2]
  · intro p q h
    exact Subtype.ext (Sum.inl_injective (congrArg (fun x ↦ x.1.1) h))

theorem two_le_degree_seg (c : Fin N) (j : Fin 2) :
    2 ≤ (W.wG star capOf κ).degree (Sum.inl (Sum.inr (Sum.inl (c, j)))) := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  have key : ∀ (a b : HalfEdge (WE m N)), a ≠ b →
      (W.wG star capOf κ).vertex a = Sum.inl (Sum.inr (Sum.inl (c, j))) →
      (W.wG star capOf κ).vertex b = Sum.inl (Sum.inr (Sum.inl (c, j))) →
      2 ≤ Fintype.card {h // (W.wG star capOf κ).vertex h = Sum.inl (Sum.inr (Sum.inl (c, j)))} :=
    fun a b hab ha hb ↦ Fintype.one_lt_card_iff.mpr ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h)⟩
  fin_cases j
  · refine key (pe (Fin m) c 1, 0) (W.next (c.val + 1) (W.low c), 0)
      (fun h ↦ W.next_succ_ne_pe c _ 1 (congrArg Prod.fst h).symm) rfl ?_
    rw [W.vertex_next_zero star capOf κ _ c.isLt, W.segV_low]; rfl
  · refine key (pe (Fin m) c 2, 0) (W.next (c.val + 1) (W.up c), 0)
      (fun h ↦ W.next_succ_ne_pe c _ 2 (congrArg Prod.fst h).symm) rfl ?_
    rw [W.vertex_next_zero star capOf κ _ c.isLt, W.segV_up]; rfl

theorem sum_card_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    ∑ b, Fintype.card {a // f a = b} = Fintype.card α := by
  rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

/-- The expected degrees. -/
def dExp : WVt m N S T → ℕ
  | Sum.inl (Sum.inl s) => Fintype.card {p // star p = s}
  | Sum.inl (Sum.inr (Sum.inl _)) => 2
  | Sum.inl (Sum.inr (Sum.inr t)) => Fintype.card {p // capOf p = t}
  | Sum.inr _ => 2

/-- The configuration with every crossing uncrossed. -/
abbrev wU := W.wG star capOf (fun _ ↦ .U)

theorem degree_wU (w : WVt m N S T) : (W.wU star capOf).degree w = dExp star capOf w := by
  have hle : ∀ w ∈ (Finset.univ : Finset (WVt m N S T)),
      dExp (N := N) star capOf w ≤ (W.wU star capOf).degree w := by
    rintro ((s | ⟨c, j⟩ | t) | ⟨c, j⟩) -
    · exact W.card_le_degree_star star capOf _ s
    · exact W.two_le_degree_seg star capOf _ c j
    · exact W.card_le_degree_cap star capOf _ t
    · rw [degree_cfg_inr]; show 2 ≤ Cfg.U.localDeg j; fin_cases j <;> decide
  have hsum : ∑ w, dExp (N := N) star capOf w = ∑ w, (W.wU star capOf).degree w := by
    rw [GoldenIdentity.sum_degree]
    simp only [Fintype.sum_sum_type, dExp, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      sum_card_fiber, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum w (Finset.mem_univ _)).symm

/-- The degree bound of the diagram. -/
theorem wDeg (h3 : ∀ s, Fintype.card {p // star p = s} = 3)
    (h2 : ∀ t, Fintype.card {p // capOf p = t} = 2) (v : WV S T N) :
    (W.wK star capOf).degree v + Fintype.card {ck // W.wPort star ck = v} ≤ 3 := by
  rw [← degree_cfg_inl _ _ (fun _ ↦ Cfg.U), ← wG, ← wU, degree_wU]
  rcases v with s | ⟨c, j⟩ | t
  · simp [dExp, h3]
  · simp [dExp]
  · simp [dExp, h2]

end Wiring

end GraphPuzzles.AK18
