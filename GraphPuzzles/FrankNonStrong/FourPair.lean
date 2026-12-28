module

public import GraphPuzzles.FrankNonStrong.FourJoin
public import GraphPuzzles.FrankPermutation.FOrientMain
public import GraphPuzzles.FrankPermutation.FFlowMain

@[expose] public section

/-!
# Cyclic 4-edge cuts: from two assignments to a Frank pair

* `no_exit_le`: (`fc:eq:noexit`); `sole_exit_le`: (`fc:eq:soleexit`) with the case of equality;
* `not_deletable`: (L2);
* `PassAt`, `passes_of`, `pass_zero`: the local test at one end, and (L1);
* `Glue`: colourings and directions of the two shores with the conclusions of "Joining the shores";
* `Glue.div_sum`: (`fc:eq:divergence`); `Glue.pass_port`, `Glue.pass_inner`: the local test at `B_i`.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B : Finset V} {j : Fin 4 → E} {h : E → ℤ}

/-! ### Exits -/

theorem no_exit_le (hw : ∀ e, h e ≠ 0) (hno : ¬ ∃ e, IsExit G (orientationOf h) S e) :
    (cutCard G S : ℤ) ≤ -∑ v ∈ S, divergence G h v := by
  have h1 := FFlow.outWeight_of_none G h S hno
  have h2 := FFlow.outWeight_sub G h S
  have h3 := FFlow.cutCard_le G h S hw
  omega

theorem weight_aux {C P Q A B : Prop} [Decidable C] [Decidable P] [Decidable Q] [Decidable A]
    [Decidable B] {w : ℤ} (hw : 1 ≤ w) (hcr : C ↔ (P ∧ ¬ Q) ∨ (¬ P ∧ Q)) (ha : A → C) (hb : B → C)
    (hab : ¬ (A ∧ B)) :
    (if C then 1 else 0) + ((if A then w - 1 else 0) + if B then w - 1 else 0) ≤
      (if P ∧ ¬ Q then w else 0) + if ¬ P ∧ Q then w else 0 := by
  have h1 : (if C then (1 : ℤ) else 0) + ((if A then w - 1 else 0) + if B then w - 1 else 0) ≤
      if C then w else 0 := by
    by_cases hC : C
    · by_cases hA : A
      · have hB : ¬ B := fun h ↦ hab ⟨hA, h⟩
        simp only [hC, hA, hB, ↓reduceIte]
        omega
      · simp only [hC, hA, ↓reduceIte]
        split_ifs <;> omega
    · have hA : ¬ A := fun h ↦ hC (ha h)
      have hB : ¬ B := fun h ↦ hC (hb h)
      simp only [hC, hA, hB, ↓reduceIte]
      omega
  refine h1.trans ?_
  by_cases hC : C
  · rcases hcr.1 hC with h | h
    · simp only [hC, h, ↓reduceIte, not_false_eq_true, and_self]
      omega
    · simp only [hC, h, ↓reduceIte, not_false_eq_true, and_self]
      omega
  · simp only [hC, ↓reduceIte]
    split_ifs <;> omega

/-- The bound for a sole exit `e`, with the weight of another edge of the cut. -/
theorem sole_exit_le (hw : ∀ e, h e ≠ 0) {e : E} (he : IsOnlyExit G (orientationOf h) S e) {f : E}
    (hf : Crosses G S f) (hfe : f ≠ e) :
    (cutCard G S : ℤ) - 2 + |h f| ≤ |h e| - ∑ v ∈ S, divergence G h v := by
  have h1 := FFlow.outWeight_of_only G h S e he
  have h2 := FFlow.outWeight_sub G h S
  have h3 : (cutCard G S : ℤ) + ((|h e| - 1) + (|h f| - 1)) ≤
      outWeight G h S + outWeight G h Sᶜ := by
    rw [FFlow.outWeight_eq, FFlow.outWeight_eq, ← Finset.sum_add_distrib, cutCard,
      Finset.card_filter]
    have e1 : (|h e| - 1) + (|h f| - 1) =
        ∑ x, ((if x = e then |h x| - 1 else 0) + if x = f then |h x| - 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    rw [e1]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hx := Int.one_le_abs (hw x)
    have hcr := FFlow.crosses_iff G h S x
    have hxe : x = e → Crosses G S x := fun h' ↦ hcr.2 (.inl (h' ▸ he.1))
    have hxf : x = f → Crosses G S x := fun h' ↦ h' ▸ hf
    have hboth : ¬ (x = e ∧ x = f) := fun h' ↦ hfe (h'.2.symm.trans h'.1)
    simp only [Finset.mem_compl, not_not]
    exact weight_aux hx hcr hxe hxf hboth
  omega

/-- (L2): an arc of a strong orientation that passes the local test and is not deletable is the only
exit of a shore of a cyclic cut. -/
theorem not_deletable (hG : IsSnark G) (hs : IsStrong G (orientationOf h)) {e : E}
    (hp : PassesLocal G (orientationOf h) e) (hn : ¬ IsDeletable G (orientationOf h) e) :
    ∃ S, IsOnlyExit G (orientationOf h) S e ∧ IsCyclicCut G S ∧ 4 ≤ cutCard G S := by
  have h1 := (FOrient.deletableStatement V E G (orientationOf h) hs e).1
  rw [h1, not_not] at hn
  obtain ⟨S, hS⟩ := hn
  have hc := FOrient.cyclicExitStatement V E G _ hs e S hp hS
  exact ⟨S, hS, hc, hG.cyclic S hc⟩

/-! ### The local test -/

/-- Another edge at `v` has the same direction with respect to `v` as `e`. -/
def PassAt (G : LoopMultigraph V E) (h : E → ℤ) (e : E) (v : V) : Prop :=
  ∃ f, f ≠ e ∧ 0 < valueAt G h e v * valueAt G h f v

theorem tail_of_pos {e : E} {v : V} (hv : 0 < valueAt G h e v) :
    tail G (orientationOf h) e = v := by
  unfold valueAt at hv
  rcases FFlow.ends_cases G h e with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ <;> rw [h2] <;>
    split_ifs at hv <;> first | assumption | omega

theorem head_of_neg {e : E} {v : V} (hv : valueAt G h e v < 0) :
    head G (orientationOf h) e = v := by
  unfold valueAt at hv
  rcases FFlow.ends_cases G h e with ⟨h1, -, h2, -⟩ | ⟨h1, -, h2, -⟩ <;> rw [h2] <;>
    split_ifs at hv <;> first | assumption | omega

theorem passes_of (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {e : E} (he : h e ≠ 0)
    (hp : ∀ v, AtVertex G e v → PassAt G h e v) : PassesLocal G (orientationOf h) e := by
  have hle := hl e
  have ht : 0 < valueAt G h e (tail G (orientationOf h) e) := by
    unfold valueAt
    rcases FFlow.ends_cases G h e with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ <;> rw [h2] <;>
      simp only [hle, ↓reduceIte] <;> omega
  have hh : valueAt G h e (head G (orientationOf h) e) < 0 := by
    unfold valueAt
    rcases FFlow.ends_cases G h e with ⟨h1, -, h2, -⟩ | ⟨h1, -, h2, -⟩ <;> rw [h2] <;>
      simp only [hle, ↓reduceIte] <;> omega
  constructor
  · obtain ⟨f, hf, h1⟩ := hp _ ⟨_, rfl⟩
    exact ⟨f, hf, tail_of_pos (pos_of_mul_pos_right h1 ht.le)⟩
  · obtain ⟨f, hf, h1⟩ := hp (head G (orientationOf h) e) ⟨_, rfl⟩
    exact ⟨f, hf, head_of_neg (neg_of_mul_pos_right h1 hh.le)⟩

theorem valueAt_mul {e : E} {v : V} (hv : AtVertex G e v) (h k : E → ℤ) :
    valueAt G h e v * valueAt G k e v = h e * k e := by
  rcases valueAt_sign hv with h' | h'
  · rw [h', h']
  · rw [h', h']
    ring

/-- (L1), for an assignment `h` that has at `v` the directions of `k`, where `k` has divergence
zero at `v`. -/
theorem pass_same (hG : IsSnark G) {c : E → Fin 3} (hc : IsShoreColouring G S c) {v : V}
    (hv : v ∈ S) {k : E → ℤ} (hdiv : divergence G k v = 0)
    (hsame : ∀ e, AtVertex G e v → 0 < h e * k e) {e : E} (he : AtVertex G e v) (h1 : |k e| = 1) :
    PassAt G h e v := by
  obtain ⟨s, hs, hu, hsum⟩ := star hG.simple.loopless hG.cubic hc hv
  obtain ⟨P, Q, h2, h3, h4⟩ : ∃ P Q : Fin 3, c e ≠ P ∧ c e ≠ Q ∧ P ≠ Q := by
    generalize c e = x
    revert x
    decide
  have h5 := hsum k
  rw [hdiv, sum_colours _ h2 h3 h4, ← hu e he] at h5
  have ha := abs_valueAt (U := k) he
  rw [h1] at ha
  have hnz : ∀ f, AtVertex G f v → valueAt G k f v ≠ 0 := fun f hf h0 ↦ by
    have := hsame f hf
    rw [← valueAt_mul hf, h0, mul_zero] at this
    exact lt_irrefl _ this
  have hP := hnz _ (hs P).1
  have hQ := hnz _ (hs Q).1
  have key : ∀ f, AtVertex G f v → f ≠ e → 0 < valueAt G k e v * valueAt G k f v →
      PassAt G h e v := by
    intro f hf hfe hpos
    refine ⟨f, hfe, ?_⟩
    have g1 := hsame e he
    have g2 := hsame f hf
    rw [← valueAt_mul he] at g1
    rw [← valueAt_mul hf] at g2
    have g3 := mul_pos g1 g2
    rw [show valueAt G h e v * valueAt G k e v * (valueAt G h f v * valueAt G k f v) =
      valueAt G h e v * valueAt G h f v * (valueAt G k e v * valueAt G k f v) by ring] at g3
    exact pos_of_mul_pos_left g3 hpos.le
  have hneP : s P ≠ e := fun h' ↦ h2 (by rw [← h', (hs P).2])
  have hneQ : s Q ≠ e := fun h' ↦ h3 (by rw [← h', (hs Q).2])
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 ha with h' | h'
  · by_cases hp : 0 < valueAt G k (s P) v
    · exact key _ (hs P).1 hneP (by rw [h']; omega)
    · by_cases hq : 0 < valueAt G k (s Q) v
      · exact key _ (hs Q).1 hneQ (by rw [h']; omega)
      · omega
  · by_cases hp : valueAt G k (s P) v < 0
    · exact key _ (hs P).1 hneP (by rw [h']; omega)
    · by_cases hq : valueAt G k (s Q) v < 0
      · exact key _ (hs Q).1 hneQ (by rw [h']; omega)
      · omega

/-! ### The glued assignments -/

/-- Colourings and directions of the two shores, all terminals of `Bᶜ` having the colour `X`, with
the conclusions of "Joining the shores". -/
structure Glue (G : LoopMultigraph V E) (B : Finset V) (j : Fin 4 → E) (X Y Z : Fin 3)
    (cA cB : E → Fin 3) (FA UA FB UB : E → ℤ) : Prop where
  setting : IsFourSetting G B j
  distinct : DistinctPorts G B
  XY : X ≠ Y
  XZ : X ≠ Z
  YZ : Y ≠ Z
  colA : IsShoreColouring G Bᶜ cA
  allX : ∀ i, cA (j i) = X
  colB : IsShoreColouring G B cB
  dFA : Directs G Bᶜ cA X Z FA
  dUA : Directs G Bᶜ cA Y Z UA
  dFB : Directs G B cB X Z FB
  dUB : Directs G B cB Y Z UB
  nonzero : ∀ e, joinF G B FA UA FB UB e ≠ 0 ∧ joinG G B FA UA FB UB e ≠ 0
  value : ∀ i, valueAt G (joinF G B FA UA FB UB) (j i) (innerEnd G B (j i)) =
      -valueAt G FA (j i) (innerEnd G Bᶜ (j i)) ∧
    valueAt G (joinG G B FA UA FB UB) (j i) (innerEnd G B (j i)) =
      -2 * valueAt G FA (j i) (innerEnd G Bᶜ (j i))
  divZero : ∀ x, (∀ i, x ≠ innerEnd G B (j i)) →
    divergence G (joinF G B FA UA FB UB) x = 0 ∧ divergence G (joinG G B FA UA FB UB) x = 0
  divPort : ∀ i, divergence G (joinF G B FA UA FB UB) (innerEnd G B (j i)) =
      valueAt G (joinF G B FA UA FB UB) (j i) (innerEnd G B (j i)) -
        valueAt G (fun e ↦ FB e + 2 * UB e) (j i) (innerEnd G B (j i)) ∧
    divergence G (joinG G B FA UA FB UB) (innerEnd G B (j i)) =
      valueAt G (joinG G B FA UA FB UB) (j i) (innerEnd G B (j i)) -
        valueAt G (fun e ↦ -2 * FB e + UB e) (j i) (innerEnd G B (j i))

namespace Glue

variable {X Y Z : Fin 3} {cA cB : E → Fin 3} {FA UA FB UB : E → ℤ}

theorem mk' (hJ : JoinStatement.{u, v}) (hB : IsFourSetting G B j) (hd : DistinctPorts G B)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hcA : IsShoreColouring G Bᶜ cA)
    (hX : ∀ i, cA (j i) = X) (hcB : IsShoreColouring G B cB) (hFA : Directs G Bᶜ cA X Z FA)
    (hUA : Directs G Bᶜ cA Y Z UA) (hFB : Directs G B cB X Z FB) (hUB : Directs G B cB Y Z UB) :
    Glue G B j X Y Z cA cB FA UA FB UB := by
  obtain ⟨h1, h2, h3, h4⟩ := ((hJ V E G B j hB X Y Z hXY hXZ hYZ).2 cA hcA hX).2.2 cB hcB
    FA UA FB UB hFA hUA hFB hUB
  exact ⟨hB, hd, hXY, hXZ, hYZ, hcA, hX, hcB, hFA, hUA, hFB, hUB, h1, h2, h3, h4⟩

variable (Γ : Glue G B j X Y Z cA cB FA UA FB UB)
include Γ

theorem port (i : Fin 4) : j i ∈ ports G B := num_port Γ.setting.numbering i

theorem inj {i i' : Fin 4} (h : innerEnd G B (j i) = innerEnd G B (j i')) : i = i' := by
  by_contra hne
  exact Γ.distinct _ (Γ.port i) _ (Γ.port i') (fun h' ↦ hne (Γ.setting.numbering.1 h')) h

/-- (`fc:eq:divergence`). -/
theorem div_sum (hz : ∀ x, (∀ i, x ≠ innerEnd G B (j i)) → divergence G h x = 0) (S : Finset V) :
    ∑ v ∈ S, divergence G h v =
      ∑ i, if innerEnd G B (j i) ∈ S then divergence G h (innerEnd G B (j i)) else 0 := by
  rw [← Finset.sum_image (s := Finset.univ) (g := fun i ↦ innerEnd G B (j i))
    (f := fun x ↦ if x ∈ S then divergence G h x else 0) fun a _ b _ hab ↦ Γ.inj hab,
    ← Finset.sum_filter]
  refine (Finset.sum_subset (fun x hx ↦ (Finset.mem_filter.1 hx).2) fun x hx hx' ↦
    hz x fun i hi ↦ hx' ?_).symm
  exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi.symm⟩, hx⟩

/-- Every edge has weight one in `f` or in `g`. -/
theorem weight_one (e : E) :
    |joinF G B FA UA FB UB e| = 1 ∨ |joinG G B FA UA FB UB e| = 1 := by
  unfold joinF joinG
  split_ifs with h
  · rcases fu_cases Γ.XY Γ.XZ Γ.YZ Γ.dFB Γ.dUB (.inl h.1) with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · rcases h1 with h1 | h1 <;> rw [h1, h2] <;> norm_num
    · rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  · rcases fu_cases Γ.XY Γ.XZ Γ.YZ Γ.dFA Γ.dUA (meets_compl h) with
      ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · rcases h1 with h1 | h1 <;> rw [h1, h2] <;> norm_num
    · rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- (L1) at a vertex with divergence zero. -/
theorem pass_zero (hw : ∀ e, h e ≠ 0) {x : V} (hx : divergence G h x = 0) {e : E}
    (he : AtVertex G e x) (h1 : |h e| = 1) : PassAt G h e x := by
  have hs : ∀ e, AtVertex G e x → 0 < h e * h e := fun e _ ↦ mul_self_pos.2 (hw e)
  by_cases hB : x ∈ B
  · exact pass_same Γ.setting.snark Γ.colB hB hx hs he h1
  · exact pass_same Γ.setting.snark Γ.colA (Finset.mem_compl.2 hB) hx hs he h1

/-- (L1) at `B_i`, where `h` agrees with `k` inside `B`, if the values of the joining edge have the
same sign in `h` and in `k`. -/
theorem pass_inner {k : E → ℤ} (hin : ∀ e, Inside G B e → h e = k e) (hw : ∀ e, h e ≠ 0)
    {i : Fin 4} (hk : divergence G k (innerEnd G B (j i)) = 0)
    (hsign : 0 < valueAt G h (j i) (innerEnd G B (j i)) * valueAt G k (j i) (innerEnd G B (j i)))
    {e : E} (he : AtVertex G e (innerEnd G B (j i))) (h1 : |k e| = 1) :
    PassAt G h e (innerEnd G B (j i)) := by
  refine pass_same Γ.setting.snark Γ.colB (innerEnd_mem (Γ.port i)) hk (fun e he ↦ ?_) he h1
  rcases inside_or_port (innerEnd_mem (Γ.port i)) he with h' | ⟨h', h''⟩
  · rw [← hin e h']
    exact mul_self_pos.2 (hw e)
  · obtain ⟨i', rfl⟩ := num_exists Γ.setting.numbering h'
    obtain rfl := Γ.inj h''
    rwa [valueAt_mul (innerEnd_at _)] at hsign

theorem div_fB (i : Fin 4) :
    divergence G (fun e ↦ FB e + 2 * UB e) (innerEnd G B (j i)) = 0 := by
  have hb := innerEnd_mem (Γ.port i)
  rw [div_f, Γ.dFB.2 _ hb, Γ.dUB.2 _ hb]
  rfl

theorem div_gB (i : Fin 4) :
    divergence G (fun e ↦ -2 * FB e + UB e) (innerEnd G B (j i)) = 0 := by
  have hb := innerEnd_mem (Γ.port i)
  rw [Four.div_gB, Γ.dFB.2 _ hb, Γ.dUB.2 _ hb]
  rfl

theorem f_inside {e : E} (he : Inside G B e) :
    joinF G B FA UA FB UB e = (fun e ↦ FB e + 2 * UB e) e := by simp [joinF, he]

theorem g_inside {e : E} (he : Inside G B e) :
    joinG G B FA UA FB UB e = (fun e ↦ -2 * FB e + UB e) e := by simp [joinG, he]

/-- An edge at `B_i` that is not a joining edge has both ends in `B`. -/
theorem inside_at {i : Fin 4} {e : E} (he : AtVertex G e (innerEnd G B (j i)))
    (hp : e ∉ ports G B) : Inside G B e :=
  (inside_or_port (innerEnd_mem (Γ.port i)) he).resolve_right fun h ↦ hp h.1

/-- The two ends of a joining edge. -/
theorem at_j {i : Fin 4} {x : V} (he : AtVertex G (j i) x) :
    x = innerEnd G B (j i) ∨ (x = innerEnd G Bᶜ (j i) ∧ ∀ i', x ≠ innerEnd G B (j i')) := by
  rcases (at_port (Γ.port i)).1 he with h | h
  · exact .inl h
  · exact .inr ⟨h, fun i' h' ↦
      innerEnd_compl_notMem (Γ.port i) (h ▸ h' ▸ innerEnd_mem (Γ.port i'))⟩

end Glue

end Four
end FrankNonStrong
end GraphPuzzles
