module

public import GraphPuzzles.NineHalves.S13ApaMain
public import GraphPuzzles.NineHalves.S13CloMain
public import GraphPuzzles.NineHalves.S13RecMain
public import GraphPuzzles.FiveFlowOddness.FrameBasic
public import GraphPuzzles.FiveFlowOddness.IsoBasic

@[expose] public section

/-!
# Modular flows on `E` with prescribed values on the closing edges

The flow is the
sum of a constant `r b ∈ {4, 5}` around each rim `b` and of the value `2` along the circuits of
the `2`-factor `F`. The two closing edges lie on different circuits of `F` or one of them is not in
`F`, so the directions of the circuits can be chosen to give the prescribed values.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Evn

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness

/-- If no edge of the support of a flow crosses `K`, the flow may be multiplied by one factor on
`K` and by another one outside. -/
theorem isFlow_scale {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V] [CommRing A]
    {G : LoopMultigraph V E} {d : E → A} (hd : IsFlow G d) (K : Finset V)
    (hK : ∀ e, d e ≠ 0 → (G.endAt e 0 ∈ K ↔ G.endAt e 1 ∈ K)) (s t : A) :
    IsFlow G fun e ↦ (if G.endAt e 0 ∈ K then s else t) * d e := by
  intro v
  have h : div G (fun e ↦ (if G.endAt e 0 ∈ K then s else t) * d e) v =
      (if v ∈ K then s else t) * div G d v := by
    unfold div
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
    · by_cases he : G.endAt e 0 = v
      · simp only [he, ↓reduceIte]
      · simp only [he, ↓reduceIte, mul_zero]
    · by_cases he : G.endAt e 1 = v
      · by_cases h0 : d e = 0
        · simp only [h0, mul_zero, ite_self]
        · simp only [hK e h0, he, ↓reduceIte]
      · simp only [he, ↓reduceIte, mul_zero]
  rw [h, hd v, mul_zero]

variable {q : ℕ}

theorem inl_mem {m : Bool → Bool} {b : Bool} {i : Fin q} :
    (Sum.inl (b, i) : PermE q) ∈ rimFactor q m ↔ (i.val % 2 = 1 ↔ m b = true) := by
  cases h : m b <;> simp [rimFactor, h]

theorem inr_mem {m : Bool → Bool} {i : Fin q} : (Sum.inr i : PermE q) ∈ rimFactor q m := by
  simp [rimFactor]

theorem closing_mem {m : Bool → Bool} (he : Even q) (hq : 0 < q) (b : Bool) :
    closing hq b ∈ rimFactor q m ↔ m b = true := by
  have h := Nat.even_iff.1 he
  have h1 : (q - 1) % 2 = 1 := by omega
  rw [closing, inl_mem]
  simp only [h1, true_iff]

/-- `F` is a `2`-factor. -/
theorem degreeIn_rimFactor (ρ : Equiv.Perm (Fin q)) (he : Even q) (m : Bool → Bool)
    (v : Bool × Fin q) : (permGraph ρ).degreeIn (rimFactor q m) v = 2 := by
  obtain ⟨b, i⟩ := v
  obtain ⟨j, rfl⟩ := (finRotate q).surjective i
  rw [Path.degreeIn_perm, Equiv.symm_apply_apply]
  simp only [inl_mem, inr_mem, Tait.rotate_val, ↓reduceIte]
  have := j.isLt
  have := Nat.even_iff.1 he
  have h1 : (if j.val + 1 = q then 0 else j.val + 1) % 2 = 1 ↔ ¬ j.val % 2 = 1 := by
    split_ifs with h2
    · have h3 : j.val % 2 = 1 := by omega
      simp [h3]
    · omega
  simp only [h1]
  by_cases h2 : j.val % 2 = 1 <;> by_cases h3 : m b = true <;> simp [h2, h3]

/-- Constant values around the two rims give a flow. -/
theorem isFlow_rims (ρ : Equiv.Perm (Fin q)) (r : Bool → ZMod 9) :
    IsFlow (permGraph ρ) (Sum.elim (fun x ↦ r x.1) fun _ ↦ 0 : PermE q → ZMod 9) := by
  rintro ⟨_ | _, i⟩
  · rw [S13Rec.div_false ((finRotate q).apply_symm_apply i)]
    simp
  · rw [S13Rec.div_true ((finRotate q).apply_symm_apply i) (ρ.apply_symm_apply i)]
    simp

/-- The choice of the rim value `r`, of the matching and of the direction for the value `x`. -/
theorem exists_choice : ∀ x ∈ S9, ∃ r : ZMod 9, (r = 4 ∨ r = 5) ∧
    ∃ m : Bool, ∃ s : ZMod 9, (s = 1 ∨ s = -1) ∧ r + (if m then 2 * s else 0) = x := by
  decide

theorem values : ∀ r : ZMod 9, (r = 4 ∨ r = 5) → ∀ c : ZMod 9,
    (c = 0 ∨ c = 1 ∨ c = -1) → r + 2 * c ∈ S9 := by
  decide

/-- A vertex set that separates the two closing edges in `F`. -/
theorem exists_separator (ρ : Equiv.Perm (Fin q)) (hq : 0 < q) (he : Even q) (h4 : 4 ≤ q)
    (hC : ¬ IsColourable (permGraph (capPerm ρ))) (m : Bool → Bool) :
    ∃ K : Finset (Bool × Fin q),
      (∀ e ∈ rimFactor q m, ¬ Crosses (permGraph ρ) K e) ∧
      (m false = true → (false, ⟨0, hq⟩) ∈ K) ∧ (m true = true → (true, ⟨0, hq⟩) ∉ K) := by
  cases h0 : m false
  · exact ⟨∅, fun e _ ↦ by simp [Crosses], by simp, by simp⟩
  · refine ⟨comp (permGraph ρ) (rimFactor q m) (false, ⟨0, hq⟩),
      fun e ↦ Iso.not_crosses_comp _, fun _ ↦ Iso.mem_comp.2 .refl, fun h1 h ↦ ?_⟩
    obtain rfl : m = fun _ ↦ true := by funext b; cases b <;> assumption
    exact S13Apa.fcApartStatement q ρ hq he h4 hC (Iso.mem_comp.1 h)

/-- A flow with the values `1` and `-1` along the circuits of `F`, with prescribed values on the
closing edges that belong to `F`. -/
theorem exists_direction (ρ : Equiv.Perm (Fin q)) (hq : 0 < q) (he : Even q) (h4 : 4 ≤ q)
    (hC : ¬ IsColourable (permGraph (capPerm ρ))) (m : Bool → Bool) (s : Bool → ZMod 9)
    (hs : ∀ b, s b = 1 ∨ s b = -1) :
    ∃ D : PermE q → ZMod 9, IsFlow (permGraph ρ) D ∧
      (∀ e ∈ rimFactor q m, D e = 1 ∨ D e = -1) ∧ (∀ e ∉ rimFactor q m, D e = 0) ∧
      ∀ b, m b = true → D (closing hq b) = s b := by
  obtain ⟨K, hK, hK0, hK1⟩ := exists_separator ρ hq he h4 hC m
  obtain ⟨d, hd, hd1, hd0⟩ := exists_circulation (G := permGraph ρ) (D := rimFactor q m)
    ((Frame.even_iff _).2 fun v ↦ by rw [degreeIn_rimFactor ρ he]; decide)
  have hsupp : ∀ e, ((d e : ℤ) : ZMod 9) ≠ 0 →
      ((permGraph ρ).endAt e 0 ∈ K ↔ (permGraph ρ).endAt e 1 ∈ K) := by
    intro e h
    have h1 := hK e (by by_contra h2; exact h (by simp [hd0 e h2]))
    unfold Crosses at h1
    tauto
  have hunit : ∀ e ∈ rimFactor q m, ((d e : ℤ) : ZMod 9) = 1 ∨ ((d e : ℤ) : ZMod 9) = -1 := by
    intro e h
    rcases hd1 e h with h | h <;> simp [h]
  -- the factor for the circuits on the side of the closing edge of the rim `b`
  let t : Bool → ZMod 9 := fun b ↦
    if m b then s b * ((d (closing hq b) : ℤ) : ZMod 9) else 1
  let D : PermE q → ZMod 9 := fun e ↦
    (if (permGraph ρ).endAt e 0 ∈ K then t false else t true) * ((d e : ℤ) : ZMod 9)
  have hD : IsFlow (permGraph ρ) D :=
    isFlow_scale (hd.map (Int.castAddHom (ZMod 9))) K hsupp _ _
  have ht : ∀ b, t b = 1 ∨ t b = -1 := by
    intro b
    by_cases h : m b = true
    · rcases hs b with h1 | h1 <;>
        rcases hunit _ ((closing_mem he hq b).2 h) with h2 | h2 <;> simp [t, h, h1, h2]
    · simp [t, h]
  have hside : ∀ e, D e = t false * ((d e : ℤ) : ZMod 9) ∨
      D e = t true * ((d e : ℤ) : ZMod 9) := by
    intro e
    simp only [D]
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  have hD1 : ∀ e ∈ rimFactor q m, D e = 1 ∨ D e = -1 := by
    intro e h
    rcases hside e with h0 | h0 <;> rw [h0]
    · rcases ht false with h1 | h1 <;> rcases hunit e h with h2 | h2 <;> simp [h1, h2]
    · rcases ht true with h1 | h1 <;> rcases hunit e h with h2 | h2 <;> simp [h1, h2]
  have hD0 : ∀ e ∉ rimFactor q m, D e = 0 := fun e h ↦ by simp [D, hd0 e h]
  -- the end of `closing b` is the vertex number `0`
  have hend : ∀ b, (permGraph ρ).endAt (closing hq b) 1 = (b, ⟨0, hq⟩) := by
    intro b
    change (b, finRotate q ⟨q - 1, by omega⟩) = _
    rw [S13Rec.rot_last hq]
  have hDc : ∀ b, m b = true → D (closing hq b) = s b := by
    intro b h
    have hmem := (closing_mem he hq b).2 h
    have hne : ((d (closing hq b) : ℤ) : ZMod 9) ≠ 0 := by
      rcases hunit _ hmem with h1 | h1 <;> rw [h1] <;> decide
    have h1 : D (closing hq b) = t b * ((d (closing hq b) : ℤ) : ZMod 9) := by
      simp only [D, hsupp _ hne, hend]
      cases b
      · simp only [hK0 h, ↓reduceIte]
      · simp only [hK1 h, ↓reduceIte]
    rw [h1]
    rcases hunit _ hmem with h2 | h2 <;> simp [t, h, h2]
  exact ⟨D, hD, hD1, hD0, hDc⟩

theorem spoke_values : ∀ c : ZMod 9, (c = 1 ∨ c = -1) → 0 + 2 * c ∈ S9 := by
  decide

/-- The flow with the constants `r b` around the rims and the value `2` along the circuits of
`F`. -/
theorem exists_flow (ρ : Equiv.Perm (Fin q)) (hq : 0 < q) (he : Even q) (h4 : 4 ≤ q)
    (hC : ¬ IsColourable (permGraph (capPerm ρ))) (r : Bool → ZMod 9)
    (hr : ∀ b, r b = 4 ∨ r b = 5) (m : Bool → Bool) (s : Bool → ZMod 9)
    (hs : ∀ b, s b = 1 ∨ s b = -1) :
    ∃ φ : PermE q → ZMod 9, IsFlow (permGraph ρ) φ ∧ (∀ e, φ e ∈ S9) ∧
      ∀ b, φ (closing hq b) = r b + if m b then 2 * s b else 0 := by
  obtain ⟨D, hD, hD1, hD0, hDc⟩ := exists_direction ρ hq he h4 hC m s hs
  have hD3 : IsFlow (permGraph ρ) fun e ↦ 2 * D e := by
    have h := hD.map (AddMonoidHom.mulLeft 2)
    simpa only [AddMonoidHom.coe_mulLeft] using h
  refine ⟨_, (isFlow_rims ρ r).add hD3, ?_, fun b ↦ ?_⟩
  · rintro (⟨b, i⟩ | i)
    · rw [Pi.add_apply, Sum.elim_inl]
      refine values (r b) (hr b) _ ?_
      by_cases h : (.inl (b, i) : PermE q) ∈ rimFactor q m
      · exact .inr (hD1 _ h)
      · exact .inl (hD0 _ h)
    · rw [Pi.add_apply, Sum.elim_inr]
      exact spoke_values _ (hD1 (.inr i) inr_mem)
  · have h1 : (Sum.elim (fun x ↦ r x.1) fun _ ↦ 0 : PermE q → ZMod 9) (closing hq b) = r b := by
      rw [closing, Sum.elim_inl]
    rw [Pi.add_apply, h1]
    by_cases h : m b = true
    · simp only [hDc b h, h, ↓reduceIte]
    · simp only [hD0 _ (fun h1 ↦ h ((closing_mem he hq b).1 h1)), h, mul_zero,
        Bool.false_eq_true, ↓reduceIte]

/-- **Prescribed values on the closing edges.** -/
theorem fcEvenFlowStatement : FcEvenFlowStatement := by
  intro q ρ hq he h4 hC x hx y hy
  obtain ⟨r, hr, m, s, hs, hx'⟩ := exists_choice x hx
  obtain ⟨r', hr', m', s', hs', hy'⟩ := exists_choice y hy
  obtain ⟨φ, hφ, hS, hc⟩ := exists_flow ρ hq he h4 hC (fun b ↦ bif b then r' else r)
    (Bool.rec hr hr') (fun b ↦ bif b then m' else m) (fun b ↦ bif b then s' else s)
    (Bool.rec hs hs')
  exact ⟨φ, hφ, hS, (hc false).trans hx', (hc true).trans hy'⟩

/-- **Words** (iii). -/
theorem fcWordsStatement3 : FcWordsStatement3 := by
  intro p q σ ρ h x hx y hy
  obtain ⟨-, hC, -, -, -, h4⟩ := S13Clo.fcClosuresStatement p q σ ρ h
  obtain ⟨φ, hφ, hS, rfl, rfl⟩ := fcEvenFlowStatement q ρ h.pos' h.even h4 hC x hx y hy
  exact S13Rec.fcEvenWordStatement p q σ ρ h φ hφ hS

end S13Evn
end NineHalves
end GraphPuzzles
