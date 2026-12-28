module

public import GraphPuzzles.BergeFulkersonPermutation.TravRim

@[expose] public section

/-!
# Lane Trav: the multiplicities of the two-label trial of a frame

Both rims are treated together: the rim `b` is read from the position `base F b` in the direction
`dir F b`, and its second active vertex has the local number `act F ℓ b`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Trav

open LoopMultigraph RemovableCircuits

variable {n : ℕ} (F : Frame n) (ℓ : ℕ)

/-- The direction of reading of the rim `b`. -/
def dir : Bool → Bool
  | false => F.fwdU
  | true => F.fwdV

/-- The base point of the rim `b`: the end of the spoke with local number `0`. -/
def base : Bool → Fin n
  | false => F.lab 0
  | true => F.π (F.lab 0)

/-- The local number of the second active vertex of the rim `b`. -/
def act : Bool → ℕ
  | false => ℓ
  | true => F.fdn ℓ

/-- The local number of a vertex on its rim. -/
def cd (v : Bool × Fin n) : ℕ := co (dir F v.1) (base F v.1) v.2

theorem lab_zero : F.lab 0 = F.i := pt_zero F.fwdU F.i

theorem lab_eq (k : ℕ) : F.lab k = pt F.fwdU (F.lab 0) k := by
  rw [lab_zero]; rfl

theorem num_eq (j : Fin n) : F.num j = co F.fwdU (F.lab 0) j := by
  rw [lab_zero]; rfl

theorem pi_eq (j : Fin n) : F.π j = pt F.fwdV (F.π (F.lab 0)) (F.fd j) :=
  (pt_co F.fwdV (F.π (F.lab 0)) (F.π j)).symm

theorem cd_lt (v : Bool × Fin n) : cd F v < n := co_lt _ _ _

variable {F ℓ}

/-- The displacement `τ` and the local number of `v_ℓ`. -/
theorem fdn_cases (hF : FrameApi F) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) :
    ((0 < F.D 0 ℓ ∧ (F.fdn ℓ : ℤ) = n - F.D 0 ℓ) ∨ (F.D 0 ℓ < 0 ∧ (F.fdn ℓ : ℤ) = -F.D 0 ℓ)) ∧
      F.D 0 ℓ % 2 = 0 ∧ -(n : ℤ) < F.D 0 ℓ ∧ F.D 0 ℓ < n := by
  have h1 : ℓ % n ≠ 0 := by rw [Nat.mod_eq_of_lt hn]; omega
  have h2 := hF.fdn_eq ℓ h1
  have h3 : F.D 0 ℓ ≠ 0 := fun e ↦ h1 (by rw [← (hF.D_eq_zero 0 ℓ).1 e, Nat.zero_mod])
  refine ⟨?_, hF.D_even 0 ℓ, hF.D_lt 0 ℓ⟩
  split_ifs at h2 with h
  · exact Or.inr ⟨h, h2⟩
  · exact Or.inl ⟨by omega, h2⟩

theorem act_bounds (hF : FrameApi F) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) (b : Bool) :
    0 < act F ℓ b ∧ act F ℓ b < n := by
  have h := fdn_cases hF hℓ hn
  cases b
  · exact ⟨by simp only [act]; omega, hn⟩
  · simp only [act]; omega

/-- The multiplicity of a rim edge. -/
theorem mult_rim (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) (b : Bool)
    (p : Fin n) :
    F.mult ℓ (.inl (b, p)) = val (act F ℓ b) (eix (dir F b) (base F b) p) := by
  have hb := act_bounds hF hℓ hn true
  have hne : F.π (F.lab 0) ≠ F.π (F.lab ℓ) := by
    intro e
    have := (hF.lab_inj 0 ℓ).1 (F.π.injective e)
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hn] at this
    omega
  have hlab := lab_eq F ℓ
  have hsh : F.fwdU = false → sh (F.lab ℓ) ℓ = F.lab 0 := by
    intro hU
    have ha := (F.lab 0).isLt
    apply Fin.ext
    rw [hlab, hU, sh_val _ hn.le, pt_false _ hn.le]
    split_ifs <;> omega
  cases b
  · have h := arcMult_pt F.fwdU (F.lab 0) p hn hℓ
    cases hU : F.fwdU
    · rw [hU] at h hlab
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [Frame.mult, hU, Bool.false_eq_true, ↓reduceIte, twoMult, act, dir, base]
      rw [hlab, h]
    · rw [hU] at h
      simp only [↓reduceIte] at h
      simp only [Frame.mult, hU, ↓reduceIte, twoMult, act, dir, base]
      rw [← h, lab_zero]
  · have h := arcMult_oddArc F.fwdV (F.π (F.lab 0)) p h2 hb.1 hb.2
    have hq : pt F.fwdV (F.π (F.lab 0)) (act F ℓ true) = F.π (F.lab ℓ) :=
      (pi_eq F (F.lab ℓ)).symm
    rw [hq] at h
    simp only [dir, base]
    rw [← h]
    cases hU : F.fwdU
    · simp only [Frame.mult, hU, Bool.false_eq_true, ↓reduceIte, twoMult]
      rw [hsh hU, oddArc_comm _ _ h2 hne]
    · simp only [Frame.mult, hU, ↓reduceIte, twoMult]
      rw [← lab_zero F, show sh (F.lab 0) ℓ = F.lab ℓ by rw [hlab, hU]; rfl]

/-- The multiplicity of a spoke. -/
theorem mult_spoke (hn : ℓ < n) (j : Fin n) :
    F.mult ℓ (.inr j) = if j = F.lab 0 ∨ j = F.lab ℓ then 1 else 2 := by
  have hlab := lab_eq F ℓ
  cases hU : F.fwdU
  · have hsh : sh (F.lab ℓ) ℓ = F.lab 0 := by
      have ha := (F.lab 0).isLt
      apply Fin.ext
      rw [hlab, hU, sh_val _ hn.le, pt_false _ hn.le]
      split_ifs <;> omega
    simp only [Frame.mult, hU, Bool.false_eq_true, ↓reduceIte, twoMult, hsh]
    simp only [or_comm]
  · simp only [Frame.mult, hU, ↓reduceIte, twoMult]
    rw [← lab_zero F, show sh (F.lab 0) ℓ = F.lab ℓ by rw [hlab, hU]; rfl]

/-- The label of a vertex is `0` iff its local number is `0`. -/
theorem spokeAt_zero (v : Bool × Fin n) : spokeAt F.π v = F.lab 0 ↔ cd F v = 0 := by
  obtain ⟨b, q⟩ := v
  rw [cd, co_eq_iff _ _ _ q.pos, pt_zero]
  cases b
  · rfl
  · exact Equiv.symm_apply_eq F.π

theorem spokeAt_act (hF : FrameApi F) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) (v : Bool × Fin n) :
    spokeAt F.π v = F.lab ℓ ↔ cd F v = act F ℓ v.1 := by
  obtain ⟨b, q⟩ := v
  rw [cd, co_eq_iff _ _ _ (act_bounds hF hℓ hn b).2]
  cases b
  · simp only [spokeAt, dir, base, act, ← lab_eq]
  · rw [show pt (dir F true) (base F true) (act F ℓ true) = F.π (F.lab ℓ) from
      (pi_eq F (F.lab ℓ)).symm]
    exact Equiv.symm_apply_eq F.π

/-- The multiplicity of the spoke at a vertex in terms of its local number. -/
theorem mult_spokeAt (hF : FrameApi F) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) (v : Bool × Fin n) :
    F.mult ℓ (.inr (spokeAt F.π v)) = if cd F v = 0 ∨ cd F v = act F ℓ v.1 then 1 else 2 := by
  rw [mult_spoke hn]
  simp only [spokeAt_zero, spokeAt_act hF hℓ hn]

/-- The multiplicities of the two rim edges at a vertex. -/
theorem mult_pair (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n)
    (v : Bool × Fin n) :
    (F.mult ℓ (.inl v) = val (act F ℓ v.1) (cd F v) ∧
        F.mult ℓ (.inl (v.1, sh v.2 (n - 1))) =
          val (act F ℓ v.1) (if cd F v = 0 then n - 1 else cd F v - 1)) ∨
      (F.mult ℓ (.inl (v.1, sh v.2 (n - 1))) = val (act F ℓ v.1) (cd F v) ∧
        F.mult ℓ (.inl v) = val (act F ℓ v.1) (if cd F v = 0 then n - 1 else cd F v - 1)) := by
  obtain ⟨b, q⟩ := v
  simp only [mult_rim hF h2 hℓ hn, cd]
  rcases eix_pair (dir F b) (base F b) q with ⟨h, h'⟩ | ⟨h, h'⟩
  · left; rw [h, h']; exact ⟨rfl, rfl⟩
  · right; rw [h, h']; exact ⟨rfl, rfl⟩

theorem trialLike (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) :
    TrialLike F.π (F.mult ℓ) where
  le_two e := by
    rcases e with ⟨b, p⟩ | j
    · rw [mult_rim hF h2 hℓ hn]; exact val_le _ _
    · rw [mult_spoke hn]; split_ifs <;> omega
  quartic v := by
    have h := val_sum (k := cd F v) h2 (act_bounds hF hℓ hn v.1).1 (act_bounds hF hℓ hn v.1).2
    rw [mult_spokeAt hF hℓ hn]
    rcases mult_pair hF h2 hℓ hn v with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rw [h1, h1'] <;>
      split_ifs at h ⊢ <;> omega
  spoke_pos i := by
    rw [mult_spoke hn]; split_ifs <;> omega

/-! ### Ends of edges -/

theorem end_rim (π : Equiv.Perm (Fin n)) (b : Bool) (p : Fin n) :
    (permGraph π).endAt (.inl (b, p)) 0 = (b, p) ∧
      (permGraph π).endAt (.inl (b, p)) 1 = (b, sh p 1) := by
  refine ⟨rfl, ?_⟩
  rw [← finRotate_eq_sh]; rfl

theorem end_spoke (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (permGraph π).endAt (.inr i) 0 = (false, i) ∧
      (permGraph π).endAt (.inr i) 1 = (true, π i) := ⟨rfl, rfl⟩

theorem sh_pred (p : Fin n) : sh (sh p 1) (n - 1) = p ∧ sh (sh p (n - 1)) 1 = p := by
  have hp := p.isLt
  constructor <;> apply Fin.ext
  · rw [sh_val _ (by omega), sh_val _ (by omega)]; split_ifs <;> omega
  · rw [sh_val _ (by omega), sh_val _ (by omega)]; split_ifs <;> omega

theorem isH_iff (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ) (v : Bool × Fin n) :
    IsH π m v ↔ m (.inl v) = 1 ∨ m (.inl (v.1, sh v.2 (n - 1))) = 1 ∨
      m (.inr (spokeAt π v)) = 1 := by
  constructor
  · rintro ⟨⟨b, p⟩ | i, h1, h⟩
    · rw [(end_rim π b p).1, (end_rim π b p).2] at h
      rcases h with rfl | rfl
      · exact Or.inl h1
      · right; left
        rw [(sh_pred p).1]; exact h1
    · rw [(end_spoke π i).1, (end_spoke π i).2] at h
      right; right
      rcases h with rfl | rfl
      · exact h1
      · simp only [spokeAt, Equiv.symm_apply_apply]; exact h1
  · obtain ⟨b, q⟩ := v
    rintro (h | h | h)
    · exact ⟨_, h, Or.inl (end_rim π b q).1⟩
    · refine ⟨_, h, Or.inr ?_⟩
      rw [(end_rim π _ _).2, (sh_pred q).2]
    · refine ⟨_, h, ?_⟩
      cases b
      · exact Or.inl rfl
      · right
        rw [(end_spoke π _).2]
        simp only [spokeAt, Equiv.apply_symm_apply]

/-- The edge of the rim `b` with local number `k` joins the local positions `k`, `k + 1`. -/
theorem joins_rim (b : Bool) {k : ℕ} (hk : k < n) :
    Joins F.π (.inl (b, eg (dir F b) (base F b) k)) (b, pt (dir F b) (base F b) k)
      (b, pt (dir F b) (base F b) (k + 1)) := by
  unfold Joins
  rw [(end_rim F.π b _).1, (end_rim F.π b _).2]
  rcases eg_ends (dir F b) (base F b) hk with ⟨h, h'⟩ | ⟨h, h'⟩
  · left; rw [h', h]; exact ⟨rfl, rfl⟩
  · right; rw [h', h]; exact ⟨rfl, rfl⟩

theorem mult_eg (hF : FrameApi F) (h2 : n % 2 = 1) (hℓ : ℓ % 2 = 1) (hn : ℓ < n) (b : Bool)
    {k : ℕ} (hk : k < n) :
    F.mult ℓ (.inl (b, eg (dir F b) (base F b) k)) = val (act F ℓ b) k := by
  rw [mult_rim hF h2 hℓ hn, eix_eg _ _ hk]

end Trav
end BergeFulkersonPermutation
end GraphPuzzles
