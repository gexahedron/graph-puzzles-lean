module

public import GraphPuzzles.GoldenIdentity.RotOps
public import GraphPuzzles.Planarity.TwoSum
public import GraphPuzzles.Planarity.Insert

@[expose] public section

/-!
# The flip of an edge between two vertices of degree three

Let `ρ` be a rotation system of `G`, `x` a dart of the edge `e = uv` at `u`, and
`h₁ = ρ x`, `h₂ = ρ² x` the other darts at `u`, `h₃ = ρ x̄`, `h₄ = ρ² x̄` the other darts at
`v` (`x̄` is the other end of `x`).  The *flip* `G'` moves the dart `h₁` to `v` and the dart `h₃`
to `u`, with the rotations `x ↦ h₂ ↦ h₃ ↦ x` at `u` and `x̄ ↦ h₄ ↦ h₁ ↦ x̄` at `v`.  This is the
"I ↔ H" move of Tutte's linear relation (Tutte 1970, Agol–Krushkal 2018 §2):
`G \ e` and `G' \ e` are the two smoothings of the edge `e`, and `G / e = G' / e`.

We prove:
* the new rotation system is planar when the old one is (`isPlanarMap_flipRot`): the vertex,
  face and component counts do not change (four transpositions each);
* `F_G - F_{G'} = F_{G' \ e} - F_{G \ e}` (`flowPoly_sub_flip`), from `G / e = G' / e`;
* the degrees do not change;
* if the edges of `x`, `h₂` and `h₃` are not bridges, the face of `ĥ₂` (the other end of `h₂`)
  becomes shorter by one (`minimalPeriod_flip_lt`).

The last point replaces the use of Wagner's flip-connectivity of triangulations in Tutte's proof
of the golden identity by an induction on the length of one face (see `Golden.lean`).
-/

namespace GraphPuzzles.GoldenIdentity

open GraphPuzzles LoopMultigraph FlowPolynomial Planarity Equiv Function Relation

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-! ### Minimal periods of permutations -/

theorem perm_minimalPeriod_pos {D : Type*} [Finite D] (π : Perm D) (z : D) :
    0 < minimalPeriod π z := by
  refine IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) ?_
  change (π ^ orderOf π) z = z
  rw [pow_orderOf_eq_one]
  rfl

theorem pow_minimalPeriod {D : Type*} (π : Perm D) (z : D) : (π ^ minimalPeriod π z) z = z :=
  iterate_minimalPeriod (f := π)

theorem pow_ne_of_lt_minimalPeriod {D : Type*} (π : Perm D) (z : D) {j : ℕ} (h0 : 0 < j)
    (hj : j < minimalPeriod π z) : (π ^ j) z ≠ z :=
  not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.pos_iff_ne_zero.mp h0) hj

theorem minimalPeriod_le_of_pow {D : Type*} (π : Perm D) (z : D) {n : ℕ} (hn : 0 < n)
    (h : (π ^ n) z = z) : minimalPeriod π z ≤ n :=
  IsPeriodicPt.minimalPeriod_le (f := π) hn h

/-! ### The ten darts around an edge -/

section Flip

variable (ρ : RotationSystem G) (x : HalfEdge E)

/-- The ten darts around the edge of `x`: `x, h₁, h₂, x̄, h₃, h₄, ĥ₁, ĥ₂, ĥ₃, ĥ₄`. -/
def tenDarts : Fin 10 → HalfEdge E :=
  ![x, ρ.rot x, ρ.rot (ρ.rot x), endFlip E x, ρ.rot (endFlip E x),
    ρ.rot (ρ.rot (endFlip E x)), endFlip E (ρ.rot x), endFlip E (ρ.rot (ρ.rot x)),
    endFlip E (ρ.rot (endFlip E x)), endFlip E (ρ.rot (ρ.rot (endFlip E x)))]

/-- The hypotheses of the flip: both ends of the edge have degree three and the ten darts are
distinct (so the five edges `e, h₁, h₂, h₃, h₄` are distinct). -/
structure FlipHyp : Prop where
  inj : Function.Injective (tenDarts ρ x)
  deg_u : G.degree (G.vertex x) = 3
  deg_v : G.degree (G.vertex (endFlip E x)) = 3

set_option hygiene false in
local notation "D" => tenDarts ρ x

theorem td_zero : D 0 = x := rfl
theorem td_three : D 3 = endFlip E x := rfl

theorem rot_td0 : ρ.rot (D 0) = D 1 := rfl
theorem rot_td1 : ρ.rot (D 1) = D 2 := rfl
theorem rot_td3 : ρ.rot (D 3) = D 4 := rfl
theorem rot_td4 : ρ.rot (D 4) = D 5 := rfl
theorem flip_td0 : endFlip E (D 0) = D 3 := rfl
theorem flip_td3 : endFlip E (D 3) = D 0 := endFlip_endFlip x
theorem flip_td1 : endFlip E (D 1) = D 6 := rfl
theorem flip_td6 : endFlip E (D 6) = D 1 := endFlip_endFlip _
theorem flip_td2 : endFlip E (D 2) = D 7 := rfl
theorem flip_td7 : endFlip E (D 7) = D 2 := endFlip_endFlip _
theorem flip_td4 : endFlip E (D 4) = D 8 := rfl
theorem flip_td8 : endFlip E (D 8) = D 4 := endFlip_endFlip _
theorem flip_td5 : endFlip E (D 5) = D 9 := rfl
theorem flip_td9 : endFlip E (D 9) = D 5 := endFlip_endFlip _

theorem vertex_td1 : G.vertex (D 1) = G.vertex (D 0) := ρ.vertex_rot _
theorem vertex_td2 : G.vertex (D 2) = G.vertex (D 0) := (ρ.vertex_rot _).trans (ρ.vertex_rot _)
theorem vertex_td4 : G.vertex (D 4) = G.vertex (D 3) := ρ.vertex_rot _
theorem vertex_td5 : G.vertex (D 5) = G.vertex (D 3) := (ρ.vertex_rot _).trans (ρ.vertex_rot _)

variable {ρ x}

theorem FlipHyp.rot_td2 (hF : FlipHyp ρ x) : ρ.rot (D 2) = D 0 := (rot_three ρ x hF.deg_u).1

theorem FlipHyp.rot_td5 (hF : FlipHyp ρ x) : ρ.rot (D 5) = D 3 :=
  (rot_three ρ (endFlip E x) hF.deg_v).1

theorem FlipHyp.at_u (hF : FlipHyp ρ x) (z : HalfEdge E) (hz : G.vertex z = G.vertex (D 0)) :
    z = D 0 ∨ z = D 1 ∨ z = D 2 := (rot_three ρ x hF.deg_u).2.2.2.2 z hz

theorem FlipHyp.at_v (hF : FlipHyp ρ x) (z : HalfEdge E) (hz : G.vertex z = G.vertex (D 3)) :
    z = D 3 ∨ z = D 4 ∨ z = D 5 := (rot_three ρ (endFlip E x) hF.deg_v).2.2.2.2 z hz

theorem FlipHyp.u_ne_v (hF : FlipHyp ρ x) : G.vertex (D 0) ≠ G.vertex (D 3) := by
  intro h
  rcases hF.at_u (D 3) h.symm with h' | h' | h' <;>
    exact absurd (hF.inj h') (by decide)

theorem FlipHyp.not_loop (hF : FlipHyp ρ x) : G.endAt x.1 0 ≠ G.endAt x.1 1 := by
  intro h
  apply hF.u_ne_v
  change G.endAt x.1 x.2 = G.endAt x.1 (Fin.rev x.2)
  rcases x with ⟨e, i⟩
  fin_cases i
  · exact h
  · exact h.symm

/-- The six darts at the two ends of the edge. -/
def Six (z : HalfEdge E) : Prop :=
  z = D 0 ∨ z = D 1 ∨ z = D 2 ∨ z = D 3 ∨ z = D 4 ∨ z = D 5

theorem FlipHyp.six_of_vertex (hF : FlipHyp ρ x) {z : HalfEdge E}
    (hz : G.vertex z = G.vertex (D 0) ∨ G.vertex z = G.vertex (D 3)) : Six (ρ := ρ) (x := x) z := by
  rcases hz with hz | hz
  · rcases hF.at_u z hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases hF.at_v z hz with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem vertex_of_six {z : HalfEdge E} (hz : Six (ρ := ρ) (x := x) z) :
    G.vertex z = G.vertex (D 0) ∨ G.vertex z = G.vertex (D 3) := by
  rcases hz with h | h | h | h | h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inl (vertex_td1 ρ x)
  · exact Or.inl (vertex_td2 ρ x)
  · exact Or.inr rfl
  · exact Or.inr (vertex_td4 ρ x)
  · exact Or.inr (vertex_td5 ρ x)

theorem FlipHyp.not_six_rot (hF : FlipHyp ρ x) {z : HalfEdge E} (hz : ¬ Six (ρ := ρ) (x := x) z) :
    ¬ Six (ρ := ρ) (x := x) (ρ.rot z) := by
  intro h
  apply hz
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (ρ.rot.injective (h.trans hF.rot_td2.symm))))
  · exact Or.inl (ρ.rot.injective h)
  · exact Or.inr (Or.inl (ρ.rot.injective h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ρ.rot.injective (h.trans hF.rot_td5.symm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (ρ.rot.injective h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ρ.rot.injective h)))))

/-! ### The flipped graph and its rotation -/

variable (ρ x)

/-- The flipped graph: `h₁` moves to `v`, `h₃` moves to `u`. -/
def flipGraph : LoopMultigraph V E where
  endAt f j := if (f, j) = tenDarts ρ x 1 then G.vertex (tenDarts ρ x 3)
    else if (f, j) = tenDarts ρ x 4 then G.vertex (tenDarts ρ x 0) else G.endAt f j

theorem flipGraph_vertex (z : HalfEdge E) : (flipGraph ρ x).vertex z =
    if z = D 1 then G.vertex (D 3) else if z = D 4 then G.vertex (D 0) else G.vertex z := rfl

/-- The rotation of the flipped graph. -/
def flipPerm : Perm (HalfEdge E) :=
  ρ.rot * swap (D 0) (D 1) * swap (D 1) (D 5) * swap (D 2) (D 3) * swap (D 3) (D 4)

variable {ρ x}

section Values

variable (hF : FlipHyp ρ x)
include hF

theorem flipPerm_td0 : flipPerm ρ x (D 0) = D 2 := by
  simp [flipPerm, Perm.mul_apply, swap_apply_def, hF.inj.eq_iff, rot_td1]
theorem flipPerm_td2 : flipPerm ρ x (D 2) = D 4 := by
  simp [flipPerm, Perm.mul_apply, swap_apply_def, hF.inj.eq_iff, rot_td3]
theorem flipPerm_td4 : flipPerm ρ x (D 4) = D 0 := by
  simp [flipPerm, Perm.mul_apply, swap_apply_def, hF.inj.eq_iff, hF.rot_td2]
theorem flipPerm_td3 : flipPerm ρ x (D 3) = D 5 := by
  simp [flipPerm, Perm.mul_apply, swap_apply_def, hF.inj.eq_iff, rot_td4]
theorem flipPerm_td5 : flipPerm ρ x (D 5) = D 1 := by
  simp [flipPerm, Perm.mul_apply, swap_apply_def, hF.inj.eq_iff, rot_td0]
theorem flipPerm_td1 : flipPerm ρ x (D 1) = D 3 := by
  simp [flipPerm, Perm.mul_apply, swap_apply_def, hF.inj.eq_iff, hF.rot_td5]

omit hF in
theorem flipPerm_of_not_six {z : HalfEdge E} (hz : ¬ Six (ρ := ρ) (x := x) z) :
    flipPerm ρ x z = ρ.rot z := by
  simp only [Six, not_or] at hz
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hz
  simp [flipPerm, Perm.mul_apply, swap_apply_of_ne_of_ne, h0, h1, h2, h3, h4, h5]

theorem flipGraph_vertex_td0 : (flipGraph ρ x).vertex (D 0) = G.vertex (D 0) := by
  simp [flipGraph_vertex, hF.inj.eq_iff]
theorem flipGraph_vertex_td2 : (flipGraph ρ x).vertex (D 2) = G.vertex (D 0) := by
  simp [flipGraph_vertex, hF.inj.eq_iff, vertex_td2]
theorem flipGraph_vertex_td4 : (flipGraph ρ x).vertex (D 4) = G.vertex (D 0) := by
  simp [flipGraph_vertex, hF.inj.eq_iff]
theorem flipGraph_vertex_td3 : (flipGraph ρ x).vertex (D 3) = G.vertex (D 3) := by
  simp [flipGraph_vertex, hF.inj.eq_iff]
theorem flipGraph_vertex_td5 : (flipGraph ρ x).vertex (D 5) = G.vertex (D 3) := by
  simp [flipGraph_vertex, hF.inj.eq_iff, vertex_td5]
theorem flipGraph_vertex_td1 : (flipGraph ρ x).vertex (D 1) = G.vertex (D 3) := by
  simp [flipGraph_vertex]

omit hF in
theorem flipGraph_vertex_of_not_six {z : HalfEdge E} (hz : ¬ Six (ρ := ρ) (x := x) z) :
    (flipGraph ρ x).vertex z = G.vertex z := by
  simp only [Six, not_or] at hz
  simp [flipGraph_vertex, hz.2.1, hz.2.2.2.2.1]

/-- The darts at `u` in the flipped graph. -/
theorem flipGraph_at_u (z : HalfEdge E) :
    (flipGraph ρ x).vertex z = G.vertex (D 0) ↔ z = D 0 ∨ z = D 2 ∨ z = D 4 := by
  constructor
  · intro hz
    by_cases h6 : Six (ρ := ρ) (x := x) z
    · rcases h6 with h | h | h | h | h | h <;> rw [h] at hz ⊢
      · exact Or.inl rfl
      · rw [flipGraph_vertex_td1 hF] at hz; exact absurd hz.symm hF.u_ne_v
      · exact Or.inr (Or.inl rfl)
      · rw [flipGraph_vertex_td3 hF] at hz; exact absurd hz.symm hF.u_ne_v
      · exact Or.inr (Or.inr rfl)
      · rw [flipGraph_vertex_td5 hF] at hz; exact absurd hz.symm hF.u_ne_v
    · rw [flipGraph_vertex_of_not_six h6] at hz
      exact absurd (hF.six_of_vertex (Or.inl hz)) h6
  · rintro (h | h | h) <;> rw [h]
    · exact flipGraph_vertex_td0 hF
    · exact flipGraph_vertex_td2 hF
    · exact flipGraph_vertex_td4 hF

/-- The darts at `v` in the flipped graph. -/
theorem flipGraph_at_v (z : HalfEdge E) :
    (flipGraph ρ x).vertex z = G.vertex (D 3) ↔ z = D 3 ∨ z = D 5 ∨ z = D 1 := by
  constructor
  · intro hz
    by_cases h6 : Six (ρ := ρ) (x := x) z
    · rcases h6 with h | h | h | h | h | h <;> rw [h] at hz ⊢
      · rw [flipGraph_vertex_td0 hF] at hz; exact absurd hz hF.u_ne_v
      · exact Or.inr (Or.inr rfl)
      · rw [flipGraph_vertex_td2 hF] at hz; exact absurd hz hF.u_ne_v
      · exact Or.inl rfl
      · rw [flipGraph_vertex_td4 hF] at hz; exact absurd hz hF.u_ne_v
      · exact Or.inr (Or.inl rfl)
    · rw [flipGraph_vertex_of_not_six h6] at hz
      exact absurd (hF.six_of_vertex (Or.inr hz)) h6
  · rintro (h | h | h) <;> rw [h]
    · exact flipGraph_vertex_td3 hF
    · exact flipGraph_vertex_td5 hF
    · exact flipGraph_vertex_td1 hF

end Values

/-- The rotation system of the flipped graph. -/
def flipRot (hF : FlipHyp ρ x) : RotationSystem (flipGraph ρ x) where
  rot := flipPerm ρ x
  vertex_rot z := by
    by_cases h6 : Six (ρ := ρ) (x := x) z
    · rcases h6 with h | h | h | h | h | h <;> rw [h]
      · rw [flipPerm_td0 hF, flipGraph_vertex_td0 hF, flipGraph_vertex_td2 hF]
      · rw [flipPerm_td1 hF, flipGraph_vertex_td1 hF, flipGraph_vertex_td3 hF]
      · rw [flipPerm_td2 hF, flipGraph_vertex_td2 hF, flipGraph_vertex_td4 hF]
      · rw [flipPerm_td3 hF, flipGraph_vertex_td3 hF, flipGraph_vertex_td5 hF]
      · rw [flipPerm_td4 hF, flipGraph_vertex_td4 hF, flipGraph_vertex_td0 hF]
      · rw [flipPerm_td5 hF, flipGraph_vertex_td5 hF, flipGraph_vertex_td1 hF]
    · rw [flipPerm_of_not_six h6, flipGraph_vertex_of_not_six (hF.not_six_rot h6),
        flipGraph_vertex_of_not_six h6, ρ.vertex_rot]
  sameCycle z z' hzz := by
    have hu : ∀ a, (a = D 0 ∨ a = D 2 ∨ a = D 4) → (flipPerm ρ x).SameCycle (D 0) a := by
      rintro a (h | h | h) <;> rw [h]
      · exact ⟨1, by simp [flipPerm_td0 hF]⟩
      · exact ⟨2, by rw [zpow_two, Perm.mul_apply, flipPerm_td0 hF, flipPerm_td2 hF]⟩
    have hv : ∀ a, (a = D 3 ∨ a = D 5 ∨ a = D 1) → (flipPerm ρ x).SameCycle (D 3) a := by
      rintro a (h | h | h) <;> rw [h]
      · exact ⟨1, by simp [flipPerm_td3 hF]⟩
      · exact ⟨2, by rw [zpow_two, Perm.mul_apply, flipPerm_td3 hF, flipPerm_td5 hF]⟩
    by_cases hzu : (flipGraph ρ x).vertex z = G.vertex (D 0)
    · have hz'u : (flipGraph ρ x).vertex z' = G.vertex (D 0) := hzz ▸ hzu
      exact (hu z ((flipGraph_at_u hF z).mp hzu)).symm.trans
        (hu z' ((flipGraph_at_u hF z').mp hz'u))
    by_cases hzv : (flipGraph ρ x).vertex z = G.vertex (D 3)
    · have hz'v : (flipGraph ρ x).vertex z' = G.vertex (D 3) := hzz ▸ hzv
      exact (hv z ((flipGraph_at_v hF z).mp hzv)).symm.trans
        (hv z' ((flipGraph_at_v hF z').mp hz'v))
    have h6 : ¬ Six (ρ := ρ) (x := x) z := by
      intro h
      rcases h with h | h | h | h | h | h <;> rw [h] at hzu hzv
      · exact hzu (flipGraph_vertex_td0 hF)
      · exact hzv (flipGraph_vertex_td1 hF)
      · exact hzu (flipGraph_vertex_td2 hF)
      · exact hzv (flipGraph_vertex_td3 hF)
      · exact hzu (flipGraph_vertex_td4 hF)
      · exact hzv (flipGraph_vertex_td5 hF)
    have h6' : ¬ Six (ρ := ρ) (x := x) z' := by
      intro h
      rcases h with h | h | h | h | h | h <;> rw [h] at hzz
      · exact hzu (hzz.trans (flipGraph_vertex_td0 hF))
      · exact hzv (hzz.trans (flipGraph_vertex_td1 hF))
      · exact hzu (hzz.trans (flipGraph_vertex_td2 hF))
      · exact hzv (hzz.trans (flipGraph_vertex_td3 hF))
      · exact hzu (hzz.trans (flipGraph_vertex_td4 hF))
      · exact hzv (hzz.trans (flipGraph_vertex_td5 hF))
    rw [flipGraph_vertex_of_not_six h6, flipGraph_vertex_of_not_six h6'] at hzz
    rw [flipGraph_vertex_of_not_six h6] at hzu hzv
    obtain ⟨n, hn⟩ := (ρ.sameCycle z z' hzz).exists_nat_pow_eq
    have hvm : ∀ m : ℕ, G.vertex ((ρ.rot ^ m) z) = G.vertex z := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Perm.mul_apply, ρ.vertex_rot, ih]
    have hpow : ∀ m : ℕ, ¬ Six (ρ := ρ) (x := x) ((ρ.rot ^ m) z) := by
      intro m h
      have hv := hvm m
      rcases vertex_of_six h with h' | h'
      · exact hzu (hv.symm.trans h')
      · exact hzv (hv.symm.trans h')
    refine ⟨n, ?_⟩
    rw [zpow_natCast, pow_apply_eq_of_agree ρ.rot (flipPerm ρ x) (Six (ρ := ρ) (x := x))
      (fun a ha ↦ flipPerm_of_not_six ha) z n (fun j _ ↦ hpow j), hn]

theorem flipRot_rot (hF : FlipHyp ρ x) : (flipRot hF).rot = flipPerm ρ x := rfl

/-! ### Planarity of the flip -/

theorem numCycles_flipPerm (hF : FlipHyp ρ x) : numCycles (flipPerm ρ x) = numCycles ρ.rot := by
  have hi := hF.inj
  have r2 := hF.rot_td2
  have r5 := hF.rot_td5
  have e1 : numCycles (ρ.rot * swap (D 0) (D 1)) = numCycles ρ.rot + 1 :=
    numCycles_mul_swap_eq_add_one ρ.rot ⟨1, by simp [rot_td0]⟩ (hi.ne (by decide))
  have e2 : numCycles (ρ.rot * swap (D 0) (D 1)) =
      numCycles (ρ.rot * swap (D 0) (D 1) * swap (D 1) (D 5)) + 1 := by
    apply numCycles_eq_numCycles_mul_swap_add_one
    intro h
    have hfix : (ρ.rot * swap (D 0) (D 1)) (D 1) = D 1 := by simp [Perm.mul_apply, rot_td0]
    exact hi.ne (by decide : (5 : Fin 10) ≠ 1) (sameCycle_of_fixed hfix h.symm)
  have e3 : numCycles (ρ.rot * swap (D 0) (D 1) * swap (D 1) (D 5)) =
      numCycles (ρ.rot * swap (D 0) (D 1) * swap (D 1) (D 5) * swap (D 2) (D 3)) + 1 := by
    apply numCycles_eq_numCycles_mul_swap_add_one
    intro h
    have h2 : (ρ.rot * swap (D 0) (D 1) * swap (D 1) (D 5)) (D 2) = D 0 := by
      simp [Perm.mul_apply, swap_apply_def, hi.eq_iff, r2]
    have h0 : (ρ.rot * swap (D 0) (D 1) * swap (D 1) (D 5)) (D 0) = D 2 := by
      simp [Perm.mul_apply, swap_apply_def, hi.eq_iff, rot_td1]
    obtain ⟨j, hj, hjv⟩ := sameCycle_exists_lt_of_pow_eq _ two_pos
      (by rw [pow_two, Perm.mul_apply, h2, h0]) h
    interval_cases j
    · exact hi.ne (by decide : (2 : Fin 10) ≠ 3) hjv
    · rw [pow_one, h2] at hjv
      exact hi.ne (by decide : (0 : Fin 10) ≠ 3) hjv
  have e4 : numCycles (flipPerm ρ x) =
      numCycles (ρ.rot * swap (D 0) (D 1) * swap (D 1) (D 5) * swap (D 2) (D 3)) + 1 := by
    apply numCycles_mul_swap_eq_add_one _ _ (hi.ne (by decide))
    refine ⟨3, ?_⟩
    simp [zpow_ofNat, pow_succ, Perm.mul_apply, swap_apply_def, hi.eq_iff, rot_td1, rot_td3,
      r2]
  omega

theorem flipPerm_mul_endFlip (hF : FlipHyp ρ x) :
    flipPerm ρ x * endFlip E = ρ.rot * endFlip E * swap (D 7) (D 0) * swap (D 0) (D 8) *
      swap (D 9) (D 3) * swap (D 3) (D 6) := by
  have hi := hF.inj
  refine Equiv.ext fun z ↦ ?_
  simp only [Perm.mul_apply]
  by_cases h7 : z = D 7
  · rw [h7]
    simp [-endFlip_apply, swap_apply_def, hi.eq_iff, flip_td7, flipPerm_td2 hF, flip_td0, rot_td3]
  by_cases h0 : z = D 0
  · rw [h0]
    simp [-endFlip_apply, swap_apply_def, hi.eq_iff, flip_td0, flipPerm_td3 hF, flip_td8, rot_td4]
  by_cases h8 : z = D 8
  · rw [h8]
    simp [-endFlip_apply, swap_apply_def, hi.eq_iff, flip_td8, flipPerm_td4 hF, flip_td7, hF.rot_td2]
  by_cases h9 : z = D 9
  · rw [h9]
    simp [-endFlip_apply, swap_apply_def, hi.eq_iff, flip_td9, flipPerm_td5 hF, flip_td3, rot_td0]
  by_cases h3 : z = D 3
  · rw [h3]
    simp [-endFlip_apply, swap_apply_def, hi.eq_iff, flip_td3, flipPerm_td0 hF, flip_td6, rot_td1]
  by_cases h6 : z = D 6
  · rw [h6]
    simp [-endFlip_apply, swap_apply_def, hi.eq_iff, flip_td6, flipPerm_td1 hF, flip_td9, hF.rot_td5]
  have hn : ¬ Six (ρ := ρ) (x := x) (endFlip E z) := by
    have k : ∀ i, endFlip E z = D i → z = endFlip E (D i) := fun i h ↦ by
      rw [← h, endFlip_endFlip]
    rintro (h | h | h | h | h | h)
    · exact h3 ((k 0 h).trans (flip_td0 ρ x))
    · exact h6 ((k 1 h).trans (flip_td1 ρ x))
    · exact h7 ((k 2 h).trans (flip_td2 ρ x))
    · exact h0 ((k 3 h).trans (flip_td3 ρ x))
    · exact h8 ((k 4 h).trans (flip_td4 ρ x))
    · exact h9 ((k 5 h).trans (flip_td5 ρ x))
  rw [flipPerm_of_not_six hn, swap_apply_of_ne_of_ne h3 h6, swap_apply_of_ne_of_ne h9 h3,
    swap_apply_of_ne_of_ne h0 h8, swap_apply_of_ne_of_ne h7 h0]

theorem numCycles_flipFace (hF : FlipHyp ρ x) :
    numCycles (flipPerm ρ x * endFlip E) = numCycles (ρ.rot * endFlip E) := by
  have hi := hF.inj
  rw [flipPerm_mul_endFlip hF]
  set φ := ρ.rot * endFlip E with hφ
  have p7 : φ (D 7) = D 0 := by simp [-endFlip_apply, hφ, Perm.mul_apply, flip_td7, hF.rot_td2]
  have p9 : φ (D 9) = D 3 := by simp [-endFlip_apply, hφ, Perm.mul_apply, flip_td9, hF.rot_td5]
  have e1 : numCycles (φ * swap (D 7) (D 0)) = numCycles φ + 1 :=
    numCycles_mul_swap_eq_add_one φ ⟨1, by simp [p7]⟩ (hi.ne (by decide))
  have e2 : numCycles (φ * swap (D 7) (D 0)) =
      numCycles (φ * swap (D 7) (D 0) * swap (D 0) (D 8)) + 1 := by
    apply numCycles_eq_numCycles_mul_swap_add_one
    intro h
    have hfix : (φ * swap (D 7) (D 0)) (D 0) = D 0 := by simp [Perm.mul_apply, p7]
    exact hi.ne (by decide : (8 : Fin 10) ≠ 0) (sameCycle_of_fixed hfix h.symm)
  have q9 : (φ * swap (D 7) (D 0) * swap (D 0) (D 8)) (D 9) = D 3 := by
    simp [Perm.mul_apply, swap_apply_def, hi.eq_iff, p9]
  have e3 : numCycles (φ * swap (D 7) (D 0) * swap (D 0) (D 8) * swap (D 9) (D 3)) =
      numCycles (φ * swap (D 7) (D 0) * swap (D 0) (D 8)) + 1 :=
    numCycles_mul_swap_eq_add_one _ ⟨1, by simp [q9]⟩ (hi.ne (by decide))
  have e4 : numCycles (φ * swap (D 7) (D 0) * swap (D 0) (D 8) * swap (D 9) (D 3)) =
      numCycles (φ * swap (D 7) (D 0) * swap (D 0) (D 8) * swap (D 9) (D 3) *
        swap (D 3) (D 6)) + 1 := by
    apply numCycles_eq_numCycles_mul_swap_add_one
    intro h
    have hfix : (φ * swap (D 7) (D 0) * swap (D 0) (D 8) * swap (D 9) (D 3)) (D 3) = D 3 := by
      rw [Perm.mul_apply, swap_apply_right, q9]
    exact hi.ne (by decide : (6 : Fin 10) ≠ 3) (sameCycle_of_fixed hfix h.symm)
  omega

theorem FlipHyp.six_orbit (hF : FlipHyp ρ x) {z : HalfEdge E} (hz : Six (ρ := ρ) (x := x) z) :
    EqvGen (mapStep (flipPerm ρ x) (endFlip E)) (D 0) z := by
  have s : ∀ a, EqvGen (mapStep (flipPerm ρ x) (endFlip E)) a (flipPerm ρ x a) :=
    fun a ↦ EqvGen.rel _ _ (Or.inl rfl)
  have d02 : EqvGen (mapStep (flipPerm ρ x) (endFlip E)) (D 0) (D 2) := by
    have := s (D 0); rwa [flipPerm_td0 hF] at this
  have d24 : EqvGen (mapStep (flipPerm ρ x) (endFlip E)) (D 2) (D 4) := by
    have := s (D 2); rwa [flipPerm_td2 hF] at this
  have d03 : EqvGen (mapStep (flipPerm ρ x) (endFlip E)) (D 0) (D 3) :=
    EqvGen.rel _ _ (Or.inr rfl)
  have d35 : EqvGen (mapStep (flipPerm ρ x) (endFlip E)) (D 3) (D 5) := by
    have := s (D 3); rwa [flipPerm_td3 hF] at this
  have d51 : EqvGen (mapStep (flipPerm ρ x) (endFlip E)) (D 5) (D 1) := by
    have := s (D 5); rwa [flipPerm_td5 hF] at this
  rcases hz with h | h | h | h | h | h <;> rw [h]
  · exact EqvGen.refl _
  · exact d03.trans _ _ _ (d35.trans _ _ _ d51)
  · exact d02
  · exact d03
  · exact d02.trans _ _ _ d24
  · exact d03.trans _ _ _ d35

theorem numOrbits_flipPerm_le (hF : FlipHyp ρ x) :
    numOrbits (flipPerm ρ x) (endFlip E) ≤ numOrbits ρ.rot (endFlip E) := by
  unfold numOrbits
  refine Nat.card_le_card_of_surjective (Quotient.map id fun a b h ↦ ?_) ?_
  · refine eqvGen_le_of_steps (EqvGen.equivalence _) (fun a b hab ↦ ?_) h
    rcases hab with rfl | rfl
    · by_cases h6 : Six (ρ := ρ) (x := x) a
      · have h6' : Six (ρ := ρ) (x := x) (ρ.rot a) := by
          by_contra hn
          apply hn
          rcases h6 with h | h | h | h | h | h <;> rw [h]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl hF.rot_td2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hF.rot_td5)))
        exact (EqvGen.symm _ _ (hF.six_orbit h6)).trans _ _ _ (hF.six_orbit h6')
      · exact EqvGen.rel _ _ (Or.inl (flipPerm_of_not_six h6).symm)
    · exact EqvGen.rel _ _ (Or.inr rfl)
  · intro q
    induction q using Quotient.inductionOn with | h a => exact ⟨Quotient.mk _ a, rfl⟩

theorem isPlanarMap_flipRot (hF : FlipHyp ρ x) (hρ : IsPlanarMap ρ.rot (endFlip E)) :
    IsPlanarMap (flipRot hF).rot (endFlip E) := by
  rw [flipRot_rot]
  have h1 := numCycles_flipPerm hF
  have h2 := numCycles_flipFace hF
  have h3 := numOrbits_flipPerm_le hF
  have h4 := euler_inequality (flipPerm ρ x) (endFlip E) endFlip_endFlip
  unfold IsPlanarMap at hρ ⊢
  omega

/-! ### Degrees and the deletion–contraction identity -/

theorem degree_eq_three_of {w : V} {a b c : HalfEdge E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (H : LoopMultigraph V E) (h : ∀ z, H.vertex z = w ↔ z = a ∨ z = b ∨ z = c) :
    H.degree w = 3 := by
  have h1 := degree_le_card H w {a, b, c} fun z hz ↦ by simpa using (h z).mp hz
  have h2 := card_le_degree H w {a, b, c} fun z hz ↦ (h z).mpr (by simpa using hz)
  have h3 : ({a, b, c} : Finset (HalfEdge E)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  omega

theorem degree_flipGraph (hF : FlipHyp ρ x) (w : V) : (flipGraph ρ x).degree w = G.degree w := by
  have hi := hF.inj
  by_cases hu : w = G.vertex (D 0)
  · subst hu
    rw [show G.degree (G.vertex (D 0)) = 3 from hF.deg_u]
    exact degree_eq_three_of (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) _
      (flipGraph_at_u hF)
  by_cases hv : w = G.vertex (D 3)
  · subst hv
    rw [show G.degree (G.vertex (D 3)) = 3 from hF.deg_v]
    exact degree_eq_three_of (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) _
      (flipGraph_at_v hF)
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ ?_)
  by_cases h6 : Six (ρ := ρ) (x := x) z
  · have k1 : (flipGraph ρ x).vertex z ≠ w := by
      rcases h6 with h | h | h | h | h | h <;> rw [h]
      · rw [flipGraph_vertex_td0 hF]; exact Ne.symm hu
      · rw [flipGraph_vertex_td1 hF]; exact Ne.symm hv
      · rw [flipGraph_vertex_td2 hF]; exact Ne.symm hu
      · rw [flipGraph_vertex_td3 hF]; exact Ne.symm hv
      · rw [flipGraph_vertex_td4 hF]; exact Ne.symm hu
      · rw [flipGraph_vertex_td5 hF]; exact Ne.symm hv
    have k2 : G.vertex z ≠ w := by
      rcases vertex_of_six h6 with h | h
      · rw [h]; exact Ne.symm hu
      · rw [h]; exact Ne.symm hv
    exact ⟨fun h ↦ (k1 h).elim, fun h ↦ (k2 h).elim⟩
  · rw [flipGraph_vertex_of_not_six h6]

theorem nTwo_flipGraph (hF : FlipHyp ρ x) : nTwo (flipGraph ρ x) = nTwo G := by
  unfold nTwo
  simp only [degree_flipGraph hF]

theorem flipGraph_endAt_edge (hF : FlipHyp ρ x) (j : Fin 2) :
    (flipGraph ρ x).endAt x.1 j = G.endAt x.1 j := by
  have hi := hF.inj
  have k : ∀ i, (x.1, j) = D i → i = 0 ∨ i = 3 := by
    intro i h
    have hx : (x.1, j) = D 0 ∨ (x.1, j) = D 3 := by
      rcases x with ⟨e, k⟩
      change (e, j) = (e, k) ∨ (e, j) = (e, Fin.rev k)
      fin_cases j <;> fin_cases k <;> simp
    rcases hx with hx | hx
    · exact Or.inl (hi (h.symm.trans hx))
    · exact Or.inr (hi (h.symm.trans hx))
  change (if (x.1, j) = D 1 then _ else if (x.1, j) = D 4 then _ else _) = _
  rw [ite_eq_right fun h ↦ by rcases k 1 h with h' | h' <;> exact absurd h' (by decide),
    ite_eq_right fun h ↦ by rcases k 4 h with h' | h' <;> exact absurd h' (by decide)]

theorem contractVertex_endAt_self (H : LoopMultigraph V E) (f : E) (j : Fin 2) :
    contractVertex H f (H.endAt f j) = H.endAt f 1 := by
  unfold contractVertex
  split_ifs with h
  · rfl
  · fin_cases j
    · exact (h rfl).elim
    · rfl

/-- `G / e` and `G' / e` have the same flow polynomial (they are equal graphs). -/
theorem flowPoly_contract_flip (hF : FlipHyp ρ x) :
    flowPoly (contractEdge (flipGraph ρ x) x.1) = flowPoly (contractEdge G x.1) := by
  have hcv : ∀ y, contractVertex (flipGraph ρ x) x.1 y = contractVertex G x.1 y := by
    intro y
    unfold contractVertex
    rw [flipGraph_endAt_edge hF, flipGraph_endAt_edge hF]
  have hu : contractVertex G x.1 (G.vertex (D 0)) = G.endAt x.1 1 :=
    contractVertex_endAt_self G x.1 _
  have hv : contractVertex G x.1 (G.vertex (D 3)) = G.endAt x.1 1 :=
    contractVertex_endAt_self G x.1 _
  symm
  refine flowPoly_eq_of_relabel (Relabel.ofEdgeEquiv (Equiv.refl _) fun f i ↦ ?_)
  change contractVertex (flipGraph ρ x) x.1 ((flipGraph ρ x).vertex (f.1, i)) =
    contractVertex G x.1 (G.vertex (f.1, i))
  rw [hcv, flipGraph_vertex]
  split_ifs with h1 h4
  · rw [hv, h1, vertex_td1, hu]
  · rw [hu, h4, vertex_td4, hv]
  · rfl

/-- **The deletion–contraction identity of the flip**: `F_G - F_{G'} = F_{G'-e} - F_{G-e}`. -/
theorem flowPoly_sub_flip (hF : FlipHyp ρ x) :
    flowPoly G - flowPoly (flipGraph ρ x) =
      flowPoly (FlowPolynomial.deleteEdge (flipGraph ρ x) x.1) -
        flowPoly (FlowPolynomial.deleteEdge G x.1) := by
  have hl := hF.not_loop
  have hl' : (flipGraph ρ x).endAt x.1 0 ≠ (flipGraph ρ x).endAt x.1 1 := by
    rw [flipGraph_endAt_edge hF, flipGraph_endAt_edge hF]; exact hl
  rw [flowPoly_delete_contract G x.1 hl, flowPoly_delete_contract _ x.1 hl',
    flowPoly_contract_flip hF]
  ring

/-! ### The face of `ĥ₂` becomes shorter -/

theorem not_sameCycle_flip_of_notBridge {ρ : RotationSystem G}
    (hρ : IsPlanarMap ρ.rot (endFlip E)) {z : HalfEdge E} (hz : NotBridge G z.1) :
    ¬ (ρ.rot * endFlip E).SameCycle z (endFlip E z) := by
  rcases z with ⟨f, i⟩
  have := ρ.not_sameCycle_of_notBridge hρ hz
  fin_cases i
  · exact this
  · intro h; exact this h.symm

theorem flipFace_of_not {z : HalfEdge E} (hF : FlipHyp ρ x) (h7 : z ≠ D 7) (h0 : z ≠ D 0)
    (h8 : z ≠ D 8) (h9 : z ≠ D 9) (h3 : z ≠ D 3) (h6 : z ≠ D 6) :
    (flipPerm ρ x * endFlip E) z = (ρ.rot * endFlip E) z := by
  rw [flipPerm_mul_endFlip hF]
  simp only [Perm.mul_apply]
  rw [swap_apply_of_ne_of_ne h3 h6, swap_apply_of_ne_of_ne h9 h3,
    swap_apply_of_ne_of_ne h0 h8, swap_apply_of_ne_of_ne h7 h0]

/-- **Face shortening.**  If the edges of `x`, `h₂`, `h₃` are not bridges, the face of `ĥ₂`
in the flipped map is shorter than in the old one. -/
theorem minimalPeriod_flip_lt (hF : FlipHyp ρ x) (hρ : IsPlanarMap ρ.rot (endFlip E))
    (hb0 : NotBridge G (D 0).1) (hb2 : NotBridge G (D 2).1) (hb4 : NotBridge G (D 4).1) :
    minimalPeriod ((flipRot hF).rot * endFlip E) (D 7) <
      minimalPeriod (ρ.rot * endFlip E) (D 7) := by
  have hi := hF.inj
  rw [flipRot_rot]
  set φ := ρ.rot * endFlip E with hφ
  set φ' := flipPerm ρ x * endFlip E with hφ'
  set L := minimalPeriod φ (D 7) with hL
  have p7 : φ (D 7) = D 0 := by simp [-endFlip_apply, hφ, Perm.mul_apply, flip_td7, hF.rot_td2]
  have p0 : φ (D 0) = D 4 := by simp [-endFlip_apply, hφ, Perm.mul_apply, flip_td0, rot_td3]
  have p9 : φ (D 9) = D 3 := by simp [-endFlip_apply, hφ, Perm.mul_apply, flip_td9, hF.rot_td5]
  have p6 : φ (D 6) = D 2 := by simp [-endFlip_apply, hφ, Perm.mul_apply, flip_td6, rot_td1]
  have q7 : φ' (D 7) = D 4 := by
    simp [-endFlip_apply, hφ', Perm.mul_apply, flip_td7, flipPerm_td2 hF]
  -- the face of `ĥ₂` avoids `x̄, ĥ₄, ĥ₃, ĥ₁`
  have s70 : φ.SameCycle (D 7) (D 0) := ⟨1, by simp [p7]⟩
  have n03 : ¬ φ.SameCycle (D 0) (D 3) := not_sameCycle_flip_of_notBridge hρ hb0
  have n48 : ¬ φ.SameCycle (D 4) (D 8) := not_sameCycle_flip_of_notBridge hρ hb4
  have n27 : ¬ φ.SameCycle (D 2) (D 7) := not_sameCycle_flip_of_notBridge hρ hb2
  have avoid : ∀ y, φ.SameCycle (D 7) y → y ≠ D 3 ∧ y ≠ D 9 ∧ y ≠ D 8 ∧ y ≠ D 6 := by
    intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact n03 (s70.symm.trans hy)
    · rintro rfl
      exact n03 (s70.symm.trans (hy.trans ⟨1, by simp [p9]⟩))
    · rintro rfl
      have s04 : φ.SameCycle (D 0) (D 4) := ⟨1, by simp [p0]⟩
      exact n48 (s04.symm.trans (s70.symm.trans hy))
    · rintro rfl
      exact n27 ((hy.trans ⟨1, by simp [p6]⟩).symm)
  have hLpos : 0 < L := perm_minimalPeriod_pos φ (D 7)
  have hL1 : L ≠ 1 := by
    intro h
    have := pow_minimalPeriod φ (D 7)
    rw [← hL, h, pow_one, p7] at this
    exact hi.ne (by decide) this
  have key : ∀ j, 1 ≤ j → j + 1 ≤ L → (φ' ^ j) (D 7) = (φ ^ (j + 1)) (D 7) := by
    intro j hj hjL
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [pow_two, Perm.mul_apply, q7, p7, p0]
      · rw [pow_succ', Perm.mul_apply, ih hjpos (by omega)]
        set y := (φ ^ (j + 1)) (D 7) with hy
        have hyc : φ.SameCycle (D 7) y := ⟨(j + 1 : ℕ), by rw [zpow_natCast]⟩
        obtain ⟨a3, a9, a8, a6⟩ := avoid y hyc
        have a7 : y ≠ D 7 := pow_ne_of_lt_minimalPeriod φ (D 7) (by omega) (by omega)
        have a0 : y ≠ D 0 := by
          intro h
          apply pow_ne_of_lt_minimalPeriod φ (D 7) (j := j) hjpos (by omega)
          apply φ.injective
          rw [← Perm.mul_apply, ← pow_succ', p7, ← h, hy]
        rw [flipFace_of_not hF a7 a0 a8 a9 a3 a6, ← Perm.mul_apply, ← pow_succ']
  have hper : (φ' ^ (L - 1)) (D 7) = D 7 := by
    rw [key (L - 1) (by omega) (by omega), Nat.sub_add_cancel hLpos]
    exact pow_minimalPeriod φ (D 7)
  have := minimalPeriod_le_of_pow φ' (D 7) (by omega) hper
  omega

end Flip

end GraphPuzzles.GoldenIdentity
