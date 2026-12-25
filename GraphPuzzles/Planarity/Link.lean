module

public import GraphPuzzles.Planarity.FirstHit

@[expose] public section

/-!
# The face around a deleted vertex

Let `(σ, α)` be a planar map whose faces are simple, and let `v` be a vertex.  Deleting the
edges at `v` merges the faces around `v` into one face `Φ` of the map of `G − v`; when `G − v`
is 2-connected this face is simple too, so it is a cycle `C` through all neighbours of `v`, met
in the cyclic order of the rotation at `v` (Diestel, proof of Lemma 4.4.3; Thomassen 1981).

`LinkData` records this: the darts `c j` of `Φ` (period `N`), the darts `dv k` at `v` in the
order of `σ⁻¹` (period `m`), and the monotone positions `s k` with
`z(dv k) = vD (c (s k))`, where `z d = vD (α d)` is the neighbour along `d`.
-/

namespace GraphPuzzles.Planarity

open Equiv Relation

set_option linter.unusedSectionVars false

section Link

variable {D W : Type*} [Fintype D] [DecidableEq D] [DecidableEq W]

/-- The darts of edges at `v`. -/
def AtV (α : Perm D) (vD : D → W) (v : W) (d : D) : Prop := vD d = v ∨ vD (α d) = v

instance (α : Perm D) (vD : D → W) (v : W) : DecidablePred (AtV α vD v) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The data of the face around the deleted vertex `v`. -/
structure LinkData (σ α : Perm D) (vD : D → W) (v : W) where
  N : ℕ
  c : ℕ → D
  m : ℕ
  dv : ℕ → D
  s : ℕ → ℕ
  c_off : ∀ j, ¬ AtV α vD v (c j)
  c_succ : ∀ j, vD (α (c j)) = vD (c (j + 1))
  c_inj : ∀ j j', j < N → j' < N → vD (c j) = vD (c j') → j = j'
  c_period : ∀ j, c (j + N) = c j
  m_pos : 0 < m
  dv_at : ∀ k, vD (dv k) = v
  dv_inj : ∀ k k', k < m → k' < m → dv k = dv k' → k = k'
  dv_surj : ∀ d, vD d = v → ∃ k, k < m ∧ dv k = d
  dv_succ : ∀ k, σ (dv (k + 1)) = dv k
  dv_period : dv m = dv 0
  s_zero : s 0 = 0
  s_mono : Monotone s
  s_lt : s (m - 1) < N
  s_z : ∀ k, vD (α (dv k)) = vD (c (s k))
  dv_period' : ∀ k, dv (k + m) = dv k
  s_period : ∀ k, s (k + m) = s k + N

variable {σ α : Perm D} {vD : D → W} {v : W}

/-! ### Faces at a vertex -/

theorem exists_return (σ α : Perm D) (vD : D → W) (d : D) :
    ∃ j, 0 < j ∧ vD (((σ * α) ^ j) d) = vD d :=
  ⟨orderOf (σ * α), orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩

/-- The length of the face of `d` up to its return to the vertex of `d`. -/
noncomputable def period (σ α : Perm D) (vD : D → W) (d : D) : ℕ :=
  Nat.find (exists_return σ α vD d)

theorem period_pos (d : D) : 0 < period σ α vD d := (Nat.find_spec (exists_return σ α vD d)).1

theorem period_spec (d : D) : vD (((σ * α) ^ period σ α vD d) d) = vD d :=
  (Nat.find_spec (exists_return σ α vD d)).2

theorem period_min (d : D) {j : ℕ} (hj : 0 < j) (hjP : j < period σ α vD d) :
    vD (((σ * α) ^ j) d) ≠ vD d := fun h ↦ Nat.find_min (exists_return σ α vD d) hjP ⟨hj, h⟩

theorem pow_period (hfs : ∀ h h', (σ * α).SameCycle h h' → vD h = vD h' → h = h') (d : D) :
    ((σ * α) ^ period σ α vD d) d = d :=
  hfs _ _ (Perm.sameCycle_pow_left.mpr (Perm.SameCycle.refl _ d)) (period_spec d)

theorem two_le_period (hσv : ∀ d, vD (σ d) = vD d) (hloop : ∀ d, vD (α d) ≠ vD d) (d : D) :
    2 ≤ period σ α vD d := by
  by_contra h
  have h1 : period σ α vD d = 1 := by have := period_pos (σ := σ) (α := α) (vD := vD) d; omega
  have := period_spec (σ := σ) (α := α) (vD := vD) d
  rw [h1, pow_one, Perm.mul_apply, hσv] at this
  exact hloop d this

/-- Number of darts strictly inside the face of `d`, away from its vertex. -/
noncomputable def faceLen (σ α : Perm D) (vD : D → W) (d : D) : ℕ := period σ α vD d - 2

theorem pow_faceLen_succ (hαα : ∀ d, α (α d) = d) (hσv : ∀ d, vD (σ d) = vD d)
    (hloop : ∀ d, vD (α d) ≠ vD d)
    (hfs : ∀ h h', (σ * α).SameCycle h h' → vD h = vD h' → h = h') (d : D) :
    ((σ * α) ^ (faceLen σ α vD d + 1)) d = α (σ⁻¹ d) := by
  have h2 := two_le_period hσv hloop (σ := σ) (α := α) d
  have hP := pow_period hfs d
  have he : period σ α vD d = (faceLen σ α vD d + 1) + 1 := by unfold faceLen; omega
  rw [he, pow_succ', Perm.mul_apply, Perm.mul_apply] at hP
  have : α (((σ * α) ^ (faceLen σ α vD d + 1)) d) = σ⁻¹ d := Perm.eq_inv_iff_eq.mpr hP
  rw [← this, hαα]

theorem faceLen_interior (hσv : ∀ d, vD (σ d) = vD d) (hloop : ∀ d, vD (α d) ≠ vD d) (d : D)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ faceLen σ α vD d) :
    vD (((σ * α) ^ j) d) ≠ vD d ∧ vD (α (((σ * α) ^ j) d)) ≠ vD d := by
  have h2 := two_le_period hσv hloop (σ := σ) (α := α) d
  have hjP : j < period σ α vD d := by unfold faceLen at hj; omega
  refine ⟨period_min d (by omega) hjP, fun h ↦ ?_⟩
  have := period_min (σ := σ) (α := α) (vD := vD) d (j := j + 1) (by omega) (by
    unfold faceLen at hj; omega)
  rw [pow_succ', Perm.mul_apply, Perm.mul_apply, hσv] at this
  exact this h

/-! ### Deleting the edges at `v` -/

theorem atV_alpha (hαα : ∀ d, α (α d) = d) (d : D) : AtV α vD v (α d) ↔ AtV α vD v d := by
  unfold AtV; rw [hαα]; exact or_comm

/-- The darts of the edges at `v`, as a list. -/
noncomputable def atVList (α : Perm D) (vD : D → W) (v : W) : List D :=
  (Finset.univ.filter (AtV α vD v)).toList

theorem mem_atVList (d : D) : d ∈ atVList α vD v ↔ AtV α vD v d := by simp [atVList]

/-- The rotation of `G − v`, on all darts (the darts at `v` become fixed points). -/
noncomputable def delRot (σ α : Perm D) (vD : D → W) (v : W) : Perm D :=
  spliceList σ (atVList α vD v)

theorem firstHit_delRot {d : D} (hd : ¬ AtV α vD v d) :
    FirstHit σ (fun t ↦ ¬ AtV α vD v t) d (delRot σ α vD v d) :=
  (firstHit_spliceList σ _ (by rwa [mem_atVList])).mono fun t ↦ by rw [mem_atVList]

theorem FirstHit.vertex (hσv : ∀ d, vD (σ d) = vD d) {P : D → Prop} {x z : D}
    (h : FirstHit σ P x z) : vD z = vD x := by
  obtain ⟨k, -, rfl, -, -⟩ := h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hσv, ih]

theorem delRot_vertex (hσv : ∀ d, vD (σ d) = vD d) (d : D) :
    vD (delRot σ α vD v d) = vD d :=
  spliceList_invariant σ _ vD hσv d

theorem delRot_off {d : D} (hd : ¬ AtV α vD v d) : ¬ AtV α vD v (delRot σ α vD v d) :=
  (firstHit_delRot hd).prop

theorem delRot_eq_of_off {d : D} (hd : ¬ AtV α vD v d) (h : ¬ AtV α vD v (σ d)) :
    delRot σ α vD v d = σ d :=
  (firstHit_delRot hd).unique (firstHit_one h)

/-- The face permutation of `G − v`. -/
noncomputable def delFace (σ α : Perm D) (vD : D → W) (v : W) : Perm D := delRot σ α vD v * α

theorem delFace_off (hαα : ∀ d, α (α d) = d) {d : D} (hd : ¬ AtV α vD v d) :
    ¬ AtV α vD v (delFace σ α vD v d) :=
  delRot_off ((atV_alpha hαα d).not.mpr hd)

theorem delFace_pow_off (hαα : ∀ d, α (α d) = d) {d : D} (hd : ¬ AtV α vD v d) (j : ℕ) :
    ¬ AtV α vD v ((delFace σ α vD v ^ j) d) := by
  induction j with
  | zero => simpa using hd
  | succ j ih => rw [pow_succ', Perm.mul_apply]; exact delFace_off hαα ih

/-- Faces of `G − v` are simple when `G − v` is 2-connected. -/
theorem delFace_simple (hαα : ∀ d, α (α d) = d) (hσv : ∀ d, vD (σ d) = vD d)
    (hσc : ∀ d d', vD d = vD d' → σ.SameCycle d d') (hloop : ∀ d, vD (α d) ≠ vD d)
    (hp : IsPlanarMap σ α)
    (h3 : ∀ w (d d' : D), ¬ AtV α vD v d → ¬ AtV α vD v d' → vD d ≠ w → vD d' ≠ w →
      EqvGen (fun a b ↦ ∃ c, ¬ AtV α vD v c ∧ vD c = a ∧ vD (α c) = b ∧ a ≠ w ∧ b ≠ w)
        (vD d) (vD d'))
    {h h' : D} (hh : ¬ AtV α vD v h) (hh' : ¬ AtV α vD v h')
    (hf : (delFace σ α vD v).SameCycle h h') (hv : vD h = vD h') : h = h' := by
  classical
  set S : D → Prop := fun d ↦ ¬ AtV α vD v d with hS
  set σ' := delRot σ α vD v with hσ'
  have hσS : ∀ x, S (σ' x) ↔ S x := by
    intro x
    by_cases hx : S x
    · exact iff_of_true (delRot_off hx) hx
    · have : σ' x = x := spliceList_apply_mem _ _ x ((mem_atVList x).mpr (not_not.mp hx))
      rw [this]
  have hαS : ∀ x, S (α x) ↔ S x := fun x ↦ (atV_alpha hαα x).not
  have hp' : IsPlanarMap σ' α := isPlanarMap_spliceList hαα hp _
  have hres := ((isPlanarMap_iff_restrict S hαα hσS hαS).mp hp').1
  have key := face_simple (σ := σ'.subtypePerm hσS) (α := α.subtypePerm hαS)
    (fun d : {d // S d} ↦ vD d.1) (fun d ↦ Subtype.ext (hαα d.1))
    (fun d ↦ delRot_vertex hσv d.1)
    (fun d d' hdd' ↦ Perm.sameCycle_subtypePerm.mpr ((sameCycle_spliceList_iff σ _
      (fun hm ↦ d.2 ((mem_atVList _).mp hm)) (fun hm ↦ d'.2 ((mem_atVList _).mp hm))).mpr
      (hσc _ _ hdd')))
    (fun d ↦ hloop d.1)
    (fun w d d' hd hd' ↦ by
      refine eqvGen_mono (fun a b hab ↦ ?_) (h3 w d.1 d'.1 d.2 d'.2 hd hd')
      obtain ⟨c, hc, rfl, rfl, ha, hb⟩ := hab
      exact ⟨⟨c, hc⟩, rfl, rfl, ha, hb⟩)
    hres (h := ⟨h, hh⟩) (h' := ⟨h', hh'⟩)
    (by
      have hface : ∀ x, S (delFace σ α vD v x) ↔ S x :=
        fun x ↦ (hσS (α x)).trans (hαS x)
      have heq : σ'.subtypePerm hσS * α.subtypePerm hαS =
          (delFace σ α vD v).subtypePerm hface :=
        Equiv.ext fun x ↦ Subtype.ext rfl
      rw [heq]
      exact Perm.sameCycle_subtypePerm.mpr hf)
    hv
  exact congrArg Subtype.val key

/-! ### Walking around `v` -/

variable (hαα : ∀ d, α (α d) = d) (hσv : ∀ d, vD (σ d) = vD d)
  (hloop : ∀ d, vD (α d) ≠ vD d)
  (hfs : ∀ h h', (σ * α).SameCycle h h' → vD h = vD h' → h = h')

include hαα hσv hloop hfs in
theorem atV_alpha_inv {d : D} (hd : vD d = v) : AtV α vD v (α (σ⁻¹ d)) := by
  right; rw [hαα]
  have := hσv (σ⁻¹ d)
  rw [show σ (σ⁻¹ d) = d by simp] at this
  rw [← this, hd]

include hαα hσv hloop hfs in
/-- One step around `v`: from the first dart of `G − v` after `α d` at the neighbour along `d`,
the face of `G − v` runs through the interior of the face of `d` and reaches the first dart after
`α (σ⁻¹ d)`. -/
theorem firstHit_step {d z : D} (hd : vD d = v)
    (hz : FirstHit σ (fun t ↦ ¬ AtV α vD v t) (α d) z) :
    FirstHit σ (fun t ↦ ¬ AtV α vD v t) (α (σ⁻¹ d))
      ((delFace σ α vD v ^ faceLen σ α vD d) z) := by
  have hlast := pow_faceLen_succ hαα hσv hloop hfs d
  have hA := atV_alpha_inv hαα hσv hloop hfs (v := v) hd
  rcases Nat.eq_zero_or_pos (faceLen σ α vD d) with h0 | hpos
  · rw [h0, pow_zero, Perm.one_apply]
    rw [h0, zero_add, pow_one, Perm.mul_apply] at hlast
    rw [firstHit_succ_iff (by rw [hlast]; exact not_not.mpr hA), hlast] at hz
    exact hz
  · -- the first dart after `α d` is `φ d`
    have hint : ∀ j, 1 ≤ j → j ≤ faceLen σ α vD d → ¬ AtV α vD v (((σ * α) ^ j) d) := by
      intro j hj1 hj
      have := faceLen_interior hσv hloop d hj1 hj
      rw [hd] at this
      unfold AtV; tauto
    have hz1 : z = (σ * α) d := by
      have := hint 1 le_rfl hpos
      rw [pow_one] at this
      exact hz.unique (firstHit_one this)
    -- inside the face
    have hin : ∀ i, i + 1 ≤ faceLen σ α vD d →
        (delFace σ α vD v ^ i) z = ((σ * α) ^ (i + 1)) d := by
      intro i hi
      induction i with
      | zero => simp [hz1]
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, ih (by omega)]
        have h1 := hint (i + 1) (by omega) (by omega)
        have h2 := hint (i + 2) (by omega) hi
        change delRot σ α vD v (α _) = _
        rw [delRot_eq_of_off ((atV_alpha hαα _).not.mpr h1)]
        · rw [show i + 1 + 1 = i + 2 by omega, pow_succ' (σ * α) (i + 1), Perm.mul_apply]; rfl
        · rw [show σ (α (((σ * α) ^ (i + 1)) d)) = ((σ * α) ^ (i + 2)) d by
            rw [show i + 2 = (i + 1) + 1 by omega, pow_succ' (σ * α) (i + 1)]; rfl]
          exact h2
    obtain ⟨l, hl⟩ : ∃ l, faceLen σ α vD d = l + 1 := ⟨faceLen σ α vD d - 1, by omega⟩
    rw [hl, pow_succ', Perm.mul_apply, hin l (by omega)]
    set t := ((σ * α) ^ (l + 1)) d
    have ht : ¬ AtV α vD v t := hint (l + 1) (by omega) (by omega)
    have hαt : ¬ AtV α vD v (α t) := (atV_alpha hαα t).not.mpr ht
    change FirstHit _ _ _ (delRot σ α vD v (α t))
    have hσt : σ (α t) = α (σ⁻¹ d) := by
      rw [← hlast, hl, pow_succ' (σ * α) (l + 1)]; rfl
    have := firstHit_delRot (σ := σ) hαt
    rwa [firstHit_succ_iff (by rw [hσt]; exact not_not.mpr hA), hσt] at this

include hαα hσv hloop hfs in
theorem slot_eq {d z : D} (hd : vD d = v) (hz : FirstHit σ (fun t ↦ ¬ AtV α vD v t) (α d) z)
    {i : ℕ} (hi : i < faceLen σ α vD d) :
    (delFace σ α vD v ^ i) z = ((σ * α) ^ (i + 1)) d := by
  have hint : ∀ j, 1 ≤ j → j ≤ faceLen σ α vD d → ¬ AtV α vD v (((σ * α) ^ j) d) := by
    intro j hj1 hj
    have := faceLen_interior hσv hloop d hj1 hj
    rw [hd] at this
    unfold AtV; tauto
  have hz1 : z = (σ * α) d := by
    have := hint 1 le_rfl (by omega)
    rw [pow_one] at this
    exact hz.unique (firstHit_one this)
  induction i with
  | zero => simp [hz1]
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    have h1 := hint (i + 1) (by omega) (by omega)
    have h2 := hint (i + 2) (by omega) (by omega)
    change delRot σ α vD v (α _) = _
    rw [delRot_eq_of_off ((atV_alpha hαα _).not.mpr h1)]
    · rw [show i + 1 + 1 = i + 2 by omega, pow_succ' (σ * α) (i + 1), Perm.mul_apply]; rfl
    · rw [show σ (α (((σ * α) ^ (i + 1)) d)) = ((σ * α) ^ (i + 2)) d by
        rw [show i + 2 = (i + 1) + 1 by omega, pow_succ' (σ * α) (i + 1)]; rfl]
      exact h2

include hαα hσv hloop hfs in
/-- Distinct interior slots of faces at `v` carry distinct darts. -/
theorem slot_inj {d d' : D} (hd : vD d = v) (hd' : vD d' = v) {i i' : ℕ}
    (hi : i < faceLen σ α vD d) (hi' : i' < faceLen σ α vD d')
    (h : ((σ * α) ^ (i + 1)) d = ((σ * α) ^ (i' + 1)) d') : d = d' ∧ i = i' := by
  have hdd : d = d' := by
    refine hfs d d' ?_ (hd.trans hd'.symm)
    have h1 : (σ * α).SameCycle d (((σ * α) ^ (i + 1)) d) :=
      Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ d)
    have h2 : (σ * α).SameCycle d' (((σ * α) ^ (i' + 1)) d') :=
      Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ d')
    exact h1.trans (h ▸ h2.symm)
  subst hdd
  refine ⟨rfl, ?_⟩
  have h2 := two_le_period hσv hloop (σ := σ) (α := α) d
  by_contra hne
  wlog hlt : i < i' generalizing i i'
  · exact this hi' hi h.symm (Ne.symm hne) (by omega)
  have hfix : ((σ * α) ^ (i' - i)) d = d := by
    have : ((σ * α) ^ (i + 1)) (((σ * α) ^ (i' - i)) d) = ((σ * α) ^ (i + 1)) d := by
      rw [← Perm.mul_apply, ← pow_add, show i + 1 + (i' - i) = i' + 1 by omega, h]
    exact (((σ * α) ^ (i + 1)).injective this)
  exact period_min (σ := σ) (α := α) (vD := vD) d (j := i' - i) (by omega)
    (by unfold faceLen at hi'; omega) (by rw [hfix])

theorem exists_slot (l : ℕ → ℕ) : ∀ (m j : ℕ), j < ∑ i ∈ Finset.range m, l i →
    ∃ k, k < m ∧ ∑ i ∈ Finset.range k, l i ≤ j ∧ j < ∑ i ∈ Finset.range k, l i + l k := by
  intro m
  induction m with
  | zero => intro j hj; simp at hj
  | succ m ih =>
    intro j hj
    rw [Finset.sum_range_succ] at hj
    by_cases hjm : j < ∑ i ∈ Finset.range m, l i
    · obtain ⟨k, hk, h1, h2⟩ := ih j hjm
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨m, by omega, by omega, hj⟩

include hαα hσv hloop hfs in
/-- **The link of a vertex.** -/
theorem exists_linkData (hσc : ∀ d d', vD d = vD d' → σ.SameCycle d d') (hp : IsPlanarMap σ α)
    (h3 : ∀ w (d d' : D), ¬ AtV α vD v d → ¬ AtV α vD v d' → vD d ≠ w → vD d' ≠ w →
      EqvGen (fun a b ↦ ∃ c, ¬ AtV α vD v c ∧ vD c = a ∧ vD (α c) = b ∧ a ≠ w ∧ b ≠ w)
        (vD d) (vD d'))
    (hnb : ∀ d, vD d = v → ∃ g, ¬ AtV α vD v g ∧ vD g = vD (α d))
    (htwo : ∃ d d', vD d = v ∧ vD d' = v ∧ vD (α d) ≠ vD (α d')) :
    Nonempty (LinkData σ α vD v) := by
  classical
  set P : D → Prop := fun t ↦ ¬ AtV α vD v t with hP
  set φ' := delFace σ α vD v with hφ'
  have hσv' : ∀ x, vD (σ⁻¹ x) = vD x := fun x ↦ by
    rw [← hσv (σ⁻¹ x)]; simp
  -- a dart at `v` whose face has interior
  obtain ⟨d₁, hd₁, hlen₁⟩ : ∃ d, vD d = v ∧ 1 ≤ faceLen σ α vD d := by
    by_contra hno
    push Not at hno
    obtain ⟨d, d', hd, hd', hne⟩ := htwo
    have hstep : ∀ t, vD t = v → vD (α (σ⁻¹ t)) = vD (α t) := by
      intro t ht
      have h0 : faceLen σ α vD t = 0 := by have := hno t ht; omega
      have hl := pow_faceLen_succ hαα hσv hloop hfs t
      rw [h0, zero_add, pow_one, Perm.mul_apply] at hl
      rw [← hl, hσv]
    have hall : ∀ i : ℕ, vD ((σ⁻¹ ^ i) d) = v ∧ vD (α ((σ⁻¹ ^ i) d)) = vD (α d) := by
      intro i
      induction i with
      | zero => simp [hd]
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply]
        exact ⟨by rw [hσv', ih.1], by rw [hstep _ ih.1, ih.2]⟩
    obtain ⟨i, hi⟩ := (Perm.sameCycle_inv.mpr (hσc d d' (hd.trans hd'.symm))).exists_nat_pow_eq
    have := (hall i).2
    rw [hi] at this
    exact hne this.symm
  set d₀ := σ⁻¹ d₁ with hd₀def
  have hd₀ : vD d₀ = v := by rw [hσv', hd₁]
  -- the darts at `v`
  have hexm : ∃ k, 0 < k ∧ (σ⁻¹ ^ k) d₀ = d₀ :=
    ⟨orderOf σ⁻¹, orderOf_pos _, by rw [pow_orderOf_eq_one]; rfl⟩
  set m := Nat.find hexm with hm
  have hm_pos : 0 < m := (Nat.find_spec hexm).1
  have hm_fix : (σ⁻¹ ^ m) d₀ = d₀ := (Nat.find_spec hexm).2
  set dv : ℕ → D := fun k ↦ (σ⁻¹ ^ k) d₀ with hdv
  have dv0 : dv 0 = d₀ := by simp only [hdv, pow_zero, Perm.one_apply]
  have dv_succ' : ∀ k, dv (k + 1) = σ⁻¹ (dv k) := fun k ↦ by
    simp only [hdv, pow_succ', Perm.mul_apply]
  have dv_at : ∀ k, vD (dv k) = v := by
    intro k
    induction k with
    | zero => rw [dv0]; exact hd₀
    | succ k ih => rw [dv_succ', hσv', ih]
  have dv_succ : ∀ k, σ (dv (k + 1)) = dv k := fun k ↦ by rw [dv_succ']; simp
  have dv_inj : ∀ a b, a < m → b < m → dv a = dv b → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    have hfix : (σ⁻¹ ^ (b - a)) d₀ = d₀ := by
      have : (σ⁻¹ ^ a) ((σ⁻¹ ^ (b - a)) d₀) = (σ⁻¹ ^ a) d₀ := by
        rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
        exact hab.symm
      exact (σ⁻¹ ^ a).injective this
    exact Nat.find_min hexm (show b - a < m by omega) ⟨by omega, hfix⟩
  have dv_surj : ∀ d, vD d = v → ∃ k, k < m ∧ dv k = d := by
    intro d hd
    obtain ⟨i, hi⟩ := (Perm.sameCycle_inv.mpr (hσc d₀ d (hd₀.trans hd.symm))).exists_nat_pow_eq
    refine ⟨i % m, Nat.mod_lt _ hm_pos, ?_⟩
    have hq : (σ⁻¹ ^ (m * (i / m))) d₀ = d₀ := by
      rw [pow_mul]; exact Perm.pow_apply_eq_self_of_apply_eq_self hm_fix _
    rw [← hi]
    conv_rhs => rw [← Nat.mod_add_div i m]
    simp only [hdv]
    rw [pow_add, Perm.mul_apply, hq]
  have dv_period : dv m = dv 0 := by rw [dv0]; exact hm_fix
  have hdvm1 : dv (m - 1) = d₁ := by
    have := dv_succ (m - 1)
    rw [show m - 1 + 1 = m by omega, dv_period, dv0] at this
    rw [← this, hd₀def]; simp
  -- the face `Φ`
  obtain ⟨g, hg, hgv⟩ := hnb d₀ hd₀
  obtain ⟨g₀, hg₀⟩ := exists_firstHit (σ := σ) (P := P) (hσc (α d₀) g hgv.symm) hg
  set len : ℕ → ℕ := fun k ↦ faceLen σ α vD (dv k) with hlen
  set sk : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, len i with hsk
  set c : ℕ → D := fun j ↦ (φ' ^ j) g₀ with hc
  have hsk_succ : ∀ k, sk (k + 1) = sk k + len k := fun k ↦ Finset.sum_range_succ _ _
  have hc_s : ∀ k, FirstHit σ P (α (dv k)) (c (sk k)) := by
    intro k
    induction k with
    | zero =>
      show FirstHit σ P (α (dv 0)) ((φ' ^ (sk 0)) g₀)
      rw [dv0, show sk 0 = 0 by simp [hsk], pow_zero, Perm.one_apply]
      exact hg₀
    | succ k ih =>
      have := firstHit_step hαα hσv hloop hfs (dv_at k) ih
      rw [← dv_succ'] at this
      convert this using 1
      simp only [hc, hsk_succ]
      rw [add_comm, pow_add, Perm.mul_apply]
  set N := sk m with hN
  have hcN : c N = g₀ := by
    have := hc_s m
    rw [dv_period] at this
    exact this.unique (by rw [dv0]; exact hg₀)
  have hcper : ∀ j, c (j + N) = c j := fun j ↦ by
    simp only [hc]
    rw [pow_add, Perm.mul_apply]
    change (φ' ^ j) (c N) = _
    rw [hcN]
  have hsk_mono : Monotone sk := fun a b hab ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hs_lt : sk (m - 1) < N := by
    have := hsk_succ (m - 1)
    rw [show m - 1 + 1 = m by omega] at this
    have hl : 1 ≤ len (m - 1) := by simp only [hlen]; rw [hdvm1]; exact hlen₁
    omega
  have hc_off : ∀ j, ¬ AtV α vD v (c j) := fun j ↦ delFace_pow_off hαα hg₀.prop j
  have hc_succ : ∀ j, vD (α (c j)) = vD (c (j + 1)) := fun j ↦ by
    simp only [hc]
    rw [pow_succ', Perm.mul_apply]
    exact (delRot_vertex hσv _).symm
  have hc_slot : ∀ j, j < N → ∃ k, k < m ∧ ∃ i, i < len k ∧ c j = ((σ * α) ^ (i + 1)) (dv k) ∧
      j = sk k + i := by
    intro j hj
    obtain ⟨k, hk, h1, h2⟩ := exists_slot len m j hj
    refine ⟨k, hk, j - sk k, by simp only [hsk] at h1 h2 ⊢; omega, ?_, by
      simp only [hsk] at h1 ⊢; omega⟩
    have := slot_eq hαα hσv hloop hfs (dv_at k) (hc_s k) (i := j - sk k)
      (by simp only [hsk, hlen] at h1 h2 ⊢; omega)
    rw [← this]
    simp only [hc]
    rw [← Perm.mul_apply, ← pow_add, show j - sk k + sk k = j by simp only [hsk] at h1 ⊢; omega]
  have hc_inj : ∀ j j', j < N → j' < N → vD (c j) = vD (c j') → j = j' := by
    intro j j' hj hj' hv
    have hcc : c j = c j' := by
      refine delFace_simple hαα hσv hσc hloop hp h3 (hc_off j) (hc_off j') ?_ hv
      have h1 : φ'.SameCycle g₀ (c j) := Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ _)
      have h2 : φ'.SameCycle g₀ (c j') := Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl _ _)
      exact h1.symm.trans h2
    obtain ⟨k, hk, i, hi, hcj, rfl⟩ := hc_slot j hj
    obtain ⟨k', hk', i', hi', hcj', rfl⟩ := hc_slot j' hj'
    rw [hcj, hcj'] at hcc
    obtain ⟨h1, rfl⟩ := slot_inj hαα hσv hloop hfs (dv_at k) (dv_at k') hi hi' hcc
    rw [dv_inj k k' hk hk' h1]
  have dv_per : ∀ k, dv (k + m) = dv k := by
    intro k
    simp only [hdv]
    rw [pow_add, Perm.mul_apply, hm_fix]
  have hs_per : ∀ k, sk (k + m) = sk k + N := by
    intro k
    simp only [hsk, hN]
    rw [add_comm k m, Finset.sum_range_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hlen]
    rw [add_comm m i, dv_per]
  exact ⟨⟨N, c, m, dv, sk, hc_off, hc_succ, hc_inj, hcper, hm_pos, dv_at, dv_inj, dv_surj,
    dv_succ, dv_period, by simp [hsk], hsk_mono, hs_lt,
    fun k ↦ ((hc_s k).vertex hσv).symm, dv_per, hs_per⟩⟩

end Link

end GraphPuzzles.Planarity
