module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The three edges at a vertex of the model

The rim edge leaving `v`, the rim edge arriving at `v` and the spoke at `v`; the degree in an
edge set in terms of these; the multiplicities of a trial at a vertex.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Ext

open LoopMultigraph RemovableCircuits

variable {n : ℕ} (π : Equiv.Perm (Fin n))

/-- The next vertex on the rim. -/
def nx (v : Bool × Fin n) : Bool × Fin n := (v.1, finRotate n v.2)

/-- The previous vertex on the rim. -/
def pv (v : Bool × Fin n) : Bool × Fin n := (v.1, sh v.2 (n - 1))

/-- The other end of the spoke. -/
def sp : Bool × Fin n → Bool × Fin n
  | (false, i) => (true, π i)
  | (true, q) => (false, π.symm q)

theorem rot_val (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ n => rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem nx_pv (v : Bool × Fin n) : nx (pv v) = v := by
  obtain ⟨b, i⟩ := v
  refine Prod.ext rfl (Fin.ext ?_)
  have := i.isLt
  change (finRotate n (sh i (n - 1))).val = i.val
  rw [rot_val]
  change ((i.val + (n - 1)) % n + 1) % n = i.val
  rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt this]

theorem nx_inj {v w : Bool × Fin n} (h : nx v = nx w) : v = w := by
  obtain ⟨b, i⟩ := v
  obtain ⟨c, j⟩ := w
  simpa [nx] using h

theorem pv_nx (v : Bool × Fin n) : pv (nx v) = v := nx_inj (nx_pv _)

theorem nx_ne (hn : 3 ≤ n) (v : Bool × Fin n) : nx v ≠ v := by
  intro h
  have h2 := congrArg (fun x : Bool × Fin n ↦ x.2.val) h
  change (finRotate n v.2).val = v.2.val at h2
  rw [rot_val] at h2
  have := v.2.isLt
  rcases Nat.lt_or_ge (v.2.val + 1) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h2; omega
  · rw [show v.2.val + 1 = n by omega, Nat.mod_self] at h2; omega

theorem pv_ne (hn : 3 ≤ n) (v : Bool × Fin n) : pv v ≠ v := fun h ↦
  nx_ne hn (pv v) (by rw [nx_pv, h])

theorem sp_sp (v : Bool × Fin n) : sp π (sp π v) = v := by
  obtain ⟨_ | _, i⟩ := v <;> simp [sp]

theorem sp_ne (v : Bool × Fin n) : sp π v ≠ v := by
  obtain ⟨_ | _, i⟩ := v <;> simp [sp]

theorem spokeAt_sp (v : Bool × Fin n) : spokeAt π (sp π v) = spokeAt π v := by
  obtain ⟨_ | _, i⟩ := v <;> simp [sp, spokeAt]

/-- The edge leaving `v`. -/
abbrev er (v : Bool × Fin n) : PEdge n := .inl v
/-- The edge arriving at `v`. -/
abbrev el (v : Bool × Fin n) : PEdge n := .inl (pv v)
/-- The spoke at `v`. -/
abbrev es (v : Bool × Fin n) : PEdge n := .inr (spokeAt π v)

theorem end_inl (v : Bool × Fin n) :
    (permGraph π).endAt (.inl v) 0 = v ∧ (permGraph π).endAt (.inl v) 1 = nx v := ⟨rfl, rfl⟩

theorem end_inr (i : Fin n) :
    (permGraph π).endAt (.inr i) 0 = (false, i) ∧
      (permGraph π).endAt (.inr i) 1 = sp π (false, i) := ⟨rfl, rfl⟩

theorem inl_one_iff (u v : Bool × Fin n) : nx u = v ↔ (Sum.inl u : PEdge n) = el v := by
  constructor
  · rintro rfl; rw [el, pv_nx]
  · intro h; rw [Sum.inl.inj h, nx_pv]

theorem degreeIn_eq (M : Finset (PEdge n)) (v : Bool × Fin n) :
    (permGraph π).degreeIn M v =
      (if er v ∈ M then 1 else 0) + (if el v ∈ M then 1 else 0) +
        (if es π v ∈ M then 1 else 0) := by
  have h : (M ×ˢ (Finset.univ : Finset (Fin 2))).filter
      (fun h ↦ (permGraph π).endAt h.1 h.2 = v) =
      ({(er v, 0), (el v, 1), (es π v, if v.1 then 1 else 0)} :
        Finset (PEdge n × Fin 2)).filter fun h ↦ h.1 ∈ M := by
    ext ⟨e, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [and_comm]
    refine and_congr_left fun _ ↦ ?_
    rcases e with u | i
    · fin_cases j
      · change u = v ↔ _
        simp
      · change nx u = v ↔ _
        rw [inl_one_iff]; simp
    · obtain ⟨_ | _, q⟩ := v
      · fin_cases j
        · change (false, i) = (false, q) ↔ _
          simp [spokeAt]
        · change (true, π i) = (false, q) ↔ _
          simp
      · fin_cases j
        · change (false, i) = (true, q) ↔ _
          simp
        · change (true, π i) = (true, q) ↔ _
          simp [spokeAt, Equiv.eq_symm_apply]
  unfold degreeIn
  rw [h, Finset.card_filter, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, add_assoc]

/-- `e` is one of the three edges at `v`. -/
def At (e : PEdge n) (v : Bool × Fin n) : Prop := e = er v ∨ e = el v ∨ e = es π v

theorem at_iff (e : PEdge n) (v : Bool × Fin n) :
    At π e v ↔ (permGraph π).endAt e 0 = v ∨ (permGraph π).endAt e 1 = v := by
  unfold At
  rcases e with u | i
  · rw [(end_inl π u).1, (end_inl π u).2, inl_one_iff]; simp
  · rw [(end_inr π i).1, (end_inr π i).2]
    obtain ⟨_ | _, q⟩ := v
    · simp [sp, spokeAt]
    · simp [sp, spokeAt, Equiv.eq_symm_apply]

theorem no_loop (hn : 3 ≤ n) (e : PEdge n) :
    (permGraph π).endAt e 0 ≠ (permGraph π).endAt e 1 := by
  rcases e with u | i
  · exact (nx_ne hn u).symm
  · exact (sp_ne π _).symm

theorem er_ne_el (hn : 3 ≤ n) (v : Bool × Fin n) : er v ≠ el v := fun h ↦
  pv_ne hn v (Sum.inl.inj h).symm

variable {π} {m : PEdge n → ℕ} (hm : TrialLike π m)
include hm

/-- The multiplicities at a vertex. -/
theorem local_sum (v : Bool × Fin n) :
    m (er v) + m (el v) + m (es π v) = 4 ∧ m (er v) ≤ 2 ∧ m (el v) ≤ 2 ∧ m (es π v) ≤ 2 ∧
      1 ≤ m (es π v) :=
  ⟨hm.quartic v, hm.le_two _, hm.le_two _, hm.le_two _, hm.spoke_pos _⟩

omit hm in
theorem isH_iff (v : Bool × Fin n) :
    IsH π m v ↔ m (er v) = 1 ∨ m (el v) = 1 ∨ m (es π v) = 1 := by
  unfold IsH
  constructor
  · rintro ⟨e, he, h⟩
    rcases (at_iff π e v).2 h with rfl | rfl | rfl <;> simp [he]
  · rintro (h | h | h)
    · exact ⟨_, h, (at_iff π _ v).1 (Or.inl rfl)⟩
    · exact ⟨_, h, (at_iff π _ v).1 (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, h, (at_iff π _ v).1 (Or.inr (Or.inr rfl))⟩

end GraphPuzzles.BergeFulkersonPermutation.Ext
