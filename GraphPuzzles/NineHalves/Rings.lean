module

public import GraphPuzzles.NineHalves.Shore

@[expose] public section

/-! # Completing the two paths to a smaller cycle permutation graph

The label set need not be an initial interval. Number it in the order
of the first rim to apply IV.9, then transport the cells and the two
uncovered vertices back to the original names. -/

namespace GraphPuzzles.NineHalves

structure Rings (α : Type*) (m : ℕ) where
  row : Bool → Row α
  set : Finset α
  length : ∀ c, (row c).n = m
  labels : ∀ c, (row c).set = set

namespace Rings

variable {α : Type*} {m : ℕ} (R : Rings α m)

structure Valid (R : Rings α m) (w : Board α) : Prop where
  wt : ∀ c u, u ∈ R.set → (w c u).wt ≤ 1
  adj : ∀ c i, i+1 < m →
    (w c ((R.row c).get i)).right = opp (w c ((R.row c).get (i+1))).left
  wrap : ∀ c, (w c ((R.row c).get (m-1))).right = opp (w c ((R.row c).get 0)).left
  spoke : ∀ u ∈ R.set, (w false u).spoke = opp (w true u).spoke

def holes (w : Board α) : Finset (Bool × α) :=
  (Finset.univ ×ˢ R.set).filter (fun v ↦ (w v.1 v.2).wt = 0)

@[simp] theorem mem_holes {w : Board α} {c : Bool} {v : α} :
    (c,v) ∈ R.holes w ↔ v ∈ R.set ∧ (w c v).wt = 0 := by simp [holes]

theorem get_mem (c : Bool) {i : ℕ} (hi : i < m) : (R.row c).get i ∈ R.set :=
  R.labels c ▸ (R.row c).mem i (by rwa [R.length])

variable [NeZero m]

def code (c : Bool) (u : α) : Fin m := Fin.ofNat m ((R.row c).idx u)

theorem code_get (c : Bool) {i : ℕ} (hi : i < m) :
    R.code c ((R.row c).get i) = Fin.ofNat m i := by
  rw [code,(R.row c).pos _ (by rwa [R.length])]

theorem get_code (c : Bool) {u : α} (hu : u ∈ R.set) :
    (R.row c).get (R.code c u).val = u := by
  have hm : u ∈ (R.row c).set := by rwa [R.labels]
  have hi := (R.row c).lt u hm
  rw [R.length] at hi
  simp [code,Fin.ofNat,Nat.mod_eq_of_lt hi,(R.row c).get_idx u hm]

theorem injective (c : Bool) {u v : α} (hu : u ∈ R.set) (hv : v ∈ R.set)
    (h : R.code c u = R.code c v) : u = v := by
  rw [← R.get_code c hu,h,R.get_code c hv]

def perm (c : Bool) : Equiv.Perm (Fin m) where
  toFun i := R.code c ((R.row false).get i.val)
  invFun i := R.code false ((R.row c).get i.val)
  left_inv i := by
    dsimp only
    rw [R.get_code _ (R.get_mem _ i.isLt),R.code_get _ i.isLt,S2Dist.ofNat_val]
  right_inv i := by
    dsimp only
    rw [R.get_code _ (R.get_mem _ i.isLt),R.code_get _ i.isLt,S2Dist.ofNat_val]

def frame : Frame m := ⟨R.perm⟩

theorem succ (c : Bool) (i : ℕ) (hi : i < m) :
    R.frame.succ c (R.code false ((R.row c).get i)) =
    R.code false ((R.row c).get ((i+1)%m)) := by
  change R.code false ((R.row c).get
    ((R.code c ((R.row false).get (R.code false ((R.row c).get i)).val)+1 : Fin m).val)) = _
  rw [R.get_code _ (R.get_mem _ hi),R.code_get _ hi,← S2Dist.ofNat_one,← S2Dist.ofNat_add]
  rfl

def lift (w : Frame.Vertex m → Cell) : Board α := fun c u ↦ w (c,R.code false u)

variable {R} {w : Frame.Vertex m → Cell}

theorem lift_valid (hw : R.frame.Valid w) : R.Valid (R.lift w) := by
  have adj (c : Bool) (i : ℕ) (hi : i < m) :
      (R.lift w c ((R.row c).get i)).right =
      opp (R.lift w c ((R.row c).get ((i+1)%m))).left := by
    have hh := hw.rim c (R.code false ((R.row c).get i))
    rw [R.succ c i hi] at hh
    exact hh
  refine ⟨fun _ _ _ ↦ hw.wt _,fun c i hi ↦ ?_,fun c ↦ ?_,fun _ _ ↦ hw.spoke _⟩
  · simpa only [Nat.mod_eq_of_lt hi] using adj c i (by omega)
  · have hm := NeZero.pos m
    simpa only [Nat.sub_add_cancel hm,Nat.mod_self] using adj c (m-1) (by omega)

theorem lift_count (R : Rings α m) (w : Frame.Vertex m → Cell) :
    (R.holes (R.lift w)).card = (Frame.holes w).card := by
  apply Finset.card_bij (fun v _ ↦ (v.1,R.code false v.2))
  · rintro ⟨c,v⟩ hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(R.mem_holes.mp hv).2⟩
  · rintro ⟨c,v⟩ hv ⟨d,u⟩ hu h
    obtain ⟨h0,h1⟩ := Prod.mk.inj h
    exact Prod.ext h0 (R.injective _ (R.mem_holes.mp hv).1 (R.mem_holes.mp hu).1 h1)
  · rintro ⟨c,i⟩ hi
    have he := (R.code_get false i.isLt).trans (S2Dist.ofNat_val i)
    refine ⟨(c,(R.row false).get i.val),R.mem_holes.mpr ⟨R.get_mem _ i.isLt,?_⟩,Prod.ext rfl he⟩
    rw [lift,he]
    exact (Finset.mem_filter.mp hi).2

omit [NeZero m] in
def Opposite (R : Rings α m) (w : Board α) : Prop :=
  ∀ c v d u, (c,v) ∈ R.holes w → (d,u) ∈ R.holes w → (c,v) ≠ (d,u) →
    (w c v).z ≠ (w d u).z

theorem opposite (hv : R.frame.Valid w) (hm : 3 ≤ m) (hh : (Frame.holes w).card = 2) :
    R.Opposite (R.lift w) := by
  have h2 : 2 ≤ m := by omega
  obtain ⟨⟨p,q,-,he,hp,hq⟩,-⟩ :=
    S3Ineq.exposed_signs (S2Num.degree_graph R.frame) (hv.alt h2 hh)
  rw [hv.missed h2] at he
  intro c v d u h1 h2 hne
  have hpq : (c,R.code false v) ≠ (d,R.code false u) := fun h ↦
    hne (Prod.ext (Prod.mk.inj h).1 (R.injective _ (R.mem_holes.mp h1).1
      (R.mem_holes.mp h2).1 (Prod.mk.inj h).2))
  have a : (c,R.code false v) ∈ Frame.holes w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(R.mem_holes.mp h1).2⟩
  have b : (d,R.code false u) ∈ Frame.holes w :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(R.mem_holes.mp h2).2⟩
  simp only [he,Finset.mem_insert,Finset.mem_singleton] at a b
  intro h
  have he' := congrArg valSign h
  unfold lift at he'
  grind

/-- The matching input for a closure whose rim length is not five. -/
theorem obtain_two (R : Rings α m) (hm : 3 ≤ m) (hne : m ≠ 5) :
    ∃ w, R.Valid w ∧ (R.holes w).card = 2 ∧ R.Opposite w := by
  obtain ⟨w,hw,h2⟩ := R.frame.obtain_two hm hne
  exact ⟨R.lift w,lift_valid hw,(R.lift_count w).trans h2,opposite hw hm h2⟩

end Rings
end GraphPuzzles.NineHalves
