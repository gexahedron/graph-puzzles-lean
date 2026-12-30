module

public import GraphPuzzles.NineHalves.Ends

@[expose] public section

/-! # Ordered sets of labels

Rows have zero-based indices. All uses of get and idx carry the relevant
range or membership hypotheses, so their default values are immaterial.
This also lets two rows and their pairing involutions share a label type. -/

namespace GraphPuzzles.NineHalves

structure Row (α : Type*) where
  n : ℕ
  set : Finset α
  get : ℕ → α
  idx : α → ℕ
  mem : ∀ i, i < n → get i ∈ set
  pos : ∀ i, i < n → idx (get i) = i
  lt : ∀ u ∈ set, idx u < n
  get_idx : ∀ u ∈ set, get (idx u) = u

namespace Row

variable {α : Type*} (R : Row α) {v u : α} {i j : ℕ}

theorem eq (hi : i < R.n) (hj : j < R.n) : R.get i = R.get j ↔ i = j :=
  ⟨fun h ↦ by simpa [R.pos i hi,R.pos j hj] using congrArg R.idx h,congrArg R.get⟩

theorem idx_eq (hv : v ∈ R.set) (hi : i < R.n) : R.idx v = i ↔ v = R.get i :=
  ⟨fun h ↦ by rw [← h,R.get_idx _ hv],fun h ↦ by rw [h,R.pos _ hi]⟩

theorem inj (hv : v ∈ R.set) (hu : u ∈ R.set) : R.idx v = R.idx u ↔ v = u := by
  rw [R.idx_eq hv (R.lt _ hu),R.get_idx _ hu]

theorem card : R.set.card = R.n := by
  symm
  rw [← Finset.card_range R.n]
  apply Finset.card_bij (fun i _ ↦ R.get i)
  · exact fun i hi ↦ R.mem i (Finset.mem_range.mp hi)
  · exact fun _ hi _ hj ↦ (R.eq (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).mp
  · exact fun u hu ↦ ⟨R.idx u,Finset.mem_range.mpr (R.lt _ hu),R.get_idx _ hu⟩

def side (e : Bool) : ℕ := if e then R.n-1 else 0
def tip (e : Bool) : α := R.get (R.side e)

theorem side_lt (h : 0 < R.n) (e : Bool) : R.side e < R.n := by
  unfold side; split <;> omega

theorem tip_mem (h : 0 < R.n) (e : Bool) : R.tip e ∈ R.set :=
  R.mem _ (R.side_lt h e)

theorem tip_pos (h : 0 < R.n) (e : Bool) : R.idx (R.tip e) = R.side e :=
  R.pos _ (R.side_lt h e)

theorem tips_ne (h : 2 ≤ R.n) : R.tip false ≠ R.tip true := by
  unfold tip
  rw [Ne, R.eq (R.side_lt (by omega) _) (R.side_lt (by omega) _)]
  simp [side]; omega

def reverse : Row α where
  n := R.n
  set := R.set
  get i := R.get (R.n - 1 - i)
  idx x := R.n - 1 - R.idx x
  mem i hi := R.mem _ (by omega)
  pos i hi := by rw [R.pos _ (by omega)]; omega
  lt x hx := by have := R.lt _ hx; omega
  get_idx x hx := by
    have := R.lt _ hx
    rw [show R.n - 1 - (R.n - 1 - R.idx x) = R.idx x by omega, R.get_idx _ hx]

@[simp] theorem reverse_n : R.reverse.n = R.n := rfl
@[simp] theorem reverse_set : R.reverse.set = R.set := rfl

@[simp] theorem reverse_tip (e : Bool) : R.reverse.tip e = R.tip (!e) := by
  cases e <;> simp [tip,side,reverse]

variable [DecidableEq α]

def snoc (x : α) (hx : x ∉ R.set) : Row α where
  n := R.n+1
  set := insert x R.set
  get i := if i = R.n then x else R.get i
  idx v := if v = x then R.n else R.idx v
  mem i hi := by
    split
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (R.mem _ (by omega))
  pos i hi := by
    by_cases h : i = R.n
    · simp [h]
    · have h' : i < R.n := by omega
      have hn : R.get i ≠ x := fun he ↦ hx (he ▸ R.mem _ h')
      simp [h,hn,R.pos _ h']
  lt v hv := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · have := R.lt _ hv; split <;> omega
  get_idx v hv := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · have : v ≠ x := fun he ↦ hx (he ▸ hv)
      simp [this,ne_of_lt (R.lt _ hv),R.get_idx _ hv]

@[simp] theorem snoc_n (x : α) (hx : x ∉ R.set) : (R.snoc x hx).n = R.n+1 := rfl
@[simp] theorem snoc_set (x : α) (hx : x ∉ R.set) : (R.snoc x hx).set = insert x R.set := rfl
@[simp] theorem snoc_last (x : α) (hx : x ∉ R.set) : (R.snoc x hx).get R.n = x := by
  simp [snoc]

theorem snoc_get {x : α} {hx : x ∉ R.set} (hi : i < R.n) :
    (R.snoc x hx).get i = R.get i := by simp [snoc,ne_of_lt hi]

/-- A choice of disjoint consecutive pairs, specified by their left indices. -/
structure Pairs (R : Row α) (e : ℕ → Prop) : Prop where
  bound : ∀ i, e i → i+1 < R.n
  sep : ∀ i, e i → ¬e (i+1)

def prev (e : ℕ → Prop) (i : ℕ) := 0 < i ∧ e (i-1)

namespace Pairs

variable {R : Row α} {e : ℕ → Prop} (d : R.Pairs e)

noncomputable def move (R : Row α) (e : ℕ → Prop) (v : α) : α := by
  classical
  exact if v ∈ R.set then
    if e (R.idx v) then R.get (R.idx v + 1)
    else if prev e (R.idx v) then R.get (R.idx v - 1) else v
  else v

theorem formula (hi : i < R.n) :
    move R e (R.get i) = (by
      classical
      exact if e i then R.get (i+1) else if prev e i then R.get (i-1) else R.get i : α) := by
  classical
  simp [move,R.mem _ hi,R.pos _ hi]

include d

theorem fwd (hi : e i) : move R e (R.get i) = R.get (i+1) := by
  have := d.bound _ hi
  rw [formula (by omega),ite_eq_left hi]

theorem bwd (hi : e i) : move R e (R.get (i+1)) = R.get i := by
  rw [formula (d.bound _ hi),ite_eq_right (d.sep _ hi)]
  simp [prev,hi]

theorem inv : Function.Involutive (move R e) := by
  intro v
  by_cases hv : v ∈ R.set
  · obtain ⟨j,hj,rfl⟩ : ∃ j, j < R.n ∧ R.get j = v :=
      ⟨_,R.lt v hv,R.get_idx v hv⟩
    by_cases h : e j
    · rw [d.fwd h,d.bwd h]
    by_cases h' : prev e j
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h'.1.ne'
      have hi : e j := h'.2
      rw [d.bwd hi,d.fwd hi]
    · rw [formula hj,ite_eq_right h,ite_eq_right h',formula hj,ite_eq_right h,ite_eq_right h']
  · simp [move,hv]

noncomputable def pairing : Pairing α := ⟨move R e,d.inv⟩

theorem edge (hi : e i) : d.pairing (R.get i) = R.get (i+1) := d.fwd hi

theorem edge' (hi : e i) : d.pairing (R.get (i+1)) = R.get i := d.bwd hi

theorem outside (hu : u ∉ R.set) : d.pairing u = u := by
  change move R e u = u
  simp [move,hu]

theorem stable : d.pairing.Stable R.set := by
  intro v hv
  by_contra hn
  have h := d.outside hn
  rw [Pairing.back] at h
  exact hn (h ▸ hv)

theorem free (hi : i < R.n) :
    d.pairing (R.get i) = R.get i ↔ ¬e i ∧ ¬prev e i := by
  by_cases h : e i
  · rw [d.edge h, R.eq (d.bound _ h) hi]
    simp [h]
  by_cases hp : prev e i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
    have h' : e j := hp.2
    rw [d.edge' h', R.eq (by omega) hi]
    simp [hp]
  · change move R e (R.get i) = R.get i ↔ _
    rw [formula hi,ite_eq_right h,ite_eq_right hp]
    simp [h,hp]

theorem signs {z : α → Bool} (h : d.pairing.Changes z) (hi : e i) :
    z (R.get (i+1)) = !z (R.get i) := by
  have h' := d.bound _ hi
  rw [← d.edge hi]
  apply h
  rw [d.edge hi,Ne,R.eq h' (by omega)]
  omega

end Pairs
end Row
end GraphPuzzles.NineHalves
