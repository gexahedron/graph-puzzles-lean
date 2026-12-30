module

public import GraphPuzzles.NineHalves.Shore
public import GraphPuzzles.NineHalves.Patch

@[expose] public section

/-! # The five free darts of a shore -/

namespace GraphPuzzles.NineHalves.Shore

variable {α : Type*} (H : Shore α)

abbrev Node := {v : Bool × α // v.2 ∈ (H.row v.1).set}
abbrev Dart := H.Node × Slot

variable [DecidableEq α]

def node (c : Bool) (u : α) : H.Node :=
  if h : u ∈ (H.row c).set then ⟨(c,u),h⟩ else ⟨(H.J,H.t),H.t_mem⟩

theorem node_val {c : Bool} {v : α} (h : v ∈ (H.row c).set) :
    (H.node c v).val = (c,v) := by simp [node,h]

theorem node_id (v : H.Node) : H.node v.val.1 v.val.2 = v :=
  Subtype.ext (H.node_val v.property)

def spot (c : Bool) (i : ℕ) := H.node c ((H.row c).get i)

theorem spot_val {c : Bool} {i : ℕ} (h : i < (H.row c).n) :
    (H.spot c i).val = (c,(H.row c).get i) := H.node_val ((H.row c).mem _ h)

def free (t : Stub) : H.Dart := (H.node (H.site t).1 (H.site t).2,slot t)

@[simp] theorem free_val (t : Stub) : (H.free t).1.val = H.site t := H.node_val (H.site_mem t)

@[simp] theorem free_slot (t : Stub) : (H.free t).2 = slot t := rfl

theorem free_inj : Function.Injective H.free := by
  intro i j h
  apply H.site_inj
  rw [← H.free_val i,← H.free_val j,h]

def follow (d : H.Dart) : H.Dart :=
  let c := d.1.val.1
  let v := d.1.val.2
  let i := (H.row c).idx v
  match d.2 with
  | .l => if i = 0 then d else (H.spot c (i-1),.r)
  | .r => if i+1 = (H.row c).n then d else (H.spot c (i+1),.l)
  | .s => if v ∈ H.full then (H.node (!c) v,.s) else d

theorem follow_free (t : Stub) : H.follow (H.free t) = H.free t := by
  induction t using by_stub with
  | h c e =>
    cases e <;> simp [follow,(H.row c).tip_pos (H.pos c),Row.side]
    have := H.pos c
    simp [Nat.sub_add_cancel (show 1 ≤ (H.row c).n by omega)]
  | hs => simp [follow,H.split]

theorem follow_r {c : Bool} {i : ℕ} (h : i+1 < (H.row c).n) :
    H.follow (H.spot c i,.r) = (H.spot c (i+1),.l) := by
  have hi : i < (H.row c).n := by omega
  simp [follow,H.spot_val hi,(H.row c).pos _ hi,ne_of_lt h]

theorem follow_l {c : Bool} {i : ℕ} (h : i+1 < (H.row c).n) :
    H.follow (H.spot c (i+1),.l) = (H.spot c i,.r) := by
  simp [follow,H.spot_val h,(H.row c).pos _ h]

theorem follow_s (c : Bool) {v : α} (h : v ∈ H.full) :
    H.follow (H.node c v,.s) = (H.node (!c) v,.s) := by
  simp [follow,H.node_val (H.mem c h),h]

theorem spoke_different (c : Bool) {v : α} (h : v ∈ H.full) :
    (H.node (!c) v,Slot.s) ≠ (H.node c v,Slot.s) := by
  intro he
  have h' := congrArg (fun x : H.Dart ↦ x.1.val) he
  simp [H.node_val (H.mem c h),H.node_val (H.mem (!c) h)] at h'

theorem cases_dart {C : H.Dart → Prop}
    (free : ∀ i, C (H.free i))
    (right : ∀ c i, i+1 < (H.row c).n → C (H.spot c i,.r))
    (left : ∀ c i, i+1 < (H.row c).n → C (H.spot c (i+1),.l))
    (spoke : ∀ c u, u ∈ H.full → C (H.node c u,.s)) (d : H.Dart) : C d := by
  obtain ⟨v,t⟩ := d
  rw [← H.node_id v]
  obtain ⟨⟨c,u⟩,hu⟩ := v
  change u ∈ (H.row c).set at hu
  change C (H.node c u,t)
  have hi := (H.row c).lt u hu
  have he := (H.row c).get_idx u hu
  cases t with
  | l =>
    rw [← he]
    cases h : (H.row c).idx u with
    | zero => simpa [Shore.free,Row.tip,Row.side] using free (rim c false)
    | succ i => exact left c i (by omega)
  | r =>
    by_cases h : (H.row c).idx u + 1 = (H.row c).n
    · have h' : (H.row c).tip true = u := by
        change (H.row c).get ((H.row c).n-1) = u
        rw [← h,Nat.add_sub_cancel,he]
      simpa [Shore.free,h'] using free (rim c true)
    · rw [← he]; exact right c _ (by omega)
  | s =>
    rcases (H.labels _ _).mp hu with hu|⟨rfl,rfl⟩
    · exact spoke c u hu
    · exact free 4

theorem follow_inv : Function.Involutive H.follow := by
  intro d
  induction d using H.cases_dart with
  | free i => rw [follow_free,follow_free]
  | right c i hi => rw [H.follow_r hi,H.follow_l hi]
  | left c i hi => rw [H.follow_l hi,H.follow_r hi]
  | spoke c u hu => rw [H.follow_s _ hu,H.follow_s _ hu,Bool.not_not]

theorem follow_fixed (d : H.Dart) : H.follow d = d ↔ ∃ t, H.free t = d := by
  refine ⟨?_,by rintro ⟨i,rfl⟩; exact H.follow_free i⟩
  induction d using H.cases_dart with
  | free i => exact fun _ ↦ ⟨i,rfl⟩
  | right c i hi => simp [H.follow_r hi]
  | left c i hi => simp [H.follow_l hi]
  | spoke c u hu => rw [H.follow_s _ hu]; exact fun e ↦ (H.spoke_different c hu e).elim

def patch : Patch H.Node where
  edge := ⟨H.follow,H.follow_inv⟩
  stub := H.free
  inj := H.free_inj
  boundary := H.follow_fixed

end GraphPuzzles.NineHalves.Shore
