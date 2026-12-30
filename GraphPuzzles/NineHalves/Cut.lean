module

public import GraphPuzzles.NineHalves.Straight

@[expose] public section

/-! # A rim edge selected by taking one step from an interior vertex -/

namespace GraphPuzzles.NineHalves

structure Cut {α : Type*} (H : Shore α) where
  c : Bool
  v : α
  d : Bool
  mem : v ∈ (H.row c).set
  inside : 0 < (H.row c).idx v ∧ (H.row c).idx v + 1 < (H.row c).n

namespace Cut

variable {α : Type*} {H : Shore α} (M : Cut H)

def atIndex := (H.row M.c).idx M.v
def edge := if M.d then M.atIndex+1 else M.atIndex
def dest := if M.d then M.atIndex+1 else M.atIndex-1
def u := (H.row M.c).get M.dest

theorem bounds : 0 < M.atIndex ∧ M.atIndex+1 < (H.row M.c).n := M.inside

theorem edge_bounds : 0 < M.edge ∧ M.edge < (H.row M.c).n := by
  have := M.bounds; unfold edge; split <;> omega

theorem dest_bound : M.dest < (H.row M.c).n := by
  have := M.bounds; unfold dest; split <;> omega

theorem u_mem : M.u ∈ (H.row M.c).set := (H.row _).mem _ M.dest_bound

theorem u_pos : (H.row M.c).idx M.u = M.dest := (H.row _).pos _ M.dest_bound

theorem ne : M.u ≠ M.v := by
  rw [Ne,← (H.row _).inj M.u_mem M.mem,M.u_pos]
  change M.dest ≠ M.atIndex
  have := M.bounds; unfold dest; split <;> omega

theorem steps : ((H.row M.c).get (M.edge-1) = M.v ∧ (H.row M.c).get M.edge = M.u) ∨
    ((H.row M.c).get (M.edge-1) = M.u ∧ (H.row M.c).get M.edge = M.v) := by
  cases h : M.d
  · right; simp [edge,u,dest,h,atIndex,(H.row M.c).get_idx M.v M.mem]
  · left; simp [edge,u,dest,h,atIndex,(H.row M.c).get_idx M.v M.mem]

def after (c : Bool) (v : α) := decide (c = M.c ∧ M.edge ≤ (H.row c).idx v)
def flip (z : Bool → α → Bool) (c : Bool) (v : α) := z c v ^^ M.after c v

theorem before {c : Bool} (h : c ≠ M.c) (v : α) : M.after c v = false := by simp [after,h]

theorem after_tip (c e : Bool) : M.after c ((H.row c).tip e) = (decide (c = M.c) && e) := by
  by_cases h : c = M.c
  · rw [h,after,(H.row _).tip_pos (H.pos _)]
    have := M.edge_bounds; cases e <;> simp [Row.side] <;> omega
  · simp [M.before h,h]

theorem after_start : M.after M.c M.v = !M.d := by
  simp only [after,true_and]
  change decide (M.edge ≤ M.atIndex) = _
  cases h : M.d <;> simp [edge,h]

theorem after_other {v : α} (hv : v ∈ (H.row M.c).set) (hn : v ≠ M.v) :
    M.after M.c v = decide (M.atIndex < (H.row M.c).idx v) := by
  have h : (H.row M.c).idx v ≠ M.atIndex := mt ((H.row _).inj hv M.mem).mp hn
  simp only [after,true_and,decide_eq_decide]
  unfold edge; split <;> omega

theorem flip_equal (k : Bool → Bool) :
    M.flip (H.wave k) M.c M.u = M.flip (H.wave k) M.c M.v := by
  rw [flip,flip,M.after_start,M.after_other M.u_mem M.ne,M.u_pos]
  simp only [Shore.wave,Row.wave,M.u_pos]
  change ((k M.c ^^ bit M.dest) ^^ decide (M.atIndex < M.dest)) =
    ((k M.c ^^ bit M.atIndex) ^^ (!M.d))
  have := M.bounds
  cases h : M.d
  · have hb : bit (M.atIndex-1) = (bit M.atIndex ^^ true) := bit_sub_of_le this.1
    simp [dest,h,hb,show ¬ M.atIndex < M.atIndex - 1 by omega]
  · simp [dest,h]

def hit (c : Bool) (i : ℕ) := decide (c = M.c ∧ i = M.edge)
def add (f : Bool → ℕ → Bool) (c : Bool) (i : ℕ) := f c i || M.hit c i

variable [DecidableEq α]

def inc (m : Bool → α → ℕ) (c : Bool) (v : α) := m c v +
  (if (c,v) = (M.c,M.v) then 1 else 0) + (if (c,v) = (M.c,M.u) then 1 else 0)

theorem weight (c : Bool) (i : ℕ) (hi : i < (H.row c).n) :
    (M.hit c i).toNat + (M.hit c (i+1)).toNat =
    (if (c,(H.row c).get i) = (M.c,M.v) then 1 else 0) +
    (if (c,(H.row c).get i) = (M.c,M.u) then 1 else 0) := by
  by_cases hc : c = M.c
  · subst c
    have := M.edge_bounds
    have h1 := (H.row _).eq hi this.2
    have h2 := (H.row _).eq hi (show M.edge-1 < (H.row M.c).n by omega)
    have cv (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
      by_cases hp : p <;> simp [hp]
    rcases M.steps with ⟨hl,hr⟩|⟨hl,hr⟩ <;>
      rw [hr] at h1 <;> rw [hl] at h2 <;>
      simp only [hit,Prod.mk.injEq,true_and,h1,h2,cv] <;>
      split_ifs <;> omega
  · simp [hit,hc]

end Cut
end GraphPuzzles.NineHalves
