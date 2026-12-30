module

public import GraphPuzzles.NineHalves.Chart
public import GraphPuzzles.NineHalves.Shore

@[expose] public section

/-! # The two complementary intervals on a directed rim -/

namespace GraphPuzzles.NineHalves.Chart
open Frame

variable {n : ℕ} [NeZero n] (D : Chart n)

def len (c : Bool) := (onRim c D.X).card
def get (c : Bool) := D.F.fwd c (D.start c)
def idx (c : Bool) := D.F.dist c (D.start c)

theorem pos (c : Bool) : 0 < D.len c := (D.bounds c).1
theorem lt (c : Bool) : D.len c < n := (D.bounds c).2
theorem idx_lt (c : Bool) (v : Fin n) : D.idx c v < n := S2Dist.dist_lt _ _ _ _
theorem idx_get (c : Bool) {i : ℕ} (hi : i < n) :
    D.idx c (D.get c i) = i := S2Dist.dist_fwd _ _ _ hi
@[simp] theorem get_idx (c : Bool) (v : Fin n) :
    D.get c (D.idx c v) = v := S2Dist.fwd_dist _ _ _ _

theorem mem (c : Bool) (v : Fin n) : (c,v) ∈ D.X ↔ D.idx c v < D.len c := D.interval c v

theorem mem' (c : Bool) (v : Fin n) : (c,v) ∈ D.Xᶜ ↔ D.len c ≤ D.idx c v := by
  rw [Finset.mem_compl,D.mem,not_lt]

theorem succ (c : Bool) (i : ℕ) : D.F.succ c (D.get c i) = D.get c (i+1) :=
  S2Dist.succ_fwd _ _ _ _

theorem wrap (c : Bool) : D.F.succ c (D.get c (n-1)) = D.get c 0 := by
  rw [D.succ,Nat.sub_add_cancel (NeZero.pos n)]
  unfold get; rw [S2Dist.fwd_self,S2Dist.fwd_zero]

theorem at_start (c : Bool) : (c,D.get c 0) ∈ D.X := by
  rw [D.mem,D.idx_get _ (NeZero.pos n)]
  exact D.pos _

theorem before (c : Bool) : (c,D.get c (n-1)) ∈ D.Xᶜ := by
  rw [D.mem',D.idx_get _ (by have := D.lt c; omega)]
  have := D.lt c; omega

theorem at_end (c : Bool) : (c,D.get c (D.len c - 1)) ∈ D.X := by
  rw [D.mem,D.idx_get _ (by have := D.lt c; omega)]
  have := D.pos c; omega

theorem after (c : Bool) : (c,D.get c (D.len c)) ∈ D.Xᶜ := by
  rw [D.mem',D.idx_get _ (D.lt c)]

theorem succ_end (c : Bool) :
    D.F.succ c (D.get c (D.len c-1)) = D.get c (D.len c) := by
  rw [D.succ,Nat.sub_add_cancel (D.pos c)]

def front (c : Bool) : Row (Fin n) where
  n := D.len c
  set := onRim c D.X
  get := D.get c
  idx := D.idx c
  mem i hi := by rw [S2Cut.mem_onRim,D.mem,D.idx_get c (hi.trans (D.lt c))]; exact hi
  pos i hi := D.idx_get c (hi.trans (D.lt c))
  lt v hv := (D.mem c v).mp (S2Cut.mem_onRim.mp hv)
  get_idx v _ := D.get_idx c v

def back (c : Bool) : Row (Fin n) where
  n := n-D.len c
  set := onRim c D.Xᶜ
  get i := D.get c (D.len c+i)
  idx v := D.idx c v-D.len c
  mem i hi := by rw [S2Cut.mem_onRim,D.mem',D.idx_get c (by omega)]; omega
  pos i hi := by rw [D.idx_get c (by omega)]; omega
  lt v _ := by have := D.idx_lt c v; have := D.lt c; omega
  get_idx v hv := by
    have := (D.mem' c v).mp (S2Cut.mem_onRim.mp hv)
    rw [Nat.add_sub_of_le this,D.get_idx]

def rear : Bool → Row (Fin n)
  | false => D.back true
  | true => (D.back false).reverse

theorem rear_set (c : Bool) : (D.rear c).set = onRim (!c) D.Xᶜ := by cases c <;> rfl
theorem rear_n (c : Bool) : (D.rear c).n = n-D.len (!c) := by cases c <;> rfl

theorem rear_get {c : Bool} {i : ℕ} (hi : i < (D.rear c).n) :
    (D.rear c).get i = D.get (!c) (if c then n-1-i else D.len (!c)+i) := by
  cases c
  · rfl
  · rw [D.rear_n] at hi
    change D.get false (D.len false+(n-D.len false-1-i)) = D.get false (n-1-i)
    congr 1
    simp only [Bool.not_true] at hi
    omega

theorem rear_idx {c : Bool} {u : Fin n} (hu : (!c,u) ∈ D.Xᶜ) :
    (D.rear c).idx u = if c then n-1-D.idx (!c) u else D.idx (!c) u-D.len (!c) := by
  cases c
  · rfl
  · change (false,u) ∈ D.Xᶜ at hu
    change n-D.len false-1-(D.idx false u-D.len false) = n-1-D.idx false u
    rw [D.mem'] at hu
    omega

theorem in_rows {c : Bool} {v : Fin n} (hv : (c,v) ∈ D.X)
    (hs : (c,D.F.succ c v) ∈ D.X) (hp : (c,D.F.pred c v) ∈ D.X) :
    0 < D.idx c v ∧ D.idx c v + 1 < D.len c := by
  have hi := (D.mem c v).mp hv
  constructor
  · by_contra! h
    have he : D.get c 0 = v := by rw [← show D.idx c v = 0 by omega,D.get_idx]
    have hn := D.before c
    have hh : D.get c (n-1) = D.F.pred c v :=
      (S2Dist.succ_eq_iff _ _).mp ((D.wrap c).trans he)
    rw [hh] at hn
    exact (Finset.mem_compl.mp hn) hp
  · by_contra! h
    have he : D.get c (D.len c - 1) = v := by
      rw [← show D.idx c v = D.len c - 1 by omega,D.get_idx]
    have hn := D.after c
    rw [← D.succ_end,he] at hn
    exact (Finset.mem_compl.mp hn) hs

theorem in_back {c : Bool} {v : Fin n} (hv : (c,v) ∈ D.Xᶜ)
    (hs : (c,D.F.succ c v) ∈ D.Xᶜ) (hp : (c,D.F.pred c v) ∈ D.Xᶜ) :
    D.len c < D.idx c v ∧ D.idx c v + 1 < n := by
  have hi := (D.mem' c v).mp hv
  constructor
  · by_contra! h
    have he : D.get c (D.len c) = v := by rw [← le_antisymm h hi,D.get_idx]
    have hh : D.get c (D.len c-1) = D.F.pred c v :=
      (S2Dist.succ_eq_iff _ _).mp ((D.succ_end c).trans he)
    exact (Finset.mem_compl.mp hp) (hh ▸ D.at_end c)
  · by_contra! h
    have hi' := D.idx_lt c v
    have he : D.get c (n-1) = v := by rw [← show D.idx c v = n-1 by omega,D.get_idx]
    have hn := D.at_start c
    rw [← D.wrap,he] at hn
    exact (Finset.mem_compl.mp hs) hn

end GraphPuzzles.NineHalves.Chart
