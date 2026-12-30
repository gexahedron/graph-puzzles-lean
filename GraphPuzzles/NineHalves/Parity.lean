module

public import GraphPuzzles.NineHalves.Shores
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # Index parities at the five exits -/

namespace GraphPuzzles.NineHalves

def bit (i : ℕ) := decide (i % 2 = 1)

@[simp] theorem bit_zero : bit 0 = false := rfl
@[simp] theorem bit_true {i : ℕ} : bit i = true ↔ i % 2 = 1 := by simp [bit]
@[simp] theorem bit_false {i : ℕ} : bit i = false ↔ i % 2 = 0 := by
  simp [bit]

@[simp] theorem bit_add (i j : ℕ) : bit (i+j) = (bit i ^^ bit j) := by
  cases h : bit i <;> cases k : bit j <;> simp only [bit_false,bit_true] at h k <;>
    simp <;> omega

@[simp] theorem bit_one : bit 1 = true := rfl

theorem bit_sub_of_le {i j : ℕ} (h : i ≤ j) : bit (j-i) = (bit j ^^ bit i) := by
  cases hi : bit i <;> cases hj : bit j <;> simp only [bit_false,bit_true] at hi hj <;>
    simp <;> omega

namespace Shore
variable {α : Type*} (H : Shore α)

def mate (c e : Bool) := (H.row (!c)).idx ((H.row c).tip e)
def mateBit (c e : Bool) := bit (H.mate c e)
def tau := (H.row H.J).idx H.t
def p := bit H.tau

theorem tau_bounds : 0 < H.tau ∧ H.tau + 1 < (H.row H.J).n := H.inside

theorem mate_lt (c e : Bool) : H.mate c e < (H.row (!c)).n :=
  (H.row _).lt _ (H.mem _ (H.tip_full c e))

@[simp] theorem get_mate (c e : Bool) : (H.row (!c)).get (H.mate c e) = (H.row c).tip e :=
  (H.row _).get_idx _ (H.mem _ (H.tip_full c e))

@[simp] theorem get_tau : (H.row H.J).get H.tau = H.t := (H.row _).get_idx _ H.t_mem

theorem bit_length (c : Bool) : bit (H.row c).n = !c := by
  cases c <;> simp only [Bool.not_true,Bool.not_false,bit_true,bit_false] <;> exact H.parity _

theorem bit_end (c e : Bool) : bit ((H.row c).side e) = (c && e) := by
  cases e
  · cases c <;> rfl
  change bit ((H.row c).n-1) = _
  rw [bit_sub_of_le (H.pos c),H.bit_length]
  cases c <;> rfl

theorem bit_tip (c e : Bool) : bit ((H.row c).idx ((H.row c).tip e)) = (c && e) := by
  rw [Row.tip_pos _ (H.pos c),H.bit_end]

end Shore

namespace Chart
open Frame

variable {n : ℕ} [NeZero n] (D : Chart n)

theorem index_bit (c : Bool) : bit (D.len c) = !c := D.A.bit_length c

theorem back_bit {c : Bool} {v : Fin n} (hv : (!c,v) ∈ D.Xᶜ) :
    bit ((D.B.row c).idx v) = bit (D.idx (!c) v) := by
  change bit ((D.rear c).idx v) = _
  rw [D.rear_idx hv]
  cases c
  · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte] at hv ⊢
    rw [bit_sub_of_le ((D.mem' _ _).mp hv),D.index_bit]
    simp
  · change bit (n-1-D.idx false v) = bit (D.idx false v)
    have h := D.idx_lt false v
    rw [bit_sub_of_le (by omega),bit_sub_of_le (NeZero.pos n),bit_one,
      bit_true.mpr D.odd_n]; simp

theorem bit_t : D.B.p = bit (D.idx (!D.J) D.t) := D.back_bit D.path'.2

theorem normalized (h : D.A.J = true) : D.B.p = false := by
  change D.J = true at h
  rw [D.bit_t,h,Bool.not_true,bit_false]; exact D.chosen h

/-- The extra bit in the formula occurs exactly when the other indices wrap. -/
theorem step (c : Bool) (u v : Fin n) (hv : D.F.succ c u = v)
    (hu : u ∈ D.A.full ∨ v ∈ D.A.full) :
    bit (D.idx (!c) v) =
      (bit (D.idx (!c) u) ^^ (!c) ^^ decide (D.idx (!c) v < D.idx (!c) u)) := by
  have he : ¬u = v := by
    have := S2Dist.succ_ne D.F c (show 2 ≤ n by have := D.region.counter.seven; omega) u
    rw [hv] at this
    exact this.symm
  have hn := D.odd_n
  have h1 := D.idx_lt (!c) u
  have h2 := D.idx_lt (!c) v
  have h3 := S2Dist.dist_lt D.F (!c) u v
  have h4 := S2Dist.dist_pos D.F (!c) he
  have h5 : D.idx (!c) u + D.F.dist (!c) u v = D.idx (!c) v ∨
      D.idx (!c) u + D.F.dist (!c) u v = D.idx (!c) v + n :=
    S2Dist.dist_add_cases _ _ _ _ _
  have hs : Odd (D.F.dist (!c) u v) ↔ c = false := by
    subst v
    exact D.steps (c,u) hu
  have hd : bit (D.F.dist (!c) u v) = !c := by
    rw [Nat.odd_iff] at hs
    cases c <;> simp at hs ⊢ <;> omega
  by_cases h : D.idx (!c) v < D.idx (!c) u
  · have e : D.idx (!c) u + D.F.dist (!c) u v = D.idx (!c) v + n := by omega
    have h' := congrArg bit e
    rw [bit_add,bit_add,hd,bit_true.mpr hn] at h'
    simp [h] at h' ⊢
    rw [h']
  · have e : D.idx (!c) u + D.F.dist (!c) u v = D.idx (!c) v := by omega
    have h' := congrArg bit e
    rw [bit_add,hd] at h'
    simpa [h] using h'.symm

theorem tip_index (c e : Bool) : D.idx c ((D.A.row c).tip e) = (D.A.row c).side e :=
  (D.A.row c).tip_pos (D.A.pos c) e

theorem mate_inside (c e : Bool) : 0 < D.A.mate c e ∧ D.A.mate c e + 1 < (D.A.row (!c)).n := by
  have hi := D.A.mate_lt c e
  have hn (f : Bool) : D.A.mate c e ≠ (D.A.row (!c)).side f := by
    intro he
    have hg := D.A.get_mate c e
    rw [he] at hg
    have h : rim (!c) f = rim c e := D.tips_unique (by simp only [Shore.site_rim]; exact hg)
    simp [rim_eq] at h
  have h0 := hn false
  have h1 := hn true
  simp [Row.side] at h0 h1
  omega

theorem split_far : 1 < D.A.tau ∧ D.A.tau + 2 < (D.A.row D.J).n := by
  have hh (e) : ¬ D.F.Link (D.J,(D.A.row D.J).tip e) (D.J,D.t) := by
    intro hl
    have hn : D.A.site (rim D.J e) ≠ D.A.site 4 := fun h ↦ rim_ne _ _ (D.A.site_inj h)
    apply D.region.independent (D.terminal _) (D.terminal _) hn
    rw [Shore.site_rim]; exact hl
  have h0 : D.A.tau ≠ 1 := by
    intro h
    apply hh false
    have ht : D.get D.J 1 = D.t := by
      rw [← h]; exact D.A.get_tau
    have he := D.F.rim_link D.J (D.get D.J 0)
    rw [D.succ,zero_add,ht] at he
    exact he
  have h1 : D.A.tau+1 ≠ (D.A.row D.J).n-1 := by
    intro h
    apply hh true
    have he := D.F.rim_link D.J (D.get D.J D.A.tau)
    rw [D.succ,h,show D.get D.J D.A.tau = D.t from D.A.get_tau] at he
    exact he.symm
  have hb : 0 < D.A.tau ∧ D.A.tau+1 < (D.A.row D.J).n := D.A.tau_bounds
  omega

end Chart
end GraphPuzzles.NineHalves
