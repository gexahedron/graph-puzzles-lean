module

public import GraphPuzzles.NineHalves.Parity

@[expose] public section

/-! # The four boundary steps, and the parities after a one-step move -/

namespace GraphPuzzles.NineHalves.Chart
open Frame

variable {n : ℕ} [NeZero n] (D : Chart n)

def opposite (c e : Bool) := (D.B.row (!c)).tip (c ^^ e)

theorem opposite_left (c : Bool) : D.opposite c false = D.get c (n-1) := by
  cases c
  · exact D.B_rev_left
  · exact D.B_right

theorem opposite_right (c : Bool) : D.opposite c true = D.get c (D.len c) := by
  cases c
  · exact D.B_rev_right
  · exact D.B_left

theorem through_exit (c e : Bool) :
    D.B.mateBit (!c) (c ^^ e) = (D.A.mateBit c e ^^ (c ^^ e)) := by
  have ha := D.A.tip_full c e
  have hb : D.opposite c e ∈ D.B.full := D.B.tip_full _ _
  have hx := (D.mem (!c) _).mp (D.mem_A.mp (D.A.mem (!c) ha))
  have hy : (!c,D.opposite c e) ∈ D.Xᶜ := D.mem_B.mp (D.B.mem c hb)
  have hz := (D.mem' _ _).mp hy
  have hidx : D.B.mateBit (!c) (c ^^ e) = bit (D.idx (!c) (D.opposite c e)) := by
    unfold Shore.mateBit Shore.mate
    rw [Bool.not_not]
    exact D.back_bit hy
  rw [hidx]
  change _ = (bit (D.idx (!c) ((D.A.row c).tip e)) ^^ (c ^^ e))
  cases e
  · have hs : D.F.succ c (D.opposite c false) = (D.A.row c).tip false := by
      rw [D.opposite_left,D.A_left,D.wrap]
    have h := D.step _ _ _ hs (.inr ha)
    have hlt : D.idx (!c) ((D.A.row c).tip false) < D.idx (!c) (D.opposite c false) :=
      lt_of_lt_of_le hx hz
    rw [h,decide_eq_true hlt]
    cases c <;> simp
  · have hs : D.F.succ c ((D.A.row c).tip true) = D.opposite c true := by
      rw [D.opposite_right,D.A_right,D.succ_end]
    have h := D.step _ _ _ hs (.inl ha)
    have hlt : ¬ D.idx (!c) (D.opposite c true) < D.idx (!c) ((D.A.row c).tip true) :=
      not_lt.mpr (le_trans hx.le hz)
    rw [h,decide_eq_false hlt]
    cases c <;> simp

theorem reverse_bits :
    D.B.mateBit false false = D.A.mateBit true true ∧
    D.B.mateBit false true = !D.A.mateBit true false ∧
    D.B.mateBit true false = D.A.mateBit false false ∧
    D.B.mateBit true true = !D.A.mateBit false true := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using D.through_exit true true
  · simpa using D.through_exit true false
  · simpa using D.through_exit false false
  · simpa using D.through_exit false true

/-- Move a full or split point v on row c to a full neighbour u. On the other
rim v is either an end or outside, so we know the wrap bit from its order
relative to u. -/
theorem move_bit (c d : Bool) (v u : Fin n) (hu : u ∈ D.A.full)
    (hstep : if d then D.F.succ c v = u else D.F.succ c u = v) :
    bit (D.idx (!c) u) = (bit (D.idx (!c) v) ^^ (!c) ^^
      if d then decide (D.idx (!c) u < D.idx (!c) v) else decide (D.idx (!c) v < D.idx (!c) u)) := by
  cases d
  · have h := D.step c u v hstep (.inl hu)
    rw [h]
    exact (by decide : ∀ a b c : Bool, a = ((a ^^ b ^^ c) ^^ b ^^ c))
      (bit (D.idx (!c) u)) (!c) (decide (D.idx (!c) v < D.idx (!c) u))
  · exact D.step c v u hstep (.inr hu)

theorem move_mate (g e d : Bool) (u : Fin n) (hu : u ∈ D.A.full)
    (hs : if d then D.F.succ (!g) ((D.A.row g).tip e) = u
      else D.F.succ (!g) u = (D.A.row g).tip e) :
    bit (D.idx g u) = ((g && e) ^^ g ^^ decide (d = e)) := by
  let v := (D.A.row g).tip e
  have h := D.move_bit (!g) d v u hu hs
  rw [Bool.not_not] at h
  have hn : v ≠ u := by
    have h2 : 2 ≤ n := by have := D.region.counter.seven; omega
    intro he
    cases d
    · exact S2Dist.succ_ne D.F (!g) h2 u ((show D.F.succ (!g) u = v from hs).trans he)
    · exact S2Dist.succ_ne D.F (!g) h2 v ((show D.F.succ (!g) v = u from hs).trans he.symm)
  have hne : D.idx g v ≠ D.idx g u := fun h' ↦ hn (S2Dist.dist_injective D.F g (D.start g) h')
  have ha : bit (D.idx g v) = (g && e) := D.A.bit_tip g e
  have hb : D.idx g v = if e then D.len g - 1 else 0 := D.tip_index g e
  have hi := (D.mem g u).mp (D.mem_A.mp (D.A.mem g hu))
  rw [h,ha]
  cases d <;> cases e <;> simp only [Bool.false_eq_true,↓reduceIte] at hb ⊢ <;>
    congr 1 <;> simp <;> omega

theorem move_split (d : Bool) (u : Fin n) (hu : u ∈ D.A.full)
    (hs : if d then D.F.succ D.J D.t = u else D.F.succ D.J u = D.t) :
    bit (D.idx (!D.J) u) = (D.B.p ^^ (!D.J) ^^ d) := by
  have h := D.move_bit D.J d D.t u hu hs
  have hi := (D.mem (!D.J) u).mp (D.mem_A.mp (D.A.mem (!D.J) hu))
  have he := D.back_interior.1
  rw [h,D.bit_t]
  cases d <;> simp [show D.idx (!D.J) u < D.idx (!D.J) D.t by omega,
    show ¬ D.idx (!D.J) D.t < D.idx (!D.J) u by omega]

end GraphPuzzles.NineHalves.Chart
