module

public import GraphPuzzles.NineHalves.RootSigns
public import GraphPuzzles.NineHalves.PairRows
public import GraphPuzzles.NineHalves.Weave
public import GraphPuzzles.NineHalves.Words

@[expose] public section

/-! # Sliding on the long even row

The direction is chosen so that the retained stub j is last. The
dummy label is any unused ambient label. The short-row pairing omits
the label of i. It is allowed to be at the first position of L. -/

namespace GraphPuzzles.NineHalves

structure Sweep {α : Type*} (H : Shore α) where
  long : H.J = true
  f : Bool
  e : Bool
  star : α
  fresh : star ∉ (H.row true).set

namespace Sweep

variable {α : Type*} {H : Shore α} (D : Sweep H)

def i := rim false D.f
def h := rim false (!D.f)
def j := rim true D.e
def c := rim true (!D.e)
def I := (H.row false).tip D.f
def L := if D.e then H.row true else (H.row true).reverse

theorem L_set : D.L.set = (H.row true).set := by simp [L]; split <;> rfl
theorem L_n : D.L.n = (H.row true).n := by simp [L]; split <;> rfl
theorem L_first : D.L.tip false = (H.row true).tip (!D.e) := by
  cases he : D.e <;> simp [L,he]
theorem L_last : D.L.tip true = (H.row true).tip D.e := by
  cases he : D.e <;> simp [L,he]

theorem L_pos : 0 < D.L.n := by rw [D.L_n]; exact H.pos _
theorem L_fresh : D.star ∉ D.L.set := by rw [D.L_set]; exact D.fresh

include D in
theorem short_set : (H.row false).set = H.full := by
  have hh := H.short
  rwa [D.long] at hh

theorem t_ne : H.t ≠ D.star := by
  have ht := H.t_mem
  rw [D.long] at ht
  exact fun h ↦ D.fresh (h ▸ ht)

theorem I_star : D.I ≠ D.star := fun h ↦ D.fresh (h ▸ H.mem true (H.tip_full false D.f))
theorem I_ne : D.I ≠ H.t := H.tip_ne _ _

theorem reroute {z : α → Bool} {m : α → ℕ} {b : Bool → Bool} (k : D.L.Thread z m b) :
    (H.row true).Thread z m (fun g ↦ if g = D.e then b true else b false) := by
  cases he : D.e
  · simp only [L,he,Bool.false_eq_true,↓reduceIte] at k
    exact k.reverse.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by intro e; cases e <;> rfl)
  · simp only [L,he,↓reduceIte] at k
    exact k.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by intro e; cases e <;> rfl)

variable [DecidableEq α]

def W := D.L.snoc D.star D.L_fresh
noncomputable abbrev fixed := (H.row false).along ((H.row false).side D.f)

theorem W_n : D.W.n = D.L.n+1 := rfl
theorem W_set : D.W.set = insert D.star (insert H.t H.full) := by
  have hh := H.long
  rw [D.long] at hh
  rw [W,Row.snoc_set,D.L_set,hh]

theorem W_odd : D.W.n % 2 = 1 := by
  have h : (H.row true).n % 2 = 0 := H.parity true
  rw [D.W_n,D.L_n]
  omega

theorem W_first : D.W.get 0 = (H.row true).tip (!D.e) :=
  (D.L.snoc_get D.L_pos).trans D.L_first

theorem W_last : D.W.get (D.W.n-1) = D.star := by simp [W]

theorem fixed_I : D.fixed.ends H.full = {D.I} := by
  have he := Row.odd_ends (R:=H.row false) (H.parity false) D.f
  rwa [D.short_set] at he

theorem fixed_other {u : α} (hu : u ∉ H.full) : D.fixed u = u :=
  ((H.row false).picked _).outside (by rwa [D.short_set])

omit [DecidableEq α] in
theorem star_outer : D.star ∉ H.full := fun h ↦ D.fresh (H.mem true h)

theorem ends : D.fixed.ends D.W.set = {D.I,H.t,D.star} := by
  ext u
  rw [Pairing.mem_ends,D.W_set,Finset.mem_insert,Finset.mem_insert,Finset.mem_insert,
    Finset.mem_insert,Finset.mem_singleton]
  have hi : u ∈ H.full ∧ D.fixed u = u ↔ u = D.I := by
    rw [← Pairing.mem_ends,D.fixed_I,Finset.mem_singleton]
  have ht := D.fixed_other H.split
  have hs := D.fixed_other D.star_outer
  grind

theorem walk : Walk D.W D.fixed := by
  refine ⟨D.W_odd,?_,?_⟩
  · intro v hv
    by_cases h : v ∈ H.full
    · have h' := ((H.row false).picked ((H.row false).side D.f)).stable
        v (by rwa [D.short_set])
      rw [D.short_set] at h'
      rw [D.W_set]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h')
    · rwa [D.fixed_other h]
  · rw [D.ends,Finset.card_insert_of_notMem (by simp [D.I_ne,D.I_star]),Finset.card_pair D.t_ne]

def signs (z : α → Bool) (c : Bool) (u : α) : Bool := if c then z u else !z u

theorem short_thread {z : α → Bool} (hz : D.fixed.Changes z) :
    (H.row false).Thread (signs z false) (fun _ ↦ 1) (fun g ↦ decide (g ≠ D.f)) :=
  (Row.odd_end (z:=z) (H.parity false) D.f
    (fun _ hi ↦ ((H.row false).picked _).signs hz hi)).neg

variable [Fintype α]

theorem last : D.walk.Visit D.star := by
  have hn := D.W_odd
  have ht : D.fixed (D.W.get (D.W.n-1)) = D.W.get (D.W.n-1) := by
    rw [D.W_last]; exact D.fixed_other D.star_outer
  exact ⟨D.W.n-1,by omega,by omega,(D.walk.at_end (by omega) (by omega) ht).trans D.W_last⟩

end Sweep
end GraphPuzzles.NineHalves
