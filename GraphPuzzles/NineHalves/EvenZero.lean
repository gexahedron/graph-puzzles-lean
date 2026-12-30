module

public import GraphPuzzles.NineHalves.PairRows
public import GraphPuzzles.NineHalves.Weave
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # The configuration 000

Both long rows are odd and have their split position even. Pair on
either side of the split vertex, then retain also its outgoing edge.
The resulting hole is harmless because every full spoke is retained. -/

namespace GraphPuzzles.NineHalves

def splitOnly : Pattern := ends5 (fun _ _ ↦ none) (some true)

variable {α : Type*} [DecidableEq α] [Fintype α] {X Y : Shore α}

theorem Shore.even_zero (H : Shore α) (hj : H.J = false) (hp : H.p = false) :
    H.Offers 1 splitOnly := by
  let R := H.row false
  let S := H.row true
  have hn : R.n % 2 = 1 := H.parity false
  have he : S.n % 2 = 0 := H.parity true
  have h0 := H.tau_bounds
  rw [hj] at h0
  have hu : H.tau+1 < R.n := h0.2
  have hv : H.tau < R.n := by omega
  have ht : R.get H.tau = H.t := by
    have := H.get_tau; rwa [hj] at this
  have hi : H.tau % 2 = 0 := bit_false.mp hp
  let P := R.along H.tau
  let Q := S.along S.n
  let u := R.get (H.tau+1)
  have f : P H.t = H.t :=
    (Pairing.ends_singleton_iff.mp (show P.ends R.set = {H.t} by rw [← ht]; exact R.root_end hn hv hi)).2.1
  have hs : H.t ∉ S.set := by
    have := H.t_not
    rw [hj] at this
    exact this
  have g : Q H.t = H.t := (S.picked _).outside hs
  have stable (p : Pairing α) (h : p H.t = H.t) : p.Stable {H.t} := by
    intro x hx; obtain rfl := Finset.mem_singleton.mp hx; simp [h]
  have sub := Pairing.least (stable _ f) (stable _ g) (Finset.mem_singleton_self H.t)
  have hne : u ∉ P.comp Q H.t := by
    intro h
    have h' := (Finset.mem_singleton.mp (sub h)).trans ht.symm
    have := (R.eq hu hv).mp h'
    omega
  obtain ⟨z,ha,hb,hz,hz'⟩ := Pairing.signs_two P Q _ _ hne true false
  let signs (c : Bool) (v : α) := if c then !z v else z v
  let m (c : Bool) (v : α) := if c = false ∧ v = u then 0 else 1
  let b (_ _ : Bool) := true
  let s (_ : α) := false
  have h : H.Plan signs m b s := by
    constructor
    · intro c
      cases c
      · have hk := Row.extra_edge (z:=z) hn hu hi (fun _ h ↦ (R.picked _).signs ha h)
          (by rw [ht,hz]; exact hz')
        simpa [signs,m,b,u,R] using hk
      · have hk := Row.even_all (z:=z) he (H.pos true) (fun _ h ↦ (S.picked _).signs hb h)
        simpa [signs,m,b,S] using hk.neg
    · intro v _ _; simp [signs]
  have hw := h.single false u (R.mem _ hu) (by intro c v _; simp [s,m])
  have hout : H.face signs b s = splitOnly := by
    simp [face,signs,hj,hz,b,s,pin,splitOnly]
  rw [hout] at hw
  exact hw.all (by simp) (fun _ _ ↦ rfl)

theorem Clash.not_zero (h : Clash X Y) (hx : X.J = false) (hy : Y.J = false)
    (hp : X.p = false) (hr : Y.p = false) : False := by
  have he : toY splitOnly = splitOnly := by funext t; fin_cases t <;> rfl
  exact h.one (X.even_zero hx hp).has (by unfold Shore.Lift; rw [he]; exact Y.even_zero hy hr)

end GraphPuzzles.NineHalves
