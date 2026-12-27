module

public import GraphPuzzles.RemovableCircuits.LiftSuccess
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# The local operation: the two contract theorems

* `Lift.reductionStatement`: an inner digon reduction of a valid pair is valid, has one site
  fewer, and its successes lift.
* `Lift.reductionExistsStatement`: every inner digon can be reduced.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Lift

open MarkedPair

/-- A reduction of a valid pair satisfies `Setup`. -/
theorem setup_of_reduction {S S' : Type} [DecidableEq S] {M : MarkedPair S} {M' : MarkedPair S'}
    (hM : M.IsValid) (r : Reduction M M') :
    Setup M M' r.f r.i r.j r.a (M.p (r.i, r.a)).2 r.c (M.q (r.i, r.c)).2 where
  F := ⟨r.hij, r.f_surj, r.f_ij, r.f_inj⟩
  P := by
    have e : M.p (r.i, r.a) = (r.j, (M.p (r.i, r.a)).2) := Prod.ext r.hp rfl
    exact ⟨hM.p_invol, hM.p_ne, e, fun x hx ↦ r.map_p x hx.1 (by rw [e]; exact hx.2)⟩
  Q := by
    have e : M.q (r.i, r.c) = (r.j, (M.q (r.i, r.c)).2) := Prod.ext r.hq rfl
    exact ⟨hM.q_invol, hM.q_ne, e, fun x hx ↦ r.map_q x hx.1 (by rw [e]; exact hx.2)⟩
  inner := r.inner.imp id (congrArg Prod.snd)
  root := r.root

theorem reductionStatement : ReductionStatement := by
  intro S S' _ _ _ _ M M' hM ⟨r⟩
  have H := setup_of_reduction hM r
  exact ⟨⟨H.P.invol' H.F, H.Q.invol' H.F, H.P.ne' H.F, H.Q.ne' H.F, H.P.ham' H.F hM.hamP,
    H.Q.ham' H.F hM.hamQ⟩, H.F.card, H.success⟩

/-- For a map `f` as in a reduction, a link map descends. -/
theorem exists_link {S S' : Type} [DecidableEq S] {f : S → S'} {i j : S} (F : FData f i j)
    (a b : Bool) (p : S × Bool → S × Bool) : ∃ p' : S' × Bool → S' × Bool,
      ∀ x, Ext i j a b x → p' (slotMap f i j x) = slotMap f i j (p x) := by
  choose g hg1 hg2 using F.ext_surj a b
  exact ⟨fun y ↦ slotMap f i j (p (g y)), fun x hx ↦ by
    beta_reduce
    rw [F.ext_inj (hg1 _) hx (hg2 _)]⟩

/-- The sites other than `j`, numbered, with `j` sent to the number of `i`. -/
theorem exists_merge {S : Type} [Fintype S] [DecidableEq S] {n : ℕ} (hn : Fintype.card S = n + 1)
    {i j : S} (hij : i ≠ j) : ∃ f : S → Fin n, FData f i j := by
  have hc : Fintype.card {s : S // s ≠ j} = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  let e := Fintype.equivFinOfCardEq hc
  let f : S → Fin n := fun s ↦ if h : s = j then e ⟨i, hij⟩ else e ⟨s, h⟩
  have fj : f j = e ⟨i, hij⟩ := by simp [f]
  have fo : ∀ s (h : s ≠ j), f s = e ⟨s, h⟩ := fun s h ↦ by simp [f, h]
  refine ⟨f, hij, fun y ↦ ?_, by rw [fj, fo i hij], fun s t h ↦ ?_⟩
  · exact ⟨(e.symm y).1, by rw [fo _ (e.symm y).2]; exact e.apply_symm_apply y⟩
  · by_cases hs : s = j <;> by_cases ht : t = j
    · exact Or.inl (hs.trans ht.symm)
    · rw [hs, fj, fo t ht] at h
      exact Or.inr (Or.inr ⟨hs, (congrArg Subtype.val (e.injective h)).symm⟩)
    · rw [ht, fj, fo s hs] at h
      exact Or.inr (Or.inl ⟨congrArg Subtype.val (e.injective h), ht⟩)
    · rw [fo s hs, fo t ht] at h
      exact Or.inl (congrArg Subtype.val (e.injective h))

theorem reductionExistsStatement : ReductionExistsStatement := by
  intro S _ _ M n _ hn i j a c hij hp hq hin
  obtain ⟨f, F⟩ := exists_merge hn hij
  obtain ⟨p', hp'⟩ := exists_link F a (M.p (i, a)).2 M.p
  obtain ⟨q', hq'⟩ := exists_link F c (M.q (i, c)).2 M.q
  have e : M.p (i, a) = (j, (M.p (i, a)).2) := Prod.ext hp rfl
  have e' : M.q (i, c) = (j, (M.q (i, c)).2) := Prod.ext hq rfl
  exact ⟨⟨p', q', f M.root⟩, ⟨{
    i := i, j := j, a := a, c := c, f := f, hij := hij, hp := hp, hq := hq, inner := hin
    f_surj := F.surj, f_ij := F.fij, f_inj := F.inj
    map_p := fun x h1 h2 ↦ hp' x ⟨h1, by rwa [← e]⟩
    map_q := fun x h1 h2 ↦ hq' x ⟨h1, by rwa [← e']⟩
    root := rfl }⟩⟩

end Lift
end RemovableCircuits
end GraphPuzzles
