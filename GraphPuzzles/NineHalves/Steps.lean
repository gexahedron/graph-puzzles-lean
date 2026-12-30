module

public import GraphPuzzles.NineHalves.Relocate
public import GraphPuzzles.NineHalves.Exits

@[expose] public section

/-! # The mate step and the split step on the original shore -/

namespace GraphPuzzles.NineHalves.Chart

variable {n : ℕ} [NeZero n] (D : Chart n)

def atMate (g e d : Bool) : Cut D.A :=
  ⟨!g,(D.A.row g).tip e,d,D.A.mem _ (D.A.tip_full g e),D.mate_inside g e⟩

def atSplit (d : Bool) : Cut D.A :=
  ⟨D.A.J,D.A.t,d,D.A.t_mem,D.A.inside⟩

theorem along (M : Cut D.A) :
    if M.d then D.F.succ M.c M.v = M.u else D.F.succ M.c M.u = M.v := by
  have he : D.get M.c M.atIndex = M.v := (D.A.row _).get_idx M.v M.mem
  change (if M.d then D.F.succ M.c M.v = D.get M.c M.dest
    else D.F.succ M.c (D.get M.c M.dest) = M.v)
  cases h : M.d
  · simp only [Bool.false_eq_true,↓reduceIte,D.succ,Cut.dest,h,Nat.sub_add_cancel M.bounds.1,he]
  · simp only [↓reduceIte,Cut.dest,h,← D.succ,he]

theorem mate_dest (g e d : Bool) (hu : (D.atMate g e d).u ∈ D.A.full) :
    bit ((D.A.row g).idx (D.atMate g e d).u) = ((g && e) ^^ g ^^ decide (d = e)) :=
  D.move_mate g e d _ hu (D.along (D.atMate g e d))

theorem split_dest (d : Bool) (hu : (D.atSplit d).u ∈ D.A.full) :
    bit ((D.A.row (!D.A.J)).idx (D.atSplit d).u) = (D.B.p ^^ (!D.A.J) ^^ d) :=
  D.move_split d _ hu (D.along (D.atSplit d))

theorem mate_case (g e d : Bool) :
    ((!g),(D.atMate g e d).u) = (D.A.J,D.A.t) ∨
    (D.atMate g e d).u ∈ D.A.full ∧ retained D.A g e (D.atMate g e d).u = true := by
  let M := D.atMate g e d
  by_cases hu : M.u ∈ D.A.full
  · have hn : M.u ≠ D.A.t := fun h ↦ D.A.split (h ▸ hu)
    have hh : M.u ≠ (D.A.row g).tip e := M.ne
    exact .inr ⟨hu,decide_eq_true ⟨hh,hn⟩⟩
  · obtain ⟨hc,he⟩ := D.A.label_or M.u_mem hu
    exact .inl (Prod.ext hc he)

theorem split_full (d : Bool) : (D.atSplit d).u ∈ D.A.full := by
  let M := D.atSplit d
  exact ((D.A.labels _ _).mp M.u_mem).resolve_right (fun h ↦ M.ne h.2)

theorem split_case (g e d : Bool) :
    (D.A.J,(D.atSplit d).u) = (!g,(D.A.row g).tip e) ∨
    (D.atSplit d).u ∈ D.A.full ∧ retained D.A g e (D.atSplit d).u = true := by
  let M := D.atSplit d
  by_cases he : M.u = (D.A.row g).tip e
  · left
    have hc : D.A.J ≠ g := by
      intro hh
      subst g
      have hp : M.dest = (D.A.row D.A.J).side e :=
        M.u_pos.symm.trans ((congrArg (D.A.row D.A.J).idx he).trans
          ((D.A.row _).tip_pos (D.A.pos _) _))
      change (if d then D.A.tau+1 else D.A.tau-1) =
        (if e then (D.A.row D.A.J).n-1 else 0) at hp
      have hf : 1 < D.A.tau ∧ D.A.tau+2 < (D.A.row D.A.J).n := D.split_far
      split_ifs at hp <;> omega
    exact Prod.ext (by cases g <;> cases hj : D.A.J <;> simp_all) he
  · exact .inr ⟨D.split_full d,decide_eq_true ⟨he,M.ne⟩⟩

def first (g e : Bool) := decide (D.A.mate g e < D.A.tau)

theorem mate_suffix (g e d : Bool) :
    (D.atMate g e d).after D.A.J D.A.t = (decide (D.A.J = !g) && D.first g e) := by
  let M := D.atMate g e d
  by_cases hc : D.A.J = !g
  · have hm : D.A.t ∈ (D.A.row (!g)).set := hc ▸ D.A.t_mem
    have ht : D.A.tau = (D.A.row (!g)).idx D.A.t := by rw [Shore.tau,hc]
    erw [hc,M.after_other hm (Ne.symm (D.A.tip_ne g e)),first,ht]
    simp only [decide_true,Bool.true_and]
    rfl
  · simpa only [decide_eq_false hc,Bool.false_and] using M.before hc D.A.t

theorem split_suffix (g e d : Bool) :
    (D.atSplit d).after (!g) ((D.A.row g).tip e) =
      (decide (D.A.J = !g) && !D.first g e) := by
  let M := D.atSplit d
  by_cases hc : D.A.J = !g
  · have hm : (D.A.row g).tip e ∈ (D.A.row D.A.J).set := D.A.mem _ (D.A.tip_full g e)
    have ht : D.A.mate g e = (D.A.row D.A.J).idx ((D.A.row g).tip e) := by
      rw [Shore.mate,hc]
    have hn : (D.A.row D.A.J).idx ((D.A.row g).tip e) ≠ D.A.tau :=
      mt ((D.A.row _).inj hm D.A.t_mem).mp (D.A.tip_ne g e)
    erw [← hc,M.after_other hm (D.A.tip_ne g e),first,ht]
    change decide (D.A.tau < (D.A.row D.A.J).idx ((D.A.row g).tip e)) = _
    apply Bool.eq_iff_iff.mpr
    simp; omega
  · simpa only [decide_eq_false hc,Bool.false_and] using M.before (Ne.symm hc) ((D.A.row g).tip e)

end GraphPuzzles.NineHalves.Chart
