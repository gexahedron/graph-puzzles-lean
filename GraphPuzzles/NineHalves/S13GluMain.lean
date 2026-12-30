module

public import GraphPuzzles.NineHalves.S13ModMain

@[expose] public section

/-!
# Gluing partial flows on the two shores

* `div_congr`: the divergence at a vertex depends only on the edges at this vertex;
* `joinPerm_lt_iff`: the spokes of `joinPerm σ ρ` do not leave the shores;
* `meets_both`: an edge that meets both shores is one of the four cut edges;
* `fcGlueStatement`: gluing along a common boundary word.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Glu

open LoopMultigraph SixFlow RemovableCircuits FiveFlowOddness

/-- The divergence at a vertex depends only on the values on the edges at this vertex. -/
theorem div_congr {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup A]
    {G : LoopMultigraph V E} {f g : E → A} {v : V}
    (h : ∀ e, G.endAt e 0 = v ∨ G.endAt e 1 = v → f e = g e) : div G f v = div G g v := by
  unfold div
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · exact h e (.inl he)
    · rfl
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · exact h e (.inr he)
    · rfl

theorem rot_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  have := i.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]

variable {p q : ℕ}

theorem shorePos_lt_iff (x : Fin p ⊕ Fin q) : (shorePos p q x).val < p ↔ x.isLeft = true := by
  cases x with
  | inl i => simp [shorePos]
  | inr i => simp [shorePos]

/-- The spokes of `joinPerm σ ρ` do not leave the shores. -/
theorem joinPerm_lt_iff (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (i : Fin (p + q)) :
    (joinPerm σ ρ i).val < p ↔ i.val < p := by
  obtain ⟨x, rfl⟩ := (shorePos p q).surjective i
  rw [shorePos_lt_iff]
  simp only [joinPerm, Equiv.trans_apply, Equiv.symm_apply_apply, shorePos_lt_iff]
  cases x <;> simp

/-- An edge that meets both shores is one of the four cut edges. -/
theorem meets_both (σ : Equiv.Perm (Fin p)) (ρ : Equiv.Perm (Fin q)) (hp : 0 < p)
    {e : PermE (p + q)} (hX : Meets (permGraph (joinPerm σ ρ)) (oddShore p q) e)
    (hY : Meets (permGraph (joinPerm σ ρ)) (evenShore p q) e) :
    ∃ b, e = firstCut hp b ∨ e = lastCut hp b := by
  rcases e with ⟨b, i⟩ | i
  · simp only [Meets, permGraph, oddShore, evenShore, Finset.mem_filter, Finset.mem_univ,
      true_and, Matrix.cons_val_zero, Matrix.cons_val_one, rot_val] at hX hY
    have hi := i.isLt
    refine ⟨b, ?_⟩
    simp only [firstCut, lastCut, Sum.inl.injEq, Prod.mk.injEq, true_and, Fin.ext_iff]
    split_ifs at hX hY <;> omega
  · have h := joinPerm_lt_iff σ ρ i
    simp only [Meets, permGraph, oddShore, evenShore, Finset.mem_filter, Finset.mem_univ,
      true_and, Matrix.cons_val_zero, Matrix.cons_val_one] at hX hY
    omega

/-- **Glue**. -/
theorem fcGlueStatement : FcGlueStatement := by
  rintro p q σ ρ h w ⟨φ, ⟨hφS, hφ⟩, hw⟩ ⟨ψ, ⟨hψS, hψ⟩, hw'⟩
  have hout : outWord h.pos φ = outWord h.pos ψ := by rw [← hw]; exact neg_injective hw'
  have hcut : ∀ e, Meets (permGraph (joinPerm σ ρ)) (oddShore p q) e →
      Meets (permGraph (joinPerm σ ρ)) (evenShore p q) e → φ e = ψ e := by
    intro e hX hY
    have h0 := congrFun hout 0
    have h1 := congrFun hout 1
    have h2 := congrFun hout 2
    have h3 := congrFun hout 3
    simp only [outWord, Matrix.cons_val, neg_inj] at h0 h1 h2 h3
    obtain ⟨b, rfl | rfl⟩ := meets_both σ ρ h.pos hX hY <;> cases b <;> assumption
  have hmem : ∀ v, v ∈ oddShore p q ∨ v ∈ evenShore p q := by
    intro v
    simp only [oddShore, evenShore, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine (S13Mod.fcModularStatement _ _ _).2
    ⟨fun e ↦ if Meets (permGraph (joinPerm σ ρ)) (oddShore p q) e then φ e else ψ e, ?_, ?_⟩
  · intro v
    rcases hmem v with hv | hv
    · rw [← hφ v hv]
      refine div_congr fun e he ↦ ?_
      have hX : Meets (permGraph (joinPerm σ ρ)) (oddShore p q) e :=
        he.elim (fun h ↦ .inl (by rw [h]; exact hv)) (fun h ↦ .inr (by rw [h]; exact hv))
      simp only [hX, ↓reduceIte]
    · rw [← hψ v hv]
      refine div_congr fun e he ↦ ?_
      have hY : Meets (permGraph (joinPerm σ ρ)) (evenShore p q) e :=
        he.elim (fun h ↦ .inl (by rw [h]; exact hv)) (fun h ↦ .inr (by rw [h]; exact hv))
      split_ifs with hX
      · exact hcut e hX hY
      · rfl
  · intro e
    dsimp only
    split_ifs with hX
    · exact hφS e hX
    · exact hψS e ((hmem _).elim (fun h ↦ absurd (.inl h) hX) .inl)

end S13Glu
end NineHalves
end GraphPuzzles
