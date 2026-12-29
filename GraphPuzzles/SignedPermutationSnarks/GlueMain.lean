module

public import GraphPuzzles.SignedPermutationSnarks.GlueRow

@[expose] public section

/-!
# Gluing current systems along a block (Lemma 2.9), and common intervals as blocks
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Glue

variable {ι : Type} [DecidableEq ι]

/-- Both parts of Lemma 2.9: `U` is `T` with the block `J` replaced by the labels of `J` in
`K`, of which there are `s` in each row. -/
theorem glue_aux (T U : Strip ι) (J K : Finset ι) (p q s : ℕ) (hB : T.IsBlockAt J p q)
    (hUA : U.α = T.α.filter (· ∈ K)) (hUB : U.β = T.β.filter (· ∈ K))
    (hK : ∀ i ∈ T.α, i ∉ J → i ∈ K ∧ U.ρ i = T.ρ i)
    (hs : ∀ S : List ι, S.Nodup → (∀ i, i ∈ S ↔ i ∈ J) → (S.filter (· ∈ K)).length = s)
    (x y : ℕ → ZMod 5) (hU : U.IsCS x y)
    (hE : (T.restrict J).Extends (x p) (x (p + s)) (y q) (y (q + s))) :
    ∃ x' y', T.IsCS x' y' ∧ x' 0 = x 0 ∧ x' T.len = x U.len ∧
      y' 0 = y 0 ∧ y' T.len = y U.len := by
  obtain ⟨z, w, hzw, z0, z1, w0, w1⟩ := hE
  obtain ⟨-, hp, hq, hA, hB⟩ := hB
  have lenβ : T.len = T.β.length := T.perm.length_eq
  have lenUβ : U.len = U.β.length := U.perm.length_eq
  obtain ⟨A₁, S, A₂, eA, lA, lS, mS⟩ := row_split hp hA
  obtain ⟨B₁, R, B₂, eB, lB, lR, mR⟩ := row_split (lenβ ▸ hq) hB
  have nA := T.nodup
  have nB := T.perm.nodup_iff.mp T.nodup
  have nUA := U.nodup
  have nUB := U.perm.nodup_iff.mp U.nodup
  have memβ : ∀ i, i ∈ T.β ↔ i ∈ T.α := fun i ↦ T.perm.mem_iff.symm
  have rA : (T.restrict J).α = S := by
    change T.α.filter (· ∈ J) = S
    rw [eA] at nA ⊢
    exact filter_block nA mS
  have rB : (T.restrict J).β = R := by
    change T.β.filter (· ∈ J) = R
    rw [eB] at nB ⊢
    exact filter_block nB mR
  have uA : U.α = A₁ ++ (S.filter (· ∈ K) ++ A₂) := by
    rw [hUA, eA]
    exact filter_outside (eA ▸ nA) mS fun i hi h ↦ (hK i (eA ▸ hi) h).1
  have uB : U.β = B₁ ++ (R.filter (· ∈ K) ++ B₂) := by
    rw [hUB, eB]
    exact filter_outside (eB ▸ nB) mR fun i hi h ↦ (hK i ((memβ i).mp (eB ▸ hi)) h).1
  have nS : S.Nodup := rA ▸ (T.restrict J).nodup
  have nR : R.Nodup := rB ▸ (T.restrict J).perm.nodup_iff.mp (T.restrict J).nodup
  have sS := hs S nS mS
  have sR := hs R nR mR
  have rlen : (T.restrict J).len = S.length := by rw [Strip.len, rA]
  have rlen' : (T.restrict J).len = R.length := by rw [rlen, lS, lR]
  have GA := rowGlued (x := x) (z := z) (eA ▸ nA) (uA ▸ nUA) (by rw [z0, lA])
    (by rw [← rlen, z1, lA, sS]) (by rw [← uA]; exact hU.x_ne)
    (by rw [← rlen]; exact hzw.x_ne)
  have GB := rowGlued (x := y) (z := w) (eB ▸ nB) (uB ▸ nUB) (by rw [w0, lB])
    (by rw [← rlen', w1, lB, sR]) (by rw [← uB, ← lenUβ]; exact hU.y_ne)
    (by rw [← rlen']; exact hzw.y_ne)
  rw [← eA, ← uA] at GA
  rw [← eB, ← uB] at GB
  refine ⟨_, _, ⟨GA.ne, by rw [lenβ]; exact GB.ne, ?_, ?_⟩, GA.zero, GA.last, GB.zero,
    by rw [lenβ, lenUβ]; exact GB.last⟩
  · intro i hi
    unfold Strip.rkA Strip.rkB
    by_cases h : i ∈ J
    · obtain ⟨a1, a2⟩ := GA.inn i ((mS i).mpr h)
      obtain ⟨b1, b2⟩ := GB.inn i ((mR i).mpr h)
      have := hzw.ratio i (by rw [rA]; exact (mS i).mpr h)
      unfold Strip.rkA Strip.rkB at this
      rw [rA, rB] at this
      rw [a1, a2, b1, b2]
      exact this
    · obtain ⟨a0, a1, a2⟩ := GA.out i hi (fun h' ↦ h ((mS i).mp h'))
      obtain ⟨-, b1, b2⟩ := GB.out i ((memβ i).mpr hi) (fun h' ↦ h ((mR i).mp h'))
      rw [a1, a2, b1, b2, ← (hK i hi h).2]
      exact hU.ratio i a0
  · intro i hi
    unfold Strip.rkA
    by_cases h : i ∈ J
    · obtain ⟨a1, a2⟩ := GA.inn i ((mS i).mpr h)
      have := hzw.step i (by rw [rA]; exact (mS i).mpr h)
      unfold Strip.rkA at this
      rw [rA] at this
      rw [a1, a2]
      exact this
    · obtain ⟨a0, a1, a2⟩ := GA.out i hi (fun h' ↦ h ((mS i).mp h'))
      rw [a1, a2]
      exact hU.step i a0

/-- **Lemma 2.9.** -/
theorem glueStatement : GlueStatement := by
  intro ι _ T J p q hB
  refine ⟨fun r τ x y hr hU hE ↦ ?_, fun x y _ hU hE ↦ ?_⟩
  · refine glue_aux T (T.contract J r τ) J (insert r (T.labels \ J)) p q 1 hB rfl rfl
      (fun i hi h ↦ ⟨?_, ?_⟩) (fun S hn hS ↦ ?_) x y hU hE
    · simp [Strip.labels, hi, h]
    · have : i ≠ r := fun e ↦ h (e ▸ hr)
      exact Function.update_of_ne this _ _
    · rw [filter_single hn ((hS r).mpr hr) fun i hi ↦ by simp [(hS i).mp hi]]
      rfl
  · refine glue_aux T (T.erase J) J (T.labels \ J) p q 0 hB rfl rfl
      (fun i hi h ↦ ⟨?_, rfl⟩) (fun S hn hS ↦ ?_) x y hU hE
    · simp [Strip.labels, hi, h]
    · rw [filter_none fun i hi ↦ by simp [(hS i).mp hi]]
      rfl

theorem rotA_iterate (εA : ℤˣ) (a : ℕ) (T : Strip ι) :
    ((fun U : Strip ι ↦ U.rotA εA)^[a] T).α = T.α.rotate a ∧
      ((fun U : Strip ι ↦ U.rotA εA)^[a] T).β = T.β := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ih.2⟩
    change (((fun U : Strip ι ↦ U.rotA εA)^[a] T).α).rotate 1 = _
    rw [ih.1, List.rotate_rotate]

theorem rotB_iterate (εB : ℤˣ) (b : ℕ) (T : Strip ι) :
    ((fun U : Strip ι ↦ U.rotB εB)^[b] T).α = T.α ∧
      ((fun U : Strip ι ↦ U.rotB εB)^[b] T).β = T.β.rotate b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    change (((fun U : Strip ι ↦ U.rotB εB)^[b] T).β).rotate 1 = _
    rw [ih.2, List.rotate_rotate]

/-- A common interval occupies the first places of both rows after suitable rotations. -/
theorem intervalBlockStatement : IntervalBlockStatement := by
  intro ι _ T εA εB J ⟨⟨hne, hlt, a, ha⟩, ⟨_, _, b, hb⟩⟩
  obtain ⟨a1, a2⟩ := rotA_iterate εA a T
  obtain ⟨b1, b2⟩ := rotB_iterate εB b ((fun U : Strip ι ↦ U.rotA εA)^[a] T)
  rw [a1] at b1
  rw [a2] at b2
  refine ⟨a, b, hne, ?_, ?_, ?_, ?_⟩
  · rw [Strip.len, b1, List.length_rotate]; omega
  · rw [Strip.len, b1, List.length_rotate]; omega
  · rw [Strip.segA, b1, List.drop_zero]; exact ha
  · rw [Strip.segB, b2, List.drop_zero]; exact hb

end Glue
end SignedPermutationSnarks
end GraphPuzzles
