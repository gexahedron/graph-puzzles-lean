module

public import GraphPuzzles.FrankPermutation.JPairOrbit
public import GraphPuzzles.FrankPermutation.JPairColour
public import GraphPuzzles.FrankPermutation.JPairDir

@[expose] public section

/-!
# The path through the block that starts at a boundary edge

For the two symbols `σ`, `ρ`, where `σ` is the symbol of the spokes of the block and `ρ` the one
of all four boundary edges: the vertices of the path that starts with the first boundary edge
of the first rim. In a graph without 3-edge-colouring the path ends with the other boundary edge
of this rim (46).
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {k m : ℕ}

/-- The position joined to `i` by a rim edge of the block of the symbol `ρ`; the positions
without such an edge are fixed. -/
def mateVal (k m i : ℕ) : ℕ :=
  if i ≤ k then i else if i + 1 = k + m then i else if (i - k) % 2 = 0 then i - 1 else i + 1

/-- The other end of the rim edge of the symbol `ρ`. -/
def mate (x : Bool × Fin (k + m)) : Bool × Fin (k + m) :=
  (x.1, ⟨mateVal k m x.2.val, by
    have := x.2.isLt
    unfold mateVal
    split_ifs <;> omega⟩)

theorem mate_mate (hm : m % 2 = 0) : Function.Involutive (mate (k := k) (m := m)) := by
  rintro ⟨b, i⟩
  refine Prod.ext rfl (Fin.ext ?_)
  have := i.isLt
  change mateVal k m (mateVal k m i.val) = i.val
  unfold mateVal
  split_ifs <;> omega

theorem across_across (π : Equiv.Perm (Fin (k + m))) : Function.Involutive (across π) := by
  rintro ⟨b, i⟩
  cases b <;> simp [across]

/-- The edges of a direction as in `exists_dir` that are not boundary edges have both ends or no
end in a set closed under `across` and `mate`. -/
theorem closed_edge (π : Equiv.Perm (Fin (k + m))) (sc τ : Bool → Fin 3) (σ X : Fin 3)
    (hτ : ∀ b, τ b = X) (W : Finset (Bool × Fin (k + m)))
    (ha : ∀ v, v ∈ W → across π v ∈ W) (hb : ∀ v, v ∈ W → mate v ∈ W)
    (hm : m % 2 = 0)
    (d l : Fin (k + m)) (hd : d.val + 1 = k) (hl : l.val + 1 = k + m) (e : PEdge (k + m))
    (he : touch e ∧ symB sc τ σ e ≠ X) (h1 : ∀ b, e ≠ .inl (b, d)) (h2 : ∀ b, e ≠ .inl (b, l)) :
    (permGraph π).endAt e 0 ∈ W ↔ (permGraph π).endAt e 1 ∈ W := by
  rcases e with ⟨b, i⟩ | i
  · change (b, i) ∈ W ↔ (b, finRotate _ i) ∈ W
    have n1 : i ≠ d := fun h ↦ h1 b (by rw [h])
    have n2 : i ≠ l := fun h ↦ h2 b (by rw [h])
    have n3 : i.val ≠ d.val := fun h ↦ n1 (Fin.ext h)
    have n4 : i.val ≠ l.val := fun h ↦ n2 (Fin.ext h)
    have t : k ≤ i.val + 1 := he.1
    have n5 : ¬ i.val < k := by omega
    have n6 : ¬ (i.val - k) % 2 = 0 := fun h ↦ he.2 (by
      simp only [symB, n5, h, ↓reduceIte, hτ])
    have key : mate (b, i) = (b, finRotate _ i) := by
      refine Prod.ext rfl (Fin.ext ?_)
      change mateVal k m i.val = _
      rw [rot_val]
      unfold mateVal
      split_ifs <;> omega
    exact ⟨fun h ↦ key ▸ hb _ h, fun h ↦ mate_mate hm (b, i) ▸ hb _ (key.symm ▸ h)⟩
  · change (false, i) ∈ W ↔ (true, π i) ∈ W
    exact ⟨fun h ↦ ha _ h, fun h ↦ across_across π (false, i) ▸ ha _ h⟩

theorem parity_split : ∀ (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (a a' b b' : ℤ), (a = 1 ∨ a = -1) → (a' = 1 ∨ a' = -1) → (b = 1 ∨ b = -1) →
    (b' = 1 ∨ b' = -1) → ¬ (p ∧ q) → ¬ (p ∧ r) → ¬ (q ∧ r) →
    ((if q then b' else 0) - (if r then b else 0)) + ((if p then a' else 0) - a) = 0 →
    (p ∧ ¬ q ∧ ¬ r) ∨ (¬ p ∧ (r ↔ ¬ q)) := by
  intro p q r _ _ _ a a' b b' ha ha' hb hb' h1 h2 h3 h
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    first
      | exact Or.inl ⟨hp, hq, hr⟩
      | exact Or.inr ⟨hp, by tauto⟩
      | (exfalso; tauto)
      | (exfalso; simp only [hp, hq, hr, ↓reduceIte] at h; omega)

/-- **The pairing (46).** -/
theorem exists_path (π : Equiv.Perm (Fin (k + m)))
    (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val) (hk : k % 2 = 1) (hm : m % 2 = 0) (hm0 : 0 < m)
    (hcol : ¬ IsColourable (permGraph π)) (sc τ : Bool → Fin 3) (σ ρ X : Fin 3)
    (hτ : ∀ b, τ b = X) (hsc : ∀ b, sc b = ρ) (h1 : σ ≠ ρ) (h2 : σ ≠ X) (h3 : ρ ≠ X)
    (d f l : Fin (k + m)) (hd : d.val + 1 = k) (hf : f.val = k) (hl : l.val + 1 = k + m)
    (w : PEdge (k + m) → ℤ)
    (hdiv : ∀ x : Bool × Fin (k + m), k ≤ x.2.val → divergence (permGraph π) w x = 0)
    (hsg : ∀ e, touch e → Sg X (symB sc τ σ e) (w e))
    (hsupp : ∀ e, w e ≠ 0 → touch e ∧ symB sc τ σ e ≠ X) :
    ∃ W : Finset (Bool × Fin (k + m)), (∀ v ∈ W, k ≤ v.2.val) ∧
      (false, f) ∈ W ∧ (false, l) ∈ W ∧ (true, f) ∉ W ∧ (true, l) ∉ W ∧
      ∀ e, w e ≠ 0 → (∀ b, e ≠ .inl (b, d)) → (∀ b, e ≠ .inl (b, l)) →
        ((permGraph π).endAt e 0 ∈ W ↔ (permGraph π).endAt e 1 ∈ W) := by
  have mf : ∀ b, mate (b, f) = (b, f) := fun b ↦ Prod.ext rfl (Fin.ext (by
    change mateVal k m f.val = f.val
    unfold mateVal
    split_ifs <;> omega))
  have ml : ∀ b, mate (b, l) = (b, l) := fun b ↦ Prod.ext rfl (Fin.ext (by
    change mateVal k m l.val = l.val
    unfold mateVal
    split_ifs <;> omega))
  obtain ⟨W, hx, ha, hb, hP, hfix⟩ := exists_orbit (across π) mate (across_across π)
    (mate_mate hm) (false, f) (mf false)
  have hW : ∀ v ∈ W, k ≤ v.2.val := by
    refine hP _ hf.ge ?_ ?_
    · rintro ⟨b, i⟩ h
      cases b
      · exact (hπ i).mpr h
      · exact (lab_ge π hπ (true, i)).mpr h
    · rintro ⟨b, i⟩ h
      change k ≤ mateVal k m i.val
      change k ≤ i.val at h
      unfold mateVal
      split_ifs <;> omega
  have hcl : ∀ e, w e ≠ 0 → (∀ b, e ≠ .inl (b, d)) → (∀ b, e ≠ .inl (b, l)) →
      ((permGraph π).endAt e 0 ∈ W ↔ (permGraph π).endAt e 1 ∈ W) := fun e h h4 h5 ↦
    closed_edge π sc τ σ X hτ W ha hb hm d l hd hl e (hsupp e h) h4 h5
  have hsum := sum_div π (by omega) hm0 d f l hd hf hl w W hW hcl
  rw [Finset.sum_eq_zero fun v hv ↦ hdiv v (hW v hv), Fintype.sum_bool] at hsum
  simp only [hx, ↓reduceIte] at hsum
  have vd : ∀ b, w (.inl (b, d)) = 1 ∨ w (.inl (b, d)) = -1 := fun b ↦
    (hsg (.inl (b, d)) hd.ge).2 (by rw [symB_before sc τ σ b d hd, hsc]; exact h3)
  have vl : ∀ b, w (.inl (b, l)) = 1 ∨ w (.inl (b, l)) = -1 := fun b ↦
    (hsg (.inl (b, l)) (show k ≤ l.val + 1 by omega)).2
      (by rw [symB_last sc τ σ hm hm0 b l hl, hsc]; exact h3)
  have hne : l ≠ f := fun h ↦ by have := congrArg Fin.val h; omega
  have pw : ∀ y z : Bool × Fin (k + m), mate y = y → mate z = z → y ≠ (false, f) →
      z ≠ (false, f) → y ≠ z → ¬ (y ∈ W ∧ z ∈ W) := fun y z h4 h5 h6 h7 h8 h9 ↦
    h8 (hfix y h9.1 z h9.2 h4 h5 h6 h7)
  rcases parity_split ((false, l) ∈ W) ((true, l) ∈ W) ((true, f) ∈ W) _ _ _ _ (vd false)
    (vl false) (vd true) (vl true) (pw _ _ (ml _) (ml _) (by simp [hne]) (by simp) (by simp))
    (pw _ _ (ml _) (mf _) (by simp [hne]) (by simp) (by simp))
    (pw _ _ (ml _) (mf _) (by simp) (by simp) (by simp [hne])) hsum.symm with h | h
  · exact ⟨W, hW, hx, h.1, h.2.2, h.2.1, hcl⟩
  · refine absurd (colourable_of_split π hπ hk hm h1 h2 h3 W
      (fun i ↦ ⟨fun h ↦ ha _ h, fun h ↦ across_across π (false, i) ▸ ha _ h⟩) ?_ f l hf hl ?_) hcol
    · intro b i j h4 h5 h6
      have key : mate (b, i) = (b, j) := by
        refine Prod.ext rfl (Fin.ext ?_)
        change mateVal k m i.val = j.val
        have := i.isLt
        unfold mateVal
        split_ifs <;> omega
      exact ⟨fun h ↦ key ▸ hb _ h, fun h ↦ mate_mate hm (b, i) ▸ hb _ (key.symm ▸ h)⟩
    · intro b
      cases b
      · exact iff_of_true hx h.1
      · exact h.2

end JPair
end FrankPermutation
end GraphPuzzles
