module

public import GraphPuzzles.FrankPermutation.JPairLocal
public import GraphPuzzles.PfaffianPermutation.BridgeMain

@[expose] public section

/-!
# The colouring given by a wrong pairing of the paths through the block

The argument of (46): if a set `W` of vertices of the block is closed under the two symbols
`σ`, `ρ` and contains the inner end of exactly one boundary edge on each rim, then the exchange of
the two symbols on `W` gives a 3-edge-colouring of the graph.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {k m : ℕ}

/-- The colouring: `X` on the spokes outside the block and on every second rim edge of the
block. -/
def splitCol (W : Finset (Bool × Fin (k + m))) (f : Fin (k + m)) (σ ρ X : Fin 3) :
    PEdge (k + m) → Fin 3
  | .inl (b, i) => if i.val < k then (if (i.val % 2 = 0 ↔ (b, f) ∈ W) then σ else ρ) else
      if (i.val - k) % 2 = 0 then X else if (b, i) ∈ W then σ else ρ
  | .inr i => if i.val < k then X else if (false, i) ∈ W then ρ else σ

theorem colourable_of_split (π : Equiv.Perm (Fin (k + m)))
    (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val) (hk : k % 2 = 1) (hm : m % 2 = 0)
    {σ ρ X : Fin 3} (h1 : σ ≠ ρ) (h2 : σ ≠ X) (h3 : ρ ≠ X) (W : Finset (Bool × Fin (k + m)))
    (ha : ∀ i, (false, i) ∈ W ↔ (true, π i) ∈ W)
    (hb : ∀ b (i j : Fin (k + m)), k ≤ j.val → (j.val - k) % 2 = 1 → j.val + 1 = i.val →
      ((b, i) ∈ W ↔ (b, j) ∈ W))
    (f l : Fin (k + m)) (hf : f.val = k) (hl : l.val + 1 = k + m)
    (hs : ∀ b, (b, f) ∈ W ↔ (b, l) ∉ W) : IsColourable (permGraph π) := by
  refine PfaffianPermutation.Bridge.taitOfColourableStatement _ π (by omega)
    ⟨splitCol W f σ ρ X, ?_⟩
  have spk : ∀ x : Bool × Fin (k + m), splitCol W f σ ρ X (.inr (lab π x)) =
      if x.2.val < k then X else if x ∈ W then ρ else σ := by
    rintro ⟨b, i⟩
    cases b
    · rfl
    · obtain ⟨j, rfl⟩ := π.surjective i
      have h4 := hπ j
      have h5 := ha j
      simp only [lab, ↓reduceIte, Equiv.symm_apply_apply, splitCol]
      have h6 : j.val < k ↔ (π j).val < k := by omega
      simp only [h6, h5]
  have key : ∀ x : Bool × Fin (k + m), x.2.val < k ∨ k ≤ x.2.val := fun x ↦ by omega
  -- the colours of the two rim edges at a vertex
  have rims : ∀ (b : Bool) (i : Fin (k + m)),
      (i.val < k → (splitCol W f σ ρ X (.inl (b, i)) = σ ∧
          splitCol W f σ ρ X (.inl (b, (finRotate _).symm i)) = ρ) ∨
        (splitCol W f σ ρ X (.inl (b, i)) = ρ ∧
          splitCol W f σ ρ X (.inl (b, (finRotate _).symm i)) = σ)) ∧
      (k ≤ i.val → (splitCol W f σ ρ X (.inl (b, i)) = X ∧
          splitCol W f σ ρ X (.inl (b, (finRotate _).symm i)) = if (b, i) ∈ W then σ else ρ) ∨
        (splitCol W f σ ρ X (.inl (b, i)) = (if (b, i) ∈ W then σ else ρ) ∧
          splitCol W f σ ρ X (.inl (b, (finRotate _).symm i)) = X)) := by
    intro b i
    have hp := prv_val i
    have hi := i.isLt
    generalize (finRotate _).symm i = j at hp ⊢
    have hj := j.isLt
    have hsb := hs b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_cases h0 : i.val = 0
      · have hjl : j = l := Fin.ext (by simp only [h0, ↓reduceIte] at hp; omega)
        have e1 : ¬ l.val < k := by omega
        have e2 : ¬ (l.val - k) % 2 = 0 := by omega
        have hk0 : 0 < k := by omega
        simp only [splitCol, hjl, hk0, h0, e1, e2, ↓reduceIte, Nat.zero_mod, true_iff, hsb]
        by_cases hW : (b, l) ∈ W <;> simp [hW]
      · simp only [h0, ↓reduceIte] at hp
        have e1 : j.val < k := by omega
        have e2 : j.val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by omega
        simp only [splitCol, h, e1, e2, ↓reduceIte]
        by_cases hW : (b, f) ∈ W <;> by_cases h4 : i.val % 2 = 0 <;> simp [hW, h4]
    · have h0 : ¬ i.val = 0 := by omega
      simp only [h0, ↓reduceIte] at hp
      have e0 : ¬ i.val < k := by omega
      by_cases h4 : (i.val - k) % 2 = 0
      · left
        refine ⟨by simp only [splitCol, e0, h4, ↓reduceIte], ?_⟩
        by_cases h5 : i.val = k
        · have hif : i = f := Fin.ext (by omega)
          have e1 : j.val < k := by omega
          have e2 : j.val % 2 = 0 := by omega
          simp only [splitCol, e1, e2, hif, ↓reduceIte, true_iff]
        · have e1 : ¬ j.val < k := by omega
          have e2 : ¬ (j.val - k) % 2 = 0 := by omega
          simp only [splitCol, e1, e2, ↓reduceIte, hb b i j (by omega) (by omega) (by omega)]
      · right
        have e1 : ¬ j.val < k := by omega
        have e2 : (j.val - k) % 2 = 0 := by omega
        exact ⟨by simp only [splitCol, e0, h4, ↓reduceIte],
          by simp only [splitCol, e1, e2, ↓reduceIte]⟩
  have all : ∀ x : Bool × Fin (k + m),
      splitCol W f σ ρ X (.inl (x.1, (finRotate _).symm x.2)) ≠ splitCol W f σ ρ X (.inl x) ∧
      splitCol W f σ ρ X (.inl x) ≠ splitCol W f σ ρ X (.inr (lab π x)) ∧
      splitCol W f σ ρ X (.inl (x.1, (finRotate _).symm x.2)) ≠
        splitCol W f σ ρ X (.inr (lab π x)) := by
    rintro ⟨b, i⟩
    rw [spk]
    dsimp only
    rcases key (b, i) with h | h
    · rcases (rims b i).1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> dsimp only at h <;>
        simp only [e1, e2, h, ↓reduceIte] <;> exact ⟨by tauto, by tauto, by tauto⟩
    · have h' : ¬ i.val < k := by dsimp only at h; omega
      rcases (rims b i).2 h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;>
        by_cases hW : (b, i) ∈ W <;> simp only [hW, h', ↓reduceIte] <;>
        exact ⟨by tauto, by tauto, by tauto⟩
  exact ⟨fun x ↦ (all x).1, fun x ↦ (all x).2.1, fun x ↦ (all x).2.2⟩

end JPair
end FrankPermutation
end GraphPuzzles
