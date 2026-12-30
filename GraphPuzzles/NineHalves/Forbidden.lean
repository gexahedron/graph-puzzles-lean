module

public import GraphPuzzles.NineHalves.Survival

@[expose] public section

/-! # The five exclusions from retaining two stubs -/

namespace GraphPuzzles.NineHalves

def pairTests (A : Adj) (a b c d : Bool) : Prop :=
  (A 0 1 = true → c = d) ∧
  (A 0 2 = true → b = true → d ≠ false) ∧
  (A 0 3 = true → b = false → c ≠ false) ∧
  (A 1 2 = true → a = true → d ≠ false) ∧
  (A 1 3 = true → a = false → c ≠ false)

instance (A : Adj) (a b c d : Bool) : Decidable (pairTests A a b c d) := by
  unfold pairTests; infer_instance

namespace Shore
variable {α : Type*} [DecidableEq α] [Fintype α] {H : Shore α} {A : Adj}

def Blocks (H : Shore α) (A : Adj) : Prop :=
  ∀ i j, A i j = true → ∀ k, k = 0 ∨ k = 2 → ¬H.Offers k (two i j)

theorem Blocks.out (h : H.Blocks A) {i j : Stub} (hij : A i j = true) (B g e z f : Bool)
    (hd : rim g e ≠ rim z f) (h1 : H.Opposite (phase B) g e) (h2 : H.Opposite (phase B) z f)
    (he : straight H.J H.p (phase B) (twoFlags g e z f) true = invert (two i j)) : False := by
  have hh := H.plain_two hd h1 h2
  rw [he] at hh
  rcases hh with hh|hh
  · exact h i j hij _ (.inl rfl) (by simpa using hh.neg)
  · exact h i j hij _ (.inr rfl) (by simpa using hh.neg)

theorem Blocks.tests (h : H.Blocks A) :
    pairTests A (H.mateBit false false) (H.mateBit false true)
      (H.mateBit true false) (H.mateBit true true) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hp
    by_contra hn
    apply h.out hp (!H.mateBit true false) true false true true (by decide)
    · simp [Opposite,tipSign,phase]
    · simpa [Opposite,tipSign,phase] using hn
    · funext t; cases H.mateBit true false <;> fin_cases t <;> rfl
  · intro hp hb hd
    apply h.out hp false false true true true (by decide)
    · rw [Opposite,hb]; decide
    · rw [Opposite,hd]; decide
    · funext t; fin_cases t <;> rfl
  · intro hp hb hc
    apply h.out hp true false true true false (by decide)
    · rw [Opposite,hb]; decide
    · rw [Opposite,hc]; decide
    · funext t; fin_cases t <;> rfl
  · intro hp ha hd
    apply h.out hp false false false true true (by decide)
    · rw [Opposite,ha]; decide
    · rw [Opposite,hd]; decide
    · funext t; fin_cases t <;> rfl
  · intro hp ha hc
    apply h.out hp true false false true false (by decide)
    · rw [Opposite,ha]; decide
    · rw [Opposite,hc]; decide
    · funext t; fin_cases t <;> rfl

end Shore

namespace Chart

variable {n : ℕ} [NeZero n] (D : Chart n)

theorem blocksP : D.A.Blocks ((Six.P D.B).adj true) := by
  intro i j h k hk ho
  exact D.clash.left ho.has ((Six.readP D.clash _ _).mp h).two hk

theorem blocksQ : D.B.Blocks (Six.Q D.A).reverse := by
  intro i j h k hk ho
  have he : D.A.Pair (turn i) (turn j) := (Six.readQ D.clash _ _).mp h
  exact D.clash.right (by rw [toX_two]; exact he.two) ho hk

end Chart
end GraphPuzzles.NineHalves
