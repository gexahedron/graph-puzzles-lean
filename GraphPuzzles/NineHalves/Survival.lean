module

public import GraphPuzzles.NineHalves.Minorities
public import GraphPuzzles.NineHalves.Six
public import GraphPuzzles.NineHalves.Gluing

@[expose] public section

/-! # Testing the minority positions against a palette in either orientation -/

namespace GraphPuzzles.NineHalves

def survive (A : Adj) (i : Stub) (L : List Stub) : Prop :=
  ∀ j, A i j = true → ∃ k, k ≠ j ∧ A i k = true ∧ ∀ l ∈ L, l = j ∨ l = k

instance (A : Adj) (i : Stub) (L : List Stub) : Decidable (survive A i L) := by
  unfold survive
  infer_instance

def Six.reverse (s : Six) : Adj := fun i j ↦ s.adj false (turn i) (turn j)

namespace Chart

variable {n : ℕ} [NeZero n] (D : Chart n)

theorem reach (g e : Bool) {l : Stub} (hl : l ∈ (D.trial g e).claimed) :
    l ≠ rim g e ∧ D.A.Reaches (four (rim g e) l) := by
  obtain ⟨hl',hh⟩ := Trial.forward hl
  refine ⟨hl',?_⟩
  rcases hh with ⟨B,m,h⟩|⟨ht,rfl⟩
  · obtain ⟨hp,he⟩ := Trial.extracted h
    have hr := D.run g e B m hp
    rcases he with he|he
    · rw [he] at hr; exact hr
    · rw [he] at hr; simpa only [invert_invert,trial] using hr.neg
  · have hg : g = true := congrArg Trial.g ht
    have he : e = false := congrArg Trial.e ht
    subst g e
    have q : D.Outward :=
      ⟨congrArg Trial.J ht,of_decide_eq_true (show D.first true false = true from congrArg Trial.first ht)⟩
    exact q.reaches ht

theorem surviveP (g e : Bool) :
    survive ((Six.P D.B).adj true) (rim g e) (D.trial g e).claimed := by
  intro j hj
  obtain ⟨k,-,hk,hp,hf⟩ := ((Six.readP D.clash _ _).mp hj).choose
  refine ⟨k,hk,(Six.readP D.clash _ _).mpr hp,?_⟩
  intro l hl
  obtain ⟨hne,hr⟩ := D.reach g e hl
  by_contra hb
  push Not at hb
  have hh := hf _ hne hb.1 hb.2
  rcases hr with h|h
  · exact D.clash.left h hh (.inl rfl)
  · exact D.clash.left h hh (.inr rfl)

def backTrial (g e : Bool) : Trial := ⟨D.A.J,D.B.p,false,g,e,D.B.mateBit g e,false⟩

theorem back_reach (g e : Bool) {l : Stub} (hl : l ∈ (D.backTrial g e).fixed) :
    l ≠ rim g e ∧ D.B.Offers 2 (four (rim g e) l) := by
  obtain ⟨hn,B,h⟩ := Trial.backward hl
  obtain ⟨hp,he⟩ := Trial.extracted h
  have ho : D.B.Opposite (phase B) g e := by
    simpa [Trial.pass,Trial.mateSign,Trial.mateFlip,Trial.terminal,Trial.tipFlip,Trial.newSpoke,
      backTrial,Shore.Opposite] using hp
  have hb : D.B.Offers 2 ((D.backTrial g e).word B .plain) := by
    rw [Trial.plain_word]
    exact D.B.plain_one ho false
  refine ⟨hn,?_⟩
  rcases he with he|he
  · rw [he] at hb; exact hb
  · rw [he] at hb; simpa only [invert_invert,backTrial] using hb.neg

theorem surviveQ (g e : Bool) :
    survive (Six.Q D.A).reverse (rim g e) (D.backTrial g e).fixed := by
  intro j hj
  obtain ⟨k,-,hk,hp,hf⟩ := ((Six.readQ D.clash (turn (rim g e)) (turn j)).mp hj).choose
  refine ⟨unturn k,mt toX_eq.mp hk,?_,?_⟩
  · rw [Six.reverse,turn_unturn,Six.readQ D.clash]; exact hp
  intro l hl
  obtain ⟨hne,hr⟩ := D.back_reach g e hl
  by_contra hb
  push Not at hb
  have inj : Function.Injective turn := Function.LeftInverse.injective unturn_turn
  apply D.clash.right _ hr (.inr rfl)
  rw [toX_four]
  exact hf _ (mt (@inj _ _) hne) (mt (@inj _ _) hb.1) (mt toY_eq.mp hb.2)

end Chart
end GraphPuzzles.NineHalves
