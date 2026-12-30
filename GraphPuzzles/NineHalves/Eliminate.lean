module

public import GraphPuzzles.NineHalves.Classifier
public import GraphPuzzles.NineHalves.Replacements
public import GraphPuzzles.NineHalves.EvenZero

@[expose] public section

/-! # The classification lemma and the contradiction at a five-cut -/

namespace GraphPuzzles.NineHalves

namespace Chart

variable {n : ℕ} [NeZero n] (D : Chart n)

def bits : Bits :=
  ⟨D.A.J,D.A.p,D.B.p,D.A.mateBit false false,D.A.mateBit false true,
    D.A.mateBit true false,D.A.mateBit true true⟩

theorem eligible : D.bits.eligible :=
  ⟨D.normalized,fun ⟨hj,hp,hr⟩ ↦ D.clash.not_zero hj hj hp hr⟩

theorem bits_trial (g e : Bool) : D.bits.forward g e (D.first g e) = D.trial g e := by
  cases g <;> cases e <;> rfl

theorem bits_back (g e : Bool) : D.bits.backward g e = D.backTrial g e := by
  obtain ⟨a,b,c,d⟩ := D.reverse_bits
  cases g <;> cases e <;>
    simp [bits,Bits.backward,Bits.rear,backTrial,a,b,c,d]

theorem feasible : D.bits.feasible (Six.P D.B) (Six.Q D.A) := by
  refine ⟨D.blocksP.tests,?_,?_,?_⟩
  · have hh := D.blocksQ.tests
    obtain ⟨a,b,c,d⟩ := D.reverse_bits
    rw [a,b,c,d] at hh
    exact hh
  · intro g e
    refine ⟨D.first g e,?_⟩
    rw [D.bits_trial]; exact D.surviveP g e
  · intro g e
    rw [D.bits_back]; exact D.surviveQ g e

theorem classify : Triangle D.A D.B ∨ Square D.A D.B := by
  rcases D.bits.classify D.eligible (Six.member D.clash) D.feasible with
    ⟨hj,hp,hr,hs⟩|⟨hj,hp,hr,hb,hc,hd,hs,h1,h2,h3⟩
  · left
    refine ⟨hj,hj,hp,hr,?_⟩
    intro i j
    rw [← Six.readP D.clash,hs]
    exact (by decide : ∀ i j, Bits.tri.adj true i j = true ↔ triangle i j) i j
  · right
    change D.A.mateBit false true = true at hb
    change D.A.mateBit true false = false at hc
    change D.A.mateBit true true = true at hd
    obtain ⟨a,b,_,d⟩ := D.reverse_bits
    refine ⟨hj,hj,hp,hr,a.trans hd,by rw [b,hc]; rfl,by rw [d,hb]; rfl,?_,?_,D.A.base14⟩
    · intro i j
      rw [← Six.readP D.clash,hs]
      exact (by decide : ∀ i j, Bits.sq.adj true i j = true ↔ square i j) i j
    · intro i
      rw [← Six.readQ D.clash]
      fin_cases i <;> simp [Six.adj,h1,h2,h3]

include D in
theorem impossible : False := by
  rcases D.classify with h|h
  · exact h.impossible D.clash D.split_far
  · exact h.impossible D.clash D.spareA D.spareB

end Chart

theorem noCounter : NoCounterStatement := by
  intro n _ F hf
  obtain ⟨D⟩ := Chart.exists_chart hf
  exact D.impossible

end GraphPuzzles.NineHalves
