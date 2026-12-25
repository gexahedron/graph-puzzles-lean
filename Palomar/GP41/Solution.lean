module

public import GraphPuzzles.Claims.SnarkFactorisation

@[expose] public section

namespace GraphPuzzles

namespace GP41
open FinGraph

variable {Γ : FinGraph}
theorem exists_unique_inner (hP : Γ.IsPole4) {e : ℕ} (he : e ∈ Γ.dangling) :
    ∃ i, Γ.ends e i ∈ Γ.Vs ∧ Γ.ends e (Fin.rev i) ∉ Γ.Vs := by
  obtain ⟨heE, j, hj⟩ := Finset.mem_filter.mp
    (show e ∈ Γ.Es.filter (fun f ↦ ∃ i, Γ.ends f i ∉ Γ.Vs) from he)
  obtain ⟨i, hi⟩ := hP.has_inner e heE
  refine ⟨i, hi, ?_⟩
  have rev : ∀ i j : Fin 2, j ≠ i → j = Fin.rev i := by decide
  have : j = Fin.rev i := rev i j (by rintro rfl; exact hj hi)
  exact this ▸ hj

noncomputable def innerIdx (hP : Γ.IsPole4) {a : ℕ} (ha : a ∈ Γ.dangling) : Fin 2 :=
  Classical.choose (exists_unique_inner hP ha)

section
variable {P : FinGraph} (hP : P.IsPole4)

noncomputable def innerEnd (d : ℕ) : ℕ :=
  if h : d ∈ P.dangling then P.ends d (innerIdx hP h) else 0

/-- A representative of the pair that does not contain index zero. -/
def other (m : Fin 3) : Fin 4 :=
  if m = ⟨0, Nat.zero_lt_succ _⟩ then ⟨2, Nat.lt_succ_of_lt (Nat.lt_succ_self 2)⟩
  else ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))⟩

noncomputable def couple₁ (m : Fin 3) : Finset ℕ :=
  {bdEmb hP ⟨0, Nat.zero_lt_succ _⟩, bdEmb hP (pairing m ⟨0, Nat.zero_lt_succ _⟩)}

/-- Cap an isochromatic shore with two adjacent vertices, one for each pair. -/
noncomputable def cap (m : Fin 3) : FinGraph where
  Vs := insert (freshV P) (insert (freshV P + 1) P.Vs)
  Es := insert (freshE P) P.Es
  ends e i :=
    if e = freshE P then (if i = ⟨0, Nat.zero_lt_succ _⟩ then freshV P else freshV P + 1)
    else if e ∈ P.dangling ∧ P.ends e i ∉ P.Vs then
      (if e ∈ couple₁ hP m then freshV P else freshV P + 1)
    else P.ends e i

/-- Replace each pair on a heterochromatic shore by one edge. -/
noncomputable def join (m : Fin 3) : FinGraph where
  Vs := P.Vs
  Es := insert (freshE P) (insert (freshE P + 1) (P.Es \ P.dangling))
  ends e i :=
    if e = freshE P then
      (if i = ⟨0, Nat.zero_lt_succ _⟩ then innerEnd hP (bdEmb hP ⟨0, Nat.zero_lt_succ _⟩) else innerEnd hP (bdEmb hP (pairing m ⟨0, Nat.zero_lt_succ _⟩)))
    else if e = freshE P + 1 then
      (if i = ⟨0, Nat.zero_lt_succ _⟩ then innerEnd hP (bdEmb hP (other m))
        else innerEnd hP (bdEmb hP (pairing m (other m))))
    else P.ends e i

end

open Classical in
/-- The factor of a graph at a shore: the cap of an isochromatic pole, the join of a
heterochromatic one. -/
noncomputable def factorOf (Δ : FinGraph) (Z : Finset ℕ) : FinGraph :=
  if h : ∃ (hP : (Δ.pole Z).IsPole4) (m : Fin 3), IsoWith hP m then
    cap h.choose h.choose_spec.choose
  else if h' : ∃ (hP : (Δ.pole Z).IsPole4) (m : Fin 3), HetWith hP m then
    join h'.choose h'.choose_spec.choose
  else Δ

/-- Split a graph along a valid cut. The two factors are unordered. -/
def Step (Δ C D : FinGraph) : Prop :=
  ∃ Z m, Δ.IsClosed ∧ Δ.IsCubic ∧ Δ.Girth5 ∧ (Δ.pole Z).Colourable ∧
    (Δ.pole (Δ.Vs \ Z)).Colourable ∧ ValidDatum Δ Z m ∧
    ((C = factorOf Δ Z ∧ D = factorOf Δ (Δ.Vs \ Z)) ∨
      (C = factorOf Δ (Δ.Vs \ Z) ∧ D = factorOf Δ Z))

/-- Each leaf admits no split. Each internal node records one admissible split. -/
inductive Factors : FinGraph → Multiset FinGraph → Prop
  | leaf {G} : (¬ ∃ A B, Step G A B) → Factors G {G}
  | split {G A B M N} : Step G A B → Factors A M → Factors B N → Factors G (M + N)

/-- The final factors lie in the same class and admit no further cyclic four-cut.
Any two full decompositions agree up to reordering and isomorphism. -/
def UniqueFactors (P : FinGraph → Prop) (G : FinGraph) : Prop :=
  ∃ M, Factors G M ∧ (∀ H ∈ M, P H ∧ ∀ X, ¬ H.CycSep X) ∧
    ∀ N, Factors G N → Multiset.Rel (fun A B ↦ Nonempty (FinGraph.Iso A B)) M N

private theorem correspondence {P : FinGraph → Prop} (h : GoodClass P)
    {G : FinGraph} {M : Multiset FinGraph} :
    Factors G M ↔ (factorSystem h).Chain G M := by
  constructor
  · intro hm
    induction hm with
    | leaf ht => exact .terminal ht
    | split hs _ _ ih₁ ih₂ => exact .step hs ih₁ ih₂
  · intro hm
    induction hm with
    | terminal ht => exact .leaf ht
    | step hs _ _ ih₁ ih₂ => exact .split hs ih₁ ih₂

private theorem uniqueFactors_of_goodClass {P : FinGraph → Prop} (h : GoodClass P)
    {G : FinGraph} (hg : P G) : UniqueFactors P G := by
  obtain ⟨M, hm, hmem, hu⟩ := Claims.factorisation_criterion P h hg
  exact ⟨M, (correspondence h).mpr hm, hmem, fun N hn ↦ hu N ((correspondence h).mp hn)⟩

theorem hypohamiltonian {G : FinGraph} (h : IsHypohamiltonianSnark G) :
    UniqueFactors IsHypohamiltonianSnark G :=
  uniqueFactors_of_goodClass goodClass_hypohamiltonian h

theorem permutation {G : FinGraph} (h : IsPermutationSnark G) :
    UniqueFactors IsPermutationSnark G :=
  uniqueFactors_of_goodClass goodClass_permutation h

theorem both {G : FinGraph} (h : IsHPSnark G) :
    UniqueFactors IsHPSnark G :=
  uniqueFactors_of_goodClass goodClass_hp h

end GP41
end GraphPuzzles
