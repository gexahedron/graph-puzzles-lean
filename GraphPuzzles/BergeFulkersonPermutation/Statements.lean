module

public import GraphPuzzles.BergeFulkersonPermutation.Defs

@[expose] public section

/-!
# Berge–Fulkerson covers of cycle permutation graphs: statements

Every statement of the formalization of *Graph Puzzles I.2* is a `def …Statement : Prop` of this
file. Sections 2–3 of the paper are the statements up to `GenRealStatement`; Sections 4–10 are
the statements about frames, from `AdjStatement` on all under the standing hypothesis `Hyp F`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation

open LoopMultigraph RemovableCircuits

universe u v

/-! ### The theorem -/

/-- **Theorem 1.1.** A loopless cubic graph with a 2-factor of two induced circuits has a
Berge–Fulkerson cover. -/
def DisplayStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → HasBergeFulkersonCover G

/-- The spokes of the two distinguished matchings: one spoke each, at distance `1, 3, 5` or `7`
on the first rim; or one end of a block of four consecutive labels against the other three. -/
def SpokeForm (n : ℕ) (P Q : Finset (PEdge n)) : Prop :=
  (∃ (i : Fin n) (ℓ : ℕ), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ ℓ < n ∧
      spokes P = {i} ∧ spokes Q = {sh i ℓ}) ∨
    (∃ i : Fin n, 5 ≤ n ∧ spokes P = {i} ∧ spokes Q = {sh i 1, sh i 2, sh i 3}) ∨
    (∃ i : Fin n, 5 ≤ n ∧ spokes P = {sh i 3} ∧ spokes Q = {i, sh i 1, sh i 2})

/-- The conclusion of Theorem 1.2 for the model with rims of odd length. -/
def ModelCover {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ M : Fin 6 → Finset (PEdge n), (∀ k, (permGraph π).IsPerfectMatching (M k)) ∧
    (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧ SpokeForm n (M 0) (M 1)

/-- **Theorem 1.2 for the model**, rims of odd length. -/
def ModelOddStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → ModelCover π

/-- Rims of even length: the model is 3-edge-colourable. -/
def ModelEvenStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 0 → 2 ≤ n → HasBergeFulkersonCover (permGraph π)

/-- Some trial succeeds. -/
def NoAllFailStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → ¬ AllFail π

/-- A successful trial gives the cover with the two distinguished matchings (Lemma 2.1). -/
def TrialCoverStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → ¬ AllFail π → ModelCover π

/-! ### The parity test (Section 3) -/

/-- The boundary expansion. Let `S₁`, `S₂` be sets of terminal words such that, for every
pairing `J` of the terminals, the numbers of words of `S₁` and of `S₂` constant on the pairs of
`J` have the same parity. Then the numbers of assignments satisfying the conditions at the
unmarked vertices with terminal word in `S₁`, respectively in `S₂`, have the same parity. -/
def TransferStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (S : MarkSystem W) (S₁ S₂ : Set (S.Term → Fin 4)),
    (∀ J : Equiv.Perm S.Term, (∀ x, J (J x) = x) → (∀ x, J x ≠ x) →
      Nat.card {t : S.Term → Fin 4 // t ∈ S₁ ∧ ∀ x, t (J x) = t x} % 2 =
        Nat.card {t : S.Term → Fin 4 // t ∈ S₂ ∧ ∀ x, t (J x) = t x} % 2) →
    Nat.card {c : W → Fin 4 // S.Valid c ∧ S.term c ∈ S₁} % 2 =
      Nat.card {c : W → Fin 4 // S.Valid c ∧ S.term c ∈ S₂} % 2

/-- The binary evaluation. If every circuit is marked and `S₂` consists of binary words, the
number of assignments satisfying the conditions at the unmarked vertices with terminal word in
`S₂` has the parity of the number of words of `S₂` satisfying the gap equations. -/
def BinaryStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (S : MarkSystem W) (S₂ : Set (S.Term → Fin 4)),
    S.Marked → (∀ t ∈ S₂, ∀ x, (t x).val < 2) →
    Nat.card {c : W → Fin 4 // S.Valid c ∧ S.term c ∈ S₂} % 2 =
      Nat.card {t : S.Term → Fin 4 // t ∈ S₂ ∧ S.GapEq t} % 2

/-- Two groups. For every pairing the two sums agree; for a pairing joining the first group to
the second throughout, and arbitrary prescribed differences, an odd number of binary words
have the prescribed differences. -/
def TwoGroupStatement : Prop :=
  (∀ J : Equiv.Perm (Fin 2 × Fin 4), (∀ x, J (J x) = x) → (∀ x, J x ≠ x) →
    Nat.card {t : GWord 2 // t ∈ rain2 ∧ ∀ x, t (J x) = t x} % 2 =
      Nat.card {t : GWord 2 // t ∈ bin2 ∧ ∀ x, t (J x) = t x} % 2) ∧
  ∀ (J : Equiv.Perm (Fin 2 × Fin 4)) (δ : Fin 2 × Fin 4 → ℕ), (∀ x, J (J x) = x) →
    (∀ x, (J x).1 ≠ x.1) → (∀ x, δ (J x) = δ x) →
    Nat.card {t : GWord 2 // t ∈ bin2 ∧ ∀ x, ((t x).val + (t (J x)).val + δ x) % 2 = 0} % 2 = 1

/-- Four groups, the sum over rainbow words: its parity is `f(J)`. -/
def Rain4Statement : Prop :=
  ∀ J : Equiv.Perm (Fin 4 × Fin 4), (∀ x, J (J x) = x) → (∀ x, J x ≠ x) →
    (Nat.card {t : GWord 4 // t ∈ rain4 ∧ ∀ x, t (J x) = t x} % 2 = 1 ↔ fval J)

/-- Four groups, the sum over binary words with arbitrary prescribed differences on the pairs:
its parity is `f(J)`. -/
def Bin4Statement : Prop :=
  ∀ (J : Equiv.Perm (Fin 4 × Fin 4)) (δ : Fin 4 × Fin 4 → ℕ), (∀ x, J (J x) = x) →
    (∀ x, J x ≠ x) → (∀ x, δ (J x) = δ x) →
    (Nat.card {t : GWord 4 // t ∈ bin4 ∧ ∀ x, ((t x).val + (t (J x)).val + δ x) % 2 = 0} % 2 = 1
      ↔ fval J)

/-- Four groups. For every pairing the two sums agree; for a pairing without pairs inside a
group and with exactly one pair between the groups `A` and `C`, and arbitrary prescribed
differences, an odd number of binary words of `bin4` have the prescribed differences. -/
def FourGroupStatement : Prop :=
  (∀ J : Equiv.Perm (Fin 4 × Fin 4), (∀ x, J (J x) = x) → (∀ x, J x ≠ x) →
    Nat.card {t : GWord 4 // t ∈ rain4 ∧ ∀ x, t (J x) = t x} % 2 =
      Nat.card {t : GWord 4 // t ∈ bin4 ∧ ∀ x, t (J x) = t x} % 2) ∧
  ∀ (J : Equiv.Perm (Fin 4 × Fin 4)) (δ : Fin 4 × Fin 4 → ℕ), (∀ x, J (J x) = x) →
    (∀ x, (J x).1 ≠ x.1) → (∀ x, δ (J x) = δ x) → gmult J 0 2 = 1 →
    Nat.card {t : GWord 4 // t ∈ bin4 ∧ ∀ x, ((t x).val + (t (J x)).val + δ x) % 2 = 0} % 2 = 1

/-- **Lemma 3.1 (parity test).** The circuits of `H` are even (`b` is a bipartition). -/
def ParityStatement : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (S : MarkSystem W),
    (∃ b : W → Bool, ∀ w, b (S.next w) ≠ b w) →
    (S.numMarks = 0 ∨ (S.numMarks = 4 ∧ S.Marked ∧ S.Loopless) ∨
      (S.numMarks = 8 ∧ S.Marked ∧ S.Loopless ∧ S.OddPair)) →
    ∃ c, S.IsColouring c

/-! ### From the parity test to a trial -/

/-- For multiplicities with the standing conditions and a traversal `T` of `H`, the paths of
doubled edges pair the vertices of `H`; a path is even when exactly one of its ends is active.
This is a mark system `S`. If the circuits of `H` are even and `S` passes the parity test, the
multiplicities are a sum of four perfect matchings and their complement in `2G` a sum of two. -/
def GenRealStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (m : PEdge n → ℕ), 3 ≤ n → TrialLike π m →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (T : Traversal π m W),
      ∃ S : MarkSystem W, S.next = T.next ∧
        (∀ w, DJoin π m (T.vert w) (T.vert (S.partner w))) ∧
        (∀ w w', w' ≠ w → DJoin π m (T.vert w) (T.vert w') → w' = S.partner w) ∧
        (∀ w, S.even w = true ↔
          ¬ (Active π m (T.vert w) ↔ Active π m (T.vert (S.partner w)))) ∧
        ((∃ b : W → Bool, ∀ w, b (T.next w) ≠ b w) →
          (S.numMarks = 0 ∨ (S.numMarks = 4 ∧ S.Marked ∧ S.Loopless) ∨
            (S.numMarks = 8 ∧ S.Marked ∧ S.Loopless ∧ S.OddPair)) →
          Succeeds π m)

/-- The two-label trial on the local labels `0` and `ℓ` of a frame: the standing conditions,
the vertices of `H`, the active vertices, and the traversal of the single circuit `H` in the
order of `hpos`. -/
def TravStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), n % 2 = 1 → 3 ≤ n → ℓ % 2 = 1 → ℓ < n →
    TrialLike F.π (F.mult ℓ) ∧
    (∀ v, IsH F.π (F.mult ℓ) v ↔ F.onH ℓ v) ∧
    (∀ v, Active F.π (F.mult ℓ) v ↔ ∃ k, v = F.start ℓ k) ∧
    F.hlen ℓ % 2 = 0 ∧
    ∃ T : Traversal F.π (F.mult ℓ) (Fin (F.hlen ℓ)),
      (∀ k : Fin (F.hlen ℓ), (T.next k).val = (k.val + 1) % F.hlen ℓ) ∧
      ∀ k : Fin (F.hlen ℓ), F.hpos ℓ (T.vert k) = k.val

/-! ### Two-label trials in a frame -/

/-- Doubled edges of the two-label trial on the local labels `0, ℓ`: the spokes of the other
labels; the edges `u_{2k} u_{2k+1}` of the block; the edges of the selected arc of `V` at even
distance from `v_0`. -/
def DAdjStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), n % 2 = 1 → ℓ % 2 = 1 → ℓ < n →
    (∀ j : Fin n, j ≠ F.lab 0 → j ≠ F.lab ℓ → DAdj F.π (F.mult ℓ) (false, j) (true, F.π j)) ∧
    (∀ k, 2 * k + 1 ≤ ℓ → DAdj F.π (F.mult ℓ) (F.uv (2 * k)) (F.uv (2 * k + 1))) ∧
    (∀ j : Fin n, 0 < F.D 0 ℓ → (F.fd j : ℤ) < n - F.D 0 ℓ → F.fd j % 2 = 0 →
      DAdj F.π (F.mult ℓ) (true, F.π j) (true, F.π (F.up j))) ∧
    ∀ j : Fin n, F.D 0 ℓ < 0 → (((n - F.fd j) % n : ℕ) : ℤ) < n + F.D 0 ℓ →
      ((n - F.fd j) % n) % 2 = 0 → DAdj F.π (F.mult ℓ) (true, F.π j) (true, F.π (F.dn j))

/-- Lemma 3.1(a) for a two-label trial: each start is joined by doubled edges to another
start. -/
def GenZeroStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), n % 2 = 1 → (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n →
    (∀ k, ∃ k', k' ≠ k ∧ DJoin F.π (F.mult ℓ) (F.start ℓ k) (F.start ℓ k')) →
    Succeeds F.π (F.mult ℓ)

/-- Lemma 3.1(b) for a two-label trial: the starts `c, d` are joined to each other; the starts
`a, b` are joined to the vertices `ma, mb` of `H`, which are not starts; the two pairs of marks
alternate on `H`. -/
def GenTwoStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), n % 2 = 1 → (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n →
    ∀ a b c d : Fin 4, Function.Injective ![a, b, c, d] →
    DJoin F.π (F.mult ℓ) (F.start ℓ c) (F.start ℓ d) →
    ∀ ma mb : Bool × Fin n, DJoin F.π (F.mult ℓ) (F.start ℓ a) ma →
      DJoin F.π (F.mult ℓ) (F.start ℓ b) mb → F.onH ℓ ma → F.onH ℓ mb →
      (∀ k, ma ≠ F.start ℓ k) → (∀ k, mb ≠ F.start ℓ k) →
      Interleave (F.hpos ℓ (F.start ℓ a)) (F.hpos ℓ ma) (F.hpos ℓ (F.start ℓ b)) (F.hpos ℓ mb) →
      Succeeds F.π (F.mult ℓ)

/-- Lemma 3.1(c) for a two-label trial: the start `k` is joined to the vertex `mk k` of `H`,
which is not a start; `o` lists the eight marks in their order on `H`; the word of their
letters passes the test. The letter of the mark `k` is `k % 4` (`X, A, B, Y = 0, 1, 2, 3`). -/
def GenFourStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), n % 2 = 1 → (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n →
    ∀ mk : Fin 4 → Bool × Fin n, (∀ k, DJoin F.π (F.mult ℓ) (F.start ℓ k) (mk k)) →
    (∀ k, F.onH ℓ (mk k)) → (∀ k k', mk k ≠ F.start ℓ k') →
    ∀ o : Fin 8 → Fin 8,
      (∀ k : Fin 7, F.hpos ℓ (F.marks8 ℓ mk (o k.castSucc)) <
        F.hpos ℓ (F.marks8 ℓ mk (o k.succ))) →
      goodWord (List.ofFn fun k ↦ (⟨(o k).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)) = true →
      Succeeds F.π (F.mult ℓ)

/-! ### Four-label trials in a frame -/

/-- Lemma 5.1, the four-label comparison, order `0, 1, 2, 3` on `V`: the gaps `0 → 1` and
`2 → 3` are selected, odd and at least three, the gap `3 → 0` is even. Failure gives `3⁻ ≺ 0⁺`. -/
def FourCmpAStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 5 ≤ n → F.fdn 1 < F.fdn 2 → F.fdn 2 < F.fdn 3 →
    F.fdn 1 % 2 = 1 → 3 ≤ F.fdn 1 → F.fdn 3 % 2 = 1 → (F.fdn 3 - F.fdn 2) % 2 = 1 →
    3 ≤ F.fdn 3 - F.fdn 2 → 3 < F.m 3 ∧ F.m 3 < F.p 0

/-- Lemma 5.1, the four-label comparison, order `0, 3, 1, 2` on `V`: the gaps `3 → 1` and
`2 → 0` are selected, odd and at least three, the gap `0 → 3` is even. Failure gives `3⁺ ≺ 0⁻`. -/
def FourCmpBStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 5 ≤ n → F.fdn 3 < F.fdn 1 → F.fdn 1 < F.fdn 2 →
    F.fdn 3 % 2 = 0 → (F.fdn 1 - F.fdn 3) % 2 = 1 → 3 ≤ F.fdn 1 - F.fdn 3 →
    (n - F.fdn 2) % 2 = 1 → 3 ≤ n - F.fdn 2 → 3 < F.p 3 ∧ F.p 3 < F.m 0

/-- The four-label trial with one circuit (proof of Lemma 5.3(ii)), order `0, 2, 3, 1` on `V`
with `3⁺ = 1`: the gap `0 → 2` is selected, odd and at least three. Failure gives `2⁻ ≺ 0⁺`. -/
def FourChainStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 5 ≤ n → F.fdn 2 < F.fdn 3 → F.fdn 1 = F.fdn 3 + 1 →
    F.fdn 2 % 2 = 1 → 3 ≤ F.fdn 2 → 3 < F.m 2 ∧ F.m 2 < F.p 0

/-! ### Frames -/

/-- The calculus of frames: labels, even displacements, neighbours on `V`, and the change of
frame by a shift, by the change of orientation of `V`, and by reversal. -/
structure FrameApi {n : ℕ} (F : Frame n) : Prop where
  lab_add : ∀ k, F.lab (k + n) = F.lab k
  lab_inj : ∀ j k, F.lab j = F.lab k ↔ j % n = k % n
  num_lab : ∀ k, F.num (F.lab k) = k % n
  num_lt : ∀ j, F.num j < n
  lab_num : ∀ j, F.lab (F.num j) = j
  D_anti : ∀ j k, F.D k j = -F.D j k
  D_mod : ∀ j k j' k', j % n = j' % n → k % n = k' % n → F.D j k = F.D j' k'
  D_even : ∀ j k, F.D j k % 2 = 0
  D_lt : ∀ j k, -(n : ℤ) < F.D j k ∧ F.D j k < n
  D_eq_zero : ∀ j k, F.D j k = 0 ↔ j % n = k % n
  D_chain : ∀ j k l, ∃ q : ℤ, (q = 0 ∨ q = 1 ∨ q = -1) ∧
    F.D j l = F.D j k + F.D k l + 2 * n * q
  p_lt : ∀ k, F.p k < n
  m_lt : ∀ k, F.m k < n
  p_iff : ∀ j k, F.p j = k % n ↔ F.D j k = n - 1
  m_iff : ∀ j k, F.m j = k % n ↔ F.D j k = 1 - n
  p_m : ∀ j k, F.p j = k % n ↔ F.m k = j % n
  p_ne_m : ∀ k, F.p k ≠ F.m k
  p_inj : ∀ j k, F.p j = F.p k → j % n = k % n
  m_inj : ∀ j k, F.m j = F.m k → j % n = k % n
  fdn_zero : F.fdn 0 = 0
  fdn_eq : ∀ k, k % n ≠ 0 → (F.fdn k : ℤ) = if F.D 0 k < 0 then -F.D 0 k else n - F.D 0 k
  fd_lt : ∀ j, F.fd j < n
  fd_inj : ∀ j j', F.fd j = F.fd j' → j = j'
  fd_up : ∀ j, F.fd (F.up j) = (F.fd j + 1) % n
  fd_dn : ∀ j, F.fd (F.dn j) = (F.fd j + (n - 1)) % n
  shift_lab : ∀ s k, (F.shift s).lab k = F.lab (s + k)
  shift_D : ∀ s j k, (F.shift s).D j k = F.D (s + j) (s + k)
  shift_x : ∀ s k, (F.shift s).x k = F.x (s + k)
  shift_p : ∀ s k, (F.shift s).p k = rel n (s % n) (F.p (s + k))
  shift_m : ∀ s k, (F.shift s).m k = rel n (s % n) (F.m (s + k))
  shift_num : ∀ s j, (F.shift s).num j = rel n (s % n) (F.num j)
  shift_fdn : ∀ s k, ((F.shift s).fdn k : ℤ) =
    if (F.shift s).D 0 k = 0 then 0
    else if (F.shift s).D 0 k < 0 then -(F.shift s).D 0 k else n - (F.shift s).D 0 k
  flip_lab : ∀ k, F.flip.lab k = F.lab k
  flip_D : ∀ j k, F.flip.D j k = -F.D j k
  flip_x : ∀ k, F.flip.x k = -F.x k
  flip_p : ∀ k, F.flip.p k = F.m k
  flip_m : ∀ k, F.flip.m k = F.p k
  rev_lab : ∀ ℓ k, k ≤ ℓ → (F.rev ℓ).lab k = F.lab (ℓ - k)
  rev_lab_beyond : ∀ ℓ k, (F.rev ℓ).lab (ℓ + k) = F.lab (k * (n - 1))
  rev_D : ∀ ℓ j k, j ≤ ℓ → k ≤ ℓ → (F.rev ℓ).D j k = F.D (ℓ - k) (ℓ - j)
  rev_x : ∀ ℓ k, k < ℓ → (F.rev ℓ).x k = F.x (ℓ - 1 - k)
  rev_x_beyond : ∀ ℓ k, (F.rev ℓ).x (ℓ + k) = F.x ((k + 1) * (n - 1))
  rev_p : ∀ ℓ k, ℓ < n → k ≤ ℓ → (F.rev ℓ).p k = revnum n ℓ (F.m (ℓ - k))
  rev_m : ∀ ℓ k, ℓ < n → k ≤ ℓ → (F.rev ℓ).m k = revnum n ℓ (F.p (ℓ - k))
  rev_num : ∀ ℓ j, ℓ < n → (F.rev ℓ).num j = revnum n ℓ (F.num j)

/-- The calculus of frames holds for rims of odd length. -/
def FrameStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), n % 2 = 1 → 3 ≤ n → FrameApi F

/-! ### Section 4: the adjacent test and the second marks -/

/-- **Lemma 4.1.** The adjacent test: no common adjacency, and failure of the trial on `0, 1` gives
`1^{-s} ≺ 0^{s}` for `s` the sign of the step. -/
def AdjStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 2 ≤ |F.x 0| ∧ |F.x 0| ≤ (n : ℤ) - 3 ∧
    (0 < F.x 0 → 2 ≤ F.m 1 ∧ F.m 1 < F.p 0) ∧ (F.x 0 < 0 → 2 ≤ F.p 1 ∧ F.p 1 < F.m 0)

/-- **Lemmas 4.2 and 4.3.** The three word tests for the trial on `0, ℓ` when no doubled edge of
`V` joins one of `0, 1, ℓ - 1, ℓ` to another label of the block. The letters `X, A, B, Y` are
`0, 1, 2, 3`; `o` lists the exterior second marks in their order on the exterior. -/
def TableStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), Hyp F → (ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n → F.NoDbl ℓ →
    (F.Xext ℓ ∨ F.Yext ℓ) ∧
    (¬ F.Xext ℓ → F.Yext ℓ → ∀ o : Fin 3 → Fin 3,
      (∀ k : Fin 2, (![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) (o k.castSucc) <
        (![F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 3 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 0, 2, 3] ++ List.ofFn fun k ↦ (![1, 2, 3] : Fin 3 → Fin 4) (o k)) =
        false) ∧
    (F.Xext ℓ → ¬ F.Yext ℓ → ∀ o : Fin 3 → Fin 3,
      (∀ k : Fin 2, (![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) (o k.castSucc) <
        (![F.mX, F.mA ℓ, F.mB ℓ] : Fin 3 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 3, 2, 3] ++ List.ofFn fun k ↦ (![0, 1, 2] : Fin 3 → Fin 4) (o k)) =
        false) ∧
    (F.Xext ℓ → F.Yext ℓ → ∀ o : Fin 4 → Fin 4,
      (∀ k : Fin 3, (![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) (o k.castSucc) <
        (![F.mX, F.mA ℓ, F.mB ℓ, F.mY ℓ] : Fin 4 → ℕ) (o k.succ)) →
      goodWord ([0, 1, 2, 3] ++ List.ofFn fun k ↦ o k) = false)

/-- **Lemma 4.3(ii).** The second word test: with one fixed second mark, the other comparison
must fail. -/
def TestTwoStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), Hyp F → (ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n → F.NoDbl ℓ →
    (¬ F.Xext ℓ → F.mY ℓ < F.mB ℓ) ∧ (¬ F.Yext ℓ → F.mA ℓ < F.mX)

/-- **Lemma 4.3(iii).** The forced order `X ≺ A ≺ B ≺ Y`. -/
def ForcedStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), Hyp F → (ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n → F.NoDbl ℓ →
    F.Xext ℓ → F.Yext ℓ → F.mX < F.mA ℓ → F.mB ℓ < F.mY ℓ → F.mA ℓ < F.mB ℓ

/-- **Lemma 4.5 (the inequalities for a clean trial).** -/
def RulesStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), Hyp F → (ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n → F.NoDbl ℓ →
    Rules n (F.x 0) (F.D 1 (ℓ - 1)) (F.x (ℓ - 1))

/-- **Lemma 4.6.** The first exterior mark: if the full displacement and the first step have the
same sign, the second mark of `B` is not the first of the exterior marks. -/
def FirstStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), Hyp F → (ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n → F.NoDbl ℓ →
    (0 < F.D 0 ℓ ↔ 0 < F.x 0) →
    ¬ (F.mB ℓ < F.mA ℓ ∧ (F.Xext ℓ → F.mB ℓ < F.mX) ∧ (F.Yext ℓ → F.mB ℓ < F.mY ℓ))

/-- **Lemma 4.7(i).** Direct contacts: if `0` and `ℓ` are adjacent on `V`, the label `1` comes
before `ℓ - 1` on the unselected arc from `0` to `ℓ`. -/
def DirectStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n) (ℓ : ℕ), Hyp F → (ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) → ℓ < n →
    (F.p 0 = ℓ → F.fdn (ℓ - 1) < F.fdn 1) ∧ (F.m 0 = ℓ → F.fdn 1 < F.fdn (ℓ - 1))

/-! ### Section 5: three consecutive steps -/

/-- **Lemma 5.2 (three steps)** and the contacts at distances two and three. -/
def ThreeStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    (0 < F.x 0 → 0 < F.x 1 → 0 < F.x 2 →
      (n < F.x 0 + F.x 1 ∨ n < F.x 1 + F.x 2) ∧ n < F.x 0 + F.x 1 + F.x 2 ∧
        F.x 0 + F.x 1 + F.x 2 < 2 * n) ∧
    (0 < F.x 0 → 0 < F.x 1 → F.x 2 < 0 → F.x 0 + F.x 1 < n) ∧
    (0 < F.x 0 → F.x 1 < 0 → 0 < F.x 2 →
      F.x 0 + F.x 2 < -F.x 1 ∨ (F.x 0 + F.x 1 + F.x 2 = n + 1 ∧ F.m 0 = 3)) ∧
    (F.m 0 = 2 → 0 < F.x 0 ∧ 0 < F.x 1 ∧ F.x 0 + F.x 1 = n + 1) ∧
    (F.m 0 = 3 → 0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 0 + F.x 1 + F.x 2 = n + 1)

/-- **Lemma 5.3 (comparisons across a large pair).** -/
def SsStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 0 < F.x 0 → 0 < F.x 1 → 0 < F.x 2 →
    (n < F.x 0 + F.x 1 → n < F.x 1 + F.x 2 →
      ¬ (F.m 0 = 2 ∧ F.m 1 = 3) ∧
      (F.m 0 ≠ 2 → F.m 1 ≠ 3 → 3 < F.p 3 ∧ F.p 3 < F.m 0) ∧
      (F.m 0 = 2 → 3 < F.p 3 ∧ F.p 3 < F.m 1) ∧
      (F.m 1 = 3 → 3 < F.p 2 ∧ F.p 2 < F.m 0)) ∧
    (F.x 0 + F.x 1 < n → F.m 1 = 3 → 3 < F.m 2 ∧ F.m 2 < F.p 0)

/-- **Lemma 5.4.** The rims have length at least nine. -/
def SmallStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 9 ≤ n

/-- **Lemma 5.5 (contacts at distance four).** -/
def FourContactStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → F.m 0 = 4 →
    0 < F.x 0 ∧ F.x 1 < 0 ∧ F.x 2 < 0 ∧ 0 < F.x 3 ∧ F.x 0 + F.x 1 + F.x 2 + F.x 3 = n + 1

/-! ### Section 6: runs -/

/-- **Lemma 6.1 (five steps of one sign).** -/
def FivePlusStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 0 < F.x 0 → 0 < F.x 1 → 0 < F.x 2 → 0 < F.x 3 → 0 < F.x 4 →
    F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 < 2 * n ∧ F.x 0 + F.x 1 < n ∧ n < F.x 1 + F.x 2 ∧
      n < F.x 2 + F.x 3 ∧ F.x 3 + F.x 4 < n

/-- **Lemma 6.2.** No six consecutive steps of one sign; a run begins with a small pair; no run of
three. -/
def RunsStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    ¬ (0 < F.x 0 ∧ 0 < F.x 1 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ 0 < F.x 4 ∧ 0 < F.x 5) ∧
    (F.x 0 < 0 → 0 < F.x 1 → 0 < F.x 2 → F.x 1 + F.x 2 < n) ∧
    ¬ (F.x 0 < 0 ∧ 0 < F.x 1 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ F.x 4 < 0)

/-- **Lemma 6.3 (no run of five).** -/
def RunFiveStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    ¬ (F.x 0 < 0 ∧ 0 < F.x 1 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ 0 < F.x 4 ∧ 0 < F.x 5 ∧ F.x 6 < 0)

/-! ### Section 7: five consecutive steps -/

/-- **Lemma 7.1 (five steps with contacts).** The rule table holds for five steps unless `05`
is a contact; a contact `0⁻ = 5` has one of three forms. -/
def FiveStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    (F.p 0 ≠ 5 → F.m 0 ≠ 5 → Rules n (F.x 0) (F.D 1 4) (F.x 4)) ∧
    (F.m 0 = 5 →
      (0 < F.x 0 ∧ 0 < F.x 4 ∧ F.D 1 4 < 0 ∧ F.x 0 + F.D 1 4 + F.x 4 = n + 1) ∨
      (F.x 0 < 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ 0 < F.x 4 ∧
        -F.x 1 - F.x 3 - F.x 2 = n + 1 ∧ F.x 4 = -F.x 0 + 2) ∨
      (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ F.x 4 < 0 ∧
        -F.x 1 - F.x 3 - F.x 2 = n + 1 ∧ F.x 0 = -F.x 4 + 2))

/-! ### Section 8: runs of four -/

/-- **Lemma 8.1 (neighbours of a low).** A low does not border a doublet; three consecutive
singletons are not low, high, low. -/
def LowStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    ¬ (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ F.x 4 < 0 ∧
        F.x 0 + F.x 1 + F.x 2 = n + 1) ∧
    ¬ (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ 0 < F.x 4 ∧
        F.x 0 + F.x 1 + F.x 2 = n + 1 ∧ F.x 2 + F.x 3 + F.x 4 = n + 1)

/-- **Lemma 8.2 (flanks of a run of four).** -/
def FlankStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    (F.x 0 < 0 → 0 < F.x 1 → 0 < F.x 2 → 0 < F.x 3 → 0 < F.x 4 → F.x 5 < 0 →
      3 ≤ F.x 2 + F.x 3 - n ∧ -F.x 0 < F.x 1 + (F.x 2 + F.x 3 - n) ∧
        -F.x 5 < F.x 4 + (F.x 2 + F.x 3 - n)) ∧
    ¬ (F.x 0 < 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ 0 < F.x 4 ∧ 0 < F.x 5 ∧ F.x 6 < 0) ∧
    F.m 0 ≠ 2 ∧ F.p 0 ≠ 2

/-- **Lemma 8.3**, first and third lines of (17): two comparisons from the three-step trials. -/
def OuterStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    (0 < F.x 0 → 0 < F.x 1 → 0 < F.x 2 → n < F.x 0 + F.x 1 → F.x 1 + F.x 2 < n →
      3 < F.p 2 ∧ F.p 2 < F.p 3) ∧
    (F.x 0 < 0 → 0 < F.x 1 → 0 < F.x 2 → -F.x 0 < F.x 1 → F.x 1 + F.x 2 < n →
      3 < F.p 0 ∧ F.p 0 < F.p 1)

/-- **Lemma 8.4.** A low does not precede a run of four. -/
def NoLowFourStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    ¬ (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ 0 < F.x 4 ∧ 0 < F.x 5 ∧
        F.x 0 + F.x 1 + F.x 2 = n + 1)

/-- **Lemma 8.5.** No run of four: no three consecutive steps have the same sign. -/
def NoFourStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → ¬ (0 < F.x 0 ∧ 0 < F.x 1 ∧ 0 < F.x 2)

/-! ### Section 9: doublets and singletons -/

/-- **Lemma 9.1.** The comparison for three steps `s, -u, -v` with `s > u + v`. -/
def ShortFirstStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 0 < F.x 0 → F.x 1 < 0 → F.x 2 < 0 → -F.x 1 - F.x 2 < F.x 0 →
    3 < F.m 3 ∧ ((3 < F.m 1 ∧ F.m 1 < F.m 3) ∨ (3 < F.m 2 ∧ F.m 2 < F.m 3))

/-- **Lemma 9.2 (two adjacent doublets).** -/
def DoubletsStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → F.x 0 < 0 → 0 < F.x 1 → 0 < F.x 2 → F.x 3 < 0 → F.x 4 < 0 →
    0 < F.x 5 →
    F.x 1 + F.x 2 ≠ -F.x 3 - F.x 4 ∧
    (-F.x 3 - F.x 4 < F.x 1 + F.x 2 →
      -F.x 0 - F.x 3 < F.x 1 + F.x 2 ∧
      ((-F.x 3 - F.x 4 < F.x 2 ∧ n - F.x 3 - F.x 4 < F.x 2 + F.x 5) ∨
        (F.x 2 < -F.x 3 - F.x 4 ∧ F.x 1 + F.x 2 + F.x 5 = n + 1 - F.x 3 - F.x 4 ∧ F.m 1 = 6)))

/-- **Lemma 9.3.** No contact at distance five; the rule table holds for five steps. -/
def NoFiveStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    F.m 0 ≠ 5 ∧ F.p 0 ≠ 5 ∧ Rules n (F.x 0) (F.D 1 4) (F.x 4)

/-- **Lemma 9.4(ii).** The smaller of two adjacent doublets has doublets on both sides. -/
def SmallerDoubletStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → F.x 0 < 0 → 0 < F.x 1 → 0 < F.x 2 → F.x 3 < 0 → F.x 4 < 0 →
    0 < F.x 5 → -F.x 3 - F.x 4 < F.x 1 + F.x 2 → 0 < F.x 6

/-- **Lemma 9.4(i).** A singleton between two doublets exceeds each doublet plus the near
step of the other. -/
def PeakStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → 0 < F.x 0 → 0 < F.x 1 → F.x 2 < 0 → 0 < F.x 3 → 0 < F.x 4 →
    F.x 0 + F.x 1 + F.x 3 < -F.x 2 ∧ F.x 1 + F.x 3 + F.x 4 < -F.x 2

/-! ### Section 10: the end of the proof -/

/-- **Lemma 10.1.** No low singleton. -/
def NoLowStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F →
    ¬ (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 0 + F.x 1 + F.x 2 = n + 1)

/-- Lemma 10.2 and the final argument: the standing hypothesis never holds. -/
def EndStatement : Prop :=
  ∀ (n : ℕ) (F : Frame n), Hyp F → False

end BergeFulkersonPermutation
end GraphPuzzles
