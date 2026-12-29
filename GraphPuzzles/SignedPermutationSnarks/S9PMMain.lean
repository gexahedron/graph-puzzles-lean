module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 9.6: the bits of a perfect matching of a test graph

`path_main` treats one path; `s9MatchBitsStatement` combines the paths at a spoke path.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9PM

open TestGraph

variable {ι : Type} [DecidableEq ι]

/-! ## The `1`-ends -/

/-- The vertices that carry the `1`-ends of one path. -/
def onesP (mk : ι → TV ι) (l : List ι) (g g' : Bool) : List (TV ι) :=
  ((endPair mk l g g').filter fun x ↦ x.2).map Prod.fst

omit [DecidableEq ι] in
theorem mem_onesP {mk : ι → TV ι} {l : List ι} {g g' : Bool} {x : TV ι} :
    x ∈ onesP mk l g g' ↔ (∃ i, l[0]? = some i ∧ x = mk i ∧ g = true) ∨
      ∃ i, l[l.length - 1]? = some i ∧ x = mk i ∧ g' = true := by
  rw [← List.head?_eq_getElem?, ← List.getLast?_eq_getElem?]
  rcases l with _ | ⟨a, l⟩
  · simp [onesP, endPair]
  · obtain ⟨b, hb⟩ : ∃ b, (a :: l).getLast? = some b := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    cases g <;> cases g' <;> simp [onesP, endPair, hb]

omit [DecidableEq ι] in
theorem onesP_nodup {mk : ι → TV ι} {l : List ι} {g g' : Bool} (h : (onesP mk l g g').Nodup)
    {i : ι} (h0 : l[0]? = some i) (h1 : l[l.length - 1]? = some i) : ¬ (g = true ∧ g' = true) := by
  rintro ⟨rfl, rfl⟩
  rw [← List.head?_eq_getElem?] at h0
  rw [← List.getLast?_eq_getElem?] at h1
  simp [onesP, endPair, h0, h1] at h

omit [DecidableEq ι] in
theorem ones_eq (Θ : TestGraph ι) : Θ.ones =
    (if Θ.hasZ then [] else onesP .u Θ.A Θ.a Θ.a') ++ onesP .v Θ.E Θ.e Θ.e' ++
      onesP .v Θ.F Θ.f Θ.f' := by
  unfold TestGraph.ones TestGraph.ends onesP
  cases Θ.hasZ <;> simp

/-! ## One path -/

theorem pathBit_mid (Θ : TestGraph ι) (f : TV ι → TV ι) (mk : ι → TV ι) (l : List ι) (g g' : Bool)
    {j : ℕ} {i i' : ι} (h : l[j]? = some i) (h' : l[j + 1]? = some i') :
    Θ.pathBit f mk l g g' (j + 1) = true ↔ mk i ∉ Θ.Q ∧ f (mk i) = mk i' := by
  have hj : j + 1 < l.length := (List.getElem?_eq_some_iff.1 h').1
  have h1 : j + 1 ≠ l.length := by omega
  simp [pathBit, h1, h, h']

/-- The bits at the vertex at position `j` of a path. -/
theorem path_main (Θ : TestGraph ι) (f : TV ι → TV ι) (mk : ι → TV ι) (l : List ι) (g g' : Bool)
    (hl : l.Nodup) (hmk : Function.Injective mk) (hz : ∀ i, mk i ≠ .z)
    (inv : ∀ i ∈ l, mk i ∉ Θ.Q → f (mk i) ∉ Θ.Q ∧ f (f (mk i)) = mk i)
    (hQ : ∀ j i, l[j]? = some i → mk i ∈ Θ.Q →
      ((j = 0 ∧ g = true) ∨ (j + 1 = l.length ∧ g' = true)) ∧
        ¬ ((j = 0 ∧ g = true) ∧ (j + 1 = l.length ∧ g' = true)))
    (hN : ∀ j i, l[j]? = some i → mk i ∉ Θ.Q →
      (j = 0 → (g = true ↔ f (mk i) = .z)) ∧ (j + 1 = l.length → (g' = true ↔ f (mk i) = .z)) ∧
        ¬ (j = 0 ∧ j + 1 = l.length ∧ f (mk i) = .z))
    {j : ℕ} {i : ι} (h : l[j]? = some i) :
    ¬ (Θ.pathBit f mk l g g' j = true ∧ Θ.pathBit f mk l g g' (j + 1) = true) ∧
      ((mk i ∈ Θ.Q ∨ (∃ i', (Consec l i i' ∨ Consec l i' i) ∧ f (mk i) = mk i') ∨
          (f (mk i) = .z ∧ (j = 0 ∨ j + 1 = l.length))) →
        (Θ.pathBit f mk l g g' j != Θ.pathBit f mk l g g' (j + 1)) = true) ∧
      ((Θ.pathBit f mk l g g' j != Θ.pathBit f mk l g g' (j + 1)) = true →
        mk i ∈ Θ.Q ∨ (∃ i', f (mk i) = mk i') ∨ f (mk i) = .z) := by
  have hj : j < l.length := (List.getElem?_eq_some_iff.1 h).1
  have pos : ∀ {a b : ℕ} {x : ι}, l[a]? = some x → l[b]? = some x → a = b := by
    intro a b x ha hb
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 ha).1 hl).1 (ha.trans hb.symm)
  -- the left bit
  have L : Θ.pathBit f mk l g g' j = true ↔ (j = 0 ∧ g = true) ∨
      (mk i ∉ Θ.Q ∧ ∃ k i', k + 1 = j ∧ l[k]? = some i' ∧ f (mk i) = mk i') := by
    rcases j with _ | k
    · simp [pathBit]
    · have hk : k < l.length := by omega
      have h' : l[k]? = some l[k] := List.getElem?_eq_getElem hk
      rw [pathBit_mid Θ f mk l g g' h' h]
      constructor
      · rintro ⟨a, b⟩
        have := inv _ (List.getElem_mem hk) a
        rw [b] at this
        exact Or.inr ⟨this.1, k, _, rfl, h', this.2⟩
      · rintro (⟨a, -⟩ | ⟨a, k', i', e, b, c⟩)
        · omega
        · obtain rfl : k' = k := by omega
          obtain rfl : l[k'] = i' := Option.some.inj (h'.symm.trans b)
          have := inv _ (List.mem_of_getElem? h) a
          rw [c] at this
          exact this
  have R : Θ.pathBit f mk l g g' (j + 1) = true ↔ (j + 1 = l.length ∧ g' = true) ∨
      (mk i ∉ Θ.Q ∧ ∃ i', l[j + 1]? = some i' ∧ f (mk i) = mk i') := by
    by_cases e : j + 1 = l.length
    · have : l[j + 1]? = none := List.getElem?_eq_none (by omega)
      have e0 : l.length ≠ 0 := by omega
      simp [pathBit, e, e0]
    · have hk : j + 1 < l.length := by omega
      have h' : l[j + 1]? = some l[j + 1] := List.getElem?_eq_getElem hk
      rw [pathBit_mid Θ f mk l g g' h h', h']
      simp [e]
  have X : ∀ a b : Bool, (a != b) = true ↔ ((a = true ∨ b = true) ∧ ¬ (a = true ∧ b = true)) := by
    decide
  rw [X, L, R]
  by_cases q : mk i ∈ Θ.Q
  · have := hQ j i h q
    simp only [q, not_true_eq_false, false_and, or_false, true_or, forall_const, implies_true,
      and_true]
    exact ⟨this.2, this⟩
  · obtain ⟨n0, n1, n2⟩ := hN j i h q
    have no : ¬ (((j = 0 ∧ g = true) ∨
        (mk i ∉ Θ.Q ∧ ∃ k i', k + 1 = j ∧ l[k]? = some i' ∧ f (mk i) = mk i')) ∧
        ((j + 1 = l.length ∧ g' = true) ∨
          (mk i ∉ Θ.Q ∧ ∃ i', l[j + 1]? = some i' ∧ f (mk i) = mk i'))) := by
      rintro ⟨⟨a, b⟩ | ⟨-, k, i', a, b, c⟩, ⟨a', b'⟩ | ⟨-, i'', b', c'⟩⟩
      · exact n2 ⟨a, a', (n0 a).1 b⟩
      · exact hz _ (c'.symm.trans ((n0 a).1 b))
      · exact hz _ (c.symm.trans ((n1 a').1 b'))
      · obtain rfl := hmk (c.symm.trans c')
        have := pos b b'
        omega
    refine ⟨no, fun H ↦ ⟨?_, no⟩, ?_⟩
    · rcases H with H | ⟨i', H | H, c⟩ | ⟨H, a | a⟩
      · exact absurd H q
      · obtain ⟨k, a, b⟩ := H
        obtain rfl := pos a h
        exact Or.inr (Or.inr ⟨q, i', b, c⟩)
      · obtain ⟨k, a, b⟩ := H
        exact Or.inl (Or.inr ⟨q, k, i', pos b h, a, c⟩)
      · exact Or.inl (Or.inl ⟨a, (n0 a).2 H⟩)
      · exact Or.inr (Or.inl ⟨a, (n1 a).2 H⟩)
    · rintro ⟨(⟨a, b⟩ | ⟨-, k, i', a, b, c⟩) | (⟨a, b⟩ | ⟨-, i', b, c⟩), -⟩
      · exact Or.inr (Or.inr ((n0 a).1 b))
      · exact Or.inr (Or.inl ⟨i', c⟩)
      · exact Or.inr (Or.inr ((n1 a).1 b))
      · exact Or.inr (Or.inl ⟨i', c⟩)

/-- The hypotheses `hQ`, `hN` of `path_main` for a path whose two ends have prescribed bits. -/
theorem prescribed (Θ : TestGraph ι) (f : TV ι → TV ι) (mk : ι → TV ι) (l : List ι) (g g' : Bool)
    (hl : l.Nodup) (hmk : Function.Injective mk)
    (hf : ∀ i ∈ l, mk i ∉ Θ.Q → f (mk i) ≠ .z) (hn : (onesP mk l g g').Nodup)
    (hq : ∀ i ∈ l, mk i ∈ Θ.Q ↔ mk i ∈ onesP mk l g g') :
    (∀ j i, l[j]? = some i → mk i ∈ Θ.Q →
      ((j = 0 ∧ g = true) ∨ (j + 1 = l.length ∧ g' = true)) ∧
        ¬ ((j = 0 ∧ g = true) ∧ (j + 1 = l.length ∧ g' = true))) ∧
    (∀ j i, l[j]? = some i → mk i ∉ Θ.Q →
      (j = 0 → (g = true ↔ f (mk i) = .z)) ∧ (j + 1 = l.length → (g' = true ↔ f (mk i) = .z)) ∧
        ¬ (j = 0 ∧ j + 1 = l.length ∧ f (mk i) = .z)) := by
  have pos : ∀ {a b : ℕ} {x : ι}, l[a]? = some x → l[b]? = some x → a = b := by
    intro a b x ha hb
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 ha).1 hl).1 (ha.trans hb.symm)
  refine ⟨fun j i h q ↦ ⟨?_, ?_⟩, fun j i h q ↦ ?_⟩
  · have hj : j < l.length := (List.getElem?_eq_some_iff.1 h).1
    rw [hq i (List.mem_of_getElem? h), mem_onesP] at q
    rcases q with ⟨i', a, b, c⟩ | ⟨i', a, b, c⟩
    · obtain rfl := hmk b
      exact Or.inl ⟨pos h a, c⟩
    · obtain rfl := hmk b
      have := pos h a
      exact Or.inr ⟨by omega, c⟩
  · rintro ⟨⟨rfl, a⟩, b, c⟩
    have h1 : l[l.length - 1]? = some i := by rw [← b]; exact h
    exact onesP_nodup hn h h1 ⟨a, c⟩
  · have z := hf i (List.mem_of_getElem? h) q
    rw [hq i (List.mem_of_getElem? h), mem_onesP] at q
    refine ⟨?_, ?_, fun a ↦ z a.2.2⟩
    · rintro rfl
      exact ⟨fun a ↦ absurd (Or.inl ⟨i, h, rfl, a⟩) q, fun a ↦ absurd a z⟩
    · intro b
      have h1 : l[l.length - 1]? = some i := by rw [← b]; exact h
      exact ⟨fun a ↦ absurd (Or.inr ⟨i, h1, rfl, a⟩) q, fun a ↦ absurd a z⟩

/-! ## Adjacency -/

theorem adj_u {Θ : TestGraph ι} {i : ι} {y : TV ι} (h : Θ.Adj (.u i) y) :
    (∃ i', y = .u i' ∧ (Consec Θ.A i i' ∨ Consec Θ.A i' i)) ∨ (y = .v i ∧ Θ.t i = false) ∨
      (y = .w i ∧ Θ.t i = true) ∨
      (y = .z ∧ Θ.hasZ = true ∧ (Θ.A.head? = some i ∨ Θ.A.getLast? = some i)) := by
  classical
  rcases y with i' | i' | i' | _ <;> simp only [Adj, arcW] at h <;> split_ifs at h <;>
    first | (simp_all; done) | grind

theorem adj_v {Θ : TestGraph ι} {i : ι} {y : TV ι} (h : Θ.Adj (.v i) y) :
    (∃ i', y = .v i' ∧ ((Consec Θ.E i i' ∨ Consec Θ.F i i') ∨
      (Consec Θ.E i' i ∨ Consec Θ.F i' i))) ∨ (y = .u i ∧ Θ.t i = false) ∨
      (y = .w i ∧ Θ.t i = true) := by
  classical
  rcases y with i' | i' | i' | _ <;> simp only [Adj, arcW] at h <;> (try split_ifs at h) <;>
    first | (simp_all; done) | grind

theorem adj_w {Θ : TestGraph ι} {i : ι} {y : TV ι} (h : Θ.Adj (.w i) y) :
    y = .u i ∨ y = .v i := by
  classical
  rcases y with i' | i' | i' | _ <;> simp only [Adj, arcW] at h <;> (try split_ifs at h) <;>
    simp_all

theorem adj_z {Θ : TestGraph ι} {y : TV ι} (h : Θ.Adj .z y) :
    ∃ i, y = .u i ∧ (Θ.A.head? = some i ∨ Θ.A.getLast? = some i) := by
  classical
  rcases y with i' | i' | i' | _ <;> simp only [Adj, arcW] at h <;> (try split_ifs at h) <;>
    simp_all

omit [DecidableEq ι] in
theorem consec_mem {l : List ι} {i i' : ι} (h : Consec l i i') : i ∈ l ∧ i' ∈ l := by
  obtain ⟨j, a, b⟩ := h
  exact ⟨List.mem_of_getElem? a, List.mem_of_getElem? b⟩

/-! ## A spoke path -/

/-- The parity at the spoke path of `i`; `x` and `y` are the sums of the two bits at `u_i` and at
`v_i`. -/
theorem spoke (Θ : TestGraph ι) (f : TV ι → TV ι) (hf : Θ.IsPM f) {i : ι} (hi : i ∈ Θ.A)
    (hw : TV.w i ∉ Θ.Q) {x y : Bool}
    (hx : x = true ↔ TV.u i ∈ Θ.Q ∨ (∃ i', f (.u i) = .u i') ∨ f (.u i) = .z)
    (hy : y = true ↔ TV.v i ∈ Θ.Q ∨ ∃ i', f (.v i) = .v i') : (x != y) = Θ.t i := by
  have mu : TV.u i ∈ Θ.verts := by simp [verts, hi]
  have mv : TV.v i ∈ Θ.verts := by simp [verts, hi]
  have U := fun q : TV.u i ∉ Θ.Q ↦ hf _ (Finset.mem_sdiff.2 ⟨mu, q⟩)
  have V := fun q : TV.v i ∉ Θ.Q ↦ hf _ (Finset.mem_sdiff.2 ⟨mv, q⟩)
  have cu : x = false ↔ TV.u i ∉ Θ.Q ∧ ((f (.u i) = .v i ∧ Θ.t i = false) ∨
      (f (.u i) = .w i ∧ Θ.t i = true)) := by
    rw [← Bool.not_eq_true, hx]
    constructor
    · intro h
      push Not at h
      refine ⟨h.1, ?_⟩
      rcases adj_u (U h.1).2.1 with ⟨i', a, -⟩ | a | a | a
      · exact absurd a (h.2.1 i')
      · exact Or.inl a
      · exact Or.inr a
      · exact absurd a.1 h.2.2
    · rintro ⟨q, ⟨a, -⟩ | ⟨a, -⟩⟩ <;> simp [q, a]
  have cv : y = false ↔ TV.v i ∉ Θ.Q ∧ ((f (.v i) = .u i ∧ Θ.t i = false) ∨
      (f (.v i) = .w i ∧ Θ.t i = true)) := by
    rw [← Bool.not_eq_true, hy]
    constructor
    · intro h
      push Not at h
      refine ⟨h.1, ?_⟩
      rcases adj_v (V h.1).2.1 with ⟨i', a, -⟩ | a | a
      · exact absurd a (h.2 i')
      · exact Or.inl a
      · exact Or.inr a
    · rintro ⟨q, ⟨a, -⟩ | ⟨a, -⟩⟩ <;> simp [q, a]
  cases ht : Θ.t i
  · simp only [ht, and_true, Bool.false_eq_true, and_false, or_false] at cu cv
    have key : x = false ↔ y = false := by
      rw [cu, cv]
      constructor
      · rintro ⟨q, a⟩
        have := U q
        rw [a] at this
        exact ⟨(Finset.mem_sdiff.1 this.1).2, this.2.2⟩
      · rintro ⟨q, a⟩
        have := V q
        rw [a] at this
        exact ⟨(Finset.mem_sdiff.1 this.1).2, this.2.2⟩
    revert key
    cases x <;> cases y <;> simp
  · simp only [ht, and_true, Bool.true_eq_false, and_false, false_or] at cu cv
    have mw : TV.w i ∈ Θ.verts := by simp [verts, hi, ht]
    have W := hf _ (Finset.mem_sdiff.2 ⟨mw, hw⟩)
    have key : x = false ↔ ¬ y = false := by
      rw [cu, cv]
      rcases adj_w W.2.1 with a | a
      · rw [a] at W
        refine iff_of_true ⟨(Finset.mem_sdiff.1 W.1).2, W.2.2⟩ ?_
        rintro ⟨q, b⟩
        have := (V q).2.2
        rw [b, a] at this
        cases this
      · rw [a] at W
        refine iff_of_false ?_ (not_not.2 ⟨(Finset.mem_sdiff.1 W.1).2, W.2.2⟩)
        rintro ⟨q, b⟩
        have := (U q).2.2
        rw [b, a] at this
        cases this
    revert key
    cases x <;> cases y <;> simp

/-! ## The lemma -/

/-- **Lemma 9.6.** -/
theorem s9MatchBitsStatement : S9MatchBitsStatement := by
  intro ι _ Θ f hV hC hf
  have uinj : Function.Injective (TV.u : ι → TV ι) := fun _ _ h ↦ TV.u.inj h
  have vinj : Function.Injective (TV.v : ι → TV ι) := fun _ _ h ↦ TV.v.inj h
  have hEF : (Θ.E ++ Θ.F).Nodup := hV.perm.nodup_iff.2 hV.nodup
  obtain ⟨hE, hF, hdis⟩ := List.nodup_append'.1 hEF
  have memE : ∀ i ∈ Θ.E, i ∈ Θ.A := fun i h ↦ hV.perm.subset (List.mem_append_left _ h)
  have memF : ∀ i ∈ Θ.F, i ∈ Θ.A := fun i h ↦ hV.perm.subset (List.mem_append_right _ h)
  have mu : ∀ i ∈ Θ.A, TV.u i ∈ Θ.verts := fun i hi ↦ by simp [verts, hi]
  have mv : ∀ i ∈ Θ.A, TV.v i ∈ Θ.verts := fun i hi ↦ by simp [verts, hi]
  have pm : ∀ x ∈ Θ.verts, x ∉ Θ.Q → f x ∈ Θ.verts ∧ f x ∉ Θ.Q ∧ Θ.Adj x (f x) ∧ f (f x) = x := by
    intro x a b
    obtain ⟨c, d, e⟩ := hf x (Finset.mem_sdiff.2 ⟨a, b⟩)
    exact ⟨(Finset.mem_sdiff.1 c).1, (Finset.mem_sdiff.1 c).2, d, e⟩
  -- the set `Q`
  have hC' : Θ.ones.Nodup := not_not.1 hC
  rw [ones_eq, List.nodup_append', List.nodup_append'] at hC'
  obtain ⟨⟨nA, nE, -⟩, nF, -⟩ := hC'
  have memQ : ∀ x, x ∈ Θ.Q ↔ (Θ.hasZ = false ∧ x ∈ onesP .u Θ.A Θ.a Θ.a') ∨
      x ∈ onesP .v Θ.E Θ.e Θ.e' ∨ x ∈ onesP .v Θ.F Θ.f Θ.f' := by
    intro x
    rw [Q, List.mem_toFinset, ones_eq]
    cases Θ.hasZ <;> simp
  have lab : ∀ {mk : ι → TV ι} {l : List ι} {g g' : Bool} {x : TV ι}, x ∈ onesP mk l g g' →
      ∃ i ∈ l, x = mk i := by
    intro mk l g g' x h
    rcases mem_onesP.1 h with ⟨i, a, b, -⟩ | ⟨i, a, b, -⟩ <;> exact ⟨i, List.mem_of_getElem? a, b⟩
  have wQ : ∀ i, TV.w i ∉ Θ.Q := by
    intro i h
    rcases (memQ _).1 h with ⟨-, h⟩ | h | h <;> obtain ⟨_, -, h⟩ := lab h <;> cases h
  have zQ : TV.z ∉ Θ.Q := by
    intro h
    rcases (memQ _).1 h with ⟨-, h⟩ | h | h <;> obtain ⟨_, -, h⟩ := lab h <;> cases h
  have qu : ∀ i, TV.u i ∈ Θ.Q ↔ Θ.hasZ = false ∧ TV.u i ∈ onesP .u Θ.A Θ.a Θ.a' := by
    intro i
    rw [memQ]
    refine or_iff_left ?_
    rintro (h | h) <;> obtain ⟨_, -, h⟩ := lab h <;> cases h
  have qE : ∀ i ∈ Θ.E, TV.v i ∈ Θ.Q ↔ TV.v i ∈ onesP .v Θ.E Θ.e Θ.e' := by
    intro i hi
    rw [memQ]
    constructor
    · rintro (⟨-, h⟩ | h | h)
      · obtain ⟨_, -, h⟩ := lab h
        cases h
      · exact h
      · obtain ⟨_, a, h⟩ := lab h
        obtain rfl := vinj h
        exact absurd a (hdis hi)
    · exact fun h ↦ Or.inr (Or.inl h)
  have qF : ∀ i ∈ Θ.F, TV.v i ∈ Θ.Q ↔ TV.v i ∈ onesP .v Θ.F Θ.f Θ.f' := by
    intro i hi
    rw [memQ]
    constructor
    · rintro (⟨-, h⟩ | h | h)
      · obtain ⟨_, -, h⟩ := lab h
        cases h
      · obtain ⟨_, a, h⟩ := lab h
        obtain rfl := vinj h
        exact absurd hi (hdis a)
      · exact h
    · exact fun h ↦ Or.inr (Or.inr h)
  have vz : ∀ i ∈ Θ.A, TV.v i ∉ Θ.Q → f (.v i) ≠ .z := by
    intro i hi q h
    have := (pm _ (mv i hi) q).2.2.1
    rw [h] at this
    rcases adj_v this with ⟨_, a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> cases a
  -- the vertex `z`
  have zfact : Θ.hasZ = true → ∃ p q, Θ.A[0]? = some p ∧ Θ.A[Θ.A.length - 1]? = some q ∧ p ≠ q ∧
      (f .z = .u p ∨ f .z = .u q) ∧ f (f .z) = .z := by
    intro z
    have two := hV.two
    have a0 : 0 < Θ.A.length := by omega
    have a1 : Θ.A.length - 1 < Θ.A.length := by omega
    have := pm .z (by simp [verts, z]) zQ
    refine ⟨Θ.A[0], Θ.A[Θ.A.length - 1], List.getElem?_eq_getElem a0, List.getElem?_eq_getElem a1,
      ?_, ?_, this.2.2.2⟩
    · intro h
      have := (hV.nodup.getElem_inj_iff).1 h
      omega
    · obtain ⟨i, a, b⟩ := adj_z this.2.2.1
      rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem a0,
        List.getElem?_eq_getElem a1] at b
      rcases b with b | b <;> obtain rfl := Option.some.inj b
      · exact Or.inl a
      · exact Or.inr a
  -- the three paths
  have PA : ∀ {j i}, Θ.A[j]? = some i → _ :=
    path_main Θ f .u Θ.A
      (if Θ.hasZ then Θ.A.head?.any fun i ↦ decide (f .z = .u i) else Θ.a)
      (if Θ.hasZ then Θ.A.getLast?.any fun i ↦ decide (f .z = .u i) else Θ.a')
      hV.nodup uinj (fun _ h ↦ by cases h)
      (fun i hi q ↦ ⟨(pm _ (mu i hi) q).2.1, (pm _ (mu i hi) q).2.2.2⟩)
      (by
        cases z : Θ.hasZ
        · simp only [z, Bool.false_eq_true, ↓reduceIte] at nA ⊢
          exact (prescribed Θ f .u Θ.A Θ.a Θ.a' hV.nodup uinj (fun i hi q h ↦ by
            have := (pm _ (mu i hi) q).1
            rw [h] at this
            simp [verts, z] at this) nA (fun i _ ↦ by simp [qu, z])).1
        · intro j i _ q
          simp [qu, z] at q)
      (by
        cases z : Θ.hasZ
        · simp only [z, Bool.false_eq_true, ↓reduceIte] at nA ⊢
          exact (prescribed Θ f .u Θ.A Θ.a Θ.a' hV.nodup uinj (fun i hi q h ↦ by
            have := (pm _ (mu i hi) q).1
            rw [h] at this
            simp [verts, z] at this) nA (fun i _ ↦ by simp [qu, z])).2
        · intro j i h q
          obtain ⟨p, p', a, b, -, -, d⟩ := zfact z
          have e : f .z = .u i ↔ f (.u i) = .z := by
            constructor
            · intro h
              rwa [h] at d
            · intro h'
              have := (pm _ (mu i (List.mem_of_getElem? h)) q).2.2.2
              rwa [h'] at this
          have two := hV.two
          refine ⟨?_, ?_, by omega⟩
          · rintro rfl
            simp [List.head?_eq_getElem?, h, e]
          · intro k
            have : Θ.A[Θ.A.length - 1]? = some i := by rw [← k]; exact h
            simp [List.getLast?_eq_getElem?, this, e])
  have hE2 := prescribed Θ f .v Θ.E Θ.e Θ.e' hE vinj (fun i hi ↦ vz i (memE i hi)) nE qE
  have hF2 := prescribed Θ f .v Θ.F Θ.f Θ.f' hF vinj (fun i hi ↦ vz i (memF i hi)) nF qF
  have PE : ∀ {j i}, Θ.E[j]? = some i → _ :=
    path_main Θ f .v Θ.E Θ.e Θ.e' hE vinj (fun _ h ↦ by cases h)
      (fun i hi q ↦ ⟨(pm _ (mv i (memE i hi)) q).2.1, (pm _ (mv i (memE i hi)) q).2.2.2⟩)
      hE2.1 hE2.2
  have PF : ∀ {j i}, Θ.F[j]? = some i → _ :=
    path_main Θ f .v Θ.F Θ.f Θ.f' hF vinj (fun _ h ↦ by cases h)
      (fun i hi q ↦ ⟨(pm _ (mv i (memF i hi)) q).2.1, (pm _ (mv i (memF i hi)) q).2.2.2⟩)
      hF2.1 hF2.2
  have at_idx : ∀ {l : List ι} {i : ι}, i ∈ l → l[l.idxOf i]? = some i := by
    intro l i h
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 h), List.getElem_idxOf]
  -- the sum of the bits at `u_i`
  have SA : ∀ i ∈ Θ.A, (Θ.bitA f (Θ.A.idxOf i) != Θ.bitA f (Θ.A.idxOf i + 1)) = true ↔
      TV.u i ∈ Θ.Q ∨ (∃ i', f (.u i) = .u i') ∨ f (.u i) = .z := by
    intro i hi
    have P := PA (at_idx hi)
    refine ⟨P.2.2, fun h ↦ P.2.1 ?_⟩
    by_cases q : TV.u i ∈ Θ.Q
    · exact Or.inl q
    · have ad := adj_u (pm _ (mu i hi) q).2.2.1
      have i0 := at_idx hi
      have il := List.idxOf_lt_length_iff.2 hi
      rcases h with h | ⟨i', h⟩ | h
      · exact Or.inl h
      · rw [h] at ad
        rcases ad with ⟨i'', a, b⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
        · obtain rfl := uinj a
          exact Or.inr (Or.inl ⟨i', b, h⟩)
        all_goals cases a
      · rw [h] at ad
        rcases ad with ⟨i'', a, b⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, a⟩
        · cases a
        · cases a
        · cases a
        · refine Or.inr (Or.inr ⟨h, ?_⟩)
          rw [List.head?_eq_getElem?, List.getLast?_eq_getElem?] at a
          rcases a with a | a
          · exact Or.inl ((List.Nodup.getElem?_inj il hV.nodup).1 (i0.trans a.symm))
          · have := (List.Nodup.getElem?_inj il hV.nodup).1 (i0.trans a.symm)
            exact Or.inr (by omega)
  have SE : ∀ i ∈ Θ.E, (Θ.bitE f (Θ.E.idxOf i) != Θ.bitE f (Θ.E.idxOf i + 1)) = true ↔
      TV.v i ∈ Θ.Q ∨ ∃ i', f (.v i) = .v i' := by
    intro i hi
    have P := PE (at_idx hi)
    by_cases q : TV.v i ∈ Θ.Q
    · exact iff_of_true (P.2.1 (Or.inl q)) (Or.inl q)
    · refine ⟨fun h ↦ ?_, fun h ↦ P.2.1 ?_⟩
      · rcases P.2.2 h with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (vz i (memE i hi) q)
      · obtain ⟨i', h⟩ := h.resolve_left q
        have ad := adj_v (pm _ (mv i (memE i hi)) q).2.2.1
        rw [h] at ad
        rcases ad with ⟨i'', a, b⟩ | ⟨a, -⟩ | ⟨a, -⟩
        · obtain rfl := vinj a
          refine Or.inr (Or.inl ⟨i', ?_, h⟩)
          rcases b with (b | b) | (b | b)
          · exact Or.inl b
          · exact absurd (consec_mem b).1 (hdis hi)
          · exact Or.inr b
          · exact absurd (consec_mem b).2 (hdis hi)
        all_goals cases a
  have SF : ∀ i ∈ Θ.F, (Θ.bitF f (Θ.F.idxOf i) != Θ.bitF f (Θ.F.idxOf i + 1)) = true ↔
      TV.v i ∈ Θ.Q ∨ ∃ i', f (.v i) = .v i' := by
    intro i hi
    have P := PF (at_idx hi)
    by_cases q : TV.v i ∈ Θ.Q
    · exact iff_of_true (P.2.1 (Or.inl q)) (Or.inl q)
    · refine ⟨fun h ↦ ?_, fun h ↦ P.2.1 ?_⟩
      · rcases P.2.2 h with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (vz i (memF i hi) q)
      · obtain ⟨i', h⟩ := h.resolve_left q
        have ad := adj_v (pm _ (mv i (memF i hi)) q).2.2.1
        rw [h] at ad
        rcases ad with ⟨i'', a, b⟩ | ⟨a, -⟩ | ⟨a, -⟩
        · obtain rfl := vinj a
          refine Or.inr (Or.inl ⟨i', ?_, h⟩)
          rcases b with (b | b) | (b | b)
          · exact absurd hi (hdis (consec_mem b).1)
          · exact Or.inl b
          · exact absurd hi (hdis (consec_mem b).2)
          · exact Or.inr b
        all_goals cases a
  refine ⟨fun j hj ↦ (PA (List.getElem?_eq_getElem hj)).1,
    fun j hj ↦ (PE (List.getElem?_eq_getElem hj)).1,
    fun j hj ↦ (PF (List.getElem?_eq_getElem hj)).1,
    fun i hi ↦ spoke Θ f hf (memE i hi) (wQ i) (SA i (memE i hi)) (SE i hi),
    fun i hi ↦ spoke Θ f hf (memF i hi) (wQ i) (SA i (memF i hi)) (SF i hi), fun z ↦ ?_⟩
  obtain ⟨p, q, a, b, c, d, -⟩ := zfact z
  have n0 : Θ.A.length ≠ 0 := by have := hV.two; omega
  have c' : ¬ q = p := fun h ↦ c h.symm
  rcases d with d | d <;>
    simp [bitA, pathBit, n0, z, List.head?_eq_getElem?, List.getLast?_eq_getElem?, a, b, d, c, c']

end S9PM
end SignedPermutationSnarks
end GraphPuzzles
