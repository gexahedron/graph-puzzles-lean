module

public import GraphPuzzles.SignedFlowSix.Statements

@[expose] public section

/-!
# The word of a ring: adjacency in `wordRing w`

Every vertex of `wordRing w` gets a code `(i, x)` with `i : Fin k` the index of its piece and
`x : Fin 8` its place in the piece: `0` is the entrance and `2` the exit of every piece; in a
piece `D_1` the places `1`, `3` are the other two vertices of the frame and `4, 5` and `6, 7`
are the two digons. Adjacency and parallel edges are described in terms of the codes.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Word

/-- The piece of a letter. -/
abbrev pc (b : Bool) : TT := piece (if b then 1 else 0)

/-- `u` and `v` are the two ends of the edge `e`. -/
def Joins (S : SG) (e : S.E) (u v : S.V) : Prop :=
  ∃ i j : Fin 2, i ≠ j ∧ S.graph.endAt e i = u ∧ S.graph.endAt e j = v

/-- Some edge joins `u` and `v`. -/
def Adj (S : SG) (u v : S.V) : Prop := ∃ e, Joins S e u v

/-- Two different edges join `u` and `v`. -/
def Par (S : SG) (u v : S.V) : Prop := ∃ e e', e ≠ e' ∧ Joins S e u v ∧ Joins S e' u v

instance (S : SG) (e : S.E) (u v : S.V) : Decidable (Joins S e u v) := by
  unfold Joins; infer_instance

instance (S : SG) (u v : S.V) : Decidable (Adj S u v) := by
  unfold Adj; infer_instance

instance (S : SG) (u v : S.V) : Decidable (Par S u v) := by
  unfold Par; infer_instance

/-- The place of a vertex in its piece. -/
def place : (b : Bool) → (pc b).S.V → Fin 8
  | false => fun v ↦ (![0, 2] : Fin 2 → Fin 8) v
  | true => fun v ↦ Sum.elim (![0, 1, 2, 3] : Fin 4 → Fin 8)
      (Sum.elim (![4, 5] : Fin 2 → Fin 8) (![6, 7] : Fin 2 → Fin 8)) v

/-- Adjacency of places inside a piece. -/
def loc (b : Bool) (x y : Fin 8) : Bool :=
  if b then
    decide ((x, y) ∈ [((0 : Fin 8), (1 : Fin 8)), (1, 0), (0, 3), (3, 0), (1, 2), (2, 1), (3, 2),
      (2, 3), (1, 4), (4, 1), (4, 5), (5, 4), (5, 6), (6, 5), (6, 7), (7, 6), (7, 3), (3, 7)])
  else decide ((x, y) ∈ [((0 : Fin 8), (2 : Fin 8)), (2, 0)])

/-- Places joined by two parallel edges inside a piece. -/
def dbl (b : Bool) (x y : Fin 8) : Bool :=
  if b then decide ((x, y) ∈ [((4 : Fin 8), (5 : Fin 8)), (5, 4), (6, 7), (7, 6)])
  else decide ((x, y) ∈ [((0 : Fin 8), (2 : Fin 8)), (2, 0)])

theorem place_injective : ∀ b, Function.Injective (place b)
  | false => by unfold Function.Injective; decide +kernel
  | true => by unfold Function.Injective; decide +kernel

theorem place_surjective : ∀ x, ∃ v, place true v = x := by decide +kernel

theorem place_s : ∀ b, place b (pc b).s = 0
  | false => rfl
  | true => rfl

theorem place_f : ∀ b, place b (pc b).f = 2
  | false => rfl
  | true => rfl

theorem adj_piece : ∀ b (u v : (pc b).S.V), Adj (pc b).S u v ↔ loc b (place b u) (place b v) = true
  | false => by decide +kernel
  | true => by decide +kernel

theorem par_piece : ∀ b (u v : (pc b).S.V), Par (pc b).S u v ↔ dbl b (place b u) (place b v) = true
  | false => by decide +kernel
  | true => by decide +kernel

variable {k : ℕ}

/-- The code of a vertex of `wordRing w`. -/
def code (w : Fin k → Bool) (v : (wordRing w).V) : Fin k × Fin 8 := (v.1, place (w v.1) v.2)

/-- Adjacency of codes. -/
def CAdj (w : Fin k → Bool) (a b : Fin k × Fin 8) : Prop :=
  (a.1 = b.1 ∧ loc (w a.1) a.2 b.2 = true) ∨ (a.2 = 2 ∧ b.2 = 0 ∧ b.1 = finRotate k a.1) ∨
    (a.2 = 0 ∧ b.2 = 2 ∧ a.1 = finRotate k b.1)

/-- Parallel edges in terms of codes. -/
def CPar (w : Fin k → Bool) (a b : Fin k × Fin 8) : Prop :=
  a.1 = b.1 ∧ dbl (w a.1) a.2 b.2 = true

theorem code_injective (w : Fin k → Bool) : Function.Injective (code w) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  change i = j at h1
  subst h1
  exact congrArg (Sigma.mk i) (place_injective _ h2)

theorem joins_inl (w : Fin k → Bool) (i : Fin k) (e : (pc (w i)).S.E) (a b : (wordRing w).V) :
    Joins (wordRing w) (.inl ⟨i, e⟩) a b ↔
      ∃ u v, a = ⟨i, u⟩ ∧ b = ⟨i, v⟩ ∧ Joins (pc (w i)).S e u v := by
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, x, y, hxy, rfl, rfl⟩
  · rintro ⟨u, v, rfl, rfl, x, y, hxy, rfl, rfl⟩
    exact ⟨x, y, hxy, rfl, rfl⟩

/-- The entrance of the piece `i`. -/
def ent (w : Fin k → Bool) (i : Fin k) : (wordRing w).V := ⟨i, (pc (w i)).s⟩

/-- The exit of the piece `i`. -/
def ext (w : Fin k → Bool) (i : Fin k) : (wordRing w).V := ⟨i, (pc (w i)).f⟩

theorem code_ent (w : Fin k → Bool) (i : Fin k) : code w (ent w i) = (i, 0) :=
  Prod.ext rfl (place_s _)

theorem code_ext (w : Fin k → Bool) (i : Fin k) : code w (ext w i) = (i, 2) :=
  Prod.ext rfl (place_f _)

theorem joins_inr (w : Fin k → Bool) (i : Fin k) (a b : (wordRing w).V) :
    Joins (wordRing w) (.inr i) a b ↔
      (a = ext w i ∧ b = ent w (finRotate k i)) ∨ (a = ent w (finRotate k i) ∧ b = ext w i) := by
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact absurd rfl hxy
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, 1, by decide, rfl, rfl⟩
    · exact ⟨1, 0, by decide, rfl, rfl⟩

theorem adj_iff (w : Fin k → Bool) (a b : (wordRing w).V) :
    Adj (wordRing w) a b ↔ CAdj w (code w a) (code w b) := by
  constructor
  · rintro ⟨⟨i, e⟩ | i, h⟩
    · obtain ⟨u, v, rfl, rfl, g⟩ := (joins_inl w i e a b).mp h
      exact .inl ⟨rfl, (adj_piece _ u v).mp ⟨e, g⟩⟩
    · rcases (joins_inr w i a b).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [code_ent, code_ext]
      · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      · exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · obtain ⟨i, u⟩ := a
    obtain ⟨j, v⟩ := b
    rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · change i = j at h1
      subst h1
      obtain ⟨e, he⟩ := (adj_piece _ u v).mpr h2
      exact ⟨.inl ⟨i, e⟩, (joins_inl w i e _ _).mpr ⟨u, v, rfl, rfl, he⟩⟩
    · refine ⟨.inr i, (joins_inr w i _ _).mpr (.inl ⟨?_, ?_⟩)⟩ <;> apply code_injective
      · rw [code_ext]; exact Prod.ext rfl h1
      · rw [code_ent]; exact Prod.ext h3 h2
    · refine ⟨.inr j, (joins_inr w j _ _).mpr (.inr ⟨?_, ?_⟩)⟩ <;> apply code_injective
      · rw [code_ent]; exact Prod.ext h3 h1
      · rw [code_ext]; exact Prod.ext rfl h2

theorem rot_val (i : Fin k) : (finRotate k i).val = (i.val + 1) % k := by
  cases k with
  | zero => exact i.elim0
  | succ n => rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The rotation by one step has no fixed point. -/
theorem rot_ne (hk : 5 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  intro h
  have h1 := rot_val i
  rw [h] at h1
  have := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self] at h1; omega

/-- The rotation by three steps has no fixed point. -/
theorem rot3_ne (hk : 5 ≤ k) (i : Fin k) :
    finRotate k (finRotate k (finRotate k i)) ≠ i := by
  intro h
  have h1 := rot_val (finRotate k (finRotate k i))
  rw [h, rot_val, rot_val, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod] at h1
  have := i.isLt
  rcases Nat.lt_or_ge (i.val + 1 + (1 + 1)) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h1; omega
  · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem par_iff (hk : 5 ≤ k) (w : Fin k → Bool) (a b : (wordRing w).V) :
    Par (wordRing w) a b ↔ CPar w (code w a) (code w b) := by
  constructor
  · rintro ⟨⟨i, e⟩ | i, ⟨j, e'⟩ | j, hne, h, h'⟩
    · obtain ⟨u, v, rfl, rfl, g⟩ := (joins_inl w i e a b).mp h
      obtain ⟨u', v', h1, h2, g'⟩ := (joins_inl w j e' _ _).mp h'
      cases h1
      cases h2
      exact ⟨rfl, (par_piece _ u v).mp ⟨e, e', fun h ↦ hne (by rw [h]), g, g'⟩⟩
    · obtain ⟨u, v, rfl, rfl, g⟩ := (joins_inl w i e a b).mp h
      rcases (joins_inr w j _ _).mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((congrArg Sigma.fst h2 : _ = finRotate k j).symm.trans (congrArg Sigma.fst h1 : _ = j)) (rot_ne hk j)
      · exact absurd ((congrArg Sigma.fst h1 : _ = finRotate k j).symm.trans (congrArg Sigma.fst h2 : _ = j)) (rot_ne hk j)
    · obtain ⟨u, v, rfl, rfl, g'⟩ := (joins_inl w j e' a b).mp h'
      rcases (joins_inr w i _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((congrArg Sigma.fst h2 : _ = finRotate k i).symm.trans (congrArg Sigma.fst h1 : _ = i)) (rot_ne hk i)
      · exact absurd ((congrArg Sigma.fst h1 : _ = finRotate k i).symm.trans (congrArg Sigma.fst h2 : _ = i)) (rot_ne hk i)
    · exfalso
      have key : ∀ i j, ext w i ≠ ent w j := fun i j h ↦ by
        have := congrArg (fun v ↦ (code w v).2) h
        simp only [code_ent, code_ext] at this
        exact absurd this (by decide)
      rcases (joins_inr w i _ _).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases (joins_inr w j _ _).mp h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (congrArg Sum.inr (congrArg Sigma.fst (h1.symm.trans h3)))
      · exact key _ _ (h1.symm.trans h3)
      · exact key _ _ (h3.symm.trans h1)
      · exact hne (congrArg Sum.inr (congrArg Sigma.fst (h2.symm.trans h4)))
  · obtain ⟨i, u⟩ := a
    obtain ⟨j, v⟩ := b
    rintro ⟨h1, h2⟩
    change i = j at h1
    subst h1
    obtain ⟨e, e', hne, he, he'⟩ := (par_piece _ u v).mpr h2
    refine ⟨.inl ⟨i, e⟩, .inl ⟨i, e'⟩, fun h ↦ hne ?_, (joins_inl w i e _ _).mpr
      ⟨u, v, rfl, rfl, he⟩, (joins_inl w i e' _ _).mpr ⟨u, v, rfl, rfl, he'⟩⟩
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2

end Word
end SignedFlowSix
end GraphPuzzles
