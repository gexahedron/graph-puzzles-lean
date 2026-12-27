module

public import GraphPuzzles.RemovableCircuits.TreeDefs

@[expose] public section

/-!
# Readings of a marked pair

`Path p ε u L v`: starting with the link at the slot `u`, the circuit with links `p` visits the
sites of the list `L`, entering the site `s` at its slot `ε s`, and arrives at the slot `v`.
The effect of an inner digon reduction on such a reading is computed here.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Tree

open MarkedPair

variable {S S' : Type}

/-- The circuit with links `p` leaves `u`, visits the sites of the list, and arrives at `v`. -/
def Path (p : S × Bool → S × Bool) (ε : S → Bool) : S × Bool → List S → S × Bool → Prop
  | u, [], v => p u = v ∧ p v = u
  | u, s :: L, v => (p u = (s, ε s) ∧ p (s, ε s) = u) ∧ Path p ε (s, !ε s) L v

theorem path_append {p : S × Bool → S × Bool} {ε : S → Bool} {u v : S × Bool} {A B : List S}
    {s : S} : Path p ε u (A ++ s :: B) v ↔ Path p ε u A (s, ε s) ∧ Path p ε (s, !ε s) B v := by
  induction A generalizing u with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, Path, ih, and_assoc]

theorem Path.reverse {p : S × Bool → S × Bool} {ε : S → Bool} {u v : S × Bool} {L : List S}
    (h : Path p ε u L v) : Path p (fun s ↦ !ε s) v L.reverse u := by
  induction L generalizing u with
  | nil => exact ⟨h.2, h.1⟩
  | cons s L ih =>
    rw [List.reverse_cons, path_append]
    refine ⟨ih h.2, ?_⟩
    simpa [Path] using ⟨h.1.2, h.1.1⟩

/-- The slots `x`, `y` are `s`, `t` in some order. -/
def Lk (x y s t : S × Bool) : Prop := (x = s ∧ y = t) ∨ (x = t ∧ y = s)

/-- The place of a link in a reading. -/
theorem Path.locate {p : S × Bool → S × Bool} {ε : S → Bool} {u v : S × Bool} {L : List S}
    (h : Path p ε u L v) (x : S × Bool) (hx : x = u ∨ x = v ∨ x.1 ∈ L) :
    (L = [] ∧ Lk x (p x) u v) ∨ (∃ t B, L = t :: B ∧ Lk x (p x) u (t, ε t)) ∨
      (∃ A s, L = A ++ [s] ∧ Lk x (p x) (s, !ε s) v) ∨
      (∃ A s t B, L = A ++ s :: t :: B ∧ Lk x (p x) (s, !ε s) (t, ε t)) := by
  induction L generalizing u with
  | nil =>
    left
    rcases hx with rfl | rfl | hx
    · exact ⟨rfl, Or.inl ⟨rfl, h.1⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, h.2⟩⟩
    · simp at hx
  | cons s L ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have key : (x = (s, !ε s) ∨ x = v ∨ x.1 ∈ L) ∨ x = u ∨ x = (s, ε s) := by
      rcases hx with hx | hx | hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inl (Or.inr (Or.inl hx))
      · rcases List.mem_cons.1 hx with hx | hx
        · by_cases e : x.2 = ε s
          · exact Or.inr (Or.inr (Prod.ext hx e))
          · exact Or.inl (Or.inl (Prod.ext hx (by simpa using Bool.eq_not_of_ne e)))
        · exact Or.inl (Or.inr (Or.inr hx))
    rcases key with key | rfl | rfl
    · rcases ih h3 key with ⟨rfl, h⟩ | ⟨t, B, rfl, h⟩ | ⟨A, t, rfl, h⟩ | ⟨A, a, b, B, rfl, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨[], s, rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨[], s, t, B, rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨s :: A, t, rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s :: A, a, b, B, rfl, h⟩))
    · exact Or.inr (Or.inl ⟨s, L, rfl, Or.inl ⟨rfl, h1⟩⟩)
    · exact Or.inr (Or.inl ⟨s, L, rfl, Or.inr ⟨rfl, h2⟩⟩)

theorem Path.map {p : S × Bool → S × Bool} {p' : S' × Bool → S' × Bool} {ε : S → Bool}
    {ε' : S' → Bool} {f : S → S'} {σ : S × Bool → S' × Bool} {X Y : S × Bool}
    (hmap : ∀ x, x ≠ X → x ≠ Y → p' (σ x) = σ (p x)) {L : List S} {u v : S × Bool}
    (hL : ∀ s ∈ L, s ≠ X.1 ∧ s ≠ Y.1) (hσ : ∀ s ∈ L, ∀ b, σ (s, b) = (f s, b))
    (hε : ∀ s ∈ L, ε' (f s) = ε s) (hu : u ≠ X ∧ u ≠ Y) (hv : v ≠ X ∧ v ≠ Y)
    (h : Path p ε u L v) : Path p' ε' (σ u) (L.map f) (σ v) := by
  induction L generalizing u with
  | nil =>
    exact ⟨by rw [hmap u hu.1 hu.2, h.1], by rw [hmap v hv.1 hv.2, h.2]⟩
  | cons s L ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hs := hL s (by simp)
    have ne : ∀ b, (s, b) ≠ X ∧ (s, b) ≠ Y := fun b ↦
      ⟨fun h ↦ hs.1 (by rw [← h]), fun h ↦ hs.2 (by rw [← h])⟩
    have e : ∀ b, σ (s, b) = (f s, b) := hσ s (by simp)
    have e2 : ε' (f s) = ε s := hε s (by simp)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hmap u hu.1 hu.2, h1, e, e2]
    · rw [e2, ← e, hmap _ (ne _).1 (ne _).2, h2]
    · rw [e2, ← e]
      exact ih (fun t ht ↦ hL t (by simp [ht])) (fun t ht ↦ hσ t (by simp [ht]))
        (fun t ht ↦ hε t (by simp [ht])) (ne _) h3

section Half

variable [DecidableEq S]

/-- The part of a reduction that concerns one of the two circuits. -/
structure Half (p : S × Bool → S × Bool) (p' : S' × Bool → S' × Bool) (f : S → S') (i j : S)
    (a : Bool) : Prop where
  hij : i ≠ j
  hp : (p (i, a)).1 = j
  map : ∀ x, x ≠ (i, a) → x ≠ p (i, a) → p' (slotMap f i j x) = slotMap f i j (p x)

variable {p : S × Bool → S × Bool} {p' : S' × Bool → S' × Bool} {f : S → S'} {i j : S} {a : Bool}

theorem slotMap_other (s : S) (h1 : s ≠ i) (h2 : s ≠ j) (b : Bool) :
    slotMap f i j (s, b) = (f s, b) := by simp [slotMap, h1, h2]

theorem slotMap_pair (hij : i ≠ j) (s : S) (h : s = i ∨ s = j) (b : Bool) :
    slotMap f i j (s, b) = (f i, decide (s = j)) := by
  rcases h with rfl | rfl
  · simp [slotMap, hij]
  · simp [slotMap, hij.symm]

/-- A reading in which the merged sites are both different from the root. -/
theorem Half.interior (H : Half p p' f i j a) {ε : S → Bool} {r : S} {b : Bool} {L : List S}
    (nd : L.Nodup) (hr : r ∉ L) (hri : r ≠ i) (hrj : r ≠ j) (hi : i ∈ L)
    (h : Path p ε (r, b) L (r, !b)) :
    ∃ A s t B, L = A ++ s :: t :: B ∧ ((s = i ∧ t = j) ∨ (s = j ∧ t = i)) ∧
      Lk (i, a) (p (i, a)) (s, !ε s) (t, ε t) ∧
      (∀ x ∈ A, x ≠ i ∧ x ≠ j) ∧ (∀ x ∈ B, x ≠ i ∧ x ≠ j) ∧
      ∀ ε' : S' → Bool, (∀ x, x ≠ i → x ≠ j → ε' (f x) = ε x) → ε' (f i) = decide (s = j) →
        Path p' ε' (f r, b) (A.map f ++ f i :: B.map f) (f r, !b) := by
  have hij := H.hij
  have hp := H.hp
  have hj : ∀ {x y : S × Bool}, Lk (i, a) (p (i, a)) x y →
      (x.1 = i ∧ y.1 = j) ∨ (x.1 = j ∧ y.1 = i) := by
    rintro x y (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨rfl, by rw [← h, hp]⟩
    · exact Or.inr ⟨by rw [← h, hp], rfl⟩
  rcases h.locate (i, a) (Or.inr (Or.inr hi)) with
    ⟨rfl, h0⟩ | ⟨t, B, rfl, h0⟩ | ⟨A, s, rfl, h0⟩ | ⟨A, s, t, B, rfl, h0⟩
  · simp at hi
  · rcases hj h0 with h0 | h0
    · exact absurd h0.1 hri
    · exact absurd h0.1 hrj
  · rcases hj h0 with h0 | h0
    · exact absurd h0.2 hrj
    · exact absurd h0.2 hri
  · have hst := hj h0
    simp only at hst
    have hAB : (∀ x ∈ A, x ≠ i ∧ x ≠ j) ∧ (∀ x ∈ B, x ≠ i ∧ x ≠ j) := by
      rw [List.nodup_append] at nd
      obtain ⟨-, n2, n3⟩ := nd
      simp only [List.nodup_cons, List.mem_cons, not_or] at n2 n3
      constructor
      · intro x hx
        have h1 := n3 x hx s (Or.inl rfl)
        have h2 := n3 x hx t (Or.inr (Or.inl rfl))
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
      · intro x hx
        have h1 : x ≠ s := fun e ↦ n2.1.2 (e ▸ hx)
        have h2 : x ≠ t := fun e ↦ n2.2.1 (e ▸ hx)
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h2, h1⟩
    refine ⟨A, s, t, B, rfl, hst, h0, hAB.1, hAB.2, fun ε' h1 h2 ↦ ?_⟩
    obtain ⟨g1, g2⟩ := path_append.1 h
    obtain ⟨-, g3⟩ := g2
    have hs : s = i ∨ s = j := hst.imp (·.1) (·.1)
    have ht : t = i ∨ t = j := hst.symm.imp (·.2) (·.2)
    have hne : s ≠ t := by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hij; exact hij.symm]
    have hdec : decide (t = j) = !decide (s = j) := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hij]
    have hrr : ∀ c, (r, c) ≠ (i, a) ∧ (r, c) ≠ p (i, a) := fun c ↦
      ⟨fun e ↦ hri (congrArg Prod.fst e), fun e ↦ hrj ((congrArg Prod.fst e).trans hp)⟩
    have hsX : (s, ε s) ≠ (i, a) ∧ (s, ε s) ≠ p (i, a) := by
      rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1] <;> simp [hne]
    have htX : (t, !ε t) ≠ (i, a) ∧ (t, !ε t) ≠ p (i, a) := by
      rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1] <;> simp [hne.symm]
    have P1 := g1.map (ε' := ε') (f := f) H.map (by rw [hp]; exact hAB.1)
      (fun x hx ↦ slotMap_other x (hAB.1 x hx).1 (hAB.1 x hx).2)
      (fun x hx ↦ h1 x (hAB.1 x hx).1 (hAB.1 x hx).2) (hrr _) hsX
    have P2 := g3.map (ε' := ε') (f := f) H.map (by rw [hp]; exact hAB.2)
      (fun x hx ↦ slotMap_other x (hAB.2 x hx).1 (hAB.2 x hx).2)
      (fun x hx ↦ h1 x (hAB.2 x hx).1 (hAB.2 x hx).2) htX (hrr _)
    rw [slotMap_other r hri hrj, slotMap_pair hij s hs] at P1
    rw [slotMap_other r hri hrj, slotMap_pair hij t ht, hdec] at P2
    rw [path_append, h2]
    exact ⟨P1, P2⟩

/-- A reading in which the site `o` is merged with the root `r`. -/
theorem Half.root (H : Half p p' f i j a) {ε : S → Bool} {r o : S} {b : Bool} {L : List S}
    (nd : L.Nodup) (hr : r ∉ L) (ho : o ∈ L) (hro : (r = i ∧ o = j) ∨ (r = j ∧ o = i))
    (h : Path p ε (r, b) L (r, !b)) :
    ∃ A, (∀ x ∈ A, x ≠ i ∧ x ≠ j) ∧
      ((L = o :: A ∧ Lk (i, a) (p (i, a)) (r, b) (o, ε o) ∧
        ∀ ε' : S' → Bool, (∀ x, x ≠ i → x ≠ j → ε' (f x) = ε x) →
          Path p' ε' (f i, decide (o = j)) (A.map f) (f i, !decide (o = j))) ∨
      (L = A ++ [o] ∧ Lk (i, a) (p (i, a)) (r, !b) (o, !ε o) ∧
        ∀ ε' : S' → Bool, (∀ x, x ≠ i → x ≠ j → ε' (f x) = ε x) →
          Path p' ε' (f i, !decide (o = j)) (A.map f) (f i, decide (o = j)))) := by
  have hij := H.hij
  have hp := H.hp
  have hj : ∀ {x y : S × Bool}, Lk (i, a) (p (i, a)) x y →
      (x.1 = i ∧ y.1 = j) ∨ (x.1 = j ∧ y.1 = i) := by
    rintro x y (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨rfl, by rw [← h, hp]⟩
    · exact Or.inr ⟨by rw [← h, hp], rfl⟩
  have hx : (i, a) = (r, b) ∨ (i, a) = (r, !b) ∨ (i, a).1 ∈ L := by
    rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Bool.eq_or_eq_not a b with rfl | rfl <;> simp
    · exact Or.inr (Or.inr ho)
  have hrs : r = i ∨ r = j := hro.imp (·.1) (·.1)
  have hos : o = i ∨ o = j := hro.symm.imp (·.2) (·.2)
  have hne : r ≠ o := fun e ↦ hr (e ▸ ho)
  have hdec : decide (r = j) = !decide (o = j) := by
    rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hij]
  have avoid : ∀ x ∈ L, x ≠ o → x ≠ i ∧ x ≠ j := fun x hx hxo ↦ by
    have : x ≠ r := fun e ↦ hr (e ▸ hx)
    rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨this, hxo⟩
    · exact ⟨hxo, this⟩
  rcases h.locate (i, a) hx with
    ⟨rfl, h0⟩ | ⟨t, B, rfl, h0⟩ | ⟨A, s, rfl, h0⟩ | ⟨A, s, t, B, rfl, h0⟩
  · simp at ho
  · have hto : t = o := by
      have := hj h0
      simp only at this
      rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact h2 | exact absurd h1 hij | exact absurd h1.symm hij
    subst hto
    have hB : ∀ x ∈ B, x ≠ i ∧ x ≠ j := fun x hx ↦
      avoid x (by simp [hx]) (fun e ↦ (List.nodup_cons.1 nd).1 (e ▸ hx))
    refine ⟨B, hB, Or.inl ⟨rfl, h0, fun ε' h1 ↦ ?_⟩⟩
    have P := h.2.map (ε' := ε') (f := f) H.map (by rw [hp]; exact hB)
      (fun x hx ↦ slotMap_other x (hB x hx).1 (hB x hx).2)
      (fun x hx ↦ h1 x (hB x hx).1 (hB x hx).2)
      (by rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1] <;> simp [hne.symm])
      (by rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1] <;> simp [hne])
    rwa [slotMap_pair hij t hos, slotMap_pair hij r hrs, hdec] at P
  · have hto : s = o := by
      have := hj h0
      simp only at this
      rcases hro with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first | exact h1 | exact absurd h2 hij | exact absurd h2.symm hij
    subst hto
    have hA : ∀ x ∈ A, x ≠ i ∧ x ≠ j := fun x hx ↦
      avoid x (by simp [hx]) (fun e ↦ by
        have := (List.nodup_append.1 nd).2.2 x hx s (by simp)
        exact this e)
    refine ⟨A, hA, Or.inr ⟨rfl, Or.symm h0, fun ε' h1 ↦ ?_⟩⟩
    have P := (path_append.1 h).1.map (ε' := ε') (f := f) H.map (by rw [hp]; exact hA)
      (fun x hx ↦ slotMap_other x (hA x hx).1 (hA x hx).2)
      (fun x hx ↦ h1 x (hA x hx).1 (hA x hx).2)
      (by rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1] <;> simp [hne])
      (by rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2, e1] <;> simp [hne.symm])
    rwa [slotMap_pair hij s hos, slotMap_pair hij r hrs, hdec] at P
  · exfalso
    have hs : s ≠ r := fun e ↦ hr (by simp [← e])
    have ht : t ≠ r := fun e ↦ hr (by simp [← e])
    have := hj h0
    simp only at this
    rcases hrs with rfl | rfl
    · exact this.elim (fun h ↦ hs h.1) (fun h ↦ ht h.2)
    · exact this.elim (fun h ↦ ht h.2) (fun h ↦ hs h.1)

end Half

end Tree
end RemovableCircuits
end GraphPuzzles
