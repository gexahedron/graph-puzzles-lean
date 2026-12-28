module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import Mathlib.Data.ZMod.Basic
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Charges (Section 11 of *Graph Puzzles IV.9*)

`chargeStatement`: links and requirements can be satisfied if the charge of every closed set is
zero. The proof is an induction on the number of links. A link `x — y` is replaced by two opposite
requirements at `x` and `y`. At an end `x` of a path the value is given by the requirement at `x`
in the other list; if there are no such ends, the value is arbitrary.

`loopStatement`: instead of a periodic orbit, a minimum or a maximum of `Γ` is used.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Charge

variable {κ : Type} [DecidableEq κ]

/-- The contribution of a label to the charge of one list. -/
def req (f : κ → κ) (q : κ → ℤˣ) (x : κ) : ℤ := if f x = x then (q x : ℤ) else 0

/-- `f` is an involution of the set `O`. -/
def Inv (O : Finset κ) (f : κ → κ) : Prop := ∀ x ∈ O, f x ∈ O ∧ f (f x) = x

/-- Every set closed under the links has charge zero. -/
def Neutral (O : Finset κ) (fA fB : κ → κ) (qA qB : κ → ℤˣ) : Prop :=
  ∀ T ⊆ O, (∀ x ∈ T, fA x ∈ T ∧ fB x ∈ T) → ∑ x ∈ T, req fA qA x - ∑ x ∈ T, req fB qB x = 0

/-- `ξ` satisfies the links and the requirements of one list. -/
def Sat (O : Finset κ) (f : κ → κ) (q ξ : κ → ℤˣ) : Prop :=
  ∀ x ∈ O, (f x ≠ x → ξ (f x) = -ξ x) ∧ (f x = x → ξ x = q x)

/-- The links of `f` without the link `x — y`. -/
def cut (f : κ → κ) (x y z : κ) : κ := if z = x ∨ z = y then z else f z

/-- The new requirements after the link `x — y` is removed. -/
def cutReq (q : κ → ℤˣ) (x y : κ) (s : ℤˣ) (z : κ) : ℤˣ :=
  if z = x then s else if z = y then -s else q z

/-- The number of linked labels of one list. -/
def links (O : Finset κ) (f : κ → κ) : ℕ := (O.filter fun z ↦ f z ≠ z).card

variable {O : Finset κ} {fA fB : κ → κ} {qA qB : κ → ℤˣ} {x : κ}

theorem inv_cut (h : Inv O fA) (hx : x ∈ O) : Inv O (cut fA x (fA x)) := by
  intro z hz
  have h1 := h z hz
  have h2 := h x hx
  by_cases hc : z = x ∨ z = fA x
  · simp only [cut, hc, ↓reduceIte]
    exact ⟨hz, trivial⟩
  · have hc' : ¬ (fA z = x ∨ fA z = fA x) := by
      rintro (h3 | h3)
      · exact hc (Or.inr (by rw [← h3, h1.2]))
      · exact hc (Or.inl (by rw [← h1.2, h3, h2.2]))
    simp only [cut, hc, ↓reduceIte, hc']
    exact h1

theorem links_cut (hx : x ∈ O) (hxy : fA x ≠ x) : links O (cut fA x (fA x)) < links O fA := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, fun h ↦ hz.2 ?_⟩
    by_cases hc : z = x ∨ z = fA x <;> simp [cut, hc, h]
  · intro h
    have h1 := h (Finset.mem_filter.2 ⟨hx, hxy⟩)
    exact (Finset.mem_filter.1 h1).2 (by simp [cut])

theorem sat_of_cut (h : Inv O fA) (hx : x ∈ O) (hxy : fA x ≠ x) {s : ℤˣ} {ξ : κ → ℤˣ}
    (hs : Sat O (cut fA x (fA x)) (cutReq qA x (fA x) s) ξ) : Sat O fA qA ξ := by
  have hX : ξ x = s := by
    have := (hs x hx).2 (by simp [cut])
    simpa [cutReq] using this
  have hY : ξ (fA x) = -s := by
    have := (hs (fA x) (h x hx).1).2 (by simp [cut])
    simpa [cutReq, hxy] using this
  intro z hz
  by_cases h1 : z = x
  · subst h1
    exact ⟨fun _ ↦ by rw [hX, hY], fun h ↦ absurd h hxy⟩
  by_cases h2 : z = fA x
  · subst h2
    rw [(h x hx).2]
    exact ⟨fun _ ↦ by rw [hX, hY, neg_neg], fun h ↦ absurd h.symm hxy⟩
  · have := hs z hz
    simpa [cut, cutReq, h1, h2] using this

theorem sum_cut (h : Inv O fA) (hx : x ∈ O) (hxy : fA x ≠ x) (s : ℤˣ) (T : Finset κ) :
    ∑ z ∈ T, req (cut fA x (fA x)) (cutReq qA x (fA x) s) z =
      ∑ z ∈ T, req fA qA z + (if x ∈ T then (s : ℤ) else 0) -
        (if fA x ∈ T then (s : ℤ) else 0) := by
  rw [← Finset.sum_ite_eq' T x (fun _ ↦ (s : ℤ)), ← Finset.sum_ite_eq' T (fA x) (fun _ ↦ (s : ℤ)),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h1 : z = x
  · subst h1
    simp [req, cut, cutReq, hxy, hxy.symm]
  by_cases h2 : z = fA x
  · subst h2
    simp [req, cut, cutReq, hxy, hxy.symm, (h x hx).2]
  · simp [req, cut, cutReq, h1, h2]

/-- A closed set of the new system that contains both or none of `x`, `y` is closed in the old
one. -/
theorem closed_of_cut {T : Finset κ} (h : Inv O fA) (hx : x ∈ O)
    (hT : ∀ z ∈ T, cut fA x (fA x) z ∈ T) (hiff : x ∈ T ↔ fA x ∈ T) : ∀ z ∈ T, fA z ∈ T := by
  intro z hz
  by_cases h1 : z = x
  · subst h1
    exact hiff.1 hz
  by_cases h2 : z = fA x
  · subst h2
    rw [(h x hx).2]
    exact hiff.2 hz
  · simpa [cut, h1, h2] using hT z hz

/-- Cutting at the end `x` of a path. -/
theorem neutral_end (hA : Inv O fA) (hB : Inv O fB) (hN : Neutral O fA fB qA qB) (hx : x ∈ O)
    (hxy : fA x ≠ x) (hxB : fB x = x) :
    Neutral O (cut fA x (fA x)) fB (cutReq qA x (fA x) (qB x)) qB := by
  intro T hTO hT
  rw [sum_cut hA hx hxy]
  have rA : req fA qA x = 0 := by simp [req, hxy]
  have rB : req fB qB x = qB x := by simp [req, hxB]
  by_cases h1 : x ∈ T <;> by_cases h2 : fA x ∈ T
  · have := hN T hTO fun z hz ↦
      ⟨closed_of_cut hA hx (fun z hz ↦ (hT z hz).1) (by simp [h1, h2]) z hz, (hT z hz).2⟩
    simp only [h1, h2, ↓reduceIte]
    omega
  · have hc := hN (T.erase x) ((Finset.erase_subset _ _).trans hTO) fun z hz ↦ by
      obtain ⟨hzx, hzT⟩ := Finset.mem_erase.1 hz
      have hzy : z ≠ fA x := fun h ↦ h2 (h ▸ hzT)
      have hzz := hA z (hTO hzT)
      have hzb := hB z (hTO hzT)
      refine ⟨Finset.mem_erase.2 ⟨fun h ↦ hzy (by rw [← h, hzz.2]), ?_⟩,
        Finset.mem_erase.2 ⟨fun h ↦ hzx (by rw [← hzb.2, h, hxB]), (hT z hzT).2⟩⟩
      simpa [cut, hzx, hzy] using (hT z hzT).1
    have e1 := Finset.add_sum_erase T (req fA qA) h1
    have e2 := Finset.add_sum_erase T (req fB qB) h1
    simp only [h1, h2, ↓reduceIte]
    omega
  · have hc := hN (insert x T) (Finset.insert_subset hx hTO) fun z hz ↦ by
      rcases Finset.mem_insert.1 hz with rfl | hzT
      · exact ⟨Finset.mem_insert_of_mem h2, by rw [hxB]; exact hz⟩
      · refine ⟨?_, Finset.mem_insert_of_mem (hT z hzT).2⟩
        have hzx : z ≠ x := fun h ↦ h1 (h ▸ hzT)
        by_cases hzy : z = fA x
        · rw [hzy, (hA x hx).2]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (by simpa [cut, hzx, hzy] using (hT z hzT).1)
    rw [Finset.sum_insert h1, Finset.sum_insert h1] at hc
    simp only [h1, h2, ↓reduceIte]
    omega
  · have := hN T hTO fun z hz ↦
      ⟨closed_of_cut hA hx (fun z hz ↦ (hT z hz).1) (by simp [h1, h2]) z hz, (hT z hz).2⟩
    simp only [h1, h2, ↓reduceIte]
    omega

/-- The number of linked labels in a closed set is even. -/
theorem even_links {T : Finset κ} {f : κ → κ} (h : Inv T f) :
    (((T.filter fun z ↦ f z ≠ z).card : ℕ) : ZMod 2) = 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun z _ ↦ f z) (fun _ _ ↦ by decide) ?_ ?_ ?_
  · intro z hz _
    exact (Finset.mem_filter.1 hz).2
  · intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨(h z h1).1, by rw [(h z h1).2]; exact h2.symm⟩
  · intro z hz
    exact (h z (Finset.mem_filter.1 hz).1).2

/-- Cutting a circuit: if every label has two links or two requirements, the value is arbitrary. -/
theorem neutral_circuit (hA : Inv O fA) (hB : Inv O fB) (hN : Neutral O fA fB qA qB) (hx : x ∈ O)
    (hxy : fA x ≠ x) (hall : ∀ z ∈ O, fA z = z ↔ fB z = z) :
    Neutral O (cut fA x (fA x)) fB (cutReq qA x (fA x) 1) qB := by
  intro T hTO hT
  rw [sum_cut hA hx hxy]
  have hiff : x ∈ T ↔ fA x ∈ T := by
    by_contra hne
    have key : ∃ w ∈ T, fA w ≠ w ∧ ∀ z ∈ T, cut fA x (fA x) z ≠ z ↔ z ≠ w ∧ fA z ≠ z := by
      by_cases h1 : x ∈ T
      · have h2 : fA x ∉ T := fun h2 ↦ hne (by simp [h1, h2])
        refine ⟨x, h1, hxy, fun z hz ↦ ?_⟩
        have hzy : z ≠ fA x := fun h ↦ h2 (h ▸ hz)
        by_cases hzx : z = x <;> simp [cut, hzx, hzy]
      · have h2 : fA x ∈ T := by
          by_contra h2
          exact hne (by simp [h1, h2])
        refine ⟨fA x, h2, by rw [(hA x hx).2]; exact hxy.symm, fun z hz ↦ ?_⟩
        have hzx : z ≠ x := fun h ↦ h1 (h ▸ hz)
        by_cases hzy : z = fA x <;> simp [cut, hzx, hzy]
    obtain ⟨w, hwT, hw, hz⟩ := key
    have e1 := even_links (T := T) (f := fB) fun z hz ↦ ⟨(hT z hz).2, (hB z (hTO hz)).2⟩
    have e2 := even_links (T := T) (f := cut fA x (fA x)) fun z hz ↦
      ⟨(hT z hz).1, (inv_cut hA hx z (hTO hz)).2⟩
    have hins : (T.filter fun z ↦ fB z ≠ z) =
        insert w (T.filter fun z ↦ cut fA x (fA x) z ≠ z) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hzw : z = w
        · exact Or.inl hzw
        · exact Or.inr ⟨h1, (hz z h1).2 ⟨hzw, fun h ↦ h2 ((hall z (hTO h1)).1 h)⟩⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hwT, fun h ↦ hw ((hall _ (hTO hwT)).2 h)⟩
        · exact ⟨h1, fun h ↦ ((hz z h1).1 h2).2 ((hall z (hTO h1)).2 h)⟩
    have hnot : w ∉ T.filter fun z ↦ cut fA x (fA x) z ≠ z := fun h ↦
      ((hz w hwT).1 (Finset.mem_filter.1 h).2).1 rfl
    rw [hins, Finset.card_insert_of_notMem hnot, Nat.cast_add, e2] at e1
    revert e1
    decide
  have := hN T hTO fun z hz ↦
    ⟨closed_of_cut hA hx (fun z hz ↦ (hT z hz).1) hiff z hz, (hT z hz).2⟩
  by_cases h1 : x ∈ T
  · have h2 := hiff.1 h1
    simp only [h1, h2, ↓reduceIte]
    omega
  · have h2 : fA x ∉ T := fun h ↦ h1 (hiff.2 h)
    simp only [h1, h2, ↓reduceIte]
    omega

theorem neutral_swap (h : Neutral O fA fB qA qB) : Neutral O fB fA qB qA := by
  intro T hT hc
  have := h T hT fun z hz ↦ ⟨(hc z hz).2, (hc z hz).1⟩
  omega

/-- The induction on the number of links. -/
theorem solve (N : ℕ) : ∀ (fA fB : κ → κ) (qA qB : κ → ℤˣ), links O fA + links O fB ≤ N →
    Inv O fA → Inv O fB → Neutral O fA fB qA qB → ∃ ξ, Sat O fA qA ξ ∧ Sat O fB qB ξ := by
  induction N with
  | zero =>
    intro fA fB qA qB hl hA hB hN
    have eA : ∀ z ∈ O, fA z = z := by
      have : links O fA = 0 := by omega
      simpa [links, Finset.filter_eq_empty_iff] using this
    have eB : ∀ z ∈ O, fB z = z := by
      have : links O fB = 0 := by omega
      simpa [links, Finset.filter_eq_empty_iff] using this
    refine ⟨qA, fun z hz ↦ ⟨fun h ↦ absurd (eA z hz) h, fun _ ↦ rfl⟩,
      fun z hz ↦ ⟨fun h ↦ absurd (eB z hz) h, fun _ ↦ ?_⟩⟩
    have := hN {z} (by simpa using hz) (by simp [eA z hz, eB z hz])
    simp only [Finset.sum_singleton, req, eA z hz, eB z hz, ↓reduceIte] at this
    exact Units.ext (by omega)
  | succ N ih =>
    intro fA fB qA qB hl hA hB hN
    by_cases h1 : ∃ x ∈ O, fA x ≠ x ∧ fB x = x
    · obtain ⟨x, hx, hxA, hxB⟩ := h1
      have := links_cut hx hxA
      obtain ⟨ξ, s1, s2⟩ := ih _ _ _ _ (by omega) (inv_cut hA hx) hB
        (neutral_end hA hB hN hx hxA hxB)
      exact ⟨ξ, sat_of_cut hA hx hxA s1, s2⟩
    by_cases h2 : ∃ x ∈ O, fB x ≠ x ∧ fA x = x
    · obtain ⟨x, hx, hxB, hxA⟩ := h2
      have := links_cut hx hxB
      obtain ⟨ξ, s1, s2⟩ := ih _ _ _ _ (by omega) hA (inv_cut hB hx)
        (neutral_swap (neutral_end hB hA (neutral_swap hN) hx hxB hxA))
      exact ⟨ξ, s1, sat_of_cut hB hx hxB s2⟩
    have hall : ∀ z ∈ O, fA z = z ↔ fB z = z := fun z hz ↦
      ⟨fun h ↦ by_contra fun h' ↦ h2 ⟨z, hz, h', h⟩, fun h ↦ by_contra fun h' ↦ h1 ⟨z, hz, h', h⟩⟩
    by_cases h3 : ∃ x ∈ O, fA x ≠ x
    · obtain ⟨x, hx, hxA⟩ := h3
      have := links_cut hx hxA
      obtain ⟨ξ, s1, s2⟩ := ih _ _ _ _ (by omega) (inv_cut hA hx) hB
        (neutral_circuit hA hB hN hx hxA hall)
      exact ⟨ξ, sat_of_cut hA hx hxA s1, s2⟩
    · have eA : ∀ z ∈ O, fA z = z := fun z hz ↦ by_contra fun h ↦ h3 ⟨z, hz, h⟩
      have eB : ∀ z ∈ O, fB z = z := fun z hz ↦ (hall z hz).1 (eA z hz)
      refine ih fA fB qA qB ?_ hA hB hN
      have a0 : links O fA = 0 := by simpa [links, Finset.filter_eq_empty_iff] using eA
      have b0 : links O fB = 0 := by simpa [links, Finset.filter_eq_empty_iff] using eB
      omega

/-- **Lemma 11.1** (`bm:lem:charge`). -/
theorem chargeStatement : ChargeStatement := by
  intro κ _ O fA fB qA qB hA hB h
  obtain ⟨ξ, h1, h2⟩ := solve (O := O) _ fA fB qA qB le_rfl hA hB fun T hT hc ↦ by
    have := h T hT hc
    rwa [Finset.sum_filter, Finset.sum_filter] at this
  exact ⟨ξ, fun x hx ↦ ⟨(h1 x hx).1, (h1 x hx).2, (h2 x hx).1, (h2 x hx).2⟩⟩

/-- A function that never increases along `Φ`, and decreases except possibly at `N`, where
`Φ N ≠ N`, does not exist on a finite set. -/
theorem no_descent {N : ℕ} (hN : 1 ≤ N) (G : ℕ → ℤ) (Φ : ℕ → ℕ)
    (hΦ : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ Φ i ∧ Φ i ≤ N)
    (h1 : ∀ i, 1 ≤ i → i ≤ N → i ≠ N → G (Φ i) < G i)
    (h2 : G (Φ N) < G N ∨ (Φ N ≠ N ∧ G (Φ N) ≤ G N)) : False := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 N) G ⟨1, by simp [hN]⟩
  have hm : ∀ j, 1 ≤ j → j ≤ N → G i ≤ G j := fun j a b ↦ hmin j (Finset.mem_Icc.2 ⟨a, b⟩)
  obtain ⟨i1, i2⟩ := Finset.mem_Icc.1 hi
  have hi' := hΦ i i1 i2
  have m1 := hm _ hi'.1 hi'.2
  by_cases hiN : i = N
  · subst hiN
    rcases h2 with h2 | ⟨h2, h3⟩
    · omega
    · have := h1 _ hi'.1 hi'.2 h2
      have hi2 := hΦ _ hi'.1 hi'.2
      have := hm _ hi2.1 hi2.2
      omega
  · have := h1 i i1 i2 hiN
    omega

/-- Section 11.5, the conclusion. -/
theorem loopStatement : LoopStatement := by
  intro a N Γ Λ ϖ τ μ ν hN hϖ hτ h1 h2 h3
  have hΦ : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ ϖ (τ i) ∧ ϖ (τ i) ≤ N := fun i a b ↦
    hϖ _ (hτ i a b).1 (hτ i a b).2
  have key : ∀ i, 1 ≤ i → i ≤ N → i ≠ N → Γ i - Γ (ϖ (τ i)) = Γ 1 + μ := by
    intro i a b c
    have e1 := h1 _ (hτ i a b).1 (hτ i a b).2
    have e2 := h2 i a b
    simp only [c, ↓reduceIte] at e2
    omega
  have keyN : Γ N - Γ (ϖ (τ N)) = Γ 1 + μ - ν := by
    have e1 := h1 _ (hτ N hN le_rfl).1 (hτ N hN le_rfl).2
    have e2 := h2 N hN le_rfl
    simp only [↓reduceIte] at e2
    omega
  have h3' : ν = 0 ∨ (ϖ (τ N) ≠ N ∧ -1 ≤ ν ∧ ν ≤ 1) := h3.imp_right fun h ↦ ⟨h.1, abs_le.1 h.2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine no_descent hN (fun i ↦ -Γ i) (fun i ↦ ϖ (τ i)) hΦ (fun i a b c ↦ ?_) ?_
    · have := key i a b c
      change -Γ (ϖ (τ i)) < -Γ i
      omega
    · rcases h3' with h | ⟨h, h4, h5⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨h, by omega⟩
  · refine no_descent hN Γ (fun i ↦ ϖ (τ i)) hΦ (fun i a b c ↦ ?_) ?_
    · have := key i a b c
      change Γ (ϖ (τ i)) < Γ i
      omega
    · rcases h3' with h | ⟨h, h4, h5⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨h, by omega⟩

end Charge
end FrankPermutation
end GraphPuzzles
