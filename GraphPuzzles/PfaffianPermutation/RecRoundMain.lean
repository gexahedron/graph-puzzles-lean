module

public import GraphPuzzles.PfaffianPermutation.RecStatements
public import GraphPuzzles.PfaffianPermutation.WinGraphClasses

@[expose] public section

/-!
# Lemma 9.1 and the replacement (9.1)

Section 9 of *Graph Puzzles IV.8*, for the specification `WinSpecRecords.lean`. The states of a
closed walk with ranked data survive the operation (O1)–(O3): the walk lies in one class, and in
a marking closed under the rule of (O2) the types of its middle labels are marked by induction
on the rank. Consequently one round keeps every pair of records that occur.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecRound

open WinSpec Rec

/-! ### Sets as arrays -/

theorem getD_fold (l : List ℕ) (S : Array Bool) {i : ℕ} (hi : i < S.size)
    (h : S.getD i false = true ∨ i ∈ l) :
    (l.foldl (fun s i ↦ s.setIfInBounds i true) S).getD i false = true := by
  induction l generalizing S with
  | nil => simpa using h
  | cons a l ih =>
    rw [List.foldl_cons]
    refine ih _ (by rwa [Array.size_setIfInBounds]) ?_
    by_cases ha : a = i
    · left
      subst ha
      simp [Array.getD_eq_getD_getElem?, hi]
    · rcases h with h | h
      · left
        rw [Array.getD_eq_getD_getElem?] at h ⊢
        rwa [Array.getElem?_setIfInBounds_ne ha]
      · exact .inr ((List.mem_cons.mp h).resolve_left (Ne.symm ha))

/-- The members listed belong to the set. -/
theorem getD_setOf {N i : ℕ} {l : List ℕ} (hi : i < N) (h : i ∈ l) :
    (setOf N l).getD i false = true :=
  getD_fold l _ (by rwa [Array.size_replicate]) (.inr h)

/-! ### Lemma 9.1 -/

variable {Y : System} {p : ℕ} {s : ℕ → ℕ}

/-- In a marking closed under the rule of (O2) the types of all middle labels of the walk are
marked, by induction on the rank. -/
theorem mid_marked (h : Loop Y p s) {cls : List ℕ} (hc : ∀ i, s i ∈ cls) {k : ℕ} (hk : k < 4)
    {M : Array Bool} (hM : markClosed Y cls k M = true) (i : ℕ) :
    M.getD (Y.info (s i)).mid false = true := by
  obtain ⟨rank, hr⟩ := h.ranked.order k hk
  induction hn : rank i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hn
    have hready : ready M k (Y.info (s i)) = true := by
      refine List.all_eq_true.mpr fun t ht ↦ ?_
      obtain ⟨j, hj, rfl⟩ := hr i t ht
      exact ih _ hj j rfl
    have h1 := List.all_eq_true.mp hM (s i) (hc i)
    rwa [hready, Bool.not_true, Bool.false_or] at h1

/-- All types of the states of the walk belong to each of the four markings. -/
theorem all_marked (h : Loop Y p s) {cls : List ℕ} (hc : ∀ i, s i ∈ cls) {k : ℕ} (hk : k < 4)
    (i : ℕ) {t : ℕ} (ht : t ∈ (Y.info (s i)).all) :
    (marks Y cls k).getD t false = true := by
  obtain ⟨hlt, j, rfl⟩ := h.ranked.all i t ht
  unfold marks
  generalize markLoop Y cls k 1000 (Array.replicate 576 false) = M
  by_cases hM : markClosed Y cls k M = true
  · simp only [hM, ↓reduceIte]
    exact mid_marked h hc hk hM j
  · simp only [hM]
    simp [Array.getD_eq_getD_getElem?, hlt]

/-- The walk survives (O3). -/
theorem mem_kept (h : Loop Y p s) {cls : List ℕ} (hc : ∀ i, s i ∈ cls) (i : ℕ) :
    s i ∈ kept Y cls := by
  refine List.mem_filter.mpr ⟨hc i, List.all_eq_true.mpr fun t ht ↦ ?_⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨all_marked h hc (by omega) i ht, all_marked h hc (by omega) i ht,
    all_marked h hc (by omega) i ht, all_marked h hc (by omega) i ht⟩

/-- A walk inside `S` lies in one class of `S`. -/
theorem mem_class (h : Loop Y p s) {S : Array Bool} (hS : ∀ i, S.getD (s i) false = true) :
    ∃ cls ∈ classes Y.graph S, ∀ i, s i ∈ cls :=
  WinGraph.classesStatement Y.graph S p s h.pos h.periodic h.lt_states hS h.arc

/-- The walk survives one repetition of (O1)–(O3). -/
theorem opStep_getD (h : Loop Y p s) {S : Array Bool} (hS : ∀ i, S.getD (s i) false = true)
    (i : ℕ) : (opStep Y S).getD (s i) false = true := by
  obtain ⟨cls, hcl, hc⟩ := mem_class h hS
  exact getD_setOf (h.lt_states i) (List.mem_flatMap.mpr ⟨cls, hcl, mem_kept h hc i⟩)

/-- **Lemma 9.1.** The states of a closed walk with ranked data survive the operation. -/
theorem operateStatement : OperateStatement := by
  intro Y p s h fuel
  induction fuel with
  | zero => exact fun S hS ↦ hS
  | succ fuel ih =>
    intro S hS i
    rw [operate]
    dsimp only
    split_ifs
    · exact hS i
    · exact ih _ (opStep_getD h hS) i

/-! ### One round -/

/-- The state `i` belongs to `Σ_a` if the pair of `a` and its middle record belongs to `P`. -/
theorem getD_sigma {P : Rel} {a i : ℕ} (hi : i < Y.infos.size)
    (h : P.holds a (Y.info i).centre = true) : (sigma Y P a).getD i false = true := by
  have h1 : Y.info i = Y.infos[i] := by simp [System.info, Array.getD_eq_getD_getElem?, hi]
  rw [h1] at h
  unfold sigma
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi]
  exact h

/-- An entry of a relation given by a function on `0, …, R - 1`. -/
theorem getD_range {α : Type} (g : ℕ → α) (d : α) {R a : ℕ} (ha : a < R) :
    ((Array.range R).map g).getD a d = g a := by
  simp [Array.getD_eq_getD_getElem?, ha]

/-- The set `Q_a` contains all records that occur, if `a` occurs. -/
theorem getD_qSet {R : ℕ} {P : Rel} {ι : Type} {p : ι → ℕ} {s : ι → ℕ → ℕ} {D : ℕ → Prop}
    (hL : ∀ x, Loop Y (p x) (s x)) (hR : ∀ a, D a → a < R)
    (hD : ∀ a, D a ↔ ∃ x i, (Y.info (s x i)).centre = a)
    (hE : ∀ cl : List (List ℕ), (∀ x, ∃ cls ∈ cl, ∀ i, s x i ∈ cls) →
      excluded (cl.map Y.gapsOf) = false)
    (hP : ∀ a b, D a → D b → P.holds a b = true) {a b : ℕ} (ha : D a) (hb : D b) :
    (qSet Y R P a).getD b false = true := by
  unfold qSet
  generalize 100000 = fuel
  simp only [hP a a ha ha, ↓reduceIte]
  have hcl : ∀ x, ∃ cls ∈ classes Y.graph (operate Y fuel (sigma Y P a)), ∀ i, s x i ∈ cls :=
    fun x ↦ mem_class (hL x) (operateStatement Y _ _ (hL x) fuel _ fun i ↦
      getD_sigma ((hL x).lt_infos i) (hP a _ ha ((hD _).mpr ⟨x, i, rfl⟩)))
  generalize classes Y.graph (operate Y fuel (sigma Y P a)) = cl at hcl ⊢
  have hQ : ∀ c, D c → (setOf R (cl.flatMap fun cls ↦
      cls.map fun i ↦ (Y.info i).centre)).getD c false = true := by
    intro c hc
    obtain ⟨x, i, rfl⟩ := (hD c).mp hc
    obtain ⟨cls, h1, h2⟩ := hcl x
    exact getD_setOf (hR _ hc) (List.mem_flatMap.mpr ⟨cls, h1, List.mem_map.mpr ⟨_, h2 i, rfl⟩⟩)
  rw [hE cl hcl, hQ a ha]
  exact hQ b hb

/-- One replacement (9.1) keeps `D × D ⊆ P`. -/
theorem roundStatement : RoundStatement := by
  intro Y R P ι p s D hL hR hD hE hP a b ha hb
  have key : ∀ a b, D a → D b →
      Rel.holds ((Array.range R).map (qSet Y R P)) a b = true := by
    intro a b ha hb
    unfold Rel.holds
    rw [getD_range _ _ (hR a ha)]
    exact getD_qSet hL hR hD hE hP ha hb
  unfold WinSpec.round
  dsimp only
  rw [Rel.holds, getD_range _ _ (hR a ha), getD_range _ _ (hR b hb), key a b ha hb, key b a hb ha]
  rfl

end RecRound
end PfaffianPermutation
end GraphPuzzles
