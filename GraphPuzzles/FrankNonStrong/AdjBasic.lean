module

public import GraphPuzzles.FrankNonStrong.StatementsAdj
public import GraphPuzzles.FrankPermutation.FMarksBasic
public import GraphPuzzles.FrankPermutation.FOrientMain
public import GraphPuzzles.FrankPermutation.FColourMain

@[expose] public section

/-!
# Section 3: local tools

The three edges at a vertex (`Star`), divergences and degrees in terms of them, restoring and
deleting vertices in a colouring of a shore, and critical edges in terms of colourings of shores.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Adj

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation FrankPermutation.FMarks
open FrankPermutation.FColour (ends degree_eq_ends degreeIn_eq_ends)

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem at_left {e : E} {a b : V} (h : G.Joins e a b) : AtVertex G e a := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  exacts [⟨0, h⟩, ⟨1, h⟩]

theorem at_right {e : E} {a b : V} (h : G.Joins e a b) : AtVertex G e b := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  exacts [⟨1, h⟩, ⟨0, h⟩]

theorem at_iff {e : E} {w : V} : AtVertex G e w ↔ G.endAt e 0 = w ∨ G.endAt e 1 = w := by
  unfold AtVertex
  rw [Fin.exists_fin_two]

theorem at_joins {e : E} {a b w : V} (h : G.Joins e a b) : AtVertex G e w ↔ w = a ∨ w = b := by
  rw [at_iff]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> constructor <;> rintro (h | h) <;> simp [h]

theorem joins_of_at {e : E} {a : V} (h : AtVertex G e a) : ∃ b, G.Joins e a b := by
  rcases at_iff.1 h with h | h
  exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr ⟨rfl, h⟩⟩]

theorem joins_ne (hs : G.IsSimple) {e : E} {a b : V} (h : G.Joins e a b) : a ≠ b := by
  have := hs.loopless e
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [this, this.symm]

theorem joins_symm {e : E} {a b : V} (h : G.Joins e a b) : G.Joins e b a := Or.symm h

theorem joins_inj (hs : G.IsSimple) {e f : E} {a b : V} (h : G.Joins e a b) (h' : G.Joins f a b) :
    e = f := by
  refine hs.no_parallel e f ?_
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exacts [h', h'.symm]

/-- Two different edges have at most one common end. -/
theorem eq_of_at (hs : G.IsSimple) {e f : E} {a b : V} (hab : a ≠ b) (h1 : AtVertex G e a)
    (h2 : AtVertex G e b) (h3 : AtVertex G f a) (h4 : AtVertex G f b) : e = f := by
  obtain ⟨x, hx⟩ := joins_of_at h1
  obtain ⟨y, hy⟩ := joins_of_at h3
  have hx' : b = x := ((at_joins hx).1 h2).resolve_left hab.symm
  have hy' : b = y := ((at_joins hy).1 h4).resolve_left hab.symm
  subst hx'; subst hy'
  exact joins_inj hs hx hy

theorem meets_joins {S : Finset V} {e : E} {a b : V} (h : G.Joins e a b) :
    Meets G S e ↔ a ∈ S ∨ b ∈ S := by
  unfold Meets
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  exact or_comm

theorem inside_joins {S : Finset V} {e : E} {a b : V} (h : G.Joins e a b) :
    Inside G S e ↔ a ∈ S ∧ b ∈ S := by
  unfold Inside
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  exact and_comm

theorem crosses_joins {S : Finset V} {e : E} {a b : V} (h : G.Joins e a b) :
    Crosses G S e ↔ (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) := by
  unfold Crosses
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h']
  · rw [h, h']; tauto

theorem meets_of_at {S : Finset V} {e : E} {a : V} (h : AtVertex G e a) (ha : a ∈ S) :
    Meets G S e := by
  obtain ⟨b, hb⟩ := joins_of_at h
  exact (meets_joins hb).2 (.inl ha)

theorem exists_at_of_meets {S : Finset V} {e : E} (h : Meets G S e) :
    ∃ a ∈ S, AtVertex G e a := by
  rcases h with h | h
  exacts [⟨_, h, 0, rfl⟩, ⟨_, h, 1, rfl⟩]

/-! ### The three edges at a vertex -/

/-- `a`, `b`, `d` are the three edges at `v`. -/
structure Star (G : LoopMultigraph V E) (v : V) (a b d : E) : Prop where
  atA : AtVertex G a v
  atB : AtVertex G b v
  atD : AtVertex G d v
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d
  only : ∀ f, AtVertex G f v → f = a ∨ f = b ∨ f = d

theorem one_le_ends {e : E} {v : V} (h : AtVertex G e v) : 1 ≤ ends G v e := by
  unfold ends
  rcases at_iff.1 h with h | h <;> simp [h]

theorem ends_eq_one (hs : G.IsSimple) {e : E} {v : V} (h : AtVertex G e v) : ends G v e = 1 := by
  have h' := hs.loopless e
  unfold ends
  rcases at_iff.1 h with h | h
  · simp [h, show G.endAt e 1 ≠ v from fun h1 ↦ h' (h.trans h1.symm)]
  · simp [h, show G.endAt e 0 ≠ v from fun h1 ↦ h' (h1.trans h.symm)]

theorem ends_eq_zero {e : E} {v : V} (h : ¬ AtVertex G e v) : ends G v e = 0 := by
  rw [at_iff, not_or] at h
  simp [ends, h.1, h.2]

theorem star_of {v : V} (h3 : G.degree v = 3) {a b d : E}
    (ha : AtVertex G a v) (hb : AtVertex G b v) (hd : AtVertex G d v) (ab : a ≠ b) (ad : a ≠ d)
    (bd : b ≠ d) : Star G v a b d := by
  refine ⟨ha, hb, hd, ab, ad, bd, fun f hf ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have h := Finset.sum_le_sum_of_subset (f := ends G v) (Finset.subset_univ ({f, a, b, d} : Finset E))
  rw [← degree_eq_ends, h3, Finset.sum_insert (by simp [hcon]), Finset.sum_insert (by simp [ab, ad]),
    Finset.sum_insert (by simp [bd]), Finset.sum_singleton] at h
  have := one_le_ends ha
  have := one_le_ends hb
  have := one_le_ends hd
  have := one_le_ends hf
  omega

theorem exists_star (hs : G.IsSimple) {v : V} (h3 : G.degree v = 3) : ∃ a b d, Star G v a b d := by
  classical
  have h : (Finset.univ.filter fun e ↦ AtVertex G e v).card = 3 := by
    rw [← h3, degree_eq_ends, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : AtVertex G e v
    · simp [he, ends_eq_one hs he]
    · simp [he, ends_eq_zero he]
  obtain ⟨a, b, d, ab, ad, bd, h⟩ := Finset.card_eq_three.1 h
  have h' : ∀ f, AtVertex G f v ↔ f = a ∨ f = b ∨ f = d := fun f ↦ by
    have := Finset.ext_iff.1 h f
    simpa using this
  exact ⟨a, b, d, (h' a).2 (by simp), (h' b).2 (by simp), (h' d).2 (by simp), ab, ad, bd,
    fun f ↦ (h' f).1⟩

namespace Star

variable {v : V} {a b d : E}

theorem swap (h : Star G v a b d) : Star G v b a d :=
  ⟨h.atB, h.atA, h.atD, h.ab.symm, h.bd, h.ad, fun f hf ↦ by have := h.only f hf; tauto⟩

theorem rot (h : Star G v a b d) : Star G v b d a :=
  ⟨h.atB, h.atD, h.atA, h.bd, h.ab.symm, h.ad.symm, fun f hf ↦ by have := h.only f hf; tauto⟩

theorem at_iff (h : Star G v a b d) {f : E} : AtVertex G f v ↔ f = a ∨ f = b ∨ f = d :=
  ⟨h.only f, by rintro (rfl | rfl | rfl); exacts [h.atA, h.atB, h.atD]⟩

theorem sum_eq {M : Type*} [AddCommMonoid M] (h : Star G v a b d) (g : E → M)
    (hg : ∀ f, ¬ AtVertex G f v → g f = 0) : ∑ f, g f = g a + g b + g d := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, d} : Finset E)) fun f _ hf ↦ hg f fun h' ↦ by
    have := h.only f h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    exact hf this]
  rw [Finset.sum_insert (by simp [h.ab, h.ad]), Finset.sum_insert (by simp [h.bd]),
    Finset.sum_singleton, add_assoc]

theorem div (h : Star G v a b d) (w : E → ℤ) :
    divergence G w v = ov G w a v + ov G w b v + ov G w d v := by
  rw [div_eq]
  refine h.sum_eq _ fun f hf ↦ ?_
  rw [Adj.at_iff, not_or] at hf
  simp [ov, hf.1, hf.2]

theorem degreeIn (hs : G.IsSimple) (h : Star G v a b d) (F : Finset E) :
    G.degreeIn F v = (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) +
      (if d ∈ F then 1 else 0) := by
  rw [degreeIn_eq_ends, ← Finset.univ_inter F, ← Finset.sum_ite_mem,
    h.sum_eq _ fun f hf ↦ by simp [ends_eq_zero hf]]
  simp [ends_eq_one hs h.atA, ends_eq_one hs h.atB, ends_eq_one hs h.atD]

theorem colours {S : Finset V} {c : E → Fin 3} (h : Star G v a b d) (hc : IsShoreColouring G S c)
    (hv : v ∈ S) : c a ≠ c b ∧ c a ≠ c d ∧ c b ≠ c d :=
  ⟨hc.1 v hv a b h.ab h.atA h.atB, hc.1 v hv a d h.ad h.atA h.atD,
    hc.1 v hv b d h.bd h.atB h.atD⟩

end Star

/-- The three edges at a vertex of a coloured shore, in the order of the colours. -/
theorem cstar (hG : IsSnark G) {S : Finset V} {c : E → Fin 3} (hc : IsShoreColouring G S c) {w : V}
    (hw : w ∈ S) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    ∃ a b d, Star G w a b d ∧ c a = X ∧ c b = Y ∧ c d = Z := by
  obtain ⟨a, b, d, h⟩ := exists_star hG.simple (hG.cubic w)
  have h' := h.colours hc hw
  have key : ∀ X Y Z x y z : Fin 3, X ≠ Y → X ≠ Z → Y ≠ Z → x ≠ y ∧ x ≠ z ∧ y ≠ z →
      (x = X ∧ y = Y ∧ z = Z) ∨ (x = X ∧ z = Y ∧ y = Z) ∨ (y = X ∧ x = Y ∧ z = Z) ∨
      (y = X ∧ z = Y ∧ x = Z) ∨ (z = X ∧ x = Y ∧ y = Z) ∨ (z = X ∧ y = Y ∧ x = Z) := by decide
  rcases key X Y Z _ _ _ hXY hXZ hYZ h' with h1 | h1 | h1 | h1 | h1 | h1
  · exact ⟨a, b, d, h, h1⟩
  · exact ⟨a, d, b, h.swap.rot, h1⟩
  · exact ⟨b, a, d, h.swap, h1⟩
  · exact ⟨b, d, a, h.rot, h1⟩
  · exact ⟨d, a, b, h.rot.rot, h1⟩
  · exact ⟨d, b, a, h.rot.swap, h1⟩

/-! ### Values at a vertex -/

theorem valueAt_eq (hs : G.IsSimple) (U : E → ℤ) (e : E) (v : V) : valueAt G U e v = ov G U e v := by
  have h := hs.loopless e
  unfold valueAt ov
  by_cases h0 : G.endAt e 0 = v
  · simp [h0, show G.endAt e 1 ≠ v from fun h1 ↦ h (h0.trans h1.symm)]
  · by_cases h1 : G.endAt e 1 = v <;> simp [h0, h1]

theorem ov_opp (hs : G.IsSimple) (w : E → ℤ) {e : E} {x y : V} (h : G.Joins e x y) :
    ov G w e x = -ov G w e y := ov_joins hs.loopless w h

theorem ov_cases (hs : G.IsSimple) (w : E → ℤ) {e : E} {x : V} (h : AtVertex G e x) :
    ov G w e x = w e ∨ ov G w e x = -w e := by
  have h' := hs.loopless e
  unfold ov
  rcases at_iff.1 h with h | h
  · simp [h, show G.endAt e 1 ≠ x from fun h1 ↦ h' (h.trans h1.symm)]
  · simp [h, show G.endAt e 0 ≠ x from fun h1 ↦ h' (h1.trans h.symm)]

theorem ov_zero {w : E → ℤ} {e : E} (h : w e = 0) (x : V) : ov G w e x = 0 := by
  simp [ov, h]

theorem ov_congr {w w' : E → ℤ} {e : E} (h : w e = w' e) (x : V) : ov G w e x = ov G w' e x := by
  simp [ov, h]

theorem innerEnd_eq {S : Finset V} {e : E} {a b : V} (h : G.Joins e a b) (ha : a ∈ S) (hb : b ∉ S) :
    innerEnd G S e = a := by
  unfold innerEnd
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, ha]
  · simp [h, h', hb]

/-! ### Restoring and deleting vertices -/

/-- Restoring the vertex `t`. -/
theorem restore {S : Finset V} {c c' : E → Fin 3} {t : V} {a b d : E} (hc : IsShoreColouring G S c)
    (ht : Star G t a b d) (h1 : ∀ f, Meets G S f → c' f = c f)
    (h2 : c' a ≠ c' b ∧ c' a ≠ c' d ∧ c' b ≠ c' d)
    (h3 : ∀ f, ¬ Meets G (insert t S) f → c' f = 0) : IsShoreColouring G (insert t S) c' := by
  refine ⟨fun v hv e f hef he hf ↦ ?_, h3⟩
  rcases Finset.mem_insert.1 hv with rfl | hv
  · obtain ⟨h12, h13, h23⟩ := h2
    rcases ht.only e he with rfl | rfl | rfl <;> rcases ht.only f hf with rfl | rfl | rfl <;>
      first | exact absurd rfl hef | assumption | (apply Ne.symm; assumption)
  · rw [h1 e (meets_of_at he hv), h1 f (meets_of_at hf hv)]
    exact hc.1 v hv e f hef he hf

/-- The colouring restricted to a smaller shore. -/
def cutDown (G : LoopMultigraph V E) (T : Finset V) (c : E → Fin 3) (f : E) : Fin 3 :=
  if Meets G T f then c f else 0

theorem cutDown_of {T : Finset V} (c : E → Fin 3) {f : E} (h : Meets G T f) :
    cutDown G T c f = c f := by simp [cutDown, h]

theorem cutDown_shore {S T : Finset V} {c : E → Fin 3} (hc : IsShoreColouring G S c) (hT : T ⊆ S) :
    IsShoreColouring G T (cutDown G T c) := by
  refine ⟨fun v hv e f hef he hf ↦ ?_, fun e he ↦ by simp [cutDown, he]⟩
  rw [cutDown_of c (meets_of_at he hv), cutDown_of c (meets_of_at hf hv)]
  exact hc.1 v (hT hv) e f hef he hf

/-! ### Critical edges -/

theorem critical_iff (hr : ColourRestrictStatement.{u, v}) (hG : IsSnark G) {e : E} {a b : V}
    (h : G.Joins e a b) :
    IsCriticalEdge G e ↔ ∃ c, IsShoreColouring G ({a, b} : Finset V)ᶜ c := by
  classical
  have h' := (hr V E G ({a, b} : Finset V)ᶜ hG.cubic hG.simple).2.2
  have hne := joins_ne hG.simple h
  unfold IsCriticalEdge IsNonRemovable
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · simp only [ne_eq, hne, not_false_eq_true, true_and]; convert h'
  · rw [Finset.pair_comm]
    simp only [ne_eq, hne.symm, not_false_eq_true, true_and]; convert h'

/-! ### The edges of a small cut -/

/-- If every edge of the cut is in a list that is not longer than the size of the cut, the list has
no repetitions and is the cut. -/
theorem ports_eq {S : Finset V} {L : List E} (h : ∀ f, Crosses G S f → f ∈ L)
    (hL : L.length ≤ cutCard G S) : L.Nodup ∧ ports G S = L.toFinset := by
  have hsub : ports G S ⊆ L.toFinset := fun f hf ↦ by
    simp only [ports, Finset.mem_filter] at hf
    exact List.mem_toFinset.2 (h f hf.2)
  have h1 : L.toFinset.card ≤ L.length := L.toFinset_card_le
  have h2 : (ports G S).card = cutCard G S := rfl
  have h3 := Finset.card_le_card hsub
  exact ⟨List.dedup_eq_self.1 (List.Sublist.eq_of_length (List.dedup_sublist L)
      (by rw [← List.card_toFinset]; omega)),
    Finset.eq_of_subset_of_card_le hsub (by omega)⟩

theorem crosses_compl {S : Finset V} {f : E} : Crosses G Sᶜ f ↔ Crosses G S f := by
  unfold Crosses
  simp only [Finset.mem_compl, not_not]
  tauto

theorem ports_compl (S : Finset V) : ports G Sᶜ = ports G S := by
  ext f; simp [ports, crosses_compl]

theorem mem_ports {S : Finset V} {f : E} : f ∈ ports G S ↔ Crosses G S f := by simp [ports]

/-- A set with fewer than five vertices contains no circuit, so its cut is large. -/
theorem small_cut (hb : SnarkBasicStatement.{u, v}) (hG : IsSnark G) {S : Finset V}
    (h0 : S.Nonempty) (h : S.card < 5) : S.card + 2 ≤ cutCard G S := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := (hb V E G).2 hG
  exact h2 S h0 fun hc ↦ by have := h1 5 hG.girth S hc; omega

end Adj
end FrankNonStrong
end GraphPuzzles
