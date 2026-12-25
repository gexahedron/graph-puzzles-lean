module

public import GraphPuzzles.CompatibleDecompositions.OddWeights
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Enumerations of an odd cycle, placements and moves (Section 4)

* `arcL f k = [f 0, …, f (k-1)]`, with its consecutive pairs (`adjL_arcL`).
* `OddCyc adj V m`: positions of a cycle of length `n = 2m+1` indexed by `ZMod n`; it is built
  from a listing of an `IsCyc` cycle (`OddCyc.ofListing`), and `C.pt g c` is the position `g + c`.
* The placement `plc g = {g+2, g+4, …, g+2m}` has the double gap `{g, g+1}`.  With
  `plcR g = {g+4, …, g+2m}` we have `plc g = plcR g ∪ {g+2}` and `plc (g+2) = plcR g ∪ {g+1}`:
  the move `g+2 → g+1` and its inverse (`plc_eq_insert`, `plc_add_two`, `move_cfg`).
* `evens L` collects the entries of `L` in even places; `plc (-1)` is `evens` of the listing
  `1, 2, …, 2m` (`plc_neg_one`), the placement `{1, 3, …, 2m-1}` of Lemma 4.2.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Lists given by a function -/

section Arc

/-- The list `[f 0, f 1, …, f (k-1)]`. -/
def arcL (f : ℕ → α) : ℕ → List α
  | 0 => []
  | k + 1 => f 0 :: arcL (fun i ↦ f (i + 1)) k

@[simp] theorem arcL_zero (f : ℕ → α) : arcL f 0 = [] := rfl

theorem arcL_succ (f : ℕ → α) (k : ℕ) : arcL f (k + 1) = f 0 :: arcL (fun i ↦ f (i + 1)) k :=
  rfl

theorem length_arcL : ∀ (f : ℕ → α) (k : ℕ), (arcL f k).length = k
  | _, 0 => rfl
  | f, k + 1 => by rw [arcL_succ, List.length_cons, length_arcL]

theorem mem_arcL : ∀ {f : ℕ → α} {k : ℕ} {u : α}, u ∈ arcL f k ↔ ∃ i < k, f i = u
  | _, 0, _ => by simp
  | f, k + 1, u => by
    rw [arcL_succ, List.mem_cons, mem_arcL]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨i + 1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

theorem arcL_congr : ∀ {f f' : ℕ → α} {k : ℕ}, (∀ i < k, f i = f' i) → arcL f k = arcL f' k
  | _, _, 0, _ => rfl
  | f, f', k + 1, h => by
    rw [arcL_succ, arcL_succ, h 0 (by omega), arcL_congr fun i hi ↦ h (i + 1) (by omega)]

theorem arcL_add : ∀ (f : ℕ → α) (a b : ℕ),
    arcL f (a + b) = arcL f a ++ arcL (fun i ↦ f (a + i)) b
  | f, 0, b => by simp
  | f, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega, arcL_succ, arcL_succ, arcL_add _ a b,
      List.cons_append]
    congr 2
    exact arcL_congr fun i _ ↦ by congr 1; omega

theorem nodup_arcL : ∀ {f : ℕ → α} {k : ℕ}, (∀ i < k, ∀ j < k, f i = f j → i = j) →
    (arcL f k).Nodup
  | _, 0, _ => List.nodup_nil
  | f, k + 1, h => by
    rw [arcL_succ, List.nodup_cons, mem_arcL]
    refine ⟨?_, nodup_arcL fun i hi j hj e ↦ by
      have := h (i + 1) (by omega) (j + 1) (by omega) e; omega⟩
    rintro ⟨i, hi, e⟩
    have := h (i + 1) (by omega) 0 (by omega) e
    omega

theorem adjL_arcL : ∀ {f : ℕ → α} {k : ℕ} {u v : α},
    adjL (arcL f k) u v ↔ ∃ i, i + 1 < k ∧ (u = f i ∧ v = f (i + 1) ∨ u = f (i + 1) ∧ v = f i)
  | _, 0, _, _ => by simp [adjL_nil]
  | _, 1, _, _ => by simp [arcL, adjL_single]
  | f, k + 2, u, v => by
    rw [show arcL f (k + 2) = f 0 :: f 1 :: arcL (fun i ↦ f (i + 2)) k from rfl,
      adjL_cons_cons,
      show adjL (f 1 :: arcL (fun i ↦ f (i + 2)) k) u v ↔
        adjL (arcL (fun i ↦ f (i + 1)) (k + 1)) u v from Iff.rfl, adjL_arcL]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, h⟩
      · exact ⟨i + 1, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases i with _ | i
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩

theorem arcL_getD : ∀ (L : List α) (s : α), arcL (fun i ↦ L.getD i s) L.length = L
  | [], _ => rfl
  | x :: L, s => by
    rw [List.length_cons, arcL_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [arcL_getD L s]

/-- The entries of a list in even places. -/
def evens : List α → Finset α
  | [] => ∅
  | [x] => {x}
  | x :: _ :: L => insert x (evens L)

theorem evens_cons_cons (x y : α) (L : List α) : evens (x :: y :: L) = insert x (evens L) := rfl

theorem evens_arcL : ∀ (f : ℕ → α) (l : ℕ),
    evens (arcL f (2 * l)) = (range l).image fun k ↦ f (2 * k)
  | f, 0 => by simp [evens]
  | f, l + 1 => by
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by omega,
      show arcL f (2 * l + 1 + 1) = f 0 :: f 1 :: arcL (fun i ↦ f (i + 2)) (2 * l) from rfl,
      evens_cons_cons, evens_arcL]
    ext u
    simp only [mem_insert, mem_image, mem_range]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨k + 1, by omega, by congr 1⟩
    · rintro ⟨k, hk, rfl⟩
      rcases k with _ | k
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, by congr 1⟩

theorem evens_subset : ∀ (L : List α), evens L ⊆ L.toFinset
  | [] => by simp [evens]
  | [x] => by simp [evens]
  | x :: y :: L => by
    rw [evens_cons_cons]
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp
    · have := evens_subset L hu
      simp only [List.mem_toFinset] at this ⊢
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)

end Arc

/-! ### Arithmetic in `ZMod n` -/

section ZModArith

variable {N : ℕ}

theorem natCast_inj_lt {a b : ℕ} (ha : a < N) (hb : b < N) : ((a : ZMod N) = b) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem natCast_eq_succ_iff {a b : ℕ} (ha : a < N) (hb : b < N) :
    (b : ZMod N) = (a : ZMod N) + 1 ↔ (b = a + 1 ∨ (a + 1 = N ∧ b = 0)) := by
  have e : (a : ZMod N) + 1 = ((a + 1 : ℕ) : ZMod N) := by push_cast; ring
  rw [e]
  rcases Nat.lt_or_ge (a + 1) N with h | h
  · rw [natCast_inj_lt hb h]; omega
  · have h' : a + 1 = N := by omega
    rw [h', ZMod.natCast_self, ← Nat.cast_zero, natCast_inj_lt hb (by omega)]
    omega

end ZModArith

/-! ### Enumerations of odd cycles -/

/-- The positions of a cycle of length `2m+1`, indexed by `ZMod (2m+1)` around the cycle. -/
structure OddCyc (adj : α → α → Prop) (V : Finset α) (m : ℕ) where
  e : ZMod (2 * m + 1) → α
  inj : Function.Injective e
  mem : ∀ k, e k ∈ V
  surj : ∀ v ∈ V, ∃ k, e k = v
  adj_iff : ∀ k l, adj (e k) (e l) ↔ (l = k + 1 ∨ k = l + 1)

namespace OddCyc

variable {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m)

/-- The position `g + c`. -/
def pt (g : ZMod (2 * m + 1)) (c : ℕ) : α := C.e (g + (c : ZMod (2 * m + 1)))

theorem pt_mem (g : ZMod (2 * m + 1)) (c : ℕ) : C.pt g c ∈ V := C.mem _

theorem pt_zero (g : ZMod (2 * m + 1)) : C.pt g 0 = C.e g := by simp [pt]

theorem pt_eq_iff (g : ZMod (2 * m + 1)) {a b : ℕ} (ha : a < 2 * m + 1) (hb : b < 2 * m + 1) :
    C.pt g a = C.pt g b ↔ a = b := by
  rw [pt, pt, C.inj.eq_iff, add_right_inj, natCast_inj_lt ha hb]

theorem pt_ne (g : ZMod (2 * m + 1)) {a b : ℕ} (ha : a < 2 * m + 1) (hb : b < 2 * m + 1)
    (h : a ≠ b) : C.pt g a ≠ C.pt g b := fun e ↦ h ((C.pt_eq_iff g ha hb).mp e)

theorem adj_pt (g : ZMod (2 * m + 1)) {a b : ℕ} (ha : a < 2 * m + 1) (hb : b < 2 * m + 1) :
    adj (C.pt g a) (C.pt g b) ↔
      (b = a + 1 ∨ a = b + 1 ∨ (a = 2 * m ∧ b = 0) ∨ (b = 2 * m ∧ a = 0)) := by
  rw [pt, pt, C.adj_iff]
  have e1 : g + (b : ZMod (2 * m + 1)) = g + a + 1 ↔ (b : ZMod (2 * m + 1)) = a + 1 := by
    constructor <;> intro h <;> linear_combination h
  have e2 : g + (a : ZMod (2 * m + 1)) = g + b + 1 ↔ (a : ZMod (2 * m + 1)) = b + 1 := by
    constructor <;> intro h <;> linear_combination h
  rw [e1, e2, natCast_eq_succ_iff ha hb, natCast_eq_succ_iff hb ha]
  omega

theorem exists_pt (g : ZMod (2 * m + 1)) {v : α} (hv : v ∈ V) :
    ∃ c, c < 2 * m + 1 ∧ v = C.pt g c := by
  obtain ⟨k, rfl⟩ := C.surj v hv
  refine ⟨(k - g).val, ZMod.val_lt _, ?_⟩
  rw [pt, ZMod.natCast_zmod_val]
  congr 1; ring

theorem pt_add (g : ZMod (2 * m + 1)) (a b : ℕ) : C.pt (g + a) b = C.pt g (a + b) := by
  rw [pt, pt]; congr 1; push_cast; ring

theorem pt_wrap (g : ZMod (2 * m + 1)) (c : ℕ) : C.pt g (c + (2 * m + 1)) = C.pt g c := by
  rw [pt, pt]; congr 1
  have : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination this

theorem adj_pt_symm (g : ZMod (2 * m + 1)) {a b : ℕ} (h : adj (C.pt g a) (C.pt g b)) :
    adj (C.pt g b) (C.pt g a) := by
  rw [pt, pt, C.adj_iff] at h ⊢; tauto

/-! ### Placements and moves -/

/-- The placement `{g+2, g+4, …, g+2m}`, whose double gap is `{g, g+1}`. -/
def plc (g : ZMod (2 * m + 1)) : Finset α := (range m).image fun k ↦ C.pt g (2 * k + 2)

/-- The positions `g+4, …, g+2m` that a placement keeps under the move `g+2 → g+1`. -/
def plcR (g : ZMod (2 * m + 1)) : Finset α := (range (m - 1)).image fun k ↦ C.pt g (2 * k + 4)

theorem mem_plc {g : ZMod (2 * m + 1)} {u : α} :
    u ∈ C.plc g ↔ ∃ k, k < m ∧ C.pt g (2 * k + 2) = u := by
  simp [plc]

theorem mem_plcR {g : ZMod (2 * m + 1)} {u : α} :
    u ∈ C.plcR g ↔ ∃ k, k < m - 1 ∧ C.pt g (2 * k + 4) = u := by
  simp [plcR]

theorem pt1_notMem_plcR (g : ZMod (2 * m + 1)) : C.pt g 1 ∉ C.plcR g := by
  rw [mem_plcR]
  rintro ⟨k, hk, e⟩
  have := (C.pt_eq_iff g (by omega) (by omega)).mp e
  omega

theorem pt2_notMem_plcR (g : ZMod (2 * m + 1)) : C.pt g 2 ∉ C.plcR g := by
  rw [mem_plcR]
  rintro ⟨k, hk, e⟩
  have := (C.pt_eq_iff g (by omega) (by omega)).mp e
  omega

theorem plc_eq_insert (hm : 1 ≤ m) (g : ZMod (2 * m + 1)) :
    C.plc g = insert (C.pt g 2) (C.plcR g) := by
  ext u
  rw [mem_insert, mem_plc, mem_plcR]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr ⟨k, by omega, by congr 1⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨k + 1, by omega, by congr 1⟩

theorem plc_add_two (hm : 1 ≤ m) (g : ZMod (2 * m + 1)) :
    C.plc (g + ((2 : ℕ) : ZMod (2 * m + 1))) = insert (C.pt g 1) (C.plcR g) := by
  ext u
  rw [mem_insert, mem_plc, mem_plcR]
  simp only [pt_add]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hkm : k + 1 = m
    · left
      rw [show 2 + (2 * k + 2) = 1 + (2 * m + 1) by omega, pt_wrap]
    · exact Or.inr ⟨k, by omega, by congr 1; omega⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨m - 1, by omega, ?_⟩
      rw [show 2 + (2 * (m - 1) + 2) = 1 + (2 * m + 1) by omega, pt_wrap]
    · exact ⟨k, by omega, by congr 1; omega⟩

/-- Offsets of the positions of `{g+1, g+2} ∪ plcR g`. -/
theorem mem_moveSet (hm : 1 ≤ m) {g : ZMod (2 * m + 1)} {u : α}
    (hu : u ∈ insert (C.pt g 1) (insert (C.pt g 2) (C.plcR g))) :
    ∃ c, c < 2 * m + 1 ∧ u = C.pt g c ∧ (c = 1 ∨ c = 2 ∨ (4 ≤ c ∧ c ≤ 2 * m ∧ c % 2 = 0)) := by
  rw [mem_insert, mem_insert, mem_plcR] at hu
  rcases hu with rfl | rfl | ⟨k, hk, rfl⟩
  · exact ⟨1, by omega, rfl, by omega⟩
  · exact ⟨2, by omega, rfl, by omega⟩
  · exact ⟨2 * k + 4, by omega, rfl, by omega⟩

/-- The only adjacent pair in `{g+1, g+2} ∪ plcR g` is `{g+1, g+2}`. -/
theorem moveSet_adj (hm : 1 ≤ m) {g : ZMod (2 * m + 1)} {u v : α}
    (hu : u ∈ insert (C.pt g 1) (insert (C.pt g 2) (C.plcR g)))
    (hv : v ∈ insert (C.pt g 1) (insert (C.pt g 2) (C.plcR g))) (h : adj u v) :
    (u = C.pt g 1 ∧ v = C.pt g 2) ∨ (u = C.pt g 2 ∧ v = C.pt g 1) := by
  obtain ⟨a, ha, rfl, ha'⟩ := C.mem_moveSet hm hu
  obtain ⟨b, hb, rfl, hb'⟩ := C.mem_moveSet hm hv
  rw [C.adj_pt g ha hb] at h
  rw [C.pt_eq_iff g ha (by omega), C.pt_eq_iff g ha (by omega), C.pt_eq_iff g hb (by omega),
    C.pt_eq_iff g hb (by omega)]
  omega

/-- The faces of the move `g+2 ↔ g+1`: a dimer on `{g+1, g+2}` and singletons on `plcR g`. -/
theorem move_cfg (hm : 1 ≤ m) (g : ZMod (2 * m + 1)) {q : α → Palette}
    (hq : q (C.pt g 2) = (q (C.pt g 1)).compl) :
    CfgOK adj V (insert (C.pt g 1) (insert (C.pt g 2) (C.plcR g))) q := by
  refine ⟨fun u hu ↦ ?_, fun u hu v hv h ↦ ?_, fun u hu v hv w hw h1 h2 ↦ ?_⟩
  · obtain ⟨c, -, rfl, -⟩ := C.mem_moveSet hm hu
    exact C.pt_mem g c
  · rcases C.moveSet_adj hm hu hv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq
    · rw [hq, Palette.compl_compl]
  · rcases C.moveSet_adj hm hu hv h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases C.moveSet_adj hm hv hw h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    all_goals first
      | rfl
      | exact absurd h3 (C.pt_ne g (by omega) (by omega) (by omega))

theorem plc_indep (g : ZMod (2 * m + 1)) {u v : α} (hu : u ∈ C.plc g) (hv : v ∈ C.plc g) :
    ¬ adj u v := by
  rw [mem_plc] at hu hv
  obtain ⟨k, hk, rfl⟩ := hu
  obtain ⟨l, hl, rfl⟩ := hv
  rw [C.adj_pt g (by omega) (by omega)]
  omega

theorem plc_subset (g : ZMod (2 * m + 1)) : C.plc g ⊆ V := by
  intro u hu; obtain ⟨k, -, rfl⟩ := C.mem_plc.mp hu; exact C.pt_mem _ _

theorem plcR_subset (g : ZMod (2 * m + 1)) : C.plcR g ⊆ V := by
  intro u hu; obtain ⟨k, -, rfl⟩ := C.mem_plcR.mp hu; exact C.pt_mem _ _

/-- Every residue is reached from `g₀` by steps of two. -/
theorem exists_two_mul (g0 g : ZMod (2 * m + 1)) :
    ∃ k : ℕ, g = g0 + ((2 * k : ℕ) : ZMod (2 * m + 1)) := by
  refine ⟨(m + 1) * (g - g0).val, ?_⟩
  have h0 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at h0 ⊢
  rw [ZMod.natCast_zmod_val]
  linear_combination (g0 - g) * h0

/-! ### Enumerations from listings -/

theorem getD_append_single (L : List α) (s : α) (i : ℕ) : (L ++ [s]).getD i s = L.getD i s := by
  rcases Nat.lt_or_ge i L.length with h | h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default _ _ h]
    rcases Nat.lt_or_ge (i - L.length) 1 with h' | h'
    · rw [show i - L.length = 0 by omega]; rfl
    · exact List.getD_eq_default _ _ (by simpa using h')

end OddCyc

/-! ### The neighbourhood of a triple -/

/-- The data around a position `x` of a cycle used for the triple `{b, x, a}` in Step 1 of
Lemma 4.2: `c, a, x, b, d` are five consecutive positions and `R` lists the others in order. -/
structure TriFrame (adj : α → α → Prop) (V : Finset α) (x a b c d : α) (R : List α) : Prop where
  memV : ∀ u, u ∈ V ↔ (u = x ∨ u = a ∨ u = b ∨ u = c ∨ u = d ∨ u ∈ R)
  nxa : x ≠ a
  nxb : x ≠ b
  nxc : x ≠ c
  nxd : x ≠ d
  nab : a ≠ b
  nac : a ≠ c
  nad : a ≠ d
  nbc : b ≠ c
  nbd : b ≠ d
  ncd : c ≠ d
  xR : x ∉ R
  aR : a ∉ R
  bR : b ∉ R
  cR : c ∉ R
  dR : d ∉ R
  nodup : R.Nodup
  adj_xa : adj x a
  adj_ax : adj a x
  adj_xb : adj x b
  adj_bx : adj b x
  adj_ac : adj a c
  adj_bd : adj b d
  nbr_x : ∀ v ∈ V, (adj x v ∨ adj v x) → v = a ∨ v = b
  nbr_a : ∀ v ∈ V, (adj a v ∨ adj v a) → v = x ∨ v = c
  nbr_b : ∀ v ∈ V, (adj b v ∨ adj v b) → v = x ∨ v = d
  adjR : ∀ u ∈ R, ∀ v ∈ R, adj u v ↔ adjL R u v

namespace OddCyc

variable {adj : α → α → Prop} {V : Finset α} {m : ℕ} (C : OddCyc adj V m)

theorem mem_arcR {g : ZMod (2 * m + 1)} {u : α} :
    u ∈ arcL (fun i ↦ C.pt g (3 + i)) (2 * m - 4) ↔ ∃ i, i < 2 * m - 4 ∧ C.pt g (3 + i) = u :=
  mem_arcL

theorem triFrame (hm : 2 ≤ m) (g : ZMod (2 * m + 1)) :
    TriFrame adj V (C.pt g 0) (C.pt g 1) (C.pt g (2 * m)) (C.pt g 2) (C.pt g (2 * m - 1))
      (arcL (fun i ↦ C.pt g (3 + i)) (2 * m - 4)) := by
  have ne : ∀ a b : ℕ, a < 2 * m + 1 → b < 2 * m + 1 → a ≠ b → C.pt g a ≠ C.pt g b :=
    fun a b ha hb h ↦ C.pt_ne g ha hb h
  have notR : ∀ c : ℕ, c < 2 * m + 1 → (c < 3 ∨ 2 * m - 2 < c) →
      C.pt g c ∉ arcL (fun i ↦ C.pt g (3 + i)) (2 * m - 4) := by
    intro c hc hc' h
    obtain ⟨i, hi, e⟩ := C.mem_arcR.mp h
    have := (C.pt_eq_iff g (by omega) hc).mp e
    omega
  have adj' : ∀ a b : ℕ, a < 2 * m + 1 → b < 2 * m + 1 →
      (b = a + 1 ∨ a = b + 1 ∨ (a = 2 * m ∧ b = 0) ∨ (b = 2 * m ∧ a = 0)) →
        adj (C.pt g a) (C.pt g b) := fun a b ha hb h ↦ (C.adj_pt g ha hb).mpr h
  have nbr : ∀ a : ℕ, a < 2 * m + 1 → ∀ v ∈ V, (adj (C.pt g a) v ∨ adj v (C.pt g a)) →
      ∃ b, b < 2 * m + 1 ∧ v = C.pt g b ∧
        (b = a + 1 ∨ a = b + 1 ∨ (a = 2 * m ∧ b = 0) ∨ (b = 2 * m ∧ a = 0)) := by
    intro a ha v hv h
    obtain ⟨b, hb, rfl⟩ := C.exists_pt g hv
    refine ⟨b, hb, rfl, ?_⟩
    rcases h with h | h
    · exact (C.adj_pt g ha hb).mp h
    · have := (C.adj_pt g hb ha).mp h; omega
  refine ⟨fun u ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩, ne _ _ (by omega) (by omega) (by omega),
    ne _ _ (by omega) (by omega) (by omega), ne _ _ (by omega) (by omega) (by omega),
    ne _ _ (by omega) (by omega) (by omega), ne _ _ (by omega) (by omega) (by omega),
    ne _ _ (by omega) (by omega) (by omega), ne _ _ (by omega) (by omega) (by omega),
    ne _ _ (by omega) (by omega) (by omega), ne _ _ (by omega) (by omega) (by omega),
    ne _ _ (by omega) (by omega) (by omega), notR _ (by omega) (by omega),
    notR _ (by omega) (by omega), notR _ (by omega) (by omega), notR _ (by omega) (by omega),
    notR _ (by omega) (by omega), ?_, adj' _ _ (by omega) (by omega) (by omega),
    adj' _ _ (by omega) (by omega) (by omega), adj' _ _ (by omega) (by omega) (by omega),
    adj' _ _ (by omega) (by omega) (by omega), adj' _ _ (by omega) (by omega) (by omega),
    adj' _ _ (by omega) (by omega) (by omega), fun v hv h ↦ ?_, fun v hv h ↦ ?_,
    fun v hv h ↦ ?_, fun u hu v hv ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := C.exists_pt g hu
    by_cases h0 : c = 0
    · subst h0; exact Or.inl rfl
    by_cases h1 : c = 1
    · subst h1; exact Or.inr (Or.inl rfl)
    by_cases h2 : c = 2 * m
    · subst h2; exact Or.inr (Or.inr (Or.inl rfl))
    by_cases h3 : c = 2
    · subst h3; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    by_cases h4 : c = 2 * m - 1
    · subst h4; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (C.mem_arcR.mpr ⟨c - 3, by omega, ?_⟩)))))
    congr 1; omega
  · rcases hu with rfl | rfl | rfl | rfl | rfl | hu
    any_goals exact C.pt_mem _ _
    obtain ⟨i, -, rfl⟩ := C.mem_arcR.mp hu
    exact C.pt_mem _ _
  · refine nodup_arcL fun i hi j hj e ↦ ?_
    have := (C.pt_eq_iff g (by omega) (by omega)).mp e
    omega
  · obtain ⟨b, hb, rfl, h'⟩ := nbr 0 (by omega) v hv h
    rw [C.pt_eq_iff g hb (by omega), C.pt_eq_iff g hb (by omega)]; omega
  · obtain ⟨b, hb, rfl, h'⟩ := nbr 1 (by omega) v hv h
    rw [C.pt_eq_iff g hb (by omega), C.pt_eq_iff g hb (by omega)]; omega
  · obtain ⟨b, hb, rfl, h'⟩ := nbr (2 * m) (by omega) v hv h
    rw [C.pt_eq_iff g hb (by omega), C.pt_eq_iff g hb (by omega)]; omega
  · obtain ⟨i, hi, rfl⟩ := C.mem_arcR.mp hu
    obtain ⟨j, hj, rfl⟩ := C.mem_arcR.mp hv
    rw [C.adj_pt g (by omega) (by omega), adjL_arcL]
    constructor
    · intro h
      rcases h with h | h | h | h
      · exact ⟨i, by omega, Or.inl ⟨rfl, by congr 1⟩⟩
      · exact ⟨j, by omega, Or.inr ⟨by congr 1, rfl⟩⟩
      · omega
      · omega
    · rintro ⟨k, hk, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
      · have h1 := (C.pt_eq_iff g (by omega) (by omega)).mp e1
        have h2 := (C.pt_eq_iff g (by omega) (by omega)).mp e2
        omega
      · have h1 := (C.pt_eq_iff g (by omega) (by omega)).mp e1
        have h2 := (C.pt_eq_iff g (by omega) (by omega)).mp e2
        omega

end OddCyc

theorem OddCyc.exists_ofListing {adj : α → α → Prop} {V : Finset α} {m : ℕ} (L : List α) (s : α)
    (hL : L.Nodup) (hV : L.toFinset = V) (hlen : L.length = 2 * m + 1) (hs : L.getD 0 s = s)
    (hadj : ∀ u ∈ V, ∀ v ∈ V, adj u v ↔ adjL (L ++ [s]) u v) :
    ∃ C : OddCyc adj V m, ∀ i, i < 2 * m + 1 → C.e i = L.getD i s := by
  set f : ℕ → α := fun i ↦ L.getD i s with hf
  have hmemL : ∀ i, i < 2 * m + 1 → f i ∈ V := fun i hi ↦ by
    rw [← hV, List.mem_toFinset, hf]; simp only
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hinj : ∀ i j, i < 2 * m + 1 → j < 2 * m + 1 → f i = f j → i = j := by
    intro i j hi hj e
    simp only [hf] at e
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
    exact (hL.getElem_inj_iff).mp e
  let e : ZMod (2 * m + 1) → α := fun k ↦ f k.val
  have he : ∀ i, i < 2 * m + 1 → e i = f i := fun i hi ↦ by
    simp only [e]; rw [ZMod.val_cast_of_lt hi]
  have he' : ∀ i, i ≤ 2 * m + 1 → f i = e i := by
    intro i hi
    rcases Nat.lt_or_ge i (2 * m + 1) with h | h
    · exact (he i h).symm
    · have : i = 2 * m + 1 := by omega
      subst this
      rw [ZMod.natCast_self]
      simp only [e, ZMod.val_zero, hf]
      rw [hs, List.getD_eq_default _ _ (by omega)]
  have hLs : L ++ [s] = arcL f (2 * m + 2) := by
    have := arcL_getD (L ++ [s]) s
    rw [List.length_append, hlen, List.length_singleton] at this
    rw [← this]
    exact arcL_congr fun i _ ↦ getD_append_single L s i
  refine ⟨⟨e, ?_, ?_, ?_, ?_⟩, he⟩
  · intro k l hkl
    exact ZMod.val_injective _ (hinj _ _ (ZMod.val_lt k) (ZMod.val_lt l) hkl)
  · intro k; exact hmemL _ (ZMod.val_lt k)
  · intro v hv
    rw [← hV, List.mem_toFinset, List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨i, ?_⟩
    rw [he i (by omega)]
    simp only [hf]; rw [List.getD_eq_getElem]
  · intro k l
    rw [hadj _ (hmemL _ (ZMod.val_lt k)) _ (hmemL _ (ZMod.val_lt l)), hLs, adjL_arcL]
    constructor
    · rintro ⟨i, hi, h | h⟩
      · rw [he' i (by omega), he' (i + 1) (by omega)] at h
        have h1 : k = i := ZMod.val_injective _ (hinj _ _ (ZMod.val_lt k) (ZMod.val_lt _) h.1)
        have h2 : l = ((i + 1 : ℕ) : ZMod (2 * m + 1)) :=
          ZMod.val_injective _ (hinj _ _ (ZMod.val_lt l) (ZMod.val_lt _) h.2)
        left; rw [h1, h2]; push_cast; ring
      · rw [he' i (by omega), he' (i + 1) (by omega)] at h
        have h1 : l = i := ZMod.val_injective _ (hinj _ _ (ZMod.val_lt l) (ZMod.val_lt _) h.2)
        have h2 : k = ((i + 1 : ℕ) : ZMod (2 * m + 1)) :=
          ZMod.val_injective _ (hinj _ _ (ZMod.val_lt k) (ZMod.val_lt _) h.1)
        right; rw [h1, h2]; push_cast; ring
    · have key : ∀ k : ZMod (2 * m + 1), f (k.val + 1) = e (k + 1) := fun k ↦ by
        rw [he' _ (by have := ZMod.val_lt k; omega)]; push_cast; rw [ZMod.natCast_zmod_val]
      rintro (rfl | rfl)
      · exact ⟨k.val, by have := ZMod.val_lt k; omega, Or.inl ⟨rfl, (key k).symm⟩⟩
      · exact ⟨l.val, by have := ZMod.val_lt l; omega, Or.inr ⟨(key l).symm, rfl⟩⟩

/-- The enumeration attached to the listing of an `IsCyc` cycle at `s`; `e 0 = s`, and the
placement `{1, 3, …, 2m-1}` is `evens` of the listing `1, 2, …, 2m` (Lemma 4.2). -/
theorem IsCyc.exists_oddCyc {adj : α → α → Prop} {V : Finset α} {m : ℕ} {s a b : α}
    {M : List α} (hnd : (s :: a :: (M ++ [b])).Nodup) (hV : (s :: a :: (M ++ [b])).toFinset = V)
    (hcard : V.card = 2 * m + 1)
    (hadj : ∀ u ∈ V, ∀ v ∈ V, adj u v ↔ adjL (s :: a :: (M ++ [b, s])) u v) :
    ∃ C : OddCyc adj V m, C.e 0 = s ∧ C.plc (-1) = evens (a :: (M ++ [b])) := by
  set L := s :: a :: (M ++ [b]) with hLdef
  have hlen : L.length = 2 * m + 1 := by rw [← hcard, ← hV, List.toFinset_card_of_nodup hnd]
  obtain ⟨C, hC⟩ := OddCyc.exists_ofListing (adj := adj) L s hnd hV hlen rfl
    (fun u hu v hv ↦ by rw [hadj u hu v hv]; simp [hLdef])
  refine ⟨C, ?_, ?_⟩
  · have := hC 0 (by omega)
    rw [Nat.cast_zero] at this
    rw [this]; rfl
  have hL : L = arcL (fun i ↦ L.getD i s) (2 * m + 1) := by
    conv_lhs => rw [← arcL_getD L s]
    rw [hlen]
  have htail : a :: (M ++ [b]) = arcL (fun i ↦ L.getD (i + 1) s) (2 * m) := by
    have := congrArg List.tail hL
    rw [arcL_succ] at this
    exact this
  rw [htail, evens_arcL]
  ext u
  simp only [OddCyc.mem_plc, mem_image, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    rw [OddCyc.pt, ← hC (2 * k + 1) (by omega)]
    congr 1; push_cast; ring
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    rw [OddCyc.pt, ← hC (2 * k + 1) (by omega)]
    congr 1; push_cast; ring

end CompatibleDecompositions
end GraphPuzzles
