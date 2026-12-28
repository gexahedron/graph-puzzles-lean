module

public import GraphPuzzles.PfaffianPermutation.CutsExchange
public import GraphPuzzles.PfaffianPermutation.CutsRow

@[expose] public section

/-!
# The set `K` of slots of anchors and its terminals

`KK b k` says that the anchor with the index `k` on the row `b` has its slot in `K`. The edges at
the anchors have names (`Nm`): the spokes, and the rim edges after and before an anchor. The
exterior colouring of the first kind (`word_first`) and the completion of an exterior colouring
inside `K` by a table (`complete`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Cuts

open RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-- Names of the edges at the anchors: the spoke `S j`, the rim edge `O b k` after the anchor with
the index `k` on the row `b`, and the rim edge `I b k` before it. -/
inductive Nm where
  | S (j : Fin 9)
  | O (b : Bool) (k : Fin 9)
  | I (b : Bool) (k : Fin 9)
deriving DecidableEq

/-- The index on the row `B` of the anchor `j`. -/
def qi : Fin 9 → Fin 9 := ![0, 2, 7, 4, 8, 6, 1, 5, 3]

theorem rowB_qi : ∀ j, rowB9b (qi j) = j := by decide

theorem qi_rowB : ∀ j, qi (rowB9b j) = j := by decide

/-- The label of the anchor with the index `k` on the row `b`. -/
def sl (b : Bool) (k : Fin 9) : Fin 9 := if b then rowB9b k else k

/-- The names of the terminals. -/
def isTerm (KK : Bool → Fin 9 → Bool) : Nm → Bool
  | .S j => xor (KK false j) (KK true (qi j))
  | .O b k => KK b k && !KK b (k + 1)
  | .I b k => KK b k && !KK b (k - 1)

/-- The edge with a given name. -/
def real (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) : Nm → PEdge n
  | .S j => Sum.inr (f j)
  | .O b k => Sum.inl (b, row π f b k)
  | .I b k => Sum.inl (b, (finRotate n).symm (row π f b k))

/-- The set `K` of vertices. -/
def KV (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (KK : Bool → Fin 9 → Bool) :
    Set (Bool × Fin n) :=
  {v | ∃ k, KK v.1 k = true ∧ row π f v.1 k = v.2}

/-- The three edges at a vertex of the model. -/
def edg (π : Equiv.Perm (Fin n)) (v : Bool × Fin n) : Fin 3 → PEdge n :=
  ![Sum.inl v, Sum.inl (v.1, (finRotate n).symm v.2), Sum.inr (lab π v)]

theorem inc_inl {π : Equiv.Perm (Fin n)} {b : Bool} {i : Fin n} {v : Bool × Fin n} :
    Inc (edg π) (Sum.inl (b, i)) v ↔ v = (b, i) ∨ v = (b, finRotate n i) := by
  obtain ⟨b', i'⟩ := v
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl (Sum.inl.inj hk)
    · have h := Prod.mk.inj (Sum.inl.inj hk)
      exact Or.inr (Prod.ext h.1 ((Equiv.symm_apply_eq _).mp h.2))
    · exact absurd hk (by simp [edg])
  · rintro (h | h)
    · exact ⟨0, congrArg Sum.inl h⟩
    · refine ⟨1, ?_⟩
      rw [h]
      change (Sum.inl (b, (finRotate n).symm (finRotate n i)) : PEdge n) = _
      rw [Equiv.symm_apply_apply]

theorem inc_inr {π : Equiv.Perm (Fin n)} {x : Fin n} {v : Bool × Fin n} :
    Inc (edg π) (Sum.inr x) v ↔ v = (false, x) ∨ v = (true, π x) := by
  obtain ⟨b, i⟩ := v
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact absurd hk (by simp [edg])
    · exact absurd hk (by simp [edg])
    · have h : lab π (b, i) = x := Sum.inr.inj hk
      cases b
      · exact Or.inl (Prod.ext rfl h)
      · exact Or.inr (Prod.ext rfl ((Equiv.symm_apply_eq _).mp h))
  · rintro (h | h)
    · rw [h]
      exact ⟨2, rfl⟩
    · rw [h]
      exact ⟨2, congrArg Sum.inr (π.symm_apply_apply x)⟩

theorem good_edg (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) : Good (edg π) where
  other := by
    rintro ⟨b, i⟩ k
    have hne : ∀ j : Fin n, finRotate n j ≠ j := by
      intro j hj
      have := off_rotate j j
      rw [hj, off_self] at this
      split_ifs at this
      omega
    fin_cases k
    · exact ⟨(b, finRotate n i), fun h ↦ hne i (Prod.mk.inj h).2, inc_inl.mpr (Or.inr rfl)⟩
    · refine ⟨(b, (finRotate n).symm i), fun h ↦ hne i ?_, inc_inl.mpr (Or.inl rfl)⟩
      exact ((Equiv.symm_apply_eq _).mp (Prod.mk.inj h).2).symm
    · cases b
      · exact ⟨(true, π i), by simp, inc_inr.mpr (Or.inr rfl)⟩
      · exact ⟨(false, π.symm i), by simp, inc_inr.mpr (Or.inl rfl)⟩
  two := by
    rintro (⟨b, i⟩ | x) u v w hu hv hw
    · rw [inc_inl] at hu hv hw
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp
    · rw [inc_inr] at hu hv hw
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp

/-! ### Terminals -/

/-- Successive members of `K` are joined by an edge. -/
def Adj (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (KK : Bool → Fin 9 → Bool) : Prop :=
  ∀ b k, KK b k = true → KK b (k + 1) = true → finRotate n (row π f b k) = row π f b (k + 1)

variable {π : Equiv.Perm (Fin n)} {f : Fin 9 → Fin n} {KK : Bool → Fin 9 → Bool}

theorem mem_KV (H : ∀ b, RowOK (row π f b)) {b : Bool} {k : Fin 9} :
    (b, row π f b k) ∈ KV π f KK ↔ KK b k = true := by
  constructor
  · rintro ⟨k', h, h'⟩
    rwa [← (H b).inj h']
  · exact fun h ↦ ⟨k, h, rfl⟩

theorem row_qi (j : Fin 9) : row π f true (qi j) = π (f j) := by
  simp only [row, ↓reduceIte, rowB_qi]

theorem lab_row (b : Bool) (k : Fin 9) : lab π (b, row π f b k) = f (sl b k) := by
  cases b
  · rfl
  · exact π.symm_apply_apply _

theorem mem_S (H : ∀ b, RowOK (row π f b)) {j : Fin 9} :
    ((true, π (f j)) : Bool × Fin n) ∈ KV π f KK ↔ KK true (qi j) = true := by
  rw [← row_qi j]
  exact mem_KV H

theorem pred_next (H : ∀ b, RowOK (row π f b)) {b : Bool} {j k : Fin 9}
    (h : (finRotate n).symm (row π f b k) = row π f b j) : k = j + 1 :=
  (H b).next ((Equiv.symm_apply_eq _).mp h).symm

theorem term_real (H : ∀ b, RowOK (row π f b)) :
    ∀ x, isTerm KK x = true → Term (edg π) (KV π f KK) (real π f x) := by
  rintro (j | ⟨b, k⟩ | ⟨b, k⟩) hx
  · have h1 : ((false, f j) : Bool × Fin n) ∈ KV π f KK ↔ KK false j = true :=
      mem_KV (b := false) H
    have h2 := mem_S (KK := KK) H (j := j)
    simp only [isTerm] at hx
    by_cases hA : KK false j = true
    · refine ⟨⟨_, h1.mpr hA, inc_inr.mpr (Or.inl rfl)⟩, _, fun h ↦ ?_, inc_inr.mpr (Or.inr rfl)⟩
      rw [hA, h2.mp h] at hx
      exact absurd hx (by decide)
    · refine ⟨⟨_, h2.mpr ?_, inc_inr.mpr (Or.inr rfl)⟩, _, fun h ↦ hA (h1.mp h),
        inc_inr.mpr (Or.inl rfl)⟩
      rw [Bool.not_eq_true] at hA
      rwa [hA, Bool.false_xor] at hx
  · simp only [isTerm, Bool.and_eq_true, Bool.not_eq_true'] at hx
    refine ⟨⟨_, (mem_KV H).mpr hx.1, inc_inl.mpr (Or.inl rfl)⟩, _, ?_, inc_inl.mpr (Or.inr rfl)⟩
    rintro ⟨k', h1, h2⟩
    obtain rfl := (H b).next h2.symm
    exact absurd (h1.symm.trans hx.2) (by decide)
  · simp only [isTerm, Bool.and_eq_true, Bool.not_eq_true'] at hx
    refine ⟨⟨_, (mem_KV H).mpr hx.1, inc_inl.mpr (Or.inr ?_)⟩, _, ?_, inc_inl.mpr (Or.inl rfl)⟩
    · rw [Equiv.apply_symm_apply]
    · rintro ⟨k', h1, h2⟩
      obtain rfl := pred_next H h2.symm
      rw [add_sub_cancel_right] at hx
      exact absurd (h1.symm.trans hx.2) (by decide)

theorem f_inj (H : ∀ b, RowOK (row π f b)) : Function.Injective f := (H false).inj

theorem real_inj (H : ∀ b, RowOK (row π f b)) : ∀ x y, isTerm KK x = true → isTerm KK y = true →
    real π f x = real π f y → x = y := by
  have aux : ∀ b k b' k', isTerm KK (.O b k) = true → isTerm KK (.I b' k') = true →
      real π f (.O b k) ≠ real π f (.I b' k') := by
    intro b k b' k' hx hy h
    obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inl.inj h)
    obtain rfl := pred_next H h.symm
    simp only [isTerm, Bool.and_eq_true, Bool.not_eq_true'] at hx hy
    exact absurd (hy.1.symm.trans hx.2) (by decide)
  rintro (j | ⟨b, k⟩ | ⟨b, k⟩) (j' | ⟨b', k'⟩ | ⟨b', k'⟩) hx hy h
  · rw [f_inj H (Sum.inr.inj h)]
  · exact absurd h (by simp [real])
  · exact absurd h (by simp [real])
  · exact absurd h (by simp [real])
  · obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inl.inj h)
    rw [(H b).inj h]
  · exact absurd h (aux _ _ _ _ hx hy)
  · exact absurd h (by simp [real])
  · exact absurd h.symm (aux _ _ _ _ hy hx)
  · obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inl.inj h)
    rw [(H b).inj ((finRotate n).symm.injective h)]

theorem cover (hadj : Adj π f KK) (e : PEdge n)
    (he : Term (edg π) (KV π f KK) e) : ∃ x, isTerm KK x = true ∧ real π f x = e := by
  obtain ⟨⟨u, hu, hue⟩, v, hv, hve⟩ := he
  rcases e with ⟨b, i⟩ | x
  · rw [inc_inl] at hue hve
    rcases hue with rfl | rfl
    · obtain ⟨k, hk, hki⟩ := hu
      simp only at hk hki
      subst hki
      refine ⟨.O b k, ?_, rfl⟩
      rcases hve with rfl | rfl
      · exact absurd ⟨k, hk, rfl⟩ hv
      · simp only [isTerm, hk, Bool.true_and, Bool.not_eq_true']
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hv ⟨k + 1, h, (hadj b k hk h).symm⟩
    · obtain ⟨k, hk, hki⟩ := hu
      simp only at hk hki
      refine ⟨.I b k, ?_, by simp only [real, hki, Equiv.symm_apply_apply]⟩
      rcases hve with rfl | rfl
      · simp only [isTerm, hk, Bool.true_and, Bool.not_eq_true']
        by_contra h
        rw [Bool.not_eq_false] at h
        have h1 := hadj b (k - 1) h (by rwa [sub_add_cancel])
        rw [sub_add_cancel, hki] at h1
        exact hv ⟨k - 1, h, (finRotate n).injective h1⟩
      · exact absurd ⟨k, hk, hki⟩ hv
  · rw [inc_inr] at hue hve
    rcases hue with rfl | rfl
    · obtain ⟨k, hk, hki⟩ := hu
      simp only at hk hki
      obtain rfl : f k = x := hki
      refine ⟨.S k, ?_, rfl⟩
      rcases hve with rfl | rfl
      · exact absurd ⟨k, hk, rfl⟩ hv
      · simp only [isTerm, hk, Bool.true_xor, Bool.not_eq_true']
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hv ⟨qi k, h, row_qi k⟩
    · obtain ⟨k, hk, hki⟩ := hu
      simp only at hk hki
      obtain rfl : f (rowB9b k) = x := π.injective hki
      refine ⟨.S (rowB9b k), ?_, rfl⟩
      rcases hve with rfl | rfl
      · simp only [isTerm, qi_rowB, hk, Bool.xor_true, Bool.not_eq_true']
        by_contra h
        rw [Bool.not_eq_false] at h
        exact hv ⟨rowB9b k, h, rfl⟩
      · exact absurd ⟨k, hk, hki⟩ hv

/-- The list `tn` contains the names of all terminals once. -/
def Lists (KK : Bool → Fin 9 → Bool) {m : ℕ} (tn : Fin m → Nm) : Prop :=
  (∀ i, isTerm KK (tn i) = true) ∧ (∀ i j, tn i = tn j → i = j) ∧
    (∀ j, isTerm KK (.S j) = true → ∃ i, tn i = .S j) ∧
    (∀ b k, isTerm KK (.O b k) = true → ∃ i, tn i = .O b k) ∧
    ∀ b k, isTerm KK (.I b k) = true → ∃ i, tn i = .I b k

instance {m : ℕ} (tn : Fin m → Nm) : Decidable (Lists KK tn) := by
  unfold Lists; infer_instance

theorem Lists.all {m : ℕ} {tn : Fin m → Nm} (h : Lists KK tn) :
    ∀ x, isTerm KK x = true → ∃ i, tn i = x := by
  rintro (j | ⟨b, k⟩ | ⟨b, k⟩) hx
  · exact h.2.2.1 j hx
  · exact h.2.2.2.1 b k hx
  · exact h.2.2.2.2 b k hx

/-- The words of the exterior colourings. -/
def IsWord (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (KK : Bool → Fin 9 → Bool) {m : ℕ}
    (tn : Fin m → Nm) (w : Fin m → Fin 3) : Prop :=
  Word (edg π) (KV π f KK) (fun i ↦ real π f (tn i)) w

/-- The exchange of two colours for the exterior of `K`. -/
theorem IsWord.step (hn : 2 ≤ n) (H : ∀ b, RowOK (row π f b)) (hadj : Adj π f KK) {m : ℕ}
    {tn : Fin m → Nm} (hL : Lists KK tn) {w : Fin m → Fin 3} (hw : IsWord π f KK tn w)
    (a b : Fin 3) (hab : a ≠ b) (P : Finset (Fin m)) (hP : ∀ i ∈ P, AB a b (w i))
    (hcard : (Finset.univ.filter fun i ↦ i ∉ P ∧ AB a b (w i)).card < P.card) :
    ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ IsWord π f KK tn (swapAt a b i j w) := by
  refine Word.step (good_edg hn π) (fun i ↦ term_real H _ (hL.1 i)) ?_ ?_ hw a b hab P hP hcard
  · intro e he
    obtain ⟨x, hx, rfl⟩ := cover hadj e he
    obtain ⟨i, rfl⟩ := hL.all x hx
    exact ⟨i, rfl⟩
  · exact fun i j hij ↦ hL.2.1 i j (real_inj H _ _ (hL.1 i) (hL.1 j) hij)

end Cuts
end PfaffianPermutation
end GraphPuzzles
