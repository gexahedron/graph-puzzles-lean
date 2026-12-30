module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.LayerDefs

@[expose] public section

/-!
Verification of the finite overlap tables. A search tree indexes short lists. No
ordering property of the tree is trusted. For a lookup that provides candidates
we check coverage, and for a lookup used to prove membership we check that the
flattened leaves give precisely the claimed list.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteCheck

inductive Index where
  | leaf (values : List ℕ)
  | fork (pivot : ℕ) (left right : Index)

def Index.find : Index → ℕ → List ℕ
  | .leaf xs, _ => xs
  | .fork m l r, x => if x < m then l.find x else r.find x

def Index.values : Index → List ℕ
  | .leaf xs => xs
  | .fork _ l r => l.values ++ r.values

def Index.has (T : Index) (x : ℕ) : Bool := (T.find x).contains x

theorem Index.sound {T : Index} {x : ℕ} (h : T.has x = true) : x ∈ T.values := by
  replace h := List.contains_iff_mem.mp h
  induction T with
  | leaf => exact h
  | fork _ _ _ hl hr =>
    rw [Index.values, List.mem_append]
    rw [Index.find] at h
    split at h
    · exact Or.inl (hl h)
    · exact Or.inr (hr h)

/-- The pruning test may overestimate both sets of overlap keys. -/
def checkPrune (k : ℕ) (S T : List ℕ) (pre post keep : Index) : Bool :=
  (keep.values == T) &&
  S.all fun r =>
    ((pre.has (pref k r) && post.has (suff k r)) &&
     (keep.has r || !(pre.has (suff k r) && post.has (pref k r))))

theorem prune_sound {k : ℕ} {S T : List ℕ} {pre post keep : Index}
    (h : checkPrune k S T pre post keep = true) :
    ∀ x ∈ prune k S, x ∈ T := by
  intro x hx
  rw [checkPrune, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl,ha⟩ := h
  rw [← hl]
  obtain ⟨hs,hx⟩ := List.mem_filter.mp hx
  rw [Bool.and_eq_true] at hx
  obtain ⟨hp,hq⟩ := hx
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  obtain ⟨z,hz,ez⟩ := List.mem_map.mp (List.contains_iff_mem.mp hq)
  have he := ha y hy
  have hf := ha z hz
  have hh := ha x hs
  simp only [Bool.and_eq_true] at he hf hh
  replace he := he.1.1
  replace hf := hf.1.2
  rw [ey] at he
  rw [ez] at hf
  apply Index.sound
  simpa only [he, hf, Bool.and_true, Bool.not_true, Bool.or_false] using
    hh.2

/-- Each geometric exclusion uses either a vertex on a unit arc, or a failure
of transitivity in the order measured from the first label. -/
def impossible (k r w : ℕ) : Bool :=
  let a := (w >>> 4) % 16
  let b := (w >>> 8) % 16
  let c := (w >>> 12) % 16
  decide (a < k ∧ b < k ∧ c < k ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c) &&
    if w % 16 == 2 then
      (edge r a c == 3 && betweenB r a b c)
    else
      (decide (0 < a ∧ 0 < b ∧ 0 < c) && betweenB r 0 a b &&
        betweenB r 0 b c && !betweenB r 0 a c)

def checkCode (k : ℕ) (L B : Index) (t w : ℕ) : Bool :=
  if w == 0 then L.has t
  else if w == 1 then B.has t
  else impossible k t w

/-- The four possible values of the last digit are always checked. -/
def checkPair (k : ℕ) (L B : Index) (p s w : ℕ) : Bool :=
  [0,1,2,3].all fun d =>
    checkCode (k+1) L B (extend k p s d) ((w >>> (16*d)) % 65536)

def checkRow (k : ℕ) (L B : Index) (p : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | s :: ss, w => checkPair k L B p s w && checkRow k L B p ss (w >>> 64)

/-- For each possible first window the row covers every second window in
the bucket indexed by its suffix. -/
def checkRows (k : ℕ) (L B grouped : Index) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, w :: ws =>
    checkRow k L B p (grouped.find (suff k p)) w && checkRows k L B grouped ps ws

def covers (k : ℕ) (S : List ℕ) (grouped : Index) : Bool :=
  S.all fun s => (grouped.find (pref k s)).contains s

theorem row_sound {k : ℕ} {L B : Index} {p w : ℕ} {ss : List ℕ}
    (h : checkRow k L B p ss w = true) {s : ℕ} (hs : s ∈ ss) :
    ∃ z, checkPair k L B p s z = true := by
  induction ss generalizing w with
  | nil => cases hs
  | cons y ys ih =>
    rw [checkRow, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨w,h.1⟩
    · exact ih h.2 hs

theorem rows_sound {k : ℕ} {L B grouped : Index} {ps ws : List ℕ}
    (h : checkRows k L B grouped ps ws = true) {p : ℕ} (hp : p ∈ ps) :
    ∃ w, checkRow k L B p (grouped.find (suff k p)) w = true := by
  induction ps generalizing ws with
  | nil => cases hp
  | cons y ys ih =>
    cases ws with
    | nil => simp [checkRows] at h
    | cons w ws =>
      rw [checkRows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w,h.1⟩
      · exact ih h.2 hp

theorem pass {k : ℕ} {S : List ℕ} {L B grouped : Index}
    (geo : ∀ t w, impossible (k+1) t w = true → Rejected (k+1) t)
    (bad : ∀ t ∈ B.values, Rejected (k+1) t)
    (hc : covers k S grouped = true)
    (rows : ∀ p ∈ S, ∃ w, checkRow k L B p (grouped.find (suff k p)) w = true) :
    ∀ p ∈ S, ∀ s ∈ S, suff k p = pref k s → ∀ d < 4,
      extend k p s d ∈ L.values ∨ Rejected (k+1) (extend k p s d) := by
  intro p hp s hs hps d hd
  obtain ⟨w,hw⟩ := rows p hp
  rw [hps] at hw
  obtain ⟨z,hz⟩ := row_sound hw (List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs))
  have hm : d ∈ ([0,1,2,3] : List ℕ) := by simp; omega
  have h := List.all_eq_true.mp hz d hm
  unfold checkCode at h
  split at h
  · exact Or.inl (Index.sound h)
  · split at h
    · exact Or.inr (bad _ (Index.sound h))
    · exact Or.inr (geo _ _ h)

end GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteCheck
