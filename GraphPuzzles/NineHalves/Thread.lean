module

public import GraphPuzzles.NineHalves.Parity
public import GraphPuzzles.NineHalves.Sliding

@[expose] public section

/-! # Signing one interval

Thread R z m b records the sign z, the number m of marked ends along
the rim at each label and the marked state b of its two terminal stubs.
No assumption on the spokes is made here. -/

namespace GraphPuzzles.NineHalves.Row

variable {α : Type*} {R : Row α} {z : α → Bool} {m : α → ℕ} {b : Bool → Bool}

def Thread (R : Row α) (z : α → Bool) (m : α → ℕ) (b : Bool → Bool) :=
  ∃ l r : α → Bool,
    (∀ i, i+1 < R.n →
      pin (z (R.get i)) (r (R.get i)) = opp (pin (z (R.get (i+1))) (l (R.get (i+1))))) ∧
    (∀ v ∈ R.set, (l v).toNat + (r v).toNat = m v) ∧
    l (R.tip false) = b false ∧ r (R.tip true) = b true

theorem Thread.congr (h : R.Thread z m b) {z' : α → Bool} {m' : α → ℕ} {b' : Bool → Bool}
    (hz : ∀ v ∈ R.set, z v = z' v) (hm : ∀ v ∈ R.set, m v = m' v) (hb : ∀ e, b e = b' e) :
    R.Thread z' m' b' := by
  obtain ⟨l,r,he,hv,h0,h1⟩ := h
  refine ⟨l,r,?_,fun u hu ↦ (hv u hu).trans (hm u hu),h0.trans (hb _),h1.trans (hb _)⟩
  intro i hi
  rw [← hz _ (R.mem i (by omega)),← hz _ (R.mem _ hi)]
  exact he i hi

theorem Thread.reverse (h : R.reverse.Thread z m b) : R.Thread z m (fun e ↦ b (!e)) := by
  obtain ⟨l,r,he,hv,h0,h1⟩ := h
  refine ⟨r,l,?_,fun u hu ↦ (Nat.add_comm _ _).trans (hv u hu),?_,?_⟩
  · intro i hi
    have hh := he (R.n-1-(i+1)) (by rw [reverse_n]; omega)
    simp only [Row.reverse] at hh
    rw [show R.n-1-(R.n-1-(i+1)) = i+1 by omega,show R.n-1-(R.n-1-(i+1)+1) = i by omega] at hh
    exact opp_swap hh
  · simpa using h1
  · simpa using h0

theorem Thread.flip (h : R.Thread z m b) : R.reverse.Thread z m (fun e ↦ b (!e)) := by
  obtain ⟨l,r,he,hv,h0,h1⟩ := h
  refine ⟨r,l,?_,fun u hu ↦ (Nat.add_comm _ _).trans (hv u hu),?_,?_⟩
  · intro i hi
    rw [reverse_n] at hi
    have hh := he (R.n-1-(i+1)) (by omega)
    simp only [Row.reverse]
    rw [show R.n-1-(i+1)+1 = R.n-1-i by omega] at hh
    exact opp_swap hh
  · simpa using h1
  · simpa using h0

theorem Thread.neg (h : R.Thread z m b) : R.Thread (fun v ↦ !z v) m b := by
  obtain ⟨l,r,he,hv,h0,h1⟩ := h
  refine ⟨l,r,?_,hv,h0,h1⟩
  intro i hi
  obtain ⟨h1,h2⟩ := pin_opp.mp (he i hi)
  exact pin_opp.mpr ⟨h1,fun h ↦ by simpa using h2 h⟩

/-- An edge index between 0 and n includes both stubs. The value true
means marked. -/
theorem thread_bonds (hn : 0 < R.n) (f : ℕ → Bool)
    (alt : ∀ i, i+1 < R.n → f (i+1) = false → z (R.get (i+1)) = !z (R.get i))
    (wt : ∀ i, i < R.n → (f i).toNat + (f (i+1)).toNat = m (R.get i))
    (left : f 0 = b false) (right : f R.n = b true) :
    R.Thread z m b := by
  refine ⟨fun v ↦ f (R.idx v),fun v ↦ f (R.idx v+1),?_,?_,?_,?_⟩
  · intro i hi
    dsimp only
    rw [R.pos i (by omega),R.pos _ hi]
    apply pin_opp.mpr
    exact ⟨rfl,fun h ↦ by rw [alt i hi h]; simp⟩
  · intro u hu
    simpa [R.get_idx _ hu] using wt _ (R.lt _ hu)
  · dsimp only; rw [R.tip_pos hn]; exact left
  · dsimp only; rw [R.tip_pos hn]; change f (R.n-1+1) = _
    rwa [Nat.sub_add_cancel hn]

def marks (n : ℕ) (e : ℕ → Prop) [DecidablePred e] (b : Bool → Bool) (i : ℕ) : Bool :=
  if i = 0 then b false else if i = n then b true else decide (¬e (i-1))

/-- The selected internal edges are precisely the unmarked ones. -/
theorem thread_kept (hn : 0 < R.n) {e : ℕ → Prop} [DecidablePred e]
    (alt : ∀ i, e i → z (R.get (i+1)) = !z (R.get i))
    (wt : ∀ i, i < R.n →
      (marks R.n e b i).toNat + (marks R.n e b (i+1)).toNat = m (R.get i)) :
    R.Thread z m b := by
  apply thread_bonds hn (marks R.n e b) _ wt (by simp [marks]) (by simp [marks,hn.ne'])
  intro i hi hh
  exact alt i (by simpa [marks,ne_of_lt hi] using hh)

/-- Edge-index count for a row in which every vertex has exactly one
retained rim end except a possible centre with two. -/
theorem marks_formula {n : ℕ} {i : ℕ} (h : i < n) (e : ℕ → Prop) [DecidablePred e]
    (b : Bool → Bool) :
    (marks n e b i).toNat + (marks n e b (i+1)).toNat =
      (if i = 0 then (b false).toNat else if e (i-1) then 0 else 1) +
      (if i+1 = n then (b true).toNat else if e i then 0 else 1) := by
  simp [marks,ne_of_lt h,Bool.toNat]
  grind

theorem marks_slide {n j i : ℕ} (hn : n % 2 = 1) (hj : j+2 < n) (he : j % 2 = 0)
    (hi : i < n) :
    (marks n (both n j) (fun _ ↦ true) i).toNat +
      (marks n (both n j) (fun _ ↦ true) (i+1)).toNat =
      if i = j+1 then 0 else 1 := by
  rw [marks_formula hi]
  have h := both_degree hn hj he hi
  have he' : i+1 = n → ¬ both n j i := fun e h ↦ (both_bound h).ne e
  unfold prev at h
  simp only [Bool.toNat_true]
  grind

theorem thread_change [DecidableEq α] (hn : R.n % 2 = 1) {j : ℕ} (hj : j+2 < R.n)
    (he : j % 2 = 0) (alt : ∀ i, both R.n j i → z (R.get (i+1)) = !z (R.get i)) :
    R.Thread z (fun v ↦ if v = R.get (j+1) then 0 else 1) (fun _ ↦ true) := by
  apply thread_kept (by omega) alt
  intro i hi
  simp only [marks_slide hn hj he hi, R.eq hi (show j+1 < R.n by omega)]

end GraphPuzzles.NineHalves.Row
