module

public import GraphPuzzles.RemovableCircuits.HamBasic

@[expose] public section

/-!
# Links

From every vertex of level `i` (not an end of `s`) and for every colour there is exactly one link;
its other end is a different vertex of level `i`, and the link read backwards is the link from
there.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Ham

open LoopMultigraph

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ} {i : ℕ} {c : Bool}

/-- A vertex of level `i` that is not an end of `s`. -/
def Site (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) (x : Bool × Fin n) :
    Prop := ¬ IsRoot π s x ∧ lev (lab π x) = i

theorem Site.across {x : Bool × Fin n} (h : Site π s lev i x) : Site π s lev i (across π x) :=
  ⟨by rw [isRoot_across]; exact h.1, by rw [lab_across]; exact h.2⟩

theorem run_level {z y : Bool × Fin n} (h : Run π s lev i c z y) : lev (lab π y) = i := by
  induction h with
  | stop h => exact h
  | hop _ _ ih => exact ih

theorem run_det {z y y' : Bool × Fin n} (h : Run π s lev i c z y) (h' : Run π s lev i c z y') :
    y = y' := by
  induction h with
  | stop h =>
    cases h' with
    | stop _ => rfl
    | hop h1 _ => exact absurd h h1
  | hop h1 _ ih =>
    cases h' with
    | stop h => exact absurd h h1
    | hop _ h2 => exact ih h2

theorem run_not_root (hn : n % 2 = 1) (h3 : 3 ≤ n) {z y : Bool × Fin n}
    (h : Run π s lev i c z y) (hz : ¬ IsRoot π s z) : ¬ IsRoot π s y := by
  induction h with
  | stop _ => exact hz
  | hop _ _ ih => exact ih (rimS_not_root hn h3 c (by rw [isRoot_across]; exact hz))

theorem run_hop_iff {z y : Bool × Fin n} (hz : lev (lab π z) ≠ i) :
    Run π s lev i c z y ↔ Run π s lev i c (rimS π s c (across π z)) y :=
  ⟨fun h ↦ by
    cases h with
    | stop h => exact absurd h hz
    | hop _ h => exact h, .hop hz⟩

/-- Reversal: a walk that ends at `y` continues from its start in the opposite direction exactly
as the walk from `y` does. -/
theorem run_reverse (hn : n % 2 = 1) (h3 : 3 ≤ n) {z y : Bool × Fin n}
    (h : Run π s lev i c z y) (hz : ¬ IsRoot π s z) (w : Bool × Fin n) :
    Run π s lev i c (rimS π s c z) w ↔ Run π s lev i c (rimS π s c y) w := by
  induction h with
  | stop _ => rfl
  | @hop z y h1 _ ih =>
    have hz' : ¬ IsRoot π s (across π z) := by rw [isRoot_across]; exact hz
    rw [← ih (rimS_not_root hn h3 c hz'), rimS_rimS hn h3 c hz',
      run_hop_iff (z := across π z) (by rw [lab_across]; exact h1), across_across]

/-- The walk along the colour `c`, one spoke and one rim edge at a time. -/
def step (π : Equiv.Perm (Fin n)) (s : Fin n) (c : Bool) (z : Bool × Fin n) : Bool × Fin n :=
  rimS π s c (across π z)

theorem step_not_root (hn : n % 2 = 1) (h3 : 3 ≤ n) {z : Bool × Fin n} (hz : ¬ IsRoot π s z) :
    ¬ IsRoot π s (step π s c z) := rimS_not_root hn h3 c (by rw [isRoot_across]; exact hz)

theorem run_iterate {z y : Bool × Fin n} (h : Run π s lev i c z y) :
    ∃ m, (step π s c)^[m] z = y := by
  induction h with
  | stop _ => exact ⟨0, rfl⟩
  | hop _ _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩

theorem run_of_iterate (m : ℕ) : ∀ z : Bool × Fin n, lev (lab π ((step π s c)^[m] z)) = i →
    ∃ y, Run π s lev i c z y := by
  induction m with
  | zero => intro z h; exact ⟨z, .stop h⟩
  | succ m ih =>
    intro z h
    by_cases hz : lev (lab π z) = i
    · exact ⟨z, .stop hz⟩
    · obtain ⟨y, hy⟩ := ih (step π s c z) (by rwa [Function.iterate_succ_apply] at h)
      exact ⟨y, .hop hz hy⟩

/-- The walk of a link terminates. -/
theorem exists_link (hn : n % 2 = 1) (h3 : 3 ≤ n) (c : Bool) {x : Bool × Fin n}
    (hx : Site π s lev i x) : ∃ y, Link π s lev i c x y := by
  let N := {z : Bool × Fin n // ¬ IsRoot π s z}
  let f : N → N := fun z ↦ ⟨step π s c z.1, step_not_root hn h3 z.2⟩
  have hf : Function.Injective f := by
    intro a b h
    have h1 := congrArg (fun z : N ↦ rimS π s c z.1) h
    simp only [f, step] at h1
    rw [rimS_rimS hn h3 c (by rw [isRoot_across]; exact a.2),
      rimS_rimS hn h3 c (by rw [isRoot_across]; exact b.2)] at h1
    have h2 := congrArg (across π) h1
    rw [across_across, across_across] at h2
    exact Subtype.ext h2
  let x' : N := ⟨across π x, hx.across.1⟩
  have hval : ∀ (m : ℕ) (z : N), (f^[m] z).1 = (step π s c)^[m] z.1 := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih => intro z; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
  have hper : x' ∈ Function.periodicPts f := hf.mem_periodicPts x'
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hit : f^[Function.minimalPeriod f x'] x' = x' := Function.iterate_minimalPeriod
  obtain ⟨m, hm⟩ : ∃ m, Function.minimalPeriod f x' = m + 1 :=
    ⟨Function.minimalPeriod f x' - 1, by omega⟩
  rw [hm] at hit
  have h1 := congrArg Subtype.val hit
  rw [hval, Function.iterate_succ_apply] at h1
  have h2 : step π s c x'.1 = rimS π s c x := by simp [step, x']
  rw [h2] at h1
  exact run_of_iterate m _ (by rw [h1]; exact hx.across.2)

theorem link_det {x y y' : Bool × Fin n} (h : Link π s lev i c x y) (h' : Link π s lev i c x y') :
    y = y' := run_det h h'

theorem link_site (hn : n % 2 = 1) (h3 : 3 ≤ n) {x y : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (h : Link π s lev i c x y) : Site π s lev i y :=
  ⟨run_not_root hn h3 h (rimS_not_root hn h3 c hx), run_level h⟩

/-- A link read backwards. -/
theorem link_symm (hn : n % 2 = 1) (h3 : 3 ≤ n) {x y : Bool × Fin n} (hx : Site π s lev i x)
    (h : Link π s lev i c x y) : Link π s lev i c y x := by
  refine (run_reverse hn h3 h (rimS_not_root hn h3 c hx.1) x).mp ?_
  rw [rimS_rimS hn h3 c hx.1]
  exact .stop hx.2

theorem link_ne (hn : n % 2 = 1) (h3 : 3 ≤ n) {x y : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (h : Link π s lev i c x y) : y ≠ x := by
  obtain ⟨m, hm⟩ := run_iterate h
  rw [← hm]
  exact odd_word_ne (fun z ↦ ¬ IsRoot π s z) (rimS π s c) (across π)
    (fun _ h ↦ rimS_not_root hn h3 c h) (fun _ h ↦ by rw [isRoot_across]; exact h)
    (fun _ h ↦ rimS_rimS hn h3 c h) (fun _ _ ↦ across_across _)
    (fun _ h ↦ rimS_ne hn h3 c h) (fun _ _ ↦ across_ne _) m x hx

/-! ### Classes carried along links -/

/-- The walk from `z` along the colour `c` ends in the class `Z`.  For a vertex on a link of the
colour `c` this says that the ends of the link belong to `Z`. -/
def Ends (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) (c : Bool)
    (Z : Bool × Fin n → Prop) (z : Bool × Fin n) : Prop := ∃ y, Run π s lev i c z y ∧ Z y

variable {Z : Bool × Fin n → Prop}

theorem ends_site {z : Bool × Fin n} (hz : lev (lab π z) = i) : Ends π s lev i c Z z ↔ Z z :=
  ⟨fun ⟨_, h, hy⟩ ↦ by rwa [run_det (.stop hz) h], fun h ↦ ⟨z, .stop hz, h⟩⟩

theorem ends_rimS (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hZ : ∀ x y, Site π s lev i x → Link π s lev i c x y → Z x → Z y)
    {z : Bool × Fin n} (hz : ¬ IsRoot π s z) :
    Ends π s lev i c Z (rimS π s c z) ↔ Ends π s lev i c Z z := by
  have key : ∀ z, ¬ IsRoot π s z → Ends π s lev i c Z z → Ends π s lev i c Z (rimS π s c z) := by
    rintro z hz ⟨y, h, hy⟩
    have hys : Site π s lev i y := ⟨run_not_root hn h3 h hz, run_level h⟩
    obtain ⟨w, hw⟩ := exists_link hn h3 c hys
    exact ⟨w, (run_reverse hn h3 h hz w).mpr hw, hZ y w hys hw hy⟩
  refine ⟨fun h ↦ ?_, key z hz⟩
  have := key _ (rimS_not_root hn h3 c hz) h
  rwa [rimS_rimS hn h3 c hz] at this

theorem ends_across (hn : n % 2 = 1) (h3 : 3 ≤ n)
    (hZ : ∀ x y, Site π s lev i x → Link π s lev i c x y → Z x → Z y)
    {z : Bool × Fin n} (hz : ¬ IsRoot π s z) (hl : lev (lab π z) ≠ i) :
    Ends π s lev i c Z (across π z) ↔ Ends π s lev i c Z z := by
  rw [← ends_rimS hn h3 hZ (by rw [isRoot_across]; exact hz)]
  unfold Ends
  simp only [run_hop_iff (s := s) (c := c) hl]

end Ham
end RemovableCircuits
end GraphPuzzles
