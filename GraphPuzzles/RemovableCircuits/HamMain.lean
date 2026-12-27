module

public import GraphPuzzles.RemovableCircuits.HamCover
public import GraphPuzzles.RemovableCircuits.HamLink

@[expose] public section

/-!
# The light Hamilton circuit

The links of the two neighbouring circuits `C_i` and `C_{i+1}` of the chain form one circuit
through all vertices of level `i`.  Otherwise the exchange of the two colours on one class of the
links gives a cover of the display without `s` in which the phases at a spoke of another level and
at a level-`i` spoke leaving the class behave differently.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Ham

open LoopMultigraph

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ} {i t : ℕ}

theorem linkColour_one (i : ℕ) : linkColour i 1 = !linkColour i 0 := by simp [linkColour]

theorem linkColour_mod (i m : ℕ) : linkColour i m = linkColour i (m % 2) := by simp [linkColour]

/-- The colour of `C_i`: the circuit through a vertex of level `i` is `C_i`. -/
theorem circ_zero (i : ℕ) : circ (linkColour i 0) i = i := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [circ, linkColour, h]

/-- The colour of `C_{i+1}`: the circuit through a vertex of level `i` is `C_{i+1}`. -/
theorem circ_one (i : ℕ) : circ (linkColour i 1) i = i + 1 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [circ, linkColour, h]

/-- Only the vertices of level `i` lie on both `C_i` and `C_{i+1}`. -/
theorem level_of_circ {l : ℕ} (h0 : circ (linkColour i 0) l = i)
    (h1 : circ (linkColour i 1) l = i + 1) : l = i := by
  have hl : circ (linkColour i 0) l = l ∨ circ (linkColour i 0) l = l + 1 := by
    unfold circ; split_ifs <;> simp
  have hl' : circ (linkColour i 1) l = l ∨ circ (linkColour i 1) l = l + 1 := by
    unfold circ; split_ifs <;> simp
  omega

/-! ### The exchange on a class -/

open Classical in
/-- The labelling of the exchange on the class `Z`: layer `0` holds the links of `C_{i+1}` inside
`Z` and the links of `C_i` outside `Z`, layer `1` the other links, layer `2` the other circuits of
the colour of `C_i` and layer `3` the other circuits of the colour of `C_{i+1}`. -/
noncomputable def exch (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ)
    (Z : Bool × Fin n → Prop) (c : Bool) (x : Bool × Fin n) : Fin 4 :=
  if c = linkColour i 0 then
    if circ c (lev (lab π x)) = i then (if Ends π s lev i c Z x then 1 else 0) else 2
  else if circ c (lev (lab π x)) = i + 1 then (if Ends π s lev i c Z x then 0 else 1) else 3

variable {Z : Bool × Fin n → Prop}

theorem exch_zero (x : Bool × Fin n) : exch π s lev i Z (linkColour i 0) x =
    open Classical in if circ (linkColour i 0) (lev (lab π x)) = i then
      (if Ends π s lev i (linkColour i 0) Z x then 1 else 0) else 2 := by
  unfold exch; rw [ite_eq_left rfl]

theorem exch_one (x : Bool × Fin n) : exch π s lev i Z (linkColour i 1) x =
    open Classical in if circ (linkColour i 1) (lev (lab π x)) = i + 1 then
      (if Ends π s lev i (linkColour i 1) Z x then 0 else 1) else 3 := by
  unfold exch; rw [ite_eq_right (by rw [linkColour_one]; simp)]

theorem exch_site_zero {x : Bool × Fin n} (hx : lev (lab π x) = i) :
    exch π s lev i Z (linkColour i 0) x = open Classical in if Z x then 1 else 0 := by
  rw [exch_zero, hx, ite_eq_left (circ_zero i)]
  rw [propext (ends_site hx)]

theorem exch_site_one {x : Bool × Fin n} (hx : lev (lab π x) = i) :
    exch π s lev i Z (linkColour i 1) x = open Classical in if Z x then 0 else 1 := by
  rw [exch_one, hx, ite_eq_left (circ_one i)]
  rw [propext (ends_site hx)]

/-- The class `Z` is closed under the links of both colours. -/
def Closed (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ)
    (Z : Bool × Fin n → Prop) : Prop :=
  ∀ c x y, Site π s lev i x → Link π s lev i c x y → Z x → Z y

/-- A pair of statements for the two colours. -/
theorem both_colours (i : ℕ) (P : Bool → Prop) (h0 : P (linkColour i 0))
    (h1 : P (linkColour i 1)) (c : Bool) : P c := by
  rw [linkColour_one] at h1
  cases h : linkColour i 0 <;> rw [h] at h0 h1 <;> cases c <;> assumption

theorem exch_across (hn : n % 2 = 1) (h3 : 3 ≤ n) (hZ : Closed π s lev i Z) (c : Bool)
    {x : Bool × Fin n} (hx : ¬ IsRoot π s x) (hl : lev (lab π x) ≠ i) :
    exch π s lev i Z c (across π x) = exch π s lev i Z c x := by
  rw [exch, exch, lab_across, propext (ends_across hn h3 (hZ c) hx hl)]

theorem exch_labelling (hn : n % 2 = 1) (h3 : 3 ≤ n) (hC : IsChain π s t lev)
    (hZ : Closed π s lev i Z) : Labelling π s (exch π s lev i Z) where
  rim := by
    intro c x hx
    rw [exch, exch, circ_rimS hn h3 hC c hx, propext (ends_rimS hn h3 (hZ c) hx)]
  ne := by
    intro x hx
    have key : exch π s lev i Z (linkColour i 0) x ≠ exch π s lev i Z (linkColour i 1) x := by
      by_cases hl : lev (lab π x) = i
      · rw [exch_site_zero hl, exch_site_one hl]
        split_ifs <;> decide
      · rw [exch_zero, exch_one]
        by_cases h0 : circ (linkColour i 0) (lev (lab π x)) = i
        · rw [ite_eq_right (fun h1 ↦ hl (level_of_circ h0 h1))]
          split_ifs <;> decide
        · rw [ite_eq_right h0]
          split_ifs <;> decide
    rw [linkColour_one] at key
    cases h : linkColour i 0 <;> rw [h] at key
    · exact key
    · exact key.symm
  across := by
    intro x hx m
    by_cases hl : lev (lab π x) = i
    · have key : ∀ y, lev (lab π y) = i → ((exch π s lev i Z false y = m ∨
          exch π s lev i Z true y = m) ↔ (m = 0 ∨ m = 1)) := by
        intro y hy
        have h2 : (exch π s lev i Z false y = m ∨ exch π s lev i Z true y = m) ↔
            (exch π s lev i Z (linkColour i 0) y = m ∨
              exch π s lev i Z (linkColour i 1) y = m) := by
          rw [linkColour_one]
          cases linkColour i 0
          · rfl
          · exact or_comm
        rw [h2, exch_site_zero hy, exch_site_one hy]
        clear h2
        split_ifs <;> revert m <;> decide
      rw [key x hl, key _ (by rw [lab_across]; exact hl)]
    · rw [exch_across hn h3 hZ _ hx hl, exch_across hn h3 hZ _ hx hl]

/-- A class closed under the links is closed under the spokes of level `i`. -/
theorem closed_across (hL : LayerCoverStatement) (hP : PhaseStatement) (hn : n % 2 = 1)
    (h3 : 3 ≤ n) (hr : ¬ PermRemovable π) (hC : IsChain π s t lev)
    (hZ : Closed π s lev i Z) {x : Bool × Fin n} (hx : Site π s lev i x) :
    Z (across π x) ↔ Z x := by
  obtain ⟨d, hd⟩ := phase_labelling hL hP hn h3 hr (exch_labelling hn h3 hC hZ)
  -- a spoke of another level
  have hd0 : d = false := by
    obtain ⟨l, hl1, hlt, hli⟩ : ∃ l, 1 ≤ l ∧ l < t ∧ l ≠ i := by
      have := hC.three
      by_cases h : i = 1
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    obtain ⟨j, hj, hjl⟩ := hC.nonempty l hl1 hlt
    refine (hd j false false hj ?_).symm
    exact (exch_across hn h3 hZ false (x := (false, j)) hj (by
      change lev j ≠ i
      rw [hjl]; exact hli)).symm
  have key : ∀ j, j ≠ s → lev j = i → (Z (true, π j) ↔ Z (false, j)) := by
    intro j hj hji
    have hl1 : lev (lab π (false, j)) = i := hji
    have hl2 : lev (lab π (true, π j)) = i := by simpa [lab] using hji
    by_contra hcon
    have h01 : ∃ c c' : Bool, (c != c') = true ∧
        exch π s lev i Z c (false, j) = exch π s lev i Z c' (true, π j) := by
      by_cases hz : Z (false, j)
      · have hz' : ¬ Z (true, π j) := fun h ↦ hcon (by simp [h, hz])
        refine ⟨linkColour i 1, linkColour i 0, by rw [linkColour_one]; simp, ?_⟩
        rw [exch_site_one hl1, exch_site_zero hl2, ite_eq_left hz, ite_eq_right hz']
      · have hz' : Z (true, π j) := by
          by_contra h
          exact hcon (by simp [h, hz])
        refine ⟨linkColour i 0, linkColour i 1, by rw [linkColour_one]; simp, ?_⟩
        rw [exch_site_zero hl1, exch_site_one hl2, ite_eq_right hz, ite_eq_left hz']
    obtain ⟨c, c', hcc, he⟩ := h01
    have := hd j c c' hj he
    rw [hcc, hd0] at this
    exact absurd this (by decide)
  obtain ⟨b, a⟩ := x
  cases b
  · exact key a hx.1 hx.2
  · have h1 := key (π.symm a) (fun h ↦ hx.1 (by
      change a = π s
      rw [← h, Equiv.apply_symm_apply])) hx.2
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- A class closed under the links and the spokes of level `i` spreads along the circuits of the
colour `c`. -/
theorem ends_layerAdj (hn : n % 2 = 1) (h3 : 3 ≤ n) (hZ : Closed π s lev i Z)
    (ha : ∀ x, Site π s lev i x → (Z (across π x) ↔ Z x)) (c : Bool) {x y : Bool × Fin n}
    (h : LayerAdj π s c x y) :
    Ends π s lev i c Z (if IsRoot π s y then fwd y else y) ↔
      Ends π s lev i c Z (if IsRoot π s x then fwd x else x) := by
  have key : ∀ x, phase π s x = c →
      (Ends π s lev i c Z (if IsRoot π s (fwd x) then fwd (fwd x) else fwd x) ↔
        Ends π s lev i c Z (if IsRoot π s x then fwd x else x)) := by
    intro x hp
    by_cases hx : IsRoot π s x
    · rw [ite_eq_left hx, ite_eq_right (not_root_fwd h3 hx)]
    · have : rimS π s c x = if IsRoot π s (fwd x) then fwd (fwd x) else fwd x := by
        rw [rimS_eq, ite_eq_left hp]
      rw [← this, ite_eq_right hx, ends_rimS hn h3 (hZ c) hx]
  rcases h with ⟨hl, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · have hx : ¬ IsRoot π s x := fun h ↦ hl (isRoot_iff_lab.mp h)
    rw [ite_eq_right hx, ite_eq_right (by rw [isRoot_across]; exact hx)]
    by_cases hi : lev (lab π x) = i
    · rw [ends_site hi, ends_site (by rw [lab_across]; exact hi)]
      exact ha x ⟨hx, hi⟩
    · exact ends_across hn h3 (hZ c) hx hi
  · exact key x hp
  · exact (key y hp).symm

/-- Every vertex of a circuit of the chain that contains a vertex of level `i` lies on a link: the
walk from it ends at a vertex of level `i`. -/
theorem exists_run (hn : n % 2 = 1) (h3 : 3 ≤ n) (hC : IsChain π s t lev) (c : Bool)
    {x z : Bool × Fin n} (hx : Site π s lev i x) (hz : ¬ IsRoot π s z)
    (hc : circ c (lev (lab π z)) = circ c i) : ∃ y, Run π s lev i c z y := by
  have hpath := hC.conn c x z hx.1 hz (by rw [hx.2, hc])
  have key : Ends π s lev i c (fun _ ↦ True) (if IsRoot π s z then fwd z else z) := by
    clear hz hc
    induction hpath with
    | refl => rw [ite_eq_right hx.1, ends_site hx.2]; trivial
    | tail _ h ih =>
      exact (ends_layerAdj hn h3 (fun _ _ _ _ _ _ ↦ trivial) (fun _ _ ↦ Iff.rfl) c h).mpr ih
  rw [ite_eq_right hz] at key
  exact key.imp fun _ h ↦ h.1

/-- The links of the two colours connect all vertices of level `i`. -/
theorem closed_all (hL : LayerCoverStatement) (hP : PhaseStatement) (hn : n % 2 = 1)
    (h3 : 3 ≤ n) (hr : ¬ PermRemovable π) (hC : IsChain π s t lev)
    (hZ : Closed π s lev i Z) {x y : Bool × Fin n} (hx : Site π s lev i x)
    (hy : Site π s lev i y) (hZx : Z x) : Z y := by
  have hpath := hC.conn false x y hx.1 hy.1 (by rw [hx.2, hy.2])
  have key : Ends π s lev i false Z (if IsRoot π s y then fwd y else y) ↔
      Ends π s lev i false Z (if IsRoot π s x then fwd x else x) := by
    clear hy
    induction hpath with
    | refl => rfl
    | tail _ h ih =>
      exact (ends_layerAdj hn h3 hZ (fun z hz ↦ closed_across hL hP hn h3 hr hC hZ hz) false
        h).trans ih
  rw [ite_eq_right hx.1, ite_eq_right hy.1, ends_site hx.2, ends_site hy.2] at key
  exact key.mpr hZx

/-! ### The enumeration -/

/-- The light edges of the compression of two neighbouring circuits form a Hamilton circuit. -/
theorem hamStatement (hL : LayerCoverStatement) (hP : PhaseStatement) : HamStatement := by
  intro n π s t lev i hn h5 hr hC hi1 hit
  have h3 : 3 ≤ n := by omega
  let T := {x : Bool × Fin n // Site π s lev i x}
  have hex : ∀ (c : Bool) (x : T), ∃ y : T, Link π s lev i c x.1 y.1 := by
    intro c x
    obtain ⟨y, hy⟩ := exists_link hn h3 c x.2
    exact ⟨⟨y, link_site hn h3 x.2.1 hy⟩, hy⟩
  choose lam hlam using hex
  have hinv : ∀ c x, lam c (lam c x) = x := fun c x ↦
    Subtype.ext (link_det (hlam c (lam c x)) (link_symm hn h3 x.2 (hlam c x)))
  have hfix : ∀ c x, lam c x ≠ x := fun c x h ↦
    link_ne hn h3 x.2.1 (hlam c x) (congrArg Subtype.val h)
  obtain ⟨j, hj, hji⟩ := hC.nonempty i hi1 hit
  let x₀ : T := ⟨(false, j), hj, hji⟩
  obtain ⟨k, pos, hinj, hsurj, hlink⟩ := exists_enum (lam (linkColour i 0))
    (lam (linkColour i 1)) (hinv _) (hinv _) (hfix _) (hfix _) x₀ (by
      intro Z hZ0 hZp hZq x
      have hcl : Closed π s lev i (fun y ↦ ∃ h : Site π s lev i y, Z ⟨y, h⟩) := by
        rintro c y z hy hyz ⟨_, hZy⟩
        have hz : z = (lam c ⟨y, hy⟩).1 := link_det hyz (hlam c ⟨y, hy⟩)
        have hc : ∀ c w, Z w → Z (lam c w) :=
          both_colours i (fun c ↦ ∀ w, Z w → Z (lam c w)) hZp hZq
        subst hz
        exact ⟨(lam c ⟨y, hy⟩).2, hc c _ hZy⟩
      obtain ⟨_, h⟩ := closed_all hL hP hn h3 hr hC hcl x₀.2 x.2 ⟨x₀.2, hZ0⟩
      exact h)
  refine ⟨k, fun m ↦ (pos m).1, ⟨fun a b h ↦ hinj (Subtype.ext h), fun x ↦ ⟨fun h ↦ ?_, ?_⟩,
    fun m ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ := hsurj ⟨x, h⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  · rintro ⟨m, rfl⟩
    exact (pos m).2
  · rw [hlink, linkColour_mod]
    rcases Nat.mod_two_eq_zero_or_one m.val with h | h
    · rw [h, ite_eq_left rfl]; exact hlam _ _
    · rw [h, ite_eq_right (by decide)]; exact hlam _ _

end Ham
end RemovableCircuits
end GraphPuzzles
