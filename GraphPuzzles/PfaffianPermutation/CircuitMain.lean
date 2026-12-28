module

public import GraphPuzzles.PfaffianPermutation.CircuitRow
public import GraphPuzzles.PfaffianPermutation.CircuitWalk

@[expose] public section

/-!
# Outside circuits

Every outside label has one mate on each row, and every outside circuit has at least six labels.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Circuit

open RemovableCircuits BergeFulkersonPermutation

/-- Every outside label has exactly one mate on each row. -/
theorem matesStatement : MatesStatement := by
  intro n m π f q hn hm hR hS
  obtain ⟨HA, HB⟩ := hR
  obtain ⟨hc, hAA, hAB⟩ := hS
  have hqi : Function.Injective q := fun a b hab ↦ HB.injective (by simp only [hab])
  have hqs : Function.Surjective q := Finite.injective_iff_surjective.mp hqi
  have himg : Finset.univ.image (fun j ↦ π (f (q j))) = (Finset.univ.image f).image π := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨q j, hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := hqs j
      exact ⟨k, hj⟩
  have hran : ∀ x, π x ∈ Set.range (fun j ↦ π (f (q j))) ↔ x ∈ Set.range f := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨q j, π.injective hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, rfl⟩ := hqs j
      exact ⟨k, rfl⟩
  have hoA := Missing.next_odd hm HA hn hc hAA
  have hoB := Missing.next_odd (h := fun j ↦ π (f (q j))) hm HB hn
    (by rw [himg, Finset.card_image_of_injective _ π.injective]; exact hc)
    (by rw [himg]; exact hAB)
  refine ⟨fun x hx ↦ ⟨mates_exists hm HA hoA hx, ?_⟩, fun x y y' ↦ mates_unique hm HA,
    fun x y y' h1 h2 ↦ π.injective (mates_unique (h := fun j ↦ π (f (q j))) hm HB h1 h2),
    fun x y ↦ mates_out hm HA, fun x y hxy ↦ ?_⟩
  · obtain ⟨y, hy⟩ := mates_exists (h := fun j ↦ π (f (q j))) hm HB hoB
      (fun h ↦ hx ((hran x).mp h))
    obtain ⟨y, rfl⟩ := π.surjective y
    exact ⟨y, hy⟩
  · obtain ⟨h1, h2, h3⟩ := mates_out (h := fun j ↦ π (f (q j))) hm HB hxy
    exact ⟨fun h ↦ h1 ((hran x).mpr h), fun h ↦ h2 ((hran y).mpr h), fun h ↦ h3 (h ▸ rfl)⟩

/-- Two labels are not consecutive on both rows. -/
theorem no_common {n : ℕ} {π : Equiv.Perm (Fin n)} (hN : NoCommonAdjacency π) {x y : Fin n}
    (h1 : Link x y) (h2 : Link (π x) (π y)) : False := by
  rcases h1 with rfl | rfl
  · exact h2.elim (fun h ↦ (hN x).1 h.symm) (hN x).2
  · exact h2.elim (hN y).2 (fun h ↦ (hN y).1 h.symm)

/-- **Outside circuits.** -/
theorem circuitStatement : CircuitStatement := by
  intro n m π f q hn hm hR hS hN hQ x hx r
  obtain ⟨hex, huA, huB, hoA, hoB⟩ := matesStatement n m π f q hn hm hR hS
  -- mates on the row named by `b`
  let R : Bool → Fin n → Fin n → Prop := fun b ↦ cond b (MatesB π f q) (MatesA f)
  have hRex : ∀ b x, x ∉ Set.range f → ∃ y, R b x y := by
    rintro (_ | _) x hx
    exacts [(hex x hx).1, (hex x hx).2]
  have hRu : ∀ b x y y', R b x y → R b x y' → y = y' := by
    rintro (_ | _)
    exacts [huA, huB]
  have hRo : ∀ b x y, R b x y → x ∉ Set.range f ∧ y ∉ Set.range f ∧ x ≠ y := by
    rintro (_ | _)
    exacts [hoA, hoB]
  have hRs : ∀ b x y, R b x y → R b y x := by
    rintro (_ | _) x y h
    exacts [Or.symm h, Or.symm h]
  choose g hg using hRex
  let M : Bool → {x // x ∉ Set.range f} → {x // x ∉ Set.range f} := fun b x ↦
    ⟨g b x.1 x.2, (hRo b _ _ (hg b x.1 x.2)).2.1⟩
  have hMR : ∀ b x, R b x.1 (M b x).1 := fun b x ↦ hg b x.1 x.2
  obtain ⟨z, p, h0, hs, hp, hpar, hper, hinj, hcl⟩ := exists_walk (M := M)
    (fun b x ↦ Subtype.ext (hRu b _ _ _ (hMR b (M b x)) (hRs b _ _ (hMR b x))))
    (fun b x h ↦ (hRo b _ _ (hMR b x)).2.2 (congrArg Subtype.val h).symm) ⟨x, hx⟩ r
  have hstep : ∀ i, R (dir r i) (z i).1 (z (i + 1)).1 := by
    intro i
    rw [hs]
    exact hMR _ _
  have hLA : ∀ a b, R false a b → Link a b := fun a b h ↦ mates_link h
  have hLB : ∀ a b, R true a b → Link (π a) (π b) := fun a b h ↦
    mates_link (h := fun j ↦ π (f (q j))) h
  have h2 : p ≠ 2 := by
    intro h2
    have e : z 2 = z 0 := by simpa only [h2, Nat.zero_add] using hper 0
    have s0 := hstep 0
    have s1 := hstep 1
    rw [e] at s1
    cases r
    · exact no_common hN (hLA _ _ s0) (hLB _ _ (hRs _ _ _ s1))
    · exact no_common hN (hLA _ _ (hRs _ _ _ s1)) (hLB _ _ s0)
  have h4 : p ≠ 4 := by
    intro h4
    have e : z 4 = z 0 := by simpa only [h4, Nat.zero_add] using hper 0
    have s0 := hstep 0
    have s1 := hstep 1
    have s2 := hstep 2
    have s3 := hstep 3
    rw [e] at s3
    have hd : ∀ i j, i < 4 → j < 4 → i ≠ j → (z i).1 ≠ (z j).1 := fun i j hi hj hij h ↦
      hij (hinj i (by omega) j (by omega) (Subtype.ext h))
    cases r
    · exact hQ ⟨_, _, _, _, hd 0 1 (by decide) (by decide) (by decide),
        hd 0 2 (by decide) (by decide) (by decide), hd 0 3 (by decide) (by decide) (by decide),
        hd 1 2 (by decide) (by decide) (by decide), hd 1 3 (by decide) (by decide) (by decide),
        hd 2 3 (by decide) (by decide) (by decide), hLA _ _ s0, hLA _ _ s2, hLB _ _ s1,
        hLB _ _ s3⟩
    · exact hQ ⟨_, _, _, _, hd 1 2 (by decide) (by decide) (by decide),
        hd 1 3 (by decide) (by decide) (by decide), hd 1 0 (by decide) (by decide) (by decide),
        hd 2 3 (by decide) (by decide) (by decide), hd 2 0 (by decide) (by decide) (by decide),
        hd 3 0 (by decide) (by decide) (by decide), hLA _ _ s1, hLA _ _ s3, hLB _ _ s2,
        hLB _ _ s0⟩
  refine ⟨fun i ↦ (z i).1, p, congrArg Subtype.val h0, fun i ↦ ?_, fun i ↦ (z i).2, by omega,
    hpar, fun i ↦ congrArg Subtype.val (hper i),
    fun i hi j hj h ↦ hinj i hi j hj (Subtype.ext h), fun i y hy ↦ ?_⟩
  · have h1 := hstep i
    split_ifs with hi
    · rw [show dir r i = false from decide_eq_false (by omega)] at h1
      exact h1
    · rw [show dir r i = true from decide_eq_true (by omega)] at h1
      exact h1
  · obtain ⟨b, hb⟩ : ∃ b, R b (z i).1 y := hy.elim (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, h⟩
    obtain ⟨j, hj, h⟩ := hcl i b
    exact ⟨j, hj, (congrArg Subtype.val h).trans (hRu b _ _ _ (hMR b _) hb)⟩

end Circuit
end PfaffianPermutation
end GraphPuzzles
