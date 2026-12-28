module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Restriction of an arrangement to a support

For a support `S` with `m` labels, `e` and `e'` are the increasing enumerations of `S` and of
`S.image π`, and `ρ` is the permutation with `e' (ρ i) = π (e i)`. A step of a restricted row is
an odd number of steps of the original row, so `e` and `e'` preserve parities of distances.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Restrict

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {m n : ℕ}

/-- The increasing map `e` preserves the parity of differences. -/
def ParityMap (e : Fin m → Fin n) : Prop :=
  ∀ i j : Fin m, i < j → ((e j).val - (e i).val) % 2 = (j.val - i.val) % 2

/-- The members of `T.image e` between two values of `e` are the images of those between. -/
theorem card_between {e : Fin m → Fin n} (he : StrictMono e) (T : Finset (Fin m))
    (i j : Fin m) :
    ((T.image e).filter fun z ↦ e i < z ∧ z < e j).card =
      (T.filter fun z ↦ i < z ∧ z < j).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ he.injective]
  simp only [he.lt_iff_lt]

theorem parityMap_of_altRow {e : Fin m → Fin n} (he : StrictMono e)
    (h : AltRow (Finset.univ.image e)) : ParityMap e := by
  intro i j hij
  have h1 := h (e i) (by simp) (e j) (by simp) (he hij)
  rw [card_between he] at h1
  have h2 : (Finset.univ.filter fun z : Fin m ↦ i < z ∧ z < j) = Finset.Ioo i j := by
    ext z; simp
  rw [h2, Fin.card_Ioo] at h1
  have h3 : i.val < j.val := hij
  omega

theorem altRow_image_iff {e : Fin m → Fin n} (he : StrictMono e) (hp : ParityMap e)
    (T : Finset (Fin m)) : AltRow (T.image e) ↔ AltRow T := by
  constructor
  · intro h x hx y hy hxy
    have h1 := h (e x) (Finset.mem_image_of_mem e hx) (e y) (Finset.mem_image_of_mem e hy)
      (he hxy)
    rw [card_between he] at h1
    have h2 := hp x y hxy
    omega
  · intro h a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    have hxy := he.lt_iff_lt.1 hab
    have h1 := h x hx y hy hxy
    rw [card_between he]
    have h2 := hp x y hxy
    omega

/-- The forward distance without the remainder. -/
theorem off_eq (x y : Fin n) :
    off x y = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val := by
  have hx := x.isLt
  have hy := y.isLt
  unfold off
  split_ifs with h
  · rw [show y.val + (n - x.val) = y.val - x.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Forward distances keep their parity. -/
theorem off_parity {e : Fin m → Fin n} (he : StrictMono e) (hp : ParityMap e)
    (hm : m % 2 = 1) (hn : n % 2 = 1) (x y : Fin m) : off (e x) (e y) % 2 = off x y % 2 := by
  have b1 := (e x).isLt
  have b2 := (e y).isLt
  have b3 := x.isLt
  have b4 := y.isLt
  rcases lt_trichotomy x y with h | h | h
  · have h1 := hp x y h
    have h2 : (e x).val < (e y).val := he h
    have h3 : x.val < y.val := h
    simp only [off_eq]
    split_ifs <;> omega
  · subst h
    simp only [off_eq]
    split_ifs <;> omega
  · have h1 := hp y x h
    have h2 : (e y).val < (e x).val := he h
    have h3 : y.val < x.val := h
    simp only [off_eq]
    split_ifs <;> omega

/-- Forward distances from a fixed slot keep their order. -/
theorem off_lt {e : Fin m → Fin n} (he : StrictMono e) {x y z : Fin m}
    (h : off x y < off x z) : off (e x) (e y) < off (e x) (e z) := by
  have hxy : x ≤ y ↔ e x ≤ e y := he.le_iff_le.symm
  have hxz : x ≤ z ↔ e x ≤ e z := he.le_iff_le.symm
  have hyz : y < z ↔ e y < e z := he.lt_iff_lt.symm
  simp only [Fin.le_def, Fin.lt_def] at hxy hxz hyz
  have b1 := (e x).isLt
  have b2 := (e y).isLt
  have b3 := (e z).isLt
  have b4 := x.isLt
  have b5 := y.isLt
  have b6 := z.isLt
  simp only [off_eq] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- `Reads` is carried by increasing maps of the two rows. -/
theorem reads_lift {k : ℕ} {ρ : Equiv.Perm (Fin m)} {π : Equiv.Perm (Fin n)}
    {e e' : Fin m → Fin n} (he : StrictMono e) (he' : StrictMono e')
    (hc : ∀ i, e' (ρ i) = π (e i)) {g : Fin (k + 1) → Fin m} {q : Fin (k + 1) → Fin (k + 1)}
    (h : Reads ρ g q) : Reads π (e ∘ g) q := by
  refine ⟨fun a b hab ↦ off_lt he (h.1 hab), fun a b hab ↦ ?_⟩
  simp only [Function.comp_apply, ← hc]
  exact off_lt he' (h.2 hab)

/-- An increasing map read backwards on both sides. -/
def flip (e : Fin m → Fin n) : Fin m → Fin n := fun i ↦ Fin.rev (e (Fin.rev i))

theorem flip_strictMono {e : Fin m → Fin n} (he : StrictMono e) : StrictMono (flip e) := by
  intro a b hab
  exact Fin.rev_lt_rev.2 (he (Fin.rev_lt_rev.2 hab))

/-- A variant of the restriction is the restriction of the variant. -/
theorem variant_lift {ρ ρ' σ : Equiv.Perm (Fin m)} {π : Equiv.Perm (Fin n)}
    {e e' : Fin m → Fin n} (he : StrictMono e) (he' : StrictMono e')
    (hc : ∀ i, e' (ρ i) = π (e i)) (h : IsVariant ρ ρ' σ) :
    ∃ (π' τ : Equiv.Perm (Fin n)) (d d' : Fin m → Fin n), IsVariant π π' τ ∧ StrictMono d ∧
      StrictMono d' ∧ (∀ i, d' (ρ' i) = π' (d i)) ∧ ∀ i, d (σ i) = τ (e i) := by
  have hc' : ∀ i, e (ρ⁻¹ i) = π⁻¹ (e' i) := by
    intro i
    rw [Equiv.Perm.eq_inv_iff_eq, ← hc]
    exact congrArg e' (Equiv.apply_symm_apply ρ i)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨π, 1, e, e', Or.inl ⟨rfl, rfl⟩, he, he', hc, fun _ ↦ rfl⟩
  · refine ⟨_, _, flip e, flip e', Or.inr (Or.inl ⟨rfl, rfl⟩), flip_strictMono he,
      flip_strictMono he', fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp [flip, hc]
  · exact ⟨_, _, e', e, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), he', he, hc', hc⟩
  · refine ⟨_, _, flip e', flip e, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), flip_strictMono he',
      flip_strictMono he, fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [flip] using hc' i.rev
    · simp [flip, hc]

theorem equivTo_lift {k : ℕ} {ρ : Equiv.Perm (Fin m)} {π : Equiv.Perm (Fin n)}
    {e e' : Fin m → Fin n} (he : StrictMono e) (he' : StrictMono e')
    (hc : ∀ i, e' (ρ i) = π (e i)) {q : Fin (k + 1) → Fin (k + 1)}
    (h : EquivTo ρ Finset.univ q) : EquivTo π (Finset.univ.image e) q := by
  obtain ⟨ρ', σ, hv, g, hg, hi⟩ := h
  obtain ⟨π', τ, d, d', hv', hd, hd', hcd, hs⟩ := variant_lift he he' hc hv
  refine ⟨π', τ, hv', d ∘ g, reads_lift hd hd' hcd hg, ?_⟩
  rw [← Finset.image_image, hi, Finset.image_image, Finset.image_image]
  exact congrArg (fun F ↦ Finset.univ.image F) (funext hs)

theorem inv_lift {ρ : Equiv.Perm (Fin m)} {π : Equiv.Perm (Fin n)}
    {e e' : Fin m → Fin n} (he : StrictMono e) (he' : StrictMono e')
    (hc : ∀ i, e' (ρ i) = π (e i)) (T : Finset (Fin m)) : inv ρ T = inv π (T.image e) := by
  unfold inv
  rw [← Finset.card_image_of_injective _ (he.injective.prodMap he.injective)]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy, hr⟩, rfl, rfl⟩
    refine ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, he hxy, ?_⟩
    rw [← hc, ← hc]
    exact he' hr
  · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hxy, hr⟩
    rw [← hc, ← hc] at hr
    exact ⟨x, y, ⟨⟨hx, hy⟩, he.lt_iff_lt.1 hxy, he'.lt_iff_lt.1 hr⟩, rfl, rfl⟩

/-- The restriction to a set: increasing enumerations of the two rows and the permutation. -/
theorem exists_restriction (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    ∃ (ρ : Equiv.Perm (Fin S.card)) (e e' : Fin S.card → Fin n), StrictMono e ∧ StrictMono e' ∧
      Finset.univ.image e = S ∧ Finset.univ.image e' = S.image π ∧ ∀ i, e' (ρ i) = π (e i) := by
  have hcard : (S.image π).card = S.card := Finset.card_image_of_injective _ π.injective
  let e := S.orderEmbOfFin rfl
  let e' := (S.image π).orderEmbOfFin hcard
  have hS : Finset.univ.image e = S := Finset.image_orderEmbOfFin_univ S rfl
  have hS' : Finset.univ.image e' = S.image π := Finset.image_orderEmbOfFin_univ _ hcard
  have hex : ∀ i, ∃ j, e' j = π (e i) := by
    intro i
    have h1 : π (e i) ∈ Finset.univ.image e' := by
      rw [hS']
      exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S rfl i)
    simpa using h1
  choose r hr using hex
  have hinj : Function.Injective r := by
    intro i j hij
    apply e.injective
    apply π.injective
    rw [← hr, ← hr, hij]
  exact ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.1 hinj), e, e', e.strictMono,
    e'.strictMono, hS, hS', hr⟩

theorem restrictStatement : RestrictStatement := by
  intro n π hn S hS
  obtain ⟨ρ, e, e', he, he', hi, hi', hc⟩ := exists_restriction π S
  have hp : ParityMap e := parityMap_of_altRow he (by rw [hi]; exact hS.2.1)
  have hp' : ParityMap e' := parityMap_of_altRow he' (by rw [hi']; exact hS.2.2)
  have hA := off_parity he hp hS.1 hn
  have hB : ∀ x y, off (π (e x)) (π (e y)) % 2 = off (ρ x) (ρ y) % 2 := by
    intro x y
    rw [← hc, ← hc]
    exact off_parity he' hp' hS.1 hn _ _
  refine ⟨S.card, ρ, e, hS.1, he, hi, fun T ↦ ?_, inv_lift he he' hc, fun x y ↦ ?_,
    fun x y ↦ ?_, fun k q h ↦ ?_⟩
  · have h1 : (T.image e).image π = (T.image ρ).image e' := by
      rw [Finset.image_image, Finset.image_image]
      exact congrArg (fun F ↦ T.image F) (funext fun i ↦ (hc i).symm)
    unfold IsSupport
    rw [h1, altRow_image_iff he hp, altRow_image_iff he' hp',
      Finset.card_image_of_injective _ he.injective]
  · unfold Agree
    rw [hA, hB, he.injective.ne_iff]
  · unfold Arrow
    rw [hA, hB]
  · have h1 := equivTo_lift he he' hc h
    rwa [hi] at h1

end Restrict
end PfaffianPermutation
end GraphPuzzles
