module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.BasicMain
public import GraphPuzzles.PfaffianPermutation.FifteenBasic
public import GraphPuzzles.PfaffianPermutation.VariantMain
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# The four patterns of a support with five labels

`patternStatement`: a support with five labels that contains the arrow `x → y`, read from `x`
forwards or from `y` backwards, is one of the four patterns of Section 4.3 of
*Graph Puzzles IV.8*.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SCover

open BergeFulkersonPermutation

variable {n : ℕ}

/-- The distance between two labels from their distances from a third label. -/
theorem off_root (r a b : Fin n) :
    off a b = if off r a ≤ off r b then off r b - off r a else off r b + n - off r a := by
  have := a.isLt
  have := b.isLt
  have := r.isLt
  rw [Fifteen.off_eq a b, Fifteen.off_eq r a, Fifteen.off_eq r b]
  split_ifs <;> omega

theorem off_rev (a b : Fin n) : off a.rev b.rev = off b a := by
  have := a.isLt
  have := b.isLt
  rw [Fifteen.off_eq, Fifteen.off_eq]
  simp only [Fin.val_rev]
  split_ifs <;> omega

/-- The labels of a set in the order of the row read from one of them. -/
theorem exists_list {m : ℕ} (S : Finset (Fin n)) (hS : S.card = m + 1) {r : Fin n} (hr : r ∈ S) :
    ∃ g : Fin (m + 1) → Fin n, g 0 = r ∧ StrictMono (fun i ↦ off r (g i)) ∧
      Finset.univ.image g = S := by
  have hinj : Function.Injective fun x ↦ off r x := fun _ _ h ↦ Fifteen.off_inj r h
  have hc : (S.image fun x ↦ off r x).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, hS]
  let e := (S.image fun x ↦ off r x).orderEmbOfFin hc
  have he : ∀ i, ∃ x ∈ S, off r x = e i := fun i ↦
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hc i)
  choose g hg hge using he
  have hmono : StrictMono fun i ↦ off r (g i) := by
    intro i j hij
    simp only [hge]
    exact e.strictMono hij
  have him : Finset.univ.image g = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hg i
    · rw [Fifteen.card_list g r hmono, hS]
  refine ⟨g, ?_, hmono, him⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (him ▸ hr)
  have h0 := hmono.monotone (Fin.zero_le i)
  simp only [hi, Fifteen.off_self] at h0
  exact Fifteen.off_inj r (by rw [Fifteen.off_self]; omega)

/-- The arrow between the labels at the positions `i` and `j` of the row `B`. -/
def Ar (σ : Fin 5 → Fin 5) (i j : Fin 5) : Prop :=
  (j.val + 5 - i.val) % 5 % 2 = 1 ∧ ((σ j).val + 5 - (σ i).val) % 5 % 2 = 1

instance (σ : Fin 5 → Fin 5) (i j : Fin 5) : Decidable (Ar σ i j) := by unfold Ar; infer_instance

/-- The 24 orders. -/
theorem orders : ∀ a b c d : Fin 5, (∀ i j, ![0, a, b, c, d] i = ![0, a, b, c, d] j → i = j) →
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p ↦
      p.1 < p.2 ∧ ![0, a, b, c, d] p.2 < ![0, a, b, c, d] p.1).card % 2 = 0 →
    (∀ i j l, ¬ (Ar ![0, a, b, c, d] i j ∧ Ar ![0, a, b, c, d] j l ∧ Ar ![0, a, b, c, d] l i)) →
    ∀ m : Fin 5, m.val % 2 = 1 → (![0, a, b, c, d] m).val % 2 = 1 →
      ∃ Q ∈ Search.patterns, Q.2 = (![0, a, b, c, d] m).val ∧
        ∀ i : Fin 5, Q.1.getD (![0, a, b, c, d] i).val 0 = i.val := by
  decide +kernel

theorem forward (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} (hs : SignRule π) {x y : Fin n}
    (hxy : Arrow π x y) (hc : Search.Covered π x y) :
    ∃ P ∈ Search.patterns, ∃ g : ℕ → Fin n, g 0 = x ∧ g P.2 = y ∧
      Search.ReadsPattern (fun z ↦ off x z) (fun z ↦ off (π x) (π z)) P.1 g := by
  obtain ⟨S, hS, h5, hx, hy⟩ := hc
  obtain ⟨g, g0, gm, gS⟩ := exists_list (m := 4) S h5 hx
  obtain ⟨h, h0, hm, hS'⟩ := exists_list (m := 4) (S.image π)
    (by rw [Finset.card_image_of_injective _ π.injective, h5]) (Finset.mem_image_of_mem π hx)
  have hσ : ∀ i, ∃ j, π (g j) = h i := by
    intro i
    have : h i ∈ S.image π := hS' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨z, hz, hzi⟩ := Finset.mem_image.1 this
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (gS ▸ hz)
    exact ⟨j, hzi⟩
  choose σ hσ using hσ
  have hinj : Function.Injective σ := by
    intro i j hij
    apply hm.injective
    simp only [← hσ, hij]
  have hsur : Function.Surjective σ := Finite.injective_iff_surjective.1 hinj
  have pA : ∀ i, off x (g i) % 2 = i.val % 2 := by
    intro i
    have := Fifteen.list_of_altRow hn (m := 4) rfl g (by rw [g0]; exact gm)
      (by rw [gS]; exact hS.2.1) i
    rwa [g0] at this
  have pB : ∀ i, off (π x) (π (g (σ i))) % 2 = i.val % 2 := by
    intro i
    have := Fifteen.list_of_altRow hn (m := 4) rfl h (by rw [h0]; exact hm)
      (by rw [hS']; exact hS.2.2) i
    rw [h0] at this
    rwa [hσ]
  have hmB : StrictMono fun i ↦ off (π x) (π (g (σ i))) := by simpa only [hσ] using hm
  have hsign := Fifteen.sign_list hn hs (m := 5) rfl g x (π x) σ hsur gm hmB pA pB
  have hσ0 : σ 0 = 0 := by
    apply gm.injective
    have : π (g (σ 0)) = π x := by rw [hσ, h0]
    simp only [π.injective this, g0]
  have key : ∀ (r : Fin n) (f : Fin 5 → Fin n), StrictMono (fun i ↦ off r (f i)) →
      (∀ i, off r (f i) % 2 = i.val % 2) → ∀ i j,
      off (f i) (f j) % 2 = (j.val + 5 - i.val) % 5 % 2 := by
    intro r f fm fp i j
    have h1 := fp i
    have h2 := fp j
    have h3 := Fifteen.off_lt r (f i)
    have h4 := i.isLt
    have h5 := j.isLt
    have h6 : off r (f i) ≤ off r (f j) ↔ i.val ≤ j.val := fm.le_iff_le
    rw [off_root r]
    split_ifs with h7
    · have := h6.1 h7
      omega
    · have : ¬ i.val ≤ j.val := fun h ↦ h7 (h6.2 h)
      omega
  have hvec : σ = ![0, σ 1, σ 2, σ 3, σ 4] := by
    funext i
    fin_cases i
    · exact hσ0
    all_goals rfl
  have hAr : ∀ i j, Ar σ i j → Arrow π (g (σ i)) (g (σ j)) := fun i j hij ↦
    ⟨by rw [key x g gm pA]; exact hij.2,
      by rw [key (π x) (fun i ↦ π (g (σ i))) hmB pB]; exact hij.1⟩
  have htri : ∀ i j l, ¬ (Ar σ i j ∧ Ar σ j l ∧ Ar σ l i) := fun i j l h ↦
    Basic.noDirectedTriangleStatement n π hn hs
      ⟨_, _, _, hAr _ _ h.1, hAr _ _ h.2.1, hAr _ _ h.2.2⟩
  obtain ⟨m, hm'⟩ : ∃ m, g (σ m) = y := by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (gS ▸ hy)
    obtain ⟨m, rfl⟩ := hsur j
    exact ⟨m, hj⟩
  have hfin := orders (σ 1) (σ 2) (σ 3) (σ 4)
  rw [← hvec] at hfin
  obtain ⟨Q, hQ, hQ2, hQ1⟩ := hfin (fun i j h ↦ hinj h) (by simpa using hsign) htri m
    (by rw [← pB, hm']; exact hxy.2) (by rw [← pA, hm']; exact hxy.1)
  have hget : ∀ i (hi : i < 5), ∃ j : Fin 5, (⟨i, hi⟩ : Fin 5) = σ j ∧ Q.1.getD i 0 = j.val := by
    intro i hi
    obtain ⟨j, hj⟩ := hsur ⟨i, hi⟩
    refine ⟨j, hj.symm, ?_⟩
    rw [← hQ1 j, hj]
  refine ⟨Q, hQ, fun i ↦ if hi : i < 5 then g ⟨i, hi⟩ else x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using g0
  · simp only [hQ2, (σ m).isLt, ↓reduceDIte, Fin.eta, hm']
  · intro i j hij hj
    simp only [hj, hij.trans hj, ↓reduceDIte]
    exact gm hij
  · intro i hi
    simp only [hi, ↓reduceDIte]
    exact pA _
  · intro i hi j hj hij
    simp only [hi, hj, ↓reduceDIte]
    obtain ⟨a, ha, ha'⟩ := hget i hi
    obtain ⟨b, hb, hb'⟩ := hget j hj
    rw [ha, hb]
    rw [ha', hb'] at hij
    exact hmB hij
  · intro i hi
    simp only [hi, ↓reduceDIte]
    obtain ⟨a, ha, ha'⟩ := hget i hi
    rw [ha, ha']
    exact pB a

theorem arrow_rev {π : Equiv.Perm (Fin n)} {x y : Fin n} (h : Arrow π x y) :
    Arrow (Variant.rv π) y.rev x.rev := by
  unfold Arrow at *
  simpa only [Variant.rv_apply, Fin.rev_rev, off_rev] using h

theorem covered_rev {π : Equiv.Perm (Fin n)} {x y : Fin n} (h : Search.Covered π x y) :
    Search.Covered (Variant.rv π) y.rev x.rev := by
  obtain ⟨S, hS, h5, hx, hy⟩ := h
  have hcard : (S.image Fin.rev).card = S.card :=
    Finset.card_image_of_injective _ Fin.rev_injective
  have himg : (S.image Fin.rev).image (Variant.rv π) = (S.image π).image Fin.rev := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    simp [Variant.rv_apply]
  exact ⟨S.image Fin.rev, ⟨by rw [hcard]; exact hS.1, Variant.altRow_rev hS.2.1,
    by rw [himg]; exact Variant.altRow_rev hS.2.2⟩, by rw [hcard, h5],
    Finset.mem_image_of_mem _ hy, Finset.mem_image_of_mem _ hx⟩

/-- **Section 4.3, the four patterns.** -/
theorem patterns_read : Search.PatternStatement := by
  intro n π hn hs x y hxy hc
  refine ⟨forward hn hs hxy hc, ?_⟩
  obtain ⟨P, hP, g, g0, g1, h1, h2, h3, h4⟩ :=
    forward hn (Variant.signRule_rev hs) (arrow_rev hxy) (covered_rev hc)
  have e1 : ∀ z : Fin n, off z.rev y = off y.rev z := fun z ↦ by
    rw [← off_rev, Fin.rev_rev]
  have e2 : ∀ z : Fin n, off (π z.rev) (π y) = off (Variant.rv π y.rev) (Variant.rv π z) :=
    fun z ↦ by rw [Variant.rv_apply, Variant.rv_apply, off_rev, Fin.rev_rev]
  refine ⟨P, hP, fun i ↦ (g i).rev, by simp [g0], by simp [g1], ?_, ?_, ?_, ?_⟩
  · simpa only [e1] using h1
  · simpa only [e1] using h2
  · simpa only [e2] using h3
  · simpa only [e2] using h4

end SCover
end PfaffianPermutation
end GraphPuzzles
