module

public import GraphPuzzles.RemovableCircuits.MinimalBasic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Restrictions of a normal form and the facts inherited from their admissible trees
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Minimal

open MarkedPair

variable {N : ℕ}

/-- The restriction of a normal form to a set of points, in prescribed directions. -/
theorem exists_restriction (g : Geo N) (R : Fin N → Prop) (rP rQ : Bool) :
    ∃ n, (∀ w, ¬ R w → n < N) ∧ ∃ g' : Geo n, g.IsRestriction R rP rQ g' := by
  classical
  set F : Finset (Fin N) := Finset.univ.filter R with hF
  have hG : (F.map g.ht.toEmbedding).card = F.card := Finset.card_map _
  let φ₀ := F.orderIsoOfFin rfl
  let ψ := (F.map g.ht.toEmbedding).orderIsoOfFin hG
  let e : F ≃ (F.map g.ht.toEmbedding : Finset (Fin N)) :=
    g.ht.subtypeEquiv (fun a ↦ by simp)
  let rp : Equiv.Perm (Fin F.card) := if rP then Fin.revPerm else Equiv.refl _
  let rq : Equiv.Perm (Fin F.card) := if rQ then Fin.revPerm else Equiv.refl _
  let φ : Fin F.card → Fin N := fun k ↦ (φ₀ (rp k)).1
  have hφ : Function.Injective φ := fun a b h ↦
    rp.injective (φ₀.injective (Subtype.ext h))
  refine ⟨F.card, fun w hw ↦ ?_,
    ⟨((rp.trans φ₀.toEquiv).trans e).trans (ψ.symm.toEquiv.trans rq),
      fun k ↦ xor (g.sg (φ k)) (xor rP rQ), false⟩, rfl, φ, hφ, fun z ↦ ?_, fun k l ↦ ?_,
      fun k l ↦ ?_, fun _ ↦ rfl⟩
  · calc F.card < (Finset.univ : Finset (Fin N)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨w, Finset.mem_univ _, hw⟩)
      _ = N := by simp
  · constructor
    · intro hz
      refine ⟨rp.symm (φ₀.symm ⟨z, by simp [hF, hz]⟩), ?_⟩
      simp [φ]
    · rintro ⟨k, rfl⟩
      have := (φ₀ (rp k)).2
      exact (Finset.mem_filter.1 this).2
  · have key : ∀ a b, (φ₀ a).1 < (φ₀ b).1 ↔ a < b := fun a b ↦ φ₀.lt_iff_lt
    cases rP <;> simp [φ, rp, key]
  · have key : ∀ a b, ψ.symm a < ψ.symm b ↔ a.1 < b.1 := fun a b ↦ ψ.symm.lt_iff_lt
    cases rQ <;> simp [φ, rq, key, e, Equiv.subtypeEquiv]

theorem inv_symm {g : Geo N} {x y : Fin N} (h : g.Inv x y) : g.Inv y x := Or.symm h

/-- What an admissible tree for the points of `R` gives, stated for the points of `R`. -/
structure SetFacts (g : Geo N) (R : Fin N → Prop) (rP rQ : Bool) : Prop where
  twin : ∀ R' : Fin N → Prop, (∀ z, R' z → R z) → (∃ x y, R' x ∧ R' y ∧ x ≠ y) →
    ∃ x y, R' x ∧ R' y ∧ x ≠ y ∧ g.AdjOn R' x y
  p4free : ∀ p₁ p₂ p₃ p₄, R p₁ → R p₂ → R p₃ → R p₄ → ¬ g.InducedPath p₁ p₂ p₃ p₄
  agree : rP = false → rQ = false → (∀ x y, ¬ g.InnerDigon x y) →
    (∀ x y z, R x → R y → x < z → z < y → R z) →
    (∀ x y z, R x → R y → g.ht x < g.ht z → g.ht z < g.ht y → R z) →
    ∀ x y, R x → R y → x < y → g.ht x < g.ht y
  univPos : rP = rQ → (∃ x y, R x ∧ R y ∧ x ≠ y) → Geo.ConnOn R g.Inv →
    ∃ u, R u ∧ g.sg u = true ∧ ∀ z, R z → z ≠ u → g.Inv u z
  univNeg : rP = (!rQ) → (∃ x y, R x ∧ R y ∧ x ≠ y) → Geo.ConnOn R (fun s t ↦ s ≠ t ∧ ¬ g.Inv s t) →
    ∃ u, R u ∧ g.sg u = false ∧ ∀ z, R z → z ≠ u → ¬ g.Inv u z

theorem two_le_of_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : 2 ≤ n := by
  have := a.2; have := b.2
  have : a.1 ≠ b.1 := fun e ↦ h (Fin.ext e)
  omega

theorem setFacts {g : Geo N} {R : Fin N → Prop} {rP rQ : Bool} {n : ℕ} {g' : Geo n}
    (hr : g.IsRestriction R rP rQ g') (hT : g'.TreeFacts) : SetFacts g R rP rQ := by
  obtain ⟨-, φ, hφ, hR, hP, hQ, hsg⟩ := hr
  have hRφ : ∀ k, R (φ k) := fun k ↦ (hR _).2 ⟨k, rfl⟩
  have hinv : rP = rQ → ∀ k l, g'.Inv k l ↔ g.Inv (φ k) (φ l) := by
    rintro rfl k l
    unfold Geo.Inv
    rw [hQ, hQ, hP, hP]
    cases rP
    · simp
    · simp; tauto
  have hninv : rP = (!rQ) → ∀ k l, g'.Inv k l ↔ (k ≠ l ∧ ¬ g.Inv (φ k) (φ l)) := by
    rintro rfl k l
    by_cases hkl : k = l
    · subst hkl; simp [Geo.Inv]
    have h1 : (φ k).1 ≠ (φ l).1 := fun e ↦ hkl (hφ (Fin.ext e))
    have h2 : (g.ht (φ k)).1 ≠ (g.ht (φ l)).1 := fun e ↦ hkl (hφ (g.ht.injective (Fin.ext e)))
    unfold Geo.Inv
    rw [hQ, hQ, hP, hP]
    cases rQ <;> simp only [Fin.lt_def, Bool.not_true, Bool.not_false, ite_true, ite_false,
      Bool.false_eq_true, ne_eq, hkl, not_false_eq_true, true_and] <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro R' hR' ⟨x, y, hx, hy, hxy⟩
    obtain ⟨k, rfl⟩ := (hR x).1 (hR' _ hx)
    obtain ⟨l, rfl⟩ := (hR y).1 (hR' _ hy)
    obtain ⟨a, b, ha, hb, hab, hadj⟩ := hT.twin (fun m ↦ R' (φ m))
      ⟨k, l, hx, hy, fun e ↦ hxy (congrArg φ e)⟩
    refine ⟨φ a, φ b, ha, hb, fun e ↦ hab (hφ e), fun z hz ↦ ?_⟩
    obtain ⟨m, rfl⟩ := (hR z).1 (hR' _ hz)
    have := hadj m hz
    simp only [hQ] at this
    simp only [hP] at this
    obtain ⟨h1, h2, h3, h4⟩ := this
    cases rP <;> cases rQ <;>
      simp only [ite_true, ite_false, Bool.false_eq_true] at h1 h2 h3 h4 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨u, v⟩ <;>
      first
        | exact h1 ⟨u, v⟩ | exact h1 ⟨v, u⟩ | exact h2 ⟨u, v⟩ | exact h2 ⟨v, u⟩
        | exact h3 ⟨u, v⟩ | exact h3 ⟨v, u⟩ | exact h4 ⟨u, v⟩ | exact h4 ⟨v, u⟩
  · intro p₁ p₂ p₃ p₄ h₁ h₂ h₃ h₄ hp
    obtain ⟨k₁, rfl⟩ := (hR _).1 h₁
    obtain ⟨k₂, rfl⟩ := (hR _).1 h₂
    obtain ⟨k₃, rfl⟩ := (hR _).1 h₃
    obtain ⟨k₄, rfl⟩ := (hR _).1 h₄
    obtain ⟨a, b, c, d, e, f⟩ := hp
    by_cases hc : rP = rQ
    · have := hinv hc
      exact hT.p4free k₁ k₂ k₃ k₄ (by simp only [Geo.InducedPath, this]; tauto)
    · have := hninv (by revert hc; cases rP <;> cases rQ <;> simp)
      refine hT.p4free k₃ k₁ k₄ k₂ ?_
      simp only [Geo.InducedPath, this]
      refine ⟨⟨?_, fun h ↦ d (inv_symm h)⟩, ⟨?_, e⟩, ⟨?_, fun h ↦ f (inv_symm h)⟩,
        fun h ↦ h.2 c, fun h ↦ h.2 (inv_symm b), fun h ↦ h.2 a⟩
      · rintro rfl; exact e c
      · rintro rfl; exact f (inv_symm a)
      · rintro rfl; exact e a
  · rintro rfl rfl hin hcP hcQ x y hx hy hxy
    simp only [Bool.false_eq_true, ite_false, Bool.xor_false] at hP hQ hsg
    obtain ⟨k, rfl⟩ := (hR x).1 hx
    obtain ⟨l, rfl⟩ := (hR y).1 hy
    have hkl : k < l := (hP _ _).2 hxy
    -- consecutive points of the restriction are consecutive in the whole
    have cP : ∀ a b : Fin n, a.1 + 1 = b.1 → (φ a).1 + 1 = (φ b).1 := by
      intro a b hab
      have h1 := (hP a b).1 (by rw [Fin.lt_def]; omega)
      by_contra hne
      have hlt : (φ a).1 + 1 < N := by have := (φ b).2; rw [Fin.lt_def] at h1; omega
      obtain ⟨m, hm⟩ := (hR _).1 (hcP (φ a) (φ b) ⟨(φ a).1 + 1, hlt⟩ (hRφ a) (hRφ b)
        (by rw [Fin.lt_def]; simp) (by rw [Fin.lt_def] at h1 ⊢; simp only; omega))
      have h2 := (hP a m).2 (by rw [hm, Fin.lt_def]; simp)
      have h3 := (hP m b).2 (by rw [hm]; rw [Fin.lt_def] at h1 ⊢; simp only; omega)
      rw [Fin.lt_def] at h2 h3
      omega
    have cQ : ∀ a b : Fin n, (g'.ht a).1 + 1 = (g'.ht b).1 →
        (g.ht (φ a)).1 + 1 = (g.ht (φ b)).1 := by
      intro a b hab
      have h1 := (hQ a b).1 (by rw [Fin.lt_def]; omega)
      by_contra hne
      have hlt : (g.ht (φ a)).1 + 1 < N := by
        have := (g.ht (φ b)).2; rw [Fin.lt_def] at h1; omega
      obtain ⟨m, hm⟩ := (hR _).1 (hcQ (φ a) (φ b) (g.ht.symm ⟨(g.ht (φ a)).1 + 1, hlt⟩)
        (hRφ a) (hRφ b) (by rw [Equiv.apply_symm_apply, Fin.lt_def]; simp)
        (by rw [Equiv.apply_symm_apply]; rw [Fin.lt_def] at h1 ⊢; simp only; omega))
      have h2 := (hQ a m).2 (by rw [hm, Equiv.apply_symm_apply, Fin.lt_def]; simp)
      have h3 := (hQ m b).2 (by
        rw [hm, Equiv.apply_symm_apply]; rw [Fin.lt_def] at h1 ⊢; simp only; omega)
      rw [Fin.lt_def] at h2 h3
      omega
    have hA := (hT.agree (two_le_of_ne hkl.ne) (by
      rintro a b ⟨hab, h | h⟩
      · exact hin (φ a) (φ b) ⟨cP _ _ hab, Or.inl ⟨cQ _ _ h.1, by rw [← hsg, ← hsg]; exact h.2⟩⟩
      · exact hin (φ a) (φ b)
          ⟨cP _ _ hab, Or.inr ⟨cQ _ _ h.1, by rw [← hsg, ← hsg]; exact h.2⟩⟩)).1
    exact (hQ k l).1 (by rw [hA, hA]; exact hkl)
  · rintro hc ⟨x, y, hx, hy, hxy⟩ hconn
    obtain ⟨k, rfl⟩ := (hR x).1 hx
    obtain ⟨l, rfl⟩ := (hR y).1 hy
    have hI := hinv hc
    obtain ⟨u, hu, hall⟩ := hT.universal (two_le_of_ne fun e ↦ hxy (congrArg φ e)) (by
      intro c hcol a b _ _
      have := hconn (Function.extend φ c fun _ ↦ false) (by
        intro s t hs ht hst
        obtain ⟨s, rfl⟩ := (hR s).1 hs
        obtain ⟨t, rfl⟩ := (hR t).1 ht
        rw [hφ.extend_apply, hφ.extend_apply]
        exact hcol s t trivial trivial ((hI s t).2 hst)) (φ a) (φ b) (hRφ a) (hRφ b)
      rwa [hφ.extend_apply, hφ.extend_apply] at this)
    refine ⟨φ u, hRφ u, ?_, fun z hz hzu ↦ ?_⟩
    · rw [hsg, hc] at hu; simpa using hu
    · obtain ⟨m, rfl⟩ := (hR z).1 hz
      exact (hI _ _).1 (hall m fun e ↦ hzu (congrArg φ e))
  · rintro hc ⟨x, y, hx, hy, hxy⟩ hconn
    obtain ⟨k, rfl⟩ := (hR x).1 hx
    obtain ⟨l, rfl⟩ := (hR y).1 hy
    have hI := hninv hc
    obtain ⟨u, hu, hall⟩ := hT.universal (two_le_of_ne fun e ↦ hxy (congrArg φ e)) (by
      intro c hcol a b _ _
      have := hconn (Function.extend φ c fun _ ↦ false) (by
        intro s t hs ht hst
        obtain ⟨s, rfl⟩ := (hR s).1 hs
        obtain ⟨t, rfl⟩ := (hR t).1 ht
        rw [hφ.extend_apply, hφ.extend_apply]
        exact hcol s t trivial trivial
          ((hI s t).2 ⟨fun e ↦ hst.1 (congrArg φ e), hst.2⟩)) (φ a) (φ b) (hRφ a) (hRφ b)
      rwa [hφ.extend_apply, hφ.extend_apply] at this)
    refine ⟨φ u, hRφ u, ?_, fun z hz hzu ↦ ?_⟩
    · rw [hsg, hc] at hu
      revert hu
      cases rQ <;> simp
    · obtain ⟨m, rfl⟩ := (hR z).1 hz
      exact ((hI _ _).1 (hall m fun e ↦ hzu (congrArg φ e))).2

/-! ## The compressions of a minimum counterexample -/

variable {g : Geo N}

theorem Bad.setFacts_of (hV : ToMarkedPairValidStatement) (hT : TreeStatement) (h : Bad g)
    {R : Fin N → Prop} {rP rQ : Bool} (w : Fin N) (hw : ¬ R w)
    (hlift : ∀ (n : ℕ) (g' : Geo n), g.IsRestriction R rP rQ g' → g'.toMarkedPair.Success →
      g.toMarkedPair.Success) : SetFacts g R rP rQ := by
  obtain ⟨n, hn, g', hg'⟩ := exists_restriction g R rP rQ
  have hlt := hn w hw
  exact setFacts hg' (hT n g' hg'.1 (h.below _ g'.toMarkedPair (by simp; omega) (hV n g')
    fun s ↦ h.nosucc (hlift n g' hg' s)))

theorem Bad.quad (hV : ToMarkedPairValidStatement) (hT : TreeStatement)
    (hC : CompressQuadStatement) (h : Bad g) (w : Fin N) (right up : Bool) :
    SetFacts g (g.Quad w right up) right up := by
  refine h.setFacts_of hV hT w ?_ fun n g' ↦ hC N n g g' w right up
  cases right <;> simp [Geo.Quad]

theorem Bad.rect (hV : ToMarkedPairValidStatement) (hT : TreeStatement)
    (hC : CompressRectStatement) (h : Bad g) (v w : Fin N) (hvw : v ≠ w) :
    SetFacts g (g.Rect v w) (decide (w < v)) (decide (g.ht w < g.ht v)) := by
  refine h.setFacts_of hV hT w ?_ fun n g' ↦ hC N n g g' v w hvw
  simp [Geo.Rect]

end Minimal
end RemovableCircuits
end GraphPuzzles
