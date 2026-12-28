module

public import GraphPuzzles.FrankPermutation.JPairPath

@[expose] public section

/-!
# Directions at the block with prescribed boundary values

`block_solve`: the part "Paths through the block" of the proof of Lemma 13.6. For each symbol `X`
the edges at the block with the two other symbols have a direction with divergence zero in the
block that has the prescribed value `val b` on both boundary edges of the rim `b`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {k m : ℕ}

theorem sign_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a * b = 1 ∨ a * b = -1) ∧ a * b * b = a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem bool_cases : ∀ b b₀ : Bool, b = b₀ ∨ b = !b₀ := by decide

theorem div_scale (π : Equiv.Perm (Fin (k + m))) (w w' : PEdge (k + m) → ℤ) (ε : ℤ)
    (x : Bool × Fin (k + m)) (h1 : w' (.inl x) = ε * w (.inl x)) (h2 : w' (inE x) = ε * w (inE x))
    (h3 : w' (spE π x) = ε * w (spE π x)) (h : divergence (permGraph π) w x = 0) :
    divergence (permGraph π) w' x = 0 := by
  rw [div_perm] at h ⊢
  rw [h1, h2, h3]
  calc ε * w (.inl x) - ε * w (inE x) + sg x.1 * (ε * w (spE π x)) =
      ε * (w (.inl x) - w (inE x) + sg x.1 * w (spE π x)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem inE_end (π : Equiv.Perm (Fin (k + m))) (x : Bool × Fin (k + m)) :
    (permGraph π).endAt (inE x) 1 = x :=
  Prod.ext rfl ((finRotate _).apply_symm_apply x.2)

theorem spE_end (π : Equiv.Perm (Fin (k + m))) (x : Bool × Fin (k + m)) :
    (permGraph π).endAt (spE π x) 0 = x ∨ (permGraph π).endAt (spE π x) 1 = x := by
  obtain ⟨b, i⟩ := x
  cases b
  · exact Or.inl rfl
  · exact Or.inr (Prod.ext rfl (π.apply_symm_apply i))

/-- The case of two boundary edges on one rim: their values agree. -/
theorem solve_one (π : Equiv.Perm (Fin (k + m)))
    (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val) (hk : k % 2 = 1) (hm : m % 2 = 0) (hm0 : 0 < m)
    (sc τ : Bool → Fin 3) (σ X : Fin 3) (b₀ : Bool) (hb₀ : sc b₀ = X)
    (val : Bool → ℤ) (hval : ∀ b, Sg X (sc b) (val b))
    (d f l : Fin (k + m)) (hd : d.val + 1 = k) (hf : f.val = k) (hl : l.val + 1 = k + m)
    (w : PEdge (k + m) → ℤ)
    (hdiv : ∀ x : Bool × Fin (k + m), k ≤ x.2.val → divergence (permGraph π) w x = 0)
    (hsg : ∀ e, touch e → Sg X (symB sc τ σ e) (w e))
    (hsupp : ∀ e, w e ≠ 0 → touch e ∧ symB sc τ σ e ≠ X) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ b, ε * w (.inl (b, d)) = val b ∧ ε * w (.inl (b, l)) = val b := by
  classical
  have hsum := sum_div π (by omega) hm0 d f l hd hf hl w
    (Finset.univ.filter fun v : Bool × Fin (k + m) ↦ k ≤ v.2.val)
    (fun v hv ↦ (Finset.mem_filter.mp hv).2) (by
      intro e he h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases e with ⟨b, i⟩ | i
      · change k ≤ i.val ↔ k ≤ (finRotate _ i).val
        have n1 : i.val ≠ d.val := fun h ↦ h1 b (by rw [Fin.ext h])
        have n2 : i.val ≠ l.val := fun h ↦ h2 b (by rw [Fin.ext h])
        have t : k ≤ i.val + 1 := (hsupp _ he).1
        rw [rot_val]
        split_ifs <;> omega
      · exact (hπ i).symm)
  rw [Finset.sum_eq_zero fun v hv ↦ hdiv v (Finset.mem_filter.mp hv).2] at hsum
  have hkl : k ≤ l.val := by omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, hkl, le_refl, ↓reduceIte,
    Fintype.sum_bool] at hsum
  have vd : ∀ b, Sg X (sc b) (w (.inl (b, d))) := fun b ↦ by
    have := hsg (.inl (b, d)) hd.ge
    rwa [symB_before sc τ σ b d hd] at this
  have vl : ∀ b, Sg X (sc b) (w (.inl (b, l))) := fun b ↦ by
    have := hsg (.inl (b, l)) (show k ≤ l.val + 1 by omega)
    rwa [symB_last sc τ σ hm hm0 b l hl] at this
  have zd := (vd b₀).1 hb₀
  have zl := (vl b₀).1 hb₀
  have zv := (hval b₀).1 hb₀
  have heq : w (.inl (!b₀, l)) = w (.inl (!b₀, d)) := by
    cases b₀ <;> simp only [zd, zl, Bool.not_true, Bool.not_false] at * <;> omega
  by_cases h : sc (!b₀) = X
  · refine ⟨1, Or.inl rfl, fun b ↦ ?_⟩
    have hb : sc b = X := by
      rcases bool_cases b b₀ with rfl | rfl
      · exact hb₀
      · exact h
    rw [(vd b).1 hb, (vl b).1 hb, (hval b).1 hb]
    simp
  · obtain ⟨h1, h2⟩ := sign_mul ((hval (!b₀)).2 h) ((vd (!b₀)).2 h)
    refine ⟨_, h1, fun b ↦ ?_⟩
    by_cases hb : b = b₀
    · rw [hb, zd, zl, zv]
      simp
    · have hb' : b = !b₀ := (bool_cases b b₀).resolve_left hb
      rw [hb', heq]
      exact ⟨h2, h2⟩

/-- The case of two paths: reverse the directions on one of them, if necessary. -/
theorem solve_two (π : Equiv.Perm (Fin (k + m)))
    (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val) (hk : k % 2 = 1) (hm : m % 2 = 0) (hm0 : 0 < m)
    (hcol : ¬ IsColourable (permGraph π)) (sc τ : Bool → Fin 3) (σ ρ X : Fin 3)
    (hτ : ∀ b, τ b = X) (hsc : ∀ b, sc b = ρ) (h1 : σ ≠ ρ) (h2 : σ ≠ X) (h3 : ρ ≠ X)
    (val : Bool → ℤ) (hval : ∀ b, val b = 1 ∨ val b = -1)
    (d f l : Fin (k + m)) (hd : d.val + 1 = k) (hf : f.val = k) (hl : l.val + 1 = k + m)
    (w : PEdge (k + m) → ℤ)
    (hdiv : ∀ x : Bool × Fin (k + m), k ≤ x.2.val → divergence (permGraph π) w x = 0)
    (hsg : ∀ e, touch e → Sg X (symB sc τ σ e) (w e))
    (hsupp : ∀ e, w e ≠ 0 → touch e ∧ symB sc τ σ e ≠ X) :
    ∃ w' : PEdge (k + m) → ℤ,
      (∀ x : Bool × Fin (k + m), k ≤ x.2.val → divergence (permGraph π) w' x = 0) ∧
      (∀ b, w' (.inl (b, d)) = val b ∧ w' (.inl (b, l)) = val b) ∧
      ∀ e, touch e → Sg X (symB sc τ σ e) (w' e) := by
  classical
  obtain ⟨W, hW, hAf, hAl, hBf, hBl, hcl⟩ := exists_path π hπ hk hm hm0 hcol sc τ σ ρ X hτ hsc
    h1 h2 h3 d f l hd hf hl w hdiv hsg hsupp
  have vd : ∀ b, w (.inl (b, d)) = 1 ∨ w (.inl (b, d)) = -1 := fun b ↦
    (hsg (.inl (b, d)) hd.ge).2 (by rw [symB_before sc τ σ b d hd, hsc]; exact h3)
  -- the values on the two boundary edges of a rim agree
  have s1 := sum_div π (by omega) hm0 d f l hd hf hl w W hW hcl
  rw [Finset.sum_eq_zero fun v hv ↦ hdiv v (hW v hv), Fintype.sum_bool] at s1
  simp only [hAf, hAl, hBf, hBl, ↓reduceIte] at s1
  have s2 := sum_div π (by omega) hm0 d f l hd hf hl w
    ((Finset.univ.filter fun v : Bool × Fin (k + m) ↦ k ≤ v.2.val) \ W)
    (fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2) (by
      intro e he n1 n2
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        hcl e he n1 n2]
      refine and_congr_left fun _ ↦ ?_
      rcases e with ⟨b, i⟩ | i
      · change k ≤ i.val ↔ k ≤ (finRotate _ i).val
        have n1 : i.val ≠ d.val := fun h ↦ n1 b (by rw [Fin.ext h])
        have n2 : i.val ≠ l.val := fun h ↦ n2 b (by rw [Fin.ext h])
        have t : k ≤ i.val + 1 := (hsupp _ he).1
        rw [rot_val]
        split_ifs <;> omega
      · exact (hπ i).symm)
  rw [Finset.sum_eq_zero fun v hv ↦
    hdiv v (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2] at s2
  have hkl : k ≤ l.val := by omega
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hf, hkl, le_refl,
    hAf, hAl, hBf, hBl, ↓reduceIte, Fintype.sum_bool, not_true_eq_false, not_false_eq_true] at s2
  have qA : w (.inl (false, l)) = w (.inl (false, d)) := by omega
  have qB : w (.inl (true, l)) = w (.inl (true, d)) := by omega
  -- the edges that meet `W`
  let T : PEdge (k + m) → Prop := fun e ↦
    (permGraph π).endAt e 0 ∈ W ∨ (permGraph π).endAt e 1 ∈ W
  have hout : ∀ (v : Bool × Fin (k + m)) (e : PEdge (k + m)), k ≤ v.2.val → v ∉ W →
      ((permGraph π).endAt e 0 = v ∨ (permGraph π).endAt e 1 = v) → T e → w e = 0 := by
    intro v e hv hvW hev hT
    by_contra h0
    by_cases n1 : ∃ b, e = .inl (b, d)
    · obtain ⟨b, rfl⟩ := n1
      have e0 : (b, d) ∉ W := fun h ↦ by have := hW _ h; dsimp only at this; omega
      rcases hev with h | h
      · have := congrArg (fun x : Bool × Fin (k + m) ↦ x.2.val) h
        change d.val = v.2.val at this
        omega
      · rcases hT with h' | h'
        · exact e0 h'
        · exact hvW (h ▸ h')
    by_cases n2 : ∃ b, e = .inl (b, l)
    · obtain ⟨b, rfl⟩ := n2
      have e0 : (finRotate (k + m) l).val = 0 := by simp only [rot_val, hl, ↓reduceIte]
      have e1 : (b, finRotate _ l) ∉ W := fun h ↦ by
        have := hW _ h
        dsimp only at this
        omega
      rcases hev with h | h
      · rcases hT with h' | h'
        · exact hvW (h ▸ h')
        · exact e1 h'
      · have := congrArg (fun x : Bool × Fin (k + m) ↦ x.2.val) h
        change (finRotate _ l).val = v.2.val at this
        omega
    have h5 := hcl e h0 (fun b h ↦ n1 ⟨b, h⟩) fun b h ↦ n2 ⟨b, h⟩
    rcases hev with h | h <;> rw [h] at h5 <;> simp only [T, h, h5] at hT <;> tauto
  obtain ⟨sA, eA⟩ := sign_mul (hval false) (vd false)
  obtain ⟨sB, eB⟩ := sign_mul (hval true) (vd true)
  set εA := val false * w (.inl (false, d))
  set εB := val true * w (.inl (true, d))
  have hin : ∀ e, T e → (if T e then εA else εB) * w e = εA * w e := fun e h ↦ by
    simp only [h, ↓reduceIte]
  have hno : ∀ e, ¬ T e → (if T e then εA else εB) * w e = εB * w e := fun e h ↦ by
    simp only [h, ↓reduceIte]
  refine ⟨fun e ↦ (if T e then εA else εB) * w e, fun x hx ↦ ?_, fun b ↦ ?_, fun e he ↦ ?_⟩
  · by_cases hxW : x ∈ W
    · refine div_scale π w _ εA x (hin _ (Or.inl hxW)) (hin _ (Or.inr ?_)) (hin _ ?_) (hdiv x hx)
      · rw [inE_end]
        exact hxW
      · rcases spE_end π x with h | h
        · exact Or.inl (h.symm ▸ hxW)
        · exact Or.inr (h.symm ▸ hxW)
    · have hB : ∀ e, ((permGraph π).endAt e 0 = x ∨ (permGraph π).endAt e 1 = x) →
          (if T e then εA else εB) * w e = εB * w e := by
        intro e he
        by_cases hT : T e
        · rw [hout x e hx hxW he hT, mul_zero, mul_zero]
        · exact hno e hT
      exact div_scale π w _ εB x (hB _ (Or.inl rfl)) (hB _ (Or.inr (inE_end π x)))
        (hB _ (spE_end π x)) (hdiv x hx)
  · have r1 : finRotate _ d = f := Fin.ext (by rw [rot_val]; split_ifs <;> omega)
    have e0 : (finRotate (k + m) l).val = 0 := by simp only [rot_val, hl, ↓reduceIte]
    cases b
    · have t1 : T (.inl (false, d)) := Or.inr (show (false, finRotate _ d) ∈ W by rwa [r1])
      have t2 : T (.inl (false, l)) := Or.inl hAl
      dsimp only
      rw [hin _ t1, hin _ t2, qA]
      exact ⟨eA, eA⟩
    · have t1 : ¬ T (.inl (true, d)) := by
        rintro (h | h)
        · have := hW _ h
          change k ≤ d.val at this
          omega
        · change (true, finRotate _ d) ∈ W at h
          rw [r1] at h
          exact hBf h
      have t2 : ¬ T (.inl (true, l)) := by
        rintro (h | h)
        · exact hBl h
        · have := hW _ h
          change k ≤ (finRotate _ l).val at this
          omega
      dsimp only
      rw [hno _ t1, hno _ t2, qB]
      exact ⟨eB, eB⟩
  · refine (hsg e he).scale ?_
    split_ifs
    · exact sA
    · exact sB

theorem third : ∀ σ X p q t t' : Fin 3, σ ≠ X → p ≠ X → q ≠ X → p ≠ σ → q ≠ σ → t ≠ p →
    t ≠ σ → t' ≠ q → t' ≠ σ → q = p ∧ t = X ∧ t' = X := by decide

/-- **Directions at the block with prescribed boundary values.** -/
theorem block_solve (hD : DirectionStatement.{0, 0}) (π : Equiv.Perm (Fin (k + m)))
    (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val) (hk : k % 2 = 1) (hm : m % 2 = 0) (hm0 : 0 < m)
    (hcol : ¬ IsColourable (permGraph π)) (sc τ : Bool → Fin 3) (σ : Fin 3)
    (h1 : ∀ b, τ b ≠ sc b) (h2 : ∀ b, τ b ≠ σ) (h3 : ∀ b, sc b ≠ σ) (X : Fin 3)
    (val : Bool → ℤ) (hval : ∀ b, Sg X (sc b) (val b))
    (d l : Fin (k + m)) (hd : d.val + 1 = k) (hl : l.val + 1 = k + m) :
    ∃ w : PEdge (k + m) → ℤ,
      (∀ x : Bool × Fin (k + m), k ≤ x.2.val → divergence (permGraph π) w x = 0) ∧
      (∀ b, w (.inl (b, d)) = val b ∧ w (.inl (b, l)) = val b) ∧
      ∀ e, touch e → Sg X (symB sc τ σ e) (w e) := by
  by_cases hX : σ = X
  · subst hX
    refine ⟨fun e ↦ match e with | .inl (b, _) => val b | .inr _ => 0, fun x _ ↦ ?_,
      fun b ↦ ⟨rfl, rfl⟩, ?_⟩
    · rw [div_perm]
      change val x.1 - val x.1 + sg x.1 * 0 = 0
      ring
    · rintro (⟨b, i⟩ | i) -
      · have hs : symB sc τ σ (.inl (b, i) : PEdge (k + m)) ≠ σ := by
          simp only [symB]
          split_ifs
          · exact h3 b
          · exact h2 b
          · exact h3 b
        exact ⟨fun h ↦ absurd h hs, fun _ ↦ (hval b).2 (h3 b)⟩
      · exact ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
  obtain ⟨w, hdiv, hsg, hsupp⟩ := exists_dir hD π hπ (by omega) sc τ σ h1 h2 h3 X
  let f : Fin (k + m) := ⟨k, by omega⟩
  by_cases hb : ∃ b, sc b = X
  · obtain ⟨b₀, hb₀⟩ := hb
    obtain ⟨ε, hε, hv⟩ := solve_one π hπ hk hm hm0 sc τ σ X b₀ hb₀ val hval d f l hd rfl hl w
      hdiv hsg hsupp
    exact ⟨fun e ↦ ε * w e, fun x hx ↦ div_scale π w _ ε x rfl rfl rfl (hdiv x hx), hv,
      fun e he ↦ (hsg e he).scale hε⟩
  · have hb' : ∀ b, sc b ≠ X := fun b h ↦ hb ⟨b, h⟩
    obtain ⟨p1, p2, p3⟩ := third σ X (sc false) (sc true) (τ false) (τ true) hX (hb' _) (hb' _)
      (h3 _) (h3 _) (h1 _) (h2 _) (h1 _) (h2 _)
    exact solve_two π hπ hk hm hm0 hcol sc τ σ (sc false) X (by simp [p2, p3]) (by simp [p1])
      (h3 _).symm hX (hb' _) val (fun b ↦ (hval b).2 (hb' b)) d f l hd rfl hl w hdiv hsg hsupp

end JPair
end FrankPermutation
end GraphPuzzles
