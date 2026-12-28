module

public import GraphPuzzles.FrankNonStrong.RepairFirst

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The second repair: the assignment `g'`

`g'` is obtained from `g` by reversing the chords `pp^*` and `qq^*` and by giving the arc from `p`
to `q` weight one. Its divergences are (2) of the paper. In `g'` the rim is a directed circuit, the
spokes at `a₁` and `a₃` enter `w` and the spoke at `a₂` leaves `w`, so `g'` gives a strong
orientation, and all edges outside the rim except the spoke at `a₂` are deletable in it.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The assignment `g'`: `s` is the spoke at `a₁`, `e₁` and `e₂` are the chords at `p` and `q`, and
`e₃` is the edge `pq`. -/
def gp (F U : E → ℤ) (s e₁ e₂ e₃ : E) : E → ℤ := fun e ↦
  if e = e₃ then F e else flipAt (flipAt (flipAt (gOf F U) s) e₁) e₂ e

namespace Setup

variable {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E} {F U : E → ℤ}
  {σ : V → Bool} {i₁ i₂ : ℕ} {a₃ p' q' : V}

theorem ou_pq (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') : ou (r 1) ≠ ou (r 2) := by
  intro h
  have h1 := S.frame.mate_joins S.mateP
  rw [h] at h1
  rcases joins_ends h1 (S.frame.ouAt _ (S.frame.ne 2)) with h2 | h2
  · exact S.low_ne.2.2 h2.symm
  · exact S.p_ne.2.2.2.1 h2.symm

theorem ou_s (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {x : V} (hx : x ≠ w)
    (ha : ¬ IsAnchor G w x) : ou x ≠ ou (r i₁) := by
  intro h
  exact ha ((S.frame.anchor_iff hx).mpr
    (h ▸ (S.frame.anchor_iff (S.frame.ne i₁)).mp S.signs.anchor₁))

/-- Values of `g'` at the outer edges. -/
theorem gp_ou (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {x : V} (hx : x ≠ w) :
    valueAt G (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1)) (ou x) x =
      if ou x = ou (r i₁) ∨ ou x = ou (r 1) ∨ ou x = ou (r 2) then signOf σ x
      else -signOf σ x := by
  have h1 : valueAt G (gOf F U) (ou x) x = -signOf σ x := by
    rw [(value_comb F U _ _).2, S.Uou x hx, value_mul, S.F0 _ (S.frame.ouNot x hx)]
    ring
  have h2 := S.ou_pq
  have h3 := S.ou_s (S.frame.ne 1) S.na1
  have h4 := S.ou_s (S.frame.ne 2) S.na2
  have h5 : valueAt G (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1)) (ou x) x =
      valueAt G (flipAt (flipAt (flipAt (gOf F U) (ou (r i₁))) (ou (r 1))) (ou (r 2))) (ou x) x :=
    value_congr (by simp only [gp, S.ou_ne_ed hx 1, ↓reduceIte]) x
  rw [h5]
  by_cases a : ou x = ou (r 2)
  · have ha : (ou x = ou (r i₁) ∨ ou x = ou (r 1) ∨ ou x = ou (r 2)) := .inr (.inr a)
    simp only [ha, ↓reduceIte]
    rw [a] at h1 ⊢
    rw [value_flip_self, value_flip_ne _ h2.symm, value_flip_ne _ h4, h1, neg_neg]
  · rw [value_flip_ne _ a]
    by_cases b : ou x = ou (r 1)
    · have hb : (ou x = ou (r i₁) ∨ ou x = ou (r 1) ∨ ou x = ou (r 2)) := .inr (.inl b)
      simp only [hb, ↓reduceIte]
      rw [b] at h1 ⊢
      rw [value_flip_self, value_flip_ne _ h3, h1, neg_neg]
    · rw [value_flip_ne _ b]
      by_cases c : ou x = ou (r i₁)
      · have hc : (ou x = ou (r i₁) ∨ ou x = ou (r 1) ∨ ou x = ou (r 2)) := .inl c
        simp only [hc, ↓reduceIte]
        rw [c] at h1 ⊢
        rw [value_flip_self, h1, neg_neg]
      · rw [value_flip_ne _ c, h1]
        simp only [a, b, c, or_self, ↓reduceIte]

/-- Values of `g` and of the partly changed assignments on the rim. -/
theorem flips_ed (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (i : ℕ) (x : V) :
    valueAt G (flipAt (flipAt (flipAt (gOf F U) (ou (r i₁))) (ou (r 1))) (ou (r 2))) (ed i) x =
      2 * valueAt G F (ed i) x - valueAt G U (ed i) x := by
  rw [value_flip_ne _ (S.ou_ne_ed (S.frame.ne 2) i).symm,
    value_flip_ne _ (S.ou_ne_ed (S.frame.ne 1) i).symm,
    value_flip_ne _ (S.ou_ne_ed (S.frame.ne i₁) i).symm, (value_comb F U _ _).2]

/-- Values of `g'` on the rim: one on `pq` and on the edges of `T_m` with a negative first end, two
or three on the others. -/
theorem gp_ed (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {i : ℕ} (hi : i < n) :
    valueAt G (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1)) (ed i) (r i) =
      if i = 1 then 1 else if Even i then 2 else if σ (r i) = true then 3 else 1 := by
  have h3 := S.frame.three
  by_cases h1 : i = 1
  · subst h1
    simp only [↓reduceIte]
    rw [← S.along 1]
    exact value_congr (by simp only [gp, ↓reduceIte]) _
  · have h2 : ed i ≠ ed 1 := fun h ↦ h1 (S.frame.ed_inj hi (by omega) h)
    have h4 := S.flips_ed i (r i)
    rw [S.along] at h4
    rw [value_congr (h' := flipAt (flipAt (flipAt (gOf F U) (ou (r i₁))) (ou (r 1))) (ou (r 2)))
      (by simp only [gp, h2, ↓reduceIte]), h4]
    simp only [h1, ↓reduceIte]
    by_cases he : Even i
    · rw [value_mul, S.Ueven i hi he]
      simp only [he, ↓reduceIte]; norm_num
    · rw [S.Uodd i hi (Nat.not_even_iff_odd.mp he)]
      simp only [he, ↓reduceIte]
      cases hs : σ (r i) with
      | true => rw [signOf_true hs]; norm_num
      | false => rw [signOf_false hs]; norm_num

theorem gp_ed_pos (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (i : ℕ) :
    0 < valueAt G (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1)) (ed i) (r i) := by
  have F' := S.frame
  have h3 := F'.three
  have h1 := S.gp_ed (Nat.mod_lt i (by omega : 0 < n))
  have h2 : r (i % n) = r i := (F'.inj _ _).mpr (Nat.mod_mod _ _)
  have h4 : ed (i % n) = ed i := by
    refine joins_unique F'.simple (F'.edJoin _) ?_
    have h := F'.edJoin i
    rwa [← h2, ← (F'.inj (i % n + 1) (i + 1)).mpr (Nat.mod_add_mod _ _ _)] at h
  rw [h2, h4] at h1
  rw [h1]
  split_ifs <;> norm_num

theorem gp_ne (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (e : E) :
    gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1) e ≠ 0 := by
  unfold gp
  split_ifs with h
  · intro h1
    have h2 := S.along 1
    rw [value_mul, ← h, h1] at h2
    norm_num at h2
  · have := S.g0 e
    unfold flipAt at this ⊢
    split_ifs at this ⊢ <;> omega

/-- **The divergences (2)** (`nh:div2`). -/
theorem gp_div (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (x : V) :
    divergence G (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1)) x =
      (if x = r 0 then -1 else 0) + (if x = w then -1 else 0) + (if x = p' then -2 else 0) +
        (if x = q' then 2 else 0) + if x = r i₁ then 2 else 0 := by
  have F' := S.frame
  have hs := F'.simple
  have h3 := F'.three
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := S.p_ne
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := S.q_ne
  obtain ⟨a1, a2, a3⟩ := S.a_ne
  obtain ⟨l1, l2, l3⟩ := S.low_ne
  have w0 := F'.ne 0
  have w1 := F'.ne 1
  have w2 := F'.ne 2
  have wa := F'.ne i₁
  have hv1 : valueAt G (flipAt (gOf F U) (ou (r i₁))) (ou (r 1)) (r 1) = -1 := by
    rw [value_flip_ne _ (S.ou_s w1 S.na1), (value_comb F U _ _).2, S.Uou _ w1, value_mul,
      S.F0 _ (F'.ouNot _ w1), signOf_true S.signs.one]
    ring
  have hv2 : valueAt G (flipAt (flipAt (gOf F U) (ou (r i₁))) (ou (r 1))) (ou (r 2)) (r 2) = 1 := by
    rw [value_flip_ne _ S.ou_pq.symm, value_flip_ne _ (S.ou_s w2 S.na2), (value_comb F U _ _).2,
      S.Uou _ w2, value_mul, S.F0 _ (F'.ouNot _ w2), signOf_false S.neg_two]
    ring
  have hv3 : valueAt G (flipAt (flipAt (flipAt (gOf F U) (ou (r i₁))) (ou (r 1))) (ou (r 2)))
      (ed 1) (r 1) = 3 := by
    rw [S.flips_ed, S.along, S.Uodd 1 (by omega) odd_one, signOf_true S.signs.one]
    norm_num
  have hv4 : valueAt G (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1)) (ed 1) (r 1) = 1 := by
    rw [S.gp_ed (by omega)]; simp
  rw [div_change hs (h := flipAt (flipAt (flipAt (gOf F U) (ou (r i₁))) (ou (r 1))) (ou (r 2)))
      (e₀ := ed 1) (fun e he ↦ by simp only [gp, he, ↓reduceIte]),
    div_flip hs, div_flip hs, S.divg, value_ite hs _ (F'.edJoin 1) x,
    value_ite hs _ (F'.edJoin 1) x, value_ite hs _ (F'.mate_joins S.mateP) x,
    value_ite hs _ (F'.mate_joins S.mateQ) x, hv1, hv2, hv3, hv4]
  by_cases h0 : x = r 0
  · subst h0; simp [a1.symm, w0, p2.symm, q2.symm, l1, l2]
  by_cases h1 : x = r 1
  · subst h1; simp [a2.symm, w1, p3.symm, q3.symm, l1.symm, l3]
  by_cases h2 : x = r 2
  · subst h2; simp [a3.symm, w2, p4.symm, q4.symm, l2.symm, l3.symm]
  by_cases h4 : x = w
  · subst h4; simp [w0.symm, w1.symm, w2.symm, wa.symm, p1.symm, q1.symm]
  by_cases h5 : x = p'
  · subst h5; simp [h0, h1, h2, h4, p5, q7.symm]
  by_cases h6 : x = q'
  · subst h6; simp [h0, h1, h2, h4, h5, q5]
  by_cases h7 : x = r i₁
  · subst h7; simp [h0, h1, h2, h4, h5, h6]
  · simp [h0, h1, h2, h4, h5, h6, h7]

theorem gp_sum (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (X : Finset V) :
    ∑ x ∈ X, divergence G (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1)) x =
      (if r 0 ∈ X then -1 else 0) + (if w ∈ X then -1 else 0) + (if p' ∈ X then -2 else 0) +
        (if q' ∈ X then 2 else 0) + if r i₁ ∈ X then 2 else 0 :=
  sum_five X _ S.gp_div

/-- In `g'` the rim is directed, and with one spoke entering `w` and one leaving `w` all vertices
are reached. -/
theorem gp_reach (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') (X : Set E)
    (hC : ∀ i, ed i ∉ X) (h2 : ou (r i₂) ∉ X) (h13 : ou (r i₁) ∉ X ∨ ou a₃ ∉ X) (a b : V) :
    Reaches G (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) X a b := by
  have F' := S.frame
  have hs := F'.simple
  have h3 := F'.three
  set g' := gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1) with hg'
  have harc : ∀ e x y, G.Joins e x y → e ∉ X → 0 < valueAt G g' e x →
      Reaches G (orientationOf g') X x y := by
    intro e x y hj he hv
    refine Relation.ReflTransGen.single ⟨e, he, (tail_iff hs (S.gp_ne e) x).mpr hv, ?_⟩
    rw [head_iff hs (S.gp_ne e), value_other hs _ hj]
    exact neg_neg_of_pos hv
  have hrim : ∀ i d, Reaches G (orientationOf g') X (r i) (r (i + d)) := by
    intro i d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih => exact ih.trans (harc _ _ _ (F'.edJoin (i + d)) (hC _) (S.gp_ed_pos _))
  have hrim' : ∀ i j, j < n → i < n → Reaches G (orientationOf g') X (r i) (r j) := by
    intro i j hj hi
    have := hrim i (j + n - i)
    rwa [show i + (j + n - i) = j + n by omega, F'.per] at this
  have hout : Reaches G (orientationOf g') X w (r i₂) := by
    refine harc _ _ _ (F'.spoke S.signs.anchor₂ (F'.ne i₂)) h2 ?_
    have h4 := S.gp_ou (F'.ne i₂)
    have h5 : ¬ (ou (r i₂) = ou (r i₁) ∨ ou (r i₂) = ou (r 1) ∨ ou (r i₂) = ou (r 2)) := by
      have ha := (F'.anchor_iff (F'.ne i₂)).mp S.signs.anchor₂
      rintro (h | h | h)
      · exact S.ou_spoke_ne S.signs.anchor₂ S.signs.anchor₁ S.anchors_ne.1.symm h
      · exact S.na1 ((F'.anchor_iff (F'.ne 1)).mpr (h ▸ ha))
      · exact S.na2 ((F'.anchor_iff (F'.ne 2)).mpr (h ▸ ha))
    simp only [h5, ↓reduceIte, signOf_true S.signs.pos₂] at h4
    rw [value_other hs _ (G.joins_comm.mp (F'.spoke S.signs.anchor₂ (F'.ne i₂))), h4]
    norm_num
  have ha3w := F'.anchor_ne S.signs.anchor₃
  have hin : ∃ i < n, Reaches G (orientationOf g') X (r i) w := by
    rcases h13 with h | h
    · refine ⟨i₁, S.signs.lt₁, harc _ _ _ (G.joins_comm.mp
        (F'.spoke S.signs.anchor₁ (F'.ne i₁))) h ?_⟩
      have h4 := S.gp_ou (F'.ne i₁)
      simp only [true_or, ↓reduceIte, signOf_true S.signs.pos₁] at h4
      rw [h4]; norm_num
    · obtain ⟨i, hi, hr⟩ := F'.surj a₃ ha3w
      refine ⟨i, hi, hr ▸ harc _ _ _ (G.joins_comm.mp (F'.spoke S.signs.anchor₃ ha3w)) h ?_⟩
      have h4 := S.gp_ou ha3w
      have h5 : ¬ (ou a₃ = ou (r i₁) ∨ ou a₃ = ou (r 1) ∨ ou a₃ = ou (r 2)) := by
        have ha := (F'.anchor_iff ha3w).mp S.signs.anchor₃
        rintro (h | h | h)
        · exact S.ou_spoke_ne S.signs.anchor₃ S.signs.anchor₁ S.anchors_ne.2.1.symm h
        · exact S.na1 ((F'.anchor_iff (F'.ne 1)).mpr (h ▸ ha))
        · exact S.na2 ((F'.anchor_iff (F'.ne 2)).mpr (h ▸ ha))
      simp only [h5, ↓reduceIte, signOf_false S.signs.neg₃] at h4
      rw [h4]; norm_num
  obtain ⟨i, hi, hin⟩ := hin
  have hw1 : ∀ x, Reaches G (orientationOf g') X x w := by
    intro x
    by_cases hx : x = w
    · subst hx; exact Relation.ReflTransGen.refl
    · obtain ⟨j, hj, rfl⟩ := F'.surj x hx
      exact (hrim' j i hi hj).trans hin
  have hw2 : ∀ x, Reaches G (orientationOf g') X w x := by
    intro x
    by_cases hx : x = w
    · subst hx; exact Relation.ReflTransGen.refl
    · obtain ⟨j, hj, rfl⟩ := F'.surj x hx
      exact hout.trans (hrim' i₂ j hj S.signs.lt₂)
  exact (hw1 a).trans (hw2 b)

theorem gp_strong (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') :
    IsStrong G (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) :=
  S.gp_reach ∅ (by simp) (by simp) (by simp)

/-- The edges outside the rim, except the spoke at `a₂`, are deletable in `g'`. -/
theorem gp_del (S : Setup G w C r n ed ou F U σ i₁ i₂ a₃ p' q') {e : E} (he : e ∉ C)
    (h2 : e ≠ ou (r i₂)) :
    IsDeletable G (orientationOf (gp F U (ou (r i₁)) (ou (r 1)) (ou (r 2)) (ed 1))) e := by
  refine S.gp_reach {e} (fun i h ↦ he (h ▸ S.frame.edMem i)) (fun h ↦ h2 h.symm) ?_
  by_contra hcon
  push Not at hcon
  exact S.ou_spoke_ne S.signs.anchor₁ S.signs.anchor₃ S.anchors_ne.2.1 (hcon.1.trans hcon.2.symm)

end Setup

end Repair
end FrankNonStrong
end GraphPuzzles
