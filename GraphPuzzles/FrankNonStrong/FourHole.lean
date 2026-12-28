module

public import GraphPuzzles.FrankNonStrong.FourDirect

@[expose] public section

/-!
# Cyclic 4-edge cuts: the deletion of a terminal vertex, first part of Lemma 6.5

* `Hole`: the shore `C` and the set `C' = C \ {v}` with the five terminals `q, r, s, a, b`;
* `extend_colouring`, `extend_directs`: restoring `v`;
* `card_flip_XZ`, `card_flip_YZ`: the bijections between sets of colourings of `C'`;
* `card_three`, `primes`: (`fc:eq:three`) and (`fc:eq:primes`).
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {C C' : Finset V} {v : V} {p q r s a b : E}

/-- `C'` is `C` without the vertex `v`, which carries the terminal `p`; the other terminals of `C`
are `q, r, s`, and `a, b` are the edges from `v` to `C'`. The last field is (`fc:eq:restore`). -/
structure Hole (G : LoopMultigraph V E) (C C' : Finset V) (v : V) (p q r s a b : E) : Prop where
  mem : v ∈ C
  erase : C' = C.erase v
  at_v : ∀ f, AtVertex G f v ↔ f = p ∨ f = a ∨ f = b
  ports' : ∀ e, e ∈ ports G C' ↔ e = q ∨ e = r ∨ e = s ∨ e = a ∨ e = b
  portsC : ∀ e, e ∈ ports G C ↔ e = p ∨ e = q ∨ e = r ∨ e = s
  nodup : [p, q, r, s, a, b].Nodup
  not_p : ¬ Meets G C' p
  meets : ∀ e, Meets G C e ↔ Meets G C' e ∨ e = p
  restore : ∀ d, IsShoreColouring G C' d → d a ≠ d b → d r = d s

namespace Hole

/-- The inequalities between the edges. -/
theorem ne (h : Hole G C C' v p q r s a b) :
    q ≠ r ∧ q ≠ s ∧ q ≠ a ∧ q ≠ b ∧ r ≠ s ∧ r ≠ a ∧ r ≠ b ∧ s ≠ a ∧ s ≠ b ∧ a ≠ b ∧
      p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ a ∧ p ≠ b := by
  have := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  tauto

theorem swap_rs (h : Hole G C C' v p q r s a b) : Hole G C C' v p q s r a b where
  mem := h.mem
  erase := h.erase
  at_v := h.at_v
  ports' e := by rw [h.ports']; tauto
  portsC e := by rw [h.portsC]; tauto
  nodup := by
    have := h.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    simp only [ne_comm (a := s) (b := r)]
    tauto
  not_p := h.not_p
  meets := h.meets
  restore d hd hab := (h.restore d hd hab).symm

theorem swap_ab (h : Hole G C C' v p q r s a b) : Hole G C C' v p q r s b a where
  mem := h.mem
  erase := h.erase
  at_v f := by rw [h.at_v]; tauto
  ports' e := by rw [h.ports']; tauto
  portsC := h.portsC
  nodup := by
    have := h.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    simp only [ne_comm (a := b) (b := a)]
    tauto
  not_p := h.not_p
  meets := h.meets
  restore d hd hab := h.restore d hd hab.symm

theorem sub (h : Hole G C C' v p q r s a b) : C' ⊆ C := h.erase ▸ Finset.erase_subset _ _

theorem notMem (h : Hole G C C' v p q r s a b) : v ∉ C' := by simp [h.erase]

/-- The ends of the terminals `r`, `s` in `C` and `C'` agree. -/
theorem inner_eq (h : Hole G C C' v p q r s a b) {e : E} (h1 : e ∈ ports G C)
    (h2 : e ∈ ports G C') : innerEnd G C e = innerEnd G C' e :=
  (eq_innerEnd h1 (h.sub (innerEnd_mem h2)) (innerEnd_at e)).symm

/-- The values of `a` at its two ends are opposite. -/
theorem value_v (h : Hole G C C' v p q r s a b) (U : E → ℤ) :
    valueAt G U a v = -valueAt G U a (innerEnd G C' a) := by
  have ha : a ∈ ports G C' := (h.ports' a).2 (by tauto)
  have hat : AtVertex G a v := (h.at_v a).2 (by tauto)
  have := ((at_port ha).1 hat).resolve_left fun h' ↦ h.notMem (h' ▸ innerEnd_mem ha)
  rw [this, valueAt_compl ha]

/-- Restoring `v`. -/
theorem extend_colouring (h : Hole G C C' v p q r s a b) {d : E → Fin 3}
    (hd : IsShoreColouring G C' d) {x : Fin 3} (hab : d a ≠ d b) (ha : x ≠ d a) (hb : x ≠ d b) :
    IsShoreColouring G C fun e ↦ if e = p then x else d e := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hpa, hpb⟩ := h.ne
  constructor
  · intro w hw e f hef he hf
    beta_reduce
    by_cases hwv : w = v
    · subst hwv
      have he' := (h.at_v e).1 he
      have hf' := (h.at_v f).1 hf
      rcases he' with rfl | rfl | rfl <;> rcases hf' with rfl | rfl | rfl
      · exact absurd rfl hef
      · simpa [hpa.symm] using ha
      · simpa [hpb.symm] using hb
      · simpa [hpa.symm] using ha.symm
      · exact absurd rfl hef
      · simpa [hpa.symm, hpb.symm] using hab
      · simpa [hpb.symm] using hb.symm
      · simpa [hpa.symm, hpb.symm] using hab.symm
      · exact absurd rfl hef
    · have hw' : w ∈ C' := h.erase ▸ Finset.mem_erase.2 ⟨hwv, hw⟩
      have hne : ∀ g, AtVertex G g w → g ≠ p := fun g hg h' ↦
        h.not_p (h' ▸ meets_of_at hw' hg)
      simp only [hne e he, hne f hf, ↓reduceIte]
      exact hd.1 w hw' e f hef he hf
  · intro e he
    rw [h.meets, not_or] at he
    simp only [he.2, ↓reduceIte]
    exact hd.2 e he.1

theorem extend_directs (h : Hole G C C' v p q r s a b) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {d : E → Fin 3} {U : E → ℤ} {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hU : Directs G C' d Y Z U) (hv : valueAt G U a v + valueAt G U b v = 0) :
    Directs G C (fun e ↦ if e = p then X else d e) Y Z U := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hab, -, -, -, hpa, hpb⟩ := h.ne
  have hp0 : U p = 0 := directs_zero' hU h.not_p
  refine ⟨⟨fun e he ↦ ?_, fun e he ↦ ?_⟩, fun w hw ↦ ?_⟩
  · by_cases hep : e = p
    · rw [hep, hp0]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.meets, hep, or_false,
        ↓reduceIte] at he
      exact hU.1.1 e (by simpa using he)
  · by_cases hep : e = p
    · simp only [Finset.mem_filter, hep, ↓reduceIte] at he
      exact absurd he.2.2 (by tauto)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h.meets, hep, or_false,
        ↓reduceIte] at he
      exact hU.1.2 e (by simpa using he)
  · by_cases hwv : w = v
    · subst hwv
      rw [divergence_eq_sum hl, ← Finset.sum_subset (Finset.subset_univ {p, a, b}),
        Finset.sum_insert (by simp [hpa, hpb]), Finset.sum_pair hab, valueAt_zero hp0, hv, zero_add]
      intro e _ he
      refine valueAt_of_not fun h' ↦ he ?_
      simpa using (h.at_v e).1 h'
    · exact hU.2 w (h.erase ▸ Finset.mem_erase.2 ⟨hwv, hw⟩)

end Hole

/-! ### The sets of colourings -/

/-- The colourings of `C'` with the colours `X, Z, Y` on `q, r, s` and the colour `i` on `a`, `b`:
the set `𝒩_i`. -/
def IsN (G : LoopMultigraph V E) (C' : Finset V) (q r s a b : E) (X Y Z i : Fin 3)
    (d : E → Fin 3) : Prop :=
  IsShoreColouring G C' d ∧ d q = X ∧ d r = Z ∧ d s = Y ∧ d a = i ∧ d b = i

/-- Exchange `A` and `B` outside the path of `e`. -/
noncomputable def flip (G : LoopMultigraph V E) (C' : Finset V) (A B : Fin 3) (e : E)
    (d : E → Fin 3) : E → Fin 3 :=
  swapOn G C' d A B fun x ↦ ¬ SameKempe G C' d A B e x

theorem sameKempe_flip {A B : Fin 3} {e : E} {d : E → Fin 3} (x y : E) :
    SameKempe G C' (flip G C' A B e d) A B x y ↔ SameKempe G C' d A B x y :=
  sameKempe_congr swapOn_mem x y

theorem flip_flip {A B : Fin 3} {e : E} {d : E → Fin 3} :
    flip G C' A B e (flip G C' A B e d) = d := by
  have : flip G C' A B e (flip G C' A B e d) =
      swapOn G C' (flip G C' A B e d) A B fun x ↦ ¬ SameKempe G C' d A B e x := by
    conv_lhs => unfold flip
    congr 1
    funext x
    exact propext (not_congr (sameKempe_flip (e := e) e x))
  rw [this]
  exact swapOn_swapOn

theorem flip_colouring {A B : Fin 3} {e : E} {d : E → Fin 3} (hd : IsShoreColouring G C' d) :
    IsShoreColouring G C' (flip G C' A B e d) :=
  swapOn_colouring hd (closed_not (closed_sameKempe e))

theorem flip_same {A B : Fin 3} {e x : E} {d : E → Fin 3} (h : SameKempe G C' d A B e x) :
    flip G C' A B e d x = d x := ite_eq_right fun h' ↦ h'.1 h

theorem flip_other {A B : Fin 3} {e x : E} {d : E → Fin 3} (h : ¬ SameKempe G C' d A B e x)
    (hx : Meets G C' x) : flip G C' A B e d x = Equiv.swap A B (d x) := ite_eq_left ⟨h, hx⟩

open Classical in
/-- `𝒩_i` as a finite set. -/
noncomputable def setN (G : LoopMultigraph V E) (C' : Finset V) (q r s a b : E) (X Y Z i : Fin 3) :
    Finset (E → Fin 3) := Finset.univ.filter (IsN G C' q r s a b X Y Z i)

theorem mem_setN {X Y Z i : Fin 3} {d : E → Fin 3} :
    d ∈ setN G C' q r s a b X Y Z i ↔ IsN G C' q r s a b X Y Z i d := by simp [setN]

/-- In a member of `𝒩_Z` or `𝒩_X` the `XZ`-path from `q` ends at `r`. -/
theorem path_qr (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v}) (hG : IsSnark G)
    {X Y Z i : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hi : i = X ∨ i = Z)
    {d : E → Fin 3} (hd : IsN G C' q r s a b X Y Z i d) :
    SameKempe G C' d X Z q r ∧ ¬ SameKempe G C' d X Z q a ∧ ¬ SameKempe G C' d X Z q b := by
  obtain ⟨hc, hq, hr, hs, ha, hb⟩ := hd
  obtain ⟨hqr, hqs, hqa, hqb, hrs, hra, hrb, hsa, hsb, hab, -⟩ := h.ne
  have pq : q ∈ ports G C' := (h.ports' q).2 (by tauto)
  have pr : r ∈ ports G C' := (h.ports' r).2 (by tauto)
  have ps : s ∈ ports G C' := (h.ports' s).2 (by tauto)
  have pa : a ∈ ports G C' := (h.ports' a).2 (by tauto)
  have pb : b ∈ ports G C' := (h.ports' b).2 (by tauto)
  have hswap : Equiv.swap X Z i ≠ i := by
    rcases hi with rfl | rfl
    · rw [Equiv.swap_apply_left]; exact hXZ.symm
    · rw [Equiv.swap_apply_right]; exact hXZ
  obtain ⟨f, hf, hfq, hcf, h1, h2, huniq, c', hc', -, h4, h5, -⟩ :=
    kempe_end hk hG hc hXZ pq (.inl hq)
  have hfr : f = r := by
    rcases (h.ports' f).1 hf with h' | h' | h' | h' | h'
    · exact absurd h' hfq
    · exact h'
    · rw [h', hs] at hcf
      exact absurd hcf (by simp [hXY.symm, hYZ])
    · subst h'
      have h6 := h.restore c' hc' (by rw [h4, h5 b pb hqb.symm hab.symm, ha, hb]; exact hswap)
      rw [h5 r pr hqr.symm hra, h5 s ps hqs.symm hsa, hr, hs] at h6
      exact absurd h6 hYZ.symm
    · subst h'
      have h6 := h.restore c' hc' (by rw [h4, h5 a pa hqa.symm hab, ha, hb]; exact hswap.symm)
      rw [h5 r pr hqr.symm hrb, h5 s ps hqs.symm hsb, hr, hs] at h6
      exact absurd h6 hYZ.symm
  subst hfr
  exact ⟨h1, fun h' ↦ (huniq a pa h').elim hqa.symm hra.symm,
    fun h' ↦ (huniq b pb h').elim hqb.symm hrb.symm⟩

theorem card_flip_XZ (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v}) (hG : IsSnark G)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    (setN G C' q r s a b X Y Z Z).card = (setN G C' q r s a b X Y Z X).card := by
  have key : ∀ i i', (i = X ∨ i = Z) → Equiv.swap X Z i = i' →
      ∀ d ∈ setN G C' q r s a b X Y Z i, flip G C' X Z q d ∈ setN G C' q r s a b X Y Z i' := by
    intro i i' hi hi' d hd
    rw [mem_setN] at hd ⊢
    obtain ⟨h1, h2, h3⟩ := path_qr h hk hG hXY hXZ hYZ hi hd
    obtain ⟨hc, hq, hr, hs, ha, hb⟩ := hd
    refine ⟨flip_colouring hc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [flip_same Relation.ReflTransGen.refl, hq]
    · rw [flip_same h1, hr]
    · unfold flip
      rw [swapOn_of_ne (by rw [hs]; exact hXY.symm) (by rw [hs]; exact hYZ), hs]
    · rw [flip_other h2 (meets_of_port ((h.ports' a).2 (by tauto))), ha, hi']
    · rw [flip_other h3 (meets_of_port ((h.ports' b).2 (by tauto))), hb, hi']
  exact Finset.card_nbij' (flip G C' X Z q) (flip G C' X Z q)
    (key Z X (.inr rfl) (Equiv.swap_apply_right _ _)) (key X Z (.inl rfl) (Equiv.swap_apply_left _ _))
    (fun _ _ ↦ flip_flip) fun _ _ ↦ flip_flip

open Classical in
/-- The bijection between `𝒩_Z \ 𝒩_Z'` and `𝒩_Y \ 𝒩_Y'`. -/
theorem card_flip_YZ (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v}) (hG : IsSnark G)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    ((setN G C' q r s a b X Y Z Z).filter fun d ↦ SameKempe G C' d Y Z r s).card =
      ((setN G C' q r s a b X Y Z Y).filter fun d ↦ SameKempe G C' d Y Z r s).card := by
  obtain ⟨hqr, hqs, hqa, hqb, hrs, hra, hrb, hsa, hsb, hab, -⟩ := h.ne
  have pr : r ∈ ports G C' := (h.ports' r).2 (by tauto)
  have ps : s ∈ ports G C' := (h.ports' s).2 (by tauto)
  have pa : a ∈ ports G C' := (h.ports' a).2 (by tauto)
  have pb : b ∈ ports G C' := (h.ports' b).2 (by tauto)
  have key : ∀ i i', Equiv.swap Y Z i = i' →
      ∀ d ∈ (setN G C' q r s a b X Y Z i).filter fun d ↦ SameKempe G C' d Y Z r s,
        flip G C' Y Z r d ∈
          (setN G C' q r s a b X Y Z i').filter fun d ↦ SameKempe G C' d Y Z r s := by
    intro i i' hi' d hd
    rw [Finset.mem_filter, mem_setN] at hd ⊢
    obtain ⟨⟨hc, hq, hr, hs, ha, hb⟩, h1⟩ := hd
    obtain ⟨f, -, -, -, -, -, huniq, -⟩ := kempe_end hk hG hc hYZ pr (.inr hr)
    have hf : s = f := (huniq s ps h1).resolve_left hrs.symm
    subst hf
    have h2 : ¬ SameKempe G C' d Y Z r a := fun h' ↦ (huniq a pa h').elim hra.symm hsa.symm
    have h3 : ¬ SameKempe G C' d Y Z r b := fun h' ↦ (huniq b pb h').elim hrb.symm hsb.symm
    refine ⟨⟨flip_colouring hc, ?_, ?_, ?_, ?_, ?_⟩, (sameKempe_flip r s).2 h1⟩
    · unfold flip
      rw [swapOn_of_ne (by rw [hq]; exact hXY) (by rw [hq]; exact hXZ), hq]
    · rw [flip_same Relation.ReflTransGen.refl, hr]
    · rw [flip_same h1, hs]
    · rw [flip_other h2 (meets_of_port pa), ha, hi']
    · rw [flip_other h3 (meets_of_port pb), hb, hi']
  exact Finset.card_nbij' (flip G C' Y Z r) (flip G C' Y Z r)
    (key Z Y (Equiv.swap_apply_right _ _)) (key Y Z (Equiv.swap_apply_left _ _))
    (fun _ _ ↦ flip_flip) fun _ _ ↦ flip_flip

/-- (`fc:eq:three`): `|𝒩_Z| = |𝒩_Y|`. -/
theorem card_three (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v}) (hG : IsSnark G)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    (setN G C' q r s a b X Y Z Z).card = (setN G C' q r s a b X Y Z Y).card := by
  have h1 := card_flip_XZ h hk hG hXY hXZ hYZ
  have h2 := card_flip_XZ h.swap_rs hk hG hXZ hXY hYZ.symm
  have h3 : ∀ i, setN G C' q s r a b X Z Y i = setN G C' q r s a b X Y Z i := by
    intro i
    ext d
    rw [mem_setN, mem_setN]
    unfold IsN
    tauto
  rw [h3, h3] at h2
  exact h1.trans h2.symm

/-- (`fc:eq:primes`), in the form in which it is used: if one of `𝒩_Z'`, `𝒩_Y'` is not empty, then
neither is empty. -/
theorem primes (h : Hole G C C' v p q r s a b) (hk : KempeStatement.{u, v}) (hG : IsSnark G)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    (∃ d, IsN G C' q r s a b X Y Z Z d ∧ ¬ SameKempe G C' d Y Z r s) ↔
      ∃ d, IsN G C' q r s a b X Y Z Y d ∧ ¬ SameKempe G C' d Y Z r s := by
  classical
  have h1 := card_three h hk hG hXY hXZ hYZ
  have h2 := card_flip_YZ h hk hG hXY hXZ hYZ
  have h3 := Finset.card_filter_add_card_filter_not (s := setN G C' q r s a b X Y Z Z)
    fun d ↦ SameKempe G C' d Y Z r s
  have h4 := Finset.card_filter_add_card_filter_not (s := setN G C' q r s a b X Y Z Y)
    fun d ↦ SameKempe G C' d Y Z r s
  have h5 : ∀ i, (∃ d, IsN G C' q r s a b X Y Z i d ∧ ¬ SameKempe G C' d Y Z r s) ↔
      0 < ((setN G C' q r s a b X Y Z i).filter fun d ↦ ¬ SameKempe G C' d Y Z r s).card := by
    intro i
    rw [Finset.card_pos]
    constructor
    · rintro ⟨d, h, h'⟩
      exact ⟨d, Finset.mem_filter.2 ⟨mem_setN.2 h, h'⟩⟩
    · rintro ⟨d, h⟩
      exact ⟨d, mem_setN.1 (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩
  rw [h5, h5]
  omega

end Four
end FrankNonStrong
end GraphPuzzles
