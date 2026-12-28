module

public import GraphPuzzles.PfaffianPermutation.SquareCount

@[expose] public section

/-!
# Lemma 2.3: common links and alternating squares

* `two_cut_colouring`: an explicit colouring of the model from four spokes and two deleted rim
  edges on each rim, when the colours of the four spokes agree with the parities of the paths.
* `square_forward`: the eight positions of a square whose link `w₀w₁` is passed forwards; six are
  coloured, the other two contradict the sign rule (`bad_square`).
* `squareStatement`: with the sign rule, a common link or an alternating square gives a Tait
  colouring.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Square

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-! ### One rim with two deleted edges -/

/-- The colours zero and one. -/
def bit (b : Bool) : Fin 3 := if b then 1 else 0

/-- The colour of the spoke at the position `k`: the ends of the two paths are at the positions
`0`, `l` and `l + 1`, `n - 1`. -/
def spokeCol (n l : ℕ) (u v : Bool) (k : ℕ) : Fin 3 :=
  if k = 0 then bit u else if k = l then bit (u ^^ decide (l % 2 = 0))
  else if k = l + 1 then bit v else if k + 1 = n then bit (v ^^ decide (l % 2 = 1)) else 2

/-- The colour of the rim edge from the position `k`. -/
def rimCol (n l : ℕ) (u v : Bool) (k : ℕ) : Fin 3 :=
  if k = l ∨ k + 1 = n then 2
  else if k < l then bit (u ^^ decide (k % 2 = 0)) else bit (v ^^ decide ((k + l) % 2 = 1))

theorem bit_ne_two (b : Bool) : bit b ≠ 2 := by cases b <;> decide

theorem bit_ne (b c : Bool) : bit b ≠ bit c ↔ b ≠ c := by cases b <;> cases c <;> decide

theorem xor_ne (u : Bool) {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬ q) :
    (u ^^ decide p) ≠ (u ^^ decide q) := by
  by_cases hq : q <;> cases u <;> simp [h, hq]

theorem xor_ne_self (u : Bool) {p : Prop} [Decidable p] (h : p) : (u ^^ decide p) ≠ u := by
  cases u <;> simp [h]

/-- The colours of one rim are proper. -/
theorem rim_aux (hn : n % 2 = 1) {l k : ℕ} (u v : Bool) (h0 : 0 < l) (hl : l + 2 < n)
    (hk : k < n) :
    rimCol n l u v k ≠ rimCol n l u v (if k + 1 = n then 0 else k + 1) ∧
      rimCol n l u v k ≠ spokeCol n l u v k ∧
      rimCol n l u v k ≠ spokeCol n l u v (if k + 1 = n then 0 else k + 1) := by
  -- the values of the colours
  have r1 : ∀ {j}, j < l → rimCol n l u v j = bit (u ^^ decide (j % 2 = 0)) := by
    intro j h
    simp only [rimCol, h, ↓reduceIte, show ¬ (j = l ∨ j + 1 = n) by omega]
  have r2 : ∀ {j}, l < j → j + 1 < n → rimCol n l u v j = bit (v ^^ decide ((j + l) % 2 = 1)) := by
    intro j h h'
    simp only [rimCol, ↓reduceIte, show ¬ (j = l ∨ j + 1 = n) by omega, show ¬ j < l by omega]
  have r3 : ∀ {j}, j = l ∨ j + 1 = n → rimCol n l u v j = 2 := by
    intro j h
    simp only [rimCol, h, ↓reduceIte]
  have s0 : spokeCol n l u v 0 = bit u := by simp only [spokeCol, ↓reduceIte]
  have s1 : spokeCol n l u v l = bit (u ^^ decide (l % 2 = 0)) := by
    simp only [spokeCol, ↓reduceIte, show l ≠ 0 by omega]
  have s2 : spokeCol n l u v (l + 1) = bit v := by
    simp only [spokeCol, ↓reduceIte, show l + 1 ≠ 0 by omega, show l + 1 ≠ l by omega]
  have s3 : ∀ {j}, j + 1 = n → spokeCol n l u v j = bit (v ^^ decide (l % 2 = 1)) := by
    intro j h
    simp only [spokeCol, h, ↓reduceIte, show j ≠ 0 by omega, show j ≠ l by omega,
      show j ≠ l + 1 by omega]
  have s4 : ∀ {j}, j ≠ 0 → j ≠ l → j ≠ l + 1 → j + 1 ≠ n → spokeCol n l u v j = 2 := by
    intro j j0 j1 j2 j3
    simp only [spokeCol, j0, j1, j2, j3, ↓reduceIte]
  by_cases c1 : k + 1 = n
  · simp only [c1, ↓reduceIte]
    rw [r3 (.inr c1), r1 h0, s3 c1, s0]
    exact ⟨(bit_ne_two _).symm, (bit_ne_two _).symm, (bit_ne_two _).symm⟩
  simp only [c1, ↓reduceIte]
  rcases Nat.lt_trichotomy k l with c2 | rfl | c2
  · rw [r1 c2]
    refine ⟨?_, ?_, ?_⟩
    · by_cases c3 : k + 1 = l
      · rw [r3 (.inl c3)]
        exact bit_ne_two _
      · rw [r1 (by omega), bit_ne]
        exact xor_ne _ (by omega)
    · by_cases c3 : k = 0
      · rw [c3, s0, bit_ne]
        exact xor_ne_self _ rfl
      · rw [s4 c3 (by omega) (by omega) c1]
        exact bit_ne_two _
    · by_cases c3 : k + 1 = l
      · rw [c3, s1, bit_ne]
        exact xor_ne _ (by omega)
      · rw [s4 (by omega) c3 (by omega) (by omega)]
        exact bit_ne_two _
  · rw [r3 (.inl rfl), r2 (by omega) (by omega), s1, s2]
    exact ⟨(bit_ne_two _).symm, (bit_ne_two _).symm, (bit_ne_two _).symm⟩
  · rw [r2 c2 (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · by_cases c3 : k + 1 + 1 = n
      · rw [r3 (.inr c3)]
        exact bit_ne_two _
      · rw [r2 (by omega) (by omega), bit_ne]
        exact xor_ne _ (by omega)
    · by_cases c3 : k = l + 1
      · rw [c3, s2, bit_ne]
        exact xor_ne_self _ (by omega)
      · rw [s4 (by omega) (by omega) c3 c1]
        exact bit_ne_two _
    · by_cases c3 : k + 1 + 1 = n
      · rw [s3 c3, bit_ne]
        exact xor_ne _ (by omega)
      · rw [s4 (by omega) (by omega) (by omega) c3]
        exact bit_ne_two _

/-- A rim of odd length with the rim edges from `a` and from `c` deleted: the two paths alternate
in the colours zero and one. -/
theorem rim_two (hn : n % 2 = 1) {a a' c c' : Fin n} (ha : finRotate n a = a')
    (hc : finRotate n c = c') (h1 : a ≠ c) (h2 : a' ≠ c) (h3 : c' ≠ a) (t : Fin n → Bool)
    (s : Fin n → Fin 3)
    (hs : ∀ x, s x = if x = a ∨ x = a' ∨ x = c ∨ x = c' then bit (t x) else 2)
    (e1 : t c = (t a' ^^ decide (offset a' c % 2 = 0)))
    (e2 : t a = (t c' ^^ decide (offset a' c % 2 = 1))) :
    ∃ g : Fin n → Fin 3, ∀ k, g k ≠ g (finRotate n k) ∧ g k ≠ s k ∧ g k ≠ s (finRotate n k) := by
  have inj : ∀ {x y : Fin n}, offset a' x = offset a' y → x = y := by
    intro x y h
    have := x.isLt
    have := y.isLt
    simp only [Tait.offset_eq, Fin.ext_iff] at *
    split_ifs at h <;> omega
  have o0 : offset a' a' = 0 := Tait.offset_eq_zero.mpr rfl
  have oa : offset a' a + 1 = n := by
    have := Tait.offset_rotate a' a
    rw [ha, o0] at this
    split_ifs at this
    assumption
  have hl0 : 0 < offset a' c := Nat.pos_of_ne_zero fun h ↦ h2 (Tait.offset_eq_zero.mp h).symm
  have hln := Tait.offset_lt a' c
  have hl1 : offset a' c + 1 ≠ n := fun h ↦ h1 (inj (by omega))
  have oc : offset a' c' = offset a' c + 1 := by
    rw [← hc, Tait.offset_rotate]
    simp only [hl1, ↓reduceIte]
  have hl2 : offset a' c + 2 ≠ n := fun h ↦ h3 (inj (by omega))
  have hs' : ∀ x, s x = spokeCol n (offset a' c) (t a') (t c') (offset a' x) := by
    intro x
    rw [hs]
    unfold spokeCol
    split_ifs with p p1 p2 p3 p4 p1 p2 p3 p4
    · rw [Tait.offset_eq_zero.mp p1]
    · rw [inj p2, e1]
    · rw [← oc] at p3
      rw [inj p3]
    · rw [inj (show offset a' x = offset a' a by omega), e2]
    · rcases p with rfl | rfl | rfl | rfl
      · exact absurd oa p4
      · exact absurd o0 p1
      · exact absurd rfl p2
      · exact absurd oc p3
    · exact absurd (.inr (.inl (Tait.offset_eq_zero.mp p1))) p
    · exact absurd (.inr (.inr (.inl (inj p2)))) p
    · exact absurd (.inr (.inr (.inr (inj (p3.trans oc.symm))))) p
    · exact absurd (.inl (inj (by omega))) p
    · rfl
  refine ⟨fun k ↦ rimCol n (offset a' c) (t a') (t c') (offset a' k), fun k ↦ ?_⟩
  simp only [hs', Tait.offset_rotate]
  exact rim_aux hn _ _ hl0 (by omega) (Tait.offset_lt _ _)

/-- The parity condition on the bits of four labels: the rim edges `a a'` and `c c'` are deleted,
one path joins `a'` to `c` and the other joins `c'` to `a`. -/
def PathBits (ta ta' tc tc' p : Bool) : Prop := tc = (ta' ^^ !p) ∧ ta = (tc' ^^ p)

instance (a b c d p : Bool) : Decidable (PathBits a b c d p) := by
  unfold PathBits
  infer_instance

/-- **The colouring.** Four labels are the ends of two links `a a'`, `c c'` of the row `A` and of
two links `b b'`, `d d'` of the row `B`; bits of the labels that agree with the parities of the
four paths give a Tait colouring. -/
theorem two_cut_colouring (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {a a' c c' b b' d d' : Fin n}
    (ha : finRotate n a = a') (hc : finRotate n c = c')
    (hb : finRotate n (π b) = π b') (hd : finRotate n (π d) = π d')
    (h1 : a ≠ c) (h2 : a' ≠ c) (h3 : c' ≠ a) (h4 : b ≠ d) (h5 : b' ≠ d) (h6 : d' ≠ b)
    (hW : ∀ x, (x = b ∨ x = b' ∨ x = d ∨ x = d') ↔ (x = a ∨ x = a' ∨ x = c ∨ x = c'))
    (t : Fin n → Bool)
    (eA : PathBits (t a) (t a') (t c) (t c') (decide (offset a' c % 2 = 1)))
    (eB : PathBits (t b) (t b') (t d) (t d') (decide (offset (π b') (π d) % 2 = 1))) :
    Colourable π := by
  have hp : ∀ m : ℕ, (!decide (m % 2 = 1)) = decide (m % 2 = 0) := by
    intro m
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  unfold PathBits at eA eB
  rw [hp] at eA eB
  let s : Fin n → Fin 3 := fun x ↦ if x = a ∨ x = a' ∨ x = c ∨ x = c' then bit (t x) else 2
  obtain ⟨g, hg⟩ := rim_two hn ha hc h1 h2 h3 t s (fun _ ↦ rfl) eA.1 eA.2
  obtain ⟨g', hg'⟩ := rim_two hn hb hd (π.injective.ne h4) (π.injective.ne h5)
    (π.injective.ne h6) (fun x ↦ t (π.symm x)) (fun x ↦ s (π.symm x))
    (by
      intro x
      obtain ⟨y, rfl⟩ := π.surjective x
      simp only [Equiv.symm_apply_apply, π.injective.eq_iff, hW, s])
    (by simpa only [Equiv.symm_apply_apply] using eB.1)
    (by simpa only [Equiv.symm_apply_apply] using eB.2)
  refine ⟨Sum.elim (fun x ↦ if x.1 then g' x.2 else g x.2) s, Tait.isColouring_of ?_⟩
  rintro ⟨b, k⟩
  cases b
  · simpa only [Sum.elim_inl, Sum.elim_inr, lab, Bool.false_eq_true, ↓reduceIte] using hg k
  · simpa only [Sum.elim_inl, Sum.elim_inr, lab, ↓reduceIte] using hg' k

/-! ### Alternating squares -/

/-- Four bits prescribed at four distinct labels. -/
theorem exists_bits {w0 w1 w2 w3 : Fin n} (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (b0 b1 b2 b3 : Bool) :
    ∃ t : Fin n → Bool, t w0 = b0 ∧ t w1 = b1 ∧ t w2 = b2 ∧ t w3 = b3 :=
  ⟨fun x ↦ if x = w0 then b0 else if x = w1 then b1 else if x = w2 then b2 else b3,
    by simp, by simp [h01.symm], by simp [h02.symm, h12.symm],
    by simp [h03.symm, h13.symm, h23.symm]⟩

/-- An alternating square whose link `w₀w₁` is passed from `w₀` to `w₁`. -/
theorem square_forward (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} (hS : SignRule π)
    {w0 w1 w2 w3 : Fin n} (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3) (h12 : w1 ≠ w2)
    (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (a1 : finRotate n w0 = w1) (a2 : Link w2 w3)
    (b1 : Link (π w1) (π w2)) (b2 : Link (π w3) (π w0)) : Colourable π := by
  have bits := exists_bits h01 h02 h03 h12 h13 h23
  rcases a2 with a2 | a2 <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
  · obtain ⟨b0, b1', b2', b3, hA, hB⟩ := (by decide : ∀ p q : Bool, ∃ b0 b1 b2 b3 : Bool,
      PathBits b0 b1 b2 b3 p ∧ PathBits b1 b2 b3 b0 q)
      (decide (offset w1 w2 % 2 = 1)) (decide (offset (π w2) (π w3) % 2 = 1))
    obtain ⟨t, rfl, rfl, rfl, rfl⟩ := bits b0 b1' b2' b3
    exact two_cut_colouring hn a1 a2 b1 b2 h02 h12 h03.symm h13 h23 h01 (by tauto) t hA hB
  · obtain ⟨b0, b1', b2', b3, hA, hB⟩ := (by decide : ∀ p q : Bool, ∃ b0 b1 b2 b3 : Bool,
      PathBits b0 b1 b2 b3 p ∧ PathBits b1 b2 b0 b3 q)
      (decide (offset w1 w2 % 2 = 1)) (decide (offset (π w2) (π w0) % 2 = 1))
    obtain ⟨t, rfl, rfl, rfl, rfl⟩ := bits b0 b1' b2' b3
    exact two_cut_colouring hn a1 a2 b1 b2 h02 h12 h03.symm h01.symm h02.symm h13.symm
      (by tauto) t hA hB
  · obtain ⟨b0, b1', b2', b3, hA, hB⟩ := (by decide : ∀ p q : Bool, ∃ b0 b1 b2 b3 : Bool,
      PathBits b0 b1 b2 b3 p ∧ PathBits b2 b1 b3 b0 q)
      (decide (offset w1 w2 % 2 = 1)) (decide (offset (π w1) (π w3) % 2 = 1))
    obtain ⟨t, rfl, rfl, rfl, rfl⟩ := bits b0 b1' b2' b3
    exact two_cut_colouring hn a1 a2 b1 b2 h02 h12 h03.symm h23 h13 h02 (by tauto) t hA hB
  · obtain ⟨b0, b1', b2', b3, hA, hB⟩ := (by decide : ∀ p q : Bool, ∃ b0 b1 b2 b3 : Bool,
      PathBits b0 b1 b2 b3 p ∧ PathBits b2 b1 b0 b3 q)
      (decide (offset w1 w2 % 2 = 1)) (decide (offset (π w1) (π w0) % 2 = 1))
    obtain ⟨t, rfl, rfl, rfl, rfl⟩ := bits b0 b1' b2' b3
    exact two_cut_colouring hn a1 a2 b1 b2 h02 h12 h03.symm h02.symm h01.symm h23.symm
      (by tauto) t hA hB
  · obtain ⟨b0, b1', b2', b3, hA, hB⟩ := (by decide : ∀ p q : Bool, ∃ b0 b1 b2 b3 : Bool,
      PathBits b0 b1 b3 b2 p ∧ PathBits b1 b2 b3 b0 q)
      (decide (offset w1 w3 % 2 = 1)) (decide (offset (π w2) (π w3) % 2 = 1))
    obtain ⟨t, rfl, rfl, rfl, rfl⟩ := bits b0 b1' b2' b3
    exact two_cut_colouring hn a1 a2 b1 b2 h03 h13 h02.symm h13 h23 h01 (by tauto) t hA hB
  · exact (bad_square hn hS h01 h02 h03 h12 h13 h23 a1 a2 b1 b2).elim
  · exact (bad_square hn hS h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm a2 a1 b1
      b2).elim
  · obtain ⟨b0, b1', b2', b3, hA, hB⟩ := (by decide : ∀ p q : Bool, ∃ b0 b1 b2 b3 : Bool,
      PathBits b0 b1 b3 b2 p ∧ PathBits b2 b1 b0 b3 q)
      (decide (offset w1 w3 % 2 = 1)) (decide (offset (π w1) (π w0) % 2 = 1))
    obtain ⟨t, rfl, rfl, rfl, rfl⟩ := bits b0 b1' b2' b3
    exact two_cut_colouring hn a1 a2 b1 b2 h03 h13 h02.symm h02.symm h01.symm h23.symm
      (by tauto) t hA hB

/-- With the sign rule, an alternating square gives a Tait colouring. -/
theorem square_colourable (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} (hS : SignRule π)
    (h : AltSquare π) : Colourable π := by
  obtain ⟨w0, w1, w2, w3, h01, h02, h03, h12, h13, h23, a1 | a1, a2, b1, b2⟩ := h
  · exact square_forward hn hS h01 h02 h03 h12 h13 h23 a1 a2 b1 b2
  · exact square_forward hn hS h01.symm h13 h12 h03 h02 h23.symm a1 a2.symm b2.symm b1.symm

/-- **Lemma 2.3.** With the sign rule, a common link or an alternating square gives a Tait
colouring. -/
theorem squareStatement : SquareStatement := by
  intro n π hn h3 hS h
  rcases h with h | h
  · exact Tait.ham_colouring hn h3 π h
  · exact square_colourable hn hS h

end Square
end PfaffianPermutation
end GraphPuzzles
