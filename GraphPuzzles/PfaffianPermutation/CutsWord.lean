module

public import GraphPuzzles.PfaffianPermutation.CutsFrame

@[expose] public section

/-!
# The exterior colouring of the first kind, and the completion inside `K`
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Cuts

open RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin 9 → Fin n} {KK : Bool → Fin 9 → Bool}

/-! ### The exterior colouring of the first kind -/

/-- The colours `0` and `1` by parity. -/
def bit (x : ℕ) : Fin 3 := if x % 2 = 0 then 0 else 1

theorem bit_congr {x y : ℕ} (h : x % 2 = y % 2) : bit x = bit y := by
  unfold bit
  rw [h]

theorem bit_ne {x y : ℕ} (h : x % 2 ≠ y % 2) : bit x ≠ bit y := by
  unfold bit
  split_ifs <;> first | decide | omega

theorem bit_ne_two (x : ℕ) : bit x ≠ 2 := by
  unfold bit
  split_ifs <;> decide

/-- The colour of the rim edge after the position with the offset `a`: the colours alternate, with
a break at the offset `t`. -/
def rimCol (d t a : ℕ) : Fin 3 := bit (a + d + if t ≤ a then 1 else 0)

/-- The spokes have the colour `2`, and each rim alternates with a break at the anchor `th b`. -/
def firstCol (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (d : Bool → ℕ) (th : Bool → Fin 9) :
    PEdge n → Fin 3
  | .inl (b, i) => rimCol (d b) (off (row π f b 0) (row π f b (th b))) (off (row π f b 0) i)
  | .inr _ => 2

/-- The colours at the anchors. -/
def firstWord (d : Bool → ℕ) (th : Bool → Fin 9) : Nm → Fin 3
  | .S _ => 2
  | .O b k => rimCol (d b) (th b).val k.val
  | .I b k => if k = 0 then bit (d b + 1) else rimCol (d b) (th b).val (k.val - 1)

theorem firstCol_real (hn : n % 2 = 1) (H : ∀ b, RowOK (row π f b)) (d : Bool → ℕ)
    (th : Bool → Fin 9) : ∀ x, firstCol π f d th (real π f x) = firstWord d th x := by
  rintro (j | ⟨b, k⟩ | ⟨b, k⟩)
  · rfl
  · have h1 := (H b).par k
    have h2 := (H b).mono.le_iff_le (a := th b) (b := k)
    simp only [Fin.le_def] at h2
    simp only [firstCol, real, firstWord, rimCol, h2]
    exact bit_congr (by omega)
  · have h1 := (H b).par k
    have h0 := off_rotate (row π f b 0) ((finRotate n).symm (row π f b k))
    have hlt := off_lt (row π f b 0) (row π f b (th b))
    rw [Equiv.apply_symm_apply] at h0
    simp only [firstCol, real, firstWord]
    split_ifs with hk
    · subst hk
      rw [off_self] at h0
      unfold rimCol
      apply bit_congr
      split_ifs at h0 ⊢ <;> omega
    · have hk' : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hpos : off (row π f b 0) (row π f b 0) < off (row π f b 0) (row π f b k) :=
        (H b).mono (Fin.lt_def.mpr (Nat.pos_of_ne_zero hk'))
      have h2 := (H b).mono.lt_iff_lt (a := th b) (b := k)
      simp only [Fin.lt_def] at h2
      unfold rimCol
      apply bit_congr
      split_ifs at h0 ⊢ <;> omega

theorem word_first (hn : n % 2 = 1) (H : ∀ b, RowOK (row π f b)) (d : Bool → ℕ)
    (th : Bool → Fin 9) (hth : ∀ b, KK b (th b) = true) {m : ℕ} {tn : Fin m → Nm}
    {w : Fin m → Fin 3} (hw : ∀ i, firstWord d th (tn i) = w i) : IsWord π f KK tn w := by
  refine ⟨firstCol π f d th, ?_, fun i ↦ (firstCol_real hn H d th _).trans (hw i)⟩
  rintro ⟨b, i⟩ hv
  have hne : off (row π f b 0) i ≠ off (row π f b 0) (row π f b (th b)) :=
    fun h ↦ hv ⟨th b, hth b, (off_inj h).symm⟩
  have h0 := off_rotate (row π f b 0) ((finRotate n).symm i)
  have hlt := off_lt (row π f b 0) (row π f b (th b))
  rw [Equiv.apply_symm_apply] at h0
  have h01 : firstCol π f d th (edg π (b, i) 0) ≠ firstCol π f d th (edg π (b, i) 1) := by
    change rimCol (d b) (off (row π f b 0) (row π f b (th b))) (off (row π f b 0) i) ≠
      rimCol (d b) (off (row π f b 0) (row π f b (th b)))
        (off (row π f b 0) ((finRotate n).symm i))
    unfold rimCol
    apply bit_ne
    split_ifs at h0 ⊢ <;> omega
  have h02 : firstCol π f d th (edg π (b, i) 0) ≠ firstCol π f d th (edg π (b, i) 2) :=
    bit_ne_two _
  have h12 : firstCol π f d th (edg π (b, i) 1) ≠ firstCol π f d th (edg π (b, i) 2) :=
    bit_ne_two _
  intro x y hxy
  simp only at hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact absurd hxy h01
  · exact absurd hxy h02
  · exact absurd hxy.symm h01
  · rfl
  · exact absurd hxy h12
  · exact absurd hxy.symm h02
  · exact absurd hxy.symm h12
  · rfl

/-! ### Completion inside `K` -/

/-- The colours of the edges at the anchors. -/
structure Table where
  S : Fin 9 → Fin 3
  O : Bool → Fin 9 → Fin 3
  I : Bool → Fin 9 → Fin 3

/-- The colour of a name. -/
def Table.val (t : Table) : Nm → Fin 3
  | .S j => t.S j
  | .O b k => t.O b k
  | .I b k => t.I b k

/-- The table is a proper colouring at `K` with the word `w`. -/
def Fits (KK : Bool → Fin 9 → Bool) {m : ℕ} (tn : Fin m → Nm) (w : Fin m → Fin 3) (t : Table) :
    Prop :=
  (∀ i, t.val (tn i) = w i) ∧
    (∀ b k, KK b k = true → KK b (k + 1) = true → t.I b (k + 1) = t.O b k) ∧
    ∀ b k, KK b k = true →
      t.I b k ≠ t.O b k ∧ t.O b k ≠ t.S (sl b k) ∧ t.I b k ≠ t.S (sl b k)

instance {m : ℕ} (tn : Fin m → Nm) (w : Fin m → Fin 3) (t : Table) : Decidable (Fits KK tn w t) := by
  unfold Fits; infer_instance

/-- The names of the edges with both ends in `K`. -/
def Inner (KK : Bool → Fin 9 → Bool) : Nm → Prop
  | .S j => KK false j = true ∧ KK true (qi j) = true
  | .O b k => KK b k = true ∧ KK b (k + 1) = true
  | .I _ _ => False

theorem inner_inj (H : ∀ b, RowOK (row π f b)) : ∀ x y, Inner KK x → Inner KK y →
    real π f x = real π f y → x = y := by
  rintro (j | ⟨b, k⟩ | ⟨b, k⟩) (j' | ⟨b', k'⟩ | ⟨b', k'⟩) hx hy h
  · rw [f_inj H (Sum.inr.inj h)]
  · exact absurd h (by simp [real])
  · exact hy.elim
  · exact absurd h (by simp [real])
  · obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inl.inj h)
    rw [(H b).inj h]
  · exact hy.elim
  · exact hx.elim
  · exact hx.elim
  · exact hx.elim

theorem inner_ends (hadj : Adj π f KK) : ∀ x, Inner KK x → ∀ v, Inc (edg π) (real π f x) v →
    v ∈ KV π f KK := by
  rintro (j | ⟨b, k⟩ | ⟨b, k⟩) hx v hv
  · rcases inc_inr.mp hv with rfl | rfl
    · exact ⟨j, hx.1, rfl⟩
    · exact ⟨qi j, hx.2, row_qi j⟩
  · rcases inc_inl.mp hv with rfl | rfl
    · exact ⟨k, hx.1, rfl⟩
    · exact ⟨k + 1, hx.2, (hadj b k hx.1 hx.2).symm⟩
  · exact hx.elim

/-- An exterior colouring and a colouring at `K` with the same word give a Tait colouring. -/
theorem complete (H : ∀ b, RowOK (row π f b)) (hadj : Adj π f KK) {m : ℕ} {tn : Fin m → Nm}
    (hL : Lists KK tn) {w : Fin m → Fin 3} (hw : IsWord π f KK tn w) {t : Table}
    (ht : Fits KK tn w t) : Colourable π := by
  classical
  obtain ⟨c, hc, hcw⟩ := hw
  obtain ⟨ht1, ht2, ht3⟩ := ht
  obtain ⟨col, hin, hout⟩ : ∃ col : PEdge n → Fin 3,
      (∀ x, Inner KK x → col (real π f x) = t.val x) ∧
      ∀ e v, v ∉ KV π f KK → Inc (edg π) e v → col e = c e := by
    refine ⟨fun e ↦ if h : ∃ x, Inner KK x ∧ real π f x = e then t.val h.choose else c e, ?_, ?_⟩
    · intro x hx
      have h : ∃ y, Inner KK y ∧ real π f y = real π f x := ⟨x, hx, rfl⟩
      simp only [h, ↓reduceDIte]
      rw [inner_inj H _ _ h.choose_spec.1 hx h.choose_spec.2]
    · intro e v hv he
      have h : ¬ ∃ x, Inner KK x ∧ real π f x = e := by
        rintro ⟨x, hx, rfl⟩
        exact hv (inner_ends hadj x hx v he)
      simp only [h, ↓reduceDIte]
  have hterm : ∀ x, isTerm KK x = true → col (real π f x) = t.val x := by
    intro x hx
    obtain ⟨-, v, hv, hve⟩ := term_real H x hx
    obtain ⟨i, rfl⟩ := hL.all x hx
    rw [hout _ v hv hve, ht1]
    exact hcw i
  have hO : ∀ b k, KK b k = true → col (real π f (.O b k)) = t.O b k := by
    intro b k hk
    by_cases h : KK b (k + 1) = true
    · exact hin (.O b k) ⟨hk, h⟩
    · exact hterm (.O b k) (by simp [isTerm, hk, h])
  have hI : ∀ b k, KK b k = true → col (real π f (.I b k)) = t.I b k := by
    intro b k hk
    by_cases h : KK b (k - 1) = true
    · have hk' : KK b (k - 1 + 1) = true := by rwa [sub_add_cancel]
      have h1 := hadj b (k - 1) h hk'
      have h2 := ht2 b (k - 1) h hk'
      rw [sub_add_cancel] at h1 h2
      rw [h2, ← hO b (k - 1) h]
      simp only [real, ← h1, Equiv.symm_apply_apply]
    · exact hterm (.I b k) (by simp [isTerm, hk, h])
  have hS : ∀ b k, KK b k = true → col (real π f (.S (sl b k))) = t.S (sl b k) := by
    intro b k hk
    cases b
    · by_cases h : KK true (qi k) = true
      · exact hin (.S k) ⟨hk, h⟩
      · exact hterm (.S k) (by simp [isTerm, hk, h])
    · have hk' : KK true (qi (rowB9b k)) = true := by rwa [qi_rowB]
      by_cases h : KK false (rowB9b k) = true
      · exact hin (.S (rowB9b k)) ⟨h, hk'⟩
      · exact hterm (.S (rowB9b k)) (by simp [isTerm, hk', h])
  have key : ∀ v : Bool × Fin n,
      col (Sum.inl (v.1, (finRotate n).symm v.2)) ≠ col (Sum.inl v) ∧
      col (Sum.inl v) ≠ col (Sum.inr (lab π v)) ∧
      col (Sum.inl (v.1, (finRotate n).symm v.2)) ≠ col (Sum.inr (lab π v)) := by
    intro v
    by_cases hv : v ∈ KV π f KK
    · obtain ⟨b, i⟩ := v
      obtain ⟨k, hk, hki⟩ := hv
      simp only at hk hki
      subst hki
      have h := ht3 b k hk
      rw [← hO b k hk, ← hI b k hk, ← hS b k hk] at h
      rw [lab_row]
      exact h
    · have h0 : col (Sum.inl v) = c (edg π v 0) := hout _ v hv ⟨0, rfl⟩
      have h1 : col (Sum.inl (v.1, (finRotate n).symm v.2)) = c (edg π v 1) :=
        hout _ v hv ⟨1, rfl⟩
      have h2 : col (Sum.inr (lab π v)) = c (edg π v 2) := hout _ v hv ⟨2, rfl⟩
      rw [h0, h1, h2]
      exact ⟨fun h ↦ absurd (hc v hv h) (by decide), fun h ↦ absurd (hc v hv h) (by decide),
        fun h ↦ absurd (hc v hv h) (by decide)⟩
  exact ⟨col, fun v ↦ (key v).1, fun v ↦ (key v).2.1, fun v ↦ (key v).2.2⟩

end Cuts
end PfaffianPermutation
end GraphPuzzles
