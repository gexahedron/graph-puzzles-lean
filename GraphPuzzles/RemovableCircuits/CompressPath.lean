module

public import GraphPuzzles.RemovableCircuits.CompressTrack

@[expose] public section

/-!
# Compression of segments: paths and colourings along one circuit

* `Track.emb_link`, `Track.ex_to_emb`: expansion of a link of the compressed circuit.
* `Track.path_colour`: a retained light link whose ends have different colours contains a
  bichromatic link or passes a bichromatic private site.
* `COrd.comp_none`, `COrd.comp_split_link`, `COrd.comp_split_heavy`, `COrd.comp_of_eq`: colourings
  of the complementary segment.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Compress

namespace COrd

variable {S : Type} {p : S × Bool → S × Bool} {N : ℕ} (O : COrd p N)

theorem p_out (s : S) : ∃ k, p (s, !O.inn s) = (k, O.inn k) := by
  have e := O.site_pos s
  rcases Nat.lt_or_ge (O.pos s) N with h0 | h0
  · have := O.step _ h0
    rw [e] at this
    exact ⟨_, this⟩
  · have := O.last
    rw [O.site_eq (le_antisymm (O.pos_le s) h0)] at this
    exact ⟨_, this⟩

theorem p_in (s : S) : ∃ k, p (s, O.inn s) = (k, !O.inn k) := by
  rcases Nat.eq_zero_or_pos (O.pos s) with h0 | h0
  · have := O.first
    rw [O.site_eq h0] at this
    exact ⟨_, this⟩
  · have hl := O.pos_le s
    have := O.back (O.pos s - 1) (by omega)
    rw [Nat.sub_add_cancel h0, O.site_pos] at this
    exact ⟨_, this⟩

/-- Every link has a leaving slot. -/
theorem slot_or (y : S × Bool) : ∃ k, y = (k, !O.inn k) ∨ p y = (k, !O.inn k) := by
  rcases O.slot_cases y with h | h
  · obtain ⟨k, hk⟩ := O.p_in y.1
    exact ⟨k, Or.inr (by rw [h]; exact hk)⟩
  · exact ⟨y.1, Or.inl h⟩

theorem out_unique {s t : S} (h : (t, !O.inn t) = (s, !O.inn s) ∨ (t, !O.inn t) = p (s, !O.inn s)) :
    t = s := by
  rcases h with h | h
  · exact congrArg Prod.fst h
  · obtain ⟨k, hk⟩ := O.p_out s
    rw [hk] at h
    have h1 : t = k := congrArg Prod.fst h
    subst h1
    simp at h

theorem heavy_out (c : S × Bool → Bool) (s : S) (h : c (s, true) = c (s, false)) :
    c (s, !O.inn s) = c (s, O.inn s) := by
  cases O.inn s <;> simp [h]

theorem slot_all (c : S × Bool → Bool) (s : S) (r : Bool) (h1 : c (s, O.inn s) = r)
    (h2 : c (s, !O.inn s) = r) (b : Bool) : c (s, b) = r := by
  cases b <;> cases h : O.inn s <;> rw [h] at h1 h2 <;> simp_all

section comp

variable (c : S × Bool → Bool) (pw : ℕ) (hw : pw ≤ N)
include hw

theorem comp_split_link (i : ℕ) (hi : pw ≤ i) (hN : i ≤ N)
    (hH : ∀ s, pw < O.pos s → c (s, true) = c (s, false))
    (hL : ∀ j, pw ≤ j → j ≤ N → j ≠ i →
      c (p (O.site j, !O.inn (O.site j))) = c (O.site j, !O.inn (O.site j))) :
    c (O.site i, !O.inn (O.site i)) = c (O.site pw, !O.inn (O.site pw)) ∧
      c (p (O.site i, !O.inn (O.site i))) = c (O.site 0, O.inn (O.site 0)) := by
  have hH' : ∀ j, pw < j → j ≤ N →
      c (O.site j, !O.inn (O.site j)) = c (O.site j, O.inn (O.site j)) := fun j h1 h2 ↦
    O.heavy_out c _ (hH _ (by rwa [O.pos_site j h2]))
  refine ⟨O.fwd c pw i hi hN (fun j h1 h2 ↦ hH' j h1 (by omega)) fun j h1 h2 ↦ ?_, ?_⟩
  · rw [← O.step j (by omega)]
    exact hL j h1 (by omega) (by omega)
  · rcases Nat.lt_or_ge i N with h | h
    · rw [O.step i h, ← hH' (i + 1) (by omega) (by omega)]
      refine O.bwd c (N - (i + 1)) (i + 1) (by omega) (fun j h1 h2 ↦ hH' j (by omega) h2)
        (fun j h1 h2 ↦ ?_) ?_
      · rw [← O.step j (by omega)]
        exact hL j (by omega) (by omega) (by omega)
      · rw [← O.last]
        exact hL N hw le_rfl (by omega)
    · obtain rfl : i = N := le_antisymm hN h
      rw [O.last]

theorem comp_split_heavy (s : S) (hs : pw < O.pos s)
    (hH : ∀ t, pw < O.pos t → t ≠ s → c (t, true) = c (t, false))
    (hL : ∀ j, pw ≤ j → j ≤ N →
      c (p (O.site j, !O.inn (O.site j))) = c (O.site j, !O.inn (O.site j))) :
    c (s, O.inn s) = c (O.site pw, !O.inn (O.site pw)) ∧
      c (s, !O.inn s) = c (O.site 0, O.inn (O.site 0)) := by
  have hl := O.pos_le s
  have hH' : ∀ j, pw < j → j ≤ N → j ≠ O.pos s →
      c (O.site j, !O.inn (O.site j)) = c (O.site j, O.inn (O.site j)) := fun j h1 h2 h3 ↦
    O.heavy_out c _ (hH _ (by rwa [O.pos_site j h2]) fun h ↦ h3 (by rw [← h, O.pos_site j h2]))
  constructor
  · have h1 := O.fwd c pw (O.pos s - 1) (by omega) (by omega)
      (fun j h1 h2 ↦ hH' j h1 (by omega) (by omega)) (fun j h1 h2 ↦ by
        rw [← O.step j (by omega)]
        exact hL j h1 (by omega))
    have h2 := hL (O.pos s - 1) (by omega) (by omega)
    rw [O.step _ (by omega), Nat.sub_add_cancel (by omega), O.site_pos] at h2
    rw [h2, h1]
  · have := O.bwd c (N - O.pos s) (O.pos s) (by omega)
      (fun j h1 h2 ↦ hH' j (by omega) h2 (by omega)) (fun j h1 h2 ↦ by
        rw [← O.step j (by omega)]
        exact hL j (by omega) (by omega)) (by rw [← O.last]; exact hL N hw le_rfl)
    rwa [O.site_pos] at this

/-- Without bichromatic edges the complementary segment has one colour. -/
theorem comp_none (hH : ∀ s, pw < O.pos s → c (s, true) = c (s, false))
    (hL : ∀ j, pw ≤ j → j ≤ N →
      c (p (O.site j, !O.inn (O.site j))) = c (O.site j, !O.inn (O.site j))) :
    c (O.site 0, O.inn (O.site 0)) = c (O.site pw, !O.inn (O.site pw)) ∧
      ∀ s, pw < O.pos s → ∀ b, c (s, b) = c (O.site pw, !O.inn (O.site pw)) := by
  constructor
  · rw [← (O.comp_split_link c pw hw N hw le_rfl hH fun j h1 h2 _ ↦ hL j h1 h2).2,
      ← (O.comp_split_link c pw hw N hw le_rfl hH fun j h1 h2 _ ↦ hL j h1 h2).1]
    exact hL N hw le_rfl
  · intro s hs
    have h1 := (O.comp_split_heavy c pw hw s hs (fun t h _ ↦ hH t h) hL).1
    exact O.slot_all c s _ h1 (by rw [O.heavy_out c s (hH s hs), h1])

/-- With equal colours at its ends and at most one bichromatic edge the complementary segment has
one colour. -/
theorem comp_of_eq (hv : c (O.site 0, O.inn (O.site 0)) = c (O.site pw, !O.inn (O.site pw)))
    (hh : ∀ s t, c (s, true) ≠ c (s, false) → c (t, true) ≠ c (t, false) → t = s)
    (hl : ∀ i j, i ≤ N → j ≤ N →
      c (p (O.site i, !O.inn (O.site i))) ≠ c (O.site i, !O.inn (O.site i)) →
      c (p (O.site j, !O.inn (O.site j))) ≠ c (O.site j, !O.inn (O.site j)) → pw ≤ i → pw ≤ j →
      j = i)
    (hx : ∀ s i, i ≤ N → pw ≤ i → c (s, true) ≠ c (s, false) →
      c (p (O.site i, !O.inn (O.site i))) = c (O.site i, !O.inn (O.site i))) :
    ∀ s, pw < O.pos s → ∀ b, c (s, b) = c (O.site pw, !O.inn (O.site pw)) := by
  refine (O.comp_none c pw hw ?_ ?_).2
  · intro s hs
    by_contra hb
    have := O.comp_split_heavy c pw hw s hs
      (fun t _ hne ↦ by by_contra h; exact hne (hh s t hb h)) (fun j h1 h2 ↦ hx s j h2 h1 hb)
    have h3 := O.slot_all c s _ this.1 (this.2.trans hv)
    exact hb (by rw [h3, h3])
  · intro i h1 h2
    by_contra hb
    have := O.comp_split_link c pw hw i h1 h2
      (fun s _ ↦ by by_contra h; exact hb (hx s i h2 h1 h))
      (fun j h3 h4 h5 ↦ by by_contra h; exact h5 (hl i j h2 h4 hb h h1 h3))
    exact hb (by rw [this.1, this.2, hv])

end comp

end COrd

namespace Track

variable {S S' : Type} {p : S × Bool → S × Bool} {p' : S' × Bool → S' × Bool} {N n : ℕ}
  {O : COrd p N} {O' : COrd p' n} {φ : S' → S} {ε : S' → Bool} {pw : ℕ}
  (T : Track O O' φ ε pw) (d' : S' × Bool → Bool)
include T

theorem ex_reach (E : S × Bool → S × Bool → Prop) (hr : ∀ x, E x x)
    (ht : ∀ x y z, E x y → E y z → E x z)
    (hL : ∀ x, ex O O' φ pw d' x = true → E x (p x)) (hF : ∀ x, E x (flipSlot x))
    (i : ℕ) (hi : i < pw) (h : d' (fl O O' φ i, !O'.inn (fl O O' φ i)) = true) :
    E (φ (fl O O' φ i), !O.inn (φ (fl O O' φ i))) (O.site i, !O.inn (O.site i)) := by
  have hN := T.pw_le
  refine T.reach E hr ht _ (fun j hj hk ↦ ?_) (fun j hj hk _ ↦ hF _) i hi rfl
  rw [← O.step j (by omega)]
  refine hL _ ?_
  rw [ex_out, O.pos_site j (by omega), bit, hk, h]
  simp; omega

theorem ex_to_emb (E : S × Bool → S × Bool → Prop) (hr : ∀ x, E x x)
    (ht : ∀ x y z, E x y → E y z → E x z)
    (hL : ∀ x, ex O O' φ pw d' x = true → E x (p x)) (hF : ∀ x, E x (flipSlot x))
    (hroot : ∀ y, d' y = true → O'.pos y.1 ≠ 0) (x : S × Bool)
    (hx : ex O O' φ pw d' x = true) : ∃ y, d' y = true ∧ E (emb φ ε y) x := by
  have hN := T.pw_le
  have main : ∀ i, bit O O' φ pw d' i = true →
      ∃ y, d' y = true ∧ E (emb φ ε y) (O.site i, !O.inn (O.site i)) := by
    intro i hi
    simp only [bit, Bool.and_eq_true, decide_eq_true_eq] at hi
    refine ⟨_, hi.2, ?_⟩
    rw [T.emb_out _ (hroot _ hi.2)]
    exact T.ex_reach d' E hr ht hL hF i hi.1 hi.2
  rcases O.slot_cases x with h | h
  · rcases Nat.eq_zero_or_pos (O.pos x.1) with h0 | h0
    · rw [h, ex_in_zero d' _ h0] at hx
      exact absurd hx (by simp)
    · obtain ⟨i, hi⟩ : ∃ i, O.pos x.1 = i + 1 := ⟨O.pos x.1 - 1, by omega⟩
      have hl := O.pos_le x.1
      rw [h, ex_in d' _ i hi] at hx
      obtain ⟨y, h1, h2⟩ := main i hx
      refine ⟨y, h1, ht _ _ _ h2 ?_⟩
      have := hL (O.site i, !O.inn (O.site i)) (by rw [ex_out, O.pos_site i (by omega), hx])
      rwa [O.step i (by omega), O.site_eq hi, ← h] at this
  · rw [h, ex_out] at hx
    obtain ⟨y, h1, h2⟩ := main _ hx
    rw [O.site_pos, ← h] at h2
    exact ⟨y, h1, h2⟩

theorem emb_link (E : S × Bool → S × Bool → Prop) (hr : ∀ x, E x x)
    (ht : ∀ x y z, E x y → E y z → E x z) (hsy : ∀ x y, E x y → E y x)
    (hL : ∀ x, ex O O' φ pw d' x = true → E x (p x)) (hF : ∀ x, E x (flipSlot x))
    (hs : ∀ y, d' (p' y) = d' y)
    (hroot : ∀ y, d' y = true → O'.pos y.1 ≠ 0) (y : S' × Bool)
    (hy : d' y = true) : E (emb φ ε y) (emb φ ε (p' y)) := by
  have hN := T.pw_le
  have main : ∀ l, O'.pos l ≠ 0 → d' (l, O'.inn l) = true →
      E (emb φ ε (l, O'.inn l)) (emb φ ε (p' (l, O'.inn l))) := by
    intro l h0 hd
    have hp := T.pos_pos h0
    have hlt := T.lt l
    obtain ⟨i, hi⟩ : ∃ i, O.pos (φ l) = i + 1 := ⟨O.pos (φ l) - 1, by omega⟩
    have h2 := (T.link_pred i l hi).2
    have hd2 : d' (fl O O' φ i, !O'.inn (fl O O' φ i)) = true := by rw [← h2, hs, hd]
    rw [h2, T.emb_in _ h0, T.emb_out _ (hroot _ hd2)]
    refine hsy _ _ (ht _ _ _ (T.ex_reach d' E hr ht hL hF i (by omega) hd2) ?_)
    have hi' : i < pw := by omega
    have := hL (O.site i, !O.inn (O.site i)) (by
      rw [ex_out, O.pos_site i (by omega), bit, hd2]; simp [hi'])
    rwa [O.step i (by omega), O.site_eq hi] at this
  rcases O'.slot_cases y with h | h
  · rw [h] at hy ⊢
    exact main _ (hroot (y.1, O'.inn y.1) hy) hy
  · obtain ⟨k, hk⟩ := O'.p_out y.1
    rw [← h] at hk
    have h3 : d' (k, O'.inn k) = true := by rw [← hk, hs, hy]
    have := main k (hroot _ h3) h3
    rw [← hk, O'.invol] at this
    exact hsy _ _ this

/-- A bichromatic link of the compressed circuit outside `d'` contains a bichromatic link outside
its expansion or passes a bichromatic private site. -/
theorem path_colour (c : S × Bool → Bool) (c' : S' × Bool → Bool)
    (hc : ∀ y : S' × Bool, O'.pos y.1 ≠ 0 → c' y = c (emb φ ε y))
    (hA : c' (O'.site 0, !O'.inn (O'.site 0)) = c (O.site 0, !O.inn (O.site 0)))
    (hB : c' (O'.site 0, O'.inn (O'.site 0)) = c (O.site pw, O.inn (O.site pw)))
    (hpr : ∀ x, 0 < O.pos x → O.pos x < pw → (∀ l, φ l ≠ x) → c (x, true) = c (x, false))
    (k : S') (hk : d' (k, !O'.inn k) = false)
    (hb : c' (p' (k, !O'.inn k)) ≠ c' (k, !O'.inn k)) :
    ∃ i, i < pw ∧ fl O O' φ i = k ∧ ex O O' φ pw d' (O.site i, !O.inn (O.site i)) = false ∧
      c (p (O.site i, !O.inn (O.site i))) ≠ c (O.site i, !O.inn (O.site i)) := by
  have hN := T.pw_le
  by_contra hcon
  have good : ∀ i, i < pw → fl O O' φ i = k →
      c (O.site (i + 1), O.inn (O.site (i + 1))) = c (O.site i, !O.inn (O.site i)) := by
    intro i hi hf
    by_contra h
    refine hcon ⟨i, hi, hf, ?_, ?_⟩
    · rw [ex_out, O.pos_site i (by omega), bit, hf, hk, Bool.and_false]
    · rwa [O.step i (by omega)]
  have hE := T.reach (fun x y ↦ c x = c y) (fun _ ↦ rfl) (fun _ _ _ ↦ Eq.trans) k
    (fun i hi hf ↦ (good i (by omega) hf).symm)
    (fun i hi hf hl ↦ by
      have h1 := O.pos_site (i + 1) (by omega)
      exact (O.heavy_out c _ (hpr _ (by omega) (by omega) hl)).symm)
  have hstart : c' (k, !O'.inn k) = c (φ k, !O.inn (φ k)) := by
    by_cases h0 : O'.pos k = 0
    · have e := O'.site_eq h0
      have e2 := O.site_eq T.zero
      rw [e] at hA e2
      rw [hA, e2]
    · rw [hc _ h0, T.emb_out _ h0]
  apply hb
  rw [hstart]
  rcases Nat.lt_or_ge (O'.pos k) n with h | h
  · have e := O'.pos_site (O'.pos k + 1) (by omega)
    have h1 := O'.step _ h
    rw [O'.site_pos] at h1
    rw [h1]
    generalize O'.site (O'.pos k + 1) = l at e h1
    have hl0 : O'.pos l ≠ 0 := by omega
    have hp := T.pos_pos hl0
    have hlt := T.lt l
    obtain ⟨i, hi⟩ : ∃ i, O.pos (φ l) = i + 1 := ⟨O.pos (φ l) - 1, by omega⟩
    have h2 := T.fl_pred i l hi
    have h3 : fl O O' φ i = k := O'.pos_inj (by omega)
    rw [hc _ hl0, T.emb_in _ hl0, hE i (by omega) h3, ← good i (by omega) h3, O.site_eq hi]
  · have hkn : O'.pos k = n := le_antisymm (O'.pos_le k) h
    have hpw := T.lt k
    have h3 : fl O O' φ (pw - 1) = k := O'.pos_inj (by rw [T.fl_end, hkn])
    have h4 := T.link_end
    rw [h3] at h4
    have h5 := good (pw - 1) (by omega) h3
    rw [Nat.sub_add_cancel (by omega)] at h5
    rw [h4, hB, hE (pw - 1) (by omega) h3, h5]

end Track

end Compress
end RemovableCircuits
end GraphPuzzles
