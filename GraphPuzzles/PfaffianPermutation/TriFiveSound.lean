module

public import GraphPuzzles.PfaffianPermutation.TriFivePlace

@[expose] public section

/-!
# The case `m = 5` of Lemma 3.1: the computation on words applies to the arrangement
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriFive

open BergeFulkersonPermutation BergeFulkersonPermutation.Cover RemovableCircuits

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin 5 → Fin n}

/-! ### Distances on `A` -/

/-- The distance from `lab f k` to the start of the interval `k + r`, `r ≤ 2`. -/
def start (f : Fin 5 → Fin n) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => len f k
  | _ => len f k + len f (k + 1)

theorem aux_12 : ∀ a : Fin 5, (a + Fin.ofNat 5 1 - a).val < (a + Fin.ofNat 5 2 - a).val := by
  decide

theorem aux_23 : ∀ a : Fin 5, (a + Fin.ofNat 5 2 - a).val < (a + Fin.ofNat 5 3 - a).val := by
  decide

theorem Frame.off_two (F : Frame π f) (k : ℕ) :
    off (lab f k) (lab f (k + 2)) = len f k + len f (k + 1) := by
  have h := (row_lt F.reads.1 (Fin.ofNat 5 k) (Fin.ofNat 5 (k + 1)) (Fin.ofNat 5 (k + 2))).2
    (by rw [ofNat_add, ofNat_add]; exact aux_12 _)
  have e := off_base (lab f k) (lab f (k + 1)) (lab f (k + 2))
  change off (lab f k) (lab f (k + 1)) < off (lab f k) (lab f (k + 2)) at h
  simp only [h.le, ↓reduceIte] at e
  change _ = off (lab f k) (lab f (k + 1)) + off (lab f (k + 1)) (lab f (k + 2))
  omega

theorem Frame.off_three (F : Frame π f) (k : ℕ) :
    off (lab f k) (lab f (k + 3)) = len f k + len f (k + 1) + len f (k + 2) := by
  have h := (row_lt F.reads.1 (Fin.ofNat 5 k) (Fin.ofNat 5 (k + 2)) (Fin.ofNat 5 (k + 3))).2
    (by rw [ofNat_add, ofNat_add]; exact aux_23 _)
  have e := off_base (lab f k) (lab f (k + 2)) (lab f (k + 3))
  change off (lab f k) (lab f (k + 2)) < off (lab f k) (lab f (k + 3)) at h
  simp only [h.le, ↓reduceIte] at e
  have := F.off_two k
  have e' : len f (k + 2) = off (lab f (k + 2)) (lab f (k + 3)) := rfl
  omega

theorem off_sh_add (r i : Fin n) {h : ℕ} (hh : off r i + h < n) :
    off r (sh i h) = off r i + h := by
  conv_lhs => rw [← sh_off r i, sh_sh]
  exact off_sh _ hh

theorem Frame.off_place (F : Frame π f) (k : ℕ) {r h : ℕ} (hr : r ≤ 2) (hh : h ≤ len f (k + r)) :
    off (lab f k) (sh (lab f (k + r)) h) = start f k r + h := by
  have h2 := F.off_two k
  have h3 := F.off_three k
  have b := off_lt (lab f k) (lab f (k + 3))
  have b1 : off (lab f k) (lab f (k + 1)) = len f k := rfl
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · rw [Nat.add_zero] at hh ⊢
    rw [off_sh_add _ _ (by rw [off_self]; omega), off_self]; rfl
  · rw [off_sh_add _ _ (by omega), b1]; rfl
  · rw [off_sh_add _ _ (by omega), h2]; rfl

theorem start_step (k : ℕ) {r s : ℕ} (hs : s ≤ 2) (h : r < s) :
    start f k r + len f (k + r) ≤ start f k s := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨ (r = 1 ∧ s = 2) := by omega
  all_goals simp only [start, Nat.add_zero]; omega

/-! ### The Boolean functions -/

theorem get_lt {W : List (List ℕ)} {r h : ℕ} (g : get W r h ≠ 0) : h < (W.getD r []).length := by
  by_contra c
  exact g (by rw [get, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)

theorem get_lt' {W : List (List ℕ)} {r h : ℕ} (g : get W r h ≠ 0) : r < W.length := by
  by_contra c
  have := get_lt g
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at this
  exact absurd this (Nat.not_lt_zero _)

theorem next_spec {W : List (List ℕ)} {r h r' h' : ℕ} (e : next W r h r' h' = true) :
    get W r h ≠ 0 ∧ get W r' h' ≠ 0 ∧ r + get W r h = r' + get W r' h' ∧
      (r < r' ∨ r = r' ∧ h < h') ∧
      ∀ s t, get W s t ≠ 0 → s + get W s t = r + get W r h → (r < s ∨ r = s ∧ h < t) →
        ¬ (s < r' ∨ s = r' ∧ t < h') := by
  simp only [next, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true', ← Bool.not_eq_true, not_and] at e
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := e
  refine ⟨e1, e2, e3, e4, fun s t g h1 h2 h3 ↦ ?_⟩
  exact e5 s (by omega) t (get_lt g) ⟨h1, h2⟩ h3

theorem letter_range (k h : ℕ) : 1 ≤ letter π f k h ∧ letter π f k h ≤ 3 := by
  unfold letter; split_ifs <;> omega

theorem soundStatement : SoundStatement := by
  intro n π f F k0 hk0 W hW r h r' h' e
  obtain ⟨g1, g2, e3, e4, e5⟩ := next_spec e
  obtain ⟨p1, p2, p3⟩ := hW.1 r h g1
  obtain ⟨q1, q2, q3⟩ := hW.1 r' h' g2
  have P := placeStatement n π f F
  have lp := letter_range (π := π) (f := f) (k0 + r) h
  have lq := letter_range (π := π) (f := f) (k0 + r') h'
  have r'W := get_lt' g2
  -- the interval of `B` has the number `k + 3`
  obtain ⟨k, hk⟩ : ∃ k, k + 3 = k0 + r + get W r h := ⟨k0 + r + get W r h - 3, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, k0 + r = k + a := ⟨3 - get W r h, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, k0 + r' = k + b := ⟨3 - get W r' h', by omega⟩
  have hx := P.1 (k0 + r) h p1
  have hy := P.1 (k0 + r') h' q1
  rw [← p2, ← hk] at hx
  rw [← q2, show k0 + r' + get W r' h' = k + 3 by omega] at hy
  rw [ha] at hx p1 p2 ⊢
  rw [hb] at hy q1 q2 ⊢
  have ox := F.off_place k (r := a) (h := h) (by omega) p1
  have oy := F.off_place k (r := b) (h := h') (by omega) q1
  -- a letter other than `1` is not the last one
  have hlast : a < b → h < len f (k + a) := fun hab ↦ by
    rcases Nat.lt_or_ge h (len f (k + a)) with c | c
    · exact c
    · have p4 := (P.2.2.2 (k + a)).2
      rw [show len f (k + a) = h by omega] at p4
      omega
  apply orderStatement n π f F k _ _ hx hy
  · rw [ox, oy]
    rcases e4 with c | ⟨c, d⟩
    · have := hlast (by omega)
      have := start_step (f := f) k (r := a) (s := b) (by omega) (by omega)
      omega
    · obtain rfl : a = b := by omega
      omega
  · intro z hz z1 z2
    obtain ⟨c, t, c2, ht, rfl, hc⟩ := P.2.1 k z hz
    rw [F.off_place k c2 ht] at z1 z2
    rw [ox] at z1
    rw [oy] at z2
    have hac : a ≤ c := by
      by_contra i
      have := start_step (f := f) k (r := c) (s := a) (by omega) (by omega)
      omega
    have hcb : c ≤ b := by
      by_contra i
      have := start_step (f := f) k (r := b) (s := c) (by omega) (by omega)
      omega
    have l1 : a < c ∨ a = c ∧ h < t := by
      rcases Nat.lt_or_ge a c with i | i
      · exact Or.inl i
      · obtain rfl : a = c := by omega
        exact Or.inr ⟨rfl, by omega⟩
    have l2 : c < b ∨ c = b ∧ t < h' := by
      rcases Nat.lt_or_ge c b with i | i
      · exact Or.inl i
      · obtain rfl : c = b := by omega
        exact Or.inr ⟨rfl, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, k0 + s = k + c := ⟨r + (c - a), by omega⟩
    have gs : get W s t ≠ 0 := by
      rcases l2 with i | ⟨i, j⟩
      · exact hW.2 s t (by omega) (by rw [hs]; exact ht)
      · obtain rfl : s = r' := by omega
        exact q3 t j
    have es := (hW.1 s t gs).2.1
    rw [hs] at es
    exact e5 s t gs (by omega) (by omega) (by omega)

/-! ### Alternating squares -/

/-- The places of a label. -/
theorem places_spec {k : ℕ} {W : List (List ℕ)} (hW : Fits π f k W) {r h : ℕ}
    (g : get W r h ≠ 0) {p : ℕ × ℕ} (hp : p ∈ places W r h) (gp : get W p.1 p.2 ≠ 0) :
    sh (lab f (k + p.1)) p.2 = sh (lab f (k + r)) h := by
  simp only [places, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · rfl
  · split_ifs at hp with c
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
      obtain rfl := List.mem_singleton.1 hp
      have h1 := (hW.1 r h g).1
      have : h = len f (k + r) := by
        by_contra i
        exact hW.2 r (h + 1) c.2 (by omega) c.1
      rw [this, sh_len, sh_zero]
      rfl
    · exact absurd hp List.not_mem_nil
  · split_ifs at hp with c
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
      obtain rfl := List.mem_singleton.1 hp
      obtain ⟨rfl, c2⟩ := c
      have h1 := (hW.1 _ _ gp).1
      have h2 := get_lt (hW.2 (r - 1) (len f (k + (r - 1)))
        (by have := get_lt' g; omega) le_rfl)
      simp only at h1 ⊢
      rw [show (W.getD (r - 1) []).length - 1 = len f (k + (r - 1)) by omega, sh_len, sh_zero]
      exact lab_congr (by omega)
    · exact absurd hp List.not_mem_nil

theorem link_symm {a b : Fin n} (h : Link a b) : Link b a := h.symm

theorem near_link (F : Frame π f) {k : ℕ} (hk : 3 ≤ k) {W : List (List ℕ)} (hW : Fits π f k W)
    {r h r' h' : ℕ} (g : get W r h ≠ 0) (g' : get W r' h' ≠ 0) (e : near W r h r' h' = true) :
    Link (π (sh (lab f (k + r)) h)) (π (sh (lab f (k + r')) h')) := by
  simp only [near, List.any_eq_true, Bool.or_eq_true] at e
  obtain ⟨p, hp, q, hq, e | e⟩ := e
  · have s := next_spec e
    rw [← places_spec hW g hp s.1, ← places_spec hW g' hq s.2.1]
    exact soundStatement n π f F k hk W hW _ _ _ _ e
  · have s := next_spec e
    rw [← places_spec hW g hp s.2.1, ← places_spec hW g' hq s.1]
    exact link_symm (soundStatement n π f F k hk W hW _ _ _ _ e)

theorem link_step (x : Fin n) (h : ℕ) : Link (sh x h) (sh x (h + 1)) := by
  left
  rw [finRotate_eq_sh, sh_sh]

/-- There is no common link. -/
theorem Frame.no_common (F : Frame π f) {x y : Fin n} (h1 : Link x y) : ¬ Link (π x) (π y) := by
  rintro h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact (F.noLink x).1 h2.symm
  · exact (F.noLink x).2 h2
  · exact (F.noLink y).2 h2
  · exact (F.noLink y).1 h2.symm

theorem link_ne (hn : 1 < n) {x y : Fin n} (h : Link x y) : x ≠ y := by
  have key : ∀ z : Fin n, finRotate n z ≠ z := fun z e ↦ by
    have := off_sh z hn
    rw [← finRotate_eq_sh, e, off_self] at this
    omega
  rintro rfl
  exact h.elim (key x) (key x)

theorem Frame.one_lt (F : Frame π f) : 1 < n := by
  have := F.len_pos 0
  have := len_lt (f := f) 0
  omega

/-- Four labels with the links of an alternating square are distinct. -/
theorem Frame.altSquare (F : Frame π f) {w0 w1 w2 w3 : Fin n} (h1 : Link w0 w1) (h2 : Link w2 w3)
    (h3 : Link (π w1) (π w2)) (h4 : Link (π w3) (π w0)) : AltSquare π := by
  have a := link_ne F.one_lt h1
  have b := link_ne F.one_lt h2
  have c : w1 ≠ w2 := fun e ↦ link_ne F.one_lt h3 (by rw [e])
  have d : w0 ≠ w3 := fun e ↦ link_ne F.one_lt h4 (by rw [e])
  refine ⟨w0, w1, w2, w3, a, ?_, d, c, ?_, b, h1, h2, h3, h4⟩
  · rintro rfl
    exact F.no_common h1 (link_symm h3)
  · rintro rfl
    exact F.no_common h1 (link_symm h4)

/-- A square found by the computation is an alternating square of the arrangement. -/
theorem Frame.square_of (F : Frame π f) {k : ℕ} (hk : 3 ≤ k) {W : List (List ℕ)}
    (hW : Fits π f k W) (e : anySq W = true) : AltSquare π := by
  simp only [anySq, List.any_eq_true] at e
  obtain ⟨r, -, h, -, r', -, h', -, e⟩ := e
  simp only [sq, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at e
  obtain ⟨⟨g1, g2⟩, e⟩ := e
  have g1' := (hW.1 _ _ g1).2.2 h (by omega)
  have g2' := (hW.1 _ _ g2).2.2 h' (by omega)
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact F.altSquare (link_step (lab f (k + r)) h) (link_symm (link_step (lab f (k + r')) h'))
      (near_link F hk hW g1 g2 e2) (link_symm (near_link F hk hW g1' g2' e1))
  · exact F.altSquare (link_step (lab f (k + r)) h) (link_step (lab f (k + r')) h')
      (near_link F hk hW g1 g2' e1) (link_symm (near_link F hk hW g1' g2 e2))

end TriFive
end PfaffianPermutation
end GraphPuzzles
