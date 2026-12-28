module

public import GraphPuzzles.BergeFulkersonPermutation.QuadCode
public import GraphPuzzles.BergeFulkersonPermutation.QuadWord

@[expose] public section

/-!
# Lane Quad: the marks of the four-label trial

`marks_even`: if some active vertices `v_k` are joined by doubled edges to exterior vertices of `U`
and the others are joined to each other, the marks are the former and their partners.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

open LoopMultigraph RemovableCircuits Trav

variable {n : ℕ} {F : Frame n} {p q r s : ℕ} {up1 up2 : Bool} {f1 f2 : ℕ}

theorem active_iff (v : Bool × Fin n) :
    Active F.π (lm F p q r s) v ↔ F.num (spokeAt F.π v) ≤ 3 := by
  simp only [Active, lm]; split_ifs with h <;> simp [h]

theorem active_isH {v : Bool × Fin n} (h : Active F.π (lm F p q r s) v) :
    IsH F.π (lm F p q r s) v := (isH_iff _ _ _).2 (Or.inr (Or.inr h))

theorem spokeAt_u (k : ℕ) : spokeAt F.π (P F false k) = F.lab k := by rw [P_lab]; rfl

theorem P_v (k : ℕ) : P F true (F.fdn k) = (true, F.π (F.lab k)) := P_fd (F.lab k)

theorem spokeAt_v (k : ℕ) : spokeAt F.π (P F true (F.fdn k)) = F.lab k := by
  rw [P_v]; exact F.π.symm_apply_apply _

theorem active_u (hF : FrameApi F) {k : ℕ} (hk : k < n) :
    Active F.π (lm F p q r s) (P F false k) ↔ k ≤ 3 := by
  rw [active_iff, spokeAt_u, hF.num_lab, Nat.mod_eq_of_lt hk]

theorem active_v (hF : FrameApi F) {k : ℕ} (hk : k < n) :
    Active F.π (lm F p q r s) (P F true (F.fdn k)) ↔ k ≤ 3 := by
  rw [active_iff, spokeAt_v, hF.num_lab, Nat.mod_eq_of_lt hk]

theorem active_cases (hF : FrameApi F) {v : Bool × Fin n} (h : Active F.π (lm F p q r s) v) :
    ∃ k ≤ 3, v = P F false k ∨ v = P F true (F.fdn k) := by
  rw [active_iff] at h
  refine ⟨_, h, ?_⟩
  obtain ⟨b, x⟩ := v
  cases b
  · left; exact (P_num hF x).symm
  · right
    rw [P_v, hF.lab_num]
    exact Prod.ext rfl (F.π.apply_symm_apply x).symm

theorem u_ne (hF : FrameApi F) {j k : ℕ} (hj : j < n) (hk : k < n) (h : j ≠ k) :
    P F false j ≠ P F false k := by
  rw [P_lab, P_lab]
  intro e
  have := (hF.lab_inj j k).1 (congrArg Prod.snd e)
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
  exact h this

theorem v_ne (hF : FrameApi F) {j k : ℕ} (hj : j < n) (hk : k < n) (h : j ≠ k) :
    P F true (F.fdn j) ≠ P F true (F.fdn k) := by
  rw [P_v, P_v]
  intro e
  have := (hF.lab_inj j k).1 (F.π.injective (congrArg Prod.snd e))
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
  exact h this

theorem dAdj_symm {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {v w : Bool × Fin n}
    (h : DAdj π m v w) : DAdj π m w v := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, h1, h2.symm⟩

theorem dAdj_Eg (b : Bool) {k : ℕ} (hk : k < n) (h : rval p q r s b k = 2) :
    DAdj F.π (lm F p q r s) (P F b k) (P F b (k + 1)) :=
  ⟨_, by rw [lm_Eg b hk, h], joins_Eg b hk⟩

/-- The paths of `U`: the active vertices `u_0, u_1` and `u_2, u_3` are joined. -/
theorem u_join (h5 : 5 ≤ n) {k : ℕ} (hk : k ≤ 3) :
    ∃ k' ≤ 3, k' ≠ k ∧ DJoin F.π (lm F p q r s) (P F false k) (P F false k') := by
  have h0 := dAdj_Eg (F := F) (p := p) (q := q) (r := r) (s := s) false (k := 0) (by omega) rfl
  have h2 := dAdj_Eg (F := F) (p := p) (q := q) (r := r) (s := s) false (k := 2) (by omega) rfl
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact ⟨1, by omega, by omega, .single h0⟩
  · exact ⟨0, by omega, by omega, .single (dAdj_symm h0)⟩
  · exact ⟨3, by omega, by omega, .single h2⟩
  · exact ⟨2, by omega, by omega, .single (dAdj_symm h2)⟩

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The marks. -/
theorem marks_even (hF : FrameApi F) (h5 : 5 ≤ n) (T : Traversal F.π (lm F p q r s) W)
    (S : MarkSystem W)
    (hd : ∀ w w', w' ≠ w → DJoin F.π (lm F p q r s) (T.vert w) (T.vert w') → w' = S.partner w)
    (he : ∀ w, S.even w = true ↔ ¬ (Active F.π (lm F p q r s) (T.vert w) ↔
      Active F.π (lm F p q r s) (T.vert (S.partner w))))
    {κ : Type} (a b : κ → W) (lb E : κ → ℕ) (hlb : ∀ l, lb l ≤ 3) (hE : ∀ l, 3 < E l ∧ E l < n)
    (ha : ∀ l, T.vert (a l) = P F true (F.fdn (lb l)))
    (hb : ∀ l, T.vert (b l) = P F false (E l))
    (hj : ∀ l, DJoin F.π (lm F p q r s) (P F true (F.fdn (lb l))) (P F false (E l)))
    (rest : ∀ k ≤ 3, (∀ l, lb l ≠ k) →
      ∃ k' ≤ 3, k' ≠ k ∧ DJoin F.π (lm F p q r s) (P F true (F.fdn k)) (P F true (F.fdn k'))) :
    (∀ l, S.partner (a l) = b l) ∧ (∀ l l', a l ≠ b l') ∧
      ∀ w, S.even w = true ↔ ∃ l, w = a l ∨ w = b l := by
  have hAa : ∀ l, Active F.π (lm F p q r s) (T.vert (a l)) := fun l ↦ by
    rw [ha, active_v hF (by have := hlb l; omega)]; exact hlb l
  have hAb : ∀ l, ¬ Active F.π (lm F p q r s) (T.vert (b l)) := fun l ↦ by
    rw [hb, active_u hF (hE l).2]; have := (hE l).1; omega
  have hab : ∀ l l', a l ≠ b l' := fun l l' h ↦ hAb l' (h ▸ hAa l)
  have hp : ∀ l, S.partner (a l) = b l := fun l ↦
    (hd (a l) (b l) (hab l l).symm (by rw [ha, hb]; exact hj l)).symm
  have hA : ∀ w, Active F.π (lm F p q r s) (T.vert w) → (∃ l, w = a l) ∨
      Active F.π (lm F p q r s) (T.vert (S.partner w)) := by
    intro w hw
    have key : ∀ v v', T.vert w = v → v' ≠ v → DJoin F.π (lm F p q r s) v v' →
        Active F.π (lm F p q r s) v' → Active F.π (lm F p q r s) (T.vert (S.partner w)) := by
      rintro v v' rfl h1 h2 h3
      obtain ⟨w', rfl⟩ := T.vert_surj v' (active_isH h3)
      rwa [← hd w w' (fun e ↦ h1 (congrArg _ e)) h2]
    obtain ⟨k, hk, h | h⟩ := active_cases hF hw
    · right
      obtain ⟨k', hk', hne, hd'⟩ := u_join (F := F) (p := p) (q := q) (r := r) (s := s) h5 hk
      exact key _ _ h (u_ne hF (by omega) (by omega) hne) hd' ((active_u hF (by omega)).2 hk')
    · by_cases h' : ∃ l, lb l = k
      · obtain ⟨l, rfl⟩ := h'
        exact Or.inl ⟨l, T.vert_inj (by rw [h, ha])⟩
      · right
        obtain ⟨k', hk', hne, hd'⟩ := rest k hk (not_exists.1 h')
        exact key _ _ h (v_ne hF (by omega) (by omega) hne) hd' ((active_v hF (by omega)).2 hk')
  refine ⟨hp, hab, fun w ↦ ?_⟩
  rw [he]
  constructor
  · intro h
    by_cases h1 : Active F.π (lm F p q r s) (T.vert w)
    · rcases hA w h1 with ⟨l, hl⟩ | h2
      · exact ⟨l, Or.inl hl⟩
      · exact absurd (iff_of_true h1 h2) h
    · by_cases h2 : Active F.π (lm F p q r s) (T.vert (S.partner w))
      · rcases hA _ h2 with ⟨l, hl⟩ | h3
        · refine ⟨l, Or.inr ?_⟩
          rw [← hp, ← hl, S.partner_partner]
        · rw [S.partner_partner] at h3; exact absurd h3 h1
      · exact absurd (iff_of_false h1 h2) h
  · rintro ⟨l, rfl | rfl⟩ h
    · rw [hp] at h; exact hAb l (h.1 (hAa l))
    · rw [← hp l, S.partner_partner, hp] at h; exact hAb l (h.2 (hAa l))

/-! ### The doubled paths to the exterior -/

/-- A doubled edge of `V` followed by a spoke. -/
theorem join_ext (hF : FrameApi F) {k : ℕ} (j : Fin n) (hj : 3 < F.num j)
    (h : DAdj F.π (lm F p q r s) (P F true k) (P F true (F.fd j))) :
    DJoin F.π (lm F p q r s) (P F true k) (P F false (F.num j)) := by
  refine (Relation.ReflTransGen.single h).tail ?_
  rw [P_fd, P_num hF]
  refine ⟨.inr j, ?_, Or.inr ⟨rfl, rfl⟩⟩
  have : ¬ F.num j ≤ 3 := by omega
  simp only [lm, this, ↓reduceIte]

/-- The label after `k`, on a selected arc of at least three edges starting at `v_k`. -/
theorem join_p (C : Conf F p q r s up1 up2 f1 f2) {k : ℕ}
    (h : (F.fdn k = p ∧ p + 3 ≤ q) ∨ (F.fdn k = r ∧ r + 3 ≤ s)) :
    F.fd (F.up (F.lab k)) = F.fdn k + 1 ∧ 3 < F.p k ∧
      DJoin F.π (lm F p q r s) (P F true (F.fdn k)) (P F false (F.p k)) := by
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have e : F.fd (F.up (F.lab k)) = F.fdn k + 1 := by
    rw [C.api.fd_up]; exact Nat.mod_eq_of_lt (by unfold Frame.fdn at h; omega)
  have h3 : 3 < F.p k := by
    by_contra h3
    have h4 := (C.act (F.up (F.lab k))).1 (by unfold Frame.p at h3; omega)
    omega
  refine ⟨e, h3, join_ext C.api _ h3 ?_⟩
  rw [e]
  refine dAdj_Eg true (by omega) ?_
  simp only [rval, vval]
  split_ifs <;> omega

/-- The label before `k`, on a selected arc of at least three edges ending at `v_k`. -/
theorem join_m (C : Conf F p q r s up1 up2 f1 f2) {k c : ℕ} (hc : F.fdn k = c ∨ (F.fdn k = 0 ∧ c = n))
    (h : (c = q ∧ p + 3 ≤ q) ∨ (c = s ∧ r + 3 ≤ s)) :
    F.fd (F.dn (F.lab k)) = c - 1 ∧ 3 < F.m k ∧
      DJoin F.π (lm F p q r s) (P F true (F.fdn k)) (P F false (F.m k)) := by
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have ho1 := C.oddq
  have ho2 := C.odds
  have hlt := C.api.fd_lt (F.lab k)
  have e : F.fd (F.dn (F.lab k)) = c - 1 := by
    rw [C.api.fd_dn]
    change (F.fdn k + (n - 1)) % n = _
    rcases hc with hc | ⟨hc, hc'⟩
    · rw [hc, show c + (n - 1) = c - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
      change F.fdn k < n at hlt
      omega
    · rw [hc, hc', Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have h3 : 3 < F.m k := by
    by_contra h3
    have h4 := (C.act (F.dn (F.lab k))).1 (by unfold Frame.m at h3; omega)
    omega
  refine ⟨e, h3, join_ext C.api _ h3 ?_⟩
  rw [e]
  have h6 : P F true (F.fdn k) = P F true (c - 1 + 1) := by
    rw [show c - 1 + 1 = c by omega]
    rcases hc with hc | ⟨hc, hc'⟩
    · rw [hc]
    · rw [hc, hc', P_n]
  rw [h6]
  refine dAdj_symm (dAdj_Eg true (by omega) ?_)
  simp only [rval, vval]
  split_ifs <;> omega

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
