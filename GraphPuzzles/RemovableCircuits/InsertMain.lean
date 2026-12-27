module

public import GraphPuzzles.RemovableCircuits.InsertEnum

@[expose] public section

/-!
# The insertion of a chord between opposite marked links

The contract theorem of the lane `insert`: `Insert.insertStatement`.

A success that avoids the new chord is a set `O` of old links.  The rim edges of their expansions
and the spokes at which exactly one colour is used form an even edge set of the model display.
A colouring that breaks at most one retained edge is constant on the two outer parts, hence
induces a colouring of the diagram with the new chord with at most one broken retained edge.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Insert

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ} {i t k : ℕ}
  {pos : Fin (2 * k) → Bool × Fin n} {c : Chords k} {p q : Fin (2 * k)}

/-- The edge of the model display is one of the edges that correspond to an edge of the diagram
with the new chord. -/
def Charge (π : Equiv.Perm (Fin n)) (s : Fin n) (i : ℕ) (pos : Fin (2 * k) → Bool × Fin n)
    (c : Chords k) (p q : Fin (2 * k)) : Ed k → PermEdge n → Prop
  | .chord a, e => e = Sum.inr (lab π (pos (c (a, false))))
  | .root, e => e = Sum.inr s
  | .link m, e => m ≠ p ∧ m ≠ q ∧ ∃ z, IsEnd pos m z ∧ e = Sum.inl (re π s (col i m) z)
  | .half false false, e => e = Sum.inl (re π s (col i p) (pos p))
  | .half false true, e => e = Sum.inl (re π s (col i p) (pos (finRotate _ p)))
  | .half true false, e => e = Sum.inl (re π s (col i q) (pos q))
  | .half true true, e => e = Sum.inl (re π s (col i q) (pos (finRotate _ q)))

theorem lab_eq {x y : Bool × Fin n} (h : lab π x = lab π y) : y = x ∨ y = across π x := by
  rcases x with ⟨b, u⟩
  rcases y with ⟨b', u'⟩
  cases b <;> cases b' <;> simp_all [lab, across, Equiv.eq_symm_apply, Equiv.symm_apply_eq]

theorem chord_unique (hE : IsEnum π s lev i pos) (hdiag : IsDiagram π pos c) {a a' : Fin k}
    (h : lab π (pos (c (a, false))) = lab π (pos (c (a', false)))) : a = a' := by
  rcases lab_eq h with h | h
  · exact (congrArg Prod.fst (c.injective (hE.inj h))).symm
  · rw [← hdiag a] at h
    exact absurd (congrArg Prod.snd (c.injective (hE.inj h))) Bool.false_ne_true

/-- The rim part of a charge: the link and one of its ends. -/
theorem charge_rim {E : Ed k} {x : Bool × Fin n} (h : Charge π s i pos c p q E (Sum.inl x)) :
    ∃ m z, IsEnd pos m z ∧ x = re π s (col i m) z ∧
      ((E = .link m ∧ m ≠ p ∧ m ≠ q) ∨ ∃ w b, E = .half w b ∧ m = (if w then q else p) ∧
        z = if b then pos (finRotate _ m) else pos m) := by
  rcases E with a | _ | m | ⟨w, b⟩
  · exact absurd h (by simp [Charge])
  · exact absurd h (by simp [Charge])
  · obtain ⟨h1, h2, z, hz, h3⟩ := h
    exact ⟨m, z, hz, Sum.inl.inj h3, .inl ⟨rfl, h1, h2⟩⟩
  · cases w <;> cases b <;> have h3 := Sum.inl.inj h
    · exact ⟨p, _, .inl rfl, h3, .inr ⟨_, _, rfl, rfl, rfl⟩⟩
    · exact ⟨p, _, .inr rfl, h3, .inr ⟨_, _, rfl, rfl, rfl⟩⟩
    · exact ⟨q, _, .inl rfl, h3, .inr ⟨_, _, rfl, rfl, rfl⟩⟩
    · exact ⟨q, _, .inr rfl, h3, .inr ⟨_, _, rfl, rfl, rfl⟩⟩

/-- Different edges of the diagram correspond to different edges of the display. -/
theorem charge_unique (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos)
    (hdiag : IsDiagram π pos c) (hpq : p ≠ q) (hp : Mk π s lev i (col i p) (pos p))
    (hq : Mk π s lev i (col i q) (pos q)) {E E' : Ed k} {e : PermEdge n}
    (h : Charge π s i pos c p q E e) (h' : Charge π s i pos c p q E' e) : E = E' := by
  rcases e with x | j
  · obtain ⟨m, z, hz, h1, h2⟩ := charge_rim h
    obtain ⟨m', z', hz', h1', h2'⟩ := charge_rim h'
    have hm := re_unique hodd hn hE hz hz' (h1.symm.trans h1')
    subst hm
    rcases h2 with ⟨rfl, h3, h4⟩ | ⟨w, b, rfl, h3, h4⟩ <;>
      rcases h2' with ⟨rfl, h3', h4'⟩ | ⟨w', b', rfl, h3', h4'⟩
    · rfl
    · cases w'
      · exact absurd h3' h3
      · exact absurd h3' h4
    · cases w
      · exact absurd h3 h3'
      · exact absurd h3 h4'
    · have hw : w = w' := by
        cases w <;> cases w'
        · rfl
        · exact absurd (h3.symm.trans h3') hpq
        · exact absurd (h3'.symm.trans h3) hpq
        · rfl
      subst hw
      have hM : Mk π s lev i (col i m) (pos m) := by
        cases w
        · rw [show m = p from h3]; exact hp
        · rw [show m = q from h3]; exact hq
      have hne := re_marked hE hM
      have h5 := h1.symm.trans h1'
      cases b <;> cases b'
      · rfl
      · rw [show z = pos m from h4, show z' = pos (finRotate _ m) from h4'] at h5
        exact absurd h5 hne
      · rw [show z' = pos m from h4', show z = pos (finRotate _ m) from h4] at h5
        exact absurd h5.symm hne
      · rfl
  · have hs : ∀ a, lab π (pos (c (a, false))) ≠ s := fun a h ↦
      (pos_spec hE _).1 ((isRoot_iff π s _).2 h)
    have aux : ∀ E : Ed k, Charge π s i pos c p q E (Sum.inr j) →
        (∃ a, E = .chord a ∧ j = lab π (pos (c (a, false)))) ∨ (E = .root ∧ j = s) := by
      rintro (a | _ | m | ⟨w, b⟩) h
      · exact .inl ⟨a, rfl, Sum.inr.inj h⟩
      · exact .inr ⟨rfl, Sum.inr.inj h⟩
      · obtain ⟨_, _, z, _, h3⟩ := h
        exact absurd h3 (by simp)
      · cases w <;> cases b <;> exact absurd h (by simp [Charge])
    rcases aux E h with ⟨a, rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases aux E' h' with ⟨a', rfl, h1'⟩ | ⟨rfl, h1'⟩
    · rw [chord_unique hE hdiag (h1.symm.trans h1')]
    · exact absurd (h1.symm.trans h1') (hs a)
    · exact absurd (h1'.symm.trans h1) (hs a')
    · rfl

/-- The even edge set of the expansions of the links in `O`. -/
theorem even_links (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos)
    (hdiag : IsDiagram π pos c) {O : Fin (2 * k) → Bool} (hO : OldSuccess c p q O) :
    (permGraph π).IsEvenEdgeSet (eset π s (On π s lev i (DD pos i O))) := by
  refine even_eset hodd hn (fun c z hz ↦ on_rimS hodd hn hz) fun z hz ↦ ?_
  by_cases hi : lev (lab π z) = i
  · obtain ⟨m, rfl⟩ := (hE.range z).1 ⟨hz, hi⟩
    obtain ⟨m, rfl⟩ := (finRotate _).surjective m
    obtain ⟨⟨a, b⟩, hab⟩ := c.surjective (finRotate _ m)
    obtain ⟨m', hm'⟩ := (finRotate _).surjective (c (a, !b))
    have h1 : across π (pos (finRotate _ m)) = pos (finRotate _ m') := by
      rw [hm', ← hab]
      cases b
      · exact (hdiag a).symm
      · rw [hdiag a, across_invol]; rfl
    rw [h1, on_xor hodd hn hE (hO.one m), on_xor hodd hn hE (hO.one m'), not_iff_not]
    exact ⟨hO.closed a (!b) m' m hm'.symm (by rw [Bool.not_not]; exact hab),
      hO.closed a b m m' hab hm'.symm⟩
  · rw [on_across hi, on_across hi]

/-- A colouring with at most one broken retained edge is constant. -/
theorem few_const (hodd : n % 2 = 1) (hn : 5 ≤ n) (hc : IsChain π s t lev) (hit : i < t)
    (hE : IsEnum π s lev i pos) (hdiag : IsDiagram π pos c) (hp2 : p.val % 2 = 0)
    (hq2 : q.val % 2 = 1) (hp : Mk π s lev i (col i p) (pos p))
    (hq : Mk π s lev i (col i q) (pos q)) {O : Fin (2 * k) → Bool} (hO : OldSuccess c p q O)
    {f : Bool × Fin n → Bool} {e₀ : PermEdge n}
    (hf : Few π (eset π s (On π s lev i (DD pos i O))) f e₀) (x : Bool × Fin n) :
    f x = f (false, s) := by
  have hpq : p ≠ q := by rintro rfl; omega
  have hlo : ∀ w, ¬ IsRoot π s w → lev (lab π w) < i → f w = f (false, s) := by
    intro w hw h
    have h1 := (hc.range (lab π w) fun h ↦ hw ((isRoot_iff π s w).2 h)).1
    exact below_const hodd hn hc hf hit (lev (lab π w) - 1) (by omega) w hw (by omega)
  have hhi : ∀ w, ¬ IsRoot π s w → i < lev (lab π w) → f w = f (true, π s) := by
    intro w hw h
    have h1 := (hc.range (lab π w) fun h ↦ hw ((isRoot_iff π s w).2 h)).2
    exact above_const hodd hn hc hf (t - (lev (lab π w) + 1)) _ (by omega) h w hw rfl
  -- a retained end rim edge of a link, if it is not the broken edge
  have hrim : ∀ m z, IsEnd pos m z → O m = false → Sum.inl (re π s (col i m) z) ≠ e₀ →
      f (rimNext π s (col i m) z) = f z := by
    intro m z hz hOm hne
    refine re_resp π s (hf.rim _ hne ?_)
    rw [re_mem (fun c z hz ↦ on_rimS hodd hn hz) _ (end_spec hE hz).1, on_end hodd hn hE hz, hOm]
    exact Bool.false_ne_true
  have hout : ∀ m z, IsEnd pos m z → Mk π s lev i (col i m) z →
      f (rimNext π s (col i m) z) = if m.val % 2 = 0 then f (false, s) else f (true, π s) :=
    fun m z hz h ↦ outer_colour hodd hc (end_spec hE hz) h rfl rfl hlo hhi
  have hp' := (mk_iff hodd hn hE p).1 hp
  have hq' := (mk_iff hodd hn hE q).1 hq
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Option (Ed k), ∀ E, E₀ ≠ some E → ¬ Charge π s i pos c p q E e₀ := by
    by_cases h : ∃ E, Charge π s i pos c p q E e₀
    · obtain ⟨E, h⟩ := h
      exact ⟨some E, fun E' h1 h2 ↦ h1 (by rw [charge_unique hodd hn hE hdiag hpq hp hq h h2])⟩
    · exact ⟨none, fun E _ h1 ↦ h ⟨E, h1⟩⟩
  have hq0 : ¬ q.val % 2 = 0 := by omega
  obtain ⟨hvu, hall⟩ := hO.residual (fun m ↦ f (pos m)) (f (false, s)) (f (true, π s)) E₀
    (fun a h ↦ by
      rw [hdiag a]
      exact spoke_eq (hf.spoke _ fun h' ↦ hE₀ _ h h'.symm))
    (fun h ↦ (hf.spoke s fun h' ↦ hE₀ _ h h'.symm).symm)
    (fun m h1 h2 h3 h ↦ by
      have h4 := fun z (hz : IsEnd pos m z) ↦
        hrim m z hz h3 fun h' ↦ hE₀ _ h ⟨h1, h2, z, hz, h'.symm⟩
      by_cases hM : Mk π s lev i (col i m) (pos m)
      · have hM' := (mk_iff hodd hn hE m).1 hM
        change f (pos (finRotate _ m)) = f (pos m)
        rw [← h4 _ (.inl rfl), ← h4 _ (.inr rfl), hout m _ (.inl rfl) hM,
          hout m _ (.inr rfl) hM']
      · have h5 := link_fst hE (unmarked hn hM)
        have h6 := h4 _ (.inl rfl)
        rw [h5] at h6
        exact h6)
    (fun h ↦ by
      have h1 := hrim p _ (.inl rfl) hO.offP fun h' ↦ hE₀ _ h h'.symm
      rw [hout p _ (.inl rfl) hp, ite_eq_left hp2] at h1
      exact h1)
    (fun h ↦ by
      have h1 := hrim p _ (.inr rfl) hO.offP fun h' ↦ hE₀ _ h h'.symm
      rw [hout p _ (.inr rfl) hp', ite_eq_left hp2] at h1
      exact h1.symm)
    (fun h ↦ by
      have h1 := hrim q _ (.inl rfl) hO.offQ fun h' ↦ hE₀ _ h h'.symm
      rw [hout q _ (.inl rfl) hq, ite_eq_right hq0] at h1
      exact h1)
    (fun h ↦ by
      have h1 := hrim q _ (.inr rfl) hO.offQ fun h' ↦ hE₀ _ h h'.symm
      rw [hout q _ (.inr rfl) hq', ite_eq_right hq0] at h1
      exact h1.symm)
  by_cases hx : IsRoot π s x
  · rcases x with ⟨b, u⟩
    cases b
    · rw [show u = s from hx]
    · rw [show u = π s from hx, hvu]
  · rcases Nat.lt_trichotomy (lev (lab π x)) i with h | h | h
    · exact hlo x hx h
    · obtain ⟨m, rfl⟩ := (hE.range x).1 ⟨hx, h⟩
      exact hall m
    · rw [hhi x hx h, hvu]

/-- **Lane `Insert`.** After the insertion of a chord between opposite marked links there is no
success avoiding the new chord. -/
theorem insertStatement : InsertStatement := by
  intro n π s t lev i k pos c p q c' hodd hn hR hc _ hit hE hdiag hp2 hq2 hp hq hI hS
  have hpq : p ≠ q := by rintro rfl; omega
  obtain ⟨O, hO⟩ := oldSuccess hpq hI hS
  refine hR (removable_of_even hn (even_links hodd hn hE hdiag hO) ?_ ?_)
  · obtain ⟨m, hm⟩ := hO.nonempty
    exact ⟨_, (re_mem (fun c z hz ↦ on_rimS hodd hn hz) (col i m) (pos_spec hE m).1).2
      ((on_end hodd hn hE (.inl rfl)).2 hm)⟩
  · intro f e₀ h1 h2 x y
    have key := few_const hodd hn hc hit hE hdiag hp2 hq2 hp hq hO (f := f) (e₀ := e₀) ⟨h1, h2⟩
    exact (key x).trans (key y).symm

end Insert
end RemovableCircuits
end GraphPuzzles
