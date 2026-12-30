module

public import GraphPuzzles.NineHalves.RowPairs

@[expose] public section

/-! # The sequence of reached ends

If the target never moved, the component of a second unpaired label
would be closed under both extreme pairings. Their union already
connects the entire row. -/

namespace GraphPuzzles.NineHalves

structure Walk {α : Type*} [DecidableEq α] (R : Row α) (p : Pairing α) : Prop where
  odd : R.n % 2 = 1
  stable : p.Stable R.set
  three : (p.ends R.set).card = 3

namespace Walk

variable {α : Type*} [DecidableEq α] [Fintype α] {R : Row α} {p : Pairing α}
  {i : ℕ} {a b d : α} (w : Walk R p)

include w in
omit [Fintype α] in
theorem root (h : i < R.n) (he : i % 2 = 0) : p.Root (R.along i) R.set (R.get i) :=
  ⟨w.stable,(R.picked i).stable,R.root_end w.odd h he⟩

noncomputable def target (j : ℕ) : α :=
  if h : j < R.n ∧ j % 2 = 0 then (w.root h.1 h.2).target else R.get 0

theorem reached (h : i < R.n) (he : i % 2 = 0) :
    w.target i = (w.root h he).target := by simp [target,h,he]

theorem mem (h : i < R.n) (he : i % 2 = 0) : w.target i ∈ p.ends R.set := by
  rw [w.reached h he]; exact (w.root h he).target_mem

theorem at_end (h : i < R.n) (he : i % 2 = 0) (ha : p (R.get i) = R.get i) :
    w.target i = R.get i := by
  rw [w.reached h he]; exact ((w.root h he).zero ha).symm

omit [Fintype α] [DecidableEq α] in
theorem even_induction {C : ℕ → Prop} (hz : C 0)
    (hs : ∀ j, j+2 < R.n → j % 2 = 0 → C j → C (j+2))
    (h : i < R.n) (he : i % 2 = 0) : C i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h0 : i = 0
    · rwa [h0]
    · have h2 : i-2+2 = i := by omega
      exact h2 ▸ hs (i-2) (by omega) (by omega) (ih (i-2) (by omega) (by omega) (by omega))

theorem nonconstant (a : α) : ¬ ∀ i, i < R.n → i % 2 = 0 → w.target i = a := by
  intro hall
  have hn := w.odd
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ p.ends R.set, d ≠ a := by
    by_contra! h
    have hh : p.ends R.set ⊆ {a} := fun _ h' ↦ Finset.mem_singleton.mpr (h _ h')
    have := Finset.card_le_card hh
    rw [w.three,Finset.card_singleton] at this
    omega
  obtain ⟨hd,hf⟩ := Pairing.mem_ends.mp hd
  let C (i : ℕ) := p.comp (R.along i) d
  have hstep (i : ℕ) (hi : i+2 < R.n) (he : i % 2 = 0) : C i = C (i+2) := by
    have h1 : (w.root (show i < R.n by omega) he).target = a :=
      (w.reached (by omega) he).symm.trans (hall i (by omega) he)
    have h2 : (w.root hi (by omega)).target = a :=
      (w.reached hi (by omega)).symm.trans (hall _ hi (by omega))
    exact (R.slide hi he).persists (w.root (by omega) he) (w.root hi (by omega))
      (h1.trans h2.symm) hf (by rwa [h1])
  have he : C 0 = C (R.n-1) := even_induction (R:=R) (C:=fun i ↦ C 0 = C i)
    rfl (fun i hi hi' h ↦ h.trans (hstep i hi hi')) (by omega) (by omega)
  have last : (R.along (R.n-1)).Stable (C 0) := by rw [he]; exact p.right _ _
  have sub : R.set ⊆ C 0 := R.connected hn (p.right _ _) last hd (p.self _ _)
  have h0 : 0 < R.n := by omega
  have hr : d ∈ p.comp (R.along 0) (R.get 0) :=
    Pairing.mem_comp.mpr (Pairing.mem_comp.mp (sub (R.mem 0 h0))).symm
  have hk := (w.root h0 rfl).eq_target hr hf
  exact hd' (hk.trans ((w.reached h0 rfl).symm.trans (hall 0 h0 rfl)))

def Visit (a : α) := ∃ i, i < R.n ∧ i % 2 = 0 ∧ w.target i = a

def Jump (i : ℕ) (a b : α) := i+2 < R.n ∧ i % 2 = 0 ∧
  ((w.target i = a ∧ w.target (i+2) = b) ∨ (w.target i = b ∧ w.target (i+2) = a))

def Change (a b : α) := ∃ i, w.Jump i a b

variable {w}

theorem Change.symm (h : w.Change a b) : w.Change b a := by
  obtain ⟨i,hi,he,hab⟩ := h
  exact ⟨i,hi,he,hab.symm⟩

theorem Visit.mem (h : w.Visit a) : a ∈ p.ends R.set := by
  obtain ⟨i,hi,he,rfl⟩ := h
  exact w.mem hi he

theorem Visit.change (h : w.Visit a) : ∃ b ∈ p.ends R.set, b ≠ a ∧ w.Change a b := by
  by_contra! hno
  have hs (i) (hi : i+2 < R.n) (he : i % 2 = 0) : w.target i = a ↔ w.target (i+2) = a := by
    constructor
    · intro h1
      by_contra h2
      exact hno _ (w.mem hi (by omega)) h2 ⟨i,hi,he,.inl ⟨h1,rfl⟩⟩
    · intro h2
      by_contra h1
      exact hno _ (w.mem (by omega : i < R.n) he) h1 ⟨i,hi,he,.inr ⟨rfl,h2⟩⟩
  have hall (j : ℕ) (hj : j < R.n) (e : j % 2 = 0) : w.target 0 = a ↔ w.target j = a :=
    even_induction (R:=R) (C:=fun i ↦ w.target 0 = a ↔ w.target i = a)
      Iff.rfl (fun i hi he ih ↦ ih.trans (hs _ hi he)) hj e
  obtain ⟨i,hi,e,h'⟩ := h
  exact w.nonconstant a (fun j hj he ↦ (hall j hj he).mp ((hall i hi e).mpr h'))

theorem Visit.bridge (ha : w.Visit a) (hb : w.Visit b) (he : p.ends R.set = {a,b,d}) :
    w.Change a b ∨ (w.Change a d ∧ w.Change b d) := by
  obtain ⟨x,hx,hxa,hax⟩ := ha.change
  obtain ⟨y,hy,hyb,hby⟩ := hb.change
  simp only [he,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl
  · contradiction
  · exact .inl hax
  rcases hy with rfl|rfl|rfl
  · exact .inl hby.symm
  · contradiction
  · exact .inr ⟨hax,hby⟩

end Walk
end GraphPuzzles.NineHalves
