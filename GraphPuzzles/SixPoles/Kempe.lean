module

public import GraphPuzzles.SixPoles.Pole

@[expose] public section

/-!
# Kempe paths in an ordered pole

A *Kempe set* `S` of a pole meets every ordinary vertex in exactly two half-edges; for a
colouring `g` and a colour `γ`, the pole edges not coloured `γ` form one.  Starting at a terminal
half-edge in `S`, the walk which leaves every ordinary vertex by the other half-edge of `S`
never repeats a half-edge and never reverses one; hence it stops at a different terminal, the
*partner*.  Reversing the walk shows that the partner relation is an involution with the same
edge set in both directions, and the edge set of a walk contains both `S`-edges at each of its
ordinary vertices.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace Pole

variable {H : LoopMultigraph V E} {k : ℕ} (P : Pole H k)

/-- A set of pole edges meeting every ordinary vertex in exactly two half-edges. -/
structure KempeSet (S : Finset E) : Prop where
  sub : S ⊆ P.Es
  ex : ∀ d : HalfEdge E, H.vertex d ∈ P.inner → d.1 ∈ S →
    ∃ d', H.vertex d' = H.vertex d ∧ d'.1 ∈ S ∧ d' ≠ d
  uniq : ∀ d d' d'' : HalfEdge E, H.vertex d ∈ P.inner → d.1 ∈ S →
    H.vertex d' = H.vertex d → d'.1 ∈ S → H.vertex d'' = H.vertex d → d''.1 ∈ S →
    d' ≠ d → d'' ≠ d → d' = d''

open Classical in
/-- Traverse the half-edge `d` and leave its far vertex by the other half-edge of `S`. -/
noncomputable def step (S : Finset E) (d : HalfEdge E) : HalfEdge E :=
  if h : H.vertex (rv d) ∈ P.inner ∧ ∃ d', H.vertex d' = H.vertex (rv d) ∧ d'.1 ∈ S ∧ d' ≠ rv d
  then h.2.choose else d

variable {P} {S : Finset E}

theorem KempeSet.step_spec (KS : P.KempeSet S) {d : HalfEdge E} (hd : d.1 ∈ S)
    (hh : H.vertex (rv d) ∈ P.inner) :
    H.vertex (P.step S d) = H.vertex (rv d) ∧ (P.step S d).1 ∈ S ∧ P.step S d ≠ rv d := by
  have hex := KS.ex (rv d) hh hd
  unfold step
  rw [dite_eq_left ⟨hh, hex⟩]
  exact hex.choose_spec

theorem KempeSet.step_rv_step (KS : P.KempeSet S) {d : HalfEdge E} (hd : d.1 ∈ S)
    (hh : H.vertex (rv d) ∈ P.inner) : P.step S (rv (P.step S d)) = rv d := by
  obtain ⟨h1, h2, h3⟩ := KS.step_spec hd hh
  have hh' : H.vertex (rv (rv (P.step S d))) ∈ P.inner := by rw [rv_rv, h1]; exact hh
  obtain ⟨g1, g2, g3⟩ := KS.step_spec (d := rv (P.step S d)) h2 hh'
  rw [rv_rv] at g1 g3
  exact KS.uniq (P.step S d) _ (rv d) (by rw [h1]; exact hh) h2 g1 g2 h1.symm hd g3
    (Ne.symm h3)

/-! ## The walk from a half-edge -/

variable (P S)

/-- The `n`-th half-edge of the walk starting at `d₀`. -/
noncomputable def seq (d₀ : HalfEdge E) (n : ℕ) : HalfEdge E := (P.step S)^[n] d₀

/-- The first `n` half-edges of the walk end at ordinary vertices. -/
def InnerUpTo (d₀ : HalfEdge E) (n : ℕ) : Prop :=
  ∀ j < n, H.vertex (rv (P.seq S d₀ j)) ∈ P.inner

open Classical in
/-- The index of the last half-edge of the walk. -/
noncomputable def len (d₀ : HalfEdge E) : ℕ :=
  if h : ∃ n, H.vertex (rv (P.seq S d₀ n)) ∉ P.inner then Nat.find h else 0

variable {P S}

theorem seq_zero (d₀ : HalfEdge E) : P.seq S d₀ 0 = d₀ := rfl

theorem seq_succ (d₀ : HalfEdge E) (n : ℕ) : P.seq S d₀ (n + 1) = P.step S (P.seq S d₀ n) :=
  Function.iterate_succ_apply' _ _ _

theorem InnerUpTo.mono {d₀ : HalfEdge E} {m n : ℕ} (h : P.InnerUpTo S d₀ n) (hmn : m ≤ n) :
    P.InnerUpTo S d₀ m := fun j hj ↦ h j (lt_of_lt_of_le hj hmn)

section Walk

variable (KS : P.KempeSet S) {d₀ : HalfEdge E} (h0S : d₀.1 ∈ S)
include KS h0S

theorem seq_mem : ∀ n, P.InnerUpTo S d₀ n → (P.seq S d₀ n).1 ∈ S := by
  intro n
  induction n with
  | zero => intro _; exact h0S
  | succ n ih =>
    intro hn
    rw [seq_succ]
    exact (KS.step_spec (ih (hn.mono (Nat.le_succ n))) (hn n (Nat.lt_succ_self n))).2.1

theorem seq_vertex_succ {n : ℕ} (hn : P.InnerUpTo S d₀ (n + 1)) :
    H.vertex (P.seq S d₀ (n + 1)) = H.vertex (rv (P.seq S d₀ n)) := by
  rw [seq_succ]
  exact (KS.step_spec (seq_mem KS h0S n (hn.mono (Nat.le_succ n))) (hn n (Nat.lt_succ_self n))).1

theorem seq_ne_rv_succ {n : ℕ} (hn : P.InnerUpTo S d₀ (n + 1)) :
    P.seq S d₀ (n + 1) ≠ rv (P.seq S d₀ n) := by
  rw [seq_succ]
  exact (KS.step_spec (seq_mem KS h0S n (hn.mono (Nat.le_succ n))) (hn n (Nat.lt_succ_self n))).2.2

theorem step_rv_seq_succ {n : ℕ} (hn : P.InnerUpTo S d₀ (n + 1)) :
    P.step S (rv (P.seq S d₀ (n + 1))) = rv (P.seq S d₀ n) := by
  rw [seq_succ]
  exact KS.step_rv_step (seq_mem KS h0S n (hn.mono (Nat.le_succ n))) (hn n (Nat.lt_succ_self n))

/-- The walk never traverses a half-edge in the reverse direction. -/
theorem seq_ne_rv : ∀ g a, P.InnerUpTo S d₀ (a + g) → P.seq S d₀ (a + g) ≠ rv (P.seq S d₀ a) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro a ha heq
    match g, ih, ha, heq with
    | 0, _, _, heq => exact rv_ne _ heq.symm
    | 1, _, ha, heq => exact seq_ne_rv_succ KS h0S ha heq
    | g + 2, ih, ha, heq =>
      have h1 := step_rv_seq_succ KS h0S (n := a + g + 1) (ha.mono (by omega))
      rw [show a + g + 1 + 1 = a + (g + 2) by omega, heq, rv_rv, ← seq_succ] at h1
      apply ih g (by omega) (a + 1) (ha.mono (by omega))
      rw [show a + 1 + g = a + g + 1 by omega, h1, rv_rv]

/-- The walk never repeats a half-edge. -/
theorem seq_ne (h0 : H.vertex d₀ ∉ P.inner) :
    ∀ a g, P.InnerUpTo S d₀ (a + g + 1) → P.seq S d₀ (a + g + 1) ≠ P.seq S d₀ a := by
  intro a
  induction a with
  | zero =>
    intro g hg heq
    rw [zero_add] at hg heq
    have hv := seq_vertex_succ KS h0S hg
    rw [heq, seq_zero] at hv
    exact h0 (hv ▸ hg g (Nat.lt_succ_self g))
  | succ a ih =>
    intro g hg heq
    have h1 := step_rv_seq_succ KS h0S (n := a + 1 + g) hg
    have h2 := step_rv_seq_succ KS h0S (n := a) (hg.mono (by omega))
    rw [heq, h2] at h1
    exact ih g (hg.mono (by omega)) (rv_injective (by rw [h1, show a + 1 + g = a + g + 1 by omega]))

theorem exists_exit (h0 : H.vertex d₀ ∉ P.inner) : ∃ n, H.vertex (rv (P.seq S d₀ n)) ∉ P.inner := by
  by_contra hne
  push Not at hne
  let f : Fin (Fintype.card (HalfEdge E) + 1) → HalfEdge E := fun i ↦ P.seq S d₀ i
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with h | h
    · have := seq_ne KS h0S h0 i (j - i - 1) (fun m _ ↦ hne m)
      rw [show (i : ℕ) + (j - i - 1) + 1 = j by omega] at this
      exact this hij.symm
    · have := seq_ne KS h0S h0 j (i - j - 1) (fun m _ ↦ hne m)
      rw [show (j : ℕ) + (i - j - 1) + 1 = i by omega] at this
      exact this hij
  have := Fintype.card_le_of_injective f hf
  simp at this

theorem len_spec (h0 : H.vertex d₀ ∉ P.inner) :
    H.vertex (rv (P.seq S d₀ (P.len S d₀))) ∉ P.inner := by
  classical
  have h := exists_exit KS h0S h0
  unfold len
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem innerUpTo_len (h0 : H.vertex d₀ ∉ P.inner) : P.InnerUpTo S d₀ (P.len S d₀) := by
  classical
  intro j hj
  have h := exists_exit KS h0S h0
  unfold len at hj
  rw [dite_eq_left h] at hj
  have := Nat.find_min h hj
  push Not at this
  exact this

theorem len_eq_of (h0 : H.vertex d₀ ∉ P.inner) {N : ℕ} (hN : H.vertex (rv (P.seq S d₀ N)) ∉ P.inner)
    (hlt : P.InnerUpTo S d₀ N) : P.len S d₀ = N := by
  classical
  have h := exists_exit KS h0S h0
  unfold len
  rw [dite_eq_left h, Nat.find_eq_iff]
  refine ⟨hN, fun j hj ↦ ?_⟩
  push Not
  exact hlt j hj

theorem seq_len_mem (h0 : H.vertex d₀ ∉ P.inner) : (P.seq S d₀ (P.len S d₀)).1 ∈ S :=
  seq_mem KS h0S _ (innerUpTo_len KS h0S h0)

/-- The tail of every half-edge after the first is an ordinary vertex. -/
theorem seq_vertex_inner (h0 : H.vertex d₀ ∉ P.inner) {n : ℕ} (hn0 : 0 < n) (hn : n ≤ P.len S d₀) :
    H.vertex (P.seq S d₀ n) ∈ P.inner := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [seq_vertex_succ KS h0S ((innerUpTo_len KS h0S h0).mono hn)]
  exact innerUpTo_len KS h0S h0 m (by omega)

/-- The reversed walk. -/
theorem rev_walk (h0 : H.vertex d₀ ∉ P.inner) :
    (∀ j ≤ P.len S d₀,
      P.seq S (rv (P.seq S d₀ (P.len S d₀))) j = rv (P.seq S d₀ (P.len S d₀ - j))) ∧
    P.len S (rv (P.seq S d₀ (P.len S d₀))) = P.len S d₀ := by
  set N := P.len S d₀
  have hN := innerUpTo_len KS h0S h0
  have key : ∀ j ≤ N, P.seq S (rv (P.seq S d₀ N)) j = rv (P.seq S d₀ (N - j)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [seq_succ, ih (by omega)]
      have := step_rv_seq_succ KS h0S (n := N - (j + 1)) (hN.mono (by omega))
      rwa [show N - (j + 1) + 1 = N - j by omega] at this
  refine ⟨key, ?_⟩
  have h1S : (rv (P.seq S d₀ N)).1 ∈ S := seq_len_mem KS h0S h0
  have h1 : H.vertex (rv (P.seq S d₀ N)) ∉ P.inner := len_spec KS h0S h0
  refine len_eq_of KS h1S h1 ?_ ?_
  · rw [key N le_rfl, Nat.sub_self, rv_rv, seq_zero]
    exact h0
  · intro j hj
    rw [key j hj.le, rv_rv]
    exact seq_vertex_inner KS h0S h0 (by omega) (by omega)

end Walk

/-! ## Terminals, partners and the edge sets of Kempe paths -/

variable (P S)

/-- The terminal `t` carries an edge of `S`. -/
def SLive (t : Fin k) : Prop := ∃ d : HalfEdge E, H.vertex d = P.term t ∧ d.1 ∈ S

/-- `t'` is the far terminal of the walk from `t`. -/
def PairedWith (t t' : Fin k) : Prop :=
  ∃ d₀ : HalfEdge E, H.vertex d₀ = P.term t ∧ d₀.1 ∈ S ∧
    H.vertex (rv (P.seq S d₀ (P.len S d₀))) = P.term t'

open Classical in
/-- The partner of a terminal; terminals not carrying an edge of `S` are fixed. -/
noncomputable def partner (t : Fin k) : Fin k :=
  if h : ∃ t', P.PairedWith S t t' then h.choose else t

open Classical in
/-- The edge set of the Kempe path starting at `t` (empty if `t` carries no edge of `S`). -/
noncomputable def pathEdges (t : Fin k) : Finset E :=
  if h : P.SLive S t then
    (Finset.range (P.len S h.choose + 1)).image fun n ↦ (P.seq S h.choose n).1
  else ∅

variable {P S}

section Terminal

variable (KS : P.KempeSet S)
include KS

theorem start_eq {t : Fin k} (h : P.SLive S t) {d₀ : HalfEdge E} (hd : H.vertex d₀ = P.term t)
    (hS : d₀.1 ∈ S) : h.choose = d₀ :=
  P.term_unique t _ _ h.choose_spec.1 (KS.sub h.choose_spec.2) hd (KS.sub hS)

theorem pathEdges_eq {t : Fin k} {d₀ : HalfEdge E} (hd : H.vertex d₀ = P.term t) (hS : d₀.1 ∈ S) :
    P.pathEdges S t = (Finset.range (P.len S d₀ + 1)).image fun n ↦ (P.seq S d₀ n).1 := by
  have h : P.SLive S t := ⟨d₀, hd, hS⟩
  unfold pathEdges
  rw [dite_eq_left h, start_eq KS h hd hS]

theorem exists_term_exit {t : Fin k} {d₀ : HalfEdge E} (hd : H.vertex d₀ = P.term t)
    (hS : d₀.1 ∈ S) : ∃ t', H.vertex (rv (P.seq S d₀ (P.len S d₀))) = P.term t' := by
  have h0 : H.vertex d₀ ∉ P.inner := by rw [hd]; exact P.term_not_inner t
  have hmem := KS.sub (seq_len_mem KS hS h0)
  rcases P.ends_mem _ hmem (Fin.rev (P.seq S d₀ (P.len S d₀)).2) with h | h
  · exact absurd h (len_spec KS hS h0)
  · exact h

theorem partner_spec {t : Fin k} {d₀ : HalfEdge E} (hd : H.vertex d₀ = P.term t)
    (hS : d₀.1 ∈ S) : H.vertex (rv (P.seq S d₀ (P.len S d₀))) = P.term (P.partner S t) := by
  have hex : ∃ t', P.PairedWith S t t' := by
    obtain ⟨t', ht'⟩ := exists_term_exit KS hd hS
    exact ⟨t', d₀, hd, hS, ht'⟩
  unfold partner
  rw [dite_eq_left hex]
  obtain ⟨d₁, hd₁, hS₁, h₁⟩ := hex.choose_spec
  have : d₁ = d₀ := P.term_unique t _ _ hd₁ (KS.sub hS₁) hd (KS.sub hS)
  rw [← h₁, this]

theorem partner_of_not_sLive {t : Fin k} (h : ¬ P.SLive S t) : P.partner S t = t := by
  have hex : ¬ ∃ t', P.PairedWith S t t' := by
    rintro ⟨t', d₀, hd, hS, _⟩
    exact h ⟨d₀, hd, hS⟩
  unfold partner
  rw [dite_eq_right hex]

/-- A Kempe path ends at a different terminal. -/
theorem partner_ne {t : Fin k} (h : P.SLive S t) : P.partner S t ≠ t := by
  obtain ⟨d₀, hd, hS⟩ := h
  have h0 : H.vertex d₀ ∉ P.inner := by rw [hd]; exact P.term_not_inner t
  intro heq
  have hp := partner_spec KS hd hS
  rw [heq] at hp
  have hmem : (rv (P.seq S d₀ (P.len S d₀))).1 ∈ P.Es := KS.sub (seq_len_mem KS hS h0)
  have := P.term_unique t _ _ hp hmem hd (KS.sub hS)
  have hne := seq_ne_rv KS hS (P.len S d₀) 0 (by rw [zero_add]; exact innerUpTo_len KS hS h0)
  rw [zero_add, seq_zero] at hne
  exact hne (by have h' := congrArg rv this; rwa [rv_rv] at h')

/-- The partner carries an edge of `S`, its path is the reversed path, and the partner of the
partner is the original terminal. -/
theorem partner_facts {t : Fin k} (h : P.SLive S t) :
    P.SLive S (P.partner S t) ∧ P.partner S (P.partner S t) = t ∧
      P.pathEdges S (P.partner S t) = P.pathEdges S t := by
  obtain ⟨d₀, hd, hS⟩ := h
  have h0 : H.vertex d₀ ∉ P.inner := by rw [hd]; exact P.term_not_inner t
  set N := P.len S d₀
  set d₁ := rv (P.seq S d₀ N)
  have hd₁ : H.vertex d₁ = P.term (P.partner S t) := partner_spec KS hd hS
  have hS₁ : d₁.1 ∈ S := seq_len_mem KS hS h0
  obtain ⟨hrev, hlen⟩ := rev_walk KS hS h0
  refine ⟨⟨d₁, hd₁, hS₁⟩, ?_, ?_⟩
  · have hp := partner_spec KS hd₁ hS₁
    rw [hlen, hrev N le_rfl, Nat.sub_self, seq_zero, rv_rv, hd] at hp
    exact (P.term_injective hp).symm
  · rw [pathEdges_eq KS hd₁ hS₁, pathEdges_eq KS hd hS, hlen]
    ext e
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨N - j, by omega, by rw [hrev j (by omega), rv_fst]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨N - j, by omega, by rw [hrev (N - j) (by omega), rv_fst, Nat.sub_sub_self (by omega)]⟩

theorem start_mem_pathEdges {t : Fin k} {d₀ : HalfEdge E} (hd : H.vertex d₀ = P.term t)
    (hS : d₀.1 ∈ S) : d₀.1 ∈ P.pathEdges S t := by
  rw [pathEdges_eq KS hd hS]
  exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩

theorem pathEdges_sub (t : Fin k) : P.pathEdges S t ⊆ S := by
  by_cases h : P.SLive S t
  · obtain ⟨d₀, hd, hS⟩ := h
    have h0 : H.vertex d₀ ∉ P.inner := by rw [hd]; exact P.term_not_inner t
    rw [pathEdges_eq KS hd hS]
    intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact seq_mem KS hS n ((innerUpTo_len KS hS h0).mono (by simp at hn; omega))
  · unfold pathEdges
    rw [dite_eq_right h]
    exact Finset.empty_subset _

/-- A Kempe path containing one `S`-edge at an ordinary vertex contains the other. -/
theorem mem_pathEdges_of_inner {t : Fin k} {x y : HalfEdge E} (hx : H.vertex x ∈ P.inner)
    (hxS : x.1 ∈ S) (hy : H.vertex y = H.vertex x) (hyS : y.1 ∈ S) (hxy : y ≠ x)
    (hmem : x.1 ∈ P.pathEdges S t) : y.1 ∈ P.pathEdges S t := by
  by_cases h : P.SLive S t
  · obtain ⟨d₀, hd, hS⟩ := h
    have h0 : H.vertex d₀ ∉ P.inner := by rw [hd]; exact P.term_not_inner t
    have hN := innerUpTo_len KS hS h0
    rw [pathEdges_eq KS hd hS] at hmem ⊢
    obtain ⟨n, hn, hxn⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at hn
    simp only [Finset.mem_image, Finset.mem_range]
    rcases eq_or_eq_rv (d := x) (d' := P.seq S d₀ n) hxn with hx' | hx'
    · -- the walk leaves `vertex x` along `x`; it arrived along the other edge
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        rcases n with _ | m
        · rw [seq_zero] at hx'; rw [← hx'] at hx; exact absurd hx h0
        · exact ⟨m, rfl⟩
      have hv := seq_vertex_succ KS hS (n := m) (hN.mono (by omega))
      have hne := seq_ne_rv_succ KS hS (n := m) (hN.mono (by omega))
      rw [hx'] at hv hne
      have hmS : (rv (P.seq S d₀ m)).1 ∈ S := seq_mem KS hS m (hN.mono (by omega))
      have := KS.uniq x y (rv (P.seq S d₀ m)) hx hxS hy hyS hv.symm hmS hxy (Ne.symm hne)
      exact ⟨m, by omega, by rw [this, rv_fst]⟩
    · -- the walk arrives at `vertex x` along `x` and leaves along the other edge
      have hlt : n < P.len S d₀ := by
        rcases Nat.lt_or_ge n (P.len S d₀) with h | h
        · exact h
        · exfalso
          have hnN : n = P.len S d₀ := by omega
          have := len_spec KS hS h0
          rw [← hnN, hx', rv_rv] at this
          exact this hx
      have hv := seq_vertex_succ KS hS (hN.mono hlt)
      have hne := seq_ne_rv_succ KS hS (hN.mono hlt)
      rw [hx', rv_rv] at hv hne
      have hmS : (P.seq S d₀ (n + 1)).1 ∈ S := seq_mem KS hS (n + 1) (hN.mono hlt)
      have := KS.uniq x y (P.seq S d₀ (n + 1)) hx hxS hy hyS hv hmS hxy hne
      exact ⟨n + 1, by omega, by rw [this]⟩
  · unfold pathEdges at hmem
    rw [dite_eq_right h] at hmem
    exact absurd hmem (Finset.notMem_empty _)

/-- A terminal edge on the Kempe path from `t` belongs to `t` or to its partner. -/
theorem eq_or_eq_partner_of_mem {t s : Fin k} {d : HalfEdge E} (hd : H.vertex d = P.term s)
    (hmem : d.1 ∈ P.pathEdges S t) : s = t ∨ s = P.partner S t := by
  by_cases h : P.SLive S t
  · obtain ⟨d₀, hd₀, hS⟩ := h
    have h0 : H.vertex d₀ ∉ P.inner := by rw [hd₀]; exact P.term_not_inner t
    rw [pathEdges_eq KS hd₀ hS] at hmem
    obtain ⟨n, hn, hdn⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at hn
    rcases eq_or_eq_rv (d := d) (d' := P.seq S d₀ n) hdn with h' | h'
    · left
      rcases n with _ | m
      · rw [seq_zero] at h'
        rw [← h', hd₀] at hd
        exact (P.term_injective hd).symm
      · exfalso
        have := seq_vertex_inner KS hS h0 (n := m + 1) (by omega) (by omega)
        rw [h', hd] at this
        exact P.term_not_inner s this
    · right
      have hnN : n = P.len S d₀ := by
        by_contra hne
        have := innerUpTo_len KS hS h0 n (by omega)
        rw [h', rv_rv, hd] at this
        exact P.term_not_inner s this
      have hp := partner_spec KS hd₀ hS
      rw [← hnN, h', rv_rv, hd] at hp
      exact P.term_injective hp
  · unfold pathEdges at hmem
    rw [dite_eq_right h] at hmem
    exact absurd hmem (Finset.notMem_empty _)

end Terminal

end Pole
end SixPoles
end GraphPuzzles
