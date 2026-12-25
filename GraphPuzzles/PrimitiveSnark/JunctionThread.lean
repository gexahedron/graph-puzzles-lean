module

public import GraphPuzzles.PrimitiveSnark.Defs

@[expose] public section

/-!
# Threads of a junction

In the disjoint union of two multipoles `M` and `N` (tagged labels), the ends of the tagged
edges are either at vertices or free.  The free ends are paired by the bijection `σ`: the
*partner* of a free end of `M` is the matched free end of `N` and conversely.  A thread is an
equivalence class of tagged edges under the gluing of partners.

Starting from an end at a vertex and walking along the thread (leave the current edge at its
other end; if that end is free, jump to its partner), the walk stops at an end at a vertex,
and the edges visited form the whole thread.  Hence every thread containing an end at a vertex
has exactly two ends at vertices (`card_threadEnds`).
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace JunctionAux

open Finset FinGraph

/-! ## Tags -/

@[simp] theorem tagL_mod (a : ℕ) : tagL a % 2 = 0 := by unfold tagL; omega
@[simp] theorem tagR_mod (a : ℕ) : tagR a % 2 = 1 := by unfold tagR; omega
@[simp] theorem tagL_div (a : ℕ) : tagL a / 2 = a := by unfold tagL; omega
@[simp] theorem tagR_div (a : ℕ) : tagR a / 2 = a := by unfold tagR; omega

theorem tagL_ne_tagR (a b : ℕ) : tagL a ≠ tagR b := by unfold tagL tagR; omega

theorem tagL_inj {a b : ℕ} (h : tagL a = tagL b) : a = b := by unfold tagL at h; omega

theorem tagR_inj {a b : ℕ} (h : tagR a = tagR b) : a = b := by unfold tagR at h; omega

theorem tagL_of_even {a : ℕ} (h : a % 2 = 0) : tagL (a / 2) = a := by unfold tagL; omega

theorem tagR_of_odd {a : ℕ} (h : a % 2 = 1) : tagR (a / 2) = a := by unfold tagR; omega

theorem mod_two_cases (a : ℕ) : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem fin2_rev_ne (i : Fin 2) : Fin.rev i ≠ i := by
  rcases fin2_cases i with rfl | rfl <;> decide

theorem fin2_eq_or_rev (i j : Fin 2) : j = i ∨ j = Fin.rev i := by
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> decide

@[simp] theorem fin2_rev_rev (i : Fin 2) : Fin.rev (Fin.rev i) = i := Fin.rev_rev i

theorem mem_freeEnds {M : FinGraph} {h : ℕ × Fin 2} :
    h ∈ freeEnds M ↔ h.1 ∈ M.Es ∧ M.ends h.1 h.2 ∉ M.Vs := by
  simp [freeEnds, halfEdges]

section Thread

variable {M N : FinGraph} {σ : freeEnds M ≃ freeEnds N}

theorem mem_unionEdges {a : ℕ} :
    a ∈ unionEdges M N ↔ (a % 2 = 0 ∧ a / 2 ∈ M.Es) ∨ (a % 2 = 1 ∧ a / 2 ∈ N.Es) := by
  unfold unionEdges
  simp only [mem_union, mem_image]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨tagL_mod e, by rw [tagL_div]; exact he⟩
    · exact Or.inr ⟨tagR_mod e, by rw [tagR_div]; exact he⟩
  · rintro (⟨h0, he⟩ | ⟨h1, he⟩)
    · exact Or.inl ⟨a / 2, he, tagL_of_even h0⟩
    · exact Or.inr ⟨a / 2, he, tagR_of_odd h1⟩

theorem tagL_mem_unionEdges {e : ℕ} (he : e ∈ M.Es) : tagL e ∈ unionEdges M N :=
  mem_union_left _ (mem_image_of_mem _ he)

theorem tagR_mem_unionEdges {e : ℕ} (he : e ∈ N.Es) : tagR e ∈ unionEdges M N :=
  mem_union_right _ (mem_image_of_mem _ he)

theorem tagEnd_tagL (e : ℕ) (i : Fin 2) :
    tagEnd M N (tagL e) i = if M.ends e i ∈ M.Vs then some (tagL (M.ends e i)) else none := by
  simp [tagEnd]

theorem tagEnd_tagR (e : ℕ) (i : Fin 2) :
    tagEnd M N (tagR e) i = if N.ends e i ∈ N.Vs then some (tagR (N.ends e i)) else none := by
  simp [tagEnd]

/-! ## Free tagged ends and partners -/

variable (M N) in
/-- A free end of a tagged edge. -/
def IsFreeT (p : ℕ × Fin 2) : Prop :=
  (p.1 % 2 = 0 ∧ (p.1 / 2, p.2) ∈ freeEnds M) ∨ (p.1 % 2 = 1 ∧ (p.1 / 2, p.2) ∈ freeEnds N)

variable (M N) in
/-- An end of a tagged edge at a vertex. -/
def IsVertT (p : ℕ × Fin 2) : Prop :=
  p.1 ∈ unionEdges M N ∧ (tagEnd M N p.1 p.2).isSome

theorem IsFreeT.mem {p : ℕ × Fin 2} (h : IsFreeT M N p) : p.1 ∈ unionEdges M N := by
  rw [mem_unionEdges]
  rcases h with ⟨h0, hf⟩ | ⟨h1, hf⟩
  · exact Or.inl ⟨h0, (mem_freeEnds.mp hf).1⟩
  · exact Or.inr ⟨h1, (mem_freeEnds.mp hf).1⟩

theorem isFreeT_iff {p : ℕ × Fin 2} (hp : p.1 ∈ unionEdges M N) :
    IsFreeT M N p ↔ ¬ (tagEnd M N p.1 p.2).isSome := by
  rw [mem_unionEdges] at hp
  unfold IsFreeT tagEnd
  rcases hp with ⟨h0, he⟩ | ⟨h1, he⟩
  · simp only [h0, ite_true, true_and, mem_freeEnds, he]
    by_cases hv : M.ends (p.1 / 2) p.2 ∈ M.Vs <;> simp [hv]
  · simp only [h1, true_and, mem_freeEnds, he]
    by_cases hv : N.ends (p.1 / 2) p.2 ∈ N.Vs <;> simp [hv]

theorem IsVertT.not_free {p : ℕ × Fin 2} (h : IsVertT M N p) : ¬ IsFreeT M N p :=
  fun hf ↦ (isFreeT_iff h.1).mp hf h.2

theorem isVertT_of_not_free {p : ℕ × Fin 2} (hp : p.1 ∈ unionEdges M N) (h : ¬ IsFreeT M N p) :
    IsVertT M N p :=
  ⟨hp, by rw [isFreeT_iff hp] at h; exact not_not.mp h⟩

theorem IsFreeT.cases {p : ℕ × Fin 2} (h : IsFreeT M N p) :
    (∃ q : freeEnds M, p = (tagL q.1.1, q.1.2)) ∨ (∃ q : freeEnds N, p = (tagR q.1.1, q.1.2)) := by
  rcases h with ⟨h0, hf⟩ | ⟨h1, hf⟩
  · exact Or.inl ⟨⟨_, hf⟩, Prod.ext (tagL_of_even h0).symm rfl⟩
  · exact Or.inr ⟨⟨_, hf⟩, Prod.ext (tagR_of_odd h1).symm rfl⟩

theorem isFreeT_tagL (q : freeEnds M) : IsFreeT M N (tagL q.1.1, q.1.2) :=
  Or.inl ⟨tagL_mod _, by simp⟩

theorem isFreeT_tagR (q : freeEnds N) : IsFreeT M N (tagR q.1.1, q.1.2) :=
  Or.inr ⟨tagR_mod _, by simp⟩

variable (σ) in
/-- The partner of a free tagged end: the free end it is glued to. -/
noncomputable def partner (p : ℕ × Fin 2) : ℕ × Fin 2 :=
  if hM : p.1 % 2 = 0 ∧ (p.1 / 2, p.2) ∈ freeEnds M then
    (tagR (σ ⟨(p.1 / 2, p.2), hM.2⟩).1.1, (σ ⟨(p.1 / 2, p.2), hM.2⟩).1.2)
  else if hN : p.1 % 2 = 1 ∧ (p.1 / 2, p.2) ∈ freeEnds N then
    (tagL (σ.symm ⟨(p.1 / 2, p.2), hN.2⟩).1.1, (σ.symm ⟨(p.1 / 2, p.2), hN.2⟩).1.2)
  else p

theorem partner_tagL (q : freeEnds M) :
    partner σ (tagL q.1.1, q.1.2) = (tagR (σ q).1.1, (σ q).1.2) := by
  obtain ⟨⟨e, i⟩, hq⟩ := q
  have key : (tagL e % 2 = 0 ∧ ((tagL e / 2, i) : ℕ × Fin 2) ∈ freeEnds M) := by
    simpa using hq
  unfold partner
  rw [dite_eq_left key]
  have : (⟨(tagL e / 2, i), key.2⟩ : freeEnds M) = ⟨(e, i), hq⟩ := Subtype.ext (by simp)
  simp only [this]

theorem partner_tagR (q : freeEnds N) :
    partner σ (tagR q.1.1, q.1.2) = (tagL (σ.symm q).1.1, (σ.symm q).1.2) := by
  obtain ⟨⟨e, i⟩, hq⟩ := q
  have key : (tagR e % 2 = 1 ∧ ((tagR e / 2, i) : ℕ × Fin 2) ∈ freeEnds N) := by
    simpa using hq
  have key' : ¬ (tagR e % 2 = 0 ∧ ((tagR e / 2, i) : ℕ × Fin 2) ∈ freeEnds M) := by simp
  unfold partner
  rw [dite_eq_right key', dite_eq_left key]
  have : (⟨(tagR e / 2, i), key.2⟩ : freeEnds N) = ⟨(e, i), hq⟩ := Subtype.ext (by simp)
  simp only [this]

theorem IsFreeT.isFree_partner {p : ℕ × Fin 2} (h : IsFreeT M N p) : IsFreeT M N (partner σ p) := by
  rcases h.cases with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [partner_tagL]; exact isFreeT_tagR (σ q)
  · rw [partner_tagR]; exact isFreeT_tagL (σ.symm q)

theorem IsFreeT.partner_partner {p : ℕ × Fin 2} (h : IsFreeT M N p) :
    partner σ (partner σ p) = p := by
  rcases h.cases with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [partner_tagL, partner_tagR, Equiv.symm_apply_apply]
  · rw [partner_tagR, partner_tagL, Equiv.apply_symm_apply]

theorem IsFreeT.partner_ne {p : ℕ × Fin 2} (h : IsFreeT M N p) : partner σ p ≠ p := by
  rcases h.cases with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [partner_tagL]
    intro heq
    exact tagL_ne_tagR _ _ (congrArg Prod.fst heq).symm
  · rw [partner_tagR]
    intro heq
    exact tagL_ne_tagR _ _ (congrArg Prod.fst heq)

theorem IsFreeT.partner_inj {p q : ℕ × Fin 2} (hp : IsFreeT M N p) (hq : IsFreeT M N q)
    (h : partner σ p = partner σ q) : p = q := by
  rw [← hp.partner_partner (σ := σ), h, hq.partner_partner]

/-! ## Gluing -/

theorem glued_symm {a b : ℕ} (h : Glued M N σ a b) : Glued M N σ b a := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.symm⟩

theorem IsFreeT.glued {p : ℕ × Fin 2} (h : IsFreeT M N p) : Glued M N σ p.1 (partner σ p).1 := by
  rcases h.cases with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [partner_tagL]
    exact ⟨q, Or.inl ⟨rfl, rfl⟩⟩
  · rw [partner_tagR]
    refine ⟨σ.symm q, Or.inr ⟨rfl, ?_⟩⟩
    rw [Equiv.apply_symm_apply]

theorem glued_exists_free {a b : ℕ} (h : Glued M N σ a b) :
    ∃ i : Fin 2, IsFreeT M N (a, i) ∧ (partner σ (a, i)).1 = b := by
  obtain ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨q.1.2, isFreeT_tagL q, by rw [partner_tagL]⟩
  · refine ⟨(σ q).1.2, isFreeT_tagR (σ q), ?_⟩
    rw [partner_tagR, Equiv.symm_apply_apply]

theorem glued_mem_left {a b : ℕ} (h : Glued M N σ a b) : a ∈ unionEdges M N := by
  obtain ⟨i, hf, -⟩ := glued_exists_free h
  exact hf.mem

theorem glued_mem_right {a b : ℕ} (h : Glued M N σ a b) : b ∈ unionEdges M N :=
  glued_mem_left (glued_symm h)

/-! ## Threads -/

theorem mem_thread {a b : ℕ} :
    b ∈ thread M N σ a ↔ b ∈ unionEdges M N ∧ Relation.EqvGen (Glued M N σ) a b := by
  simp only [thread, mem_filter]

theorem self_mem_thread {a : ℕ} (ha : a ∈ unionEdges M N) : a ∈ thread M N σ a :=
  mem_thread.mpr ⟨ha, Relation.EqvGen.refl a⟩

theorem thread_subset (a : ℕ) : thread M N σ a ⊆ unionEdges M N := fun _ hb ↦ (mem_thread.mp hb).1

theorem thread_eq_of_mem {a b : ℕ} (hb : b ∈ thread M N σ a) : thread M N σ b = thread M N σ a := by
  have hab := (mem_thread.mp hb).2
  ext c
  rw [mem_thread, mem_thread]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, hab.trans _ _ _ h⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, (hab.symm _ _).trans _ _ _ h⟩

theorem mem_thread_comm {a b : ℕ} (ha : a ∈ unionEdges M N) (hb : b ∈ thread M N σ a) :
    a ∈ thread M N σ b := by
  rw [thread_eq_of_mem hb]
  exact self_mem_thread ha

/-- A set of tagged edges closed under gluing is a union of threads. -/
theorem eqvGen_mem_iff {S : Set ℕ} (hS : ∀ b ∈ S, ∀ c, Glued M N σ b c → c ∈ S) {a b : ℕ}
    (h : Relation.EqvGen (Glued M N σ) a b) : a ∈ S ↔ b ∈ S := by
  induction h with
  | rel x y hxy => exact ⟨fun hx ↦ hS x hx y hxy, fun hy ↦ hS y hy x (glued_symm hxy)⟩
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Codes of ends -/

/-- The code `2 a + i` of the end `i` of the tagged edge `a`. -/
def code (p : ℕ × Fin 2) : ℕ := 2 * p.1 + p.2

/-- The tagged end with a given code. -/
def decode (c : ℕ) : ℕ × Fin 2 := (c / 2, ⟨c % 2, Nat.mod_lt _ two_pos⟩)

@[simp] theorem decode_code (p : ℕ × Fin 2) : decode (code p) = p := by
  obtain ⟨a, i⟩ := p
  unfold decode code
  have hi := i.2
  refine Prod.ext ?_ (Fin.ext ?_) <;> simp <;> omega

theorem code_decode (c : ℕ) : code (decode c) = c := by
  unfold decode code
  simp only
  omega

theorem code_inj {p q : ℕ × Fin 2} (h : code p = code q) : p = q := by
  rw [← decode_code p, h, decode_code]

theorem mem_threadEnds {a c : ℕ} :
    c ∈ threadEnds M N σ a ↔
      (decode c).1 ∈ thread M N σ a ∧ (tagEnd M N (decode c).1 (decode c).2).isSome := by
  unfold threadEnds
  simp only [mem_image, mem_filter, mem_product, mem_univ, and_true]
  constructor
  · rintro ⟨p, ⟨hp, hs⟩, rfl⟩
    have : decode (2 * p.1 + ↑p.2) = p := decode_code p
    rw [this]
    exact ⟨hp, hs⟩
  · rintro ⟨hp, hs⟩
    exact ⟨decode c, ⟨hp, hs⟩, code_decode c⟩

theorem code_mem_threadEnds {a : ℕ} {p : ℕ × Fin 2} :
    code p ∈ threadEnds M N σ a ↔ p.1 ∈ thread M N σ a ∧ (tagEnd M N p.1 p.2).isSome := by
  rw [mem_threadEnds, decode_code]

theorem threadEnds_eq_of_mem {a b : ℕ} (hb : b ∈ thread M N σ a) :
    threadEnds M N σ b = threadEnds M N σ a := by
  unfold threadEnds
  rw [thread_eq_of_mem hb]

/-! ## The walk along a thread -/

/-- The other end of the same tagged edge. -/
def exitE (p : ℕ × Fin 2) : ℕ × Fin 2 := (p.1, Fin.rev p.2)

@[simp] theorem exitE_exitE (p : ℕ × Fin 2) : exitE (exitE p) = p := by
  simp [exitE]

theorem exitE_ne (p : ℕ × Fin 2) : exitE p ≠ p := by
  intro h
  exact fin2_rev_ne p.2 (congrArg Prod.snd h)

theorem exitE_inj {p q : ℕ × Fin 2} (h : exitE p = exitE q) : p = q := by
  rw [← exitE_exitE p, h, exitE_exitE]

variable (σ) in
/-- The walk along a thread: from the end `p`, leave the edge at its other end and jump to the
partner of that end. -/
noncomputable def walk (p₀ : ℕ × Fin 2) : ℕ → ℕ × Fin 2
  | 0 => p₀
  | n + 1 => partner σ (exitE (walk p₀ n))

@[simp] theorem walk_zero (p₀ : ℕ × Fin 2) : walk σ p₀ 0 = p₀ := rfl

theorem walk_succ (p₀ : ℕ × Fin 2) (n : ℕ) :
    walk σ p₀ (n + 1) = partner σ (exitE (walk σ p₀ n)) := rfl

/-- A walk from an end at a vertex reaches an end at a vertex. -/
theorem walk_terminates {p₀ : ℕ × Fin 2} (hp₀ : IsVertT M N p₀) :
    ∃ n, ¬ IsFreeT M N (exitE (walk σ p₀ n)) := by
  by_contra hcon'
  have hcon : ∀ n, IsFreeT M N (exitE (walk σ p₀ n)) := fun n ↦ by
    by_contra h
    exact hcon' ⟨n, h⟩
  have hfree : ∀ n, IsFreeT M N (walk σ p₀ (n + 1)) := fun n ↦ (hcon n).isFree_partner
  have hstep : ∀ m n, walk σ p₀ (m + 1) = walk σ p₀ (n + 1) → walk σ p₀ m = walk σ p₀ n := by
    intro m n h
    rw [walk_succ, walk_succ] at h
    exact exitE_inj ((hcon m).partner_inj (hcon n) h)
  have hzero : ∀ n, walk σ p₀ 0 ≠ walk σ p₀ (n + 1) := by
    intro n h
    rw [walk_zero] at h
    exact hp₀.not_free (h ▸ hfree n)
  have hinj : ∀ m n, walk σ p₀ m = walk σ p₀ n → m = n := by
    intro m
    induction m with
    | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ n => exact absurd h (hzero n)
    | succ m ih =>
      intro n h
      cases n with
      | zero => exact absurd h.symm (hzero m)
      | succ n => rw [ih n (hstep m n h)]
  have hmem : ∀ n, walk σ p₀ n ∈ unionEdges M N ×ˢ (univ : Finset (Fin 2)) := by
    intro n
    rw [mem_product]
    refine ⟨?_, mem_univ _⟩
    cases n with
    | zero => exact hp₀.1
    | succ n => exact (hfree n).mem
  let f : ℕ → (unionEdges M N ×ˢ (univ : Finset (Fin 2)) : Finset (ℕ × Fin 2)) :=
    fun n ↦ ⟨walk σ p₀ n, hmem n⟩
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact hmn (hinj m n (congrArg Subtype.val h))

/-- The first stop of the walk. -/
theorem exists_stop {p₀ : ℕ × Fin 2} (hp₀ : IsVertT M N p₀) :
    ∃ t, ¬ IsFreeT M N (exitE (walk σ p₀ t)) ∧ ∀ n < t, IsFreeT M N (exitE (walk σ p₀ n)) := by
  classical
  have h := walk_terminates (σ := σ) hp₀
  exact ⟨Nat.find h, Nat.find_spec h, fun n hn ↦ not_not.mp (Nat.find_min h hn)⟩

section Stop

variable {p₀ : ℕ × Fin 2} (hp₀ : IsVertT M N p₀) {t : ℕ}
  (hstop : ¬ IsFreeT M N (exitE (walk σ p₀ t))) (hrun : ∀ n < t, IsFreeT M N (exitE (walk σ p₀ n)))

include hrun in
theorem walk_free {n : ℕ} (h1 : 1 ≤ n) (ht : n ≤ t) : IsFreeT M N (walk σ p₀ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [walk_succ]
  exact (hrun m (by omega)).isFree_partner

include hp₀ hrun in
theorem walk_mem {n : ℕ} (ht : n ≤ t) : (walk σ p₀ n).1 ∈ unionEdges M N := by
  cases n with
  | zero => exact hp₀.1
  | succ n => exact (walk_free hrun (by omega) ht).mem

include hrun in
theorem walk_eqvGen {n : ℕ} (ht : n ≤ t) :
    Relation.EqvGen (Glued M N σ) p₀.1 (walk σ p₀ n).1 := by
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    refine (ih (by omega)).trans _ _ _ (Relation.EqvGen.rel _ _ ?_)
    rw [walk_succ]
    exact (hrun n (by omega)).glued

include hp₀ hstop hrun in
/-- The edges visited by the walk are closed under gluing. -/
theorem walk_closed :
    ∀ b ∈ ((range (t + 1)).image fun n ↦ (walk σ p₀ n).1 : Set ℕ), ∀ c, Glued M N σ b c →
      c ∈ ((range (t + 1)).image fun n ↦ (walk σ p₀ n).1 : Set ℕ) := by
  intro b hb c hbc
  simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hb ⊢
  obtain ⟨n, hn, rfl⟩ := hb
  obtain ⟨i, hfi, hpi⟩ := glued_exists_free hbc
  rcases fin2_eq_or_rev (walk σ p₀ n).2 i with hi | hi
  · -- the end `i` is the end through which the walk entered
    have hq : ((walk σ p₀ n).1, i) = walk σ p₀ n := Prod.ext rfl hi
    rw [hq] at hfi hpi
    cases n with
    | zero => exact absurd hfi hp₀.not_free
    | succ m =>
      refine ⟨m, by omega, ?_⟩
      rw [← hpi, walk_succ, (hrun m (by omega)).partner_partner]
      rfl
  · -- the end `i` is the exit end
    have hq : ((walk σ p₀ n).1, i) = exitE (walk σ p₀ n) := Prod.ext rfl hi
    rw [hq] at hfi hpi
    have hnt : n < t := by
      by_contra hnt
      have : n = t := by omega
      subst this
      exact hstop hfi
    exact ⟨n + 1, by omega, by rw [walk_succ]; exact hpi⟩

include hp₀ hstop hrun in
theorem thread_walk :
    thread M N σ p₀.1 = (range (t + 1)).image fun n ↦ (walk σ p₀ n).1 := by
  ext b
  rw [mem_thread]
  constructor
  · rintro ⟨-, h⟩
    have h0 : p₀.1 ∈ ((range (t + 1)).image fun n ↦ (walk σ p₀ n).1 : Set ℕ) := by
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨0, by omega, rfl⟩
    have := (eqvGen_mem_iff (walk_closed hp₀ hstop hrun) h).mp h0
    simpa using this
  · intro hb
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
    rw [mem_range] at hn
    exact ⟨walk_mem hp₀ hrun (by omega), walk_eqvGen hrun (by omega)⟩

include hp₀ hstop hrun in
/-- The ends at vertices of the thread: the start and the stop. -/
theorem vert_of_thread {q : ℕ × Fin 2} (hq : q.1 ∈ thread M N σ p₀.1)
    (hs : (tagEnd M N q.1 q.2).isSome) : q = p₀ ∨ q = exitE (walk σ p₀ t) := by
  rw [thread_walk hp₀ hstop hrun] at hq
  obtain ⟨n, hn, hqn⟩ := mem_image.mp hq
  rw [mem_range] at hn
  have hqu : q.1 ∈ unionEdges M N := hqn ▸ walk_mem hp₀ hrun (by omega)
  have hqv : ¬ IsFreeT M N q := fun hf ↦ (isFreeT_iff hqu).mp hf hs
  rcases fin2_eq_or_rev (walk σ p₀ n).2 q.2 with hi | hi
  · have : q = walk σ p₀ n := Prod.ext hqn.symm hi
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · left; rw [this, h0, walk_zero]
    · exact absurd (this ▸ walk_free hrun hpos (by omega)) hqv
  · have : q = exitE (walk σ p₀ n) := Prod.ext hqn.symm hi
    rcases Nat.lt_or_ge n t with hlt | hge
    · exact absurd (this ▸ hrun n hlt) hqv
    · right; rw [this, show n = t by omega]

include hp₀ hstop hrun in
theorem stop_isVert : IsVertT M N (exitE (walk σ p₀ t)) :=
  isVertT_of_not_free (walk_mem hp₀ hrun le_rfl) hstop

include hrun in
/-- The stop differs from the start (the walk is not a palindrome). -/
theorem start_ne_stop : p₀ ≠ exitE (walk σ p₀ t) := by
  intro heq
  have hpal : ∀ k ≤ t, walk σ p₀ k = exitE (walk σ p₀ (t - k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using heq
    | succ k ih =>
      intro hk
      rw [walk_succ, ih (by omega), exitE_exitE]
      obtain ⟨m, hm⟩ : ∃ m, t - k = m + 1 := ⟨t - k - 1, by omega⟩
      rw [hm, walk_succ, (hrun m (by omega)).partner_partner, show t - (k + 1) = m by omega]
  rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · have := hpal m (by omega)
    rw [show t - m = m by omega] at this
    exact exitE_ne _ this.symm
  · have h1 := hpal (m + 1) (by omega)
    rw [show t - (m + 1) = m by omega, walk_succ] at h1
    exact (hrun m (by omega)).partner_ne h1

end Stop

/-- **Every thread with an end at a vertex has exactly two ends at vertices.** -/
theorem card_threadEnds {a : ℕ} (hne : (threadEnds M N σ a).Nonempty) :
    (threadEnds M N σ a).card = 2 := by
  obtain ⟨c, hc⟩ := hne
  rw [mem_threadEnds] at hc
  set p₀ := decode c
  have hp₀ : IsVertT M N p₀ := ⟨thread_subset a hc.1, hc.2⟩
  have hth : thread M N σ p₀.1 = thread M N σ a := thread_eq_of_mem hc.1
  rw [← threadEnds_eq_of_mem hc.1]
  obtain ⟨t, hstop, hrun⟩ := exists_stop (σ := σ) hp₀
  have hq := stop_isVert hp₀ hstop hrun
  have hne := start_ne_stop hrun
  have heq : threadEnds M N σ p₀.1 = {code p₀, code (exitE (walk σ p₀ t))} := by
    ext d
    rw [mem_threadEnds, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases vert_of_thread hp₀ hstop hrun h1 h2 with h | h
      · left; rw [← h, code_decode]
      · right; rw [← h, code_decode]
    · rintro (rfl | rfl)
      · rw [decode_code]
        exact ⟨self_mem_thread hp₀.1, hp₀.2⟩
      · rw [decode_code]
        refine ⟨?_, hq.2⟩
        rw [thread_walk hp₀ hstop hrun]
        exact mem_image.mpr ⟨t, mem_range.mpr (by omega), rfl⟩
  rw [heq, card_pair (fun h ↦ hne (code_inj h))]

end Thread

end JunctionAux
end PrimitiveSnark
end GraphPuzzles
