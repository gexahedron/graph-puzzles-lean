module

public import GraphPuzzles.EvenCycles.AlgoCycle1

@[expose] public section

/-!
# Lemma 7.1, part 2: cycles as lists, depth-first search for a cycle, paths

A cycle is a list `c` of distinct vertices in cyclic order (`CycL F c`: at least three vertices,
consecutive ones adjacent, the last adjacent to the first); its vertex set is `c.toFinset`,
its bit vector `cmask c`.

* `dfsV adj n A s`: the depth-first search for a cycle in `G[A]` from `s`, for `G[A]` of
  minimum degree at least `2` (the paper's "cycle found by depth-first search"). The search
  goes from the current vertex to a neighbour in `A` other than the previous vertex; in a graph
  of minimum degree `2` this is always possible, so the search never backtracks, and it stops at
  the first vertex met twice, closing the cycle (`dfsV_spec`).
* `pathV n adj A a b`: a path from `a` to `b` in `G[A]`, by breadth-first layers
  `L₀ = {a}, L_{k+1} = L_k ∪ N(L_k) ∩ A` and backtracking from `b` (`pathV_spec`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

/-! ### Bit vectors of lists -/

/-- The bit vector of the elements of a list. -/
def cmask (c : List ℕ) : ℕ := c.foldl (fun acc k => acc ||| 2 ^ k) 0

theorem testBit_foldl_cmask (c : List ℕ) (acc i : ℕ) :
    (c.foldl (fun acc k => acc ||| 2 ^ k) acc).testBit i = (acc.testBit i || decide (i ∈ c)) := by
  induction c generalizing acc with
  | nil => simp
  | cons a c ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [List.mem_cons]
    by_cases h1 : i = a <;> simp [h1, eq_comm]

theorem testBit_cmask (c : List ℕ) (i : ℕ) : (cmask c).testBit i = decide (i ∈ c) := by
  unfold cmask; rw [testBit_foldl_cmask]; simp

theorem dec_cmask {c : List ℕ} (h : ∀ x ∈ c, x < n) : dec n (cmask c) = c.toFinset := by
  ext k; simp only [mem_dec, testBit_cmask, decide_eq_true_eq, List.mem_toFinset]
  exact ⟨fun h' => h'.2, fun h' => ⟨h k h', h'⟩⟩

theorem cmask_lt {c : List ℕ} (h : ∀ x ∈ c, x < n) : cmask c < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_cmask]
  simp only [decide_eq_false_iff_not]
  intro hm; have := h i hm; omega

/-! ### Cycle lists -/

/-- `c` lists the vertices of a cycle of `G` in cyclic order. -/
def CycL (F : Frame ℕ) (c : List ℕ) : Prop :=
  c.Nodup ∧ 3 ≤ c.length ∧ (c ++ c.take 1).IsChain (fadj F)

theorem CycL.mk {c : List ℕ} (hnd : c.Nodup) (h3 : 3 ≤ c.length) (hch : c.IsChain (fadj F))
    (hcl : ∀ x ∈ c.getLast?, ∀ y ∈ c.head?, fadj F x y) : CycL F c := by
  refine ⟨hnd, h3, hch.append ?_ ?_⟩
  · cases c with
    | nil => exact List.IsChain.nil
    | cons a l => simp
  · intro x hx y hy
    refine hcl x hx y ?_
    cases c with
    | nil => simp at hx
    | cons a l => simpa using hy

theorem CycL.chain {c : List ℕ} (h : CycL F c) : c.IsChain (fadj F) := h.2.2.left_of_append

theorem CycL.close {c : List ℕ} (h : CycL F c) {x y : ℕ} (hx : x ∈ c.getLast?)
    (hy : y ∈ c.head?) : fadj F x y := by
  have := (List.isChain_append.mp h.2.2).2.2 x hx y
  cases c with
  | nil => simp at hx
  | cons a l => exact this (by simpa using hy)

/-- Consecutive vertices of a cycle (cyclically) are adjacent. -/
theorem CycL.adj_succ {c : List ℕ} (h : CycL F c) (i : ℕ) (hi : i < c.length) :
    fadj F c[i] (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
  by_cases hlt : i + 1 < c.length
  · have e : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hlt
    simp only [e]
    exact h.chain.getElem i hlt
  · have hi' : i = c.length - 1 := by omega
    have e : (i + 1) % c.length = 0 := by rw [show i + 1 = c.length by omega, Nat.mod_self]
    simp only [e]
    refine h.close ?_ ?_
    · rw [List.getLast?_eq_getElem?]; simp [hi']
    · rw [List.head?_eq_getElem?]; simp

theorem CycL.adj_pred {c : List ℕ} (h : CycL F c) (i : ℕ) (hi : i < c.length) :
    fadj F c[i] (c[(i + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
  have hL := h.2.1
  set j := (i + c.length - 1) % c.length with hj
  have hjl : j < c.length := Nat.mod_lt _ (by omega)
  have hsucc : (j + 1) % c.length = i := by
    rw [hj, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + c.length - 1 + 1 = i + c.length by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have := h.adj_succ j hjl
  simp only [hsucc] at this
  exact fadj_symm this

theorem CycL.succ_ne {c : List ℕ} (h : CycL F c) (i : ℕ) (hi : i < c.length) :
    (i + 1) % c.length ≠ (i + c.length - 1) % c.length ∧ (i + 1) % c.length ≠ i ∧
      (i + c.length - 1) % c.length ≠ i := by
  have hL := h.2.1
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : i + 1 < c.length
    · rw [Nat.mod_eq_of_lt h1]
      by_cases h2 : i = 0
      · subst h2; rw [show 0 + c.length - 1 = c.length - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i + 1 = c.length by omega, Nat.mod_self,
        show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases h1 : i + 1 < c.length
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [show i + 1 = c.length by omega, Nat.mod_self]; omega
  · by_cases h2 : i = 0
    · subst h2; rw [show 0 + c.length - 1 = c.length - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega

/-- Every vertex of a cycle has two neighbours on it. -/
theorem CycL.two_le_dg {c : List ℕ} (h : CycL F c) {v : ℕ} (hv : v ∈ c) :
    2 ≤ F.dg c.toFinset v := by
  classical
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hne := h.succ_ne i hi
  have hL := h.2.1
  have hinj : c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) ≠
      c[(i + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
    intro he
    exact hne.1 ((List.Nodup.getElem_inj_iff h.1).mp he)
  have := card_le_dg (F := F) (A := c.toFinset)
    (S := {c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)),
      c[(i + c.length - 1) % c.length]'(Nat.mod_lt _ (by omega))}) (v := c[i])
    (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
    (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact h.adj_succ i hi
      · exact h.adj_pred i hi)
  rwa [Finset.card_pair hinj] at this

/-- The vertex set of a chain of adjacent vertices is connected. -/
theorem rconn_of_chain : ∀ {l : List ℕ}, l.IsChain (fadj F) → F.RConn l.toFinset
  | [], _ => by intro X hX hne; exact absurd (Finset.subset_empty.mp hX) hne.ne_empty
  | [a], _ => by simpa using Frame.rconn_singleton (F := F) a
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := rconn_of_chain h.2
    rw [List.toFinset_cons]
    refine ih.insert (dg_pos_iff.mpr ⟨b, ?_, h.1⟩)
    simp

theorem CycL.rconn {c : List ℕ} (h : CycL F c) : F.RConn c.toFinset := rconn_of_chain h.chain

theorem CycL.md2 {c : List ℕ} (h : CycL F c) : F.MD2 c.toFinset := by
  refine ⟨?_, fun v hv => h.two_le_dg (List.mem_toFinset.mp hv)⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by have := h.2.1; omega : 0 < c.length)
  exact ⟨x, List.mem_toFinset.mpr hx⟩

/-! ### Depth-first search for a cycle -/

/-- The next vertex: the largest neighbour of `cur` in `A` other than the previous vertex. -/
def nextV (adj : List ℕ) (A cur : ℕ) : List ℕ → ℕ
  | [] => (nb adj cur &&& A).log2
  | prev :: _ => (sd (nb adj cur &&& A) (2 ^ prev)).log2

/-- The walk, the current vertex first; stops at the first repeated vertex. -/
def walkV (adj : List ℕ) (A : ℕ) : ℕ → List ℕ → List ℕ
  | 0, p => p
  | _ + 1, [] => []
  | f + 1, cur :: rest =>
    if nextV adj A cur rest ∈ cur :: rest then
      (cur :: rest).take ((cur :: rest).idxOf (nextV adj A cur rest) + 1)
    else walkV adj A f (nextV adj A cur rest :: cur :: rest)

/-- **Depth-first search for a cycle** in `G[A]` from `s`. -/
def dfsV (adj : List ℕ) (n A s : ℕ) : List ℕ := walkV adj A (n + 1) [s]

section DFS

variable (he : AdjEnc F n adj) (hs : F.Simple) {A : ℕ}
  (hmd : ∀ y ∈ dec n A, 2 ≤ F.dg (dec n A) y)
include he hs hmd

theorem card_nbrs_ge {v : ℕ} (hv : v ∈ dec n A) : 2 ≤ (dec n (nb adj v &&& A)).card := by
  have hvn := (mem_dec.mp hv).1
  refine (hmd v hv).trans (dg_le_card hs ((mem_vs he).mpr hvn) fun u hu hadj => ?_)
  rw [dec_and]; exact Finset.mem_inter.mpr ⟨(mem_dec_nb he hvn).mpr hadj, hu⟩

theorem nextV_spec {cur : ℕ} (hcur : cur ∈ dec n A) (rest : List ℕ) :
    nextV adj A cur rest ∈ dec n A ∧ fadj F cur (nextV adj A cur rest) ∧
      ∀ prev ∈ rest.head?, nextV adj A cur rest ≠ prev := by
  have hcn := (mem_dec.mp hcur).1
  have h2 := card_nbrs_ge he hs hmd hcur
  have hlt : nb adj cur &&& A < 2 ^ n := and_lt (nb_lt he cur)
  cases rest with
  | nil =>
    have hne : nb adj cur &&& A ≠ 0 := by
      intro h0; rw [h0, dec_zero] at h2; simp at h2
    have hm := testBit_log2_mem hlt hne
    rw [dec_and] at hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hm
    exact ⟨hm2, (mem_dec_nb he hcn).mp hm1, by simp⟩
  | cons prev rest =>
    have hne : sd (nb adj cur &&& A) (2 ^ prev) ≠ 0 := by
      intro h0
      have : dec n (nb adj cur &&& A) ⊆ {prev} := by
        intro x hx
        have : x ∈ dec n (sd (nb adj cur &&& A) (2 ^ prev)) ∨ x = prev := by
          by_cases hxp : x = prev
          · exact Or.inr hxp
          · left; rw [dec_sd]; refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
            simp [Nat.testBit_two_pow]; intro _ h; exact hxp h.symm
        rcases this with h | h
        · rw [h0, dec_zero] at h; simp at h
        · exact Finset.mem_singleton.mpr h
      have := Finset.card_le_card this
      simp at this; omega
    have hm := testBit_log2_mem (sd_lt hlt) hne
    rw [dec_sd, dec_and] at hm
    obtain ⟨hm1, hm3⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hm1
    refine ⟨hm2, (mem_dec_nb he hcn).mp hm1, ?_⟩
    intro p hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp
    intro hEq
    apply hm3
    simp only [nextV] at hEq
    rw [hEq]
    exact mem_dec.mpr ⟨(mem_dec.mp hm2).1 |> fun _ => by
      have := (mem_dec.mp hm2).1; rw [hEq] at this; exact this, by simp⟩

/-- The invariant of the walk. -/
def WalkInv (F : Frame ℕ) (n A : ℕ) (p : List ℕ) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain (fadj F) ∧ ∀ y ∈ p, y ∈ dec n A

theorem walkV_spec : ∀ (f : ℕ) (p : List ℕ), WalkInv F n A p → n + 1 ≤ p.length + f →
    CycL F (walkV adj A f p) ∧ ∀ y ∈ walkV adj A f p, y ∈ dec n A
  | 0, p, hinv, hf => by
    exfalso
    have : p.toFinset ⊆ Finset.range n := fun y hy =>
      Finset.mem_range.mpr (mem_dec.mp (hinv.2.2.2 y (List.mem_toFinset.mp hy))).1
    have := Finset.card_le_card this
    rw [List.toFinset_card_of_nodup hinv.2.1, Finset.card_range] at this
    omega
  | _ + 1, [], hinv, _ => absurd rfl hinv.1
  | f + 1, cur :: rest, hinv, hf => by
    obtain ⟨-, hnd, hch, hA⟩ := hinv
    have hcur : cur ∈ dec n A := hA cur List.mem_cons_self
    obtain ⟨hxA, hxadj, hxprev⟩ := nextV_spec he hs hmd hcur rest
    set x := nextV adj A cur rest with hx
    unfold walkV
    rw [← hx]
    split
    · next hmem =>
      set i := (cur :: rest).idxOf x with hi
      have hil : i < (cur :: rest).length := List.idxOf_lt_length_of_mem hmem
      have hget : (cur :: rest)[i] = x := List.getElem_idxOf hil
      have hi0 : i ≠ 0 := by
        intro h0
        have : (cur :: rest)[0] = x := by simp only [← hget, h0]
        simp only [List.getElem_cons_zero] at this
        exact fadj_irrefl he (mem_dec.mp hcur).1 (this ▸ hxadj)
      have hi1 : i ≠ 1 := by
        intro h1
        cases rest with
        | nil => simp at hil; omega
        | cons prev rest' =>
          have : (cur :: prev :: rest')[1] = x := by simp only [← hget, h1]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
          exact hxprev prev (by simp) this.symm
      refine ⟨CycL.mk (hnd.sublist (List.take_sublist _ _)) ?_ (hch.take _) ?_, fun y hy =>
        hA y (List.mem_of_mem_take hy)⟩
      · rw [List.length_take]; omega
      · intro a ha b hb
        rw [List.getLast?_take] at ha
        simp only [show i + 1 ≠ 0 by omega, ite_false, show i + 1 - 1 = i by omega,
          List.getElem?_eq_getElem hil, Option.some_or, Option.mem_def,
          Option.some.injEq] at ha
        rw [List.head?_take] at hb
        simp only [show i + 1 ≠ 0 by omega, ite_false, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hb
        subst hb
        rw [← ha, hget]
        exact fadj_symm hxadj
    · next hmem =>
      refine walkV_spec f (x :: cur :: rest) ⟨by simp, List.nodup_cons.mpr ⟨hmem, hnd⟩, ?_, ?_⟩ ?_
      · exact List.IsChain.cons_cons (fadj_symm hxadj) hch
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hxA
        · exact hA y hy
      · simp only [List.length_cons] at hf ⊢; omega

theorem dfsV_spec {s : ℕ} (hsA : s ∈ dec n A) :
    CycL F (dfsV adj n A s) ∧ ∀ y ∈ dfsV adj n A s, y ∈ dec n A :=
  walkV_spec he hs hmd (n + 1) [s] ⟨by simp, by simp, by simp, by simpa using hsA⟩ (by simp)

end DFS

/-! ### Paths by breadth-first layers -/

/-- The layers `L_k = (expand)^k {a}`, `k ≤ n`. -/
def layersV (n : ℕ) (adj : List ℕ) (A a : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun k => (expandV n adj A n n)^[k] (2 ^ a)

/-- Backtracking through the layers. -/
def backV (adj : List ℕ) (Ls : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, cur, acc =>
    if (Ls.getD k 0).testBit cur then backV adj Ls k cur acc
    else backV adj Ls k (nb adj cur &&& Ls.getD k 0).log2 ((nb adj cur &&& Ls.getD k 0).log2 :: acc)

/-- **A path from `a` to `b`** in `G[A]`. -/
def pathV (n : ℕ) (adj : List ℕ) (A a b : ℕ) : List ℕ := backV adj (layersV n adj A a) n b [b]

/-- A path list: distinct vertices, consecutive ones adjacent. -/
def PathL (F : Frame ℕ) (l : List ℕ) : Prop := l.Nodup ∧ l.IsChain (fadj F)

section Path

variable (he : AdjEnc F n adj) {A a : ℕ} (ha : a ∈ dec n A)
include he ha

theorem getD_layersV {k : ℕ} (hk : k ≤ n) :
    (layersV n adj A a).getD k 0 = (expandV n adj A n n)^[k] (2 ^ a) := by
  unfold layersV
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem backV_spec : ∀ (k : ℕ) (cur : ℕ) (rest : List ℕ), k ≤ n →
    cur ∈ dec n ((expandV n adj A n n)^[k] (2 ^ a)) →
    (∀ y ∈ rest, y ∉ dec n ((expandV n adj A n n)^[k] (2 ^ a))) →
    PathL F (cur :: rest) → (∀ y ∈ cur :: rest, y ∈ dec n A) →
    ∃ l, backV adj (layersV n adj A a) k cur (cur :: rest) = a :: l ∧
      PathL F (a :: l) ∧ (∀ y ∈ a :: l, y ∈ dec n A) ∧ (a :: l).getLast? = (cur :: rest).getLast?
  | 0, cur, rest, _, hcur, _, hP, hA => by
    rw [Function.iterate_zero_apply, dec_single (mem_dec.mp ha).1] at hcur
    rw [Finset.mem_singleton.mp hcur]
    exact ⟨rest, rfl, by rw [← Finset.mem_singleton.mp hcur]; exact hP,
      by rw [← Finset.mem_singleton.mp hcur]; exact hA, rfl⟩
  | k + 1, cur, rest, hk, hcur, hrest, hP, hA => by
    set L := (expandV n adj A n n)^[k] (2 ^ a) with hL
    have hLs : (layersV n adj A a).getD k 0 = L := getD_layersV he ha (by omega)
    have hsub : dec n L ⊆ dec n ((expandV n adj A n n)^[k + 1] (2 ^ a)) := by
      rw [Function.iterate_succ_apply']; exact dec_expandV_mono A n n L
    unfold backV
    rw [hLs]
    split
    · next hbit =>
      exact backV_spec k cur rest (by omega) (mem_dec.mpr ⟨(mem_dec.mp hcur).1, hbit⟩)
        (fun y hy h => hrest y hy (hsub h)) hP hA
    · next hbit =>
      have hcn := (mem_dec.mp hcur).1
      rw [Function.iterate_succ_apply', mem_dec] at hcur
      obtain ⟨x, hxn, hxL, hnbx, -⟩ : ∃ x < n, L.testBit x = true ∧
          (nbEx adj n n x).testBit cur = true ∧ A.testBit cur = true := by
        rcases (testBit_expandV A n n L cur).mp hcur.2 with h | h
        · exact absurd h (by simpa using hbit)
        · exact h
      have hxc : fadj F x cur := ((testBit_nbEx he hxn cur).mp hnbx).1
      have hLlt : L < 2 ^ n := iter_lt he ha k
      have hne : nb adj cur &&& L ≠ 0 := by
        intro h0
        have : x ∈ dec n (nb adj cur &&& L) := by
          rw [dec_and]
          exact Finset.mem_inter.mpr ⟨(mem_dec_nb he hcn).mpr (fadj_symm hxc),
            mem_dec.mpr ⟨hxn, hxL⟩⟩
        rw [h0, dec_zero] at this; simp at this
      have hm := testBit_log2_mem (and_lt' hLlt) hne
      rw [dec_and] at hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_inter.mp hm
      set p := (nb adj cur &&& L).log2
      have hpc : fadj F cur p := (mem_dec_nb he hcn).mp hm1
      have hpA : p ∈ dec n A := iter_sub he ha k hm2
      have h1 : ∀ y ∈ cur :: rest, y ∉ dec n L := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · intro h; exact hbit (mem_dec.mp h).2
        · exact fun h => hrest y hy (hsub h)
      have h2 : PathL F (p :: cur :: rest) := by
        refine ⟨List.nodup_cons.mpr ⟨?_, hP.1⟩, List.IsChain.cons_cons (fadj_symm hpc) hP.2⟩
        intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · rw [← h] at hbit; exact hbit (mem_dec.mp hm2).2
        · exact hrest p h (hsub hm2)
      have h3 : ∀ y ∈ p :: cur :: rest, y ∈ dec n A := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hpA
        · exact hA y hy
      obtain ⟨l, e1, e2, e3, e4⟩ := backV_spec k p (cur :: rest) (by omega) hm2 h1 h2 h3
      exact ⟨l, e1, e2, e3, by rw [e4]; simp⟩

/-- **Specification of the path**: if `b` lies in the component of `a` in `G[A]`, then
`pathV` lists a path of `G[A]` from `a` to `b`. -/
theorem pathV_spec {b : ℕ} (hb : b ∈ dec n (cyCompV n adj A n n a)) :
    ∃ l, pathV n adj A a b = a :: l ∧ PathL F (a :: l) ∧ (∀ y ∈ a :: l, y ∈ dec n A) ∧
      (a :: l).getLast? = some b := by
  obtain ⟨l, h1, h2, h3, h4⟩ := backV_spec he ha n b [] le_rfl hb (by simp)
    ⟨by simp, by simp⟩ (by intro y hy; rw [List.mem_singleton.mp hy]; exact comp_sub he ha hb)
  exact ⟨l, h1, h2, h3, by rw [h4]; rfl⟩

end Path

end GraphPuzzles.EvenCycles.Algo
