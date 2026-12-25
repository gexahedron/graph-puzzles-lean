module

public import GraphPuzzles.EvenCycles.AlgoCycleT1

@[expose] public section

/-!
# Lemma 7.1, timed layer 2: depth-first search, paths, arcs and chords

Timed versions of `dfsV`, `pathV`, `arcIn`/`arcOut`/`shortArc`, `chordM`, `findChordV`,
`firstPos`, `outV`, `Rv`, `chordStep`, `compStep` (`AlgoCycle2`–`AlgoCycle4`, `AlgoCycle8`),
with `val_*` lemmas and cost bounds in `W = n + 1`.
-/

-- Use the simplified test when splitting on the result of a `Timed` computation.
set_option backward.split false

namespace GraphPuzzles.EvenCycles.Algo

open Timed

theorem getD_mem_or {α : Type*} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some x => left; exact List.mem_of_getElem? h

theorem getD_le {n : ℕ} {c : List ℕ} (hc : ∀ y ∈ c, y ≤ n) (i : ℕ) : c.getD i 0 ≤ n := by
  rcases getD_mem_or c i 0 with h | h
  · exact hc _ h
  · rw [h]; omega

theorem getD_up {n : ℕ} {L : List ℕ} (hL : ∀ x ∈ L, x < 2 ^ (n + 1)) (i : ℕ) :
    L.getD i 0 < 2 ^ (n + 1) := by
  rcases getD_mem_or L i 0 with h | h
  · exact hL _ h
  · rw [h]; positivity

/-! ### Depth-first search -/

/-- `nextV`, timed. -/
def tnextT (adj : List ℕ) (A cur : ℕ) : List ℕ → Timed ℕ
  | [] => do
    let x ← tnb adj cur
    let y ← tand x A
    tlog2 y
  | prev :: _ => do
    let x ← tnb adj cur
    let y ← tand x A
    let s ← tsingle prev
    let z ← tsd y s
    tlog2 z

/-- `walkV`, timed. -/
def twalkT (adj : List ℕ) (A : ℕ) : ℕ → List ℕ → Timed (List ℕ)
  | 0, p => pure p
  | _ + 1, [] => pure []
  | f + 1, cur :: rest => do
    let x ← tnextT adj A cur rest
    let m ← telem x (cur :: rest)
    if m then do
      let i ← tidxOf (cur :: rest) x
      ttake (cur :: rest) (i + 1)
    else twalkT adj A f (x :: cur :: rest)

/-- `dfsV`, timed. -/
def tdfsT (adj : List ℕ) (n A s : ℕ) : Timed (List ℕ) := twalkT adj A (n + 1) [s]

@[simp] theorem val_tnextT (adj : List ℕ) (A cur : ℕ) (p : List ℕ) :
    (tnextT adj A cur p).val = nextV adj A cur p := by
  cases p <;> rfl

theorem val_twalkT (adj : List ℕ) (A : ℕ) (f : ℕ) (p : List ℕ) :
    (twalkT adj A f p).val = walkV adj A f p := by
  induction f generalizing p with
  | zero => rfl
  | succ f ih =>
    cases p with
    | nil => rfl
    | cons cur rest =>
      unfold twalkT walkV
      simp only [val_bind, val_tnextT, val_telem]
      by_cases h : nextV adj A cur rest ∈ cur :: rest
      · simp only [h, decide_true, ite_true, val_bind, val_tidxOf, val_ttake]
      · simp only [h, decide_false, ite_false, Bool.false_eq_true]; exact ih _

@[simp] theorem val_tdfsT (adj : List ℕ) (n A s : ℕ) : (tdfsT adj n A s).val = dfsV adj n A s :=
  val_twalkT adj A (n + 1) [s]

section DFS

variable {n : ℕ} {adj : List ℕ} (hb : AdjB n adj)
include hb

theorem nextV_le (A cur : ℕ) (p : List ℕ) : nextV adj A cur p ≤ n := by
  cases p with
  | nil => exact log2_le (and_up (hb.nb_up cur))
  | cons prev _ => exact log2_le (sd_up (and_up (hb.nb_up cur)))

theorem cost_tnextT {A cur : ℕ} {p : List ℕ} (hA : A < 2 ^ (n + 1)) (hp : ∀ y ∈ p, y ≤ n) :
    (tnextT adj A cur p).cost ≤ 9 * (n + 1) := by
  have h1 := bitLen_le (hb.nb_up cur)
  have h2 := bitLen_le hA
  have h3 := bitLen_le (and_up (T := A) (hb.nb_up cur))
  cases p with
  | nil =>
    simp only [tnextT, cost_bind, hb.cost_tnb, cost_tand, cost_tlog2, val_tnb, val_tand]
    omega
  | cons prev _ =>
    have hpv := hp prev (by simp)
    have h4 := cost_tsd (and_up (T := A) (hb.nb_up cur)) (single_up hpv)
    have h5 := bitLen_le (sd_up (T := 2 ^ prev) (and_up (T := A) (hb.nb_up cur)))
    simp only [tnextT, cost_bind, hb.cost_tnb, cost_tand, cost_tlog2, val_tnb, val_tand,
      cost_tsingle, val_tsingle, val_tsd]
    omega

theorem cost_twalkT {A : ℕ} (hA : A < 2 ^ (n + 1)) (K : ℕ) :
    ∀ (f : ℕ) (p : List ℕ), (∀ y ∈ p, y ≤ n) → p.length + f ≤ K →
      (twalkT adj A f p).cost ≤ f * (9 * (n + 1) + K + 1) + 2 * (K + 1)
  | 0, p, _, _ => by simp [twalkT]
  | f + 1, [], _, _ => by simp [twalkT]
  | f + 1, cur :: rest, hp, hK => by
    have h1 := cost_tnextT hb (cur := cur) (p := rest) hA (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hx := nextV_le hb A cur rest
    unfold twalkT
    simp only [cost_bind, val_tnextT, cost_telem, val_telem, List.length_cons] at hK ⊢
    split
    · simp only [cost_bind, cost_tidxOf, cost_ttake, List.length_cons]
      nlinarith
    · have ih := cost_twalkT hA K f (nextV adj A cur rest :: cur :: rest)
        (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact hp y hy)
        (by simp only [List.length_cons]; omega)
      nlinarith

theorem cost_tdfsT {A s : ℕ} (hA : A < 2 ^ (n + 1)) (hs : s ≤ n) :
    (tdfsT adj n A s).cost ≤ 18 * (n + 1) ^ 2 := by
  have := cost_twalkT hb hA (n + 2) (n + 1) [s] (by simpa using hs) (by simp; omega)
  unfold tdfsT
  nlinarith

end DFS

/-! ### Shortest paths -/

/-- `layersV`, timed. -/
def tlayersT (n : ℕ) (adj : List ℕ) (A a : ℕ) : Timed (List ℕ) := do
  let ks ← trange (n + 1)
  tmap (fun k => do
    let x ← tsingle a
    titer (texpandT n adj A n n) k x) ks

/-- `backV`, timed. -/
def tbackT (adj Ls : List ℕ) : ℕ → ℕ → List ℕ → Timed (List ℕ)
  | 0, _, acc => pure acc
  | k + 1, cur, acc => do
    let L ← tget Ls k 0
    let t ← ttest L cur
    if t then tbackT adj Ls k cur acc
    else do
      let x ← tnb adj cur
      let y ← tand x L
      let z ← tlog2 y
      tbackT adj Ls k z (z :: acc)

/-- `pathV`, timed. -/
def tpathT (n : ℕ) (adj : List ℕ) (A a b : ℕ) : Timed (List ℕ) := do
  let Ls ← tlayersT n adj A a
  tbackT adj Ls n b [b]

@[simp] theorem val_tlayersT (n : ℕ) (adj : List ℕ) (A a : ℕ) :
    (tlayersT n adj A a).val = layersV n adj A a := by
  simp only [tlayersT, val_bind, val_trange, val_tmap, val_tsingle, val_titer, val_texpandT,
    layersV]

theorem val_tbackT (adj Ls : List ℕ) (k cur : ℕ) (acc : List ℕ) :
    (tbackT adj Ls k cur acc).val = backV adj Ls k cur acc := by
  induction k generalizing cur acc with
  | zero => rfl
  | succ k ih =>
    unfold tbackT backV
    simp only [val_bind, val_tget, val_ttest]
    split
    · exact ih _ _
    · simp only [val_bind, val_tnb, val_tand, val_tlog2]
      exact ih _ _

@[simp] theorem val_tpathT (n : ℕ) (adj : List ℕ) (A a b : ℕ) :
    (tpathT n adj A a b).val = pathV n adj A a b := by
  simp only [tpathT, val_bind, val_tlayersT, val_tbackT, pathV]

theorem length_backV (adj Ls : List ℕ) (k cur : ℕ) (acc : List ℕ) :
    (backV adj Ls k cur acc).length ≤ acc.length + k := by
  induction k generalizing cur acc with
  | zero => simp [backV]
  | succ k ih =>
    unfold backV
    split
    · have := ih cur acc; omega
    · have := ih (nb adj cur &&& Ls.getD k 0).log2 ((nb adj cur &&& Ls.getD k 0).log2 :: acc)
      simp only [List.length_cons] at this; omega

theorem length_pathV (n : ℕ) (adj : List ℕ) (A a b : ℕ) : (pathV n adj A a b).length ≤ n + 1 := by
  have := length_backV adj (layersV n adj A a) n b [b]
  simp only [List.length_singleton] at this
  unfold pathV; omega

section Path

variable {n : ℕ} {adj : List ℕ} (hb : AdjB n adj)
include hb

theorem layersV_up {A a : ℕ} (ha : a ≤ n) : ∀ x ∈ layersV n adj A a, x < 2 ^ (n + 1) := by
  intro x hx
  unfold layersV at hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  exact iter_up hb k (single_up ha)

theorem cost_tlayersT {A a : ℕ} (ha : a ≤ n) (hA : A < 2 ^ (n + 1)) :
    (tlayersT n adj A a).cost ≤ 18 * (n + 1) ^ 4 := by
  unfold tlayersT
  simp only [cost_bind, cost_trange, val_trange]
  have h := cost_tmap_le (fun k => do
      let x ← tsingle a
      titer (texpandT n adj A n n) k x) (15 * (n + 1) ^ 3) (List.range (n + 1))
    (fun k hk => by
      simp only [cost_bind, cost_tsingle, val_tsingle]
      have := cost_titer_expand hb k (by have := List.mem_range.mp hk; omega) le_rfl le_rfl hA
        (single_up ha)
      have h1 := one_le_pw (W := n + 1) (d := 3) (by omega)
      have h2 : n + 1 ≤ (n + 1) ^ 3 := by
        calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ 3 := pw_le (by omega) (by omega)
      omega)
  rw [List.length_range] at h
  have h3 : (n + 1) * (15 * (n + 1) ^ 3 + 1) ≤ 16 * (n + 1) ^ 4 := loop_le (by omega) le_rfl le_rfl
  have h4 : n + 1 + 1 ≤ 2 * (n + 1) ^ 4 := by
    have : n + 1 ≤ (n + 1) ^ 4 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
    omega
  omega

theorem cost_tbackT {Ls : List ℕ} (hL : Ls.length ≤ n + 1) (hLs : ∀ x ∈ Ls, x < 2 ^ (n + 1)) :
    ∀ (k cur : ℕ) (acc : List ℕ), (tbackT adj Ls k cur acc).cost ≤ k * (7 * (n + 1))
  | 0, _, _ => by simp [tbackT]
  | k + 1, cur, acc => by
    have hg := getD_up hLs k
    have h1 := bitLen_le hg
    unfold tbackT
    simp only [cost_bind, cost_tget, cost_ttest, val_tget]
    split
    · have := cost_tbackT hL hLs k cur acc
      nlinarith
    · simp only [cost_bind, hb.cost_tnb, cost_tand, cost_tlog2, val_tnb, val_tand, val_tlog2]
      have h2 := bitLen_le (hb.nb_up cur)
      have h3 := bitLen_le (and_up (T := Ls.getD k 0) (hb.nb_up cur))
      have := cost_tbackT hL hLs k (nb adj cur &&& Ls.getD k 0).log2
        ((nb adj cur &&& Ls.getD k 0).log2 :: acc)
      nlinarith

theorem cost_tpathT {A a b : ℕ} (ha : a ≤ n) (hA : A < 2 ^ (n + 1)) :
    (tpathT n adj A a b).cost ≤ 25 * (n + 1) ^ 4 := by
  unfold tpathT
  simp only [cost_bind, val_tlayersT]
  have h1 := cost_tlayersT hb ha hA
  have h2 := cost_tbackT hb (Ls := layersV n adj A a) (by simp [layersV]) (layersV_up hb ha) n b [b]
  have h3 : n * (7 * (n + 1)) ≤ 7 * (n + 1) ^ 4 := by
    have : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
    nlinarith
  omega

end Path

/-! ### Arcs -/

/-- `arcIn`, timed. -/
def tarcIn (c : List ℕ) (i j : ℕ) : Timed (List ℕ) := do
  let d ← tdrop c i
  ttake d (j - i + 1)

/-- `arcOut`, timed. -/
def tarcOut (c : List ℕ) (i j : ℕ) : Timed (List ℕ) := do
  let d ← tdrop c j
  let t ← ttake c (i + 1)
  tappend d t

/-- `shortArc`, timed. -/
def tshortArc (c : List ℕ) (i j : ℕ) : Timed (List ℕ) := do
  let L ← tlength c
  if j - i + 1 ≤ L - j + (i + 1) then tarcIn c i j else tarcOut c i j

@[simp] theorem val_tarcIn (c : List ℕ) (i j : ℕ) : (tarcIn c i j).val = arcIn c i j := rfl
@[simp] theorem val_tarcOut (c : List ℕ) (i j : ℕ) : (tarcOut c i j).val = arcOut c i j := rfl
@[simp] theorem val_tshortArc (c : List ℕ) (i j : ℕ) : (tshortArc c i j).val = shortArc c i j := by
  unfold tshortArc shortArc
  simp only [val_bind, val_tlength]
  split <;> rfl

theorem cost_tarcIn (c : List ℕ) (i j : ℕ) : (tarcIn c i j).cost ≤ 2 * (c.length + 1) := by
  simp only [tarcIn, cost_bind, cost_tdrop, cost_ttake, val_tdrop, List.length_drop]; omega

theorem cost_tarcOut (c : List ℕ) (i j : ℕ) : (tarcOut c i j).cost ≤ 3 * (c.length + 1) := by
  simp only [tarcOut, cost_bind, cost_tdrop, cost_ttake, val_tdrop, cost_tappend,
    List.length_drop]; omega

theorem cost_tshortArc (c : List ℕ) (i j : ℕ) : (tshortArc c i j).cost ≤ 4 * (c.length + 1) := by
  unfold tshortArc
  simp only [cost_bind, cost_tlength, val_tlength]
  split
  · have := cost_tarcIn c i j; omega
  · have := cost_tarcOut c i j; omega

theorem length_arcIn_le (c : List ℕ) (i j : ℕ) : (arcIn c i j).length ≤ c.length := by
  unfold arcIn; simp only [List.length_take, List.length_drop]; omega

theorem length_arcOut_le (c : List ℕ) (i j : ℕ) : (arcOut c i j).length ≤ 2 * c.length := by
  unfold arcOut; simp only [List.length_append, List.length_take, List.length_drop]; omega

/-! ### Chords and positions -/

/-- `chordM`, timed. -/
def tchordM (adj c : List ℕ) (Z i : ℕ) : Timed ℕ := do
  let L ← tlength c
  let v ← tget c i 0
  let s ← tget c (sucP L i) 0
  let p ← tget c (preP L i) 0
  let x ← tnb adj v
  let y ← tand x Z
  let s2 ← tsingle s
  let y1 ← tsd y s2
  let p2 ← tsingle p
  tsd y1 p2

/-- `findChordV`, timed. -/
def tfindChordT (adj c : List ℕ) (Z : ℕ) : Timed (Option ℕ) := do
  let L ← tlength c
  let ks ← trange L
  tfind (fun i => do
    let m ← tchordM adj c Z i
    let z ← tisZero m
    pure (!z)) ks

/-- `firstPos`, timed. -/
def tfirstPos (adj c : List ℕ) (S : ℕ) : Timed ℕ :=
  tfindIdx (fun v => do
    let x ← tnb adj v
    let y ← tand x S
    let z ← tisZero y
    pure (!z)) c

/-- `outV`, timed. -/
def toutT (n : ℕ) (c : List ℕ) : Timed ℕ := do
  let f ← tfull n
  let m ← tcmaskT c
  tsd f m

/-- `Rv`, timed. -/
def tRvT (n : ℕ) (adj c : List ℕ) : Timed ℕ := do
  let O ← toutT n c
  tcompT n adj O n n 0

/-- `chordStep`, timed. -/
def tchordStepT (adj c : List ℕ) (Z t i : ℕ) : Timed (List ℕ) := do
  let m ← tchordM adj c Z i
  let u ← tlog2 m
  let j ← tidxOf c u
  if min i j < t ∧ t < max i j then tarcOut c (min i j) (max i j)
  else tarcIn c (min i j) (max i j)

/-- `secondPos`, timed. -/
def tsecondPos (adj c : List ℕ) (S p : ℕ) : Timed ℕ := do
  let d ← tdrop c (p + 1)
  let k ← tfirstPos adj d S
  pure (p + 1 + k)

/-- The neighbour in `R` of the vertex at position `p` of `c` (the end of the path). -/
def tendT (adj c : List ℕ) (R p : ℕ) : Timed ℕ := do
  let ap ← tget c p 0
  let na ← tnb adj ap
  let ya ← tand na R
  tlog2 ya

/-- The new cycle of `compStep`: an arc of `c` and the path `P`. -/
def tglueT (c : List ℕ) (p q t : ℕ) (P : List ℕ) : Timed (List ℕ) :=
  if p < t ∧ t < q then do
    let X ← tarcOut c p q
    tappend X P
  else do
    let X ← tarcIn c p q
    let Pr ← treverse P
    tappend X Pr

/-- `compStep`, timed. -/
def tcompStepT (n : ℕ) (adj c : List ℕ) (O R t : ℕ) : Timed (List ℕ) := do
  let x ← tsd O R
  let s ← tlog2 x
  let R' ← tcompT n adj O n n s
  let p ← tfirstPos adj c R'
  let q ← tsecondPos adj c R' p
  let a ← tendT adj c R' p
  let b ← tendT adj c R' q
  let P ← tpathT n adj R' a b
  tglueT c p q t P

@[simp] theorem val_tchordM (adj c : List ℕ) (Z i : ℕ) : (tchordM adj c Z i).val = chordM adj c Z i :=
  rfl

@[simp] theorem val_tfindChordT (adj c : List ℕ) (Z : ℕ) :
    (tfindChordT adj c Z).val = findChordV adj c Z := by
  simp only [tfindChordT, val_bind, val_tlength, val_trange, val_tfind, val_tchordM, val_tisZero,
    val_pure, findChordV]
  rfl

@[simp] theorem val_tfirstPos (adj c : List ℕ) (S : ℕ) : (tfirstPos adj c S).val = firstPos adj c S := by
  simp only [tfirstPos, val_tfindIdx, val_bind, val_tnb, val_tand, val_tisZero, val_pure, firstPos]
  rfl

@[simp] theorem val_toutT (n : ℕ) (c : List ℕ) : (toutT n c).val = outV n c := by
  simp only [toutT, val_bind, val_tfull, val_tcmaskT, val_tsd, outV]

@[simp] theorem val_tRvT (n : ℕ) (adj c : List ℕ) : (tRvT n adj c).val = Rv n adj c := by
  simp only [tRvT, val_bind, val_toutT, val_tcompT, Rv]

@[simp] theorem val_tchordStepT (adj c : List ℕ) (Z t i : ℕ) :
    (tchordStepT adj c Z t i).val = chordStep adj c Z t i := by
  unfold tchordStepT chordStep
  simp only [val_bind, val_tchordM, val_tlog2, val_tidxOf]
  split <;> rfl

@[simp] theorem val_tsecondPos (adj c : List ℕ) (S p : ℕ) :
    (tsecondPos adj c S p).val = secondPos adj c S p := by
  simp only [tsecondPos, val_bind, val_tdrop, val_tfirstPos, val_pure, secondPos]

@[simp] theorem val_tendT (adj c : List ℕ) (R p : ℕ) :
    (tendT adj c R p).val = (nb adj (c.getD p 0) &&& R).log2 := rfl

@[simp] theorem val_tglueT (c : List ℕ) (p q t : ℕ) (P : List ℕ) :
    (tglueT c p q t P).val = if p < t ∧ t < q then arcOut c p q ++ P else arcIn c p q ++ P.reverse := by
  unfold tglueT; split <;> rfl

@[simp] theorem val_tcompStepT (n : ℕ) (adj c : List ℕ) (O R t : ℕ) :
    (tcompStepT n adj c O R t).val = compStep n adj c O R t := by
  simp only [tcompStepT, val_bind, val_tsd, val_tlog2, val_tcompT, val_tfirstPos, val_tsecondPos,
    val_tendT, val_tpathT, val_tglueT, compStep]

theorem cost_tglueT (c : List ℕ) (p q t : ℕ) (P : List ℕ) :
    (tglueT c p q t P).cost ≤ 5 * (c.length + 1) + P.length + 1 := by
  unfold tglueT
  split
  · simp only [cost_bind, cost_tappend, val_tarcOut]
    have := cost_tarcOut c p q
    have := length_arcOut_le c p q
    omega
  · simp only [cost_bind, cost_tappend, val_tarcIn, cost_treverse]
    have := cost_tarcIn c p q
    have := length_arcIn_le c p q
    omega

theorem outV_up {n : ℕ} (c : List ℕ) : outV n c < 2 ^ (n + 1) := sd_up (full_up n)

theorem cost_toutT {c : List ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1) :
    (toutT n c).cost ≤ 9 * (n + 1) ^ 2 := by
  unfold toutT
  simp only [cost_bind, cost_tfull, val_tfull, val_tcmaskT]
  have h1 := cost_tcmaskT hc hL
  have h2 := cost_tsd (full_up n) (cmask_up hc)
  have h3 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  omega

section Chord

variable {n : ℕ} {adj : List ℕ} (hb : AdjB n adj)
include hb

theorem chordM_up (c : List ℕ) (Z i : ℕ) : chordM adj c Z i < 2 ^ (n + 1) :=
  sd_up (sd_up (and_up (hb.nb_up _)))

theorem cost_tchordM {c : List ℕ} {Z : ℕ} (i : ℕ) (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1)
    (hZ : Z < 2 ^ (n + 1)) : (tchordM adj c Z i).cost ≤ 21 * (n + 1) := by
  have g1 := getD_le hc (sucP c.length i)
  have g2 := getD_le hc (preP c.length i)
  have h1 := bitLen_le (hb.nb_up (c.getD i 0))
  have h2 := bitLen_le hZ
  have h3 := cost_tsd (and_up (T := Z) (hb.nb_up (c.getD i 0))) (single_up g1)
  have h4 := cost_tsd (sd_up (T := 2 ^ c.getD (sucP c.length i) 0)
    (and_up (T := Z) (hb.nb_up (c.getD i 0)))) (single_up g2)
  simp only [tchordM, cost_bind, cost_tlength, cost_tget, val_tlength, val_tget, hb.cost_tnb,
    val_tnb, cost_tand, val_tand, cost_tsingle, val_tsingle, val_tsd]
  omega

theorem cost_tfindChordT {c : List ℕ} {Z : ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1)
    (hZ : Z < 2 ^ (n + 1)) : (tfindChordT adj c Z).cost ≤ 27 * (n + 1) ^ 2 := by
  unfold tfindChordT
  simp only [cost_bind, cost_tlength, val_tlength, cost_trange, val_trange]
  have h := cost_tfind_le (fun i => do
      let m ← tchordM adj c Z i
      let z ← tisZero m
      pure (!z)) (22 * (n + 1)) (List.range c.length)
    (fun i _ => by
      simp only [cost_bind, cost_tisZero, val_tchordM, cost_pure]
      have := cost_tchordM hb i hc hL hZ
      have := bitLen_le (chordM_up hb c Z i)
      omega)
  rw [List.length_range] at h
  have h2 : c.length * (22 * (n + 1) + 1) ≤ 23 * (n + 1) ^ 2 :=
    loop_le (d := 1) (by omega) hL (by rw [pow_one])
  have h3 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  omega

theorem cost_tfirstPos {c : List ℕ} {S : ℕ} (hL : c.length ≤ n + 1) (hS : S < 2 ^ (n + 1)) :
    (tfirstPos adj c S).cost ≤ 5 * (n + 1) ^ 2 := by
  unfold tfirstPos
  have h := cost_tfindIdx_le (fun v => do
      let x ← tnb adj v
      let y ← tand x S
      let z ← tisZero y
      pure (!z)) (4 * (n + 1)) c
    (fun v _ => by
      simp only [cost_bind, hb.cost_tnb, val_tnb, cost_tand, val_tand, cost_tisZero, cost_pure]
      have := bitLen_le (hb.nb_up v); have := bitLen_le hS
      have := bitLen_le (and_up (T := S) (hb.nb_up v))
      omega)
  have h2 : c.length * (4 * (n + 1) + 1) ≤ 5 * (n + 1) ^ 2 :=
    loop_le (d := 1) (by omega) hL (by rw [pow_one])
  omega

theorem Rv_up (c : List ℕ) : Rv n adj c < 2 ^ (n + 1) := compV_up hb (by omega)

theorem cost_tRvT {c : List ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1) :
    (tRvT n adj c).cost ≤ 24 * (n + 1) ^ 3 := by
  unfold tRvT
  simp only [cost_bind, val_toutT]
  have h1 := cost_toutT (n := n) hc hL
  have h2 := cost_tcompT hb (A := outV n c) le_rfl le_rfl (Nat.zero_le n) (outV_up c)
  have h3 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := pw_le (by omega) (by omega)
  omega

theorem cost_tchordStepT {c : List ℕ} {Z : ℕ} (t i : ℕ) (hc : ∀ y ∈ c, y ≤ n)
    (hL : c.length ≤ n + 1) (hZ : Z < 2 ^ (n + 1)) :
    (tchordStepT adj c Z t i).cost ≤ 30 * (n + 1) := by
  unfold tchordStepT
  simp only [cost_bind, cost_tlog2, cost_tidxOf, val_tchordM, val_tlog2, val_tidxOf]
  have h1 := cost_tchordM hb i hc hL hZ
  have h2 := bitLen_le (chordM_up hb c Z i)
  split
  · have := cost_tarcOut c (min i (c.idxOf (chordM adj c Z i).log2))
      (max i (c.idxOf (chordM adj c Z i).log2)); omega
  · have := cost_tarcIn c (min i (c.idxOf (chordM adj c Z i).log2))
      (max i (c.idxOf (chordM adj c Z i).log2)); omega

theorem cost_tsecondPos {c : List ℕ} {S : ℕ} (p : ℕ) (hL : c.length ≤ n + 1)
    (hS : S < 2 ^ (n + 1)) : (tsecondPos adj c S p).cost ≤ 7 * (n + 1) ^ 2 := by
  unfold tsecondPos
  simp only [cost_bind, cost_tdrop, val_tdrop, cost_pure]
  have h1 := cost_tfirstPos hb (c := c.drop (p + 1)) (by simp; omega) hS
  have h3 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  omega

theorem cost_tendT (c : List ℕ) {R : ℕ} (p : ℕ) (hL : c.length ≤ n + 1) (hR : R < 2 ^ (n + 1)) :
    (tendT adj c R p).cost ≤ 6 * (n + 1) := by
  simp only [tendT, cost_bind, cost_tget, val_tget, hb.cost_tnb, val_tnb, cost_tand, val_tand,
    cost_tlog2]
  have := bitLen_le (hb.nb_up (c.getD p 0)); have := bitLen_le hR
  have := bitLen_le (and_up (T := R) (hb.nb_up (c.getD p 0)))
  omega

theorem cost_tcompStepT {c : List ℕ} {O R : ℕ} (t : ℕ) (hL : c.length ≤ n + 1)
    (hO : O < 2 ^ (n + 1)) (hR : R < 2 ^ (n + 1)) :
    (tcompStepT n adj c O R t).cost ≤ 100 * (n + 1) ^ 4 := by
  have e1 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  have e2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  have e3 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have hs : (sd O R).log2 ≤ n := log2_le (sd_up hO)
  have c1 := cost_tsd hO hR
  have c2 := bitLen_le (sd_up (T := R) hO)
  unfold tcompStepT
  simp only [cost_bind, val_tsd, cost_tlog2, val_tlog2, val_tcompT, val_tfirstPos, val_tsecondPos,
    val_tendT, val_tpathT]
  generalize (sd O R).log2 = s at hs ⊢
  have hR' : cyCompV n adj O n n s < 2 ^ (n + 1) := compV_up hb hs
  have c3 := cost_tcompT hb (A := O) le_rfl le_rfl hs hO
  generalize cyCompV n adj O n n s = R' at hR' c3 ⊢
  have c4 := cost_tfirstPos hb (c := c) hL hR'
  generalize firstPos adj c R' = p at c4 ⊢
  have c5 := cost_tsecondPos hb (c := c) p hL hR'
  generalize secondPos adj c R' p = q at c5 ⊢
  have c6 := cost_tendT hb c p hL hR'
  have c7 := cost_tendT hb c q hL hR'
  have ha : (nb adj (c.getD p 0) &&& R').log2 ≤ n := log2_le (and_up (hb.nb_up _))
  generalize (nb adj (c.getD p 0) &&& R').log2 = a at ha ⊢
  generalize (nb adj (c.getD q 0) &&& R').log2 = b
  have c8 := cost_tpathT hb (b := b) ha hR'
  have hP := length_pathV n adj R' a b
  generalize pathV n adj R' a b = P at hP ⊢
  have c9 := cost_tglueT c p q t P
  omega

end Chord

end GraphPuzzles.EvenCycles.Algo
