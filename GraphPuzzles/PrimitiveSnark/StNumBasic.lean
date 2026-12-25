module

public import GraphPuzzles.PrimitiveSnark.Defs

@[expose] public section

/-!
# st-numberings by ear insertion

The st-numbering theorem of Lempel, Even and Cederbaum (1967): in a `2`-connected graph, for
two distinct vertices `s` and `t`, the vertices can be numbered so that `s` gets the least
number, `t` the largest, and every other vertex has a neighbour with a smaller and a neighbour
with a larger number.

All helpers live in the namespace `GraphPuzzles.PrimitiveSnark.StNumAux`.

We follow the classical ear argument.  A *partial st-numbering* (`IsPartialSt`) is a rational
numbering of a vertex set `S ∋ s, t` with `s` least, `t` largest, and a smaller and a larger
neighbour inside `S` for every other vertex of `S`.  We start from `S = {s, t}`.  While
`S ≠ V(G)`, there is an *ear* (`IsEar`): a walk `a = q₀, q₁, …, q_m = b` with `a ≠ b` in `S`,
`m ≥ 2` and all inner vertices outside `S` (connectivity gives an edge `aw` leaving `S`, and
`G - a` is connected, so the component of `w` in `G - S` sends an edge to `S \ {a}`).  A
shortest ear has distinct inner vertices.  If `a` has the smaller number, the inner vertices
get equally spaced numbers between the number of `a` and the next number of `S`; otherwise we
apply this to the negated numbering.  The process ends with `S = V(G)`, and ranks of the
rational numbers give the st-numbering.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace StNumAux

open Finset FinGraph

/-- `x` and `y` are the two ends of an edge of `G` (numbered ends `i` and `Fin.rev i`). -/
def StAdj (G : FinGraph) (x y : ℕ) : Prop :=
  ∃ f ∈ G.Es, ∃ i, G.ends f i = x ∧ G.ends f (Fin.rev i) = y

theorem StAdj.symm {G : FinGraph} {x y : ℕ} (h : StAdj G x y) : StAdj G y x := by
  obtain ⟨f, hf, i, h1, h2⟩ := h
  exact ⟨f, hf, Fin.rev i, h2, by rw [Fin.rev_rev]; exact h1⟩

theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  revert j; decide

/-- An adjacency between two vertices of `X`, one in `Y` and one not, gives an edge of `G[X]`
leaving `Y`. -/
theorem StAdj.exists_edge {G : FinGraph} {X Y : Finset ℕ} {x y : ℕ} (h : StAdj G x y)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : ¬ (x ∈ Y ↔ y ∈ Y)) :
    ∃ e ∈ G.edgesIn X, ¬ (G.ends e 0 ∈ Y ↔ G.ends e 1 ∈ Y) := by
  obtain ⟨f, hf, i, h1, h2⟩ := h
  subst h1 h2
  have hr : ∀ i : Fin 2, (i = 0 ∧ Fin.rev i = 1) ∨ (i = 1 ∧ Fin.rev i = 0) := by decide
  rcases hr i with ⟨rfl, hri⟩ | ⟨rfl, hri⟩ <;> rw [hri] at hy hxy <;>
    refine ⟨f, mem_edgesIn.2 ⟨hf, fun j ↦ ?_⟩, ?_⟩
  · rcases fin_two_cases j with rfl | rfl
    · exact hx
    · exact hy
  · exact hxy
  · rcases fin_two_cases j with rfl | rfl
    · exact hy
    · exact hx
  · exact fun h ↦ hxy h.symm

/-- A connected induced subgraph: every proper nonempty subset is left by an adjacency. -/
theorem exists_stAdj_leaving {G : FinGraph} {X Y : Finset ℕ}
    (hX : InducedConnected G X) (hY : Y ⊆ X) (hne : Y.Nonempty) (hYX : Y ≠ X) :
    ∃ x ∈ Y, ∃ y ∈ X, y ∉ Y ∧ StAdj G x y := by
  obtain ⟨e, he, hlr⟩ := hX.2 Y hY hne hYX
  obtain ⟨hE, hends⟩ := mem_edgesIn.1 he
  obtain ⟨i, hi, hi'⟩ := bd_side (mem_bd.2 ⟨hE, hlr⟩)
  exact ⟨_, hi, _, hends _, hi', e, hE, i, rfl, rfl⟩

/-- If every vertex of `X` other than `a` has a neighbour in `X` with a smaller value of `f`,
then `G[X]` is connected. -/
theorem inducedConnected_of_descent {G : FinGraph} {X : Finset ℕ} (f : ℕ → ℤ) {a : ℕ}
    (ha : a ∈ X) (hd : ∀ v ∈ X, v ≠ a → ∃ u ∈ X, StAdj G v u ∧ f u < f v) :
    InducedConnected G X := by
  refine ⟨⟨a, ha⟩, fun Y hY hne hYX ↦ ?_⟩
  by_cases haY : a ∈ Y
  · have hW : (X \ Y).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h ↦ hYX (Subset.antisymm hY h)
    obtain ⟨z, hz, hmin⟩ := exists_min_image (X \ Y) f hW
    obtain ⟨hzX, hzY⟩ := mem_sdiff.1 hz
    obtain ⟨u, huX, hadj, hlt⟩ := hd z hzX (fun h ↦ hzY (by rw [h]; exact haY))
    have huY : u ∈ Y := by
      by_contra huY
      exact absurd (hmin u (mem_sdiff.2 ⟨huX, huY⟩)) (not_le.2 hlt)
    exact hadj.exists_edge hzX huX (fun h ↦ hzY (h.2 huY))
  · obtain ⟨y, hy, hmin⟩ := exists_min_image Y f hne
    obtain ⟨u, huX, hadj, hlt⟩ := hd y (hY hy) (fun h ↦ haY (by rw [← h]; exact hy))
    have huY : u ∉ Y := fun huY ↦ absurd (hmin u huY) (not_le.2 hlt)
    exact hadj.exists_edge (hY hy) huX (fun h ↦ huY (h.1 hy))

/-! ## Partial st-numberings -/

/-- A partial st-numbering of `S` with rational values. -/
structure IsPartialSt (G : FinGraph) (s t : ℕ) (S : Finset ℕ) (ord : ℕ → ℚ) : Prop where
  sub : S ⊆ G.Vs
  hs : s ∈ S
  ht : t ∈ S
  inj : Set.InjOn ord S
  low : ∀ v ∈ S, ord s ≤ ord v
  high : ∀ v ∈ S, ord v ≤ ord t
  down : ∀ v ∈ S, v ≠ s → v ≠ t → ∃ u ∈ S, StAdj G v u ∧ ord u < ord v
  up : ∀ v ∈ S, v ≠ s → v ≠ t → ∃ u ∈ S, StAdj G v u ∧ ord v < ord u

variable {G : FinGraph} {s t : ℕ} {S : Finset ℕ} {ord : ℕ → ℚ}

/-- Negating a partial st-numbering exchanges the roles of `s` and `t`. -/
theorem IsPartialSt.neg (hP : IsPartialSt G s t S ord) :
    IsPartialSt G t s S (fun v ↦ -ord v) where
  sub := hP.sub
  hs := hP.ht
  ht := hP.hs
  inj := fun u hu v hv h ↦ hP.inj hu hv (neg_inj.1 h)
  low := fun v hv ↦ neg_le_neg (hP.high v hv)
  high := fun v hv ↦ neg_le_neg (hP.low v hv)
  down := fun v hv hvt hvs ↦ by
    obtain ⟨u, hu, h1, h2⟩ := hP.up v hv hvs hvt
    exact ⟨u, hu, h1, neg_lt_neg h2⟩
  up := fun v hv hvt hvs ↦ by
    obtain ⟨u, hu, h1, h2⟩ := hP.down v hv hvs hvt
    exact ⟨u, hu, h1, neg_lt_neg h2⟩

/-- The starting partial st-numbering of `{s, t}`. -/
theorem isPartialSt_pair (hs : s ∈ G.Vs) (ht : t ∈ G.Vs) (hst : s ≠ t) :
    IsPartialSt G s t {s, t} (fun v ↦ if v = s then 0 else 1) where
  sub := insert_subset_iff.2 ⟨hs, singleton_subset_iff.2 ht⟩
  hs := mem_insert_self _ _
  ht := mem_insert_of_mem (mem_singleton_self _)
  inj := by
    intro u hu v hv huv
    rw [mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · simp [hst.symm] at huv
    · simp [hst.symm] at huv
    · rfl
  low := by
    intro v _
    simp only
    split_ifs <;> norm_num
  high := by
    intro v _
    simp only [ite_eq_right hst.symm]
    split_ifs <;> norm_num
  down := by
    intro v hv h1 h2
    rw [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> contradiction
  up := by
    intro v hv h1 h2
    rw [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> contradiction

/-! ## Ears -/

/-- An ear of `S`: a walk `q 0, …, q m` with `m ≥ 2` from a vertex of `S` to another vertex of
`S` whose inner vertices are vertices of `G` outside `S`. -/
structure IsEar (G : FinGraph) (S : Finset ℕ) (q : ℕ → ℕ) (m : ℕ) : Prop where
  start : q 0 ∈ S
  stop : q m ∈ S
  ne : q 0 ≠ q m
  two : 2 ≤ m
  inner : ∀ k, 0 < k → k < m → q k ∈ G.Vs ∧ q k ∉ S
  adj : ∀ k < m, StAdj G (q k) (q (k + 1))

/-- Cutting out a closed part of an ear between two equal inner vertices gives a shorter ear. -/
theorem IsEar.shortcut {q : ℕ → ℕ} {m : ℕ} (h : IsEar G S q m) {i j : ℕ} (hi : 0 < i)
    (hij : i < j) (hj : j < m) (heq : q i = q j) :
    IsEar G S (fun k ↦ if k ≤ i then q k else q (k + (j - i))) (m - (j - i)) := by
  have hm : ¬ m - (j - i) ≤ i := by omega
  have hmm : m - (j - i) + (j - i) = m := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ite_eq_left (Nat.zero_le i)]
    exact h.start
  · simp only [ite_eq_right hm, hmm]
    exact h.stop
  · simp only [ite_eq_left (Nat.zero_le i), ite_eq_right hm, hmm]
    exact h.ne
  · omega
  · intro k hk hk'
    by_cases hki : k ≤ i
    · simp only [ite_eq_left hki]
      exact h.inner k hk (by omega)
    · simp only [ite_eq_right hki]
      exact h.inner _ (by omega) (by omega)
  · intro k hk
    by_cases hki : k < i
    · simp only [ite_eq_left hki.le, ite_eq_left (show k + 1 ≤ i by omega)]
      exact h.adj k (by omega)
    · by_cases hki' : k = i
      · subst hki'
        simp only [ite_eq_left le_rfl, ite_eq_right (show ¬ k + 1 ≤ k by omega),
          show k + 1 + (j - k) = j + 1 by omega, heq]
        exact h.adj j hj
      · simp only [ite_eq_right (show ¬ k ≤ i by omega), ite_eq_right (show ¬ k + 1 ≤ i by omega),
          show k + 1 + (j - i) = k + (j - i) + 1 by omega]
        exact h.adj _ (by omega)

/-- A shortest ear has distinct inner vertices. -/
theorem exists_ear_inj (h : ∃ m q, IsEar G S q m) :
    ∃ m q, IsEar G S q m ∧ ∀ i j, 0 < i → i < m → 0 < j → j < m → q i = q j → i = j := by
  classical
  obtain ⟨q, hq⟩ := Nat.find_spec h
  refine ⟨Nat.find h, q, hq, ?_⟩
  have key : ∀ i j, 0 < i → i < j → j < Nat.find h → q i = q j → False := by
    intro i j hi hij hj heq
    have := Nat.find_min' h ⟨_, hq.shortcut hi hij hj heq⟩
    omega
  intro i j hi him hj hjm heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact key i j hi h' hjm heq
  · exact key j i hj h' him heq.symm

/-- A walk of length `n` inside `U`. -/
def IsWalkIn (G : FinGraph) (U : Finset ℕ) (p : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ k ≤ n, p k ∈ U) ∧ ∀ k < n, StAdj G (p k) (p (k + 1))

theorem IsWalkIn.snoc {U : Finset ℕ} {p : ℕ → ℕ} {n : ℕ} (h : IsWalkIn G U p n) {y : ℕ}
    (hy : y ∈ U) (hadj : StAdj G (p n) y) :
    IsWalkIn G U (fun k ↦ if k ≤ n then p k else y) (n + 1) := by
  constructor
  · intro k _
    dsimp only
    split_ifs with h'
    · exact h.1 k h'
    · exact hy
  · intro k hk
    by_cases hkn : k < n
    · simp only [ite_eq_left hkn.le, ite_eq_left (show k + 1 ≤ n by omega)]
      exact h.2 k hkn
    · have hk' : k = n := by omega
      subst hk'
      simp only [ite_eq_left le_rfl, ite_eq_right (show ¬ k + 1 ≤ k by omega)]
      exact hadj

/-- In a `2`-connected graph every proper vertex subset containing two distinct vertices has
an ear. -/
theorem exists_ear (h2 : TwoConnected G) (hS : S ⊆ G.Vs) (hs : s ∈ S) (ht : t ∈ S)
    (hst : s ≠ t) (hne : S ≠ G.Vs) : ∃ m q, IsEar G S q m := by
  classical
  obtain ⟨a, ha, w, hw, hwS, haw⟩ := exists_stAdj_leaving h2.1 hS ⟨s, hs⟩ hne
  have hwU : w ∈ G.Vs \ S := mem_sdiff.2 ⟨hw, hwS⟩
  set T := (G.Vs \ S).filter
    (fun x ↦ ∃ n p, IsWalkIn G (G.Vs \ S) p n ∧ p 0 = w ∧ p n = x) with hT
  have hwT : w ∈ T :=
    mem_filter.2 ⟨hwU, 0, fun _ ↦ w, ⟨fun _ _ ↦ hwU, fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩,
      rfl, rfl⟩
  have hTU : T ⊆ G.Vs \ S := filter_subset _ _
  have hTsub : T ⊆ G.Vs.erase a := by
    intro x hx
    have := mem_sdiff.1 (hTU hx)
    exact mem_erase.2 ⟨fun h ↦ this.2 (h ▸ ha), this.1⟩
  have hTne : T ≠ G.Vs.erase a := by
    intro hTeq
    obtain ⟨z, hzS, hza⟩ : ∃ z ∈ S, z ≠ a := by
      by_cases hsa : s = a
      · exact ⟨t, ht, fun h ↦ hst (hsa.trans h.symm)⟩
      · exact ⟨s, hs, hsa⟩
    have hz : z ∈ T := hTeq ▸ mem_erase.2 ⟨hza, hS hzS⟩
    exact (mem_sdiff.1 (hTU hz)).2 hzS
  obtain ⟨x, hxT, y, hy, hyT, hxy⟩ :=
    exists_stAdj_leaving (h2.2.2 a (hS ha)) hTsub ⟨w, hwT⟩ hTne
  obtain ⟨_, n, p, hp, hp0, hpn⟩ := mem_filter.1 hxT
  have hyS : y ∈ S := by
    by_contra hyS
    have hyU : y ∈ G.Vs \ S := mem_sdiff.2 ⟨mem_of_mem_erase hy, hyS⟩
    apply hyT
    refine mem_filter.2 ⟨hyU, n + 1, _, hp.snoc hyU (by rw [hpn]; exact hxy), ?_, ?_⟩
    · simp only [ite_eq_left (Nat.zero_le n)]
      exact hp0
    · simp only [ite_eq_right (show ¬ n + 1 ≤ n by omega)]
  have hya : y ≠ a := ne_of_mem_erase hy
  let q : ℕ → ℕ := fun k ↦ if k = 0 then a else if k ≤ n + 1 then p (k - 1) else y
  have hq0 : q 0 = a := ite_eq_left rfl
  have hqm : ∀ k, 0 < k → k ≤ n + 1 → q k = p (k - 1) := fun k h1 h2 ↦ by
    simp only [q, ite_eq_right (show ¬ k = 0 by omega), ite_eq_left h2]
  have hqe : q (n + 2) = y := by
    simp only [q, ite_eq_right (show ¬ n + 2 = 0 by omega), ite_eq_right (show ¬ n + 2 ≤ n + 1 by omega)]
  refine ⟨n + 2, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq0]; exact ha
  · rw [hqe]; exact hyS
  · rw [hq0, hqe]; exact hya.symm
  · omega
  · intro k hk hk'
    rw [hqm k hk (by omega)]
    exact mem_sdiff.1 (hp.1 (k - 1) (by omega))
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hq0, hqm 1 one_pos (by omega)]
      simpa [hp0] using haw
    · by_cases hkn : k ≤ n
      · rw [hqm k hk0 (by omega), hqm (k + 1) (by omega) (by omega),
          show k + 1 - 1 = k - 1 + 1 by omega]
        exact hp.2 (k - 1) (by omega)
      · have hk' : k = n + 1 := by omega
        subst hk'
        rw [hqm (n + 1) hk0 le_rfl, hqe, show n + 1 - 1 = n by omega, hpn]
        exact hxy

/-! ## Inserting an ear -/

/-- Inserting the inner vertices of an ear `a = q 0, …, q m = b` with distinct inner vertices
and with `a` numbered below `b`: the inner vertices get equally spaced numbers between the
number of `a` and the next number used on `S`. -/
theorem IsPartialSt.insert_ear {q : ℕ → ℕ} {m : ℕ} (hP : IsPartialSt G s t S ord)
    (hE : IsEar G S q m) (hinj : ∀ i j, 0 < i → i < m → 0 < j → j < m → q i = q j → i = j)
    (hlt : ord (q 0) < ord (q m)) :
    ∃ S' : Finset ℕ, ∃ ord' : ℕ → ℚ, IsPartialSt G s t S' ord' ∧ S.card < S'.card := by
  classical
  have h2m := hE.two
  -- the next number after that of `a`
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℚ, ord (q 0) < c ∧ ∀ v ∈ S, ord (q 0) < ord v → c ≤ ord v := by
    set A := (S.filter fun v ↦ ord (q 0) < ord v).image ord
    have hAne : A.Nonempty := ⟨ord (q m), mem_image_of_mem _ (mem_filter.2 ⟨hE.stop, hlt⟩)⟩
    refine ⟨A.min' hAne, ?_, fun v hv h ↦ A.min'_le _ (mem_image_of_mem _ (mem_filter.2 ⟨hv, h⟩))⟩
    obtain ⟨v, hv, hvc⟩ := mem_image.1 (A.min'_mem hAne)
    rw [← hvc]
    exact (mem_filter.1 hv).2
  obtain ⟨δ, hδ, hmδ⟩ : ∃ δ : ℚ, 0 < δ ∧ (m : ℚ) * δ = c - ord (q 0) := by
    have hm : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    exact ⟨(c - ord (q 0)) / m, div_pos (sub_pos.2 hc1) hm, by field_simp⟩
  have hbounds : ∀ k, 0 < k → k < m →
      ord (q 0) < ord (q 0) + k * δ ∧ ord (q 0) + k * δ < c := by
    intro k hk hk'
    have h1 : (0 : ℚ) < k * δ := mul_pos (by exact_mod_cast hk) hδ
    have h2 : (k : ℚ) * δ < m * δ := mul_lt_mul_of_pos_right (by exact_mod_cast hk') hδ
    constructor <;> linarith
  -- the new numbering
  obtain ⟨ord', hS', hq'⟩ : ∃ ord' : ℕ → ℚ, (∀ v ∈ S, ord' v = ord v) ∧
      ∀ k, 0 < k → k < m → ord' (q k) = ord (q 0) + k * δ := by
    refine ⟨fun v ↦ if v ∈ S then ord v else
      if h : ∃ k, 0 < k ∧ k < m ∧ q k = v then ord (q 0) + (h.choose : ℚ) * δ else 0,
      fun v hv ↦ ite_eq_left hv, fun k hk hk' ↦ ?_⟩
    dsimp only
    have h : ∃ j, 0 < j ∧ j < m ∧ q j = q k := ⟨k, hk, hk', rfl⟩
    rw [ite_eq_right (hE.inner k hk hk').2, dite_eq_left h]
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    rw [hinj _ _ h1 h2 hk hk' h3]
  have hval : ∀ k < m, ord' (q k) = ord (q 0) + k * δ := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hS' _ hE.start]; simp
    · exact hq' k hk0 hk
  set S' := S ∪ (Ioo 0 m).image q with hS'def
  have hmem : ∀ v, v ∈ S' ↔ v ∈ S ∨ ∃ k, 0 < k ∧ k < m ∧ q k = v := by
    intro v
    simp only [hS'def, mem_union, mem_image, mem_Ioo, and_assoc]
  have hmemq : ∀ k ≤ m, q k ∈ S' := by
    intro k hk
    rw [hmem]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl hE.start
    · rcases Nat.lt_or_ge k m with hkm | hkm
      · exact Or.inr ⟨k, hk0, hkm, rfl⟩
      · rw [show k = m by omega]; exact Or.inl hE.stop
  have hct : c ≤ ord t := hc2 t hP.ht (lt_of_lt_of_le hlt (hP.high _ hE.stop))
  have hcb : c ≤ ord (q m) := hc2 _ hE.stop hlt
  refine ⟨S', ord', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- sub
    intro v hv
    rcases (hmem v).1 hv with hv | ⟨k, hk, hk', rfl⟩
    · exact hP.sub hv
    · exact (hE.inner k hk hk').1
  · exact (hmem s).2 (Or.inl hP.hs)
  · exact (hmem t).2 (Or.inl hP.ht)
  · -- inj
    intro u hu v hv huv
    rcases (hmem u).1 (mem_coe.1 hu) with hu | ⟨k, hk, hk', rfl⟩ <;>
      rcases (hmem v).1 (mem_coe.1 hv) with hv | ⟨j, hj, hj', rfl⟩
    · rw [hS' u hu, hS' v hv] at huv
      exact hP.inj (mem_coe.2 hu) (mem_coe.2 hv) huv
    · rw [hS' u hu, hq' j hj hj'] at huv
      have hb := hbounds j hj hj'
      have := hc2 u hu (by rw [huv]; exact hb.1)
      linarith [hb.2]
    · rw [hS' v hv, hq' k hk hk'] at huv
      have hb := hbounds k hk hk'
      have := hc2 v hv (by rw [← huv]; exact hb.1)
      linarith [hb.2]
    · rw [hq' k hk hk', hq' j hj hj'] at huv
      have h1 : (k : ℚ) * δ = j * δ := by linarith
      have h2 : (k : ℚ) = j := mul_right_cancel₀ hδ.ne' h1
      rw [Nat.cast_inj.1 h2]
  · -- low
    intro v hv
    rw [hS' s hP.hs]
    rcases (hmem v).1 hv with hv | ⟨k, hk, hk', rfl⟩
    · rw [hS' v hv]; exact hP.low v hv
    · rw [hq' k hk hk']
      linarith [(hbounds k hk hk').1, hP.low _ hE.start]
  · -- high
    intro v hv
    rw [hS' t hP.ht]
    rcases (hmem v).1 hv with hv | ⟨k, hk, hk', rfl⟩
    · rw [hS' v hv]; exact hP.high v hv
    · rw [hq' k hk hk']
      linarith [(hbounds k hk hk').2]
  · -- down
    intro v hv hvs hvt
    rcases (hmem v).1 hv with hv | ⟨k, hk, hk', rfl⟩
    · obtain ⟨u, hu, hadj, hlt'⟩ := hP.down v hv hvs hvt
      exact ⟨u, (hmem u).2 (Or.inl hu), hadj, by rw [hS' u hu, hS' v hv]; exact hlt'⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨q j, hmemq j (by omega), (hE.adj j (by omega)).symm, ?_⟩
      rw [hval j (by omega), hval (j + 1) hk']
      push_cast
      linarith
  · -- up
    intro v hv hvs hvt
    rcases (hmem v).1 hv with hv | ⟨k, hk, hk', rfl⟩
    · obtain ⟨u, hu, hadj, hlt'⟩ := hP.up v hv hvs hvt
      exact ⟨u, (hmem u).2 (Or.inl hu), hadj, by rw [hS' u hu, hS' v hv]; exact hlt'⟩
    · refine ⟨q (k + 1), hmemq (k + 1) (by omega), hE.adj k hk', ?_⟩
      rw [hval k hk']
      rcases Nat.lt_or_ge (k + 1) m with hkm | hkm
      · rw [hval (k + 1) hkm]
        push_cast
        linarith
      · rw [show k + 1 = m by omega, hS' _ hE.stop]
        linarith [(hbounds k hk hk').2]
  · -- card
    apply card_lt_card
    rw [ssubset_iff_of_subset subset_union_left]
    exact ⟨q 1, hmemq 1 (by omega), (hE.inner 1 one_pos (by omega)).2⟩

/-- One ear step, in either direction. -/
theorem IsPartialSt.step {q : ℕ → ℕ} {m : ℕ} (hP : IsPartialSt G s t S ord)
    (hE : IsEar G S q m) (hinj : ∀ i j, 0 < i → i < m → 0 < j → j < m → q i = q j → i = j) :
    ∃ S' : Finset ℕ, ∃ ord' : ℕ → ℚ, IsPartialSt G s t S' ord' ∧ S.card < S'.card := by
  rcases lt_or_gt_of_ne (fun h ↦ hE.ne (hP.inj (mem_coe.2 hE.start) (mem_coe.2 hE.stop) h))
    with h | h
  · exact hP.insert_ear hE hinj h
  · obtain ⟨S', ord', hP', hc⟩ := hP.neg.insert_ear hE hinj (neg_lt_neg h)
    exact ⟨S', fun v ↦ -ord' v, hP'.neg, hc⟩

/-- A `2`-connected graph has a rational st-numbering of all its vertices. -/
theorem exists_partialSt_full (h2 : TwoConnected G) (hs : s ∈ G.Vs) (ht : t ∈ G.Vs)
    (hst : s ≠ t) : ∃ ord : ℕ → ℚ, IsPartialSt G s t G.Vs ord := by
  suffices H : ∀ n (S : Finset ℕ) (ord : ℕ → ℚ), IsPartialSt G s t S ord →
      G.Vs.card - S.card ≤ n → ∃ ord : ℕ → ℚ, IsPartialSt G s t G.Vs ord from
    H _ _ _ (isPartialSt_pair hs ht hst) le_rfl
  intro n
  induction n with
  | zero =>
    intro S ord hP hn
    have : S = G.Vs := eq_of_subset_of_card_le hP.sub (by omega)
    exact ⟨ord, by rw [← this]; exact hP⟩
  | succ n ih =>
    intro S ord hP hn
    by_cases hSV : S = G.Vs
    · exact ⟨ord, by rw [← hSV]; exact hP⟩
    · obtain ⟨m, q, hE⟩ := exists_ear h2 hP.sub hP.hs hP.ht hst hSV
      obtain ⟨m', q', hE', hinj⟩ := exists_ear_inj ⟨m, q, hE⟩
      obtain ⟨S', ord', hP', hc⟩ := hP.step hE' hinj
      exact ih S' ord' hP' (by have := card_le_card hP'.sub; omega)

/-- From a rational st-numbering of all vertices to an st-numbering by `0, …, |V| - 1`
(ranks). -/
theorem stNumbering_of_partial (hP : IsPartialSt G s t G.Vs ord) :
    ∃ r : ℕ → ℕ, Set.InjOn r G.Vs ∧ (∀ v ∈ G.Vs, r v < G.Vs.card) ∧ r s = 0 ∧
      r t = G.Vs.card - 1 ∧ ∀ v ∈ G.Vs, v ≠ s → v ≠ t →
        (∃ f ∈ G.Es, ∃ i, G.ends f i = v ∧ r (G.ends f (Fin.rev i)) < r v) ∧
        (∃ f ∈ G.Es, ∃ i, G.ends f i = v ∧ r v < r (G.ends f (Fin.rev i))) := by
  classical
  let r : ℕ → ℕ := fun v ↦ (G.Vs.filter fun u ↦ ord u < ord v).card
  have hmono : ∀ u ∈ G.Vs, ∀ v ∈ G.Vs, ord u < ord v → r u < r v := by
    intro u hu v _ h
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨u, mem_filter.2 ⟨hu, h⟩, fun h' ↦ lt_irrefl _ (mem_filter.1 h').2⟩
    · intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans h⟩
  have hinj : Set.InjOn r G.Vs := by
    intro u hu v hv huv
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (hP.inj hu hv h)) with h | h
    · exact absurd huv (hmono u (mem_coe.1 hu) v (mem_coe.1 hv) h).ne
    · exact absurd huv (hmono v (mem_coe.1 hv) u (mem_coe.1 hu) h).ne'
  refine ⟨r, hinj, ?_, ?_, ?_, ?_⟩
  · intro v hv
    apply card_lt_card
    rw [filter_ssubset]
    exact ⟨v, hv, lt_irrefl _⟩
  · show (G.Vs.filter _).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu
    exact not_lt.2 (hP.low u hu)
  · show (G.Vs.filter _).card = _
    have : G.Vs.filter (fun u ↦ ord u < ord t) = G.Vs.erase t := by
      ext u
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hu, h⟩
        exact ⟨fun h' ↦ by subst h'; exact lt_irrefl _ h, hu⟩
      · rintro ⟨hne, hu⟩
        exact ⟨hu, lt_of_le_of_ne (hP.high u hu)
          (fun h ↦ hne (hP.inj (mem_coe.2 hu) (mem_coe.2 hP.ht) h))⟩
    rw [this, card_erase_of_mem hP.ht]
  · intro v hv hvs hvt
    obtain ⟨u, hu, ⟨f, hf, i, h1, h2⟩, hlt⟩ := hP.down v hv hvs hvt
    obtain ⟨u', hu', ⟨f', hf', i', h1', h2'⟩, hlt'⟩ := hP.up v hv hvs hvt
    exact ⟨⟨f, hf, i, h1, by rw [h2]; exact hmono u hu v hv hlt⟩,
      ⟨f', hf', i', h1', by rw [h2']; exact hmono v hv u' hu' hlt'⟩⟩

end StNumAux
end PrimitiveSnark
end GraphPuzzles
