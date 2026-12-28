module

public import GraphPuzzles.PfaffianPermutation.KotzigCut

@[expose] public section

/-!
# Kotzig's theorem

A finite graph with an edge and with exactly one perfect matching has a bridge in this matching.
The proof is a direct induction, first on the number of matched vertices and then on the number
of edges: a minimal cut formed by a matching edge and another edge is a single vertex `a` of
degree two (`KotzigCut`); removing `a` and its mate `d` and joining the other neighbour `b` of
`a` to the neighbours of `d` gives a smaller graph with exactly one perfect matching, and a bridge
of the smaller graph is a bridge of the graph.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Kotzig

variable {V : Type}

/-- Remove the edges at `a` and `d`, and join `b` to the neighbours of `d`. -/
def contr (G : SimpleGraph V) (a b d : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ a ∧ x ≠ d ∧ y ≠ a ∧ y ≠ d ∧
    (G.Adj x y ∨ (x = b ∧ G.Adj d y) ∨ (y = b ∧ G.Adj d x))
  symm := ⟨fun x y h => by
    have := G.adj_comm x y
    tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The mate function with `a` and `d` unmatched. -/
noncomputable def drop (μ : V → V) (a d x : V) : V :=
  open Classical in if x = a ∨ x = d then x else μ x

/-- The mate function with `a` and `d` matched to each other. -/
noncomputable def join (μ : V → V) (a d x : V) : V :=
  open Classical in if x = a then d else if x = d then a else μ x

section Contraction

variable {G : SimpleGraph V} {μ : V → V} {a b d : V}

theorem drop_mate (hμ : IsMateFunction G μ) (hd : d = μ a) (hab : G.Adj a b) (hbd : b ≠ d) :
    IsMateFunction (contr G a b d) (drop μ a d) := by
  obtain ⟨hinv, hadj, hmove⟩ := hμ
  have ha := hinv a
  refine ⟨fun v => ?_, fun v => ?_, fun v w h => ?_⟩
  · have := hinv v
    unfold drop; grind
  · have h1 := hinv v; have h2 := hadj v
    simp only [drop, contr]; grind
  · obtain ⟨h0, h1, h2, h3, h4, h⟩ := h
    have : μ v ≠ v := by
      rcases h with h | ⟨rfl, -⟩ | ⟨-, h⟩
      · exact hmove v w h
      · exact hmove v a hab.symm
      · exact hmove v d h.symm
    simp only [drop, h1, h2, or_self, ↓reduceIte]
    exact this

theorem drop_unique (hμ : IsMateFunction G μ)
    (huniq : ∀ ν : V → V, IsMateFunction G ν → ν = μ) (hd : d = μ a) (hab : G.Adj a b)
    (hbd : b ≠ d) (ν : V → V) (hν : IsMateFunction (contr G a b d) ν) : ν = drop μ a d := by
  have hμ' := drop_mate hμ hd hab hbd
  obtain ⟨hinv, hadj, hmove⟩ := hμ
  obtain ⟨ninv, nadj, nmove⟩ := hν
  have hma := hmove a b hab
  have had : G.Adj a d := hd ▸ hadj a hma
  have hda := had.symm
  have hab' := hab.symm
  have hna : ν a = a := by_contra fun h => (nadj a h).2.1 rfl
  have hnd : ν d = d := by_contra fun h => (nadj d h).2.2.1 rfl
  -- a vertex with an edge other than `a`, `d` is moved by `ν`
  have hmv : ∀ v w, G.Adj v w → v ≠ a → v ≠ d → ν v ≠ v := by
    intro v w h h1 h2
    have h3 : drop μ a d v ≠ v := by
      simp only [drop, h1, h2, or_self, ↓reduceIte]
      exact hmove v w h
    exact nmove v _ (hμ'.2.1 v h3)
  have jinv : ∀ v, join ν a d (join ν a d v) = v := by
    intro v
    have := ninv v
    unfold join; grind
  have jmove : ∀ v w, G.Adj v w → join ν a d v ≠ v := by
    intro v w h
    have := hmv v w h
    have := had.ne
    unfold join; grind
  have hba : b ≠ a := hab.ne'
  have hnb : ν b ≠ b := hmv b a hab' hba hbd
  have jb : join ν a d b = ν b := by simp only [join, hba, hbd, ↓reduceIte]
  have ja : join ν a d a = d := by simp only [join, ↓reduceIte]
  by_cases hbG : G.Adj b (ν b)
  · have hj : IsMateFunction G (join ν a d) := by
      refine ⟨jinv, fun v => ?_, jmove⟩
      have h1 := nadj v
      have h2 := ninv v
      simp only [contr] at h1
      have := hbG.symm
      unfold join; grind
    have h := huniq _ hj
    funext v
    have hv := congrFun h v
    unfold join at hv; unfold drop; grind
  · exfalso
    have hdw : G.Adj d (ν b) := by
      have h := (nadj b hnb).2.2.2.2.2
      have h0 := (nadj b hnb).1
      grind
    have hj : IsMateFunction G (exch (join ν a d) a b) := by
      refine exch_mate jinv jmove hab.ne (by rw [ja]; exact hbd) hab (by rw [ja, jb]; exact hdw)
        fun v h1 h2 h3 h4 h5 => ?_
      rw [ja] at h3
      rw [jb] at h4
      have h6 : join ν a d v = ν v := by simp only [join, h1, h3, ↓reduceIte]
      rw [h6] at h5 ⊢
      have h7 := (nadj v h5).2.2.2.2.2
      have h8 := ninv v
      grind
    have h := congrFun (huniq _ hj) a
    simp only [exch, ↓reduceIte] at h
    exact hbd (h.trans hd.symm)

theorem contr_bridge (hμ : IsMateFunction G μ)
    (huniq : ∀ ν : V → V, IsMateFunction G ν → ν = μ) (hd : d = μ a) (hab : G.Adj a b)
    (hbd : b ≠ d) (hdeg : ∀ w, G.Adj a w → w = b ∨ w = d)
    (h : HasBridge (contr G a b d) (drop μ a d)) : HasBridge G μ := by
  have hsq := no_square hμ huniq hab (hd ▸ hbd)
  rw [← hd] at hsq
  obtain ⟨hinv, -, -⟩ := hμ
  obtain ⟨v, A, hv, hvA, hmA, hA⟩ := h
  have hba := hab.ne'
  have hva : v ≠ a := by rintro rfl; simp [drop] at hv
  have hvd : v ≠ d := by rintro rfl; simp [drop] at hv
  simp only [drop, hva, hvd, or_self, ↓reduceIte] at hv hmA hA
  have hvv := hinv v
  have haa := hinv a
  by_cases hbA : b ∈ A
  · refine ⟨v, {x | x ∈ A ∨ x = a ∨ x = d}, hv, Or.inl hvA, ?_, fun x y hxy hx hy => ?_⟩
    · simp only [Set.mem_ofPred_eq]; grind
    · simp only [Set.mem_ofPred_eq, not_or] at hx hy
      have h1 := hA x y; have h2 := hA b y; have h3 := hdeg y
      have h4 := hxy.ne
      simp only [contr] at h1 h2
      by_cases hxd : x = d
      · subst hxd
        have h5 := h2 ⟨by grind, hba, hbd, hy.2.1, hy.2.2, Or.inr (Or.inl ⟨trivial, hxy⟩)⟩ hbA hy.1
        grind
      · grind
  · refine ⟨v, {x | x ∈ A ∧ x ≠ a ∧ x ≠ d}, hv, ⟨hvA, hva, hvd⟩, fun h => hmA h.1,
      fun x y hxy hx hy => ?_⟩
    simp only [Set.mem_ofPred_eq] at hx hy
    have h1 := hA x y; have h2 := hA x b; have h3 := hdeg x
    have h4 := hxy.ne; have h5 := hxy.symm
    simp only [contr] at h1 h2
    by_cases hyd : y = d
    · subst hyd
      have hxb : x ≠ b := fun h => hbA (h ▸ hx.1)
      have h6 := h2 ⟨hxb, hx.2.1, hx.2.2, hba, hbd, Or.inr (Or.inr ⟨trivial, h5⟩)⟩ hx.1 hbA
      grind
    · grind

end Contraction

/-- Step (a): the cut given by the induction hypothesis for the graph without the edge `x y`. -/
theorem exists_cut {G : SimpleGraph V} {μ : V → V} (hμ : IsMateFunction G μ)
    (huniq : ∀ ν : V → V, IsMateFunction G ν → ν = μ) (hno : ¬ HasBridge G μ) {x y : V}
    (hxy : G.Adj x y) (hm : μ x ≠ y)
    (ih : IsMateFunction (G.deleteEdges {s(x, y)}) μ →
      (∀ ν : V → V, IsMateFunction (G.deleteEdges {s(x, y)}) ν → ν = μ) →
      (∃ v w, (G.deleteEdges {s(x, y)}).Adj v w) → HasBridge (G.deleteEdges {s(x, y)}) μ) :
    ∃ A c, IsCut G μ A x y c := by
  obtain ⟨hinv, hadj, hmove⟩ := hμ
  have hyx : μ y ≠ x := fun h => hm (by rw [← h, hinv])
  have hdel : ∀ u v, (G.deleteEdges {s(x, y)}).Adj u v ↔
      G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
    intro u v
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  have hμ' : IsMateFunction (G.deleteEdges {s(x, y)}) μ := by
    refine ⟨hinv, fun v hv => (hdel _ _).2 ⟨hadj v hv, ?_⟩, fun v w h => hmove v w ((hdel _ _).1 h).1⟩
    grind
  obtain ⟨c, A, hc, hcA, hmA, hA⟩ := ih hμ'
    (fun ν hν => huniq ν ⟨hν.1, fun v hv => ((hdel _ _).1 (hν.2.1 v hv)).1, fun v w h =>
      hν.2.2 v (μ v) (hμ'.2.1 v (hmove v w h))⟩)
    ⟨x, μ x, hμ'.2.1 x (hmove x y hxy)⟩
  simp only [hdel] at hA
  have hcc := hinv c
  have hcross : (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
    by_contra hcon
    refine hno ⟨c, A, hc, hcA, hmA, fun u v h hu hv => hA u v ⟨h, ?_⟩ hu hv⟩
    grind
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨A, c, hxy, hm, h1, h2, hc, hcA, hmA, fun u v h hu hv => ?_⟩
    have := hA u v
    grind
  · refine ⟨Aᶜ, μ c, hxy, hm, h2, fun h => h h1, by grind, hmA, by rw [hcc]; exact fun h => h hcA,
      fun u v h hu hv => ?_⟩
    have := hA v u
    have := h.symm
    rw [Set.mem_compl_iff] at hu hv
    grind

theorem hasBridge [Finite V] : ∀ (n m : ℕ) (G : SimpleGraph V) (μ : V → V),
    {v | μ v ≠ v}.ncard = n → {p : V × V | G.Adj p.1 p.2}.ncard = m → IsMateFunction G μ →
    (∀ ν : V → V, IsMateFunction G ν → ν = μ) → (∃ v w, G.Adj v w) → HasBridge G μ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro G μ hn hmc hμ huniq hex
  by_contra hno
  have hcut : ∀ x y, G.Adj x y → μ x ≠ y → ∃ A c, IsCut G μ A x y c := by
    intro x y hxy hm
    refine exists_cut hμ huniq hno hxy hm fun h1 h2 h3 => ihm _ ?_ _ μ hn rfl h1 h2 h3
    rw [← hmc]
    refine Set.ncard_lt_ncard ⟨fun p hp => ?_, fun h => ?_⟩ (Set.toFinite _)
    · exact (SimpleGraph.deleteEdges_adj.1 hp).1
    · exact (SimpleGraph.deleteEdges_adj.1 (h (show (x, y) ∈ _ from hxy))).2 rfl
  have hμ₀ := hμ
  obtain ⟨hinv, hadj, hmove⟩ := hμ
  -- there is an edge outside the matching
  obtain ⟨x, y, hxy, hm⟩ : ∃ x y, G.Adj x y ∧ μ x ≠ y := by
    by_contra hcon
    obtain ⟨v, w, h⟩ := hex
    refine hno ⟨v, {v}, hmove v w h, rfl, hmove v w h, fun x y hxy hx _ => ⟨hx, ?_⟩⟩
    obtain rfl : x = v := hx
    by_contra hne
    exact hcon ⟨x, y, hxy, fun e => hne e.symm⟩
  obtain ⟨A₀, c₀, hA₀⟩ := hcut x y hxy hm
  obtain ⟨A, ⟨p, b, a, hA⟩, hmin⟩ :=
    (wellFounded_lt (α := Set V)).has_min {A | ∃ p q c, IsCut G μ A p q c} ⟨A₀, x, y, c₀, hA₀⟩
  have hone : ∀ v ∈ A, v = a := fun v hv => minimal_eq hinv hadj hmove hno hcut hA
    (fun B hB x y z hc => hmin B ⟨x, y, z, hc⟩ hB) hv
  obtain ⟨hpq, hpm, hp, hq, hc, hcA, hmA, hA⟩ := hA
  obtain rfl := hone p hp
  have hdeg : ∀ w, G.Adj p w → w = b ∨ w = μ p := fun w hw =>
    (hA p w hw hp fun h => hw.ne (hone w h).symm).imp And.right And.right
  have hbp : b ≠ μ p := fun h => hpm h.symm
  refine hno (contr_bridge hμ₀ huniq rfl hpq hbp hdeg
    (ihn _ ?_ _ _ _ rfl rfl (drop_mate hμ₀ rfl hpq hbp) (drop_unique hμ₀ huniq rfl hpq hbp)
      ⟨b, drop μ p (μ p) b, (drop_mate hμ₀ rfl hpq hbp).2.1 b ?_⟩))
  · rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun v hv => ?_, fun h => ?_⟩ (Set.toFinite _)
    · simp only [Set.mem_ofPred_eq, drop] at hv ⊢
      grind
    · have := h (show p ∈ _ from hc)
      simp [drop] at this
  · simp only [drop, hpq.ne', hbp, or_self, ↓reduceIte]
    exact hmove b p hpq.symm

/-- **Kotzig's theorem.** -/
theorem kotzigStatement : KotzigStatement := by
  intro V _ _ G μ hμ huniq hex
  exact not_reachable_of_hasBridge (hasBridge _ _ G μ rfl rfl hμ huniq hex)

end Kotzig
end PfaffianPermutation
end GraphPuzzles
