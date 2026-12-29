module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Lemma 10.2: the numbers of labels before and between the `A`-runs

* `mem_S_of_adj`: a vertex outside `K` that is adjacent to a vertex of `K` lies in `S`.
* `s10ArcsStatement`: Lemma 10.2 (a), (b).
* `rotate_eq_cons`: the row read from `r` is `r` followed by the labels after `r`.
* `arc_pos`: the place of `r` in the arc `X`.
* `s10ArcsRStatement`: Lemma 10.2 (c).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Rnk

variable {ι : Type} [DecidableEq ι]

/-- A vertex outside the component `K` that is adjacent to a vertex of `K` lies in `S`. -/
theorem mem_S_of_adj {Θ : TestGraph ι} {S K : Finset (TV ι)} (hK : Θ.IsComp S K) {x y : TV ι}
    (hx : x ∈ Θ.verts) (hxK : x ∉ K) (hy : y ∈ K) (h : Θ.Adj x y) : x ∈ S := by
  by_contra hS
  exact hxK (hK.2.2.1 y hy x (Finset.mem_sdiff.2 ⟨hx, hS⟩) (Or.symm h))

theorem notMem_K_of_mem_S {Θ : TestGraph ι} {S K : Finset (TV ι)} (hK : Θ.IsComp S K) {x : TV ι}
    (hx : x ∈ S) : x ∉ K := fun h ↦ (Finset.mem_sdiff.1 (hK.2.1 h)).2 hx

theorem u_mem_verts {Θ : TestGraph ι} {i : ι} (h : i ∈ Θ.A) : TV.u i ∈ Θ.verts := by
  simp [TestGraph.verts, h]

theorem adj_u {Θ : TestGraph ι} {j : ℕ} {i i' : ι} (h : Θ.A[j]? = some i)
    (h' : Θ.A[j + 1]? = some i') : Θ.Adj (.u i) (.u i') := by
  left
  have : TestGraph.Consec Θ.A i i' := ⟨j, h, h'⟩
  simp [TestGraph.arcW, this]

/-- The label before a run lies in `S`. -/
theorem before_run {Θ : TestGraph ι} {S K : Finset (TV ι)} (hK : Θ.IsComp S K) {j : ℕ} {i i' : ι}
    (h : Θ.A[j]? = some i) (h' : Θ.A[j + 1]? = some i') (hi : TV.u i ∉ K) (hi' : TV.u i' ∈ K) :
    TV.u i ∈ S :=
  mem_S_of_adj hK (u_mem_verts (List.mem_of_getElem? h)) hi hi' (adj_u h h')

/-- The label after a run lies in `S`. -/
theorem after_run {Θ : TestGraph ι} {S K : Finset (TV ι)} (hK : Θ.IsComp S K) {j : ℕ} {i i' : ι}
    (h : Θ.A[j]? = some i) (h' : Θ.A[j + 1]? = some i') (hi : TV.u i ∈ K) (hi' : TV.u i' ∉ K) :
    TV.u i' ∈ S :=
  mem_S_of_adj hK (u_mem_verts (List.mem_of_getElem? h')) hi' hi (Or.symm (adj_u h h'))

omit [DecidableEq ι] in
theorem some_at {l : List ι} {j : ℕ} (h : j < l.length) : ∃ i, l[j]? = some i :=
  ⟨l[j], List.getElem?_eq_getElem h⟩

/-- **Lemma 10.2 (a), (b).** -/
theorem s10ArcsStatement (hR : S9RankStatement) : S10ArcsStatement := by
  intro ι _ T Θ S K hF hz
  have hK := hF.bar.comp
  obtain ⟨hhead, h1, h2o, h2e⟩ := (hR ι Θ S K hF.good hF.bar).2 hz
  have hd : ∀ i, Θ.A[0]? = some i → TV.u i ∉ K := fun i hi ↦
    notMem_K_of_mem_S hK (hhead i (by rw [List.head?_eq_getElem?]; exact hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi hL
    exact notMem_K_of_mem_S hK (hhead i hi) (Finset.mem_filter.1 hL).2
  · intro hZ i hi hL
    exact notMem_K_of_mem_S hK ((hF.bar.z_comp hZ hz).2.2 i hi) (Finset.mem_filter.1 hL).2
  · intro p ℓ h hℓ
    obtain ⟨hl, hle, hm⟩ := id h
    rcases p with _ | q
    · obtain ⟨i, hi⟩ := some_at (l := Θ.A) (j := 0) (by omega)
      exact absurd ((hm 0 i hi).2 (by omega)) (hd i hi)
    · obtain ⟨i, hi⟩ := some_at (l := Θ.A) (j := q) (by omega)
      obtain ⟨i', hi'⟩ := some_at (l := Θ.A) (j := q + 1) (by omega)
      have hn : TV.u i ∉ K := fun hc ↦ by have := (hm q i hi).1 hc; omega
      exact (h1 _ _ h hℓ q i hi hn).1 (before_run hK hi hi' hn ((hm _ i' hi').2 (by omega)))
  · intro p ℓ p' ℓ' h hpar
    obtain ⟨hl, hlt, hl', hle, hm⟩ := id h
    rcases p with _ | q
    · obtain ⟨i, hi⟩ := some_at (l := Θ.A) (j := 0) (by omega)
      exact absurd ((hm 0 i hi).2 (by omega)) (hd i hi)
    obtain ⟨q', rfl⟩ : ∃ q', p' = q' + 1 := ⟨p' - 1, by omega⟩
    obtain ⟨m, hmℓ⟩ : ∃ m, q + 1 + ℓ = m + 1 := ⟨q + ℓ, by omega⟩
    obtain ⟨i, hi⟩ := some_at (l := Θ.A) (j := q) (by omega)
    obtain ⟨i', hi'⟩ := some_at (l := Θ.A) (j := q + 1) (by omega)
    obtain ⟨a, ha⟩ := some_at (l := Θ.A) (j := m) (by omega)
    obtain ⟨a', ha'⟩ := some_at (l := Θ.A) (j := m + 1) (by omega)
    obtain ⟨b, hb⟩ := some_at (l := Θ.A) (j := q') (by omega)
    obtain ⟨b', hb'⟩ := some_at (l := Θ.A) (j := q' + 1) (by omega)
    have ni : TV.u i ∉ K := fun hc ↦ by have := (hm q i hi).1 hc; omega
    have na : TV.u a' ∉ K := fun hc ↦ by have := (hm _ a' ha').1 hc; omega
    have nb : TV.u b ∉ K := fun hc ↦ by have := (hm _ b hb).1 hc; omega
    have si := before_run hK hi hi' ni ((hm _ i' hi').2 (by omega))
    have sa := after_run hK ha ha' ((hm _ a ha).2 (by omega)) na
    have sb := before_run hK hb hb' nb ((hm _ b' hb').2 (by omega))
    rcases Nat.even_or_odd ℓ with he | ho
    · have key := h2e _ _ _ _ h he (hpar.1 he)
      have k1 := (key _ _ hi ni).1 si
      have k2 := (key _ _ ha' na).1 sa
      have k3 := (key _ _ hb nb).1 sb
      have e1 : ¬ (q + 1 + ℓ ≤ q ∧ q < q' + 1) := by omega
      have e2 : q + 1 + ℓ ≤ m + 1 ∧ m + 1 < q' + 1 := by omega
      have e3 : q + 1 + ℓ ≤ q' ∧ q' < q' + 1 := by omega
      simp only [e1, ↓reduceIte] at k1
      simp only [e2, and_self, ↓reduceIte] at k2
      simp only [e3, and_self, ↓reduceIte] at k3
      refine ⟨k1, ?_⟩
      rw [Nat.even_iff] at k2 k3
      rw [Nat.odd_iff]
      omega
    · have ho' : Odd ℓ' := by
        rw [← Nat.not_even_iff_odd] at ho ⊢
        exact fun hc ↦ ho (hpar.2 hc)
      have key := h2o _ _ _ _ h ho ho'
      have k1 := (key _ _ hi ni).1 si
      have k2 := (key _ _ ha' na).1 sa
      have k3 := (key _ _ hb nb).1 sb
      refine ⟨k1, ?_⟩
      rw [Nat.odd_iff] at k2 k3 ⊢
      omega

/-- The row read from `r` is `r` followed by the labels after `r`. -/
theorem rotate_eq_cons {l : List ι} {r : ι} (hr : r ∈ l) :
    l.rotate (l.idxOf r) = r :: labelsAfter l r := by
  have hlt := List.idxOf_lt_length_iff.2 hr
  have h0 : (l.rotate (l.idxOf r))[0]? = some r := by
    rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hlt,
      List.getElem?_eq_getElem hlt, List.getElem_idxOf]
  unfold labelsAfter
  cases h : l.rotate (l.idxOf r) with
  | nil => simp [h] at h0
  | cons a t => simp [h] at h0; simp [h0]

/-- The place of `r` in a set `X` that consists of `r`, the first `p` labels after `r` and all
labels after the first `e` of them. -/
theorem arc_pos {l : List ι} (hl : l.Nodup) {r : ι} (hr : r ∈ l) {X : Finset ι} {p e : ℕ}
    (hpe : p ≤ e) (he : e + 1 ≤ l.length) (hX : X.card + e = l.length + p) (hrX : r ∈ X)
    (hin : ∀ j i, (labelsAfter l r)[j]? = some i → j < p ∨ e ≤ j → i ∈ X) :
    S10ArcPos l X r (X.card - 1 - p) := by
  have hlt := List.idxOf_lt_length_iff.2 hr
  have hcons := rotate_eq_cons hr
  have hXl : X.card ≤ l.length := by omega
  obtain ⟨c, hc⟩ : ∃ c, X.card = c + 1 + p := ⟨X.card - 1 - p, by omega⟩
  have hc' : X.card - 1 - p = c := by omega
  rw [hc']
  have hrot : ∀ j, j < l.length → (l.rotate (l.idxOf r + (l.length - c)))[j]? =
      (r :: labelsAfter l r)[(j + (l.length - c)) % l.length]? := by
    intro j hj
    rw [← List.rotate_rotate, hcons, List.getElem?_rotate]
    · rw [← hcons, List.length_rotate]
    · rw [← hcons, List.length_rotate]; exact hj
  refine ⟨by omega, l.idxOf r + (l.length - c), ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [List.mem_toFinset, List.mem_iff_getElem?] at hi
      obtain ⟨j, hj⟩ := hi
      rw [List.getElem?_take] at hj
      split_ifs at hj with hjX
      rw [hrot j (by omega)] at hj
      rcases Nat.lt_or_ge j c with h | h
      · obtain ⟨m, hm⟩ : ∃ m, j + (l.length - c) = m + 1 := ⟨j + (l.length - c) - 1, by omega⟩
        rw [Nat.mod_eq_of_lt (by omega), hm, List.getElem?_cons_succ] at hj
        exact hin m i hj (Or.inr (by omega))
      · have hm : j + (l.length - c) = (j - c) + l.length := by omega
        rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hj
        rcases hd : j - c with _ | m
        · rw [hd, List.getElem?_cons_zero, Option.some.injEq] at hj
          exact hj ▸ hrX
        · rw [hd, List.getElem?_cons_succ] at hj
          exact hin m i hj (Or.inl (by omega))
    · rw [List.toFinset_card_of_nodup ((List.nodup_rotate.2 hl).sublist (List.take_sublist _ _)),
        List.length_take, List.length_rotate]
      omega
  · rw [hrot c (by omega)]
    have hm : c + (l.length - c) = l.length := by omega
    rw [hm, Nat.mod_self, List.getElem?_cons_zero]

omit [DecidableEq ι] in
theorem dirRow_facts (d : Bool) (l : List ι) :
    (∀ i, i ∈ dirRow d l ↔ i ∈ l) ∧ (dirRow d l).length = l.length ∧
      ((dirRow d l).Nodup ↔ l.Nodup) := by
  cases d <;> simp [dirRow]

/-- The next label after `r` is the first of the labels after `r`. -/
theorem cycNext_eq {l : List ι} {r : ι} (hr : r ∈ l) (h2 : 2 ≤ l.length) :
    (labelsAfter l r)[0]? = some (cycNext l r) := by
  have h : (l.rotate (l.idxOf r))[1]? = (labelsAfter l r)[0]? := by
    rw [rotate_eq_cons hr, List.getElem?_cons_succ]
  have hlt : (l.idxOf r + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  rw [← h, List.getElem?_rotate (by omega), Nat.add_comm 1, cycNext, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some]

/-- **Lemma 10.2 (c).** -/
theorem s10ArcsRStatement (hR : S9RankStatement) (hG : S10AGeoStatement) : S10ArcsRStatement := by
  intro ι _ T d r S K hr hF hOT
  have hz : TV.z ∉ K := hOT.elim (fun h ↦ h.1) (fun h ↦ h.1)
  obtain ⟨-, -, hA1, hA2⟩ := s10ArcsStatement hR ι T _ S K hF hz
  obtain ⟨hG1, hG2, hG3, -⟩ := hG ι T _ S K hF
  obtain ⟨hmem, hlen, hnd⟩ := dirRow_facts d T.α
  have hAeq : (T.testR d r).A = labelsAfter (dirRow d T.α) r := rfl
  have hr' : r ∈ dirRow d T.α := (hmem r).2 hr
  have hnd' : (dirRow d T.α).Nodup := hnd.2 T.nodup
  have hlab : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
  have hlen' : (dirRow d T.α).length = T.len := hlen
  have hn := hF.five
  have hodd := hF.odd
  have hcons := rotate_eq_cons hr'
  have hAlen : (labelsAfter (dirRow d T.α) r).length + 1 = T.len := by
    rw [← hlen', ← List.length_rotate (l := dirRow d T.α) (n := (dirRow d T.α).idxOf r), hcons,
      List.length_cons]
  have hcnd : (r :: labelsAfter (dirRow d T.α) r).Nodup := hcons ▸ List.nodup_rotate.2 hnd'
  have hAl : ∀ i ∈ labelsAfter (dirRow d T.α) r, i ∈ T.labels := by
    intro i hi
    have : i ∈ (dirRow d T.α).rotate ((dirRow d T.α).idxOf r) := by
      rw [hcons]; exact List.mem_cons_of_mem _ hi
    exact List.mem_toFinset.2 ((hmem i).1 (List.mem_rotate.1 this))
  -- the common part
  have main : ∀ p e, Odd p → p ≤ e → e + 1 ≤ T.len →
      (T.S10X (T.testR d r) K).card + e = T.len + p →
      Even (T.S10X (T.testR d r) K).card →
      (∀ j i, (T.testR d r).A[j]? = some i → TV.u i ∈ K → p ≤ j ∧ j < e) →
      Strip.IsCycArc T.α (T.S10X (T.testR d r) K) →
      Strip.IsCycArc T.α (T.S10X (T.testR d r) K) ∧ r ∈ T.S10X (T.testR d r) K ∧
        cycNext (dirRow d T.α) r ∈ T.S10X (T.testR d r) K ∧
        Even (T.S10X (T.testR d r) K).card ∧
        ∃ c, Even c ∧ S10ArcPos (dirRow d T.α) (T.S10X (T.testR d r) K) r c := by
    intro p e hp hpe he hcard hev hK harc
    rw [hAeq] at hK
    have hrX : r ∈ T.S10X (T.testR d r) K := by
      have hrA : r ∉ (T.testR d r).A := (List.nodup_cons.1 hcnd).1
      simp only [Strip.S10X, TestGraph.S10LA, TestGraph.S10W, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_filter, List.mem_toFinset]
      exact ⟨List.mem_toFinset.2 hr, fun h ↦ h.elim (fun h ↦ hrA h.1) (fun h ↦ hrA h.1)⟩
    have hpos : ∀ a ∈ labelsAfter (dirRow d T.α) r, TV.u a ∈ K →
        p ≤ (labelsAfter (dirRow d T.α) r).idxOf a ∧
          (labelsAfter (dirRow d T.α) r).idxOf a < e := by
      intro a ha haK
      have hlt := List.idxOf_lt_length_iff.2 ha
      exact hK _ a (by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]) haK
    have hin : ∀ j i, (labelsAfter (dirRow d T.α) r)[j]? = some i → j < p ∨ e ≤ j →
        i ∈ T.S10X (T.testR d r) K := by
      intro j i hj hje
      have hiA := List.mem_of_getElem? hj
      obtain ⟨hjl, hji⟩ := List.getElem?_eq_some_iff.1 hj
      have hidx : (labelsAfter (dirRow d T.α) r).idxOf i = j := by
        rw [← hji]; exact (List.nodup_cons.1 hcnd).2.idxOf_getElem j hjl
      simp only [Strip.S10X, TestGraph.S10LA, TestGraph.S10W, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_filter, List.mem_toFinset, hAeq]
      refine ⟨hAl i hiA, ?_⟩
      rintro (⟨-, h⟩ | ⟨-, -, ⟨a, ha, hlt, haK⟩, ⟨b, hb, hlt', hbK⟩⟩)
      · have := hK j i hj h; omega
      · have h1 := hpos a ha haK
        have h2 := hpos b hb hbK
        rw [hidx] at hlt hlt'
        omega
    have hp0 : 0 < p := hp.pos
    refine ⟨harc, hrX, hin 0 _ (cycNext_eq hr' (by omega)) (Or.inl hp0), hev, _, ?_,
      arc_pos hnd' hr' hpe (by omega) (by omega) hrX hin⟩
    rw [Nat.even_iff] at hev ⊢
    rw [Nat.odd_iff] at hp
    omega
  rcases hOT with ⟨-, h1⟩ | ⟨-, p, ℓ, p', ℓ', k, m, h2⟩
  · obtain ⟨p, ℓ, hrun, hℓ⟩ : ∃ p ℓ, TestGraph.OneRun .u (T.testR d r).A K p ℓ ∧ Odd ℓ := by
      rcases h1 with ⟨p, ℓ, k, ℓ', h, hs⟩ | ⟨p, ℓ, hs⟩
      · exact ⟨p, ℓ, hs.1, hs.2.1⟩
      · exact ⟨p, ℓ, hs.1, hs.2.1⟩
    obtain ⟨-, -, hcard, hXeq, harc⟩ := hG1 p ℓ hrun
    have hXc : (T.S10X (T.testR d r) K).card = T.len - ℓ := by
      rw [hXeq, Finset.card_sdiff_of_subset, hlab, hcard]
      exact fun i hi ↦ hAl i (List.mem_toFinset.1 (Finset.mem_filter.1 hi).1)
    have hle : p + ℓ ≤ (labelsAfter (dirRow d T.α) r).length := hrun.2.1
    refine main p (p + ℓ) (hA1 p ℓ hrun hℓ) (by omega) (by omega) (by omega) ?_
      (fun j i hj hi ↦ (hrun.2.2 j i hj).1 hi) harc
    rw [Nat.odd_iff] at hodd hℓ
    rw [hXc, Nat.even_iff]
    omega
  · obtain ⟨hrun, hpar, -⟩ := h2
    obtain ⟨hp, hw⟩ := hA2 p ℓ p' ℓ' hrun hpar
    obtain ⟨hcA, hcW⟩ := hG2 p ℓ p' ℓ' hrun
    obtain ⟨-, harc, hdis, hun, -⟩ := hG3 (Or.inl ⟨p, ℓ, p', ℓ', hrun⟩)
    have hsub : (T.testR d r).S10LA K ⊆ T.labels :=
      fun i hi ↦ hAl i (List.mem_toFinset.1 (Finset.mem_filter.1 hi).1)
    have hXc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hsub, hlab, hcA, hcW]
      at hXc
    have hle : p' + ℓ' ≤ (labelsAfter (dirRow d T.α) r).length := hrun.2.2.2.1
    have hlt := hrun.2.1
    refine main p (p' + ℓ') hp (by omega) (by omega) (by omega) ?_ ?_ harc
    · have hs : Even (ℓ + ℓ') := Nat.even_add.2 hpar
      rw [Nat.odd_iff] at hodd hw
      rw [Nat.even_iff] at hs ⊢
      omega
    · intro j i hj hi
      have := (hrun.2.2.2.2 j i hj).1 hi
      omega

end S10Rnk
end SignedPermutationSnarks
end GraphPuzzles
