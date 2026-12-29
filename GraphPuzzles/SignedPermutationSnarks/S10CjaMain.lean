module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Signed permutation snarks: Case 4 of the proof of Lemma 10.6, the label set `J`

If `K` has one `A`-run, then one of (4a), (4b), (4c) holds for `J = L_A` and `L_B`, and `J` has at
least three labels, at least two labels are outside `J`, and `J` has exactly two `B`-runs (83).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Cja

variable {ι : Type} [DecidableEq ι]

theorem mem_LA {Θ : TestGraph ι} {K : Finset (TV ι)} {i : ι} :
    i ∈ Θ.S10LA K ↔ i ∈ Θ.A ∧ TV.u i ∈ K := by
  rw [TestGraph.S10LA, Finset.mem_filter, List.mem_toFinset]

theorem mem_LB {Θ : TestGraph ι} {K : Finset (TV ι)} {i : ι} :
    i ∈ Θ.S10LB K ↔ i ∈ Θ.A ∧ TV.v i ∈ K := by
  rw [TestGraph.S10LB, Finset.mem_filter, List.mem_toFinset]

/-- The labels after `r` are labels of the row other than `r`. -/
theorem mem_labelsAfter {l : List ι} (hl : l.Nodup) {r i : ι} (hr : r ∈ l)
    (hi : i ∈ labelsAfter l r) : i ∈ l ∧ i ≠ r := by
  have hlt := List.idxOf_lt_length_of_mem hr
  have hrot : l.rotate (l.idxOf r) = r :: labelsAfter l r := by
    rw [labelsAfter, List.rotate_eq_drop_append_take hlt.le, List.drop_eq_getElem_cons hlt,
      List.getElem_idxOf hlt]
    rfl
  have hn : (r :: labelsAfter l r).Nodup := hrot ▸ List.nodup_rotate.mpr hl
  refine ⟨List.mem_rotate.mp (hrot ▸ List.mem_cons_of_mem r hi), ?_⟩
  rintro rfl
  exact (List.nodup_cons.mp hn).1 hi

/-- The next label is another label. -/
theorem cycNext_mem_ne {l : List ι} (hl : l.Nodup) (h2 : 2 ≤ l.length) {i : ι} (hi : i ∈ l) :
    cycNext l i ∈ l ∧ cycNext l i ≠ i := by
  have hlt := List.idxOf_lt_length_of_mem hi
  have hm : (l.idxOf i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have he : cycNext l i = l[(l.idxOf i + 1) % l.length] := by
    rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  refine ⟨he ▸ List.getElem_mem hm, fun h ↦ ?_⟩
  have h1 : l.idxOf (cycNext l i) = (l.idxOf i + 1) % l.length := by
    rw [he, hl.idxOf_getElem]
  rw [h] at h1
  rcases Nat.lt_or_ge (l.idxOf i + 1) l.length with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h1; omega
  · rw [show l.idxOf i + 1 = l.length by omega, Nat.mod_self] at h1; omega

/-- Two labels outside a set of labels. -/
theorem card_add_two_le {T : Strip ι} {J : Finset ι} (hJ : J ⊆ T.labels) {a b : ι} (ha : a ∈ T.α)
    (hb : b ∈ T.α) (hab : a ≠ b) (haJ : a ∉ J) (hbJ : b ∉ J) : J.card + 2 ≤ T.len := by
  have hs : insert a (insert b J) ⊆ T.labels := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    exacts [List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb, hJ hi]
  have hc := Finset.card_le_card hs
  have hn : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
  rw [Finset.card_insert_of_notMem (by simp [hab, haJ]), Finset.card_insert_of_notMem hbJ, hn] at hc
  omega

/-- `|V ∖ J| ≥ 2`: the set `V ∖ J` contains `r` and `α₁`, or `x` and `y`. -/
theorem card_LA_add_two_le {T : Strip ι} {Θ : TestGraph ι} {S K : Finset (TV ι)}
    (hB : S10BGeoStatement) (hC : S10ArcsStatement) (hF : T.S10Fail Θ S K) (hz : TV.z ∉ K)
    (hJ : Θ.S10LA K ⊆ T.labels) : (Θ.S10LA K).card + 2 ≤ T.len := by
  obtain ⟨-, -, hR, hE⟩ := hB ι T Θ S K hF
  have h5 : 5 ≤ T.α.length := hF.five
  rcases hF.test with ⟨d, r, hr, -, hΘ⟩ | ⟨x, hx, -, hΘ⟩
  · have h2 := hF.good.two
    obtain ⟨i, hi⟩ : ∃ i, Θ.A.head? = some i := by
      cases h : Θ.A with
      | nil => rw [h] at h2; simp at h2
      | cons a l => exact ⟨a, rfl⟩
    have hiA : i ∈ labelsAfter (dirRow d T.α) r := by
      have := List.mem_of_mem_head? (Option.mem_def.mpr hi)
      rwa [hΘ] at this
    have hd : (dirRow d T.α).Nodup ∧ ∀ j, j ∈ dirRow d T.α ↔ j ∈ T.α := by
      cases d
      · exact ⟨List.nodup_reverse.mpr T.nodup, fun j ↦ List.mem_reverse⟩
      · exact ⟨T.nodup, fun j ↦ Iff.rfl⟩
    obtain ⟨h1, h3⟩ := mem_labelsAfter hd.1 ((hd.2 r).mpr hr) hiA
    exact card_add_two_le hJ ((hd.2 i).mp h1) hr h3 ((hC ι T Θ S K hF hz).1 i hi)
      (hR d r hr hΘ).1
  · obtain ⟨h1, h2⟩ := cycNext_mem_ne T.nodup (by omega) hx
    obtain ⟨h3, -, h4, -⟩ := hE x hx hΘ
    exact card_add_two_le hJ h1 hx h2 h4 h3

/-- An `A`-run of `K` does not consist of one vertex: this vertex would have at most one
neighbour in `K`. -/
theorem card_LA_ne_one {Θ : TestGraph ι} {S K : Finset (TV ι)} (hG : Θ.Good) (hb : Θ.Barrier S K)
    (hz : TV.z ∉ K) : (Θ.S10LA K).card ≠ 1 := by
  classical
  intro h1
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
  have hiK := mem_LA.mp (hi ▸ Finset.mem_singleton_self i)
  have hcons : ∀ j, ¬ (TV.u j ∈ K ∧ (TestGraph.Consec Θ.A i j ∨ TestGraph.Consec Θ.A j i)) := by
    rintro j ⟨hj, hc⟩
    have hjA : j ∈ Θ.A := by
      rcases hc with ⟨k, h, h'⟩ | ⟨k, h, h'⟩
      exacts [List.mem_of_getElem? h', List.mem_of_getElem? h]
    have hji : j = i := Finset.mem_singleton.mp (hi ▸ mem_LA.mpr ⟨hjA, hj⟩)
    subst hji
    have hk : ∃ k, Θ.A[k]? = some j ∧ Θ.A[k + 1]? = some j := by
      rcases hc with h | h <;> exact h
    obtain ⟨k, h, h'⟩ := hk
    have hlt := (List.getElem?_eq_some_iff.mp h).1
    have := (hG.nodup.getElem?_inj hlt).mp (h.trans h'.symm)
    omega
  have hnb : ∀ y ∈ K, Θ.Adj (.u i) y → y = if Θ.t i then .w i else .v i := by
    intro y hy hadj
    cases y with
    | u j =>
      refine absurd ⟨hy, ?_⟩ (hcons j)
      rcases hadj with h | h
      · exact .inl (by by_contra hc; simp [TestGraph.arcW, hc] at h)
      · exact .inr (by by_contra hc; simp [TestGraph.arcW, hc] at h)
    | v j =>
      rcases hadj with h | h
      · have : i = j ∧ i ∈ Θ.A ∧ Θ.t i = false := by
          by_contra hc; simp only [TestGraph.arcW, hc, ↓reduceIte] at h; omega
        simp [← this.1, this.2.2]
      · simp [TestGraph.arcW] at h
    | w j =>
      rcases hadj with h | h
      · have : i = j ∧ i ∈ Θ.A ∧ Θ.t i = true := by
          by_contra hc; simp only [TestGraph.arcW, hc, ↓reduceIte] at h; omega
        simp [← this.1, this.2.2]
      · simp [TestGraph.arcW] at h
    | z => exact absurd hy hz
  have h2 := hb.deg _ hiK.2
  have h3 : Θ.degIn K (.u i) ≤ 1 := by
    rw [TestGraph.degIn, Finset.card_le_one]
    intro a ha b hb'
    rw [Finset.mem_filter] at ha hb'
    rw [hnb a ha.1 ha.2, hnb b hb'.1 hb'.2]
  omega

/-- **Case 4** of the proof of Lemma 10.6: (4a)–(4c) and (83). -/
theorem s10Case4JStatement (hA : S10AGeoStatement) (hB : S10BGeoStatement)
    (hC : S10ArcsStatement) (hEr : S10EraseArcStatement) : S10Case4JStatement := by
  intro ι _ T Θ S K hS hF ⟨hz, hshape⟩
  have hβ : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  have hone : ∃ p ℓ, TestGraph.OneRun .u Θ.A K p ℓ := by
    rcases hshape with ⟨p, ℓ, k, ℓ', h, hs⟩ | ⟨p, ℓ, hs⟩
    exacts [⟨p, ℓ, hs.1⟩, ⟨p, ℓ, hs.1⟩]
  have harc : Strip.IsCycArc T.α (Θ.S10LA K) := by
    obtain ⟨p, ℓ, h⟩ := hone
    exact ((hA ι T Θ S K hF).1 p ℓ h).2.1
  have hc2 := card_LA_add_two_le hB hC hF hz harc.subset
  have hci : ∀ J, 2 ≤ J.card → J.card + 2 ≤ T.len → Strip.IsCycArc T.α J →
      ¬ Strip.IsCycArc T.β J := fun J h2 h3 h4 h5 ↦ hS.noCI ⟨J, ⟨h4, h5⟩, h2, h3⟩
  rcases hshape with ⟨p, ℓ, k, ℓ', h, -, -, hE, hev, hnF, hhA, hx, hoth, -⟩ | ⟨p, ℓ, hs⟩
  · obtain ⟨hBarc, hBc⟩ := (hB ι T Θ S K hF).1 k ℓ' hE hnF
    have hB2 : 2 ≤ (Θ.S10LB K).card := by
      have := hE.1
      obtain ⟨m, hm⟩ := hev
      omega
    by_cases hv : TV.v h ∈ K
    · -- (4b)
      have hu : TV.u h ∉ K := fun hu ↦ hx.mp hu hv
      have hhLA : h ∉ Θ.S10LA K := fun hh ↦ hu (mem_LA.mp hh).2
      have hhLB : h ∈ Θ.S10LB K := mem_LB.mpr ⟨hhA, hv⟩
      have heq : Θ.S10LB K = insert h (Θ.S10LA K) := by
        ext i
        rw [Finset.mem_insert, mem_LA, mem_LB]
        by_cases hi : i = h
        · subst hi; simp [hhA, hv]
        · simp only [hi, false_or]
          exact and_congr_right fun hiA ↦ (hoth i hiA hi).symm
      have her : (Θ.S10LB K).erase h = Θ.S10LA K := by rw [heq, Finset.erase_insert hhLA]
      have hcard : (Θ.S10LB K).card = (Θ.S10LA K).card + 1 := by
        rw [heq, Finset.card_insert_of_notMem hhLA]
      have h3 : 3 ≤ (Θ.S10LA K).card := by
        have h1 := card_LA_ne_one hF.good hF.bar hz
        obtain ⟨m, hm⟩ := hev
        omega
      have hhβ : h ∈ T.β := List.mem_toFinset.mp (hBarc.subset hhLB)
      have hdel := (hEr ι T.β (Θ.S10LB K) h hβ hBarc hhβ).1 hhLB hB2
      rw [her] at hdel
      obtain ⟨hn, hp, hr⟩ := hdel.resolve_left (hci _ (by omega) hc2 harc)
      exact ⟨harc, h3, hc2, hr, .inr (.inl ⟨h, T.perm.mem_iff.mpr hhβ, hhLA, heq, hBarc, hn, hp⟩)⟩
    · -- (4c)
      have hu : TV.u h ∈ K := hx.mpr hv
      have hhLB : h ∉ Θ.S10LB K := fun hh ↦ hv (mem_LB.mp hh).2
      have hhLA : h ∈ Θ.S10LA K := mem_LA.mpr ⟨hhA, hu⟩
      have heq : Θ.S10LA K = insert h (Θ.S10LB K) := by
        ext i
        rw [Finset.mem_insert, mem_LA, mem_LB]
        by_cases hi : i = h
        · subst hi; simp [hhA, hu]
        · simp only [hi, false_or]
          exact and_congr_right fun hiA ↦ hoth i hiA hi
      have her : (Θ.S10LA K).erase h = Θ.S10LB K := by rw [heq, Finset.erase_insert hhLB]
      have hcard : (Θ.S10LA K).card = (Θ.S10LB K).card + 1 := by
        rw [heq, Finset.card_insert_of_notMem hhLB]
      have hhα : h ∈ T.α := List.mem_toFinset.mp (harc.subset hhLA)
      have hdel := (hEr ι T.α (Θ.S10LA K) h T.nodup harc hhα).1 hhLA (by omega)
      rw [her] at hdel
      obtain ⟨hn, hp, -⟩ := hdel.resolve_left fun h' ↦ hci _ hB2 (by omega) h' hBarc
      have hins := (hEr ι T.β (Θ.S10LB K) h hβ hBarc (T.perm.mem_iff.mp hhα)).2 hhLB (by omega)
      rw [← heq] at hins
      obtain ⟨-, -, hr⟩ := hins.resolve_left (hci _ (by omega) hc2 harc)
      exact ⟨harc, by omega, hc2, hr, .inr (.inr ⟨h, hhα, hhLB, heq, hBarc, hB2, hn, hp⟩)⟩
  · -- (4a)
    obtain ⟨hr, h3⟩ := (hB ι T Θ S K hF).2.1 ⟨p, ℓ, hs⟩
    have heq : Θ.S10LB K = Θ.S10LA K := by
      ext i
      rw [mem_LA, mem_LB]
      exact and_congr_right fun hiA ↦ (hs.2.2.1 i hiA).1.symm
    rw [heq] at hr h3
    exact ⟨harc, h3, hc2, hr, .inl heq⟩

end S10Cja
end SignedPermutationSnarks
end GraphPuzzles
