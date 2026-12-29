module

public import GraphPuzzles.SignedPermutationSnarks.S11SidArc

@[expose] public section

/-!
# Lemma 11.5 (b): the structure of a shore with three marked edges

`s11SideStatement`: conclusions (3) and (4) in the proof of Lemma 11.5 (b).

With the bits `κ₀` of the shore `X`, an edge inside `X` is marked after the switching `γ` if and
only if `κ i = (κ₀ i != γ i)` differs at its ends. The set `S_g` consists of the labels of `X` with
the value `κ d`. Along `C_A` the bits `κ₀` are constant on every run, since all `A`-edges are
positive in `η`; so on the second `A`-run the functions `κ` and `γ` change at the same edges.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Sid

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

theorem neg_iff {X : Finset ι} {κ₀ : ι → Bool} (h : T.S11BitsFor X κ₀) (γ : ι → Bool)
    {e : Bool × ι} (he : e ∈ T.S11edges) (hX : T.S11In X e) :
    T.S11neg γ e = true ↔ (κ₀ e.2 != γ e.2) ≠ (κ₀ (T.S11nxt e.1 e.2) != γ (T.S11nxt e.1 e.2)) := by
  have h1 := h e he hX
  revert h1
  unfold Strip.S11neg
  generalize (e.1 && (T.bitR e.2 == T.bitR (T.S11nxt e.1 e.2))) = A
  cases A <;> cases κ₀ e.2 <;> cases κ₀ (T.S11nxt e.1 e.2) <;> cases γ e.2 <;>
    cases γ (T.S11nxt e.1 e.2) <;> simp

/-- Along `C_A` the bits of `X` do not change. -/
theorem bits_A {X : Finset ι} {κ₀ : ι → Bool} (h : T.S11BitsFor X κ₀) {i : ι}
    (he : (false, i) ∈ T.S11edges) (hi : i ∈ X) (hn : T.S11nxt false i ∈ X) :
    κ₀ i = κ₀ (T.S11nxt false i) := by
  have h1 := h (false, i) he ⟨hi, hn⟩
  by_contra hne
  have := h1.mpr hne
  simp [Strip.S11neg] at this

/-- With three marks, two of them on `C_A`, the marked edges are `g`, `g'` and `f`. -/
theorem marks_unique {γ : ι → Bool} {a a' w : ι}
    (h2 : T.S11numNeg false γ = 2) (h1 : T.S11numNeg true γ = 1)
    (ha : a ∈ T.labels) (ha' : a' ∈ T.labels) (hw : w ∈ T.labels) (hne : a ≠ a')
    (na : T.S11neg γ (false, a) = true) (na' : T.S11neg γ (false, a') = true)
    (nw : T.S11neg γ (true, w) = true) :
    (∀ i ∈ T.labels, T.S11neg γ (false, i) = true → i = a ∨ i = a') ∧
      ∀ i ∈ T.labels, T.S11neg γ (true, i) = true → i = w := by
  have hm : ∀ b i, i ∈ T.labels → T.S11neg γ (b, i) = true →
      (b, i) ∈ (T.S11marks γ).filter fun e ↦ e.1 = b := by
    intro b i hi hn
    simp [Strip.S11marks, Strip.S11edges, hi, hn]
  constructor
  · intro i hi hn
    have hsub : ({(false, a), (false, a')} : Finset (Bool × ι)) ⊆
        (T.S11marks γ).filter fun e ↦ e.1 = false := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hm _ _ ha na
      · rw [Finset.mem_singleton.mp he]
        exact hm _ _ ha' na'
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      have hc : ({(false, a), (false, a')} : Finset (Bool × ι)).card = 2 :=
        Finset.card_pair (by simpa using hne)
      rw [hc]
      exact h2.le)
    have := hm _ _ hi hn
    rw [← heq] at this
    simpa using this
  · intro i hi hn
    have := Finset.card_le_one.mp h1.le _ (hm _ _ hi hn) _ (hm _ _ hw nw)
    simpa using this

/-- **Lemma 11.5 (b), the structure of a shore with three marks**; conclusions (3) and (4). -/
theorem s11SideStatement (hThree : S11PartsThreeStatement) (hRuns : S11RunsStatement)
    (hFew : S11FewStatement) (hNb : S11NeighbourStatement) : S11SideStatement := by
  intro ι _ T γ a a' v d X hG hB hS ht
  obtain ⟨hB1, hA2, hprv, hnn⟩ := (hThree ι T γ X hB.state ht).2 a hS
  obtain ⟨κ₀, hκ₀⟩ := hS.balanced
  obtain ⟨hXsub, hX2, hXn, -⟩ := hS.tight
  have h5 := hG.five
  have hlab : ∀ {i}, i ∈ T.labels ↔ i ∈ T.α := List.mem_toFinset
  have hXα : ∀ {i}, i ∈ X → i ∈ T.α := fun h ↦ hlab.mp (hXsub h)
  have hedge : ∀ b {i}, i ∈ X → (b, i) ∈ T.S11edges := fun b i h ↦ by
    simp [Strip.S11edges, hXsub h]
  have hXne : X ≠ T.labels := by
    rintro rfl
    have : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
    omega
  -- the marked edges
  obtain ⟨-, -, -, hf⟩ := hFew ι T hG.odd (by omega) γ
  have hst : (T.S11marks γ).card = 3 := hB.state
  obtain ⟨hF2, hF1, -⟩ := hf hG.breaks (by omega)
  have hallIn : ∀ b i, i ∈ T.α → T.S11neg γ (b, i) = true → T.S11In X (b, i) := by
    intro b i hi hn
    have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (T.S11In X) (T.S11marks γ))
      (by rw [hst]; exact ht.ge)
    have hm : (b, i) ∈ T.S11marks γ := by
      simp [Strip.S11marks, Strip.S11edges, hlab.mpr hi, hn]
    rw [← heq] at hm
    exact (Finset.mem_filter.mp hm).2
  obtain ⟨w, hwα, hwn, hvd⟩ : ∃ w ∈ T.α, T.S11neg γ (true, w) = true ∧
      ((d = T.S11nxt true v ∧ v = w) ∨ (v = T.S11nxt true d ∧ d = w)) := by
    rcases hB.mark_f with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨v, hB.v_mem, h2, .inl ⟨h1, rfl⟩⟩
    · exact ⟨d, hB.d_mem, h2, .inr ⟨h1, rfl⟩⟩
  obtain ⟨huA, huB⟩ := marks_unique T hF2 hF1 (hlab.mpr hB.a_mem) (hlab.mpr hB.a'_mem)
    (hlab.mpr hwα) hB.ne hB.mark_a hB.mark_a' hwn
  obtain ⟨haX, hnaX⟩ := hallIn _ _ hB.a_mem hB.mark_a
  obtain ⟨ha'X, hna'X⟩ := hallIn _ _ hB.a'_mem hB.mark_a'
  obtain ⟨hwX, hnwX⟩ := hallIn _ _ hwα hwn
  simp only at haX hnaX ha'X hna'X hwX hnwX
  have hdX : d ∈ X := by
    rcases hvd with ⟨h1, rfl⟩ | ⟨-, rfl⟩
    · rw [h1]; exact hnwX
    · exact hwX
  -- the bits
  obtain ⟨κ, hκ⟩ : ∃ κ : ι → Bool, κ = fun i ↦ κ₀ i != γ i := ⟨_, rfl⟩
  have hmark : ∀ b i, i ∈ X → T.S11nxt b i ∈ X →
      (T.S11neg γ (b, i) = true ↔ κ i ≠ κ (T.S11nxt b i)) := by
    intro b i hi hn
    rw [hκ]
    exact neg_iff T hκ₀ γ (hedge b hi) ⟨hi, hn⟩
  have hga := (hmark _ _ haX hnaX).mp hB.mark_a
  have hga' := (hmark _ _ ha'X hna'X).mp hB.mark_a'
  have hvκ : κ v ≠ κ d := by
    have := (hmark _ _ hwX hnwX).mp hwn
    rcases hvd with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rw [h1]; exact this
    · rw [h1]; exact this.symm
  have hbool : ∀ x y z : Bool, x ≠ y → (x = z ↔ ¬ y = z) := by decide
  have hRX := (hRuns ι T (by omega) X hXsub ⟨a, haX⟩ hXne).2
  -- neighbours along `C_A`
  have hN : ∀ {i}, i ∈ T.α → T.S11nxt false (T.S11prv false i) = i ∧
      T.S11prv false (T.S11nxt false i) = i ∧
      ∀ j, T.AAdj i j ↔ j = T.S11nxt false i ∨ j = T.S11prv false i := by
    intro i hi
    obtain ⟨-, -, h1, h2, -, -, -, h3⟩ := (hNb ι T h5 hG.simple i hi).1 false
    exact ⟨h1, h2, h3⟩
  have hinj : ∀ {i j}, i ∈ T.α → j ∈ T.α → T.S11nxt false i = T.S11nxt false j → i = j := by
    intro i j hi hj e
    rw [← (hN hi).2.1, e, (hN hj).2.1]
  refine ⟨X.filter fun i ↦ κ i = κ d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the arc
    obtain ⟨s, ℓ, hrun, harc⟩ := (hRX true).2.1 hB1
    have hlen : T.β.length = T.len := T.perm.length_eq.symm
    obtain ⟨d', m, h1, h2, h3, h4⟩ := arcSide (l := T.β) (T.perm.nodup_iff.mp T.nodup) (s := s)
      (ℓ := ℓ) (by rw [hlen]; exact hrun.2.2.1) κ harc
      (by rw [hlen]; exact hrun.2.2.2.2.1) (w := w) (v := v) (d := d) hwX hnwX
      (by
        intro i hi hn
        refine (hmark true i hi hn).symm.trans ⟨huB i (hXsub hi), ?_⟩
        rintro rfl
        exact hwn) hvd
    exact ⟨d', m, h1, h2, by rw [← hlen]; exact h3, h4⟩
  · simp [hvκ]
  · simp only [Finset.mem_filter, haX, hnaX, true_and]
    exact hbool _ _ _ hga
  · simp only [Finset.mem_filter, ha'X, hna'X, true_and]
    exact hbool _ _ _ hga'
  · -- the end of `g` has no neighbour
    rintro c hc hce j hj hadj
    obtain ⟨hcX, hcκ⟩ := Finset.mem_filter.mp hc
    obtain ⟨hjX, hjκ⟩ := Finset.mem_filter.mp hj
    have hj' := ((hN (hXα hcX)).2.2 j).mp hadj
    rcases hce with rfl | rfl
    · rcases hj' with rfl | rfl
      · exact hga (hcκ.trans hjκ.symm)
      · exact hprv hjX
    · rcases hj' with rfl | rfl
      · exact hnn hjX
      · rw [(hN hB.a_mem).2.1] at hjκ
        exact hga (hjκ.trans hcκ.symm)
  · -- the end of `g'`
    -- the `A`-run `Z` that is not the set of ends of `g`
    obtain ⟨Z, hZX, hcl, hconst, hdZ, ha'Z, haZ⟩ : ∃ Z ⊆ X,
        (∀ i ∈ Z, ∀ j ∈ X, T.AAdj i j → j ∈ Z) ∧
        (∀ f : ι → Bool, (∀ i ∈ Z, T.S11nxt false i ∈ X → f i = f (T.S11nxt false i)) →
          ∀ i ∈ Z, ∀ j ∈ Z, f i = f j) ∧ d ∈ Z ∧ a' ∈ Z ∧ a ∉ Z := by
      have key : ∀ s ℓ s' ℓ', T.S11RunAt false X s ℓ → T.S11RunAt false X s' ℓ' →
          Disjoint (T.S11arc false s ℓ) (T.S11arc false s' ℓ') →
          T.S11arc false s ℓ ∪ T.S11arc false s' ℓ' = X → a ∈ T.S11arc false s ℓ →
          ∃ Z ⊆ X, (∀ i ∈ Z, ∀ j ∈ X, T.AAdj i j → j ∈ Z) ∧
          (∀ f : ι → Bool, (∀ i ∈ Z, T.S11nxt false i ∈ X → f i = f (T.S11nxt false i)) →
            ∀ i ∈ Z, ∀ j ∈ Z, f i = f j) ∧ d ∈ Z ∧ a' ∈ Z ∧ a ∉ Z := by
        intro s ℓ s' ℓ' hr hr' hdis hun haR
        have hends : ∀ i ∈ T.S11arc false s ℓ, i = a ∨ i = T.S11nxt false a := by
          intro i hi
          have := ((hRX false).2.2.2 s ℓ hr).2
            (fun i ↦ decide (i = a ∨ i = T.S11nxt false a)) (by
              intro i hi hn
              have hiX : i ∈ X := hr.2.2.2.1 hi
              apply decide_eq_decide.mpr
              constructor
              · rintro (rfl | rfl)
                · exact .inr rfl
                · exact absurd hn hnn
              · rintro (h | h)
                · exfalso
                  apply hprv
                  rw [← h, (hN (hXα hiX)).2.1]
                  exact hiX
                · exact .inl (hinj (hXα hiX) hB.a_mem h)) i hi a haR
          simpa using this
        have hother : ∀ i ∈ X, i ≠ a → i ≠ T.S11nxt false a → i ∈ T.S11arc false s' ℓ' := by
          intro i hi h1 h2
          rw [← hun] at hi
          rcases Finset.mem_union.mp hi with h | h
          · rcases hends i h with h | h
            · exact absurd h h1
            · exact absurd h h2
          · exact h
        have hrr := (hRX false).2.2.2 s' ℓ' hr'
        refine ⟨T.S11arc false s' ℓ', hr'.2.2.2.1, hrr.1, hrr.2, hother d hdX ?_ ?_,
          hother a' ha'X hB.ne.symm ?_, Finset.disjoint_left.mp hdis haR⟩
        · rintro rfl
          exact hB.free (.inl hB.mark_a)
        · intro e
          apply hB.free
          right
          rw [e, (hN hB.a_mem).2.1]
          exact hB.mark_a
        · intro e
          rw [e] at hna'X
          exact hnn hna'X
      obtain ⟨s, ℓ, s', ℓ', hr, hr', hdis, hun⟩ := (hRX false).2.2.1 hA2
      have haU := haX
      rw [← hun] at haU
      rcases Finset.mem_union.mp haU with h | h
      · exact key s ℓ s' ℓ' hr hr' hdis hun h
      · exact key s' ℓ' s ℓ hr' hr hdis.symm (by rw [Finset.union_comm]; exact hun) h
    have hna'Z : T.S11nxt false a' ∈ Z :=
      hcl a' ha'Z _ hna'X (((hN hB.a'_mem).2.2 _).mpr (.inl rfl))
    -- an edge inside `Z` other than `g'` is unmarked
    have hun : ∀ i ∈ Z, T.S11nxt false i ∈ X → i ≠ a' → κ i = κ (T.S11nxt false i) := by
      intro i hi hn hne
      by_contra h
      rcases huA i (hXsub (hZX hi)) ((hmark false i (hZX hi) hn).mpr h) with rfl | rfl
      · exact haZ hi
      · exact hne rfl
    rintro c hc hce
    obtain ⟨hcX, hcκ⟩ := Finset.mem_filter.mp hc
    have hcZ : c ∈ Z := by
      rcases hce with rfl | rfl
      · exact ha'Z
      · exact hna'Z
    have hcd : c ≠ d := by
      rintro rfl
      apply hB.free
      rcases hce with rfl | rfl
      · exact .inl hB.mark_a'
      · right
        rw [(hN hB.a'_mem).2.1]
        exact hB.mark_a'
    refine ⟨hcd, ?_, ?_⟩
    · have h0 : κ₀ c = κ₀ d := hconst κ₀ (fun i hi hn ↦
        bits_A T hκ₀ (hedge false (hZX hi)) (hZX hi) hn) c hcZ d hdZ
      rw [hκ] at hcκ
      simp only [h0] at hcκ
      revert hcκ
      cases κ₀ d <;> cases γ c <;> cases γ d <;> simp
    · by_contra hno
      have hno' : ∀ j ∈ X, κ j = κ d → ¬ T.AAdj c j := fun j hj hk h ↦
        hno ⟨j, Finset.mem_filter.mpr ⟨hj, hk⟩, h⟩
      have := hconst (fun i ↦ decide (i = c) != κ i) (by
        intro i hi hn
        have hiα := hXα (hZX hi)
        by_cases hia : i = a'
        · subst hia
          have hne : i ≠ T.S11nxt false i := fun e ↦ hga' (congrArg κ e)
          have hx : (decide (i = c)) = !decide (T.S11nxt false i = c) := by
            rcases hce with rfl | rfl
            · simp [hne.symm]
            · simp [hne]
          simp only [hx]
          revert hga'
          cases κ i <;> cases κ (T.S11nxt false i) <;>
            cases decide (T.S11nxt false i = c) <;> simp
        · have hk := hun i hi hn hia
          have h1 : i ≠ c := by
            rintro rfl
            exact hno' _ hn (hk.symm.trans hcκ) (((hN hiα).2.2 _).mpr (.inl rfl))
          have h2 : T.S11nxt false i ≠ c := by
            intro e
            rw [e] at hk
            exact hno' i (hZX hi) (hk.trans hcκ)
              (((hN (hXα hcX)).2.2 _).mpr (.inr (by rw [← e, (hN hiα).2.1])))
          simp [h1, h2, hk]) c hcZ d hdZ
      simp only [hcκ, decide_true, hcd.symm, decide_false] at this
      revert this
      cases κ d <;> simp

end S11Sid
end SignedPermutationSnarks
end GraphPuzzles
