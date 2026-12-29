module

public import GraphPuzzles.SignedPermutationSnarks.S8SecHat

@[expose] public section

/-!
# Signed permutation snarks: the strip at `F`

Section 8.4, Case 2 of the proof of Proposition 8.1: the strip `T̂` at `F` is adapted to `F`
(`s8HatAdaptedStatement`), and the entries satisfy equation (50)
(`s8SecondStatement`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Sec

variable {ι : Type} [DecidableEq ι]

/-! ## The strip at `F` is adapted -/

theorem s8HatAdaptedStatement (hSame : S7SameStatement) (hMoves : S7MovesStatement)
    (hAd : S8AdaptedStatement) (hCut : S8CutStatement) : S8HatAdaptedStatement := by
  intro ι _ T E F p q hodd hE hTE hF hFe hF1
  obtain ⟨-, -, -, hlen, hSodd, -, -, -, -, -, -, -⟩ := (hAd ι T E hodd hE).2 hTE
  have hle := hF.card_le
  have hlt : F.card < (T.erase E).len := by
    refine lt_of_le_of_ne hle fun h ↦ ?_
    rw [← h] at hSodd
    exact Nat.not_even_iff_odd.mpr hSodd hFe
  obtain ⟨hD, hB, -, -, -, hcount, -⟩ := hCut ι T E F p q hodd hE hTE hF hlt
  have hmult : ∀ i, (((T.cutOff E p q).scaleRho ((-1) ^ q)).erase F).multBits 1 i =
      ((T.cutOff E p q).erase F).multBits ((-1) ^ q) i := by
    intro i
    have hiff : ((-1 : ℤˣ) ^ q * (T.cutOff E p q).ρ i ≠ 1) ↔
        ((T.cutOff E p q).ρ i ≠ (-1) ^ q) := not_congr (mul_eq_one_iff_units _ _)
    change decide (Odd (_ + if (-1 : ℤˣ) ^ q * (T.cutOff E p q).ρ i ≠ 1 then 1 else 0)) =
      decide (Odd (_ + if (T.cutOff E p q).ρ i ≠ (-1) ^ q then 1 else 0))
    simp only [hiff]
    rfl
  refine ⟨?_, ⟨hB, ?_⟩, hmult⟩
  · rcases Nat.even_or_odd q with h | h
    · refine .agree hD ⟨rfl, rfl, fun i _ ↦ ?_⟩
      change (-1 : ℤˣ) ^ q * _ = _
      rw [h.neg_one_pow, one_mul]
    · refine ((hSame ι _ _ hD).2.1) _ ((hMoves ι _).2.2.2.1 _ rfl rfl fun i _ ↦ ?_)
      change (-1 : ℤˣ) ^ q * _ = _
      rw [h.neg_one_pow, neg_one_mul]
  · have hcl : ((((T.cutOff E p q).scaleRho ((-1) ^ q)).erase F).ratioClass 1) =
        ((T.cutOff E p q).erase F).ratioClass ((-1) ^ q) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      exact mul_eq_one_iff_units _ _
    rw [hcl]
    have hUlen : (T.cutOff E p q).len = T.len := List.length_rotate ..
    have hWlen := hB.len_erase
    have hWodd : Odd ((T.cutOff E p q).erase F).len := by
      rw [hWlen, hUlen]
      have := hF.card_pos
      rw [Nat.odd_iff] at hodd ⊢
      rw [Nat.even_iff] at hFe
      omega
    rcases Nat.even_or_odd q with h | h
    · rw [h.neg_one_pow, ← Nat.not_odd_iff_even, hcount]
      rw [Nat.odd_iff] at hF1 ⊢
      rw [Nat.even_iff] at h
      omega
    · rw [h.neg_one_pow]
      rw [← Nat.not_odd_iff_even, Strip.odd_card_ratioClass_neg_iff _ _ hWodd,
        Nat.not_even_iff_odd, hcount]
      rw [Nat.odd_iff] at hF1 h ⊢
      omega

/-! ## The entries of the strip at `F` -/

/-- A part `L ≠ F` precedes `F` in the first row if and only if its ranks are less than `p`. -/
theorem sideA (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)} {F L : Finset ι}
    {p q : ℕ} (h𝓛 : S.IsPartition 𝓛) (hF : F ∈ 𝓛) (hB : S.IsBlockAt F p q) (hL : L ∈ 𝓛)
    (hne : L ≠ F) {a : ι} (ha : a ∈ L) : S.posA 𝓛 L < S.posA 𝓛 F ↔ S.rkA a < p := by
  obtain ⟨-, h2, -⟩ := hPos ι S 𝓛 h𝓛
  obtain ⟨b, hb, hbp⟩ := hB.exists_rkA hB.card_pos
  constructor
  · intro h
    have := (h2 L hL F hF).1.mp h a ha b hb
    omega
  · intro h
    by_contra h'
    have h3 : S.posA 𝓛 F < S.posA 𝓛 L :=
      lt_of_le_of_ne (not_lt.mp h') fun h0 ↦ hne ((h2 F hF L hL).2.2.1 h0).symm
    have := (h2 F hF L hL).1.mp h3 b hb a ha
    omega

/-- A part `L ≠ F` precedes `F` in the second row if and only if its ranks are less than `q`. -/
theorem sideB (hPos : S8PosStatement) {S : Strip ι} {𝓛 : Finset (Finset ι)} {F L : Finset ι}
    {p q : ℕ} (h𝓛 : S.IsPartition 𝓛) (hF : F ∈ 𝓛) (hB : S.IsBlockAt F p q) (hL : L ∈ 𝓛)
    (hne : L ≠ F) {a : ι} (ha : a ∈ L) : S.posB 𝓛 L < S.posB 𝓛 F ↔ S.rkB a < q := by
  obtain ⟨-, h2, -⟩ := hPos ι S 𝓛 h𝓛
  obtain ⟨b, hb, hbp⟩ := hB.exists_rkB hB.card_pos
  constructor
  · intro h
    have := (h2 L hL F hF).2.1.mp h a ha b hb
    omega
  · intro h
    by_contra h'
    have h3 : S.posB 𝓛 F < S.posB 𝓛 L :=
      lt_of_le_of_ne (not_lt.mp h') fun h0 ↦ hne ((h2 F hF L hL).2.2.2 h0).symm
    have := (h2 F hF L hL).2.1.mp h3 b hb a ha
    omega

theorem mul_eq_iff_units : ∀ s u τ : ℤˣ, s * u = τ ↔ u = s * τ := by decide

omit [DecidableEq ι] in
/-- If both ratio classes of `Z` have odd size, this remains true after a change of all signs. -/
theorem odd_filter_mul {ρ ρ' : ι → ℤˣ} {Z : Finset ι} (s : ℤˣ) (h : ∀ i ∈ Z, ρ' i = s * ρ i)
    (h1 : Odd (Z.filter fun i ↦ ρ i = 1).card) (h2 : Odd (Z.filter fun i ↦ ρ i = -1).card)
    (τ : ℤˣ) : Odd (Z.filter fun i ↦ ρ' i = τ).card := by
  have : (Z.filter fun i ↦ ρ' i = τ) = Z.filter fun i ↦ ρ i = s * τ := by
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [h i hi]
    exact mul_eq_iff_units s (ρ i) τ
  rw [this]
  rcases Int.units_eq_one_or (s * τ) with h' | h' <;> rw [h'] <;> assumption

theorem s8SecondStatement (hSame : S7SameStatement) (hMoves : S7MovesStatement)
    (hAd : S8AdaptedStatement) (hCut : S8CutStatement) (hCP : S8CutPartStatement)
    (hFirst : S8FirstStatement) (hSign : S8SignStatement) (hJoin : S8JoinStatement)
    (hPos : S8PosStatement) (hSum : BlockSumStatement) : S8SecondStatement := by
  intro ι _ T E F Z 𝓛 p q hodd hE hTE h𝓛 hF𝓛 hZ𝓛 hFe hZe hFZ hF hp hafter
  obtain ⟨hEe, hE2, -, hlen, hSodd, -, hSlab, hE1, hE1', hrk, -, -⟩ := (hAd ι T E hodd hE.1).2 hTE
  obtain ⟨hfa, -, -⟩ := hFirst ι T E 𝓛 hodd hE hTE h𝓛
  obtain ⟨-, hF1, -⟩ := hfa F hF𝓛 hFe
  obtain ⟨-, hZ1, hZ1'⟩ := hfa Z hZ𝓛 hZe
  obtain ⟨hreg, hbig⟩ := h𝓛
  have hpart := hreg.part
  have hF2 : 2 ≤ F.card := by
    have := hF.card_pos
    rw [Nat.even_iff] at hFe
    omega
  have hZ2 : 2 ≤ Z.card := by
    have := (hpart.block Z hZ𝓛).nonempty.card_pos
    rw [Nat.even_iff] at hZe
    omega
  obtain ⟨-, hFA, hFB⟩ := hbig F hF𝓛 hF2
  obtain ⟨hZt, hZA, -⟩ := hbig Z hZ𝓛 hZ2
  have hlt : F.card < (T.erase E).len := by
    refine lt_of_le_of_ne hF.card_le fun h ↦ ?_
    rw [← h] at hSodd
    exact Nat.not_even_iff_odd.mpr hSodd hFe
  obtain ⟨-, hB, -, hρ, hρE, -, htog⟩ := hCut ι T E F p q hodd hE.1 hTE hF hlt
  obtain ⟨hP, hE𝓛, hcard, hEA, hEB, hoth⟩ :=
    hCP ι T E F p q 𝓛 hodd hE.1 hTE hF hpart hreg.odd hF𝓛 hFA hFB
  obtain ⟨-, hAdF, hmult⟩ :=
    s8HatAdaptedStatement hSame hMoves hAd hCut ι T E F p q hodd hE.1 hTE hF hFe hF1
  obtain ⟨-, hS2, -⟩ := hPos ι _ _ hpart
  obtain ⟨-, hW2, -⟩ := hPos ι _ _ hP
  have hZF : Z ≠ F := by
    rintro rfl
    exact lt_irrefl _ hFZ
  have hZE : Z ≠ E := fun h ↦ hE𝓛 (h ▸ hZ𝓛)
  have hEmem : E ∈ insert E (𝓛.erase F) := Finset.mem_insert_self _ _
  have hmem : ∀ {e}, e ∈ 𝓛 → e ≠ F → e ∈ insert E (𝓛.erase F) := fun h h' ↦
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h', h⟩)
  have hmem' : ∀ {e}, e ∈ insert E (𝓛.erase F) → e ≠ E → e ∈ 𝓛 ∧ e ≠ F := fun h h' ↦
    ((Finset.mem_erase.mp ((Finset.mem_insert.mp h).resolve_left h')).symm)
  have hlab : ∀ {L}, L ∈ 𝓛 → ∀ i ∈ L, i ∈ (T.erase E).α := fun hL i hi ↦
    Strip.mem_labels _ |>.mp ((hpart.block _ hL).subset hi)
  have hdis : ∀ {L}, L ∈ 𝓛 → L ≠ F → ∀ i ∈ L, i ∉ F := fun hL hne i hi hiF ↦
    Finset.disjoint_left.mp (hpart.disj _ hL _ hF𝓛 hne) hi hiF
  -- entries before `E` in the first row are the parts after `F`
  have hbef : ∀ e ∈ 𝓛, e ≠ F →
      (((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) e <
        ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) E ↔
      (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 e) := by
    intro e he hne
    have h1 := (hoth e he hne).2.2.1
    have h2 : ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) e ≠
        ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) E := fun h ↦
      hE𝓛 ((hW2 e (hmem he hne) E hEmem).2.2.1 h ▸ he)
    have h3 : (T.erase E).posA 𝓛 e ≠ (T.erase E).posA 𝓛 F := fun h ↦
      hne ((hS2 e he F hF𝓛).2.2.1 h)
    omega
  -- the ratios of `T̂` on a part
  have hrat : ∀ L ∈ 𝓛, L ≠ F → ∀ i ∈ L, ((T.cutOff E p q).scaleRho ((-1) ^ q)).ρ i =
      (if (T.erase E).posB 𝓛 L < (T.erase E).posB 𝓛 F then -(-1) ^ q else (-1) ^ q) * T.ρ i := by
    intro L hL hne i hi
    change (-1 : ℤˣ) ^ q * (T.cutOff E p q).ρ i = _
    rw [hρ i (hlab hL i hi)]
    have := sideB hPos hpart hF𝓛 hF hL hne hi
    by_cases h : (T.erase E).rkB i < q
    · have h' := this.mpr h
      simp only [h, h', ↓reduceIte]
      rw [mul_neg, neg_mul]
    · have h' : ¬ (T.erase E).posB 𝓛 L < (T.erase E).posB 𝓛 F := fun h0 ↦ h (this.mp h0)
      simp only [h, h', ↓reduceIte]
  have hconst : ∀ L ∈ 𝓛, L ≠ F → T.ConstOn L →
      ((T.cutOff E p q).scaleRho ((-1) ^ q)).ConstOn L := by
    rintro L hL hne ⟨τ, hτ⟩
    exact ⟨_, fun i hi ↦ by rw [hrat L hL hne i hi, hτ i hi]⟩
  -- the bits of `T̂` on a part
  have hbit : ∀ L ∈ 𝓛, L ≠ F → ∀ i ∈ L,
      (((T.cutOff E p q).erase F).multBits ((-1) ^ q) i = true ↔
        Odd (((T.erase E).multBits 1 i).toNat +
          if (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 L then 1 else 0)) := by
    intro L hL hne i hi
    rw [htog _ i (hlab hL i hi) (hdis hL hne i hi)]
    have h1 := sideA hPos hpart hF𝓛 hF hL hne hi
    have h3 : (T.erase E).posA 𝓛 L ≠ (T.erase E).posA 𝓛 F := fun h ↦
      hne ((hS2 L hL F hF𝓛).2.2.1 h)
    simp only [pow_eq_neg_one_iff]
    rw [Nat.odd_iff] at hp
    simp only [Nat.odd_iff]
    split_ifs <;> omega
  have hbU : ∀ L ∈ 𝓛, L ≠ F → ¬ (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 L →
      (Strip.tOdd (((T.cutOff E p q).erase F).multBits ((-1) ^ q)) L ↔
        Strip.tOdd ((T.erase E).multBits 1) L) := by
    intro L hL hne h
    refine tOdd_congr fun i hi ↦ ?_
    rw [hbit L hL hne i hi]
    simp only [h, ↓reduceIte]
    cases (T.erase E).multBits 1 i <;> decide
  have hbV : ∀ L ∈ 𝓛, L ≠ F → (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 L →
      (Strip.tOdd (((T.cutOff E p q).erase F).multBits ((-1) ^ q)) L ↔
        (Strip.tOdd ((T.erase E).multBits 1) L ↔ Even L.card)) := by
    intro L hL hne h
    refine tOdd_not fun i hi ↦ ?_
    rw [hbit L hL hne i hi]
    simp only [h, ↓reduceIte]
    cases (T.erase E).multBits 1 i <;> decide
  have hfun : (((T.cutOff E p q).scaleRho ((-1) ^ q)).erase F).multBits 1 =
      ((T.cutOff E p q).erase F).multBits ((-1) ^ q) := funext hmult
  have hZhat : Strip.tOdd (((T.cutOff E p q).erase F).multBits ((-1) ^ q)) Z :=
    (hbV Z hZ𝓛 hZF hFZ).mpr ⟨fun _ ↦ hZe, fun _ ↦ hZt⟩
  have hEhat : Strip.tOdd (((T.cutOff E p q).erase F).multBits ((-1) ^ q)) E := by
    obtain ⟨p', q', hEB'⟩ := hP.block E hEmem
    refine (hSum ι ((T.cutOff E p q).erase F) _ ((-1) ^ q) E p' q'
      (fun _ _ ↦ decide_eq_true_iff) hEB').mpr ?_
    have h1 : (E.filter fun i ↦ ((T.cutOff E p q).erase F).ρ i ≠ (-1) ^ q) =
        E.filter fun i ↦ (T.cutOff E p q).ρ i = -(-1) ^ q := by
      refine Finset.filter_congr fun i _ ↦ ?_
      change (T.cutOff E p q).ρ i ≠ _ ↔ _
      rw [unit_ne_iff]
    rw [h1]
    have h2 := odd_filter_mul (ρ := T.ρ) (ρ' := (T.cutOff E p q).ρ) (-1)
      (fun i hi ↦ by rw [hρE i hi, neg_one_mul]) hE1 hE1' (-(-1) ^ q)
    exact (hEe.mul_right _).add_odd h2
  have hVodd : ∀ e ∈ insert E (𝓛.erase F),
      ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) e <
        ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) E → e ≠ Z →
      (e ∈ 𝓛 ∧ e ≠ F) ∧ T.ConstOn e ∧ Odd e.card := by
    intro e he h hne
    have heE : e ≠ E := by
      rintro rfl
      exact lt_irrefl _ h
    obtain ⟨h1, h2⟩ := hmem' he heE
    exact ⟨⟨h1, h2⟩, hafter e h1 ((hbef e h1 h2).mp h) hne⟩
  refine
    { adapted := hAdF
      part := ⟨hP.block, hP.disj, hP.cover⟩
      oddN := hcard ▸ hreg.odd
      memZ := hmem hZ𝓛 hZF
      memE := hEmem
      posZ := (hoth Z hZ𝓛 hZF).1.mpr hZA
      posE := hEA
      lt := (hbef Z hZ𝓛 hZF).mpr hFZ
      evenZ := hZe
      Z1 := odd_filter_mul _ (hrat Z hZ𝓛 hZF) hZ1 hZ1' 1
      bits := ?_
      good := ?_
      before := ?_
      runs := ?_ }
  · intro e he
    rw [hfun]
    change _ ↔ Odd (1 + ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) e +
      ((T.cutOff E p q).erase F).posB (insert E (𝓛.erase F)) e +
      if ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) e <
        ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) E ∧ e ≠ Z then 1 else 0)
    by_cases heE : e = E
    · subst heE
      refine iff_of_true hEhat ?_
      simp only [lt_irrefl, false_and, ↓reduceIte]
      rw [Nat.odd_iff] at hEA hEB ⊢
      omega
    · obtain ⟨h1, h2⟩ := hmem' he heE
      obtain ⟨o1, o2, -⟩ := hoth e h1 h2
      have hb := hreg.bits e h1
      have hbe := hbef e h1 h2
      by_cases hV : (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 e
      · rw [hbV e h1 h2 hV, hb]
        have hV' := hbe.mpr hV
        by_cases hez : e = Z
        · subst hez
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, hZe, iff_true]
          simp only [Nat.odd_iff] at o1 o2 ⊢
          omega
        · have hne : ¬ Even e.card := Nat.not_even_iff_odd.mpr (hafter e h1 hV hez).2
          simp only [hV', hez, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hne, iff_false]
          simp only [Nat.odd_iff] at o1 o2 ⊢
          omega
      · rw [hbU e h1 h2 hV, hb]
        have hV' : ¬ ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) e <
            ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) E := fun h ↦ hV (hbe.mp h)
        simp only [hV', false_and, ↓reduceIte]
        simp only [Nat.odd_iff] at o1 o2 ⊢
        omega
  · intro e he
    rw [hfun]
    by_cases heE : e = E
    · subst heE
      exact .inr hEhat
    · obtain ⟨h1, h2⟩ := hmem' he heE
      by_cases hez : e = Z
      · subst hez
        exact .inr hZhat
      by_cases hV : (T.erase E).posA 𝓛 F < (T.erase E).posA 𝓛 e
      · obtain ⟨h3, h4⟩ := hafter e h1 hV hez
        exact .inl ⟨hconst e h1 h2 h3, h4⟩
      · by_cases hc : 2 ≤ e.card
        · exact .inr ((hbU e h1 h2 hV).mpr (hbig e h1 hc).1)
        · have := (hpart.block e h1).nonempty.card_pos
          have hc1 : e.card = 1 := by omega
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
          refine .inl ⟨⟨_, fun i hi ↦ congrArg _ (Finset.mem_singleton.mp hi)⟩, ?_⟩
          rw [hc1]
          exact odd_one
  · intro e he h hne
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hVodd e he h hne
    exact ⟨hconst e h1 h2 h3, h4⟩
  · intro 𝒲 h𝒲 hbefore hblock
    obtain ⟨-, -, -, hJ⟩ := hJoin ι _ _ 𝒲 (fun _ ↦ false) hP h𝒲
    obtain ⟨j₀, k₀, himA, himB⟩ := hJ hblock
    have hW : ∀ e ∈ 𝒲, (e ∈ 𝓛 ∧ e ≠ F) ∧ T.ConstOn e ∧ Odd e.card := fun e he ↦
      hVodd e (h𝒲 he) (hbefore e he).1 (hbefore e he).2
    have hW' : ∀ e ∈ 𝒲, e ∈ 𝓛 ∧ e ≠ F ∧ ¬ Even e.card := fun e he ↦
      ⟨(hW e he).1.1, (hW e he).1.2, Nat.not_even_iff_odd.mpr (hW e he).2.2⟩
    have hE𝒲 : E ∉ 𝒲 := fun h ↦ lt_irrefl _ (hbefore E h).1
    have hordA : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, L ≠ F → L' ≠ F →
        ((T.erase E).posA 𝓛 L < (T.erase E).posA 𝓛 F ↔
          (T.erase E).posA 𝓛 L' < (T.erase E).posA 𝓛 F) →
        (((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) L <
          ((T.cutOff E p q).erase F).posA (insert E (𝓛.erase F)) L' ↔
          (T.erase E).posA 𝓛 L < (T.erase E).posA 𝓛 L') := by
      intro L hL L' hL' hne hne' hs
      rw [(hS2 L hL L' hL').1, (hW2 L (hmem hL hne) L' (hmem hL' hne')).1]
      refine forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦ ?_
      refine rkA_order hlen (fun i hi ↦ (hrk i hi).1) hF hB (hlab hL a ha) (hlab hL' b hb)
        (hdis hL hne a ha) (hdis hL' hne' b hb) ?_
      rw [← sideA hPos hpart hF𝓛 hF hL hne ha, ← sideA hPos hpart hF𝓛 hF hL' hne' hb]
      exact hs
    have hordB : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, L ≠ F → L' ≠ F →
        ((T.erase E).posB 𝓛 L < (T.erase E).posB 𝓛 F ↔
          (T.erase E).posB 𝓛 L' < (T.erase E).posB 𝓛 F) →
        (((T.cutOff E p q).erase F).posB (insert E (𝓛.erase F)) L <
          ((T.cutOff E p q).erase F).posB (insert E (𝓛.erase F)) L' ↔
          (T.erase E).posB 𝓛 L < (T.erase E).posB 𝓛 L') := by
      intro L hL L' hL' hne hne' hs
      rw [(hS2 L hL L' hL').2.1, (hW2 L (hmem hL hne) L' (hmem hL' hne')).2.1]
      refine forall₂_congr fun a ha ↦ forall₂_congr fun b hb ↦ ?_
      refine rkB_order hlen (fun i hi ↦ (hrk i hi).2) hF hB (hlab hL a ha) (hlab hL' b hb)
        (hdis hL hne a ha) (hdis hL' hne' b hb) ?_
      rw [← sideB hPos hpart hF𝓛 hF hL hne ha, ← sideB hPos hpart hF𝓛 hF hL' hne' hb]
      exact hs
    have hsideA : ∀ e ∈ 𝒲, ∀ e' ∈ 𝒲, ((T.erase E).posA 𝓛 e < (T.erase E).posA 𝓛 F ↔
        (T.erase E).posA 𝓛 e' < (T.erase E).posA 𝓛 F) := by
      have : ∀ e ∈ 𝒲, ¬ (T.erase E).posA 𝓛 e < (T.erase E).posA 𝓛 F := fun e he ↦
        not_lt.mpr ((hbef e (hW e he).1.1 (hW e he).1.2).mp (hbefore e he).1).le
      exact fun e he e' he' ↦ iff_of_false (this e he) (this e' he')
    have hsideB : ∀ e ∈ 𝒲, ∀ e' ∈ 𝒲, ((T.erase E).posB 𝓛 e < (T.erase E).posB 𝓛 F ↔
        (T.erase E).posB 𝓛 e' < (T.erase E).posB 𝓛 F) := by
      have key : ∀ e ∈ 𝒲, ∀ e' ∈ 𝒲, (T.erase E).posB 𝓛 e < (T.erase E).posB 𝓛 F →
          (T.erase E).posB 𝓛 e' < (T.erase E).posB 𝓛 F := by
        intro e he e' he' h
        have a1 := (hoth e (hW e he).1.1 (hW e he).1.2).2.2.2.1.mpr h
        refine (hoth e' (hW e' he').1.1 (hW e' he').1.2).2.2.2.1.mp ?_
        by_contra h'
        have m1 := himB ▸ Finset.mem_image_of_mem _ he
        have m2 := himB ▸ Finset.mem_image_of_mem _ he'
        rw [Finset.mem_Ico] at m1 m2
        have m3 : ((T.cutOff E p q).erase F).posB (insert E (𝓛.erase F)) E ∈
            𝒲.image (((T.cutOff E p q).erase F).posB (insert E (𝓛.erase F))) := by
          rw [himB, Finset.mem_Ico]
          omega
        obtain ⟨w, hw, hwE⟩ := Finset.mem_image.mp m3
        exact hE𝒲 ((hW2 w (h𝒲 hw) E hEmem).2.2.2 hwE ▸ hw)
      exact fun e he e' he' ↦ ⟨key e he e' he', key e' he' e he⟩
    -- the ratios are given by (51)
    have hval : ∀ e ∈ 𝒲, ∀ i ∈ e, T.ρ i = -(-1) ^
        ((𝓛.filter fun M ↦ Even M.card ∧ (T.erase E).posA 𝓛 M < (T.erase E).posA 𝓛 e).card +
         (𝓛.filter fun M ↦ Even M.card ∧ (T.erase E).posB 𝓛 M < (T.erase E).posB 𝓛 e).card) :=
      fun e he ↦ hSign ι (T.erase E) 𝓛 e hreg (hW e he).1.1 (hW e he).2.2 (hW e he).2.1
    obtain ⟨a₀, ha₀⟩ := hblock.nonempty
    refine ⟨((T.cutOff E p q).scaleRho ((-1) ^ q)).ρ a₀, fun i hi ↦ ?_⟩
    obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨e₀, he₀, hie₀⟩ := Finset.mem_biUnion.mp ha₀
    rw [hrat e (hW e he).1.1 (hW e he).1.2 i hie, hrat e₀ (hW e₀ he₀).1.1 (hW e₀ he₀).1.2 a₀ hie₀,
      hval e he i hie, hval e₀ he₀ a₀ hie₀]
    have cA := even_before_eq hW' himA (fun L hL h ↦ (hS2 L hL F hF𝓛).2.2.1 h)
      (fun M hM hne e he h ↦ (hW2 M (hmem hM hne) e (h𝒲 he)).2.2.1 h) hsideA hordA he he₀
    have cB := even_before_eq hW' himB (fun L hL h ↦ (hS2 L hL F hF𝓛).2.2.2 h)
      (fun M hM hne e he h ↦ (hW2 M (hmem hM hne) e (h𝒲 he)).2.2.2 h) hsideB hordB he he₀
    rw [cA, cB]
    simp only [hsideB e he e₀ he₀]

end S8Sec
end SignedPermutationSnarks
end GraphPuzzles
