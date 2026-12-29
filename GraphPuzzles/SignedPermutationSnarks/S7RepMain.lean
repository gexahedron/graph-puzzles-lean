module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S7Statements

@[expose] public section

/-!
# Signed permutation snarks: replacements read from any cut form

`S7ReplStatement` and `S7HypStatement`. The point is that restriction to any set of labels, and
the change of the ratio of one label by a fixed sign, commute with the moves that generate
`Strip.SameDisplay`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Rep

variable {ι : Type} [DecidableEq ι]

theorem sameDisplay_trans {T U V : Strip ι} (h : T.SameDisplay U) (h' : U.SameDisplay V) :
    T.SameDisplay V := by
  induction h' with
  | refl => exact h
  | rotA _ ih => exact ih.rotA
  | rotB _ ih => exact ih.rotB
  | revA _ ih => exact ih.revA
  | revB _ ih => exact ih.revB
  | negRho _ ih => exact ih.negRho
  | agree _ ha ih => exact ih.agree ha

theorem sameDisplay_shiftPN (T : Strip ι) (a b : ℕ) : T.SameDisplay (T.shiftPN a b) := by
  have hA : ∀ n, T.SameDisplay ((fun U : Strip ι ↦ U.rotA 1)^[n] T) := by
    intro n
    induction n with
    | zero => exact .refl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.rotA
  unfold Strip.shiftPN
  induction b with
  | zero => exact hA a
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.rotB

omit [DecidableEq ι] in
/-- The rows after moving the first label to the end, filtered. -/
theorem filter_rotate_one (l : List ι) (P : ι → Bool) :
    ((l.rotate 1).filter P = l.filter P ∧ ∀ i, l.head? = some i → P i = false) ∨
    ((l.rotate 1).filter P = (l.filter P).rotate 1 ∧ (l.filter P).head? = l.head?) := by
  cases l with
  | nil => simp
  | cons a l =>
    by_cases h : P a = true
    · right; simp [h]
    · left; simp [h]

/-- Restriction to a set of labels, compatible with cut forms. -/
theorem sameDisplay_restrict {T U : Strip ι} (h : T.SameDisplay U) (K : Finset ι) :
    (T.restrict K).SameDisplay (U.restrict K) := by
  induction h with
  | refl => exact .refl
  | @rotA U _ ih =>
    rcases filter_rotate_one U.α (fun i ↦ decide (i ∈ K)) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ih.agree ⟨h1, rfl, fun i _ ↦ by simp⟩
    · exact ih.rotA.agree ⟨h1, rfl, fun i _ ↦ by simp⟩
  | @rotB U _ ih =>
    rcases filter_rotate_one U.β (fun i ↦ decide (i ∈ K)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ih.agree ⟨rfl, h1, fun i hi ↦ ?_⟩
      have hK : i ∈ K := ((Strip.mem_restrict_α _).mp hi).2
      have : U.β.head? ≠ some i := fun hh ↦ by simpa [hK] using h2 i hh
      simp [Strip.rotB_ρ, this]
    · refine ih.rotB.agree ⟨rfl, h1, fun i _ ↦ ?_⟩
      simp only [Strip.restrict_ρ, Strip.rotB_ρ]
      rw [show (U.restrict K).β.head? = U.β.head? from h2]
  | revA _ ih => exact ih.revA.agree ⟨List.filter_reverse, rfl, fun _ _ ↦ rfl⟩
  | revB _ ih => exact ih.revB.agree ⟨rfl, List.filter_reverse, fun _ _ ↦ rfl⟩
  | negRho _ ih => exact ih.negRho.agree ⟨rfl, rfl, fun _ _ ↦ rfl⟩
  | agree _ ha ih =>
    obtain ⟨h1, h2, h3⟩ := ha
    refine ih.agree ⟨?_, ?_, fun i hi ↦ h3 i ((Strip.mem_restrict_α _).mp hi).1⟩
    · simp only [Strip.restrict_α, h1]
    · simp only [Strip.restrict_β, h2]

/-- Multiply the ratio of the label `r` by `δ`. -/
def scaleAt (T : Strip ι) (r : ι) (δ : ℤˣ) : Strip ι := T.setRatio r (δ * T.ρ r)

theorem scaleAt_ρ (T : Strip ι) (r : ι) (δ : ℤˣ) (i : ι) :
    (scaleAt T r δ).ρ i = if i = r then δ * T.ρ i else T.ρ i := by
  by_cases h : i = r
  · subst h; simp [scaleAt]
  · simp [scaleAt, h, Strip.setRatio_ρ_of_ne]

/-- A change of the ratio of one label by a fixed sign, compatible with cut forms. -/
theorem sameDisplay_scaleAt {T U : Strip ι} (h : T.SameDisplay U) (r : ι) (δ : ℤˣ) :
    (scaleAt T r δ).SameDisplay (scaleAt U r δ) := by
  induction h with
  | refl => exact .refl
  | rotA _ ih =>
    refine ih.rotA.agree ⟨rfl, rfl, fun i _ ↦ ?_⟩
    simp only [scaleAt_ρ, Strip.rotA_one_ρ]
  | @rotB U _ ih =>
    refine ih.rotB.agree ⟨rfl, rfl, fun i _ ↦ ?_⟩
    simp only [scaleAt_ρ, Strip.rotB_ρ]
    rw [show (scaleAt U r δ).β = U.β from rfl]
    split_ifs <;> simp
  | revA _ ih => exact ih.revA.agree ⟨rfl, rfl, fun i _ ↦ by simp [scaleAt_ρ]⟩
  | revB _ ih => exact ih.revB.agree ⟨rfl, rfl, fun i _ ↦ by simp [scaleAt_ρ]⟩
  | negRho _ ih =>
    refine ih.negRho.agree ⟨rfl, rfl, fun i _ ↦ ?_⟩
    simp only [scaleAt_ρ, Strip.negRho_ρ]
    split_ifs <;> simp
  | agree _ ha ih =>
    obtain ⟨h1, h2, h3⟩ := ha
    refine ih.agree ⟨h1, h2, fun i hi ↦ ?_⟩
    simp only [scaleAt_ρ, h3 i hi]

theorem sameDisplay_labels {T U : Strip ι} (h : T.SameDisplay U) : U.labels = T.labels := by
  induction h with
  | refl => rfl
  | rotA _ ih => simpa using ih
  | rotB _ ih => simpa using ih
  | revA _ ih => simpa using ih
  | revB _ ih => simpa using ih
  | negRho _ ih => simpa using ih
  | agree _ ha ih => rw [← ih]; exact congrArg List.toFinset ha.1

/-- Deletion of a set of labels, compatible with cut forms. -/
theorem sameDisplay_erase {T U : Strip ι} (h : T.SameDisplay U) (I : Finset ι) :
    (T.erase I).SameDisplay (U.erase I) := by
  unfold Strip.erase
  rw [sameDisplay_labels h]
  exact sameDisplay_restrict h _

/-- Contraction to the label `r`, compatible with cut forms: the ratio of the new label changes
by the same sign as the ratio of `r`. -/
theorem sameDisplay_contract {T U : Strip ι} (h : T.SameDisplay U) (I : Finset ι) (r : ι)
    {s : ℤˣ} (hs : U.ρ r = s * T.ρ r) (τ : ℤˣ) :
    (T.contract I r (s * τ)).SameDisplay (U.contract I r τ) := by
  have h1 := sameDisplay_scaleAt
    (sameDisplay_restrict h (insert r (T.labels \ I))) r (τ * U.ρ r)
  have e1 : scaleAt (T.restrict (insert r (T.labels \ I))) r (τ * U.ρ r) =
      T.contract I r (s * τ) := by
    unfold scaleAt Strip.contract
    congr 1
    rw [Strip.restrict_ρ, hs, mul_assoc, mul_assoc, unit_mul_self, mul_one, mul_comm]
  have e2 : scaleAt (U.restrict (insert r (T.labels \ I))) r (τ * U.ρ r) =
      U.contract I r τ := by
    unfold scaleAt Strip.contract
    rw [sameDisplay_labels h]
    congr 1
    rw [Strip.restrict_ρ, mul_assoc, unit_mul_self, mul_one]
  rwa [e1, e2] at h1

/-- The ratio classes on `I` of two cut forms whose ratios on `I` differ by the sign `s`. -/
theorem ratioClass_of_sign {T U : Strip ι} {I : Finset ι} (hT : I ⊆ T.labels)
    (hU : I ⊆ U.labels) {s : ℤˣ} (hs : ∀ i ∈ I, U.ρ i = s * T.ρ i) (τ : ℤˣ) :
    (T.restrict I).ratioClass (s * τ) = (U.restrict I).ratioClass τ := by
  ext i
  simp only [Strip.mem_ratioClass, Strip.mem_restrict_α, Strip.restrict_ρ]
  constructor
  · rintro ⟨⟨_, hi⟩, h⟩
    refine ⟨⟨(Strip.mem_labels _).mp (hU hi), hi⟩, ?_⟩
    rw [hs i hi, h, ← mul_assoc, unit_mul_self, one_mul]
  · rintro ⟨⟨_, hi⟩, h⟩
    refine ⟨⟨(Strip.mem_labels _).mp (hT hi), hi⟩, ?_⟩
    rw [← h, hs i hi, ← mul_assoc, unit_mul_self, one_mul]

/-- **Standard replacements may be read from any cut form.** -/
theorem s7ReplStatement (hSame : S7SameStatement) (hBlock : S7BlockStatement)
    (hRatio : S7RatioStatement) : S7ReplStatement := by
  intro ι _ T U U' I hTU hI h2 hn hR
  suffices h : ∃ V, T.IsReplacement V ∧ V.SameDisplay U' by
    refine ⟨h, fun h3 ↦ ?_⟩
    obtain ⟨V, hV, hVU⟩ := h
    rw [(hSame ι V U' hVU).2.2.2.2.2.1]
    exact h3 V hV
  have hCI : T.IsCommonInterval I := (hBlock ι T I).1 U hTU hI (by omega)
  obtain ⟨-, a, b, -, -, hF⟩ := (hBlock ι T I).2.2 hCI
  obtain ⟨W, hF⟩ : ∃ W, T.FrontForm I W := ⟨_, hF⟩
  have hTW : T.SameDisplay W := by
    obtain ⟨a, b, rfl, -⟩ := hF
    exact sameDisplay_shiftPN T a b
  have hWI : W.IsBlock I := by
    obtain ⟨_, _, -, h⟩ := hF
    exact h.isBlock
  have hWU : W.SameDisplay U := sameDisplay_trans (hSame ι T W hTW).1 hTU
  have hlen : W.len = T.len := (hSame ι T W hTW).2.2.1
  obtain ⟨⟨s, hs⟩, -, -, hP, hC⟩ := hRatio ι W U I hWU hWI hI (by omega)
  have hcl := ratioClass_of_sign hWI.subset hI.subset hs
  rcases hR with ⟨⟨hodd, hpc⟩, r, hr, τ, hτ, rfl⟩ | ⟨⟨heven, h1, hpc⟩, rfl⟩
  · refine ⟨W.contract I r (s * τ), ⟨I, W, ⟨hCI, h2, hn⟩, hF, ?_, .inl ⟨hodd, r, hr, s * τ, ?_,
      rfl⟩⟩, sameDisplay_contract hWU I r (hs r hr) τ⟩
    · rwa [← hP, ← hC]
    · rwa [hcl]
  · refine ⟨W.erase I, ⟨I, W, ⟨hCI, h2, hn⟩, hF, ?_, .inr ⟨heven, ?_, rfl⟩⟩,
      sameDisplay_erase hWU I⟩
    · rwa [← hP, ← hC]
    · have hs1 : (W.restrict I).ratioClass 1 = (U.restrict I).ratioClass s := by
        rw [← hcl s, unit_mul_self]
      rw [hs1]
      rcases unit_cases s with rfl | rfl
      · exact h1
      · refine (Strip.even_card_ratioClass_neg_iff _ 1 ?_).mpr h1
        rwa [Strip.len_restrict_of_subset _ hI.subset]

/-- **The standing hypotheses do not depend on the cut form.** -/
theorem s7HypStatement (hSame : S7SameStatement) (hBlock : S7BlockStatement)
    (hRatio : S7RatioStatement) (hOdd : S7DoublyOddStatement) : S7HypStatement := by
  have hD : ∀ (ι : Type) [DecidableEq ι] (T U : Strip ι), T.SameDisplay U →
      ∀ J, T.DoublyOdd J → U.DoublyOdd J := by
    intro ι _ T U hTU J hJ
    obtain ⟨-, -, hlen, -, -, -, hci, -⟩ := hSame ι T U hTU
    obtain ⟨hc, h2, hn⟩ := hJ.1
    have hc' : U.IsCommonInterval J := (hci J).mpr hc
    obtain ⟨-, a, b, -, -, hF⟩ := (hBlock ι U J).2.2 hc'
    refine ⟨⟨hc', h2, by omega⟩, _, hF, ?_⟩
    obtain ⟨c, d, he, hb⟩ := hF
    refine (hOdd ι T _ J (sameDisplay_trans hTU ?_) hb.isBlock h2 hn).mp hJ
    rw [he]
    exact sameDisplay_shiftPN U c d
  intro ι _ T U hTU
  obtain ⟨hsymm, -, hlen, -, -, hbr, -, -⟩ := hSame ι T U hTU
  refine ⟨fun h ↦ ⟨by rw [hlen]; exact h.odd, by rw [hlen]; exact h.five,
    by rw [hbr]; exact h.breaks⟩, fun h V h1 h2 h3 h4 ↦ h V h1 h2 (by omega) h4, ?_,
    fun h ⟨J, hJ⟩ ↦ h ⟨J, hD ι U T hsymm J hJ⟩, hD ι T U hTU⟩
  rintro h3 X ⟨I, F, ⟨-, h2, hn⟩, ⟨a, b, he, hb⟩, hpc, hX⟩
  have hTF : T.SameDisplay F := by
    rw [he]
    exact sameDisplay_trans hTU (sameDisplay_shiftPN U a b)
  refine (s7ReplStatement hSame hBlock hRatio ι T F X I hTF hb.isBlock h2 (by omega) ?_).2 h3
  rcases hX with ⟨hodd, r, hr, τ, hτ, rfl⟩ | ⟨heven, h1, rfl⟩
  · exact .inl ⟨⟨hodd, hpc⟩, r, hr, τ, hτ, rfl⟩
  · exact .inr ⟨⟨heven, h1, hpc⟩, rfl⟩

end S7Rep
end SignedPermutationSnarks
end GraphPuzzles
