module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteCheck
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.PackModels
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Layers

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteCheck

theorem impossible_sound (k r w : ℕ) (h : impossible k r w = true) : Rejected k r := by
  intro n F hF hk hr
  have hm := models_record F k hF.1 hk
  rw [hr] at hm
  simp only [impossible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb,hc,hab,hbc,hac⟩,h⟩ := h
  split at h
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    exact hm.triangle hF.1 hk ha hb hc hab hbc hac h.2 h.1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨pa,pb,pc⟩,e₁⟩,e₂⟩,e₃⟩ := h
    have hz := pa.trans ha
    have h₁ := (hm.between hF.1 hk hz ha hb pa.ne hab pb.ne).mp e₁
    have h₂ := (hm.between hF.1 hk hz hb hc pb.ne hbc pc.ne).mp e₂
    have h₃ := (hm.between hF.1 hk hz ha hc pa.ne hac pc.ne).mpr (h₁.trans h₂)
    simp [h₃] at e₃

variable {k : ℕ} {S T L B : List ℕ} {good bad grouped : Index}

def Rows (k : ℕ) (good bad grouped : Index) (S : List ℕ) : Prop :=
  ∀ p ∈ S, ∃ w, checkRow k good bad p (grouped.find (suff k p)) w = true

theorem Rows.join (a : Rows k good bad grouped S) (b : Rows k good bad grouped T) :
    Rows k good bad grouped (S ++ T) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact a p hp
  · exact b p hp

theorem Rows.of_check {ws : List ℕ} (h : checkRows k good bad grouped S ws = true) :
    Rows k good bad grouped S := fun _ hp => rows_sound h hp

theorem step (h : Good k S) (hk : 0 < k)
    (size : k % 2 = 0 ∨ (S.all fun r => !fullB k r) = true)
    (rej : ∀ t ∈ B, Rejected (k+1) t)
    (hl : (good.values == L) = true)
    (hb : (bad.values == B) = true)
    (hc : covers k S grouped = true)
    (rows : Rows k good bad grouped S) : Good (k+1) L := by
  have hr : ∀ t ∈ bad.values, Rejected (k+1) t := by rw [beq_iff_eq.mp hb]; exact rej
  rw [← beq_iff_eq.mp hl]
  refine h.next hk ?_ (pass (impossible_sound _) hr hc rows)
  rcases size with h | h
  · exact .inl h
  · right
    intro r hr
    simpa using List.all_eq_true.mp h r hr

theorem trimStep {pre post keep : Index}
    (h : checkPrune k S T pre post keep = true) (g : Good k S) :
    Good k T := g.pruned.enlarge (prune_sound h)

end GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteCheck
