module

public import GraphPuzzles.PfaffianPermutation.KotzigBasic

@[expose] public section

/-!
# Kotzig's theorem: a minimal cut is a single vertex

Step (b) of the proof: an inclusion-minimal set whose boundary is one matching edge and one other
edge contains no edge outside the matching, and therefore is one vertex.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Kotzig

variable {V : Type}

/-- A minimal cut contains no edge outside the matching. -/
theorem no_inner_edge {G : SimpleGraph V} {μ : V → V} (hinv : ∀ v, μ (μ v) = v)
    (hadj : ∀ v, μ v ≠ v → G.Adj v (μ v)) (hno : ¬ HasBridge G μ)
    (hcut : ∀ x y, G.Adj x y → μ x ≠ y → ∃ A c, IsCut G μ A x y c)
    {A : Set V} {p q c : V} (hA : IsCut G μ A p q c)
    (hmin : ∀ B, B ⊂ A → ∀ x y z, ¬ IsCut G μ B x y z)
    {x y : V} (hxy : G.Adj x y) (hm : μ x ≠ y) (hx : x ∈ A) : y ∉ A := by
  intro hy
  obtain ⟨A', z, -, -, hxA', hyA', hz, hzA', hmA', hA'⟩ := hcut x y hxy hm
  obtain ⟨hpq, hpm, hp, hq, hc, hcA, hmA, hA⟩ := hA
  have hcc := hinv c
  have hzz := hinv z
  have hpp := hinv p
  have hyx : μ y ≠ x := fun h => hm (by rw [← h, hinv])
  have hs1 : A ∩ A' ⊂ A := ⟨Set.inter_subset_left, fun h => hyA' (h hy).2⟩
  have hs2 : A \ A' ⊂ A := ⟨Set.sdiff_subset, fun h => (h hx).2 hxA'⟩
  have a1 := no_other_bridge hinv hadj hno hcut hxy hm (X := A ∩ A') ⟨hx, hxA'⟩ (fun h => hyA' h.2)
  have a2 := no_other_bridge hinv hadj hno hcut hxy.symm hyx (X := A \ A') ⟨hy, hyA'⟩
    (fun h => h.2 hxA')
  have m1 := hmin _ hs1 x y
  have m2 := hmin _ hs2 y x
  -- how the edges of the two cuts lie in the other set
  have e1 := hA z (μ z) (hadj z hz)
  have e2 := hA (μ z) z (hadj z hz).symm
  have e3 := hA' c (μ c) (hadj c hc)
  have e4 := hA' (μ c) c (hadj c hc).symm
  have e5 := hA' p q hpq
  have e6 := hA' q p hpq.symm
  have E : ∀ u v, G.Adj u v → (u ∈ A → v ∉ A → (u = p ∧ v = q) ∨ (u = c ∧ v = μ c)) ∧
      (v ∈ A → u ∉ A → (v = p ∧ u = q) ∨ (v = c ∧ u = μ c)) ∧
      (u ∈ A' → v ∉ A' → (u = x ∧ v = y) ∨ (u = z ∧ v = μ z)) ∧
      (v ∈ A' → u ∉ A' → (v = x ∧ u = y) ∨ (v = z ∧ u = μ z)) := fun u v h =>
    ⟨hA u v h, hA v u h.symm, hA' u v h, hA' v u h.symm⟩
  simp only [IsCut, Set.mem_inter_iff, Set.mem_sdiff] at a1 a2 m1 m2
  by_cases hzA : z ∈ A
  · by_cases hmz : μ z ∈ A
    · by_cases hpA : p ∈ A'
      · by_cases hcA' : c ∈ A'
        · refine m2 (μ z) ⟨hxy.symm, hyx, ⟨hy, hyA'⟩, by grind, by grind, by grind, by grind,
            fun u v h => ?_⟩
          have := E u v h
          grind
        · -- the set `A' \ A` has the boundary `{q, p}`
          have hqA' : q ∈ A' := by grind
          refine no_other_bridge hinv hadj hno hcut hpq.symm (fun h => hpm (by rw [← h, hinv]))
            (X := A' \ A) ⟨hqA', hq⟩ (fun h => h.2 hp) fun u v h => ?_
          have := E u v h
          simp only [Set.mem_sdiff]
          grind
      · by_cases hcA' : c ∈ A'
        · -- the set `A' \ A` has the boundary `{μ c, c}`
          have hcm : μ c ∈ A' := by grind
          refine hno ⟨μ c, A' \ A, by grind, ⟨hcm, hmA⟩, by simp only [Set.mem_sdiff]; grind,
            fun u v h => ?_⟩
          have := E u v h
          simp only [Set.mem_sdiff]
          grind
        · refine m1 z ⟨hxy, hm, ⟨hx, hxA'⟩, by grind, hz, by grind, by grind, fun u v h => ?_⟩
          have := E u v h
          grind
    · have hzc : z = c := by grind
      subst hzc
      by_cases hpA : p ∈ A'
      · refine a2 fun u v h => ?_
        have := E u v h
        grind
      · refine m1 z ⟨hxy, hm, ⟨hx, hxA'⟩, by grind, hz, by grind, by grind, fun u v h => ?_⟩
        have := E u v h
        grind
  · by_cases hmz : μ z ∈ A
    · have hzc : μ z = c := by grind
      by_cases hpA : p ∈ A'
      · refine m2 c ⟨hxy.symm, hyx, ⟨hy, hyA'⟩, by grind, hc, by grind, by grind, fun u v h => ?_⟩
        have := E u v h
        grind
      · refine a1 fun u v h => ?_
        have := E u v h
        grind
    · by_cases hpA : p ∈ A'
      · by_cases hcA' : c ∈ A'
        · refine a2 fun u v h => ?_
          have := E u v h
          grind
        · refine m2 c ⟨hxy.symm, hyx, ⟨hy, hyA'⟩, by grind, hc, by grind, by grind,
            fun u v h => ?_⟩
          have := E u v h
          grind
      · by_cases hcA' : c ∈ A'
        · refine m1 c ⟨hxy, hm, ⟨hx, hxA'⟩, by grind, hc, by grind, by grind, fun u v h => ?_⟩
          have := E u v h
          grind
        · refine a1 fun u v h => ?_
          have := E u v h
          grind

/-- A minimal cut is one vertex. -/
theorem minimal_eq {G : SimpleGraph V} {μ : V → V} (hinv : ∀ v, μ (μ v) = v)
    (hadj : ∀ v, μ v ≠ v → G.Adj v (μ v)) (hmove : ∀ v w, G.Adj v w → μ v ≠ v)
    (hno : ¬ HasBridge G μ)
    (hcut : ∀ x y, G.Adj x y → μ x ≠ y → ∃ A c, IsCut G μ A x y c)
    {A : Set V} {p q c : V} (hA : IsCut G μ A p q c)
    (hmin : ∀ B, B ⊂ A → ∀ x y z, ¬ IsCut G μ B x y z) {v : V} (hv : v ∈ A) : v = c := by
  have hin : ∀ x y, G.Adj x y → μ x ≠ y → x ∈ A → y ∉ A := fun x y h hm hx =>
    no_inner_edge hinv hadj hno hcut hA hmin h hm hx
  obtain ⟨hpq, hpm, hp, hq, hc, hcA, hmA, hA⟩ := hA
  by_contra hvc
  have hcc := hinv c
  have hvv := hinv v
  by_cases hiso : μ v = v
  · have hnv : ∀ w, ¬ G.Adj v w := fun w h => hmove v w h hiso
    have hpv : p ≠ v := fun h => hnv q (h ▸ hpq)
    refine hmin (A \ {v}) ⟨Set.sdiff_subset, fun h => (h hv).2 rfl⟩ p q c
      ⟨hpq, hpm, ⟨hp, hpv⟩, fun h => hq h.1, hc, ⟨hcA, fun h => hvc h.symm⟩, fun h => hmA h.1,
        fun x y h hx hy => hA x y h hx.1 fun hyA => hy ⟨hyA, fun hyv => ?_⟩⟩
    exact hnv x (by rw [← show y = v from hyv]; exact h.symm)
  · have hmv : μ v ∈ A := by
      by_contra h
      have := hA v (μ v) (hadj v hiso) hv h
      grind
    -- one of `v`, `μ v` has no neighbour but its mate
    have key : ∀ u, u ∈ A → μ u ≠ u → u ≠ c → u ≠ p → False := by
      intro u hu hmu huc hup
      refine hno ⟨u, {u}, hmu, rfl, hmu, fun x y h hx hy => ⟨hx, ?_⟩⟩
      obtain rfl : x = u := hx
      by_contra hne
      have := hA x y h hu (hin x y h (fun e => hne e.symm) hu)
      grind
    by_cases hvp : v = p
    · exact key (μ v) hmv (by grind) (by grind) (by grind)
    · exact key v hv hiso hvc hvp

end Kotzig
end PfaffianPermutation
end GraphPuzzles
