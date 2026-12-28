module

public import GraphPuzzles.FrankNonStrong.PreStar
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Colourings with terminals

`colourRestrict`: the text before Lemma 2.10. `parity`: Lemma 2.10.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S : Finset V} {c : E → Fin 3}

/-- Two edges of one colour at a vertex of `S` are equal. -/
theorem colour_inj (hc : IsShoreColouring G S c) {v : V} (hv : v ∈ S) {e f : E}
    (he : AtVertex G e v) (hf : AtVertex G f v) (h : c e = c f) : e = f := by
  by_contra hne
  exact hc.1 v hv e f hne he hf h

/-- Every colour occurs at every vertex of `S`. -/
theorem colour_surj (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) {v : V} (hv : v ∈ S) (a : Fin 3) :
    ∃ e, AtVertex G e v ∧ c e = a := by
  have h1 : ((star G v).image c).card = 3 := by
    rw [Finset.card_image_of_injOn, star_card h3 hl]
    intro e he f hf h
    exact colour_inj hc hv (mem_star.1 (Finset.mem_coe.1 he)) (mem_star.1 (Finset.mem_coe.1 hf)) h
  have h2 : (star G v).image c = Finset.univ :=
    Finset.eq_univ_of_card _ (h1.trans (Fintype.card_fin 3).symm)
  obtain ⟨e, he, h⟩ := Finset.mem_image.1 (h2 ▸ Finset.mem_univ a)
  exact ⟨e, mem_star.1 he, h⟩

/-- An injective colouring of some of the edges at `v` extends to all of them. -/
theorem extend_star (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (v : V)
    (s : Finset E) (c : E → Fin 3)
    (hinj : ∀ e ∈ s, ∀ f ∈ s, AtVertex G e v → AtVertex G f v → c e = c f → e = f) :
    ∃ g : E → Fin 3, (∀ e f, AtVertex G e v → AtVertex G f v → g e = g f → e = f) ∧
      ∀ e ∈ s, AtVertex G e v → g e = c e := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := {e // e ∈ star G v})
    (β := Fin 3) (t := Finset.univ)
    (by rw [Fintype.card_coe, star_card h3 hl, Finset.card_univ, Fintype.card_fin])
    (s := Finset.univ.filter fun e ↦ e.1 ∈ s) (f := fun e ↦ c e.1) (Finset.subset_univ _)
    (by
      intro e he f hf h
      have he' : e.1 ∈ s := by simpa using he
      have hf' : f.1 ∈ s := by simpa using hf
      exact Subtype.ext (hinj e.1 he' f.1 hf' (mem_star.1 e.2) (mem_star.1 f.2) h))
  refine ⟨fun e ↦ if h : e ∈ star G v then (g ⟨e, h⟩).1 else 0, fun e f he hf h ↦ ?_,
    fun e hs he ↦ ?_⟩
  · have he' := mem_star.2 he
    have hf' := mem_star.2 hf
    simp only [he', hf', ↓reduceDIte] at h
    exact congrArg Subtype.val (g.injective (Subtype.ext h))
  · have he' := mem_star.2 he
    simp only [he', ↓reduceDIte]
    exact hg ⟨e, he'⟩ (by simpa using hs)

theorem restrict_isEdgeColouring (hc : IsShoreColouring G S c) :
    IsEdgeColouring (Conn.sub G S) fun e ↦ c e.1 := by
  intro e f hne i j hij
  have h : G.endAt e.1 i = G.endAt f.1 j := congrArg Subtype.val hij
  have hv : G.endAt e.1 i ∈ S := ((Conn.sub G S).endAt e i).2
  exact hc.1 _ hv e.1 f.1 (fun h' ↦ hne (Subtype.ext h')) ⟨i, rfl⟩ ⟨j, h.symm⟩

theorem exists_extension (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (c' : {e : E // Inside G S e} → Fin 3) (hc' : IsEdgeColouring (Conn.sub G S) c') :
    ∃ c, IsShoreColouring G S c ∧ ∀ e, c e.1 = c' e := by
  let d : E → Fin 3 := fun e ↦ if h : Inside G S e then c' ⟨e, h⟩ else 0
  have hd : ∀ e (h : Inside G S e), d e = c' ⟨e, h⟩ := fun e h ↦ by simp [d, h]
  have hex := fun v ↦ extend_star h3 hl v (Finset.univ.filter (Inside G S)) d (by
    intro e he f hf hev hfv h
    have he := (Finset.mem_filter.1 he).2
    have hf := (Finset.mem_filter.1 hf).2
    rw [hd e he, hd f hf] at h
    by_contra hne
    obtain ⟨i, hi⟩ := hev
    obtain ⟨j, hj⟩ := hfv
    exact hc' ⟨e, he⟩ ⟨f, hf⟩ (fun h' ↦ hne (congrArg Subtype.val h')) i j
      (Subtype.ext (hi.trans hj.symm)) h)
  choose g hg1 hg2 using hex
  let c : E → Fin 3 := fun e ↦ if Meets G S e then g (innerEnd G S e) e else 0
  have hcv : ∀ v ∈ S, ∀ e, AtVertex G e v → c e = g v e := by
    intro v hv e he
    have hm : Meets G S e := meets_iff.2 ⟨v, hv, he⟩
    simp only [c, hm, ↓reduceIte]
    by_cases hi : Inside G S e
    · have hi' : e ∈ Finset.univ.filter (Inside G S) := by simp [hi]
      rw [hg2 _ e hi' (atVertex_innerEnd hm).1, hg2 v e hi' he]
    · have hp : e ∈ ports G S := by
        rw [ShoreFlow.mem_ports]
        unfold Inside at hi
        unfold Meets at hm
        unfold Crosses
        tauto
      rw [← eq_innerEnd hp hv he]
  refine ⟨c, ⟨fun v hv e f hne he hf h ↦ hne ?_, fun e he ↦ by simp [c, he]⟩, fun e ↦ ?_⟩
  · rw [hcv v hv e he, hcv v hv f hf] at h
    exact hg1 v e f he hf h
  · rw [hcv _ e.2.1 e.1 ⟨0, rfl⟩, hg2 _ e.1 (by simp [e.2]) ⟨0, rfl⟩, hd e.1 e.2]

theorem colourRestrict : ColourRestrictStatement.{u, v} := by
  intro V E _ _ _ _ G S h3 hs
  refine ⟨exists_extension h3 hs.loopless, fun c hc ↦ restrict_isEdgeColouring hc, ?_, ?_⟩
  · rintro ⟨c', hc'⟩
    obtain ⟨c, hc, -⟩ := exists_extension h3 hs.loopless c' hc'
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, restrict_isEdgeColouring hc⟩

/-- A colour class covers every vertex of `S` once. -/
theorem class_degree (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) {v : V} (hv : v ∈ S) (a : Fin 3) :
    G.degreeIn (Finset.univ.filter fun e ↦ c e = a) v = 1 := by
  rw [degreeIn_eq_card hl, Finset.card_eq_one]
  obtain ⟨e, he, hea⟩ := colour_surj h3 hl hc hv a
  refine ⟨e, Finset.ext fun f ↦ ?_⟩
  rw [Finset.mem_inter, mem_star, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨-, h⟩, hf⟩
    exact colour_inj hc hv hf he (h.trans hea.symm)
  · rintro rfl
    exact ⟨⟨Finset.mem_univ _, hea⟩, he⟩

theorem ports_eq_dangling (S : Finset V) : ports G S = G.dangling S := by
  ext e
  simp only [ports, dangling, Finset.mem_filter, Finset.mem_univ, true_and, Crosses]
  tauto

theorem parity : ParityStatement.{u, v} := by
  intro V E _ _ _ _ G S c h3 hs hc a
  rw [G.card_mod_two_of_degreeIn_one fun v hv ↦ class_degree h3 hs.loopless hc hv a,
    ports_eq_dangling]
  congr 2
  ext e
  simp [and_comm]

end Pre
end FrankNonStrong
end GraphPuzzles
