module

public import GraphPuzzles.CompatibleDecompositions.Basic

@[expose] public section

/-!
# Triangle components of the conflict graph (Lemma 2.1 of the paper)

Three positions form a triangle component of `Γ` if and only if they are the edges of a
`3`-cycle of `G` whose three transitions all belong to `T`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

namespace TransitionSystem

theorem exists_vertex_of_adj {a b : E} (h : T.conflict.Adj a b) :
    ∃ w, ({a, b} : Finset E) ∈ T.trans w := by
  obtain ⟨hne, w, t, ht, ha, hb⟩ := h
  exact ⟨w, (T.eq_pair_of_mem ht ha hb hne) ▸ ht⟩

/-- A prescribed `3`-cycle: three distinct vertices `v k` and three distinct edges `e k`; the
edge `e k` is not incident with `v k` but with the two other vertices, and at `v k` the other
two edges of the cycle form a transition of `T`. -/
structure PrescribedTriangle (S : Finset E) where
  v : Fin 3 → V
  e : Fin 3 → E
  v_inj : Function.Injective v
  e_inj : Function.Injective e
  image_eq : Finset.univ.image e = S
  not_incident : ∀ k, ¬ Incident G (v k) (e k)
  incident : ∀ k l, k ≠ l → Incident G (v l) (e k)
  trans_mem : ∀ k, S.erase (e k) ∈ T.trans (v k)

theorem fin3_third (k l : Fin 3) (h : k ≠ l) : ∃ m, m ≠ k ∧ m ≠ l := by
  fin_cases k <;> fin_cases l <;> simp at h ⊢ <;> first
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

/-- **Lemma 2.1 (forward direction).** The positions of a triangle component are the edges of a
prescribed `3`-cycle of `G`. -/
noncomputable def IsTriangleComponent.triangle {S : Finset E} (hS : T.IsTriangleComponent S) :
    T.PrescribedTriangle S := by
  classical
  have h3 := hS.1
  rw [Finset.card_eq_three] at h3
  let x := h3.choose
  let y := h3.choose_spec.choose
  let z := h3.choose_spec.choose_spec.choose
  have hxyz : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ S = {x, y, z} := h3.choose_spec.choose_spec.choose_spec
  let e : Fin 3 → E := ![x, y, z]
  have he_inj : Function.Injective e := by
    obtain ⟨hxy, hxz, hyz, -⟩ := hxyz
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp [e] at hkl ⊢ <;> first | exact absurd hkl hxy | exact absurd hkl.symm hxy | exact absurd hkl hxz | exact absurd hkl.symm hxz | exact absurd hkl hyz | exact absurd hkl.symm hyz
  have hmem : ∀ k, e k ∈ S := by
    intro k
    rw [hxyz.2.2.2]
    fin_cases k <;> simp [e]
  have himage : Finset.univ.image e = S := by
    rw [hxyz.2.2.2]
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [e]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  -- the erased set is a transition at some vertex
  have herase : ∀ k, ∃ w, S.erase (e k) ∈ T.trans w := by
    intro k
    obtain ⟨a, b, hab, hak, hbk⟩ : ∃ a b : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k := by
      fin_cases k
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have hsub : ({e a, e b} : Finset E) ⊆ S.erase (e k) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨he_inj.ne hak, hmem a⟩
      · exact Finset.mem_erase.mpr ⟨he_inj.ne hbk, hmem b⟩
    have hcard : (S.erase (e k)).card ≤ ({e a, e b} : Finset E).card := by
      rw [Finset.card_erase_of_mem (hmem k), hS.1, Finset.card_pair (he_inj.ne hab)]
    have hS' : S.erase (e k) = {e a, e b} := (Finset.eq_of_subset_of_card_le hsub hcard).symm
    have hadj : T.conflict.Adj (e a) (e b) :=
      hS.2.1 _ (hmem a) _ (hmem b) (he_inj.ne hab)
    rw [hS']
    exact T.exists_vertex_of_adj hadj
  let v : Fin 3 → V := fun k ↦ (herase k).choose
  have hv : ∀ k, S.erase (e k) ∈ T.trans (v k) := fun k ↦ (herase k).choose_spec
  -- incidences
  have hinc : ∀ k l, k ≠ l → Incident G (v l) (e k) := by
    intro k l hkl
    exact T.incident (v l) _ (hv l) (e k) (Finset.mem_erase.mpr ⟨he_inj.ne hkl, hmem k⟩)
  have hv_inj : Function.Injective v := by
    intro k l hkl
    by_contra hne
    obtain ⟨m, hmk, hml⟩ := fin3_third k l hne
    have hdisj := T.disjoint (v k) _ (hv k) _ (hkl ▸ hv l) (by
      intro h
      have : e l ∈ S.erase (e k) := Finset.mem_erase.mpr ⟨he_inj.ne (Ne.symm hne), hmem l⟩
      rw [h] at this
      simp at this)
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_erase.mpr ⟨he_inj.ne hmk, hmem m⟩)
      (Finset.mem_erase.mpr ⟨he_inj.ne hml, hmem m⟩)
  have hnot : ∀ k, ¬ Incident G (v k) (e k) := by
    intro k ⟨i, hi⟩
    -- the two ends of `e k` are the two other vertices
    obtain ⟨l, hlk, l', hl'k, hll'⟩ : ∃ l, l ≠ k ∧ ∃ l', l' ≠ k ∧ l ≠ l' := by
      fin_cases k
      · exact ⟨1, by decide, 2, by decide, by decide⟩
      · exact ⟨0, by decide, 2, by decide, by decide⟩
      · exact ⟨0, by decide, 1, by decide, by decide⟩
    obtain ⟨j, hj⟩ := hinc k l (Ne.symm hlk)
    obtain ⟨j', hj'⟩ := hinc k l' (Ne.symm hl'k)
    have hvl : v l ≠ v l' := hv_inj.ne hll'
    have hvk1 : v k ≠ v l := hv_inj.ne (Ne.symm hlk)
    have hvk2 : v k ≠ v l' := hv_inj.ne (Ne.symm hl'k)
    have key : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
    have hij : i ≠ j := fun h ↦ hvk1 (by rw [← hi, ← hj, h])
    have hij' : i ≠ j' := fun h ↦ hvk2 (by rw [← hi, ← hj', h])
    have hjj' : j ≠ j' := fun h ↦ hvl (by rw [← hj, ← hj', h])
    exact key i j j' hij hjj' hij'
  exact
    { v := v
      e := e
      v_inj := hv_inj
      e_inj := he_inj
      image_eq := himage
      not_incident := hnot
      incident := hinc
      trans_mem := hv }

/-- **Lemma 2.1 (converse direction).** The edges of a prescribed `3`-cycle form a triangle
component of `Γ`. -/
theorem PrescribedTriangle.isTriangleComponent {S : Finset E} (P : T.PrescribedTriangle S) :
    T.IsTriangleComponent S := by
  classical
  have hcard : S.card = 3 := by
    rw [← P.image_eq, Finset.card_image_of_injective _ P.e_inj]
    simp
  have hmem : ∀ f ∈ S, ∃ k, P.e k = f := by
    intro f hf
    rw [← P.image_eq] at hf
    simpa using hf
  have hadj : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → T.conflict.Adj f g := by
    intro f hf g hg hfg
    obtain ⟨k, rfl⟩ := hmem f hf
    obtain ⟨l, rfl⟩ := hmem g hg
    have hkl : k ≠ l := fun h ↦ hfg (h ▸ rfl)
    obtain ⟨m, hmk, hml⟩ := fin3_third k l hkl
    refine ⟨hfg, P.v m, S.erase (P.e m), P.trans_mem m, ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨P.e_inj.ne hmk.symm, hf⟩
    · exact Finset.mem_erase.mpr ⟨P.e_inj.ne hml.symm, hg⟩
  refine ⟨hcard, hadj, ?_⟩
  intro f hf g hfg
  by_contra hg
  -- `f` has two neighbours in `S` and a third one outside: too many
  have hsub : (S.erase f) ∪ {g} ⊆ T.nbrs f := by
    intro x hx
    rw [mem_nbrs]
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxf, hxS⟩ := Finset.mem_erase.mp hx
      exact hadj f hf x hxS (Ne.symm hxf)
    · rw [Finset.mem_singleton.mp hx]
      exact hfg
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr
      (fun h ↦ hg (Finset.mem_of_mem_erase h))),
    Finset.card_erase_of_mem hf, hcard] at hc
  have := T.card_nbrs_le_two f
  simp at hc
  omega

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
