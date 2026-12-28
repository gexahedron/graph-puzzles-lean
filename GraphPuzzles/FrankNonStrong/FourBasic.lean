module

public import GraphPuzzles.FrankNonStrong.StatementsFour
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.Core.Tactics
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Cyclic 4-edge cuts: values at a vertex and operations on colourings

* `star`: the three edges at a vertex of a coloured shore, numbered by their colours, and the
  divergence as the sum of their three values;
* `innerEnd` facts, in particular the values of a cut edge at its two ends are opposite;
* restriction, permutation, gluing and switching (`swapOn`) of colourings of a shore.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
  {G : LoopMultigraph V E} {S : Finset V}

/-! ### Edges at a vertex -/

omit [DecidableEq V] in
theorem at_iff {e : E} {v : V} : AtVertex G e v ↔ G.endAt e 0 = v ∨ G.endAt e 1 = v := by
  unfold AtVertex
  rw [Fin.exists_fin_two]

theorem valueAt_of_not {U : E → ℤ} {e : E} {v : V} (h : ¬ AtVertex G e v) :
    valueAt G U e v = 0 := by
  rw [at_iff] at h
  push Not at h
  simp [valueAt, h.1, h.2]

/-- The values of an edge at a vertex are its value or the negative of it, for all assignments with
the same sign. -/
theorem valueAt_sign {e : E} {v : V} (h : AtVertex G e v) :
    (∀ U : E → ℤ, valueAt G U e v = U e) ∨ ∀ U : E → ℤ, valueAt G U e v = -U e := by
  rw [at_iff] at h
  by_cases h0 : G.endAt e 0 = v
  · exact .inl fun U ↦ by simp [valueAt, h0]
  · exact .inr fun U ↦ by simp [valueAt, h0, h.resolve_left h0]

theorem valueAt_congr {U U' : E → ℤ} {e : E} (h : U e = U' e) (v : V) :
    valueAt G U e v = valueAt G U' e v := by
  simp [valueAt, h]

theorem valueAt_add {F U : E → ℤ} {a b : ℤ} {e : E} {v : V} :
    valueAt G (fun e ↦ a * F e + b * U e) e v = a * valueAt G F e v + b * valueAt G U e v := by
  unfold valueAt
  split_ifs <;> ring

theorem valueAt_neg {U : E → ℤ} {e : E} {v : V} :
    valueAt G (fun e ↦ -U e) e v = -valueAt G U e v := by
  unfold valueAt
  split_ifs <;> ring

theorem abs_valueAt {U : E → ℤ} {e : E} {v : V} (h : AtVertex G e v) :
    |valueAt G U e v| = |U e| := by
  rcases valueAt_sign h with h | h <;> simp [h]

theorem divergence_eq_sum (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (U : E → ℤ) (v : V) :
    divergence G U v = ∑ e, valueAt G U e v := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := hl e
  unfold valueAt
  by_cases h0 : G.endAt e 0 = v <;> by_cases h1 : G.endAt e 1 = v <;> simp [h0, h1]
  exact absurd (h0.trans h1.symm) this

/-- The divergence depends only on the edges at the vertex. -/
theorem divergence_congr {U U' : E → ℤ} {v : V} (h : ∀ e, AtVertex G e v → U e = U' e) :
    divergence G U v = divergence G U' v := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : AtVertex G e v
  · rw [h e he]
  · rw [at_iff] at he
    push Not at he
    simp [he.1, he.2]

theorem divergence_lin (F U : E → ℤ) (a b : ℤ) (v : V) :
    divergence G (fun e ↦ a * F e + b * U e) v = a * divergence G F v + b * divergence G U v := by
  unfold divergence
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

theorem divergence_neg (U : E → ℤ) (v : V) :
    divergence G (fun e ↦ -U e) v = -divergence G U v := by
  have := divergence_lin (G := G) U U (-1) 0 v
  simpa using this

theorem card_at (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (v : V) :
    (Finset.univ.filter fun e ↦ G.endAt e 0 = v ∨ G.endAt e 1 = v).card = G.degree v := by
  rw [Forest.degree_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := hl e
  by_cases h0 : G.endAt e 0 = v <;> by_cases h1 : G.endAt e 1 = v <;> simp [h0, h1]
  exact this (h0.trans h1.symm)

/-- The three edges at a vertex of a coloured shore, numbered by their colours. -/
theorem star (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : ∀ v, G.degree v = 3) {c : E → Fin 3}
    (hc : IsShoreColouring G S c) {v : V} (hv : v ∈ S) :
    ∃ s : Fin 3 → E, (∀ a, AtVertex G (s a) v ∧ c (s a) = a) ∧
      (∀ f, AtVertex G f v → f = s (c f)) ∧
      ∀ U : E → ℤ, divergence G U v = ∑ a, valueAt G U (s a) v := by
  classical
  set N := Finset.univ.filter fun e ↦ G.endAt e 0 = v ∨ G.endAt e 1 = v with hN
  have hmem : ∀ e, e ∈ N ↔ AtVertex G e v := fun e ↦ by simp [hN, at_iff]
  have hinj : Set.InjOn c N := fun e he f hf hef ↦ by
    by_contra hne
    exact hc.1 v hv e f hne ((hmem e).1 he) ((hmem f).1 hf) hef
  have himg : N.image c = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, Finset.card_image_of_injOn hinj, hN, card_at hl, h3]
    rfl
  have hex : ∀ a, ∃ e, AtVertex G e v ∧ c e = a := fun a ↦ by
    have : a ∈ N.image c := himg ▸ Finset.mem_univ a
    obtain ⟨e, he, hea⟩ := Finset.mem_image.1 this
    exact ⟨e, (hmem e).1 he, hea⟩
  choose s hs using hex
  have huniq : ∀ f, AtVertex G f v → f = s (c f) := fun f hf ↦
    hinj ((hmem f).2 hf) ((hmem _).2 (hs _).1) (hs _).2.symm
  refine ⟨s, hs, huniq, fun U ↦ ?_⟩
  rw [divergence_eq_sum hl]
  have hsinj : Function.Injective s := fun a b hab ↦ by rw [← (hs a).2, ← (hs b).2, hab]
  rw [← Finset.sum_image (s := Finset.univ) (g := s) (f := fun e ↦ valueAt G U e v)
    fun a _ b _ h ↦ hsinj h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ valueAt_of_not fun hat ↦ he ?_).symm
  exact Finset.mem_image.2 ⟨c e, Finset.mem_univ _, (huniq e hat).symm⟩

theorem sum_colours (f : Fin 3 → ℤ) {X Y Z : Fin 3} (h1 : X ≠ Y) (h2 : X ≠ Z) (h3 : Y ≠ Z) :
    ∑ a, f a = f X + f Y + f Z := by
  rw [Fin.sum_univ_three]
  fin_cases X <;> fin_cases Y <;> try exact absurd rfl h1
  all_goals fin_cases Z <;> try first | exact absurd rfl h2 | exact absurd rfl h3
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals ring

theorem colour_cases {X Y Z : Fin 3} (h1 : X ≠ Y) (h2 : X ≠ Z) (h3 : Y ≠ Z) (a : Fin 3) :
    a = X ∨ a = Y ∨ a = Z := by
  revert X Y Z a; decide

/-- A third colour. -/
theorem exists_third (X Y : Fin 3) : ∃ Z, X ≠ Z ∧ Y ≠ Z := by
  revert X Y; decide

/-! ### Ends of cut edges -/

theorem mem_ports {e : E} : e ∈ ports G S ↔ Crosses G S e := by simp [ports]

theorem ports_compl : ports G Sᶜ = ports G S := by
  ext e
  simp only [mem_ports, Crosses, Finset.mem_compl]
  tauto

theorem cutCard_compl : cutCard G Sᶜ = cutCard G S := congrArg Finset.card ports_compl

theorem innerEnd_mem {e : E} (h : e ∈ ports G S) : innerEnd G S e ∈ S := by
  rw [mem_ports] at h
  unfold Crosses at h
  unfold innerEnd
  split_ifs <;> tauto

theorem innerEnd_at (e : E) : AtVertex G e (innerEnd G S e) := by
  unfold innerEnd AtVertex
  split_ifs
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem innerEnd_compl_notMem {e : E} (h : e ∈ ports G S) : innerEnd G Sᶜ e ∉ S :=
  Finset.mem_compl.1 (innerEnd_mem (ports_compl (G := G) (S := S) ▸ h))

/-- The two ends of a cut edge. -/
theorem ends_cases {e : E} (h : e ∈ ports G S) :
    (G.endAt e 0 = innerEnd G S e ∧ G.endAt e 1 = innerEnd G Sᶜ e) ∨
      (G.endAt e 1 = innerEnd G S e ∧ G.endAt e 0 = innerEnd G Sᶜ e) := by
  rw [mem_ports] at h
  unfold Crosses at h
  unfold innerEnd
  simp only [Finset.mem_compl]
  split_ifs <;> tauto

theorem at_port {e : E} (h : e ∈ ports G S) {v : V} :
    AtVertex G e v ↔ v = innerEnd G S e ∨ v = innerEnd G Sᶜ e := by
  rw [at_iff]
  rcases ends_cases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> constructor <;>
    rintro (h | h) <;> simp [h]

theorem eq_innerEnd {e : E} (h : e ∈ ports G S) {v : V} (hv : v ∈ S) (hat : AtVertex G e v) :
    v = innerEnd G S e :=
  ((at_port h).1 hat).resolve_right fun h' ↦ innerEnd_compl_notMem h (h' ▸ hv)

/-- The values of a cut edge at its two ends are opposite. -/
theorem valueAt_compl {e : E} (h : e ∈ ports G S) (U : E → ℤ) :
    valueAt G U e (innerEnd G Sᶜ e) = -valueAt G U e (innerEnd G S e) := by
  have h1 := innerEnd_mem h
  have h2 := innerEnd_compl_notMem h
  have hne : innerEnd G S e ≠ innerEnd G Sᶜ e := fun h' ↦ h2 (h' ▸ h1)
  unfold valueAt
  rcases ends_cases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> simp [hne, hne.symm]

theorem meets_of_at {e : E} {v : V} (hv : v ∈ S) (h : AtVertex G e v) : Meets G S e := by
  rw [at_iff] at h
  rcases h with h | h
  · exact .inl (h ▸ hv)
  · exact .inr (h ▸ hv)

theorem exists_at_of_meets {e : E} (h : Meets G S e) : ∃ v ∈ S, AtVertex G e v := by
  rcases h with h | h
  · exact ⟨_, h, 0, rfl⟩
  · exact ⟨_, h, 1, rfl⟩

theorem meets_of_port {e : E} (h : e ∈ ports G S) : Meets G S e :=
  meets_of_at (innerEnd_mem h) (innerEnd_at e)

theorem meets_mono {T : Finset V} (h : T ⊆ S) {e : E} (he : Meets G T e) : Meets G S e :=
  he.imp (fun x ↦ h x) fun x ↦ h x

theorem port_or_inside {e : E} (h : Meets G S e) : e ∈ ports G S ∨ Inside G S e := by
  rw [mem_ports]
  unfold Meets at h
  unfold Crosses Inside
  tauto

theorem inside_not_port {e : E} (h : Inside G S e) : e ∉ ports G S := by
  rw [mem_ports]
  unfold Inside at h
  unfold Crosses
  tauto

/-! ### Operations on colourings -/

/-- A colouring of `S` restricts to the subsets of `S`. -/
theorem restrict {T : Finset V} (hT : T ⊆ S) {c : E → Fin 3} (hc : IsShoreColouring G S c) :
    IsShoreColouring G T fun e ↦ if Meets G T e then c e else 0 := by
  refine ⟨fun v hv e f hef he hf ↦ ?_, fun e he ↦ by simp [he]⟩
  simp only [meets_of_at hv he, meets_of_at hv hf, ↓reduceIte]
  exact hc.1 v (hT hv) e f hef he hf

/-- A permutation of the colours. -/
theorem permute (σ : Equiv.Perm (Fin 3)) {c : E → Fin 3} (hc : IsShoreColouring G S c) :
    IsShoreColouring G S fun e ↦ if Meets G S e then σ (c e) else 0 := by
  refine ⟨fun v hv e f hef he hf ↦ ?_, fun e he ↦ by simp [he]⟩
  simp only [meets_of_at hv he, meets_of_at hv hf, ↓reduceIte]
  exact fun h ↦ hc.1 v hv e f hef he hf (σ.injective h)

/-- Two colourings that agree on the common edges form a colouring of the union. -/
theorem glue {S₁ S₂ : Finset V} {c₁ c₂ : E → Fin 3} (h₁ : IsShoreColouring G S₁ c₁)
    (h₂ : IsShoreColouring G S₂ c₂) (h : ∀ e, Meets G S₁ e → Meets G S₂ e → c₁ e = c₂ e) :
    IsShoreColouring G (S₁ ∪ S₂) fun e ↦ if Meets G S₁ e then c₁ e else c₂ e := by
  constructor
  · intro v hv e f hef he hf
    by_cases hv1 : v ∈ S₁
    · simp only [meets_of_at hv1 he, meets_of_at hv1 hf, ↓reduceIte]
      exact h₁.1 v hv1 e f hef he hf
    · have hv2 := (Finset.mem_union.1 hv).resolve_left hv1
      have key : ∀ e, AtVertex G e v → (if Meets G S₁ e then c₁ e else c₂ e) = c₂ e := by
        intro e he
        split_ifs with hm
        · exact h e hm (meets_of_at hv2 he)
        · rfl
      beta_reduce
      rw [key e he, key f hf]
      exact h₂.1 v hv2 e f hef he hf
  · intro e he
    have h1 : ¬ Meets G S₁ e := fun h ↦ he (meets_mono Finset.subset_union_left h)
    simp only [h1, ↓reduceIte]
    exact h₂.2 e fun h ↦ he (meets_mono Finset.subset_union_right h)

/-- A colouring of all vertices is an edge colouring. -/
theorem colourable_of_univ {c : E → Fin 3} (h : IsShoreColouring G Finset.univ c) :
    IsColourable G :=
  ⟨c, fun e e' hne i j hij ↦ h.1 _ (Finset.mem_univ (G.endAt e i)) e e' hne ⟨i, rfl⟩ ⟨j, hij.symm⟩⟩

/-- Two families of colours with the same equalities differ by a permutation. -/
theorem exists_perm {ι : Type*} (κ κ' : ι → Fin 3) (h : ∀ i i', κ i = κ i' ↔ κ' i = κ' i') :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, σ (κ' i) = κ i := by
  classical
  let f : {a // ∃ i, κ' i = a} → {a // ∃ i, κ i = a} := fun a ↦ ⟨κ a.2.choose, _, rfl⟩
  have hf : ∀ i, (f ⟨κ' i, i, rfl⟩).1 = κ i := fun i ↦ by
    have hs := (⟨κ' i, i, rfl⟩ : {a // ∃ i, κ' i = a}).2.choose_spec
    exact (h _ _).2 hs
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨_, i, rfl⟩ ⟨_, i', rfl⟩ hab
      have := congrArg Subtype.val hab
      rw [hf, hf] at this
      exact Subtype.ext ((h _ _).1 this)
    · rintro ⟨_, i, rfl⟩
      exact ⟨⟨κ' i, i, rfl⟩, Subtype.ext (hf i)⟩
  refine ⟨(Equiv.ofBijective f hbij).extendSubtype, fun i ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
  exact hf i

/-- `P` is a union of `ab`-paths and `ab`-circuits. -/
def Closed (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3) (P : E → Prop) :
    Prop :=
  ∀ e f, (c e = a ∨ c e = b) → (c f = a ∨ c f = b) → ∀ v ∈ S, AtVertex G e v → AtVertex G f v →
    (P e ↔ P f)

open Classical in
/-- Exchange `a` and `b` on the edges in `P`. -/
noncomputable def swapOn (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3)
    (P : E → Prop) : E → Fin 3 :=
  fun f ↦ if P f ∧ Meets G S f then Equiv.swap a b (c f) else c f

theorem swap_mem {a b x : Fin 3} : (Equiv.swap a b x = a ∨ Equiv.swap a b x = b) ↔
    (x = a ∨ x = b) := by
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  exact or_comm

theorem swapOn_mem {c : E → Fin 3} {a b : Fin 3} {P : E → Prop} (f : E) :
    (swapOn G S c a b P f = a ∨ swapOn G S c a b P f = b) ↔ (c f = a ∨ c f = b) := by
  unfold swapOn
  split_ifs
  · exact swap_mem
  · rfl

theorem swapOn_of_ne {c : E → Fin 3} {a b : Fin 3} {P : E → Prop} {f : E} (h1 : c f ≠ a)
    (h2 : c f ≠ b) : swapOn G S c a b P f = c f := by
  unfold swapOn
  split_ifs
  · exact Equiv.swap_apply_of_ne_of_ne h1 h2
  · rfl

theorem swapOn_colouring {c : E → Fin 3} {a b : Fin 3} {P : E → Prop}
    (hc : IsShoreColouring G S c) (hP : Closed G S c a b P) :
    IsShoreColouring G S (swapOn G S c a b P) := by
  constructor
  · intro v hv e f hef he hf heq
    have hne := hc.1 v hv e f hef he hf
    have h1 := swapOn_mem (G := G) (S := S) (c := c) (a := a) (b := b) (P := P) e
    have h2 := swapOn_mem (G := G) (S := S) (c := c) (a := a) (b := b) (P := P) f
    rw [heq, h2] at h1
    by_cases hf' : c f = a ∨ c f = b
    · have hiff := hP e f (h1.1 hf') hf' v hv he hf
      have hme := meets_of_at hv he
      have hmf := meets_of_at hv hf
      unfold swapOn at heq
      by_cases hp : P f
      · rw [ite_eq_left ⟨hiff.2 hp, hme⟩, ite_eq_left ⟨hp, hmf⟩] at heq
        exact hne ((Equiv.swap a b).injective heq)
      · rw [ite_eq_right fun h ↦ hp (hiff.1 h.1), ite_eq_right fun h ↦ hp h.1] at heq
        exact hne heq
    · have he' : ¬ (c e = a ∨ c e = b) := fun h ↦ hf' (h1.2 h)
      push Not at hf' he'
      rw [swapOn_of_ne hf'.1 hf'.2, swapOn_of_ne he'.1 he'.2] at heq
      exact hne heq
  · intro e he
    simp only [swapOn, he, and_false, ↓reduceIte]
    exact hc.2 e he

/-- The paths and circuits do not change. -/
theorem sameKempe_congr {c c' : E → Fin 3} {a b : Fin 3}
    (h : ∀ f, (c' f = a ∨ c' f = b) ↔ (c f = a ∨ c f = b)) (e f : E) :
    SameKempe G S c' a b e f ↔ SameKempe G S c a b e f := by
  unfold SameKempe
  simp only [h]

theorem swapOn_swapOn {c : E → Fin 3} {a b : Fin 3} {P : E → Prop} :
    swapOn G S (swapOn G S c a b P) a b P = c := by
  funext f
  unfold swapOn
  split_ifs <;> simp

theorem sameKempe_comm (a b : Fin 3) {c : E → Fin 3} {e f : E} :
    SameKempe G S c a b e f ↔ SameKempe G S c b a e f := by
  unfold SameKempe
  simp only [or_comm]

theorem sameKempe_step {c : E → Fin 3} {a b : Fin 3} {e f : E} {v : V} (hv : v ∈ S)
    (he : c e = a ∨ c e = b) (hf : c f = a ∨ c f = b) (h1 : AtVertex G e v)
    (h2 : AtVertex G f v) : SameKempe G S c a b e f :=
  Relation.ReflTransGen.single ⟨he, hf, v, hv, h1, h2⟩

/-- The colour of an edge on the path or circuit of another edge. -/
theorem sameKempe_colour {c : E → Fin 3} {a b : Fin 3} {e f : E} (h : SameKempe G S c a b e f)
    (hne : f ≠ e) : c f = a ∨ c f = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, h⟩
  · exact absurd h hne
  · exact h.2.1

theorem closed_sameKempe {c : E → Fin 3} {a b : Fin 3} (e₀ : E) :
    Closed G S c a b (SameKempe G S c a b e₀) := fun _ _ he hf _ hv h1 h2 ↦
  ⟨fun h ↦ h.trans (sameKempe_step hv he hf h1 h2),
    fun h ↦ h.trans (sameKempe_step hv hf he h2 h1)⟩

theorem closed_not {c : E → Fin 3} {a b : Fin 3} {P : E → Prop} (h : Closed G S c a b P) :
    Closed G S c a b fun e ↦ ¬ P e := fun e f he hf _ hv h1 h2 ↦
  not_congr (h e f he hf _ hv h1 h2)

end Four
end FrankNonStrong
end GraphPuzzles
