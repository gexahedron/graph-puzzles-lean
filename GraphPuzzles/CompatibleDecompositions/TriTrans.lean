module

public import GraphPuzzles.CompatibleDecompositions.Quotient

@[expose] public section

/-!
# Triangle translations (Lemma 2.4 of the paper)

The four colours are identified with the elements of the group `F₂²`; `cadd` is the group law
written on `Fin 4`.  Translating the colours of a triangle component `Δ` by `t` keeps a proper
colouring of `Γ` proper, and for a suitable `t` adds any prescribed vector of
`L_Δ = {0, b_{e_k} ⊗ u}` to the parity matrix.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

/-- The group law of `F₂²`, written on the colours `Fin 4`. -/
def cadd (a t : Fin 4) : Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a t

theorem cadd_inj (t : Fin 4) {a b : Fin 4} (h : cadd a t = cadd b t) : a = b := by
  revert a b t; decide

/-- A proper colouring of `Γ`. -/
def ProperColouring (c : E → Fin 4) : Prop := ∀ e f, T.conflict.Adj e f → c e ≠ c f

/-- The translation of the colours on `S` by `t`. -/
def transl (c : E → Fin 4) (S : Finset E) (t : Fin 4) : E → Fin 4 :=
  fun e ↦ if e ∈ S then cadd (c e) t else c e

theorem parityMat_eq_sum (c : E → Fin 4) :
    parityMat G c = ∑ e, swCol G e (Pi.single (c e) 1) := by
  funext v γ
  simp only [parityMat, Finset.sum_apply, swCol, tens, incVec, Pi.single_apply,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : c e = γ
  · simp [h]
  · simp [h, Ne.symm h]

theorem parityMat_transl (c : E → Fin 4) (S : Finset E) (t : Fin 4) :
    parityMat G (transl c S t) = parityMat G c +
      ∑ e ∈ S, swCol G e (Pi.single (c e) 1 + Pi.single (cadd (c e) t) 1) := by
  rw [parityMat_eq_sum, parityMat_eq_sum]
  rw [← Finset.sum_add_sum_compl S (fun e ↦ swCol G e (Pi.single (c e) 1)),
    ← Finset.sum_add_sum_compl S (fun e ↦ swCol G e (Pi.single (transl c S t e) 1))]
  have h1 : ∑ e ∈ Sᶜ, swCol G e (Pi.single (transl c S t e) 1) =
      ∑ e ∈ Sᶜ, swCol G e (Pi.single (c e) 1) := by
    apply Finset.sum_congr rfl
    intro e he
    simp [transl, Finset.mem_compl.mp he]
  have h2 : ∑ e ∈ S, swCol G e (Pi.single (transl c S t e) 1) =
      ∑ e ∈ S, swCol G e (Pi.single (c e) 1) +
        ∑ e ∈ S, swCol G e (Pi.single (c e) 1 + Pi.single (cadd (c e) t) 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    simp only [transl, he, ite_true]
    funext v γ
    simp only [swCol, tens, Pi.add_apply]
    ring_nf
    rw [show (2 : F₂) = 0 from rfl]
    ring
  rw [h1, h2]
  abel

/-- Translation on a set closed under adjacency keeps a colouring proper. -/
theorem properColouring_transl {c : E → Fin 4} (hc : ProperColouring T c) {S : Finset E}
    (hS : ∀ e ∈ S, ∀ f, T.conflict.Adj e f → f ∈ S) (t : Fin 4) :
    ProperColouring T (transl c S t) := by
  intro e f hef
  by_cases he : e ∈ S
  · have hf := hS e he f hef
    simp only [transl, he, hf, ite_true]
    exact fun h ↦ hc e f hef (cadd_inj t h)
  · have hf : f ∉ S := fun hf ↦ he (hS f hf e hef.symm)
    simp only [transl, he, hf, ite_false]
    exact hc e f hef

/-- The translation used for the edge `e m` of a triangle with colours `c₀, c₁, c₂`. -/
def tOf (c : Fin 3 → Fin 4) (m : Fin 3) : Fin 4 := cadd (c (m + 1)) (c (m + 2))

/-- The finite colour computation of Lemma 2.4: translating by `tOf c m` changes the row at
`v l` (spanned by the two edges `e k`, `k ≠ l`) by `u` exactly when `l ≠ m`. -/
theorem triangle_row_change :
    ∀ c₀ c₁ c₂ : Fin 4, c₀ ≠ c₁ → c₀ ≠ c₂ → c₁ ≠ c₂ → ∀ m l : Fin 3,
      (∑ k, if k = l then (0 : Fin 4 → F₂) else
        Pi.single (![c₀, c₁, c₂] k) 1 + Pi.single (cadd (![c₀, c₁, c₂] k) (tOf ![c₀, c₁, c₂] m)) 1)
        = if l = m then 0 else Palette.u := by
  decide

theorem sum_swap_helper (w : Fin 3 → V → F₂) (f : Fin 3 → Fin 4 → F₂) (x : V) (γ : Fin 4) :
    (∑ k, (∑ l, if l = k then (0 : V → F₂) else w l) x * f k γ) =
      ∑ l, w l x * (∑ k, if k = l then (0 : Fin 4 → F₂) else f k) γ := by
  simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro k _
  by_cases h : l = k
  · subst h; simp
  · simp [h, Ne.symm h]

namespace TransitionSystem

/-- The incidence vector of an edge of a prescribed triangle. -/
theorem PrescribedTriangle.incVec_e {S : Finset E} (P : T.PrescribedTriangle S) (k : Fin 3) :
    incVec G (P.e k) = ∑ l, if l = k then 0 else (Pi.single (P.v l) 1 : V → F₂) := by
  obtain ⟨l, hlk, l', hl'k, hll'⟩ : ∃ l, l ≠ k ∧ ∃ l', l' ≠ k ∧ l ≠ l' := by
    fin_cases k
    · exact ⟨1, by decide, 2, by decide, by decide⟩
    · exact ⟨0, by decide, 2, by decide, by decide⟩
    · exact ⟨0, by decide, 1, by decide, by decide⟩
  have hsum : (∑ j, if j = k then 0 else (Pi.single (P.v j) 1 : V → F₂)) =
      Pi.single (P.v l) 1 + Pi.single (P.v l') 1 := by
    have hk : ∀ j : Fin 3, j = k ∨ j = l ∨ j = l' := by
      intro j; revert j k l l'; decide
    rw [Fin.sum_univ_three]
    fin_cases k <;> fin_cases l <;> fin_cases l' <;> simp_all <;> abel
  rw [hsum, incVec_eq]
  obtain ⟨i, hi⟩ := P.incident k l (Ne.symm hlk)
  obtain ⟨i', hi'⟩ := P.incident k l' (Ne.symm hl'k)
  have hii' : i ≠ i' := fun h ↦ P.v_inj.ne hll' (by rw [← hi, ← hi', h])
  have : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases this i i' hii' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hi, hi']
  · rw [hi, hi', add_comm]

/-- **Lemma 2.4 (core).** Let `c` be a proper colouring of `Γ` and `Δ` a triangle component
with edges `e₀, e₁, e₂`.  Translating the colours on `Δ` by the sum of the colours of the two
edges at `v m` keeps `c` proper and adds `b_{e m} ⊗ u` to the parity matrix. -/
theorem tri_trans_core {S : Finset E} (hS : T.IsTriangleComponent S) {c : E → Fin 4}
    (hc : ProperColouring T c) (m : Fin 3) :
    ProperColouring T (transl c S (tOf (c ∘ hS.triangle.e) m)) ∧
      parityMat G (transl c S (tOf (c ∘ hS.triangle.e) m)) =
        parityMat G c + swCol G (hS.triangle.e m) Palette.u := by
  set P := hS.triangle
  refine ⟨properColouring_transl T hc hS.2.2 _, ?_⟩
  rw [parityMat_transl]
  congr 1
  have hsumS : ∀ f : E → Mat V, ∑ e ∈ S, f e = ∑ k, f (P.e k) := by
    intro f
    rw [← Finset.sum_image (fun a _ b _ h ↦ P.e_inj h), P.image_eq]
  rw [hsumS]
  have hmemS : ∀ k, P.e k ∈ S := fun k ↦ by
    have h := P.image_eq
    rw [Finset.ext_iff] at h
    exact (h _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hdist : ∀ k l, k ≠ l → c (P.e k) ≠ c (P.e l) := fun k l hkl ↦
    hc _ _ (hS.2.1 _ (hmemS k) _ (hmemS l) (P.e_inj.ne hkl))
  set cc : Fin 3 → Fin 4 := c ∘ P.e with hcc
  have hc3 : cc = ![cc 0, cc 1, cc 2] := by
    funext k; fin_cases k <;> rfl
  have hrow : ∀ l, (∑ k, if k = l then (0 : Fin 4 → F₂) else
      Pi.single (cc k) 1 + Pi.single (cadd (cc k) (tOf cc m)) 1) =
      if l = m then 0 else Palette.u := by
    intro l
    rw [hc3]
    exact triangle_row_change (cc 0) (cc 1) (cc 2)
      (hdist 0 1 (by decide)) (hdist 0 2 (by decide)) (hdist 1 2 (by decide)) m l
  funext x γ
  simp only [Finset.sum_apply, swCol, tens]
  rw [PrescribedTriangle.incVec_e T P m]
  simp_rw [PrescribedTriangle.incVec_e T P]
  refine (sum_swap_helper (fun l ↦ Pi.single (P.v l) 1)
    (fun k ↦ Pi.single (c (P.e k)) 1 + Pi.single (cadd (c (P.e k)) (tOf cc m)) 1) x γ).trans ?_
  simp only [show ∀ l, (∑ k, if k = l then (0 : Fin 4 → F₂) else
      Pi.single (c (P.e k)) 1 + Pi.single (cadd (c (P.e k)) (tOf cc m)) 1) =
      if l = m then 0 else Palette.u from hrow]
  rw [Finset.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l = m
  · subst h; simp
  · simp [h]

end TransitionSystem

/-- **Lemma 2.4.** For every proper colouring `c` of `Γ` and every `w ∈ L`, there is a proper
colouring `c'` with `M(c') = M(c) + w`, obtained by translations on triangle components. -/
theorem exists_proper_add_of_mem_Lsp {w : Mat V} (hw : w ∈ Lsp G T) :
    ∀ c : E → Fin 4, ProperColouring T c →
      ∃ c' : E → Fin 4, ProperColouring T c' ∧ parityMat G c' = parityMat G c + w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨e, ⟨S, hS, heS⟩, rfl⟩ := hw
    intro c hc
    obtain ⟨m, rfl⟩ : ∃ m, hS.triangle.e m = e := by
      rw [← hS.triangle.image_eq] at heS
      simpa using heS
    exact ⟨_, T.tri_trans_core hS hc m⟩
  | zero =>
    intro c hc
    exact ⟨c, hc, by simp⟩
  | add x y _ _ hx hy =>
    intro c hc
    obtain ⟨c₁, hc₁, h₁⟩ := hx c hc
    obtain ⟨c₂, hc₂, h₂⟩ := hy c₁ hc₁
    exact ⟨c₂, hc₂, by rw [h₂, h₁, add_assoc]⟩
  | smul a x _ hx =>
    intro c hc
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨c, hc, by simp⟩
    · simpa using hx c hc

end CompatibleDecompositions
end GraphPuzzles
