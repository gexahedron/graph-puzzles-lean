module

public import GraphPuzzles.FiveFlowOddness.ShoreFlowMain
public import GraphPuzzles.FiveFlowOddness.ForestMain

@[expose] public section

/-!
# A minimum counterexample is connected and has no cyclic cut of fewer than two edges
-/

namespace GraphPuzzles.FiveFlowOddness.Conn

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {X : Finset V}

/-- The graph induced on `X`. -/
def sub (G : LoopMultigraph V E) (X : Finset V) :
    LoopMultigraph {w : V // w ∈ X} {e : E // Inside G X e} :=
  ⟨fun e i ↦ ⟨G.endAt e.1 i, by
    have h := e.2
    unfold Inside at h
    fin_cases i
    · exact h.1
    · exact h.2⟩⟩

/-- The edges of `F` in the graph induced on `X`. -/
def subF (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) :
    Finset {e : E // Inside G X e} :=
  Finset.univ.filter fun e ↦ e.1 ∈ F

omit [DecidableEq E] in
theorem inside_of_end (hX : ∀ e, ¬ Crosses G X e) {e : E}
    (h : G.endAt e 0 ∈ X ∨ G.endAt e 1 ∈ X) : Inside G X e := by
  have h' := hX e
  unfold Crosses at h'
  unfold Inside
  tauto

omit [DecidableEq E] in
/-- A sum over the edges inside `X` of a function vanishing on the other edges. -/
theorem sum_sub {M : Type*} [AddCommMonoid M] (f : E → M) (h : ∀ e, ¬ Inside G X e → f e = 0) :
    ∑ e : {e : E // Inside G X e}, f e.1 = ∑ e, f e := by
  rw [← Finset.sum_subtype (Finset.univ.filter (Inside G X)) (by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : Inside G X e
  · simp [he]
  · simp [he, h e he]

omit [DecidableEq E] in
theorem not_end (hX : ∀ e, ¬ Crosses G X e) {e : E} (he : ¬ Inside G X e)
    (w : {w : V // w ∈ X}) : G.endAt e 0 ≠ w.1 ∧ G.endAt e 1 ≠ w.1 :=
  ⟨fun h ↦ he (inside_of_end hX (Or.inl (h ▸ w.2))),
    fun h ↦ he (inside_of_end hX (Or.inr (h ▸ w.2)))⟩

omit [DecidableEq E] in
theorem degree_sub (hX : ∀ e, ¬ Crosses G X e) (w : {w : V // w ∈ X}) :
    (sub G X).degree w = G.degree w.1 := by
  rw [Forest.degree_eq_sum, Forest.degree_eq_sum, ← sum_sub (G := G) (X := X)]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [sub, Subtype.ext_iff]
  · intro e he
    simp [not_end hX he w]

theorem even_sub (hX : ∀ e, ¬ Crosses G X e) {F : Finset E} (hF : G.IsEvenEdgeSet F) :
    (sub G X).IsEvenEdgeSet (subF G X F) := by
  intro w
  have hF' : ∑ e, (if e ∈ F then G.edgeIncidence w.1 e else 0) = 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hF w.1
  rw [← hF', subF, Finset.sum_filter,
    ← sum_sub (G := G) (X := X) (fun e ↦ if e ∈ F then G.edgeIncidence w.1 e else 0)]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [edgeIncidence, sub, Subtype.ext_iff]
  · intro e he
    simp [edgeIncidence, not_end hX he w]

omit [DecidableEq E] in
theorem bridgeless_sub (hX : ∀ e, ¬ Crosses G X e) (hG : G.IsBridgeless) :
    (sub G X).IsBridgeless := by
  intro e c hc
  let c' : V → Bool := fun w ↦ if h : w ∈ X then c ⟨w, h⟩ else false
  have hin : ∀ f (hf : Inside G X f) (i : Fin 2),
      c' (G.endAt f i) = c ((sub G X).endAt ⟨f, hf⟩ i) := fun f hf i ↦
    dite_eq_left ((sub G X).endAt ⟨f, hf⟩ i).2
  have h := hG e.1 c' fun f hf ↦ ?_
  · rw [hin e.1 e.2, hin e.1 e.2] at h
    exact h
  · by_cases hi : Inside G X f
    · rw [hin f hi, hin f hi]
      exact hc ⟨f, hi⟩ fun h ↦ hf (congrArg Subtype.val h)
    · have h0 : G.endAt f 0 ∉ X := fun h ↦ hi (inside_of_end hX (Or.inl h))
      have h1 : G.endAt f 1 ∉ X := fun h ↦ hi (inside_of_end hX (Or.inr h))
      simp [c', h0, h1]

theorem fconn_sub (hX : ∀ e, ¬ Crosses G X e) (F : Finset E) (a : {w : V // w ∈ X}) (b : V) :
    FConn G F a.1 b ↔ ∃ h : b ∈ X, FConn (sub G X) (subF G X F) a ⟨b, h⟩ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨a.2, .refl⟩
    | @tail b c _ h ih =>
      obtain ⟨hb, ih⟩ := ih
      obtain ⟨e, he, h⟩ := h
      have hi : Inside G X e := by
        refine inside_of_end hX ?_
        rcases h with h | h
        · exact Or.inl (h.1 ▸ hb)
        · exact Or.inr (h.2 ▸ hb)
      have hc : c ∈ X := by
        rcases h with h | h
        · exact h.2 ▸ hi.2
        · exact h.1 ▸ hi.1
      refine ⟨hc, ih.tail ⟨⟨e, hi⟩, by simp [subF, he], ?_⟩⟩
      simpa only [sub, Subtype.ext_iff] using h
  · rintro ⟨hb, h⟩
    have key : ∀ y : {w : V // w ∈ X}, FConn (sub G X) (subF G X F) a y →
        FConn G F a.1 y.1 := by
      intro y hy
      induction hy with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨e, he, h⟩ := h
        refine ih.tail ⟨e.1, by simpa [subF] using he, ?_⟩
        simpa only [sub, Subtype.ext_iff] using h
    exact key _ h

theorem comp_sub (hX : ∀ e, ¬ Crosses G X e) (F : Finset E) (a : {w : V // w ∈ X}) :
    (comp (sub G X) (subF G X F) a).map (Function.Embedding.subtype _) = comp G F a.1 := by
  ext b
  simp only [comp, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, fconn_sub hX F a b]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨_, hy, rfl⟩

/-- The odd components of the induced graph are among those of `F`. -/
theorem odd_sub (hX : ∀ e, ¬ Crosses G X e) (F : Finset E) :
    (oddComponents (sub G X) (subF G X F)).card ≤ (oddComponents G F).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun K ↦ K.map (Function.Embedding.subtype _)) ?_
    fun K _ L _ h ↦ Finset.map_injective _ h
  intro K hK
  have hK := Finset.mem_filter.mp (Finset.mem_coe.mp hK)
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hK.1
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
  · exact Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, (comp_sub hX F a).symm⟩
  · rw [Finset.card_map]
    exact hK.2

theorem admissible_sub (hX : ∀ e, ¬ Crosses G X e) (hG : Admissible G) :
    Admissible (sub G X) := by
  obtain ⟨F, hF, hodd⟩ := hG.factor
  exact ⟨bridgeless_sub hX hG.bridgeless, fun w ↦ (degree_sub hX w).trans (hG.cubic w.1),
    subF G X F, even_sub hX hF, (odd_sub hX F).trans hodd⟩

omit [DecidableEq E] in
/-- A flow of the induced graph is a flow on the shore. -/
theorem realizes_of_flow (hX : ∀ e, ¬ Crosses G X e) (h : HasFiveFlow (sub G X)) :
    Realizes G X 0 := by
  obtain ⟨φ, hφ, h0⟩ := h
  let ψ : E → ZMod 5 := fun e ↦ if h : Inside G X e then φ ⟨e, h⟩ else 0
  have hin : ∀ e : {e : E // Inside G X e}, ψ e.1 = φ e := fun e ↦ dite_eq_left e.2
  have hout : ∀ e, ¬ Inside G X e → ψ e = 0 := fun e he ↦ dite_eq_right he
  refine ⟨ψ, ⟨fun e he ↦ ?_, fun e he ↦ hout e fun h ↦ he (Or.inl h.1), fun w hw ↦ ?_⟩,
    fun e he ↦ absurd (ShoreFlow.mem_ports.mp he) (hX e)⟩
  · have hi := inside_of_end hX he
    rw [hin ⟨e, hi⟩]
    exact h0 _
  · rw [← hφ ⟨w, hw⟩]
    unfold div
    rw [← sum_sub (G := G) (X := X) _ fun e he ↦ by simp [hout e he],
      ← sum_sub (G := G) (X := X) _ fun e he ↦ by simp [hout e he]]
    simp only [hin, sub, Subtype.ext_iff]

theorem realizes_of_smaller (hG : MinCounter G) (hX : ∀ e, ¬ Crosses G X e) {w : V}
    (hw : w ∉ X) : Realizes G X 0 := by
  refine realizes_of_flow hX (hG.smaller _ _ (sub G X) ?_ (admissible_sub hX hG.adm))
  exact Fintype.card_subtype_lt hw

theorem connectedStatement : ConnectedStatement.{u, v} := by
  intro V E _ _ _ _ G hG c hc a b
  by_contra hab
  let X : Finset V := Finset.univ.filter fun w ↦ c w = c a
  have hmem : ∀ w, w ∈ X ↔ c w = c a := fun w ↦ by simp [X]
  have hX : ∀ e, ¬ Crosses G X e := fun e ↦ by
    unfold Crosses
    rw [hmem, hmem, hc e]
    tauto
  have hXc : ∀ e, ¬ Crosses G Xᶜ e := fun e h ↦ hX e ((ShoreFlow.crosses_compl e).mp h)
  refine hG.noFlow (ShoreFlow.glueStatement V E G X 0
    (realizes_of_smaller hG hX (w := b) fun h ↦ hab ((hmem b).mp h).symm)
    (realizes_of_smaller hG hXc (w := a) fun h ↦ Finset.mem_compl.mp h ((hmem a).mpr rfl)))

theorem baseStatement : BaseStatement.{u, v} := by
  rintro V E _ _ _ _ G hG X ⟨⟨C, ⟨e, he⟩, -, -, hC⟩, ⟨D, ⟨f, hf⟩, -, -, hD⟩⟩
  by_contra hlt
  have hmono : ∀ g, ¬ Crosses G X g →
      decide (G.endAt g 0 ∈ X) = decide (G.endAt g 1 ∈ X) := fun g hg ↦ by
    unfold Crosses at hg
    rw [decide_eq_decide]
    tauto
  have hall : ∀ g, decide (G.endAt g 0 ∈ X) = decide (G.endAt g 1 ∈ X) := by
    intro g
    by_cases hg : Crosses G X g
    · refine hG.adm.bridgeless g (fun w ↦ decide (w ∈ X)) fun g' hne ↦ hmono g' fun hg' ↦ hne ?_
      have h1 : (Finset.univ.filter (Crosses G X)).card ≤ 1 := by
        unfold cutCard at hlt
        omega
      exact Finset.card_le_one.mp h1 g' (by simp [hg']) g (by simp [hg])
    · exact hmono g hg
  have h := connectedStatement V E G hG (fun w ↦ decide (w ∈ X)) hall
    (G.endAt e 0) (G.endAt f 0)
  exact Finset.mem_compl.mp (hD f hf).1 ((decide_eq_decide.mp h).mp (hC e he).1)

end GraphPuzzles.FiveFlowOddness.Conn
