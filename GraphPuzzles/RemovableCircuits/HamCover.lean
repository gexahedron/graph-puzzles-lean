module

public import GraphPuzzles.RemovableCircuits.HamBasic

@[expose] public section

/-!
# Layer covers from labellings

A labelling assigns to each vertex and each colour the index of a layer.  If the index is
constant along the rim edges of the colour, if the two indices at a vertex are different, and if
the pair of indices is the same at the two ends of every spoke, then the four layers form a layer
cover of the display without the spoke `s`.  The phase property of such a cover is read off from
the labelling.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Ham

open LoopMultigraph

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n}

/-! ### Degrees in the model display -/

/-- The degree of a vertex in an edge set: two rim edges and one spoke. -/
theorem degreeIn_perm (H : Finset (PermEdge n)) (w : Bool × Fin n) :
    (permGraph π).degreeIn H w = (if Sum.inl w ∈ H then 1 else 0) +
      (if Sum.inl (bwd w) ∈ H then 1 else 0) + (if Sum.inr (lab π w) ∈ H then 1 else 0) := by
  have hset : ((H ×ˢ (Finset.univ : Finset (Fin 2))).filter
      fun h ↦ (permGraph π).endAt h.1 h.2 = w) =
      ({((Sum.inl w : PermEdge n), (0 : Fin 2)), (Sum.inl (bwd w), 1),
        (Sum.inr (lab π w), if w.1 then 1 else 0)} : Finset (PermEdge n × Fin 2)).filter
        fun h ↦ h.1 ∈ H := by
    ext ⟨e, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rw [and_comm (a := e ∈ H)]
    refine and_congr_left fun _ ↦ ?_
    obtain ⟨b, a⟩ := w
    rcases e with ⟨b', a'⟩ | j
    · fin_cases k
      · simp [permGraph]
      · simp only [permGraph, bwd, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and, or_false, and_true]
        rw [Equiv.eq_symm_apply]
        simp
    · fin_cases k <;> cases b <;> simp [permGraph, lab, Equiv.eq_symm_apply]
  unfold degreeIn
  rw [hset, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp_all

/-! ### Labellings -/

/-- A labelling of the vertices, for each colour, by the indices of the layers. -/
structure Labelling (π : Equiv.Perm (Fin n)) (s : Fin n) (κ : Bool → Bool × Fin n → Fin 4) :
    Prop where
  rim : ∀ c x, ¬ IsRoot π s x → κ c (rimS π s c x) = κ c x
  ne : ∀ x, ¬ IsRoot π s x → κ false x ≠ κ true x
  across : ∀ x, ¬ IsRoot π s x → ∀ m, (κ false (across π x) = m ∨ κ true (across π x) = m) ↔
    (κ false x = m ∨ κ true x = m)

/-- The layer of a rim edge. -/
def col (π : Equiv.Perm (Fin n)) (s : Fin n) (κ : Bool → Bool × Fin n → Fin 4)
    (x : Bool × Fin n) : Fin 4 :=
  κ (phase π s x) (if IsRoot π s x then fwd x else x)

/-- The layer of index `m`. -/
def layer (π : Equiv.Perm (Fin n)) (s : Fin n) (κ : Bool → Bool × Fin n → Fin 4) (m : Fin 4) :
    Finset (PermEdge n) :=
  Finset.univ.filter fun e ↦ Sum.elim (fun x ↦ decide (col π s κ x = m))
    (fun j ↦ decide (j ≠ s ∧ (κ false (false, j) = m ∨ κ true (false, j) = m))) e = true

variable {κ : Bool → Bool × Fin n → Fin 4}

theorem inl_mem_layer {x : Bool × Fin n} {m : Fin 4} :
    Sum.inl x ∈ layer π s κ m ↔ col π s κ x = m := by simp [layer]

theorem inr_mem_layer {j : Fin n} {m : Fin 4} :
    Sum.inr j ∈ layer π s κ m ↔ j ≠ s ∧ (κ false (false, j) = m ∨ κ true (false, j) = m) := by
  simp [layer]

theorem col_self {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    col π s κ x = κ (phase π s x) x := by rw [col, ite_eq_right hx]

theorem col_bwd (h : Labelling π s κ) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) : col π s κ (bwd x) = κ (!phase π s x) x := by
  by_cases h1 : IsRoot π s (bwd x)
  · rw [col, ite_eq_left h1, phase_bwd hx, fwd_bwd]
  · rw [col_self h1, phase_bwd hx, ← h.rim _ x hx, rimS_eq, ite_eq_right (by simp),
      ite_eq_right h1]

theorem col_root (hn : n % 2 = 1) (h3 : 3 ≤ n) (h : Labelling π s κ) {r : Bool × Fin n}
    (hr : IsRoot π s r) : col π s κ (bwd r) = col π s κ r := by
  rw [col_self (not_root_bwd h3 hr), col, ite_eq_left hr, phase_of_root hr, phase_bwd_root hn hr,
    ← h.rim false _ (not_root_fwd h3 hr), rimS_eq, phase_fwd_root h3 hr, ite_eq_right (by simp),
    bwd_fwd, ite_eq_left hr]

/-- The rim edge of colour `c` at a vertex. -/
def edgeAt (π : Equiv.Perm (Fin n)) (s : Fin n) (c : Bool) (x : Bool × Fin n) : Bool × Fin n :=
  if phase π s x = c then x else bwd x

theorem phase_edgeAt {c : Bool} {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    phase π s (edgeAt π s c x) = c := by
  unfold edgeAt
  split_ifs with h
  · exact h
  · rw [phase_bwd hx]; cases c <;> simp_all

theorem col_edgeAt (h : Labelling π s κ) (c : Bool)
    {x : Bool × Fin n} (hx : ¬ IsRoot π s x) : col π s κ (edgeAt π s c x) = κ c x := by
  unfold edgeAt
  split_ifs with h1
  · rw [col_self hx, h1]
  · rw [col_bwd h hx]
    congr 1
    cases c <;> simp_all

theorem rimAt_edgeAt (c : Bool) (x : Bool × Fin n) : RimAt (edgeAt π s c x) x := by
  unfold edgeAt
  split_ifs
  · exact .inl rfl
  · exact .inr (fwd_bwd x).symm

theorem lab_mem_layer (h : Labelling π s κ) {x : Bool × Fin n} (hx : ¬ IsRoot π s x)
    {m : Fin 4} : Sum.inr (lab π x) ∈ layer π s κ m ↔ (κ false x = m ∨ κ true x = m) := by
  rw [inr_mem_layer, and_iff_right (fun h ↦ hx (isRoot_iff_lab.mpr h))]
  obtain ⟨b, i⟩ := x
  cases b
  · rfl
  · exact h.across (true, i) hx m

/-- The list of the four layers. -/
def layers (π : Equiv.Perm (Fin n)) (s : Fin n) (κ : Bool → Bool × Fin n → Fin 4) :
    List (Finset (PermEdge n)) := (List.finRange 4).map (layer π s κ)

theorem layer_mem_layers (m : Fin 4) : layer π s κ m ∈ layers π s κ :=
  List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩

theorem layer_degree (hn : n % 2 = 1) (h3 : 3 ≤ n) (h : Labelling π s κ) (m : Fin 4)
    (w : Bool × Fin n) :
    (permGraph π).degreeIn (layer π s κ m) w = 0 ∨
      (permGraph π).degreeIn (layer π s κ m) w = 2 := by
  rw [degreeIn_perm]
  by_cases hw : IsRoot π s w
  · have h1 : Sum.inr (lab π w) ∉ layer π s κ m := by
      rw [inr_mem_layer, isRoot_iff_lab.mp hw]; simp
    rw [ite_eq_right h1]
    simp only [inl_mem_layer, col_root hn h3 h hw]
    split_ifs <;> simp
  · simp only [lab_mem_layer h hw, inl_mem_layer, col_self hw, col_bwd h hw]
    have hne := h.ne w hw
    cases phase π s w <;> simp only [Bool.not_false, Bool.not_true] <;>
      by_cases h1 : κ false w = m <;> by_cases h2 : κ true w = m <;> simp_all

theorem isLayerCover (hn : n % 2 = 1) (h3 : 3 ≤ n) (h : Labelling π s κ) :
    IsLayerCover π (some s) (layers π s κ) where
  regular := by
    intro H hH v
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hH
    exact layer_degree hn h3 h m v
  rim := by
    intro x
    rw [layers, List.filter_map, List.length_map]
    have : ((fun H ↦ decide (Sum.inl x ∈ H)) ∘ layer π s κ) =
        fun m ↦ decide (col π s κ x = m) := by
      funext m; simp [inl_mem_layer]
    rw [this]
    generalize col π s κ x = a
    revert a
    decide
  spoke := by
    intro j
    rw [layers, List.filter_map, List.length_map]
    have : ((fun H ↦ decide (Sum.inr j ∈ H)) ∘ layer π s κ) =
        fun m ↦ decide (j ≠ s ∧ (κ false (false, j) = m ∨ κ true (false, j) = m)) := by
      funext m; simp [inr_mem_layer]
    rw [this]
    by_cases hj : j = s
    · subst hj; simp
    · have hne := h.ne (false, j) hj
      rw [ite_eq_right (by simpa using hj)]
      simp only [ne_eq, hj, not_false_eq_true, true_and]
      revert hne
      generalize κ false (false, j) = a
      generalize κ true (false, j) = b
      revert a b
      decide

/-- The phase property of the cover given by a labelling: whenever the layer of the colour `c` at
one end of a spoke is the layer of the colour `c'` at the other end, `c` and `c'` differ always,
or never. -/
theorem phase_labelling (hL : LayerCoverStatement) (hP : PhaseStatement) (hn : n % 2 = 1)
    (h3 : 3 ≤ n) (hr : ¬ PermRemovable π) (h : Labelling π s κ) :
    ∃ d : Bool, ∀ (j : Fin n) (c c' : Bool), j ≠ s → κ c (false, j) = κ c' (true, π j) →
      (c != c') = d := by
  obtain ⟨F, hF, hF1, hF2⟩ := hL n π (some s) _ (isLayerCover hn h3 h)
  obtain ⟨d, hd⟩ := hP n π s F hn h3 hr hF
  refine ⟨d, fun j c c' hj hκ ↦ ?_⟩
  have hx : ¬ IsRoot π s (false, j) := hj
  have hy : ¬ IsRoot π s (true, π j) := fun h ↦ hj (π.injective h)
  have hjH : Sum.inr j ∈ layer π s κ (κ c (false, j)) := by
    rw [inr_mem_layer]
    exact ⟨hj, by cases c <;> simp⟩
  obtain ⟨S, hS, hjS, hSH⟩ := hF2 _ (layer_mem_layers _) _ hjH
  -- all members of the layer that meet the spoke lie on `S`
  have hsub : ∀ e, e ∈ layer π s κ (κ c (false, j)) →
      (permGraph π).EdgeAdjacent (Sum.inr j) e → e ∈ S := by
    obtain ⟨H, hH, hSH', hcl⟩ := hF1 S hS
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hH
    intro e he hadj
    obtain ⟨x, hxS, hxm⟩ : ∃ x, Sum.inl x ∈ S ∧ col π s κ x = κ c (false, j) := by
      obtain ⟨C, hC⟩ := hF.circuit S hS
      have hsup : (false, j) ∈ (permGraph π).edgeSupport C.edges := by
        simp only [edgeSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Sum.inr j, by rw [hC]; exact hjS, 0, by simp [permGraph]⟩
      have h2 := C.twoRegular _ hsup
      rw [hC, degreeIn_perm] at h2
      by_cases h4 : Sum.inl (false, j) ∈ S
      · exact ⟨_, h4, inl_mem_layer.mp (hSH h4)⟩
      · by_cases h5 : Sum.inl (bwd (false, j)) ∈ S
        · exact ⟨_, h5, inl_mem_layer.mp (hSH h5)⟩
        · rw [ite_eq_right h4, ite_eq_right h5] at h2
          split_ifs at h2; omega
    have hm := inl_mem_layer.mp (hSH' hxS)
    rw [← hxm, hm] at he
    exact hcl _ hjS _ he hadj
  have adj : ∀ (w x : Bool × Fin n), (w = (false, j) ∨ w = (true, π j)) → RimAt x w →
      (permGraph π).EdgeAdjacent (Sum.inr j) (Sum.inl x) := by
    intro w x hw hxw
    obtain ⟨k, hk⟩ : ∃ k, (permGraph π).endAt (Sum.inr j) k = w := by
      rcases hw with rfl | rfl
      · exact ⟨0, by simp [permGraph]⟩
      · exact ⟨1, by simp [permGraph]⟩
    rcases hxw with rfl | rfl
    · exact ⟨k, 0, by rw [hk]; simp [permGraph]⟩
    · exact ⟨k, 1, by rw [hk]; simp [permGraph]⟩
  have e1 := hsub (Sum.inl (edgeAt π s c (false, j)))
    (inl_mem_layer.mpr (col_edgeAt h c hx)) (adj _ _ (.inl rfl) (rimAt_edgeAt c _))
  have e2 := hsub (Sum.inl (edgeAt π s c' (true, π j)))
    (inl_mem_layer.mpr ((col_edgeAt h c' hy).trans hκ.symm))
    (adj _ _ (.inr rfl) (rimAt_edgeAt c' _))
  have := hd S hS j _ _ hjS e1 e2 (rimAt_edgeAt c _) (rimAt_edgeAt c' _)
  rwa [phase_edgeAt hx, phase_edgeAt hy] at this

end Ham
end RemovableCircuits
end GraphPuzzles
