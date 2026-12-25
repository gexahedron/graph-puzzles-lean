module

public import GraphPuzzles.PrimitiveSnark.CompletionOrder

@[expose] public section

/-!
# Closures and Lemma 3.4

A *closure* of a graph `H'` of maximum degree three is a cubic graph obtained from `H'` by adding
new edges, none of them a loop.  We keep the labels of the added edges fixed (a finite set `A`
disjoint from `E(H')`) and vary only their ends `en`; the closure is `clos H A en`.

**Lemma 3.4** (`exists_bridgeless_closure`): order the vertices by a depth-first search from a
root (`exists_dfs_order`), repeat each vertex as often as its deficiency to get the slot sequence
`s₁, …, s_ℓ`, and join `s_i` to `s_{i + ℓ/2}`.  A side `C` of a bridge of `H'` not containing the
root is a block of consecutive positions, both `C` and its complement contain a slot
(Lemma 3.3, a hypothesis here), and an arc of the circle `1, …, ℓ` that is neither empty nor
everything contains a position whose antipode lies outside it (`circle_arc`).
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

/-! ## Lists -/

/-- The entry at position `p` of a list (`0` past the end). -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: s, p + 1 => nth s p

theorem nth_append_left : ∀ (a b : List ℕ) (p : ℕ), p < a.length → nth (a ++ b) p = nth a p
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, p + 1, h => by
    simp only [List.cons_append, nth]
    exact nth_append_left a b p (by simpa using h)

theorem nth_append_right : ∀ (a b : List ℕ) (p : ℕ), a.length ≤ p →
    nth (a ++ b) p = nth b (p - a.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => by simp at h
  | _ :: a, b, p + 1, h => by
    simp only [List.cons_append, nth, List.length_cons]
    rw [nth_append_right a b p (by simp at h; omega)]
    congr 1
    omega

theorem nth_mem : ∀ (s : List ℕ) (p : ℕ), p < s.length → nth s p ∈ s
  | [], _, h => by simp at h
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: s, p + 1, h => List.mem_cons_of_mem _ (nth_mem s p (by simpa using h))

theorem card_filter_nth : ∀ (s : List ℕ) (v : ℕ),
    ((range s.length).filter fun p ↦ nth s p = v).card = s.count v
  | [], _ => by simp
  | x :: s, v => by
    rw [List.length_cons, Finset.card_filter, Finset.sum_range_succ', List.count_cons,
      ← card_filter_nth s v, Finset.card_filter]
    simp only [nth]
    congr 1
    by_cases h : x = v
    · simp [h]
    · simp [h]

/-! ## The circle -/

/-- **The arc argument.**  On the circle of positions `0, …, 2m − 1`, where `p` and `p + m` are
antipodal, an arc `[α, β)` that is neither empty nor everything contains a position whose
antipode lies outside it. -/
theorem circle_arc {m α β : ℕ} (hm : 0 < m) (hαβ : α < β) (hβ : β ≤ 2 * m) (hne : β - α < 2 * m) :
    ∃ j < m, ¬ ((α ≤ j ∧ j < β) ↔ (α ≤ j + m ∧ j + m < β)) := by
  by_cases h : β - α ≤ m
  · by_cases hα : α < m
    · exact ⟨α, hα, by omega⟩
    · exact ⟨α - m, by omega, by omega⟩
  · by_cases hα : 0 < α
    · exact ⟨α - 1, by omega, by omega⟩
    · exact ⟨β - m, by omega, by omega⟩

/-! ## Closures -/

variable {H : FinGraph}

/-- The graph `H` together with the added edges `A`, whose ends are given by `en`. -/
def clos (H : FinGraph) (A : Finset ℕ) (en : ℕ → Fin 2 → ℕ) : FinGraph where
  Vs := H.Vs
  Es := H.Es ∪ A
  ends e i := if e ∈ A then en e i else H.ends e i

@[simp] theorem clos_Vs (A : Finset ℕ) (en : ℕ → Fin 2 → ℕ) : (clos H A en).Vs = H.Vs := rfl
@[simp] theorem clos_Es (A : Finset ℕ) (en : ℕ → Fin 2 → ℕ) : (clos H A en).Es = H.Es ∪ A := rfl

theorem clos_ends_A {A : Finset ℕ} {en : ℕ → Fin 2 → ℕ} {a : ℕ} (ha : a ∈ A) (i : Fin 2) :
    (clos H A en).ends a i = en a i := ite_eq_left ha

theorem clos_ends_H {A : Finset ℕ} {en : ℕ → Fin 2 → ℕ} (hdisj : Disjoint H.Es A) {e : ℕ}
    (he : e ∈ H.Es) (i : Fin 2) : (clos H A en).ends e i = H.ends e i :=
  ite_eq_right (Finset.disjoint_left.mp hdisj he)

/-- The deficiency `3 − deg v`. -/
def dfc (H : FinGraph) (v : ℕ) : ℕ := 3 - H.deg v

/-- `en` makes `clos H A en` a closure of `H`. -/
structure IsClosure (H : FinGraph) (A : Finset ℕ) (en : ℕ → Fin 2 → ℕ) : Prop where
  mem : ∀ a ∈ A, ∀ i, en a i ∈ H.Vs
  noloop : ∀ a ∈ A, en a 0 ≠ en a 1
  cubic : (clos H A en).IsCubic

/-- The hypotheses on `H'` used in Lemmas 3.3–3.5 and in the proof of Proposition 3.2:
`H'` is a connected simple graph of maximum degree at most three, no vertex has deficiency
three, `z` is a leaf, every side of a bridge contains a vertex of positive deficiency
(Lemma 3.3), and the total deficiency `ℓ` is even and at least four. -/
structure CloseHyp (H : FinGraph) (z : ℕ) : Prop where
  closed : H.IsClosed
  simple : IsSimple H
  conn : InducedConnected H H.Vs
  deg_le : ∀ v ∈ H.Vs, H.deg v ≤ 3
  deg_pos : ∀ v ∈ H.Vs, 1 ≤ H.deg v
  hz : z ∈ H.Vs
  deg_z : H.deg z = 1
  bridge_def : ∀ Y ⊆ H.Vs, (H.bd Y).card = 1 → ∃ v ∈ Y, H.deg v < 3
  even : Even (∑ v ∈ H.Vs, dfc H v)
  four_le : 4 ≤ ∑ v ∈ H.Vs, dfc H v

theorem edgesIn_Vs_of_closed (hcl : H.IsClosed) : H.edgesIn H.Vs = H.Es := by
  ext e
  rw [mem_edgesIn]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hcl e h⟩⟩

theorem bdIn_Vs_of_closed (hcl : H.IsClosed) (Y : Finset ℕ) : bdIn H H.Vs Y = H.bd Y := by
  ext e
  rw [mem_bdIn, edgesIn_Vs_of_closed hcl, mem_bd]
  rfl

/-- In a connected graph only `∅` and `V` have no boundary. -/
theorem bd_nonempty_of_conn (hc : InducedConnected H H.Vs) {Y : Finset ℕ}
    (hY : Y ⊆ H.Vs) (hne : Y.Nonempty) (hYV : Y ≠ H.Vs) : (H.bd Y).Nonempty := by
  obtain ⟨e, he, hce⟩ := hc.2 Y hY hne hYV
  refine ⟨e, ?_⟩
  rw [mem_bd]
  exact ⟨(mem_edgesIn.mp he).1, hce⟩

/-! ## Slots -/

/-- The slot sequence of a list of vertices: each vertex repeated as often as its deficiency. -/
def slots (H : FinGraph) (L : List ℕ) : List ℕ := L.flatMap fun v ↦ List.replicate (dfc H v) v

theorem slots_append (L₁ L₂ : List ℕ) : slots H (L₁ ++ L₂) = slots H L₁ ++ slots H L₂ :=
  List.flatMap_append

theorem mem_slots {L : List ℕ} {x : ℕ} (hx : x ∈ slots H L) : x ∈ L := by
  unfold slots at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨v, hv, hxv⟩ := hx
  rw [List.eq_of_mem_replicate hxv]
  exact hv

theorem count_slots {L : List ℕ} (hL : L.Nodup) {v : ℕ} (hv : v ∈ L) :
    (slots H L).count v = dfc H v := by
  induction L with
  | nil => simp at hv
  | cons a L ih =>
    obtain ⟨haL, hLnd⟩ := List.nodup_cons.mp hL
    have hsl : slots H (a :: L) = List.replicate (dfc H a) a ++ slots H L := by simp [slots]
    rw [hsl, List.count_append, List.count_replicate]
    by_cases hva : v = a
    · subst hva
      have : (slots H L).count v = 0 := List.count_eq_zero.mpr (fun h ↦ haL (mem_slots h))
      simp [this]
    · have hvL : v ∈ L := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h hva
        · exact h
      rw [ih hLnd hvL]
      have : (a == v) = false := by simp [Ne.symm hva]
      simp [this]

theorem length_slots_pos {L : List ℕ} (hL : L.Nodup) {v : ℕ} (hv : v ∈ L) (hd : 0 < dfc H v) :
    0 < (slots H L).length := by
  have h := count_slots hL hv (H := H)
  have : v ∈ slots H L := by
    rw [← List.count_pos_iff]; omega
  exact List.length_pos_of_mem this

theorem length_slots (L : List ℕ) : (slots H L).length = (L.map (dfc H)).sum := by
  unfold slots
  rw [List.length_flatMap]
  simp

/-! ## Lemma 3.4 -/

/-- The added edges of the closure of Lemma 3.4: the `j`-th added edge `lab j` joins the slots at
positions `j` and `j + ℓ/2`. -/
def dfsEnds (s : List ℕ) (m : ℕ) (unlab : ℕ → ℕ) (a : ℕ) (i : Fin 2) : ℕ :=
  if i = 0 then nth s (unlab a) else nth s (unlab a + m)

theorem degIn_add_A {A : Finset ℕ} {en : ℕ → Fin 2 → ℕ} (hdisj : Disjoint H.Es A) (v : ℕ) :
    (clos H A en).deg v = H.deg v +
      ((A ×ˢ (univ : Finset (Fin 2))).filter fun h ↦ en h.1 h.2 = v).card := by
  unfold deg
  rw [clos_Es, degIn_union_of_disjoint hdisj]
  congr 1
  · unfold degIn halfEdgesIn
    congr 1
    apply Finset.filter_congr
    intro h hh
    rw [mem_product] at hh
    rw [clos_ends_H hdisj hh.1]
  · unfold degIn halfEdgesIn
    congr 1
    apply Finset.filter_congr
    intro h hh
    rw [mem_product] at hh
    rw [clos_ends_A hh.1]

/-- **Lemma 3.4.**  The graph `H` has a bridgeless closure (with any prescribed set of `ℓ/2`
labels for the added edges). -/
theorem exists_bridgeless_closure {z : ℕ} (hH : CloseHyp H z) {lab unlab : ℕ → ℕ}
    (hlu : ∀ i, unlab (lab i) = i) (hlab : ∀ i, lab i ∉ H.Es) :
    ∃ en, IsClosure H ((range ((∑ v ∈ H.Vs, dfc H v) / 2)).image lab) en ∧
      Bridgeless (clos H ((range ((∑ v ∈ H.Vs, dfc H v) / 2)).image lab) en) := by
  set ℓ := ∑ v ∈ H.Vs, dfc H v with hℓ
  set m := ℓ / 2 with hm
  have hℓm : ℓ = 2 * m := by
    obtain ⟨k, hk⟩ := hH.even; omega
  have hm2 : 2 ≤ m := by have := hH.four_le; omega
  set A := (range m).image lab with hA
  have hdisj : Disjoint H.Es A := by
    rw [Finset.disjoint_left]
    intro e he heA
    obtain ⟨j, -, rfl⟩ := mem_image.mp heA
    exact hlab j he
  have hlabA : ∀ a ∈ A, lab (unlab a) = a ∧ unlab a < m := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    rw [hlu]
    exact ⟨rfl, mem_range.mp hj⟩
  -- the depth-first order from `z`
  obtain ⟨L', hnd, hmem, hcontig⟩ :=
    exists_dfs_order (H := H) H.Vs.card H.Vs rfl z hH.hz hH.conn
  set L := z :: L' with hL
  set s := slots H L with hs
  have hslen : s.length = ℓ := by
    rw [hs, length_slots, hℓ, ← List.sum_toFinset _ hnd]
    congr 1
    ext x; rw [List.mem_toFinset]; exact hmem x
  have hsV : ∀ p < ℓ, nth s p ∈ H.Vs := by
    intro p hp
    exact (hmem _).mp (mem_slots (nth_mem s p (by omega)))
  set en := dfsEnds s m unlab with hen
  have hen0 : ∀ a, en a 0 = nth s (unlab a) := fun a ↦ by simp [hen, dfsEnds]
  have hen1 : ∀ a, en a 1 = nth s (unlab a + m) := fun a ↦ by simp [hen, dfsEnds]
  -- positions of a vertex: a block of length `dfc v ≤ 2`
  have hblock : ∀ v ∈ H.Vs, ∃ α, ∀ p < ℓ, nth s p = v → α ≤ p ∧ p < α + dfc H v := by
    intro v hv
    obtain ⟨L₁, L₃, hsplit⟩ := List.append_of_mem ((hmem v).mpr hv)
    have hnd' := hnd
    rw [hsplit] at hnd'
    have hv1 : v ∉ L₁ := by
      intro h
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 v h v (by simp) rfl
    have hv3 : v ∉ L₃ := by
      intro h
      have := (List.nodup_append.mp hnd').2.1
      rw [List.nodup_cons] at this
      exact this.1 h
    have hs' : s = slots H L₁ ++ List.replicate (dfc H v) v ++ slots H L₃ := by
      rw [hs, hsplit, slots_append, ← List.singleton_append, slots_append]
      simp [slots]
    refine ⟨(slots H L₁).length, fun p hp hpv ↦ ?_⟩
    have hlen : s.length = (slots H L₁).length + dfc H v + (slots H L₃).length := by
      rw [hs']; simp; omega
    by_contra hcon
    rw [not_and_or, not_le, not_lt] at hcon
    rcases hcon with h | h
    · rw [hs', List.append_assoc, nth_append_left _ _ _ h] at hpv
      exact hv1 (mem_slots (hpv ▸ nth_mem _ _ h))
    · rw [hs', nth_append_right _ _ _ (by simp; omega)] at hpv
      have hp3 : p - (slots H L₁ ++ List.replicate (dfc H v) v).length < (slots H L₃).length := by
        simp; omega
      exact hv3 (mem_slots (hpv ▸ nth_mem _ _ hp3))
  have hdfc2 : ∀ v ∈ H.Vs, dfc H v ≤ 2 := by
    intro v hv; have := hH.deg_pos v hv; unfold dfc; omega
  refine ⟨en, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- added edges end at vertices
    intro a ha i
    obtain ⟨-, hlt⟩ := hlabA a ha
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [hen0]; exact hsV _ (by omega)
    · rw [hen1]; exact hsV _ (by omega)
  · -- no loops
    intro a ha heq
    obtain ⟨-, hlt⟩ := hlabA a ha
    rw [hen0, hen1] at heq
    have hv := hsV _ (show unlab a < ℓ by omega)
    obtain ⟨α, hα⟩ := hblock _ hv
    have h1 := hα (unlab a) (by omega) rfl
    have h2 := hα (unlab a + m) (by omega) heq.symm
    have := hdfc2 _ hv
    omega
  · -- the closure is cubic
    intro v hv
    rw [degIn_add_A hdisj]
    have hcount : ((A ×ˢ (univ : Finset (Fin 2))).filter fun h ↦ en h.1 h.2 = v).card =
        ((range ℓ).filter fun p ↦ nth s p = v).card := by
      apply Finset.card_bij (fun h _ ↦ if h.2 = 0 then unlab h.1 else unlab h.1 + m)
      · intro h hh
        rw [mem_filter, mem_product] at hh
        obtain ⟨⟨ha, -⟩, hv'⟩ := hh
        obtain ⟨-, hlt⟩ := hlabA _ ha
        rw [mem_filter, mem_range]
        by_cases h2 : h.2 = 0
        · rw [ite_eq_left h2]
          rw [h2, hen0] at hv'
          exact ⟨by omega, hv'⟩
        · rw [ite_eq_right h2]
          have : h.2 = 1 := by omega
          rw [this, hen1] at hv'
          exact ⟨by omega, hv'⟩
      · intro h₁ hh₁ h₂ hh₂ heq
        rw [mem_filter, mem_product] at hh₁ hh₂
        obtain ⟨l₁, hl₁⟩ := hlabA _ hh₁.1.1
        obtain ⟨l₂, hl₂⟩ := hlabA _ hh₂.1.1
        obtain ⟨a₁, i₁⟩ := h₁
        obtain ⟨a₂, i₂⟩ := h₂
        simp only at heq l₁ l₂ hl₁ hl₂
        have hi₁ : i₁ = 0 ∨ i₁ = 1 := by omega
        have hi₂ : i₂ = 0 ∨ i₂ = 1 := by omega
        rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl <;> simp at heq
        · rw [← l₁, ← l₂, heq]
        · omega
        · omega
        · rw [← l₁, ← l₂, heq]
      · intro p hp
        rw [mem_filter, mem_range] at hp
        by_cases hpm : p < m
        · refine ⟨(lab p, 0), ?_, ?_⟩
          · rw [mem_filter, mem_product, hen0, hlu]
            exact ⟨⟨mem_image.mpr ⟨p, mem_range.mpr hpm, rfl⟩, mem_univ _⟩, hp.2⟩
          · simp [hlu]
        · refine ⟨(lab (p - m), 1), ?_, ?_⟩
          · rw [mem_filter, mem_product, hen1, hlu]
            refine ⟨⟨mem_image.mpr ⟨p - m, mem_range.mpr (by omega), rfl⟩, mem_univ _⟩, ?_⟩
            rw [Nat.sub_add_cancel (by omega)]; exact hp.2
          · simp [hlu]; omega
    rw [hcount, ← hslen, card_filter_nth, count_slots hnd ((hmem v).mpr hv)]
    have := hH.deg_le v hv
    unfold dfc; omega
  · -- bridgeless
    intro Y hY hcard
    set J := clos H A en with hJ
    have hJbd : J.bd Y = H.bd Y ∪ A.filter fun a ↦ ¬ (en a 0 ∈ Y ↔ en a 1 ∈ Y) := by
      ext e
      simp only [mem_bd, hJ, clos_Es, mem_union, mem_filter]
      constructor
      · rintro ⟨he | he, hc⟩
        · left; rw [clos_ends_H hdisj he, clos_ends_H hdisj he] at hc; exact ⟨he, hc⟩
        · right; rw [clos_ends_A he, clos_ends_A he] at hc; exact ⟨he, hc⟩
      · rintro (⟨he, hc⟩ | ⟨he, hc⟩)
        · refine ⟨Or.inl he, ?_⟩; rw [clos_ends_H hdisj he, clos_ends_H hdisj he]; exact hc
        · refine ⟨Or.inr he, ?_⟩; rw [clos_ends_A he, clos_ends_A he]; exact hc
    have hdisj2 : Disjoint (H.bd Y) (A.filter fun a ↦ ¬ (en a 0 ∈ Y ↔ en a 1 ∈ Y)) :=
      Finset.disjoint_of_subset_left (bd_subset Y)
        (Finset.disjoint_of_subset_right (filter_subset _ _) hdisj)
    rw [hJbd, Finset.card_union_of_disjoint hdisj2] at hcard
    by_cases hHb : (H.bd Y).card = 0
    · -- `Y` is `∅` or `V`: nothing crosses
      rw [Finset.card_eq_zero] at hHb
      have htriv : Y = ∅ ∨ Y = H.Vs := by
        by_contra hcon
        push Not at hcon
        have := bd_nonempty_of_conn hH.conn hY hcon.1 hcon.2
        rw [hHb] at this; exact Finset.not_nonempty_empty this
      have hA0 : (A.filter fun a ↦ ¬ (en a 0 ∈ Y ↔ en a 1 ∈ Y)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha
        rcases htriv with rfl | rfl
        · simp
        · obtain ⟨-, hlt⟩ := hlabA a ha
          have h0 : en a 0 ∈ H.Vs := by rw [hen0]; exact hsV _ (by omega)
          have h1 : en a 1 ∈ H.Vs := by rw [hen1]; exact hsV _ (by omega)
          simp [h0, h1]
      rw [hHb, hA0] at hcard; simp at hcard
    · have hb1 : (H.bd Y).card = 1 := by omega
      have hA0 : (A.filter fun a ↦ ¬ (en a 0 ∈ Y ↔ en a 1 ∈ Y)).card = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hA0
      -- the side `C` of the bridge avoiding the root `z`
      set C := if z ∈ Y then H.Vs \ Y else Y with hC
      have hCV : C ⊆ H.Vs := by rw [hC]; split_ifs; exacts [sdiff_subset, hY]
      have hzC : z ∉ C := by rw [hC]; split_ifs with h <;> simp [h]
      have hbdC : (H.bd C).card = 1 := by
        rw [hC]; split_ifs
        · rw [bd_compl hH.closed]; exact hb1
        · exact hb1
      have hbdC' : (H.bd (H.Vs \ C)).card = 1 := by rw [bd_compl hH.closed]; exact hbdC
      have hcross : ∀ x y : ℕ, x ∈ H.Vs → y ∈ H.Vs → ¬ (x ∈ C ↔ y ∈ C) → ¬ (x ∈ Y ↔ y ∈ Y) := by
        intro x y hx hy hxy
        rw [hC] at hxy
        split_ifs at hxy
        · simp only [mem_sdiff] at hxy; tauto
        · exact hxy
      obtain ⟨L₁, L₂, L₃, hsplit, hL₂⟩ :=
        hcontig C hCV hzC (by rw [bdIn_Vs_of_closed hH.closed]; exact hbdC)
      obtain ⟨v, hvC, hvd⟩ := hH.bridge_def C hCV hbdC
      obtain ⟨v', hv'C, hv'd⟩ := hH.bridge_def (H.Vs \ C) sdiff_subset hbdC'
      have hnd' := hnd
      rw [hsplit] at hnd'
      have hnd12 := List.nodup_append.mp (List.nodup_append.mp hnd').1
      have hnd3 := List.nodup_append.mp hnd'
      have hnotC1 : ∀ x ∈ L₁, x ∉ C := fun x hx hxC ↦ hnd12.2.2 x hx x ((hL₂ x).mpr hxC) rfl
      have hnotC3 : ∀ x ∈ L₃, x ∉ C := by
        intro x hx hxC
        exact hnd3.2.2 x (List.mem_append_right _ ((hL₂ x).mpr hxC)) x hx rfl
      have hs' : s = slots H L₁ ++ slots H L₂ ++ slots H L₃ := by
        rw [hs, hsplit, slots_append, slots_append]
      obtain ⟨la, hla⟩ : ∃ la, (slots H L₁).length = la := ⟨_, rfl⟩
      obtain ⟨lb, hlb⟩ : ∃ lb, (slots H L₂).length = lb := ⟨_, rfl⟩
      obtain ⟨lc, hlc⟩ : ∃ lc, (slots H L₃).length = lc := ⟨_, rfl⟩
      have hlen : ℓ = la + lb + lc := by
        rw [← hslen, hs', List.length_append, List.length_append, hla, hlb, hlc]
      have hpos : ∀ p < ℓ, (nth s p ∈ C ↔ la ≤ p ∧ p < la + lb) := by
        intro p hp
        by_cases h1 : p < la
        · rw [hs', List.append_assoc, nth_append_left (slots H L₁) _ p (by omega)]
          have := hnotC1 _ (mem_slots (nth_mem (slots H L₁) p (by omega)))
          simp only [this, false_iff, not_and, not_lt]; omega
        · by_cases h2 : p < la + lb
          · rw [hs', List.append_assoc, nth_append_right (slots H L₁) _ p (by omega),
              nth_append_left (slots H L₂) _ _ (by omega)]
            have := (hL₂ _).mp (mem_slots (nth_mem (slots H L₂) (p - (slots H L₁).length)
              (by omega)))
            simp only [this, true_iff]; omega
          · rw [hs', nth_append_right (slots H L₁ ++ slots H L₂) _ p
              (by rw [List.length_append]; omega)]
            have hp3 : p - (slots H L₁ ++ slots H L₂).length < (slots H L₃).length := by
              rw [List.length_append]; omega
            have := hnotC3 _ (mem_slots (nth_mem _ _ hp3))
            simp only [this, false_iff, not_and, not_lt]; omega
      have hαβ : 0 < lb := by
        have hvL : v ∈ L₂ := (hL₂ v).mpr hvC
        have := length_slots_pos (H := H) (hnd12.2.1) hvL (by unfold dfc; omega)
        omega
      have hβℓ : 0 < la + lc := by
        obtain ⟨hv'V, hv'C'⟩ := mem_sdiff.mp hv'C
        have hv'L := (hmem v').mpr hv'V
        rw [hsplit, List.mem_append, List.mem_append] at hv'L
        rcases hv'L with (h | h) | h
        · have := length_slots_pos (H := H) hnd12.1 h (by unfold dfc; omega)
          omega
        · exact absurd ((hL₂ v').mp h) hv'C'
        · have := length_slots_pos (H := H) hnd3.2.1 h (by unfold dfc; omega)
          omega
      obtain ⟨j, hjm, hj⟩ := circle_arc (m := m) (α := la) (β := la + lb) (by omega) (by omega)
        (by omega) (by omega)
      have hjA : lab j ∈ A := mem_image.mpr ⟨j, mem_range.mpr hjm, rfl⟩
      apply hA0 hjA
      rw [hen0, hen1, hlu]
      apply hcross _ _ (hsV _ (by omega)) (hsV _ (by omega))
      rw [hpos _ (by omega), hpos _ (by omega)]
      exact hj

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
