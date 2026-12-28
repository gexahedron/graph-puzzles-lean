module

public import GraphPuzzles.FrankNonStrong.PreKempe
public import GraphPuzzles.FrankNonStrong.PreBasic

@[expose] public section

/-!
# Critical edges

`criticalEdge`: Lemma 2.11.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-! ### Part (i) -/

theorem incidence_joins {e : E} {a b : V} (h : G.Joins e a b) (x : V) :
    G.edgeIncidence x e = (if a = x then 1 else 0) + if b = x then 1 else 0 := by
  unfold edgeIncidence
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  exact add_comm _ _

/-- The ends of an edge have no common neighbour. -/
theorem no_triangle (hG : IsSnark G) {e f g : E} {u v x : V} (he : G.Joins e u v)
    (hf : G.Joins f u x) (hg : G.Joins g v x) (hfe : f ≠ e) (hge : g ≠ e) : False := by
  have huv := joins_ne hG.simple.loopless he
  have hux := joins_ne hG.simple.loopless hf
  have hfg : f ≠ g := by
    rintro rfl
    rcases (atVertex_joins_iff hg).1 (atVertex_of_joins hf) with h | h
    · exact huv h
    · exact hux h
  have hev : G.IsEvenEdgeSet {e, f, g} := by
    intro y
    rw [Finset.sum_insert (by simp [hfe.symm, hge.symm]), Finset.sum_pair hfg,
      incidence_joins he, incidence_joins hf, incidence_joins hg]
    have key : ∀ a b c : F₂, a + b + (a + c + (b + c)) = 0 := by decide
    exact key _ _ _
  have hin : ∀ {h : E} {a b : V}, G.Joins h a b → a ∈ ({u, v, x} : Finset V) →
      b ∈ ({u, v, x} : Finset V) → Inside G {u, v, x} h := by
    rintro h a b (⟨h0, h1⟩ | ⟨h0, h1⟩) ha hb
    · exact ⟨h0 ▸ ha, h1 ▸ hb⟩
    · exact ⟨h0 ▸ hb, h1 ▸ ha⟩
  have hcyc : HasCycle G {u, v, x} := by
    refine ⟨{e, f, g}, ⟨e, by simp⟩, Finset.subset_univ _, hev, fun h hh ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact hin he (by simp) (by simp)
    · exact hin hf (by simp) (by simp)
    · exact hin hg (by simp) (by simp)
  have h5 := girth_le hG.girth hcyc
  have := Finset.card_le_three (a := u) (b := v) (c := x)
  omega

theorem EdgeNbhd.symm' {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) : EdgeNbhd G e v u r s p q eR eS eP eQ :=
  ⟨joins_symm h.mid, h.vr, h.vs, h.up, h.uq, h.neR, h.neS, h.neP, h.neQ, h.neRS, h.nePQ⟩

theorem star_of_nbhd (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) (f : E) :
    AtVertex G f u ↔ f = e ∨ f = eP ∨ f = eQ := by
  have h1 : ({e, eP, eQ} : Finset E) = star G u := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_star]
      rcases hx with rfl | rfl | rfl
      · exact atVertex_of_joins h.mid
      · exact atVertex_of_joins h.up
      · exact atVertex_of_joins h.uq
    · rw [star_card h3 hl, Finset.card_eq_three.2 ⟨e, eP, eQ, h.neP.symm, h.neQ.symm, h.nePQ, rfl⟩]
  rw [← mem_star, ← h1]
  simp

theorem crosses_joins {S : Finset V} {e : E} {a b : V} (h : G.Joins e a b) :
    Crosses G S e ↔ (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) := by
  unfold Crosses
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  tauto

/-- The six vertices around an edge of a snark are different. -/
theorem nbhd_vertices (hG : IsSnark G) {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) : [u, v, p, q, r, s].Nodup := by
  have hl := hG.simple.loopless
  have h1 := joins_ne hl h.mid
  have h2 := joins_ne hl h.up
  have h3 := joins_ne hl h.uq
  have h4 := joins_ne hl h.vr
  have h5 := joins_ne hl h.vs
  have h6 : v ≠ p := by
    rintro rfl
    exact h.neP (edge_unique hG.simple h.up h.mid)
  have h7 : v ≠ q := by
    rintro rfl
    exact h.neQ (edge_unique hG.simple h.uq h.mid)
  have h8 : u ≠ r := by
    rintro rfl
    exact h.neR (edge_unique hG.simple h.vr (joins_symm h.mid))
  have h9 : u ≠ s := by
    rintro rfl
    exact h.neS (edge_unique hG.simple h.vs (joins_symm h.mid))
  have h10 : p ≠ q := by
    rintro rfl
    exact h.nePQ (edge_unique hG.simple h.up h.uq)
  have h11 : r ≠ s := by
    rintro rfl
    exact h.neRS (edge_unique hG.simple h.vr h.vs)
  have h12 : p ≠ r := by
    rintro rfl
    exact no_triangle hG h.mid h.up h.vr h.neP h.neR
  have h13 : p ≠ s := by
    rintro rfl
    exact no_triangle hG h.mid h.up h.vs h.neP h.neS
  have h14 : q ≠ r := by
    rintro rfl
    exact no_triangle hG h.mid h.uq h.vr h.neQ h.neR
  have h15 : q ≠ s := by
    rintro rfl
    exact no_triangle hG h.mid h.uq h.vs h.neQ h.neS
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem nbhd_facts (hG : IsSnark G) {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) :
    [e, eP, eQ, eR, eS].Nodup ∧ ports G ({u, v} : Finset V)ᶜ = {eP, eQ, eR, eS} := by
  have hv := nbhd_vertices hG h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hv
  obtain ⟨⟨huv, hup, huq, hur, hus⟩, ⟨hvp, hvq, hvr, hvs⟩, -⟩ := hv
  have apart : ∀ {f g : E} {x y : V}, G.Joins f u x → G.Joins g v y → v ≠ x → f ≠ g := by
    rintro f g x y hf hg hx rfl
    rcases (atVertex_joins_iff hf).1 (atVertex_of_joins hg) with h' | h'
    · exact huv h'.symm
    · exact hx h'
  refine ⟨?_, ?_⟩
  · simp [h.neP.symm, h.neQ.symm, h.neR.symm, h.neS.symm, h.nePQ, h.neRS,
      apart h.up h.vr hvp, apart h.up h.vs hvp, apart h.uq h.vr hvq, apart h.uq h.vs hvq]
  · rw [ShoreFlow.ports_compl]
    ext f
    rw [ShoreFlow.mem_ports]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf
      have hfe : f ≠ e := by
        rintro rfl
        rw [crosses_joins h.mid] at hf
        simp at hf
      have hm : Meets G {u, v} f := meets_of_port (ShoreFlow.mem_ports.2 hf)
      obtain ⟨x, hx, hfx⟩ := meets_iff.1 hm
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have := (star_of_nbhd hG.cubic hG.simple.loopless h f).1 hfx
        tauto
      · have := (star_of_nbhd hG.cubic hG.simple.loopless (EdgeNbhd.symm' h) f).1 hfx
        tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact (crosses_joins h.up).2 (.inl (by simp [Ne.symm hup, Ne.symm hvp]))
      · exact (crosses_joins h.uq).2 (.inl (by simp [Ne.symm huq, Ne.symm hvq]))
      · exact (crosses_joins h.vr).2 (.inl (by simp [Ne.symm hur, Ne.symm hvr]))
      · exact (crosses_joins h.vs).2 (.inl (by simp [Ne.symm hus, Ne.symm hvs]))

/-! ### Part (ii) -/

theorem parity_cases : ∀ x y z w : Fin 3,
    (∀ a, ((if x = a then 1 else 0) + ((if y = a then 1 else 0) + ((if z = a then 1 else 0) +
      if w = a then 1 else 0))) % 2 = 0) →
    (x = y → z = w) ∧ (x ≠ y → z ≠ w ∧ (z = x ∨ z = y) ∧ (w = x ∨ w = y)) := by decide

theorem third : ∀ x y : Fin 3, ∃ t, t ≠ x ∧ t ≠ y := by decide

/-- Part (ii), for every colouring; criticality is not used. -/
theorem pair_colours (hG : IsSnark G) {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) {c : E → Fin 3}
    (hc : IsShoreColouring G ({u, v} : Finset V)ᶜ c) : c eP = c eQ ∧ c eR = c eS := by
  obtain ⟨hnd, hports⟩ := nbhd_facts hG h
  have huv := joins_ne hG.simple.loopless h.mid
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := hnd
  have hcard : (({u, v} : Finset V)ᶜ).card % 2 = 0 := by
    have h0 := Finset.card_add_card_compl ({u, v} : Finset V)
    have h1 := Nat.even_iff.1 (even_order hG.cubic)
    rw [Finset.card_pair huv] at h0
    omega
  have hpar := parity_cases (c eP) (c eQ) (c eR) (c eS) fun a ↦ by
    have h0 := parity V E G _ c hG.cubic hG.simple hc a
    rw [hports, hcard, Finset.card_filter, Finset.sum_insert (by simp [h5, h6, h7]),
      Finset.sum_insert (by simp [h8, h9]), Finset.sum_pair h10] at h0
    exact h0
  suffices hPQ : c eP = c eQ from ⟨hPQ, hpar.1 hPQ⟩
  by_contra hne
  obtain ⟨hRS, hR, hS⟩ := hpar.2 hne
  obtain ⟨t, htP, htQ⟩ := third (c eP) (c eQ)
  have htR : t ≠ c eR := by rcases hR with h | h <;> rw [h] <;> assumption
  have htS : t ≠ c eS := by rcases hS with h | h <;> rw [h] <;> assumption
  -- three edges with different colours
  have at3 : ∀ {f g : E} (x y : E), x ≠ e → y ≠ e → c x ≠ c y → t ≠ c x → t ≠ c y → f ≠ g →
      (f = e ∨ f = x ∨ f = y) → (g = e ∨ g = x ∨ g = y) →
      (if f = e then t else c f) ≠ if g = e then t else c g := by
    rintro f g x y hx hy hxy htx hty hfg (rfl | rfl | rfl) (rfl | rfl | rfl)
    · exact absurd rfl hfg
    · simpa [hx] using htx
    · simpa [hy] using hty
    · simpa [hx] using htx.symm
    · exact absurd rfl hfg
    · simpa [hx, hy] using hxy
    · simpa [hy] using hty.symm
    · simpa [hx, hy] using hxy.symm
    · exact absurd rfl hfg
  refine hG.uncolourable ⟨fun f ↦ if f = e then t else c f, fun f g hfg i j hij ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = G.endAt f i := ⟨_, rfl⟩
  have hf : AtVertex G f x := ⟨i, hx.symm⟩
  have hg : AtVertex G g x := ⟨j, hij.symm.trans hx.symm⟩
  by_cases hxu : x = u
  · subst hxu
    exact at3 eP eQ h.neP h.neQ hne htP htQ hfg
      ((star_of_nbhd hG.cubic hG.simple.loopless h f).1 hf)
      ((star_of_nbhd hG.cubic hG.simple.loopless h g).1 hg)
  by_cases hxv : x = v
  · subst hxv
    exact at3 eR eS h.neR h.neS hRS htR htS hfg
      ((star_of_nbhd hG.cubic hG.simple.loopless (EdgeNbhd.symm' h) f).1 hf)
      ((star_of_nbhd hG.cubic hG.simple.loopless (EdgeNbhd.symm' h) g).1 hg)
  have hne : ∀ f, AtVertex G f x → f ≠ e := by
    rintro f hf rfl
    rcases (atVertex_joins_iff h.mid).1 hf with h' | h'
    · exact hxu h'
    · exact hxv h'
  simp only [hne f hf, hne g hg, ↓reduceIte]
  exact hc.1 x (by simp [hxu, hxv]) f g hfg hf hg

/-! ### Parts (iii) and (iv) -/

/-- Part (iii) at `u`. -/
theorem path_ends (hG : IsSnark G) {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) {c : E → Fin 3}
    (hc : IsShoreColouring G ({u, v} : Finset V)ᶜ c) {b : Fin 3} (hb : b ≠ c eP) :
    SameKempe G ({u, v} : Finset V)ᶜ c (c eP) b eP eQ := by
  obtain ⟨-, hports⟩ := nbhd_facts hG h
  have hP : eP ∈ ports G ({u, v} : Finset V)ᶜ := by
    rw [hports]
    simp
  by_contra hcon
  have h1 := (pair_colours hG h hc).1
  have h2 := (pair_colours hG h (switchAt_colouring (a := c eP) (b := b) hc eP)).1
  rw [switchAt_of_same .refl (meets_of_port hP), switchAt_of_not_same hcon,
    Equiv.swap_apply_left, ← h1] at h2
  exact hb h2

/-- Colours can be permuted. -/
theorem permute {S : Finset V} {c : E → Fin 3} (hc : IsShoreColouring G S c)
    (σ : Equiv.Perm (Fin 3)) :
    IsShoreColouring G S fun e ↦ if Meets G S e then σ (c e) else 0 := by
  refine ⟨fun v hv e f hne he hf ↦ ?_, fun e he ↦ by simp [he]⟩
  have h1 : Meets G S e := meets_iff.2 ⟨v, hv, he⟩
  have h2 : Meets G S f := meets_iff.2 ⟨v, hv, hf⟩
  simp only [h1, h2, ↓reduceIte]
  exact fun h ↦ hc.1 v hv e f hne he hf (σ.injective h)

theorem exists_perm {A B X Y : Fin 3} (hAB : A ≠ B) (hXY : X ≠ Y) :
    ∃ σ : Equiv.Perm (Fin 3), σ A = X ∧ σ B = Y := by
  refine ⟨(Equiv.swap A X).trans (Equiv.swap (Equiv.swap A X B) Y), ?_⟩
  revert A B X Y
  decide

/-- A colouring with four equal terminals and one with two different pairs. -/
theorem exists_two (hG : IsSnark G) {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (h : EdgeNbhd G e u v p q r s eP eQ eR eS) {c : E → Fin 3}
    (hc : IsShoreColouring G ({u, v} : Finset V)ᶜ c) :
    (∃ A, ∃ d, IsShoreColouring G ({u, v} : Finset V)ᶜ d ∧
      d eP = A ∧ d eQ = A ∧ d eR = A ∧ d eS = A) ∧
    ∃ A B, A ≠ B ∧ ∃ d, IsShoreColouring G ({u, v} : Finset V)ᶜ d ∧
      d eP = A ∧ d eQ = A ∧ d eR = B ∧ d eS = B := by
  obtain ⟨hnd, hports⟩ := nbhd_facts hG h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨-, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, -⟩ := hnd
  have hP : eP ∈ ports G ({u, v} : Finset V)ᶜ := by
    rw [hports]
    simp
  have hQ : eQ ∈ ports G ({u, v} : Finset V)ᶜ := by
    rw [hports]
    simp
  have hR : eR ∈ ports G ({u, v} : Finset V)ᶜ := by
    rw [hports]
    simp
  have hS : eS ∈ ports G ({u, v} : Finset V)ᶜ := by
    rw [hports]
    simp
  obtain ⟨h1, h2⟩ := pair_colours hG h hc
  -- the switch of the path from `p` to `q`
  have key : ∀ b, b ≠ c eP → ∃ d, IsShoreColouring G ({u, v} : Finset V)ᶜ d ∧
      d eP = b ∧ d eQ = b ∧ d eR = c eR ∧ d eS = c eS := by
    intro b hb
    have hPQ := path_ends hG h hc hb
    have hsw := ((kempe V E G _ c (c eP) b hG.cubic hG.simple hc hb.symm).2.2 eP).2.2.2 eQ hP hQ
      (Ne.symm h5) hPQ
    refine ⟨_, switchAt_colouring (a := c eP) (b := b) hc eP, ?_, ?_, ?_, ?_⟩
    · rw [hsw.1, Equiv.swap_apply_left]
    · rw [hsw.2.1, ← h1, Equiv.swap_apply_left]
    · exact hsw.2.2 eR hR (Ne.symm h6) (Ne.symm h8)
    · exact hsw.2.2 eS hS (Ne.symm h7) (Ne.symm h9)
  by_cases hPR : c eR = c eP
  · refine ⟨⟨c eP, c, hc, rfl, h1.symm, hPR, h2.symm.trans hPR⟩, ?_⟩
    obtain ⟨b, hb, -⟩ := third (c eP) (c eP)
    obtain ⟨d, hd, d1, d2, d3, d4⟩ := key b hb
    exact ⟨b, c eP, hb, d, hd, d1, d2, d3.trans hPR, d4.trans (h2.symm.trans hPR)⟩
  · refine ⟨?_, ⟨c eP, c eR, Ne.symm hPR, c, hc, rfl, h1.symm, rfl, h2.symm⟩⟩
    obtain ⟨d, hd, d1, d2, d3, d4⟩ := key (c eR) hPR
    exact ⟨c eR, d, hd, d1, d2, d3, d4.trans h2.symm⟩

theorem criticalEdge : CriticalEdgeStatement.{u, v} := by
  intro V E _ _ _ _ G hG e u v p q r s eP eQ eR eS h
  obtain ⟨hnd, hports⟩ := nbhd_facts hG h
  have hmeets : ∀ f ∈ ({eP, eQ, eR, eS} : Finset E), Meets G ({u, v} : Finset V)ᶜ f :=
    fun f hf ↦ meets_of_port (hports ▸ hf)
  have mP := hmeets eP (by simp)
  have mQ := hmeets eQ (by simp)
  have mR := hmeets eR (by simp)
  have mS := hmeets eS (by simp)
  refine ⟨⟨nbhd_vertices hG h, hnd, hports⟩, fun hcrit ↦ ⟨fun c hc ↦ ?_, fun X Y hXY ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := pair_colours hG h hc
    refine ⟨h1, h2, fun b hb ↦ path_ends hG h hc hb, fun b hb ↦ ?_⟩
    have hs : ({u, v} : Finset V) = {v, u} := Finset.pair_comm u v
    rw [hs] at hc ⊢
    exact path_ends hG (EdgeNbhd.symm' h) hc hb
  · have hcol := hcrit.2
    have hset : ({G.endAt e 0, G.endAt e 1} : Finset V) = {u, v} := by
      rcases h.mid with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
      exact Finset.pair_comm v u
    rw [hset] at hcol
    obtain ⟨c, hc⟩ := (colourRestrict V E G _ hG.cubic hG.simple).2.2.1 hcol
    obtain ⟨⟨A, d, hd, d1, d2, d3, d4⟩, A', B', hAB, d', hd', d1', d2', d3', d4'⟩ :=
      exists_two hG h hc
    refine ⟨⟨_, permute hd (Equiv.swap A X), ?_⟩, ?_⟩
    · simp only [mP, mQ, mR, mS, ↓reduceIte, d1, d2, d3, d4, Equiv.swap_apply_left, and_self]
    · obtain ⟨σ, hσ1, hσ2⟩ := exists_perm hAB hXY
      refine ⟨_, permute hd' σ, ?_⟩
      simp only [mP, mQ, mR, mS, ↓reduceIte, d1', d2', d3', d4', hσ1, hσ2, and_self]

end Pre
end FrankNonStrong
end GraphPuzzles
