module

public import GraphPuzzles.EvenCycles.AlgoCDC7

@[expose] public section

/-!
# Lemma 7.2, steps (ii)–(iv): cost

`cost_cdcFromTreesT_le`: the cost of `cdcFromTreesT` on a cubic graph with `n` vertices and `m`
edges is at most `4000 (n + m + 8)⁴`.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean GraphPuzzles

variable {n m : ℕ}

theorem getD_mem' {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem ends_lt (K : LoopMultigraph (Fin n) (Fin m)) (e : ℕ) (he : e < m) :
    ((encode K).getD e (0, 0)).1 < n ∧ ((encode K).getD e (0, 0)).2 < n :=
  encode_lt K _ (getD_mem' _ _ _ (by rwa [length_encode]))

theorem layerPairs_lt (K : LoopMultigraph (Fin n) (Fin m)) (L : ℕ) :
    ∀ p ∈ layerPairs (encode K) L, p.1 < n ∧ p.2 < n := by
  intro p hp
  unfold layerPairs at hp
  rw [List.mem_map] at hp
  obtain ⟨f, hf, rfl⟩ := hp
  rw [List.mem_filter, List.mem_range, length_encode] at hf
  exact ends_lt K f hf.1

theorem length_layerPairs_le (es : List (ℕ × ℕ)) (L : ℕ) : (layerPairs es L).length ≤ es.length := by
  unfold layerPairs
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem filter_range_lt (p : ℕ → Bool) (k : ℕ) : ∀ j ∈ (List.range k).filter p, j < k := by
  intro j hj; exact List.mem_range.mp (List.mem_filter.mp hj).1

theorem length_filter_range_le (p : ℕ → Bool) (k : ℕ) : ((List.range k).filter p).length ≤ k :=
  le_trans (List.length_filter_le _ _) (by simp)

section Bounds

variable (K : LoopMultigraph (Fin n) (Fin m))

theorem cost_compT_le (L : ℕ) (hL : L < 2 ^ m) (e : ℕ) (he : e < m) :
    (compT (encode K) n L (layerPairs (encode K) L) e).cost ≤ 30 * (n + m + 8) ^ 3 := by
  set W := n + m + 8 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hnW : n ≤ W := by omega
  have hmW : m ≤ W := by omega
  obtain ⟨h1, -⟩ := ends_lt K e he
  have hq := length_layerPairs_le (encode K) L
  rw [length_encode] at hq
  have hreach := cost_reachFromT_le (layerPairs (encode K) L) n _ h1 (layerPairs_lt K L)
  have hR : (reachFromT (layerPairs (encode K) L) n ((encode K).getD e (0, 0)).1).val < 2 ^ W := by
    rw [val_reachFromT]
    exact lt_of_lt_of_le (closureV_lt_of _ n n (layerPairs_lt K L) (Nat.pow_lt_pow_right (by omega) h1))
      (Nat.pow_le_pow_right (by omega) hnW)
  have bL := bitLen_le_of_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega) hmW)) hW1
  have bR := bitLen_le_of_lt_two_pow hR hW1
  have hfil := cost_tfilter_le (fun f => do
      let a ← ttest L f
      let q ← tget (encode K) f (0, 0)
      let b ← ttest (reachFromT (layerPairs (encode K) L) n ((encode K).getD e (0, 0)).1).val q.1
      pure (a && b)) (2 * W + m + 1) (List.range m) (by
    intro f _
    simp only [cost_bind, cost_ttest, cost_tget, cost_pure, length_encode]
    omega)
  rw [List.length_range] at hfil
  have hmask := cost_maskT_le ((List.range m).filter fun f =>
      (do
        let a ← ttest L f
        let q ← tget (encode K) f (0, 0)
        let b ← ttest (reachFromT (layerPairs (encode K) L) n ((encode K).getD e (0, 0)).1).val q.1
        pure (a && b) : Timed Bool).val) W hW1
    (fun j hj => lt_of_lt_of_le (filter_range_lt _ m j hj) hmW)
  have hml := length_filter_range_le (fun f =>
      (do
        let a ← ttest L f
        let q ← tget (encode K) f (0, 0)
        let b ← ttest (reachFromT (layerPairs (encode K) L) n ((encode K).getD e (0, 0)).1).val q.1
        pure (a && b) : Timed Bool).val) m
  unfold compT
  simp only [cost_bind, cost_tget, val_tget, cost_tlength, val_tlength, cost_trange, val_trange,
    val_tfilter, length_encode]
  have t1 : n * ((layerPairs (encode K) L).length * (8 * n + 1) + 1) ≤ W * (W * (8 * W + 1) + 1) :=
    Nat.mul_le_mul hnW (Nat.add_le_add_right (Nat.mul_le_mul (le_trans hq hmW) (by omega)) 1)
  have t2 : m * (2 * W + m + 1 + 1) ≤ W * (3 * W + 2) :=
    Nat.mul_le_mul hmW (by omega)
  have t3 : ((List.range m).filter fun f =>
      (do
        let a ← ttest L f
        let q ← tget (encode K) f (0, 0)
        let b ← ttest (reachFromT (layerPairs (encode K) L) n ((encode K).getD e (0, 0)).1).val q.1
        pure (a && b) : Timed Bool).val).length * (3 * W + 2) ≤ W * (3 * W + 2) :=
    Nat.mul_le_mul_right _ (le_trans hml hmW)
  have hWW : W ≤ W * W := Nat.le_mul_of_pos_right W (by omega)
  have hWWW : W * W ≤ W * W * W := Nat.le_mul_of_pos_right (W * W) (by omega)
  have hcube : W ^ 3 = W * W * W := by ring
  rw [hcube]
  nlinarith

theorem cost_isMinT_le (C e : ℕ) (hC : C < 2 ^ m) (he : e < m) :
    (isMinT C e).cost ≤ 4 * (n + m + 8) := by
  set W := n + m + 8 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hCW : C < 2 ^ W := lt_of_lt_of_le hC (Nat.pow_le_pow_right (by omega) (by omega))
  have b1 := bitLen_le_of_lt_two_pow hCW hW1
  have b2 := bitLen_le_of_lt_two_pow (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos e) one_pos)
    (Nat.pow_le_pow_right (by omega) (by omega : e ≤ W))) hW1
  have b3 := bitLen_le_of_lt_two_pow (lt_of_le_of_lt (Nat.and_le_left (m := 2 ^ e - 1)) hCW) hW1
  unfold isMinT
  simp only [cost_bind, cost_tfull, val_tfull, cost_tand, val_tand, cost_tisZero]
  omega

theorem cost_pairsT_le (L : ℕ) (hL : L < 2 ^ m) : (pairsT (encode K) L).cost ≤ 5 * (n + m + 8) ^ 2 := by
  set W := n + m + 8 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hmW : m ≤ W := by omega
  have bL := bitLen_le_of_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega) hmW)) hW1
  have hfil := cost_tfilter_le (fun f => ttest L f) W (List.range m) (by intro f _; simp; omega)
  rw [List.length_range] at hfil
  have hmap := cost_tmap_le (fun f => tget (encode K) f (0, 0)) (m + 1)
    ((List.range m).filter fun f => (ttest L f).val) (by intro f _; simp [length_encode])
  have hml := length_filter_range_le (fun f => (ttest L f).val) m
  unfold pairsT
  simp only [cost_bind, cost_tlength, val_tlength, cost_trange, val_trange, val_tfilter,
    length_encode]
  have t1 : m * (W + 1) ≤ W * (W + 1) := Nat.mul_le_mul_right _ hmW
  have t2 : ((List.range m).filter fun f => (ttest L f).val).length * (m + 1 + 1) ≤ W * (W + 2) :=
    Nat.mul_le_mul (le_trans hml hmW) (by omega)
  nlinarith

theorem cost_emitT_le (L : ℕ) (hL : L < 2 ^ m) : (emitT (encode K) n L).cost ≤ 80 * (n + m + 8) ^ 4 := by
  set W := n + m + 8 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hmW : m ≤ W := by omega
  have bL := bitLen_le_of_lt_two_pow (lt_of_lt_of_le hL (Nat.pow_le_pow_right (by omega) hmW)) hW1
  have hp := cost_pairsT_le K L hL
  rw [← hWdef] at hp
  have hfil := cost_tfilter_le (fun e => do
      let a ← ttest L e
      if a then (do let C ← compT (encode K) n L (layerPairs (encode K) L) e; isMinT C e)
      else pure false) (W + 30 * W ^ 3 + 4 * W) (List.range m) (by
    intro e he
    have he' : e < m := List.mem_range.mp he
    have hc := cost_compT_le K L hL e he'
    have hi := cost_isMinT_le (n := n) (compT (encode K) n L (layerPairs (encode K) L) e).val e
      (by rw [val_compT]; exact compV_lt K L e) he'
    rw [← hWdef] at hc hi
    simp only [cost_bind, cost_ttest]
    split
    · simp only [cost_bind]; omega
    · simp only [cost_pure]; omega)
  rw [List.length_range] at hfil
  set l := (List.range m).filter fun e => (do
      let a ← ttest L e
      if a then (do let C ← compT (encode K) n L (layerPairs (encode K) L) e; isMinT C e)
      else pure false : Timed Bool).val
  have hmap := cost_tmap_le (compT (encode K) n L (layerPairs (encode K) L)) (30 * W ^ 3) l
    (fun e he => by rw [hWdef]; exact cost_compT_le K L hL e (filter_range_lt _ m e he))
  have hml : l.length ≤ m := length_filter_range_le _ m
  unfold emitT
  simp only [cost_bind, val_pairsT, cost_tlength, val_tlength, cost_trange, val_trange,
    val_tfilter, length_encode]
  have t1 : m * (W + 30 * W ^ 3 + 4 * W + 1) ≤ W * (W + 30 * W ^ 3 + 4 * W + 1) :=
    Nat.mul_le_mul_right _ hmW
  have t2 : l.length * (30 * W ^ 3 + 1) ≤ W * (30 * W ^ 3 + 1) :=
    Nat.mul_le_mul_right _ (le_trans hml hmW)
  have h2 : W ≤ W ^ 2 := by nlinarith
  have h3 : W ^ 2 ≤ W ^ 3 := by nlinarith
  have h4 : W ^ 3 ≤ W ^ 4 := by nlinarith
  nlinarith

end Bounds

theorem cost_layerT_le (ps ph : List ℕ) (hps : ps.length = m) (hph : ph.length = m)
    (hps8 : ∀ x ∈ ps, x < 8) (hph8 : ∀ x ∈ ph, x < 8) (s : ℕ) (hs : s < 8) :
    (layerT ps ph m s).cost ≤ 20 * (n + m + 8) ^ 2 := by
  set W := n + m + 8 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hmW : m ≤ W := by omega
  have h8 : ∀ {x : ℕ}, x < 8 → bitLen x ≤ W := fun h => bitLen_le_of_lt_two_pow
    (lt_of_lt_of_le h (le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))))
    hW1
  have hfil := cost_tfilter_le (fun e => do
      let p ← tget ps e 0
      let h ← tget ph e 0
      let x ← txor p h
      let a ← teqb s p
      let b ← teqb s x
      pure (a || b)) (8 * W + 2) (List.range m) (by
    intro e _
    have b1 := h8 (getD_lt_of_forall ps 8 e (by norm_num) hps8)
    have b2 := h8 (getD_lt_of_forall ph 8 e (by norm_num) hph8)
    have b3 := h8 (xor_lt_eight (getD_lt_of_forall ps 8 e (by norm_num) hps8)
      (getD_lt_of_forall ph 8 e (by norm_num) hph8))
    have b4 := h8 hs
    simp only [cost_bind, cost_tget, val_tget, cost_txor, val_txor, cost_teqb, cost_pure, hps, hph]
    omega)
  rw [List.length_range] at hfil
  set l := (List.range m).filter fun e => (do
      let p ← tget ps e 0
      let h ← tget ph e 0
      let x ← txor p h
      let a ← teqb s p
      let b ← teqb s x
      pure (a || b) : Timed Bool).val
  have hmask := cost_maskT_le l W hW1 (fun j hj => lt_of_lt_of_le (filter_range_lt _ m j hj) hmW)
  have hml : l.length ≤ m := length_filter_range_le _ m
  unfold layerT
  simp only [cost_bind, cost_trange, val_trange, val_tfilter]
  have t1 : m * (8 * W + 2 + 1) ≤ W * (8 * W + 3) := Nat.mul_le_mul hmW (by omega)
  have t2 : l.length * (3 * W + 2) ≤ W * (3 * W + 2) := Nat.mul_le_mul_right _ (le_trans hml hmW)
  nlinarith

theorem cost_cyclesT_le (K : LoopMultigraph (Fin n) (Fin m)) (ps ph : List ℕ) (hps : ps.length = m)
    (hph : ph.length = m) (hps8 : ∀ x ∈ ps, x < 8) (hph8 : ∀ x ∈ ph, x < 8) :
    (cyclesT (encode K) n ps ph).cost ≤ 900 * (n + m + 8) ^ 4 := by
  set W := n + m + 8 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hmW : m ≤ W := by omega
  have hf := cost_tfold_le (fun acc s => do
      let L ← layerT ps ph m s
      let c ← emitT (encode K) n L
      tappend c acc) (fun _ => True) (20 * W ^ 2 + 80 * W ^ 4 + (m + 1)) (List.range 8)
    (fun _ _ _ _ => trivial)
    (by
      intro acc _ s hs
      have hs8 : s < 8 := List.mem_range.mp hs
      have h1 := cost_layerT_le (n := n) ps ph hps hph hps8 hph8 s hs8
      have hL : (layerT ps ph m s).val < 2 ^ m := by rw [val_layerT]; exact layerV_lt ps ph s
      have h2 := cost_emitT_le K _ hL
      rw [← hWdef] at h1 h2
      have h3 : (emitT (encode K) n (layerT ps ph m s).val).val.length ≤ m := by
        rw [val_emitT]; unfold emitV; rw [List.length_map, length_encode]
        exact length_filter_range_le _ m
      simp only [cost_bind, cost_tappend]
      omega)
    [] trivial
  rw [List.length_range] at hf
  unfold cyclesT
  simp only [cost_bind, cost_tlength, val_tlength, cost_trange, val_trange, length_encode]
  have h2 : W ≤ W ^ 2 := by nlinarith
  have h3 : W ^ 2 ≤ W ^ 3 := by nlinarith
  have h4 : W ^ 3 ≤ W ^ 4 := by nlinarith
  nlinarith

theorem evenSetT_lt (es : List (ℕ × ℕ)) (Y : ℕ) : (evenSetT es Y).val < 2 ^ es.length := by
  rw [val_evenSetT]
  exact lt_of_le_of_lt Nat.and_le_left (by have := Nat.two_pow_pos es.length; omega)

/-- **Cost of steps (ii)–(iv).** -/
theorem cost_cdcFromTreesT_le (K : LoopMultigraph (Fin n) (Fin m)) (hn : 0 < n) (hm : 0 < m)
    (Y₀ Y₁ Y₂ : ℕ) (h₀ : Y₀ < 2 ^ m) (h₁ : Y₁ < 2 ^ m) (h₂ : Y₂ < 2 ^ m) :
    (cdcFromTreesT (encode K) n Y₀ Y₁ Y₂).cost ≤ 4000 * (n + m + 8) ^ 4 := by
  set W := n + m + 8 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hmW : m ≤ W := by omega
  have hnW : n ≤ W := by omega
  unfold cdcFromTreesT
  simp only [cost_bind, cost_tlength, val_tlength, cost_trange, val_trange, length_encode]
  have hs := cost_slot01T_le (encode K) n
  rw [length_encode] at hs
  have e₀ := cost_evenSetT_le K Y₀ h₀ hn hm
  have e₁ := cost_evenSetT_le K Y₁ h₁ hn hm
  have e₂ := cost_evenSetT_le K Y₂ h₂ hn hm
  have l₀ := evenSetT_lt (encode K) Y₀
  have l₁ := evenSetT_lt (encode K) Y₁
  have l₂ := evenSetT_lt (encode K) Y₂
  rw [length_encode] at l₀ l₁ l₂
  have hs01 : (slot01T (encode K) n).val.length = n := by rw [val_slot01T]; simp
  have hc := cost_compatT_le K (slot01T (encode K) n).val hs01 _ _ _ l₀ l₁ l₂
  set F₀ := (evenSetT (encode K) Y₀).val
  set F₁ := (evenSetT (encode K) Y₁).val
  set F₂ := (evenSetT (encode K) Y₂).val
  set ps := (compatT (encode K) n (slot01T (encode K) n).val F₀ F₁ F₂).val
  have hpsl : ps.length = m := by simp [ps, val_compatT, length_encode]
  have hps8 : ∀ x ∈ ps, x < 8 := labels_lt _ _ _ _ _ _
  have hphv : (tmap (phiT F₀ F₁ F₂) (List.range m)).val = phisOf m F₀ F₁ F₂ := by
    simp [phisOf, val_phiT]
  have hphl : (phisOf m F₀ F₁ F₂).length = m := by simp [phisOf]
  have hph8 : ∀ x ∈ phisOf m F₀ F₁ F₂, x < 8 := phis_lt8 F₀ F₁ F₂
  have hcy := cost_cyclesT_le K ps (phisOf m F₀ F₁ F₂) hpsl hphl hps8 hph8
  rw [← hWdef] at hcy
  have hphi := cost_tmap_le (phiT F₀ F₁ F₂) (3 * W + 3) (List.range m) (by
    intro e _
    have := bitLen_le_of_lt_two_pow (lt_of_lt_of_le l₀ (Nat.pow_le_pow_right (by omega) hmW)) hW1
    have := bitLen_le_of_lt_two_pow (lt_of_lt_of_le l₁ (Nat.pow_le_pow_right (by omega) hmW)) hW1
    have := bitLen_le_of_lt_two_pow (lt_of_lt_of_le l₂ (Nat.pow_le_pow_right (by omega) hmW)) hW1
    simp only [phiT, cost_bind, cost_ttest, cost_charge]
    omega)
  rw [List.length_range] at hphi
  rw [hphv]
  have h2 : W ≤ W ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right W (by omega)
  have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 1 ≤ W ^ 4 := Nat.one_le_pow _ _ (by omega)
  have t0 : n + 1 + n * (2 * m * (m + 1) + 3 + 1) ≤ 10 * W ^ 3 := by
    have hmm : 2 * m * (m + 1) + 3 + 1 ≤ 2 * W * (W + 1) + 3 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmW) (Nat.add_le_add_right hmW 1)) 3) 1
    calc n + 1 + n * (2 * m * (m + 1) + 3 + 1) ≤ W + 1 + W * (2 * W * (W + 1) + 3 + 1) :=
          Nat.add_le_add (Nat.add_le_add_right hnW 1) (Nat.mul_le_mul hnW hmm)
      _ = 2 * W ^ 3 + 2 * W ^ 2 + 5 * W + 1 := by ring
      _ ≤ 10 * W ^ 3 := by
          have : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
          omega
  have t1 : 40 * (n + m) ^ 3 + 40 ≤ 40 * W ^ 3 + 40 := by
    have : (n + m) ^ 3 ≤ W ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have t2 : 100 * (3 * (n + m) + 3) ^ 3 + 100 ≤ 2700 * W ^ 3 + 100 := by
    have : (3 * (n + m) + 3) ^ 3 ≤ (3 * W) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h27 : (3 * W) ^ 3 = 27 * W ^ 3 := by ring
    omega
  have t3 : m * (3 * W + 3 + 1) ≤ 7 * W ^ 2 :=
    calc m * (3 * W + 3 + 1) ≤ W * (7 * W) := Nat.mul_le_mul hmW (by omega)
      _ = 7 * W ^ 2 := by ring
  show _ ≤ 4000 * W ^ 4
  omega

end GraphPuzzles.EvenCycles.Algo
