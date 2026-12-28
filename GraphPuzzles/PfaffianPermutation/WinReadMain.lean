module

public import GraphPuzzles.PfaffianPermutation.WinReadRow

@[expose] public section

/-!
# Configurations and windows are read from an arrangement

Distinct outside labels are read as exactly one configuration, its parts are read from parts of the
labels, and the successive windows along an outside circuit form a closed walk.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinRead

open RemovableCircuits BergeFulkersonPermutation Win WinSpec

variable {n m : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin (m + 1) → Fin n}
  {q : Fin (m + 1) → Fin (m + 1)}

theorem codes_length (c : Conf) (r : ℕ) : (c.codes r).length = c.types.length := by
  simp [Conf.codes]

/-- An outside label has its slot of the row `B` outside the slots of the anchors. -/
theorem out_rowB {x : Fin n} (hx : x ∉ Set.range f) : π x ∉ Set.range (rowB π f q) := by
  rintro ⟨j, hj⟩
  exact hx ⟨q j, π.injective hj⟩

theorem occurs_unique (hA : Anchored π f q) {y : ℕ → Fin n} {c c' : Conf} (h : Occurs π f q y c)
    (h' : Occurs π f q y c') (hl : c'.types.length = c.types.length) : c' = c := by
  obtain ⟨a1, a2⟩ :=
    row_unique hA.two_le hA.reads.1 h.onA h'.onA (by rw [codes_length, codes_length, hl])
  obtain ⟨b1, b2⟩ := row_unique (h := rowB π f q) hA.two_le hA.reads.2 h.onB h'.onB
    (by rw [codes_length, codes_length, hl])
  have ht : c'.types = c.types :=
    (List.zip_of_prod (xs := c'.types) a1 b1).trans
      (List.zip_of_prod (xs := c.types) rfl rfl).symm
  cases c
  cases c'
  simp only at a2 b2 ht
  rw [a2, b2, ht]

/-- Any distinct outside labels are read as exactly one configuration. -/
theorem readStatement : ReadStatement := by
  intro n m π f q hA k y ho hi
  obtain ⟨cA, oA, lA, rA⟩ := row_exists hA.two_le hA.reads.1 k y ho hi
  obtain ⟨cB, oB, lB, rB⟩ := row_exists (h := rowB π f q) hA.two_le hA.reads.2 k (fun i ↦ π (y i))
    (fun i hk ↦ out_rowB (ho i hk)) (fun i hk j hj he ↦ hi i hk j hj (π.injective he))
  have hl : (cA.zip cB).length = k := by rw [List.length_zip, lA, lB, min_self]
  have h1 : (Conf.mk (cA.zip cB) oA oB).codes 0 = cA := List.map_fst_zip (by rw [lA, lB])
  have h2 : (Conf.mk (cA.zip cB) oA oB).codes 1 = cB := List.map_snd_zip (by rw [lA, lB])
  have hocc : Occurs π f q y ⟨cA.zip cB, oA, oB⟩ :=
    ⟨fun i hk ↦ ho i (hl ▸ hk), fun i hk j hj ↦ hi i (hl ▸ hk) j (hl ▸ hj),
      by rw [h1]; exact rA, by rw [h2]; exact rB⟩
  exact ⟨_, hocc, hl, fun c' hc hk ↦ occurs_unique hA hocc hc (hk.trans hl.symm)⟩

theorem pick_codes (c : Conf) {ls : List ℕ} (hl : ∀ x ∈ ls, x < c.types.length) (r : ℕ) :
    (c.pick ls).codes r = ls.map fun x ↦ (c.codes r).getD x 0 := by
  simp only [Conf.codes, Conf.pick, List.map_map]
  refine List.map_congr_left fun x hx ↦ ?_
  exact (getD_map_lt _ _ _ (hl x hx)).symm

theorem pick_length (c : Conf) (ls : List ℕ) : (c.pick ls).types.length = ls.length := by
  simp [Conf.pick]

/-- A part of a configuration that occurs is read from the corresponding labels. -/
theorem pickStatement : PickStatement := by
  intro n m π f q y c ls h hn hl
  have hg : ∀ i < ls.length, ls.getD i 0 < c.types.length := fun i hi ↦
    hl _ (by rw [getD_lt _ hi]; exact List.getElem_mem hi)
  refine ⟨fun i hi ↦ ?_, fun i hi j hj he ↦ ?_, ?_, ?_⟩
  · rw [pick_length] at hi
    exact h.out _ (hg i hi)
  · rw [pick_length] at hi hj
    have h1 := h.inj _ (hg i hi) _ (hg j hj) he
    rw [getD_lt _ hi, getD_lt _ hj] at h1
    exact (hn.getElem_inj_iff).mp h1
  · rw [pick_codes c hl]
    exact row_pick h.onA hn (by simpa only [codes_length] using hl)
  · rw [pick_codes c hl]
    exact row_pick h.onB hn (by simpa only [codes_length] using hl)

/-- Only the labels below the number of types matter. -/
theorem occurs_congr {y y' : ℕ → Fin n} {c : Conf} (h : Occurs π f q y c)
    (hy : ∀ i < c.types.length, y i = y' i) : Occurs π f q y' c where
  out i hi := hy i hi ▸ h.out i hi
  inj i hi j hj he := h.inj i hi j hj (by rw [hy i hi, hy j hj, he])
  onA := row_congr h.onA fun i hi ↦ hy i (by rwa [codes_length] at hi)
  onB := row_congr h.onB fun i hi ↦ congrArg π (hy i (by rwa [codes_length] at hi))

theorem front_len (w : WinSpec.Win) : w.front.len = w.len - 1 := by
  simp [WinSpec.Win.front, WinSpec.Win.len, Conf.pick]

theorem back_len (w : WinSpec.Win) : w.back.len = w.len - 1 := by
  simp [WinSpec.Win.back, WinSpec.Win.len, Conf.pick]

/-- The two parts of a window that occurs occur. -/
theorem windowPartsStatement : WindowPartsStatement := by
  intro n m π f q y w h
  have hr := h.row_lt
  refine ⟨⟨hr, ?_, fun i hi ↦ ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩⟩
  · refine occurs_congr (pickStatement n m π f q y w.conf (List.range (w.len - 1)) h.conf
      List.nodup_range fun x hx ↦ ?_) fun i hi ↦ ?_
    · have h1 := List.mem_range.mp hx
      simp only [WinSpec.Win.len] at h1
      omega
    · replace hi := hi.trans_eq (pick_length _ _)
      rw [getD_lt _ hi, List.getElem_range]
  · rw [front_len] at hi
    exact h.mates i (by omega)
  · change 1 - w.row < 2
    omega
  · refine occurs_congr (pickStatement n m π f q y w.conf (List.range' 1 (w.len - 1)) h.conf
      List.nodup_range' fun x hx ↦ ?_) fun i hi ↦ ?_
    · have h1 := List.mem_range'_1.mp hx
      simp only [WinSpec.Win.len] at h1
      omega
    · replace hi := hi.trans_eq (pick_length _ _)
      rw [getD_lt _ hi, List.getElem_range', one_mul, Nat.add_comm]
  · rw [back_len] at hi
    have h1 := h.mates (i + 1) (by omega)
    have h2 : (w.back.row + i) % 2 = (w.row + (i + 1)) % 2 := by
      change (1 - w.row + i) % 2 = _
      omega
    rwa [h2]

/-- Along a periodic sequence with distinct labels in a period, labels at a distance less than the
period are distinct. -/
theorem period_inj {z : ℕ → Fin n} {p : ℕ} (hz : ∀ i, z (i + p) = z i)
    (hi : ∀ i < p, ∀ j < p, z i = z j → i = j) (i : ℕ) {a b : ℕ} (ha : a < p) (hb : b < p)
    (he : z (i + a) = z (i + b)) : a = b := by
  have hmul : ∀ x t, z (x + p * t) = z x := by
    intro x t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, hz, ih]
  have hper : ∀ x, z (x % p) = z x := fun x ↦ by rw [← hmul (x % p) (x / p), Nat.mod_add_div]
  have hp : 0 < p := by omega
  have h1 := hi _ (Nat.mod_lt (i + a) hp) _ (Nat.mod_lt (i + b) hp) (by rw [hper, hper, he])
  have h2 : a % p = b % p := Nat.ModEq.add_left_cancel' i h1
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2

/-- The successive windows along a traversal form a closed walk. -/
theorem windowWalkStatement : WindowWalkStatement := by
  intro n m π f q hA r z p k hT ho hp hz hi hk
  have hread := fun i ↦ readStatement n m π f q hA k (fun j ↦ z (i + j)) (fun j _ ↦ ho _)
    fun a ha b hb he ↦ period_inj hz hi i (by omega) (by omega) he
  choose c hc hl hu using hread
  have hocc : ∀ i, WinOccurs π f q (fun j ↦ z (i + j)) ⟨(i + r.toNat) % 2, c i⟩ := by
    intro i
    refine ⟨Nat.mod_lt _ (by omega), hc i, fun j _ ↦ ?_⟩
    have h1 := hT (i + j)
    have h2 : ((i + r.toNat) % 2 + j) % 2 = (i + j + r.toNat) % 2 := by omega
    simp only [h2, MatesOn]
    exact h1
  refine ⟨fun i ↦ ⟨(i + r.toNat) % 2, c i⟩, fun i ↦ ⟨hocc i, hl i, rfl, ?_, ?_⟩⟩
  · have h1 : c (i + p) = c i := by
      refine hu i _ ?_ (hl _)
      refine occurs_congr (hc (i + p)) fun j _ ↦ ?_
      rw [show i + p + j = i + j + p by omega, hz]
    have h2 : (i + p + r.toNat) % 2 = (i + r.toNat) % 2 := by omega
    simp only [h1, h2]
  · have h1 := (windowPartsStatement n m π f q _ _ (hocc i)).2.conf
    have h2 := (windowPartsStatement n m π f q _ _ (hocc (i + 1))).1.conf
    have h3 := occurs_unique hA (occurs_congr h2 fun j _ ↦ by
      rw [show i + 1 + j = i + (j + 1) by omega]) h1
      (by
        have e1 := back_len ⟨(i + r.toNat) % 2, c i⟩
        have e2 := front_len ⟨(i + 1 + r.toNat) % 2, c (i + 1)⟩
        simp only [WinSpec.Win.len] at e1 e2
        rw [e1, e2, hl, hl])
    have h4 : 1 - (i + r.toNat) % 2 = (i + 1 + r.toNat) % 2 := by omega
    exact congrArg₂ WinSpec.Win.mk h4 h3

end WinRead
end PfaffianPermutation
end GraphPuzzles
