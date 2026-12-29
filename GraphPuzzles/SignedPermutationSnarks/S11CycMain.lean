module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Moving the mark on `C_B` (Lemma 11.6, first part)

* `s11ShiftStatement`: switching a state at the end `j` of its marked `B`-edge gives a state whose
  marked `B`-edge starts at `j`.
* `s11CycleStatement`: the sequence of states `η_0, η_1, …`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Cyc

variable {ι : Type} [DecidableEq ι]

/-- Switching at one label, written as switching at a singleton. -/
theorem update_eq (γ : ι → Bool) (j : ι) :
    Function.update γ j (!γ j) = fun i ↦ γ i != decide (i ∈ ({j} : Finset ι)) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem mem_edges {T : Strip ι} {b : Bool} {i : ι} : (b, i) ∈ T.S11edges ↔ i ∈ T.α := by
  simp [Strip.S11edges, Strip.labels]

theorem mem_marks {T : Strip ι} {γ : ι → Bool} {b : Bool} {i : ι} :
    (b, i) ∈ T.S11marks γ ↔ i ∈ T.α ∧ T.S11neg γ (b, i) = true := by
  rw [Strip.S11marks, Finset.mem_filter, mem_edges]

/-- If a set `M` contains `a`, `f` and not `a'`, `f'`, then exchanging the two pairs keeps the
number of elements. -/
theorem card_exchange {α : Type} [DecidableEq α] {M N : Finset α} {a a' f f' : α}
    (ha : a ∈ M) (hf : f ∈ M) (ha' : a' ∉ M) (hf' : f' ∉ M) (haf : a ≠ f) (haf' : a' ≠ f')
    (hN : ∀ e, e ∈ N ↔ (e ∈ M ∧ e ≠ a ∧ e ≠ f) ∨ e = a' ∨ e = f') : N.card = M.card := by
  have h : N = insert a' (insert f' ((M.erase a).erase f)) := by
    ext e
    simp only [hN, Finset.mem_insert, Finset.mem_erase]
    tauto
  have hf2 : f ∈ M.erase a := Finset.mem_erase.mpr ⟨haf.symm, hf⟩
  have h1 := Finset.card_erase_add_one ha
  have h2 := Finset.card_erase_add_one hf2
  rw [h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · omega
  · simp [hf']
  · simp [ha', haf']

/-- A state has exactly one marked `B`-edge. -/
theorem existsUnique_mark (hF : S11FewStatement) {T : Strip ι} (hG : T.S11Geo) {γ : ι → Bool}
    (hγ : T.S11IsState γ) : ∃ i ∈ T.α, T.S11neg γ (true, i) = true ∧
      ∀ k ∈ T.α, T.S11neg γ (true, k) = true → k = i := by
  have hc : (T.S11marks γ).card = 3 := hγ
  have h1 := ((hF ι T hG.odd (by have := hG.five; omega) γ).2.2.2 hG.breaks (by omega)).2.1
  obtain ⟨⟨b, i⟩, he⟩ := Finset.card_eq_one.mp h1
  have hi : (b, i) ∈ (T.S11marks γ).filter fun e ↦ e.1 = true := by simp [he]
  obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hi
  obtain rfl : b = true := hb
  obtain ⟨hi, hn⟩ := mem_marks.mp hi
  refine ⟨i, hi, hn, fun k hk hkn ↦ ?_⟩
  have : (true, k) ∈ (T.S11marks γ).filter fun e ↦ e.1 = true :=
    Finset.mem_filter.mpr ⟨mem_marks.mpr ⟨hk, hkn⟩, rfl⟩
  rw [he, Finset.mem_singleton] at this
  exact congrArg Prod.snd this

/-- **Lemma 11.6**, the step from one state to the next. -/
theorem s11ShiftStatement (hF : S11FewStatement) (hS : S11SwitchStatement)
    (hN : S11NeighbourStatement) : S11ShiftStatement := by
  intro ι _ T γ i j hG hL hγ hi hmi hj
  obtain ⟨hNi, -⟩ := hN ι T hG.five hG.simple i hi
  obtain ⟨hjm, -, -, hpi, hji, -⟩ := hNi true
  rw [← hj] at hjm hpi hji
  obtain ⟨hNj, -, hbd, -⟩ := hN ι T hG.five hG.simple j hjm
  obtain ⟨-, hpm, hnp, -, -, hpj, -⟩ := hNj false
  rw [hpi] at hbd
  have hsw := (hS ι T hG.odd).1 γ {j}
  rw [← update_eq, hbd] at hsw
  obtain ⟨i', -, -, huniq⟩ := existsUnique_mark hF hG hγ
  have hmj : ¬ T.S11neg γ (true, j) = true := fun h ↦
    hji ((huniq j hjm h).trans (huniq i hi hmi).symm)
  have hor := ((hL γ hγ i hi).2 hmi).2
  rw [← hj] at hor
  have hnot := (hL γ hγ _ hpm).1
  rw [hnp] at hnot
  refine ⟨?_, by rw [hsw _ (mem_edges.mpr hjm)]; simp [hmj]⟩
  have key : ∀ x y : ι, x ∈ T.α → y ∈ T.α → x ≠ y → T.S11neg γ (false, x) = true →
      ¬ T.S11neg γ (false, y) = true →
      (∀ e : Bool × ι, e ∈ ({(false, j), (false, T.S11prv false j), (true, j), (true, i)} :
        Finset (Bool × ι)) ↔ e = (false, x) ∨ e = (false, y) ∨ e = (true, j) ∨ e = (true, i)) →
      T.S11IsState (Function.update γ j (!γ j)) := by
    intro x y hx hy hxy hmx hmy hset
    refine (card_exchange (a := (false, x)) (a' := (false, y)) (f := (true, i)) (f' := (true, j))
      (mem_marks.mpr ⟨hx, hmx⟩) (mem_marks.mpr ⟨hi, hmi⟩) (fun h ↦ hmy (mem_marks.mp h).2)
      (fun h ↦ hmj (mem_marks.mp h).2) (by simp) (by simp) ?_).trans hγ
    rintro ⟨b, k⟩
    rw [mem_marks, mem_marks]
    by_cases hk : k ∈ T.α
    · have h := hsw (b, k) (mem_edges.mpr hk)
      have hs := hset (b, k)
      rw [h]
      by_cases hin : (b, k) = (false, x) ∨ (b, k) = (false, y) ∨ (b, k) = (true, j) ∨
          (b, k) = (true, i)
      · rw [decide_eq_true (hs.mpr hin)]
        simp only [Prod.mk.injEq] at hin
        rcases hin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hmx, hxy]
        · simp [hmy, hy]
        · simp [hmj, hjm]
        · simp [hmi, hji.symm]
      · rw [decide_eq_false (fun h ↦ hin (hs.mp h))]
        simp only [not_or] at hin
        simp [hk, hin.1, hin.2.1, hin.2.2.1, hin.2.2.2]
    · have h1 : k ≠ y := fun h ↦ hk (h ▸ hy)
      have h2 : k ≠ j := fun h ↦ hk (h ▸ hjm)
      simp [hk, h1, h2]
  by_cases hm : T.S11neg γ (false, j) = true
  · exact key _ _ hjm hpm hpj.symm hm (fun h ↦ hnot ⟨h, hm⟩) (fun e ↦ by simp)
  · exact key _ _ hpm hjm hpj (hor.resolve_left hm) hm (fun e ↦ by simp; tauto)

omit [DecidableEq ι] in
theorem getD_of_lt (l : List ι) (i₀ : ι) {j : ℕ} (h : j < l.length) : l.getD j i₀ = l[j] := by
  simp [h]

/-- The label of `β`-rank `m mod n`. -/
def lab (T : Strip ι) (i₀ : ι) (m : ℕ) : ι := T.β.getD (m % T.β.length) i₀

theorem lab_eq {T : Strip ι} {i₀ : ι} (hn : 0 < T.β.length) (m : ℕ) :
    ∃ h : m % T.β.length < T.β.length, lab T i₀ m = T.β[m % T.β.length] :=
  ⟨Nat.mod_lt _ hn, getD_of_lt _ _ (Nat.mod_lt _ hn)⟩

theorem lab_mem {T : Strip ι} {i₀ : ι} (hn : 0 < T.β.length) (m : ℕ) : lab T i₀ m ∈ T.β := by
  obtain ⟨h, he⟩ := lab_eq (i₀ := i₀) hn m
  rw [he]
  exact List.getElem_mem h

theorem nxt_lab {T : Strip ι} {i₀ : ι} (hn : 0 < T.β.length) (m : ℕ) :
    T.S11nxt true (lab T i₀ m) = lab T i₀ (m + 1) := by
  obtain ⟨h, he⟩ := lab_eq (i₀ := i₀) hn m
  obtain ⟨h', he'⟩ := lab_eq (i₀ := i₀) hn (m + 1)
  have hx : T.β.idxOf (lab T i₀ m) = m % T.β.length := by
    rw [he]; exact T.nodup_β.idxOf_getElem _ h
  have h2 : (m % T.β.length + 1) % T.β.length = (m + 1) % T.β.length := Nat.mod_add_mod _ _ _
  change T.β.getD ((T.β.idxOf (lab T i₀ m) + 1) % T.β.length) (lab T i₀ m) = _
  rw [hx, h2, he', getD_of_lt _ _ h']

/-- Switching successively at the labels of `β`-rank `s + 1, s + 2, …`. -/
def run (T : Strip ι) (i₀ : ι) (γ : ι → Bool) (s : ℕ) : ℕ → ι → Bool
  | 0 => γ
  | k + 1 => Function.update (run T i₀ γ s k) (lab T i₀ (k + s + 1))
      (!run T i₀ γ s k (lab T i₀ (k + s + 1)))

/-- **Lemma 11.6**, the sequence of states. -/
theorem s11CycleStatement (hF : S11FewStatement) (hS : S11SwitchStatement)
    (hN : S11NeighbourStatement) : S11CycleStatement := by
  rintro ι _ T hG hL ⟨γ, hγ⟩
  obtain ⟨i₀, hi₀, hm₀, -⟩ := existsUnique_mark hF hG hγ
  have hlen : T.β.length = T.len := T.length_β
  have hn : 0 < T.β.length := by have := hG.five; omega
  have hiβ : i₀ ∈ T.β := T.mem_β_iff.mpr hi₀
  have hs := List.idxOf_lt_length_iff.mpr hiβ
  have hinv : ∀ k, T.S11IsState (run T i₀ γ (T.β.idxOf i₀) k) ∧
      T.S11neg (run T i₀ γ (T.β.idxOf i₀) k) (true, lab T i₀ (k + T.β.idxOf i₀)) = true := by
    intro k
    induction k with
    | zero =>
      have : lab T i₀ (0 + T.β.idxOf i₀) = i₀ := by
        rw [Nat.zero_add, lab, Nat.mod_eq_of_lt hs, getD_of_lt _ _ hs, List.getElem_idxOf]
      rw [this]
      exact ⟨hγ, hm₀⟩
    | succ k ih =>
      rw [show k + 1 + T.β.idxOf i₀ = k + T.β.idxOf i₀ + 1 by omega]
      exact s11ShiftStatement hF hS hN ι T _ _ _ hG hL ih.1 (T.mem_β_iff.mp (lab_mem hn _)) ih.2
        (nxt_lab hn _).symm
  have hlab : ∀ m i, T.β[m % T.len]? = some i → lab T i₀ (m + T.β.length) = i := by
    intro m i h
    rw [lab, Nat.add_mod_right, List.getD_eq_getElem?_getD, hlen, h, Option.getD_some]
  refine ⟨fun j ↦ run T i₀ γ (T.β.idxOf i₀) (j + (T.β.length - T.β.idxOf i₀)),
    fun j ↦ (hinv _).1, fun j i h ↦ ?_, fun j i h ↦ ?_⟩
  · have := (hinv (j + (T.β.length - T.β.idxOf i₀))).2
    rwa [show j + (T.β.length - T.β.idxOf i₀) + T.β.idxOf i₀ = j + T.β.length by omega,
      hlab j i h] at this
  · have := hlab (j + 1) i h
    rw [show j + 1 + (T.β.length - T.β.idxOf i₀) = j + (T.β.length - T.β.idxOf i₀) + 1 by omega,
      run, show j + (T.β.length - T.β.idxOf i₀) + T.β.idxOf i₀ + 1 = j + 1 + T.β.length by omega,
      this]

end S11Cyc
end SignedPermutationSnarks
end GraphPuzzles
