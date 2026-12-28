module

public import GraphPuzzles.PfaffianPermutation.WinStatements
public import GraphPuzzles.PfaffianPermutation.CircuitMain
public import GraphPuzzles.PfaffianPermutation.MissingMain
public import GraphPuzzles.PfaffianPermutation.VariantMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 5.2 from the closed computations and the chain of `WinStatements.lean`

`easyStatement` derives `EasyStatement` from `WinSpec.easy9a = true` and `WinSpec.easy13 = true`;
the statements of the chain enter as hypotheses. The lemmas before it (`admissible_of_occurs`,
`mem_extendAll`, `mem_windows`, `walk_in_class`) are for general anchors and general lists of
windows, for use in Sections 6 and 9 as well.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Win

open RemovableCircuits BergeFulkersonPermutation WinSpec

variable {n m : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin (m + 1) → Fin n}
  {q : Fin (m + 1) → Fin (m + 1)}

/-! ### Windows that occur are generated -/

theorem rowList_length (q : Fin (m + 1) → Fin (m + 1)) : (rowList q).length = m + 1 :=
  List.length_ofFn

/-- Every window that occurs is admissible. -/
theorem admissible_of_occurs (hRows : RowsStatement) (hSup : SupportsStatement)
    (hSgn : SupportSignStatement) (hA : Anchored π f q) (hS : SignRule π) {y : ℕ → Fin n}
    {w : WinSpec.Win} (hw : WinOccurs π f q y w) : admissible (rowList q) w = true := by
  obtain ⟨h1, h2⟩ := hRows n m π f q hA y w.conf hw.conf
  exact hSup n π _ _ _ _ _ hA.odd h1 h2 _ fun S _ hs ↦ hSgn n π _ _ _ _ _ hS h1 h2 S hs

/-- One step of the generation. -/
theorem mem_extendAll (hRows : RowsStatement) (hSup : SupportsStatement)
    (hSgn : SupportSignStatement) (hExt : ExtendStatement) (hA : Anchored π f q)
    (hS : SignRule π) {y : ℕ → Fin n} {w : WinSpec.Win} (hw : WinOccurs π f q y w)
    (h2 : 2 ≤ w.len) {W : List WinSpec.Win} (hW : w.front ∈ W) :
    w ∈ extendAll (rowList q) W :=
  List.mem_flatMap.mpr ⟨w.front, hW, List.mem_filter.mpr
    ⟨hExt n m π f q hA y w hw h2, admissible_of_occurs hRows hSup hSgn hA hS hw⟩⟩

theorem code_lt {h : Fin (m + 1) → Fin n} {x : Fin n} {c : ℕ} (hc : CodeAt h x c) :
    c < 2 * (m + 1) := by
  obtain ⟨j, -, rfl⟩ := hc
  have := j.isLt
  omega

theorem perm_one {l : List ℕ} (h : l.Perm (List.range 1)) : l = [0] :=
  List.perm_singleton.mp h

/-- The windows with one label. -/
theorem mem_windows1 (hRows : RowsStatement) (hSup : SupportsStatement)
    (hSgn : SupportSignStatement) (hA : Anchored π f q) (hS : SignRule π) {y : ℕ → Fin n}
    {w : WinSpec.Win} (hw : WinOccurs π f q y w) (h1 : w.len = 1) :
    w ∈ windows1 (rowList q) := by
  have had := admissible_of_occurs hRows hSup hSgn hA hS hw
  obtain ⟨r, ⟨types, a, b⟩⟩ := w
  obtain ⟨⟨u, v⟩, rfl⟩ : ∃ t, types = [t] := List.length_eq_one_iff.mp h1
  have hr : r < 2 := hw.row_lt
  have hu : u < 2 * (m + 1) := code_lt (hw.conf.onA.code 0 (Nat.zero_lt_succ 0))
  have hv : v < 2 * (m + 1) := code_lt (hw.conf.onB.code 0 (Nat.zero_lt_succ 0))
  obtain rfl : a = [0] := perm_one hw.conf.onA.perm
  obtain rfl : b = [0] := perm_one hw.conf.onB.perm
  refine List.mem_filter.mpr ⟨?_, had⟩
  rw [rowList_length]
  refine List.mem_flatMap.mpr ⟨r, ?_, List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu,
    List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩⟩⟩
  have : r = 0 ∨ r = 1 := by omega
  simpa using this

theorem front_len (w : WinSpec.Win) : w.front.len = w.len - 1 := by
  simp [Win.front, Win.len, Conf.pick]

/-- **Completeness of the generation**: every window of length `l + 1` that occurs is a member of
`windows H l`. -/
theorem mem_windows (hRows : RowsStatement) (hSup : SupportsStatement)
    (hSgn : SupportSignStatement) (hExt : ExtendStatement) (hPart : WindowPartsStatement)
    (hA : Anchored π f q) (hS : SignRule π) (l : ℕ) : ∀ {y : ℕ → Fin n} {w : WinSpec.Win},
    WinOccurs π f q y w → w.len = l + 1 → w ∈ windows (rowList q) l := by
  induction l with
  | zero => exact fun hw h1 ↦ mem_windows1 hRows hSup hSgn hA hS hw h1
  | succ l ih =>
    intro y w hw h1
    exact mem_extendAll hRows hSup hSgn hExt hA hS hw (by omega)
      (ih (hPart n m π f q y w hw).1 (by rw [front_len]; omega))

/-! ### Closed walks in a window graph -/

/-- If the graph `G` passes the test `ok` for the list `W`, a periodic sequence of windows of `W`,
each overlapping the next one, has the fronts of all its members in one class. -/
theorem walk_in_class (hCls : ClassesStatement) {G : Graph} {W : List WinSpec.Win}
    (hok : G.ok W = true) {alive : Array Bool} {p : ℕ} (hp : 1 ≤ p) {w : ℕ → WinSpec.Win}
    (hW : ∀ i, w i ∈ W) (hper : ∀ i, w (i + p) = w i)
    (hnext : ∀ i, (w i).back = (w (i + 1)).front)
    (hal : ∀ i, alive.getD (G.idx (w i).front) false = true) :
    ∃ cls ∈ classes G alive, ∀ i, G.idx (w i).front ∈ cls ∧
      G.states[G.idx (w i).front]? = some (w i).front := by
  have key : ∀ i, G.states[G.idx (w i).front]? = some (w i).front ∧
      G.idx (w i).back ∈ G.succ.getD (G.idx (w i).front) [] := by
    intro i
    have h := List.all_eq_true.mp hok (w i) (hW i)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1.1, h.2⟩
  obtain ⟨cls, hc, hin⟩ := hCls G alive p (fun i ↦ G.idx (w i).front) hp
    (fun i ↦ by simp only [hper]) (fun i ↦ (Array.getElem?_eq_some_iff.mp (key i).1).1) hal
    (fun i ↦ by simp only [← hnext]; exact (key i).2)
  exact ⟨cls, hc, fun i ↦ ⟨hin i, (key i).1⟩⟩

theorem all_getD {G : Graph} {i : ℕ} {s : WinSpec.Win} (h : G.states[i]? = some s) :
    G.all.getD i false = true := by
  have hi := (Array.getElem?_eq_some_iff.mp h).1
  simp [Graph.all, Array.getD, hi]

/-! ### The labels of a traversal -/

/-- The slot code of a slot in the gap with index `j` determines `j`. -/
theorem code_gap {h : Fin (m + 1) → Fin n} (hm : 2 ≤ m) (H : StrictMono fun j ↦ off (h 0) (h j))
    {x : Fin n} {c : ℕ} (hc : CodeAt h x c) {j : Fin (m + 1)} (hj : InGapA h j x) :
    c / 2 = j.val := by
  obtain ⟨k, hk, rfl⟩ := hc
  obtain rfl := Missing.stretch_unique hm H hj.2 hk.2
  omega

/-- A set of labels closed under taking mates contains the outside circuits of its members. -/
theorem circuit_subset {z : ℕ → Fin n} {p : ℕ}
    (hcl : ∀ i y, MatesA f (z i) y ∨ MatesB π f q (z i) y → ∃ j < p, z j = y) {y : Fin n}
    (hy : SameCircuit π f q (z 0) y) : ∃ i, z i = y := by
  induction hy with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih =>
    obtain ⟨i, rfl⟩ := ih
    obtain ⟨j, -, hj⟩ := hcl i _ hab
    exact ⟨j, hj⟩

/-! ### Lemma 5.2 -/

/-- The computation `easy` for the row `q` colours every arrangement with such anchors. -/
theorem colourable_of_easy (hWalk : WindowWalkStatement) (hPart : WindowPartsStatement)
    (hRows : RowsStatement) (hSup : SupportsStatement) (hSgn : SupportSignStatement)
    (hExt : ExtendStatement) (hCls : ClassesStatement) (hGaps : ClassGapsStatement)
    (hCol : ColouringStatement) (hCh : ChooseStatement) (hA : Anchored π f q) (hS : SignRule π)
    (hN : NoCommonAdjacency π) (hQ : ¬ AltSquare π) {c : Colouring}
    (h : easy (rowList q) c = true) : Colourable π := by
  simp only [easy, easyFrom, Bool.and_eq_true, rowList_length] at h
  obtain ⟨hprop, hok, hcls⟩ := h
  obtain ⟨hPA, hmiss⟩ := hCol m q c hprop
  obtain ⟨d, h1, h2, h3, h4⟩ := hCh n m π f q hA (fun j ↦ colour (c.linksA.getD j.val 0))
    (fun j ↦ colour (c.linksB.getD j.val 0)) (by
      intro x hx
      obtain ⟨z, p, rfl, hz, hout, hp, hpe, hper, hinj, hcl⟩ :=
        Circuit.circuitStatement n m π f q hA.odd hA.two_le hA.reads hA.support hN hQ x hx false
      obtain ⟨w, hw⟩ := hWalk n m π f q hA false z p 4 hz hout hpe hper hinj (by omega)
      have hmem : ∀ i, w i ∈ windows (rowList q) 3 := fun i ↦
        mem_windows hRows hSup hSgn hExt hPart hA hS 3 (hw i).1 (hw i).2.1
      obtain ⟨cls, hc, hin⟩ := walk_in_class hCls hok (by omega : 1 ≤ p) hmem
        (fun i ↦ (hw i).2.2.2.1) (fun i ↦ (hw i).2.2.2.2) (fun i ↦ by
          have h := List.all_eq_true.mp hok (w i) (hmem i)
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact all_getD h.1.1)
      obtain ⟨v, hv⟩ := hmiss _ (List.all_eq_true.mp hcls cls hc)
      refine ⟨v, fun y hy ↦ ?_⟩
      obtain ⟨i, rfl⟩ := circuit_subset hcl hy
      have ho := (hPart n m π f q _ _ (hw i).1).1.conf
      have hl : 0 < (w i).front.conf.types.length := by
        have h3 : (w i).front.conf.types.length = (w i).len - 1 := front_len (w i)
        have h4 := (hw i).2.1
        omega
      have hg := hGaps (m + 1) _ cls _ _ _ (hin i).1 (hin i).2 (List.getElem_mem hl)
      have hcA := ho.onA.code 0 (by simpa [Conf.codes] using hl)
      have hcB := ho.onB.code 0 (by simpa [Conf.codes] using hl)
      simp only [Conf.codes, codeOn, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, Nat.add_zero,
        beq_self_eq_true, ↓reduceIte] at hcA hcB
      refine ⟨fun j hj ↦ (hv j).1 ?_, fun j hj ↦ (hv j).2 ?_⟩
      · rw [← code_gap hA.two_le hA.reads.1 hcA hj]
        exact hg.1
      · rw [← code_gap (h := rowB π f q) hA.two_le hA.reads.2 hcB hj]
        exact hg.2)
  exact Missing.missingStatement n m π f q hA.odd hA.two_le hA.reads hA.support _ _ _ d hPA
    h1 h2 h3 h4

theorem rowList_9a : rowList rowB9a = H9a := by decide

theorem rowList_13 : rowList rowB13 = H13 := by decide

/-- **Lemma 5.2** from the two closed computations and the chain of `WinStatements.lean`. -/
theorem easyStatement (h9a : WinSpec.easy9a = true) (h13 : WinSpec.easy13 = true)
    (hWalk : WindowWalkStatement) (hPart : WindowPartsStatement) (hRows : RowsStatement)
    (hSup : SupportsStatement) (hSgn : SupportSignStatement) (hExt : ExtendStatement)
    (hCls : ClassesStatement) (hGaps : ClassGapsStatement) (hCol : ColouringStatement)
    (hCh : ChooseStatement) (hVar : VariantAnchorsStatement) : EasyStatement := by
  intro n π hn hS hN hQ S hSup' hE
  have main : ∀ {m : ℕ} (q : Fin (m + 1) → Fin (m + 1)) (c : Colouring), 2 ≤ m →
      EquivTo π S q → easy (rowList q) c = true → Colourable π := by
    intro m q c hm hq he
    obtain ⟨π', σ, f, hv, hA⟩ := hVar n m π S q hn hm hSup' hq
    have h3 : 3 ≤ n := by
      have h1 := Fintype.card_le_of_injective f fun a b hab ↦
        hA.reads.1.injective (by simp only [hab])
      simp only [Fintype.card_fin] at h1
      omega
    obtain ⟨v1, v2, v3, v4⟩ := Variant.variantStatement n π π' σ hn h3 hv
    exact v4 (colourable_of_easy hWalk hPart hRows hSup hSgn hExt hCls hGaps hCol hCh hA (v1 hS)
      (v2 hN) (fun h ↦ hQ (v3 h)) he)
  rcases hE with hE | hE
  · exact main rowB9a colouring9a (by decide) hE (by rw [rowList_9a]; exact h9a)
  · exact main rowB13 colouring13 (by decide) hE (by rw [rowList_13]; exact h13)

end Win
end PfaffianPermutation
end GraphPuzzles
