module

public import GraphPuzzles.FrankPermutation.JThetaInterval
public import GraphPuzzles.FrankPermutation.JThetaPaths
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# The Petersen graph as reduced graph: two cuts and three paths

* `twoCutsStatement`: Lemma 13.7 (`jt:lem:twocuts`) of *Graph Puzzles IV.9*;
* `threePathsStatement`: Lemma 13.8 (`jt:lem:threepaths`).
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JTheta

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow BergeFulkersonPermutation

variable {n m : ℕ} {π : Equiv.Perm (Fin n)}

/-- The size of a designated interval: four if `n = 9`, five if `n ≥ 11`. -/
def IsSize (n s : ℕ) : Prop := (s = 4 ∧ n = 9) ∨ (s = 5 ∧ 11 ≤ n)

/-- Two designated intervals that meet are equal. -/
theorem eq_of_meet (hI : IntervalsStatement) (hπ : IsBlockSnark π m) (hn : n = 5 + m)
    {A B : Finset (Fin n)} (hA : CommonInterval π A) (hB : CommonInterval π B)
    (hsA : IsSize n A.card) (hsB : IsSize n B.card) {x : Fin n} (hxA : x ∈ A) (hxB : x ∈ B) :
    A = B := by
  by_contra hne
  obtain ⟨hm4, hm2, -, -, hmin⟩ := hπ.min
  obtain ⟨-, hcard, -⟩ := hI n π (by omega) hπ.adj
  have hs : A.card = B.card := by
    rcases hsA with h | h <;> rcases hsB with h' | h' <;> omega
  have hm : (A ∩ B).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
  have h1 := Finset.card_pos.mpr hm
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_inter_add_card_sdiff A B
  have hlt : (A ∪ B).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    rcases hsA with h | h <;> omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_union, not_or] at hw
  obtain ⟨hi, hd⟩ := common_split hA hB hw.1 hw.2 hm hs hne
  have h4 : 0 < (A \ B).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    exact fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hs.ge)
  have h5 := hcard _ hi
  have h6 := hcard _ hd
  have h7 := hmin _ hi
  have h8 := hmin _ hd
  rcases hsA with h | h
  · omega
  · have h9 : (A ∩ B).card = 4 ∨ (A \ B).card = 4 := by omega
    rcases h9 with h9 | h9
    · rw [h9] at h7
      have := h7 rfl le_rfl (by omega)
      omega
    · rw [h9] at h8
      have := h8 rfl le_rfl (by omega)
      omega

/-- One of a common interval and its complement is designated. -/
theorem exists_designated (hI : IntervalsStatement) (hπ : IsBlockSnark π m) (hn : n = 5 + m)
    {I : Finset (Fin n)} (h : CommonInterval π I) (h4 : 4 ≤ I.card) (h4' : I.card + 4 ≤ n) :
    ∃ D, CommonInterval π D ∧ IsSize n D.card ∧ (D = I ∨ D = Iᶜ) := by
  obtain ⟨hm4, hm2, -, -, hmin⟩ := hπ.min
  obtain ⟨hcompl, -⟩ := hI n π (by omega) hπ.adj
  have hc := (hcompl I h).1
  have h1 := Finset.card_add_card_compl I
  rw [Fintype.card_fin] at h1
  have h2 := hmin I h
  have h3 := hmin _ hc
  have h5 : IsSize n I.card ∨ IsSize n Iᶜ.card := by
    unfold IsSize
    rcases Nat.mod_two_eq_zero_or_one I.card with hp | hp
    · have := h2 hp h4 h4'
      omega
    · have := h3 (by omega) (by omega) (by omega)
      omega
  rcases h5 with h5 | h5
  · exact ⟨I, h, h5, .inl rfl⟩
  · exact ⟨Iᶜ, hc, h5, .inr rfl⟩

/-- Lemma 13.7 (`jt:lem:twocuts`). -/
theorem twoCutsStatement (hI : IntervalsStatement) : TwoCutsStatement := by
  intro n m π hπ hn x y I h
  choose D hD hs hDI using fun j ↦
    exists_designated hI hπ hn (h j).1 (h j).2.1 (h j).2.2.1
  have hxy : ∀ j, (D j = I j ∧ x ∈ D j) ∨ (D j = (I j)ᶜ ∧ y ∈ D j) := by
    intro j
    rcases hDI j with h' | h'
    · exact .inl ⟨h', h' ▸ (h j).2.2.2.1⟩
    · exact .inr ⟨h', by rw [h', Finset.mem_compl]; exact (h j).2.2.2.2⟩
  have hx : ∀ i j, D i = I i ∧ x ∈ D i → D j = I j ∧ x ∈ D j → I i = I j := fun i j hi hj ↦ by
    rw [← hi.1, ← hj.1]
    exact eq_of_meet hI hπ hn (hD i) (hD j) (hs i) (hs j) hi.2 hj.2
  have hy : ∀ i j, D i = (I i)ᶜ ∧ y ∈ D i → D j = (I j)ᶜ ∧ y ∈ D j → I i = I j :=
    fun i j hi hj ↦ by
      rw [← compl_inj_iff, ← hi.1, ← hj.1]
      exact eq_of_meet hI hπ hn (hD i) (hD j) (hs i) (hs j) hi.2 hj.2
  rcases hxy 0 with h0 | h0 <;> rcases hxy 1 with h1 | h1 <;> rcases hxy 2 with h2 | h2
  · exact .inl (hx _ _ h0 h1)
  · exact .inl (hx _ _ h0 h1)
  · exact .inr (.inl (hx _ _ h0 h2))
  · exact .inr (.inr (hy _ _ h1 h2))
  · exact .inr (.inr (hx _ _ h1 h2))
  · exact .inr (.inl (hy _ _ h0 h2))
  · exact .inl (hy _ _ h0 h1)
  · exact .inl (hy _ _ h0 h1)

theorem mem_over {I : Finset (Fin n)} {v : Bool × Fin n} : v ∈ over π I ↔ lab π v ∈ I := by
  simp [over]

/-- Lemma 13.8 (`jt:lem:threepaths`). -/
theorem threePathsStatement (hI : IntervalsStatement) (hS : SignedPairStatement.{0, 0})
    (hJ : JointCutsStatement.{0, 0}) (hT : TwoCutsStatement) : ThreePathsStatement := by
  intro n m π hπ hn ⟨M, p, q, idx, odd, c, h⟩
  by_contra hno
  have hm4 := hπ.min.1
  obtain ⟨hcompl, -, hcyc, hcuts, -⟩ := hI n π (by omega) hπ.adj
  have hdeg : ∀ v, (permGraph π).degree v = 3 := fun v ↦ Path.degree_perm v
  have hmiss := missed_eq hdeg h
  have key : ∀ i, ∃ I : Finset (Fin n), (CommonInterval π I ∧ 4 ≤ I.card ∧ I.card + 4 ≤ n ∧
      lab π p ∈ I ∧ lab π q ∉ I) ∧
      ∀ e, Crosses (permGraph π) (over π I) e → e ∉ pick M idx odd i := by
    intro i
    obtain ⟨F, U, hFU⟩ := hS _ _ (permGraph π) hdeg M (pick M idx odd i) c h.matching h.card
      h.bip (pick_disjoint i) (pick_perfect h i)
    obtain ⟨X, hX, hX4, hX1, hXe⟩ := hJ _ _ (permGraph π) hdeg hcyc _ _ _ F U hFU
      (fun hadm ↦ hno ⟨M, _, c, F, U, hFU, hadm⟩)
    obtain ⟨I, hIc, h4, h4', rfl⟩ := (hcuts X).mp ⟨hX, hX4⟩
    rw [hmiss] at hX1
    by_cases hp : lab π p ∈ I
    · have hq : lab π q ∉ I := by
        intro hq
        rw [Finset.inter_eq_left.mpr, Finset.card_pair h.ne] at hX1
        · omega
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact mem_over.mpr hp
          · rw [Finset.mem_singleton.mp hv]; exact mem_over.mpr hq
      exact ⟨I, ⟨hIc, h4, h4', hp, hq⟩, fun e he ↦ (hXe e he).2.1⟩
    · have hq : lab π q ∈ I := by
        by_contra hq
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (hX1 ▸ Nat.one_pos)
        obtain ⟨hv, hv'⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hp (mem_over.mp hv')
        · rw [Finset.mem_singleton.mp hv] at hv'
          exact hq (mem_over.mp hv')
      have h1 := Finset.card_add_card_compl I
      rw [Fintype.card_fin] at h1
      refine ⟨Iᶜ, ⟨(hcompl I hIc).1, by omega, by omega, by simpa using hp, by simpa using hq⟩,
        fun e he ↦ (hXe e ?_).2.1⟩
      rw [(hcompl I hIc).2] at he
      unfold Crosses at he ⊢
      simp only [Finset.mem_compl] at he
      tauto
  choose I hIi hIe using key
  have hfin : ∀ i j, i ≠ j → I i ≠ I j := by
    intro i j hij hEq
    obtain ⟨e, he, h' | h'⟩ := exists_mem_pick h (Y := over π (I i))
      (mem_over.mpr (hIi i).2.2.2.1) (fun hq ↦ (hIi i).2.2.2.2 (mem_over.mp hq)) hij
    · exact hIe i e he h'
    · exact hIe j e (hEq ▸ he) h'
  rcases hT n m π hπ hn _ _ I hIi with h' | h' | h'
  · exact hfin 0 1 (by decide) h'
  · exact hfin 0 2 (by decide) h'
  · exact hfin 1 2 (by decide) h'

end JTheta
end FrankPermutation
end GraphPuzzles
