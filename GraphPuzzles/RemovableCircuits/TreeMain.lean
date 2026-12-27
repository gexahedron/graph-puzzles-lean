module

public import GraphPuzzles.RemovableCircuits.TreeStep
public import GraphPuzzles.RemovableCircuits.TreeFacts

@[expose] public section

/-!
# The tree of a reducible normal form

`Tree.treeStatement`: a reducible normal form read from a common starting slot satisfies
`Geo.TreeFacts`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Tree

open MarkedPair

theorem T.hasLeaf_congr {α : Type} {sg sg' : α → Bool} (k : Bool) (t : T α)
    (h : ∀ a ∈ t.rP, sg a = sg' a) (ht : t.HasLeaf sg k) : t.HasLeaf sg' k := by
  induction t with
  | leaf a => exact (h a (by simp [T.rP])).symm.trans ht
  | node k' l r hl hr =>
    exact ⟨ht.1, ht.2.imp (hl fun a ha ↦ h a (by simp [T.rP, ha]))
      (hr fun a ha ↦ h a (by simp [T.rP, ha]))⟩

theorem T.sub_congr {α : Type} {sg sg' : α → Bool} (k : Bool) (t : T α)
    (h : ∀ a ∈ t.rP, sg a = sg' a) (ht : t.Sub sg k) : t.Sub sg' k := by
  induction t generalizing k with
  | leaf a => trivial
  | node k' l r hl hr =>
    exact ⟨ht.1.imp id (T.hasLeaf_congr k' (.node k' l r) h),
      hl _ (fun a ha ↦ h a (by simp [T.rP, ha])) ht.2.1,
      hr _ (fun a ha ↦ h a (by simp [T.rP, ha])) ht.2.2⟩

theorem path_range {S : Type} {p : S × Bool → S × Bool} {ε : S → Bool} (h : ℕ → S)
    (hl : ∀ m, p (h m, !ε (h m)) = (h (m + 1), ε (h (m + 1))) ∧
      p (h (m + 1), ε (h (m + 1))) = (h m, !ε (h m))) (n a : ℕ) :
    Path p ε (h a, !ε (h a)) ((List.range' (a + 1) n).map h)
      (h (a + n + 1), ε (h (a + n + 1))) := by
  induction n generalizing a with
  | zero => exact hl a
  | succ n ih =>
    rw [List.range'_succ, List.map_cons]
    refine ⟨hl a, ?_⟩
    have := ih (a + 1)
    rwa [show a + 1 + n + 1 = a + (n + 1) + 1 by omega] at this

variable {N : ℕ} (g : Geo N)

theorem ofNat_succ (m : ℕ) : Fin.ofNat (N + 1) (m + 1) = Fin.ofNat (N + 1) m + 1 := by
  apply Fin.ext
  simp [Fin.val_add]

theorem qpos_qsite (k : Fin (N + 1)) : g.qpos (g.qsite k) = k := by
  refine Fin.cases ?_ (fun h ↦ ?_) k
  · rfl
  · simp [Geo.qpos, Geo.qsite]

theorem link_p (m : ℕ) :
    g.toMarkedPair.p (Fin.ofNat (N + 1) m, true) = (Fin.ofNat (N + 1) (m + 1), false) ∧
      g.toMarkedPair.p (Fin.ofNat (N + 1) (m + 1), false) = (Fin.ofNat (N + 1) m, true) := by
  rw [ofNat_succ]
  constructor
  · simp [Geo.toMarkedPair]
  · simp [Geo.toMarkedPair, add_sub_cancel_right]

theorem link_q (m : ℕ) :
    g.toMarkedPair.q (g.qsite (Fin.ofNat (N + 1) m), !g.sign (g.qsite (Fin.ofNat (N + 1) m))) =
        (g.qsite (Fin.ofNat (N + 1) (m + 1)), g.sign (g.qsite (Fin.ofNat (N + 1) (m + 1)))) ∧
      g.toMarkedPair.q
          (g.qsite (Fin.ofNat (N + 1) (m + 1)), g.sign (g.qsite (Fin.ofNat (N + 1) (m + 1)))) =
        (g.qsite (Fin.ofNat (N + 1) m), !g.sign (g.qsite (Fin.ofNat (N + 1) m))) := by
  rw [ofNat_succ]
  constructor
  · simp [Geo.toMarkedPair, qpos_qsite]
  · simp [Geo.toMarkedPair, qpos_qsite, add_sub_cancel_right]

theorem range_map {S : Type} (h : Fin (N + 1) → S) :
    (List.range' (0 + 1) N).map (fun m ↦ h (Fin.ofNat (N + 1) m)) =
      (List.finRange N).map fun x ↦ h x.succ := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < N := by simpa using h2
    simp only [List.getElem_map, List.getElem_range', List.getElem_finRange]
    congr 1
    apply Fin.ext
    simp only [Fin.val_ofNat, Fin.val_succ, Fin.val_cast]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem ofNat_last : Fin.ofNat (N + 1) (0 + N + 1) = 0 := by
  apply Fin.ext; simp

/-- The two readings of a normal form with root sign zero. -/
theorem reads (h0 : g.sgRoot = false) :
    Reads g.toMarkedPair true ((List.finRange N).map Fin.succ) (fun _ ↦ false)
      ((List.finRange N).map fun h ↦ (g.ht.symm h).succ) g.sign := by
  have s0 : g.sign 0 = false := h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (List.nodup_finRange N).map (Fin.succ_injective N)
  · exact (List.nodup_finRange N).map ((Fin.succ_injective N).comp g.ht.symm.injective)
  · intro s
    rw [show g.toMarkedPair.root = 0 from rfl, ← Fin.exists_succ_eq]
    simp
  · intro s
    rw [show g.toMarkedPair.root = 0 from rfl, ← Fin.exists_succ_eq]
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨a, h⟩ ↦ ⟨_, h⟩, fun ⟨a, h⟩ ↦ ⟨g.ht a, by simpa using h⟩⟩
  · have := path_range (p := g.toMarkedPair.p) (ε := fun _ ↦ false)
      (fun m ↦ Fin.ofNat (N + 1) m) (link_p g) N 0
    rw [range_map (fun x ↦ x), ofNat_last] at this
    exact this
  · have := path_range (p := g.toMarkedPair.q) (ε := g.sign)
      (fun m ↦ g.qsite (Fin.ofNat (N + 1) m)) (link_q g) N 0
    rw [range_map (fun x ↦ g.qsite x)] at this
    simp only [ofNat_last] at this
    rw [show Fin.ofNat (N + 1) 0 = 0 from rfl, show g.qsite 0 = 0 from rfl, s0] at this
    exact this

/-- **Lemma.** A reducible normal form read from a common starting slot has an admissible tree. -/
theorem exists_admissible (h0 : g.sgRoot = false) (hr : Reducible g.toMarkedPair) (hN : 0 < N) :
    ∃ t : T (Fin N), Encodes g t ∧ t.Admissible g.sg := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hinv : ∀ k : Fin N, Function.invFun Fin.succ k.succ = k :=
    Function.leftInverse_invFun (Fin.succ_injective N)
  rcases hasTree_of_reducible hr _ _ _ _ _ (reads g h0) with h | ⟨t, t1, t2, t3⟩
  · have := congrArg List.length h
    simp at this; omega
  · refine ⟨t.bind fun a ↦ .leaf (Function.invFun Fin.succ a), ⟨?_, ?_⟩, ?_⟩
    · rw [T.bind_rP, t1]
      simp [T.rP, List.flatMap_map, hinv]
    · rw [T.bind_rQ, t2]
      simp only [T.rQ, List.flatMap_map, hinv]
      exact (List.map_eq_flatMap).symm
    · refine T.bind_sub (sg := fun a ↦ g.sg (Function.invFun Fin.succ a))
        (fun a ↦ .leaf (Function.invFun Fin.succ a)) (fun _ ↦ rfl) (fun _ _ ↦ trivial) false t
        (T.sub_congr false t (fun a ha ↦ ?_) t3)
      rw [t1] at ha
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      rw [hinv, Bool.false_xor]
      rfl

/-- A reducible normal form read from a common starting slot has the consequences of an
admissible tree. -/
theorem treeStatement : TreeStatement := by
  intro N g h0 hr
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ ⟨x, _⟩ ↦ x.elim0, fun x ↦ x.elim0, fun h ↦ absurd h (by omega),
      fun h ↦ absurd h (by omega)⟩
  · obtain ⟨t, h1, h2⟩ := exists_admissible g h0 hr hN
    exact treeFacts_of_admissible h1 h2

end Tree
end RemovableCircuits
end GraphPuzzles
