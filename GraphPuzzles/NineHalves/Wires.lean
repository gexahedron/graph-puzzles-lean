module

public import GraphPuzzles.NineHalves.Cut

@[expose] public section

/-! # Toggling the suffix after a marked rim edge -/

namespace GraphPuzzles.NineHalves

def borders {α : Type*} (H : Shore α) (b : Bool → Bool → Bool) (c : Bool) (i : ℕ) :=
  if i = 0 then b c false else if i = (H.row c).n then b c true else false

structure Wires {α : Type*} (H : Shore α) (z : Bool → α → Bool) (m : Bool → α → ℕ)
    (b : Bool → Bool → Bool) (f : Bool → ℕ → Bool) : Prop where
  alt : ∀ c i, i+1 < (H.row c).n → f c (i+1) = false →
    z c ((H.row c).get (i+1)) = !z c ((H.row c).get i)
  wt : ∀ c i, i < (H.row c).n → (f c i).toNat + (f c (i+1)).toNat = m c ((H.row c).get i)
  left : ∀ c, f c 0 = b c false
  right : ∀ c, f c (H.row c).n = b c true

namespace Wires

variable {α : Type*} {H : Shore α} {z : Bool → α → Bool} {m : Bool → α → ℕ}
    {b : Bool → Bool → Bool} {f : Bool → ℕ → Bool}

theorem plan (h : Wires H z m b f) {s : α → Bool}
    (hs : ∀ v ∈ H.full, s v = false → z false v ≠ z true v) : H.Plan z m b s :=
  ⟨fun c ↦ Row.thread_bonds (H.pos c) (f c) (h.alt c) (h.wt c) (h.left c) (h.right c),hs⟩

theorem clear (M : Cut H) (b : Bool → Bool → Bool) : borders H b M.c M.edge = false := by
  simp [borders,M.edge_bounds.1.ne',M.edge_bounds.2.ne]

variable [DecidableEq α]

theorem start (H : Shore α) (k : Bool → Bool) (b : Bool → Bool → Bool) :
    Wires H (H.wave k) (H.rimCount b) b (borders H b) where
  alt c i hi _ := by
    simp [Shore.wave,Row.wave,(H.row c).pos i (by omega),(H.row c).pos _ hi]
  wt c i hi := by
    have hh : (H.row c).get i = (H.row c).tip true ↔ i+1 = (H.row c).n := by
      change (H.row c).get i = (H.row c).get ((H.row c).n-1) ↔ _
      rw [(H.row c).eq hi (by omega)]; omega
    have hl : (H.row c).get i = (H.row c).tip false ↔ i = 0 :=
      (H.row c).eq (j:=0) hi (H.pos c)
    simp [borders,Shore.rimCount,Row.endpointCount,hh,hl,ne_of_lt hi,Bool.toNat]
    grind
  left c := by simp [borders]
  right c := by simp [borders,(H.pos c).ne']

theorem mark (h : Wires H z m b f) (M : Cut H) (hf : f M.c M.edge = false) :
    Wires H (M.flip z) (M.inc m) b (M.add f) where
  alt c i hi h' := by
    have hh : f c (i+1) = false ∧ ¬(c = M.c ∧ i+1 = M.edge) := by
      simpa only [Cut.add,Cut.hit,Bool.or_eq_false_iff,decide_eq_false_iff_not] using h'
    have he : M.after c ((H.row c).get (i+1)) = M.after c ((H.row c).get i) := by
      simp only [Cut.after,(H.row c).pos _ hi,(H.row c).pos i (by omega),decide_eq_decide]
      by_cases hc : c = M.c
      · have hne : i+1 ≠ M.edge := fun e ↦ hh.2 ⟨hc,e⟩
        simp only [hc,true_and]; omega
      · simp [hc]
    rw [Cut.flip,Cut.flip,he,h.alt _ _ hi hh.1]
    simp
  wt c i hi := by
    have eq (j : ℕ) : (M.add f c j).toNat = (f c j).toNat + (M.hit c j).toNat := by
      by_cases hc : c = M.c ∧ j = M.edge
      · simp [Cut.add,hc.1,hc.2,hf]
      · simp [Cut.add,Cut.hit,hc]
    rw [eq,eq,Cut.inc,← h.wt _ _ hi]
    have := M.weight c i hi
    omega
  left c := by simp [Cut.add,Cut.hit,M.edge_bounds.1.ne,h.left]
  right c := by
    by_cases hc : c = M.c
    · simp [Cut.add,Cut.hit,hc,M.edge_bounds.2.ne',h.right]
    · simp [Cut.add,Cut.hit,hc,h.right]

end Wires
end GraphPuzzles.NineHalves
