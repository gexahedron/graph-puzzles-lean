module

public import GraphPuzzles.NineHalves.Cut

@[expose] public section

/-! # Exact matching deficits when a hole moves or two holes meet -/

namespace GraphPuzzles.NineHalves

variable {α : Type*} [DecidableEq α]

def retained (H : Shore α) (g e : Bool) (v : α) : Bool :=
  decide (v ≠ (H.row g).tip e ∧ v ≠ H.t)

def expose (s : α → Bool) (x v : α) := if v = x then false else s v

structure Deficit (H : Shore α) (m : Bool → α → ℕ) (s : α → Bool) (a b : Bool × α) : Prop where
  memA : a.2 ∈ (H.row a.1).set
  memB : b.2 ∈ (H.row b.1).set
  count : ∀ c v, v ∈ (H.row c).set → m c v + (s v).toNat +
      (if (c,v) = a then 1 else 0) + (if (c,v) = b then 1 else 0) = 1

namespace Deficit
variable {H : Shore α} {m : Bool → α → ℕ} {s : α → Bool} {a b : Bool × α}

theorem init (H : Shore α) (g e : Bool) :
    Deficit H (H.rimCount (oneFlag g e)) (retained H g e) (!g,(H.row g).tip e) (H.J,H.t) where
  memA := H.mem _ (H.tip_full _ _)
  memB := H.t_mem
  count c v hv := by
    rw [H.one_count]
    have hn := H.tip_ne g e
    by_cases h : v = H.t
    · subst v
      have hh := (H.label_or hv H.split).1
      simp [retained,hh,Ne.symm hn]
    by_cases h' : v = (H.row g).tip e
    · subst v; cases c <;> cases g <;> simp [retained,h]
    · simp [retained,h,h']

theorem swap (h : Deficit H m s a b) : Deficit H m s b a where
  memA := h.memB
  memB := h.memA
  count c v hv := by have := h.count c v hv; omega

theorem advance {M : Cut H} (h : Deficit H m s (M.c,M.v) b)
    (hu : M.u ∈ H.full) (hs : s M.u = true) :
    Deficit H (M.inc m) (expose s M.u) (!M.c,M.u) b where
  memA := H.mem _ hu
  memB := h.memB
  count c v hv := by
    have hh := h.count c v hv
    have hd : (if (c,v) = (M.c,M.u) then 1 else 0) + (expose s M.u v).toNat +
        (if (c,v) = (!M.c,M.u) then 1 else 0) = (s v).toNat := by
      by_cases he : v = M.u
      · subst v; cases c <;> cases hc : M.c <;> simp [expose,hs]
      · simp [expose,he]
    unfold Cut.inc
    omega

theorem join {M : Cut H} (h : Deficit H m s (M.c,M.v) b) (hb : (M.c,M.u) = b)
    (c : Bool) (v : α) (hv : v ∈ (H.row c).set) : M.inc m c v + (s v).toNat = 1 := by
  have hh := h.count c v hv
  rw [Cut.inc,hb]
  omega

variable [Fintype α]

theorem realize {z : Bool → α → Bool} {f : Bool → Bool → Bool}
    (h : Deficit H m s a b) (hp : H.Plan z m f s) : H.Has 2 (H.face z f s) := by
  have hn : a ≠ b := by
    intro he
    have hh := h.count _ _ h.memA
    simp [← he] at hh
  have hh := hp.exactly {a,b} (by
    intro c v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with he|he
    · exact (show (c,v).2 ∈ (H.row (c,v).1).set by rw [he]; exact h.memA)
    · exact (show (c,v).2 ∈ (H.row (c,v).1).set by rw [he]; exact h.memB)) (by
    intro c v hv
    have hh := h.count c v hv
    simp only [Finset.mem_insert,Finset.mem_singleton]
    split_ifs at * <;> grind)
  exact hh.has (by simp [hn])

end Deficit
end GraphPuzzles.NineHalves
