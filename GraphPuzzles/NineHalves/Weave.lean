module

public import GraphPuzzles.NineHalves.Thread
public import GraphPuzzles.NineHalves.Release

@[expose] public section

/-! # Putting the row signs and marked spokes together -/

namespace GraphPuzzles.NineHalves

def ends5 (b : Bool → Bool → Pin) (t : Pin) : Pattern :=
  ![b false false,b false true,b true false,b true true,t]

@[simp] theorem ends5_rim (b : Bool → Bool → Pin) (t : Pin) (c e : Bool) :
    ends5 b t (rim c e) = b c e := by cases c <;> cases e <;> rfl
@[simp] theorem ends5_t (b : Bool → Bool → Pin) (t : Pin) : ends5 b t 4 = t := rfl

namespace Shore
variable {α : Type*}

def face (H : Shore α) (z : Bool → α → Bool) (b : Bool → Bool → Bool) (s : α → Bool) : Pattern :=
  ends5 (fun c e ↦ pin (z c ((H.row c).tip e)) (b c e)) (pin (z H.J H.t) (s H.t))

structure Plan (H : Shore α) (z : Bool → α → Bool) (m : Bool → α → ℕ)
    (b : Bool → Bool → Bool) (s : α → Bool) : Prop where
  rows : ∀ c, (H.row c).Thread (z c) (m c) (b c)
  balance : ∀ v ∈ H.full, s v = false → z false v ≠ z true v

variable {H : Shore α} {z : Bool → α → Bool} {m : Bool → α → ℕ}
  {b : Bool → Bool → Bool} {s : α → Bool}

theorem Plan.build (h : H.Plan z m b s)
    (hdeg : ∀ c v, v ∈ (H.row c).set → m c v + (s v).toNat ≤ 1) :
    ∃ w, H.Valid w ∧ H.out w = H.face z b s ∧
      (∀ c v, v ∈ (H.row c).set → (w c v).wt = m c v + (s v).toNat) ∧
      ∀ c v, (w c v).s = s v := by
  choose l r hr hm h0 h1 using h.rows
  let w : Board α := fun c v ↦ ⟨z c v,l c v,r c v,s v⟩
  have hw (c v) (hv : v ∈ (H.row c).set) : (w c v).wt = m c v + (s v).toNat := by
    simp only [w,Cell.wt,hm _ _ hv]
  refine ⟨w,⟨fun c v hv ↦ (hw _ _ hv).le.trans (hdeg _ _ hv),hr,
    fun v hv ↦ pin_opp.mpr ⟨rfl,h.balance v hv⟩⟩,?_,hw,fun _ _ ↦ rfl⟩
  funext t
  induction t using by_stub with
  | h c e => cases e <;> simp [face,w,Cell.left,Cell.right,h0,h1]
  | hs => rfl

theorem Plan.full (h : H.Plan z m b s)
    (hdeg : ∀ c v, v ∈ (H.row c).set → m c v + (s v).toNat = 1) :
    H.Full (H.face z b s) := by
  obtain ⟨w,hw,he,hd,-⟩ := h.build (fun c v hv ↦ (hdeg c v hv).le)
  exact ⟨w,hw,fun c v hv ↦ (hd _ _ hv).trans (hdeg _ _ hv),he⟩

variable [Fintype α] [DecidableEq α]

def Exact (H : Shore α) (a : Pattern) (S : Finset (Bool × α)) (s : α → Bool) :=
  ∃ w, H.Valid w ∧ H.holes w = S ∧ H.out w = a ∧ ∀ c v, (w c v).s = s v

theorem Plan.exactly (h : H.Plan z m b s) (S : Finset (Bool × α))
    (hmem : ∀ c v, (c,v) ∈ S → v ∈ (H.row c).set)
    (hdeg : ∀ c v, v ∈ (H.row c).set →
      m c v + (s v).toNat = if (c,v) ∈ S then 0 else 1) :
    H.Exact (H.face z b s) S s := by
  obtain ⟨w,hw,he,hd,hs⟩ := h.build (fun c v hv ↦ by rw [hdeg _ _ hv]; split <;> decide)
  refine ⟨w,hw,?_,he,hs⟩
  ext ⟨c,v⟩
  rw [mem_holes]
  by_cases hv : v ∈ (H.row c).set
  · rw [hd _ _ hv,hdeg _ _ hv]; simp [hv]
  · simp [hv,mt (hmem c v) hv]

variable {a : Pattern} {S : Finset (Bool × α)} {k : ℕ}

theorem Exact.has (h : H.Exact a S s) (hc : S.card = k) : H.Has k a := by
  obtain ⟨w,hw,he,ha,-⟩ := h
  exact ⟨w,hw,by rwa [he],ha⟩

theorem Exact.all (h : H.Exact a S s) (hc : S.card = k) (hs : ∀ v ∈ H.full, s v = false) :
    H.Offers k a := by
  obtain ⟨w,hw,he,ha,h'⟩ := h
  exact ⟨w,hw,by rwa [he],ha,.inl fun v hv ↦ (h' _ _).trans (hs _ hv)⟩

theorem Exact.protected (h : H.Exact a S s) (hc : S.card = k)
    (hp : ∀ c v, (c,v) ∈ S → ∃ i, H.site i = (c,v) ∨ (H.site i = (!c,v) ∧ a i = none)) :
    H.Offers k a := by
  obtain ⟨w,hw,he,ha,-⟩ := h
  refine ⟨w,hw,by rwa [he],ha,.inr fun c v hv hz ↦ ?_⟩
  rw [Protected,ha]
  exact hp _ _ (he ▸ mem_holes.mpr ⟨hv,hz⟩)

theorem Exact.close (h : H.Exact a {H.site 4} s) :
    H.Full (Function.update a 4 none) := by
  obtain ⟨w,hw,he,rfl,-⟩ := h
  exact hw.cover 4 he

theorem Plan.single (h : H.Plan z m b s) (d : Bool) (u : α)
    (hu : u ∈ (H.row d).set)
    (hdeg : ∀ c v, v ∈ (H.row c).set →
      m c v + (s v).toNat = if c = d ∧ v = u then 0 else 1) :
    H.Exact (H.face z b s) {(d,u)} s := by
  apply h.exactly
  · intro c v hv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hv)
    exact hu
  · intro c v hv; simpa using hdeg _ _ hv

end Shore
end GraphPuzzles.NineHalves
