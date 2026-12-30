module

public import GraphPuzzles.NineHalves.Pins
public import GraphPuzzles.NineHalves.Rows

@[expose] public section

/-! # A shore in local coordinates

Row false has odd length, row true has even length. The longer row J
has one extra label t in its interior. Labels are taken from the ambient
set so a full spoke is identified simply by its common label. -/

namespace GraphPuzzles.NineHalves

structure Shore (α : Type*) where
  row : Bool → Row α
  full : Finset α
  t : α
  J : Bool
  large : 4 ≤ full.card
  split : t ∉ full
  labels : ∀ c v, v ∈ (row c).set ↔ v ∈ full ∨ c = J ∧ v = t
  parity : ∀ c, (row c).n % 2 = (!c).toNat
  inside : 0 < (row J).idx t ∧ (row J).idx t + 1 < (row J).n

abbrev Board (α : Type*) := Bool → α → Cell

namespace Shore
variable {α : Type*} (H : Shore α) {v : α}

theorem mem (c : Bool) (hv : v ∈ H.full) : v ∈ (H.row c).set :=
  (H.labels _ _).mpr (.inl hv)

theorem t_mem : H.t ∈ (H.row H.J).set := (H.labels _ _).mpr (.inr ⟨rfl,rfl⟩)

theorem t_not : H.t ∉ (H.row (!H.J)).set := by simp [H.labels,H.split]

theorem label_or {c : Bool} (hv : v ∈ (H.row c).set) (hn : v ∉ H.full) :
    c = H.J ∧ v = H.t := ((H.labels c v).mp hv).resolve_left hn

theorem short : (H.row (!H.J)).set = H.full := by ext v; simp [H.labels]

theorem long [DecidableEq α] : (H.row H.J).set = insert H.t H.full := by
  ext v; simp [H.labels,or_comm]

theorem short_n : (H.row (!H.J)).n = H.full.card := by rw [← Row.card,H.short]

theorem long_n : (H.row H.J).n = H.full.card+1 := by
  classical
  rw [← Row.card,H.long,Finset.card_insert_of_notMem H.split]

theorem length (c : Bool) : (H.row c).n = H.full.card + (if c = H.J then 1 else 0) := by
  by_cases h : c = H.J
  · simp [h,H.long_n]
  have hc : c = !H.J := by cases c <;> cases hj : H.J <;> simp_all
  rw [hc]; simp [H.short_n]

theorem four_le (c : Bool) : 4 ≤ (H.row c).n := by
  rw [H.length c]; have := H.large; omega

theorem pos (c : Bool) : 0 < (H.row c).n := lt_of_lt_of_le (by decide) (H.four_le c)

theorem par : H.full.card % 2 = H.J.toNat := by
  have h := H.parity (!H.J)
  simpa [H.short_n] using h

theorem tip_full (c e : Bool) : (H.row c).tip e ∈ H.full := by
  by_contra hn
  obtain ⟨rfl,he⟩ := H.label_or ((H.row c).tip_mem (H.pos c) e) hn
  have hi := (H.row H.J).tip_pos (H.pos H.J) e
  rw [he] at hi
  have h := H.inside
  unfold Row.side at hi
  split at hi <;> omega

theorem tip_ne (c e : Bool) : (H.row c).tip e ≠ H.t :=
  fun h ↦ H.split (h ▸ H.tip_full c e)

def site : Stub → Bool × α :=
  ![(false,(H.row false).tip false), (false,(H.row false).tip true),
    (true,(H.row true).tip false), (true,(H.row true).tip true), (H.J,H.t)]

def slot : Stub → Slot := ![.l,.r,.l,.r,.s]

@[simp] theorem site_rim (c e : Bool) : H.site (rim c e) = (c,(H.row c).tip e) := by
  cases c <;> cases e <;> rfl

@[simp] theorem slot_rim (c e : Bool) : slot (rim c e) = if e then .r else .l := by
  cases c <;> cases e <;> rfl

@[simp] theorem site_t : H.site 4 = (H.J,H.t) := rfl
@[simp] theorem slot_t : slot 4 = .s := rfl

theorem site_mem (i : Stub) : (H.site i).2 ∈ (H.row (H.site i).1).set := by
  induction i using by_stub with
  | h c e => simpa using (H.row c).tip_mem (H.pos c) e
  | hs => exact H.t_mem

theorem site_inj : Function.Injective H.site := by
  intro i j
  induction i using by_stub <;> induction j using by_stub
  · rename_i c e d f
    simp only [site_rim,Prod.mk.injEq]
    rintro ⟨rfl,he⟩
    have := (H.row c).tips_ne (show 2 ≤ _ by have := H.four_le c; omega)
    cases e <;> cases f <;> first | rfl | contradiction | exact (this he.symm).elim
  · simp [tip_ne]
  · rename_i c e
    simp [Ne.symm (H.tip_ne c e)]
  · simp

def line (w : Board α) (c : Bool) (i : ℕ) := w c ((H.row c).get i)

structure Valid (H : Shore α) (w : Board α) : Prop where
  wt : ∀ c v, v ∈ (H.row c).set → (w c v).wt ≤ 1
  row : ∀ c i, i+1 < (H.row c).n → (H.line w c i).right = opp (H.line w c (i+1)).left
  spoke : ∀ u ∈ H.full, (w false u).spoke = opp (w true u).spoke

def out (w : Board α) : Pattern := fun t ↦
  (w (H.site t).1 (H.site t).2).emit (slot t)

@[simp] theorem out_l (w : Board α) (c : Bool) :
    H.out w (rim c false) = (w c ((H.row c).tip false)).left := by
  rw [out,site_rim,slot_rim]; rfl

@[simp] theorem out_r (w : Board α) (c : Bool) :
    H.out w (rim c true) = (w c ((H.row c).tip true)).right := by
  rw [out,site_rim,slot_rim]; rfl

@[simp] theorem out_t (w : Board α) : H.out w 4 = (w H.J H.t).spoke := rfl

def Complete (H : Shore α) (w : Board α) : Prop :=
  ∀ c v, v ∈ (H.row c).set → (w c v).wt = 1

def Full (a : Pattern) := ∃ w, H.Valid w ∧ H.Complete w ∧ H.out w = a

/-- A hole either touches the other shore or can reach it by a spoke
and an omitted boundary edge. -/
def Protected (w : Board α) (c : Bool) (v : α) : Prop :=
  ∃ i, H.site i = (c,v) ∨ (H.site i = (!c,v) ∧ H.out w i = none)

def Safe (w : Board α) : Prop :=
  (∀ v ∈ H.full, (w false v).s = false) ∨
    (∀ c v, v ∈ (H.row c).set → (w c v).wt = 0 → H.Protected w c v)

variable [Fintype α] [DecidableEq α]

def holes (w : Board α) : Finset (Bool × α) :=
  Finset.univ.filter fun v ↦ v.2 ∈ (H.row v.1).set ∧ (w v.1 v.2).wt = 0

def Has (k : ℕ) (a : Pattern) :=
  ∃ w, H.Valid w ∧ (H.holes w).card = k ∧ H.out w = a

def Offers (k : ℕ) (a : Pattern) :=
  ∃ w, H.Valid w ∧ (H.holes w).card = k ∧ H.out w = a ∧ H.Safe w

variable {H} {w : Board α} {k : ℕ} {a : Pattern}

@[simp] theorem mem_holes {c : Bool} :
    (c,v) ∈ H.holes w ↔ v ∈ (H.row c).set ∧ (w c v).wt = 0 := by simp [holes]

theorem Complete.empty (h : H.Complete w) : H.holes w = ∅ := by
  ext ⟨c,u⟩; rw [mem_holes]; simp only [Finset.notMem_empty, iff_false]
  exact fun ⟨hu,hw⟩ ↦ by have := h c u hu; omega

theorem Full.offers (h : H.Full a) : H.Offers 0 a := by
  obtain ⟨w,hw,hc,he⟩ := h
  exact ⟨w,hw,by simp [hc.empty],he,.inr fun c u hu h0 ↦ by have := hc c u hu; omega⟩

theorem Offers.has (h : H.Offers k a) : H.Has k a := by
  obtain ⟨w,hw,hc,he,-⟩ := h
  exact ⟨w,hw,hc,he⟩

theorem Full.has (h : H.Full a) : H.Has 0 a := h.offers.has

end Shore
end GraphPuzzles.NineHalves
