module

public import GraphPuzzles.NineHalves.S3UniBasic
public import GraphPuzzles.NineHalves.Cells

@[expose] public section

/-! # Paths in two partial matchings

An involution represents a partial matching, with a fixed point at each
unpaired place. The two matchings can leave the same vertex unpaired,
in which case its component is a one-vertex path with two ends. -/

namespace GraphPuzzles.NineHalves

structure Pairing (α : Type*) where
  run : α → α
  inv : Function.Involutive run

namespace Pairing

variable {α : Type*} (p q : Pairing α)

instance : CoeFun (Pairing α) (fun _ ↦ α → α) := ⟨run⟩

@[simp] theorem back (x : α) : p (p x) = x := p.inv x

def Changes (z : α → Bool) : Prop := ∀ x, p x ≠ x → z (p x) = !z x

/-- Replace a fixed point by a pair across the layers of a double cover. -/
noncomputable def doubled (x : α × Bool) : α × Bool := by
  classical
  exact (p x.1, if p x.1 = x.1 then !x.2 else x.2)

theorem doubled_inv : Function.Involutive p.doubled := by
  rintro ⟨x,b⟩
  by_cases h : p x = x
  · simp [doubled,h]
  · simp [doubled,h,Ne.symm h]

theorem doubled_ne (x : α × Bool) : p.doubled x ≠ x := by
  obtain ⟨x,b⟩ := x
  by_cases h : p x = x <;> simp [doubled,h]

theorem signs [Finite α] : ∃ z, p.Changes z ∧ q.Changes z := by
  obtain ⟨z,h,k⟩ := S3Uni.exists_two_colouring p.doubled_inv q.doubled_inv
    p.doubled_ne q.doubled_ne
  exact ⟨fun x ↦ z (x,false), fun x hx ↦ by simpa [doubled,hx] using h (x,false),
    fun x hx ↦ by simpa [doubled,hx] using k (x,false)⟩

/-- Connectivity is minimal closure under the two involutions. -/
def Reach (x y : α) : Prop :=
  ∀ C : α → Prop, (∀ v, C v → C (p v)) → (∀ v, C v → C (q v)) → C x → C y

variable {p q} {x y u : α}

theorem Reach.refl (p q : Pairing α) (x : α) : p.Reach q x x := fun _ _ _ h ↦ h

theorem Reach.left (h : p.Reach q x y) : p.Reach q x (p y) :=
  fun _ a b h' ↦ a y (h _ a b h')

theorem Reach.right (h : p.Reach q x y) : p.Reach q x (q y) :=
  fun _ a b h' ↦ b y (h _ a b h')

theorem Reach.trans (h : p.Reach q x y) (k : p.Reach q y u) : p.Reach q x u :=
  fun _ a b h' ↦ k _ a b (h _ a b h')

theorem Reach.symm (h : p.Reach q x y) : p.Reach q y x := by
  intro C a b hy
  by_contra hn
  exact h (fun u ↦ ¬ C u) (fun v hv k ↦ hv (by simpa using a (p v) k))
    (fun v hv k ↦ hv (by simpa using b (q v) k)) hn hy

variable [DecidableEq α]

def Stable (p : Pairing α) (S : Finset α) := ∀ v ∈ S, p v ∈ S

def ends (p : Pairing α) (S : Finset α) := S.filter fun v ↦ p v = v

@[simp] theorem mem_ends {S : Finset α} : x ∈ p.ends S ↔ x ∈ S ∧ p x = x :=
  Finset.mem_filter

omit [DecidableEq α] in
theorem Stable.mem {S : Finset α} (h : p.Stable S) : p x ∈ S ↔ x ∈ S :=
  ⟨fun k ↦ by simpa using h _ k, h x⟩

theorem Changes.ends_sum {z : α → Bool} (h : p.Changes z) {S : Finset α} (hs : p.Stable S) :
    ∑ x ∈ p.ends S, valSign (z x) = ∑ x ∈ S, valSign (z x) := by
  have he : ∑ x ∈ S.filter (fun v ↦ ¬ p v = v), valSign (z x) = 0 := by
    refine Finset.sum_involution (fun v _ ↦ p v) ?_ ?_ ?_ (fun _ _ ↦ p.back _)
    · intro v hv
      have hh := h v (Finset.mem_filter.mp hv).2
      simp [hh,valSign]
      cases z v <;> decide
    · exact fun _ hv _ ↦ (Finset.mem_filter.mp hv).2
    · intro v hv
      obtain ⟨h0,h1⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hs _ h0,by simpa using Ne.symm h1⟩
  unfold ends
  rw [← Finset.sum_filter_add_sum_filter_not S (fun v ↦ p v = v) (fun x ↦ valSign (z x)),he,
    add_zero]

variable [Fintype α]

noncomputable def comp (p q : Pairing α) (x : α) : Finset α := by
  classical
  exact Finset.univ.filter (p.Reach q x)

omit [DecidableEq α] in
@[simp] theorem mem_comp : y ∈ p.comp q x ↔ p.Reach q x y := by
  classical
  simp [comp]

omit [DecidableEq α] in
theorem self (p q : Pairing α) (x : α) : x ∈ p.comp q x :=
  mem_comp.mpr (Reach.refl _ _ _)

omit [DecidableEq α] in
theorem left (p q : Pairing α) (x : α) : p.Stable (p.comp q x) :=
  fun _ h ↦ mem_comp.mpr (mem_comp.mp h).left

omit [DecidableEq α] in
theorem right (p q : Pairing α) (x : α) : q.Stable (p.comp q x) :=
  fun _ h ↦ mem_comp.mpr (mem_comp.mp h).right

omit [DecidableEq α] in
theorem least {S : Finset α} (hp : p.Stable S) (hq : q.Stable S) (hx : x ∈ S) :
    p.comp q x ⊆ S := fun _ h ↦ mem_comp.mp h (· ∈ S) hp hq hx

/-- The available ends of a partial connected set consist of unpaired
places and edges whose partners are still outside the set. -/
private def room (p : Pairing α) (S : Finset α) :=
  S.filter fun v ↦ p v = v ∨ p v ∉ S

omit [Fintype α] in
private theorem room_add (p : Pairing α) (S : Finset α) (y : α) :
    (p.room (insert y S)).card ≤ (p.room S).card + 1 := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le y (p.room S))
  intro v hv
  obtain ⟨h,k⟩ := Finset.mem_filter.mp hv
  rcases Finset.mem_insert.mp h with rfl | h
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨h,k.imp_right fun hn h' ↦ hn (Finset.mem_insert_of_mem h')⟩)

omit [Fintype α] in
private theorem room_loss {S : Finset α} (hx : x ∈ S) (hy : p x ∉ S) :
    (p.room (insert (p x) S)).card < (p.room S).card := by
  have hn : p x ≠ x := fun h ↦ hy (h.symm ▸ hx)
  apply Finset.card_lt_card
  constructor
  · intro v hv
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_insert.mp h with rfl | h
    · simp [Ne.symm hn,hx] at k
    · exact Finset.mem_filter.mpr ⟨h,k.imp_right fun hn' h' ↦ hn' (Finset.mem_insert_of_mem h')⟩
  · intro h
    have hh := h (show x ∈ p.room S from Finset.mem_filter.mpr ⟨hx,.inr hy⟩)
    simp [room,hn] at hh

omit [Fintype α] in
private theorem room_le {S : Finset α} (h : p.Stable S) : p.room S = p.ends S := by
  ext v
  by_cases hv : v ∈ S
  · simp [room,hv,h v hv]
  · simp [room,hv]

/-- Every component has at most two ends, with multiplicity. -/
theorem at_most_two (p q : Pairing α) (x : α) :
    (p.ends (p.comp q x)).card + (q.ends (p.comp q x)).card ≤ 2 := by
  let C := p.comp q x
  let ok (S : Finset α) := x ∈ S ∧ S ⊆ C ∧ (p.room S).card + (q.room S).card ≤ 2
  classical
  let T := Finset.univ.filter ok
  have hm (S : Finset α) : S ∈ T ↔ ok S := by simp [T]
  have hs : ({x} : Finset α) ∈ T := by
    rw [hm]
    refine ⟨Finset.mem_singleton_self _,Finset.singleton_subset_iff.mpr (p.self q x),?_⟩
    have h1 (r : Pairing α) : r.room {x} ⊆ ({x} : Finset _) := Finset.filter_subset _ _
    simpa using Nat.add_le_add (Finset.card_le_card (h1 p)) (Finset.card_le_card (h1 q))
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image T Finset.card ⟨_,hs⟩
  obtain ⟨hx,hsc,hr⟩ := (hm S).mp hS
  have sat (v : α) (hv : v ∈ C)
      (hle : (p.room (insert v S)).card + (q.room (insert v S)).card ≤ 2) : v ∈ S := by
    by_contra hn
    have h := hmax (insert v S) ((hm _).mpr ⟨Finset.mem_insert_of_mem hx,
      Finset.insert_subset hv hsc,hle⟩)
    rw [Finset.card_insert_of_notMem hn] at h
    omega
  have hp : p.Stable S := by
    intro v hv
    by_contra hn
    have h1 := room_loss hv hn
    have h2 := room_add q S (p v)
    exact hn (sat _ (left p q x v (hsc hv)) (by omega))
  have hq : q.Stable S := by
    intro v hv
    by_contra hn
    have h1 := room_loss hv hn
    have h2 := room_add p S (q v)
    exact hn (sat _ (right p q x v (hsc hv)) (by omega))
  have he : S = p.comp q x := Finset.Subset.antisymm hsc (least hp hq hx)
  rw [room_le hp,room_le hq,he] at hr
  exact hr

end Pairing
end GraphPuzzles.NineHalves
