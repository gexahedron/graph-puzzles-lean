module

public import GraphPuzzles.SignedPermutationSnarks.Statements

@[expose] public section

/-!
# The integral max-flow min-cut theorem

Ford and Fulkerson's theorem on a finite vertex type, by augmenting an integral flow of maximal
value along a residual path without repeated vertices.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Mfmc

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The net outflow of `f` at `v`. -/
def net (f : V → V → ℕ) (v : V) : ℤ := ∑ b, (f v b : ℤ) - ∑ a, (f a v : ℤ)

/-- The pair `(a, b)` is residual: one more unit can be sent from `a` to `b`. -/
def Res (cap f : V → V → ℕ) (a b : V) : Prop := f a b < cap a b ∨ 0 < f b a

/-- `NPath r t a S`: there is an `r`-path from `a` to `t` without repeated vertices, whose
vertex set is `S`. -/
inductive NPath (r : V → V → Prop) (t : V) : V → Finset V → Prop
  | nil : NPath r t t {t}
  | cons {a b : V} {S : Finset V} : r a b → NPath r t b S → a ∉ S → NPath r t a (insert a S)

omit [Fintype V] in
theorem NPath.start_mem {r : V → V → Prop} {t a : V} {S : Finset V} (h : NPath r t a S) :
    a ∈ S := by
  cases h <;> simp

omit [Fintype V] in
/-- Every vertex of a path starts a path. -/
theorem NPath.suffix {r : V → V → Prop} {t a b : V} {S : Finset V} (h : NPath r t b S)
    (ha : a ∈ S) : ∃ S', NPath r t a S' := by
  induction h with
  | nil =>
    rw [Finset.mem_singleton] at ha
    subst ha
    exact ⟨_, .nil⟩
  | cons hr hp hn ih =>
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact ⟨_, .cons hr hp hn⟩
    · exact ih ha

omit [Fintype V] in
theorem exists_nPath {r : V → V → Prop} {t a : V} (h : Relation.ReflTransGen r a t) :
    ∃ S, NPath r t a S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, .nil⟩
  | @head a b hab _ ih =>
    obtain ⟨S, hS⟩ := ih
    by_cases ha : a ∈ S
    · exact hS.suffix ha
    · exact ⟨_, .cons hab hS ha⟩

/-- Changing `f` by `c` at the pair `(a, b)` changes the net outflows by `c` at `a` and
by `-c` at `b`. -/
theorem net_change {f g : V → V → ℕ} {a b : V} {c : ℤ}
    (h : ∀ x y, (g x y : ℤ) = f x y + if x = a then (if y = b then c else 0) else 0) (v : V) :
    net g v = net f v + (if v = a then c else 0) - (if v = b then c else 0) := by
  have h1 : ∑ y, (g v y : ℤ) = ∑ y, (f v y : ℤ) + if v = a then c else 0 := by
    simp only [h, Finset.sum_add_distrib]
    split_ifs <;> simp
  have h2 : ∑ x, (g x v : ℤ) = ∑ x, (f x v : ℤ) + if v = b then c else 0 := by
    simp only [h, Finset.sum_add_distrib]
    simp
  unfold net
  rw [h1, h2]
  ring

/-- One unit can be pushed along a residual pair, changing `f` only between its two vertices. -/
theorem push_pair {cap f : V → V → ℕ} {a b : V} (hf : ∀ x y, f x y ≤ cap x y)
    (hr : Res cap f a b) :
    ∃ g : V → V → ℕ, (∀ x y, g x y ≤ cap x y) ∧
      (∀ v, net g v = net f v + (if v = a then 1 else 0) - (if v = b then 1 else 0)) ∧
      ∀ x y, g x y ≠ f x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases hr with hr | hr
  · refine ⟨fun x y => f x y + if x = a then (if y = b then 1 else 0) else 0, ?_, ?_, ?_⟩
    · intro x y
      have := hf x y
      dsimp only
      split_ifs with h1 h2
      · subst h1 h2; omega
      · omega
      · omega
    · exact net_change (c := 1) (by intro x y; push_cast; rfl)
    · intro x y h
      dsimp only at h
      split_ifs at h with h1 h2
      · exact .inl ⟨h1, h2⟩
      · exact absurd rfl h
      · exact absurd rfl h
  · refine ⟨fun x y => f x y - if x = b then (if y = a then 1 else 0) else 0, ?_, ?_, ?_⟩
    · intro x y
      exact (Nat.sub_le _ _).trans (hf x y)
    · intro v
      rw [net_change (f := f) (a := b) (b := a) (c := -1)]
      · split_ifs <;> ring
      · intro x y
        split_ifs with h1 h2
        · subst h1 h2; omega
        · simp
        · simp
    · intro x y h
      dsimp only at h
      split_ifs at h with h1 h2
      · exact .inr ⟨h1, h2⟩
      · exact absurd rfl h
      · exact absurd rfl h

/-- One unit can be pushed along a residual path without repeated vertices. -/
theorem push_path {cap f : V → V → ℕ} {t a : V} {S : Finset V}
    (hf : ∀ x y, f x y ≤ cap x y) (hp : NPath (Res cap f) t a S) :
    ∃ g : V → V → ℕ, (∀ x y, g x y ≤ cap x y) ∧
      (∀ v, net g v = net f v + (if v = a then 1 else 0) - (if v = t then 1 else 0)) ∧
      ∀ x y, g x y ≠ f x y → x ∈ S ∧ y ∈ S := by
  induction hp with
  | nil => exact ⟨f, hf, fun v => by ring, fun x y h => absurd rfl h⟩
  | @cons a b S hr hp hn ih =>
    obtain ⟨g, hg, hnet, hS⟩ := ih
    have e1 : g a b = f a b := by
      by_contra h
      exact hn (hS _ _ h).1
    have e2 : g b a = f b a := by
      by_contra h
      exact hn (hS _ _ h).2
    have hr' : Res cap g a b := by
      unfold Res at hr ⊢
      rwa [e1, e2]
    obtain ⟨g', hg', hnet', hS'⟩ := push_pair hg hr'
    refine ⟨g', hg', fun v => ?_, fun x y h => ?_⟩
    · rw [hnet', hnet]
      ring
    · have hb := hp.start_mem
      by_cases h' : g' x y = g x y
      · rw [h'] at h
        exact ⟨Finset.mem_insert_of_mem (hS _ _ h).1, Finset.mem_insert_of_mem (hS _ _ h).2⟩
      · rcases hS' _ _ h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hb]

/-- The net outflow of a set is the net flow across its boundary. -/
theorem sum_net (f : V → V → ℕ) (W : Finset V) :
    ∑ v ∈ W, net f v = ∑ a ∈ W, ∑ b ∈ Wᶜ, ((f a b : ℤ) - f b a) := by
  have h : ∀ v, net f v = ∑ b ∈ W, ((f v b : ℤ) - f b v) + ∑ b ∈ Wᶜ, ((f v b : ℤ) - f b v) := by
    intro v
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib]
    rfl
  have h0 : ∑ a ∈ W, ∑ b ∈ W, ((f a b : ℤ) - f b a) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  simp only [h, Finset.sum_add_distrib]
  rw [h0, zero_add]

omit [DecidableEq V] in
/-- There are finitely many functions below the capacities. -/
theorem finite_le (cap : V → V → ℕ) : {f : V → V → ℕ | ∀ a b, f a b ≤ cap a b}.Finite := by
  have h := Set.Finite.pi' (fun a => Set.Finite.pi' (fun b => Set.finite_Iic (cap a b)))
  exact h

/-- **The integral max-flow min-cut theorem** (Ford and Fulkerson). -/
theorem maxFlowMinCutStatement : MaxFlowMinCutStatement := by
  classical
  intro V _ _ cap s t hst
  let F : Set (V → V → ℕ) :=
    {f | (∀ a b, f a b ≤ cap a b) ∧ ∀ v, v ≠ s → v ≠ t → net f v = 0}
  have hfin : F.Finite := (finite_le cap).subset fun f hf => hf.1
  have hne : F.Nonempty := ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, fun v _ _ => by simp [net]⟩
  obtain ⟨f, hfF, hmax⟩ := hfin.toFinset.exists_max_image (fun f => net f s)
    (hfin.toFinset_nonempty.2 hne)
  obtain ⟨hcap, hcons⟩ := hfin.mem_toFinset.1 hfF
  let W : Finset V := Finset.univ.filter fun v => Relation.ReflTransGen (Res cap f) s v
  have hW : ∀ v, v ∈ W ↔ Relation.ReflTransGen (Res cap f) s v := fun v => by simp [W]
  have hs : s ∈ W := (hW s).2 .refl
  have ht : t ∉ W := by
    intro ht
    obtain ⟨S, hS⟩ := exists_nPath ((hW t).1 ht)
    obtain ⟨g, hg, hnet, -⟩ := push_path hcap hS
    have h1 := hmax g (hfin.mem_toFinset.2
      ⟨hg, fun v hvs hvt => by simp [hnet, hcons v hvs hvt, hvs, hvt]⟩)
    simp only [hnet, hst, ↓reduceIte] at h1
    omega
  refine ⟨f, W, hcap, fun v hvs hvt => ?_, hs, ht, ?_⟩
  · have h := hcons v hvs hvt
    unfold net at h
    have h' : ((∑ a, f a v : ℕ) : ℤ) = ((∑ b, f v b : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast h'
  · have h1 : ∑ v ∈ W, net f v = net f s :=
      Finset.sum_eq_single_of_mem s hs fun v hv hvs =>
        hcons v hvs fun h => ht (h ▸ hv)
    change net f s = _
    rw [← h1, sum_net]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hn : ¬ Res cap f a b := fun h =>
      Finset.mem_compl.1 hb ((hW b).2 (((hW a).1 ha).tail h))
    unfold Res at hn
    have := hcap a b
    omega

end Mfmc
end SignedPermutationSnarks
end GraphPuzzles
