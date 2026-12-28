module

public import GraphPuzzles.FrankNonStrong.StatementsFinite
public import GraphPuzzles.FrankNonStrong.StatementsRim
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.FiveFlowOddness.ShoreFlowMain
public import GraphPuzzles.FrankPermutation.SecondMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemmas 5.13 and 5.14: simple cubic graphs, rims and gluing

The edges at a vertex of a rim, the place of an edge of a rim in a reading (`rimIdx`), closed
sequences of vertices as circuits, and the gluing of colourings of two shores.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-! ### Edges at a vertex -/

omit [DecidableEq V] [DecidableEq E] in
theorem joins_unique (hs : G.IsSimple) {e f : E} {a b : V} (he : G.Joins e a b)
    (hf : G.Joins f a b) : e = f := by
  refine hs.2 e f ?_
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hf
  · rw [h1, h2]; exact Or.symm hf

omit [DecidableEq V] [DecidableEq E] in
theorem joins_symm {e : E} {a b : V} (h : G.Joins e a b) : G.Joins e b a := h.symm

omit [DecidableEq V] [DecidableEq E] in
theorem joins_ne (hs : G.IsSimple) {e : E} {a b : V} (h : G.Joins e a b) : a ≠ b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hs.1 e
  · rw [← h1, ← h2]; exact (hs.1 e).symm

omit [DecidableEq V] [DecidableEq E] in
theorem atVertex_iff {e : E} {v : V} : AtVertex G e v ↔ ∃ x, G.Joins e v x := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, hi⟩⟩
  · rintro ⟨x, h | h⟩
    · exact ⟨0, h.1⟩
    · exact ⟨1, h.2⟩

omit [DecidableEq V] [DecidableEq E] in
theorem joins_ends {e : E} {a b c d : V} (h : G.Joins e a b) (h' : G.Joins e c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
  · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
  · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩

open Classical in
omit [DecidableEq E] in
theorem degreeIn_card (hs : G.IsSimple) (S : Finset E) (v : V) :
    G.degreeIn S v = (S.filter fun e ↦ AtVertex G e v).card := by
  rw [Second.degreeIn_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h := hs.1 e
  have hiff : AtVertex G e v ↔ G.endAt e 0 = v ∨ G.endAt e 1 = v := by
    unfold AtVertex; exact Fin.exists_fin_two
  by_cases h0 : G.endAt e 0 = v <;> by_cases h1 : G.endAt e 1 = v <;> simp [hiff, h0, h1]
  exact h (h0.trans h1.symm)

/-- Outside a set of degree two at `v` there is one edge at `v`. -/
theorem outside_unique (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3) {C : Finset E} {v : V}
    (hC : G.degreeIn C v = 2) :
    ∃ e, e ∉ C ∧ AtVertex G e v ∧ ∀ f, f ∉ C → AtVertex G f v → f = e := by
  classical
  have h1 := Iso.degreeIn_add_compl G C v
  rw [hC, hd, degreeIn_card hs] at h1
  have h2 : ((Cᶜ).filter fun e ↦ AtVertex G e v).card = 1 := by omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h2
  have hm : ∀ f, f ∈ (Cᶜ).filter (fun e ↦ AtVertex G e v) ↔ f = e := by
    intro f; rw [he, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_compl] at hm
  exact ⟨e, ((hm e).mpr rfl).1, ((hm e).mpr rfl).2, fun f h h' ↦ (hm f).mp ⟨h, h'⟩⟩

/-! ### The place of an edge in a reading -/

/-- The facts on a reading that are used: `r` is injective modulo `n`, and an edge of `C` at `r i`
leads to the next or to the previous vertex. -/
structure Rd (G : LoopMultigraph V E) (C : Finset E) (n : ℕ) (r : ℕ → V) : Prop where
  three : 3 ≤ n
  inj : ∀ i j, r i = r j ↔ i % n = j % n
  step : ∀ i, ∃ e ∈ C, G.Joins e (r i) (r (i + 1))
  edge : ∀ i, ∀ e ∈ C, ∀ x, G.Joins e (r i) x → x = r (i + 1) ∨ x = r (i + (n - 1))

theorem rd_of_reading (hR : ReadingStatement.{u, v}) (hs : G.IsSimple) {w : V} {C : Finset E}
    (hC : IsRim G w C) {r : ℕ → V} (hr : IsReading G C (Finset.univ.erase w) r) :
    Rd G C (Finset.univ.erase w).card r := by
  obtain ⟨h3, _, h⟩ := hR V E G C (Finset.univ.erase w) hs (by rw [hC.conn]; simp)
    fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv)
  obtain ⟨h1, _, _, _, h5⟩ := h r hr
  exact ⟨h3, h1, hr.step, h5⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Rd.inj_lt {C : Finset E} {n : ℕ} {r : ℕ → V} (h : Rd G C n r) {i j : ℕ} (hi : i < n)
    (hj : j < n) (e : r i = r j) : i = j := by
  have := (h.inj i j).mp e
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

omit [DecidableEq V] [DecidableEq E] in
theorem Rd.at_n {C : Finset E} {n : ℕ} {r : ℕ → V} (h : Rd G C n r) : r n = r 0 :=
  (h.inj n 0).mpr (by simp)

omit [DecidableEq V] [DecidableEq E] in
theorem Rd.idx_unique {C : Finset E} {n : ℕ} {r : ℕ → V} (h : Rd G C n r) {e : E} {i j : ℕ}
    (hi : i < n) (hj : j < n) (h1 : G.Joins e (r i) (r (i + 1)))
    (h2 : G.Joins e (r j) (r (j + 1))) : i = j := by
  have h3 := h.three
  rcases joins_ends h1 h2 with ⟨e1, _⟩ | ⟨e1, e2⟩
  · exact h.inj_lt hi hj e1
  · exfalso
    by_cases c1 : j + 1 = n
    · rw [c1, h.at_n] at e1
      have := h.inj_lt hi (by omega) e1
      subst this
      have := h.inj_lt (by omega) hj e2
      omega
    · have a1 := h.inj_lt hi (by omega) e1
      by_cases c2 : i + 1 = n
      · rw [c2, h.at_n] at e2
        have := h.inj_lt (by omega) hj e2
        omega
      · have := h.inj_lt (by omega) hj e2
        omega

open Classical in
/-- The place of the edge `e` of the rim: `e` joins `r i` and `r (i + 1)`. -/
noncomputable def rimIdx (G : LoopMultigraph V E) (n : ℕ) (r : ℕ → V) (e : E) : ℕ :=
  if h : ∃ i, i < n ∧ G.Joins e (r i) (r (i + 1)) then h.choose else 0

omit [DecidableEq V] [DecidableEq E] in
theorem Rd.rimIdx_eq {C : Finset E} {n : ℕ} {r : ℕ → V} (h : Rd G C n r) {e : E} {i : ℕ}
    (hi : i < n) (he : G.Joins e (r i) (r (i + 1))) : rimIdx G n r e = i := by
  have hex : ∃ i, i < n ∧ G.Joins e (r i) (r (i + 1)) := ⟨i, hi, he⟩
  unfold rimIdx
  simp only [hex, ↓reduceDIte]
  exact h.idx_unique hex.choose_spec.1 hi hex.choose_spec.2 he

omit [DecidableEq V] [DecidableEq E] in
/-- An edge of the rim at `r i` is the edge before or after `r i`. -/
theorem Rd.at_vertex {C : Finset E} {n : ℕ} {r : ℕ → V} (h : Rd G C n r) {e : E} {i : ℕ}
    (h1 : 1 ≤ i) (hi : i < n) (he : e ∈ C) (ha : AtVertex G e (r i)) :
    (rimIdx G n r e = i ∧ G.Joins e (r i) (r (i + 1))) ∨
      (rimIdx G n r e = i - 1 ∧ G.Joins e (r i) (r (i - 1))) := by
  obtain ⟨x, hx⟩ := atVertex_iff.mp ha
  rcases h.edge i e he x hx with rfl | rfl
  · exact Or.inl ⟨h.rimIdx_eq hi hx, hx⟩
  · right
    have e1 : r (i + (n - 1)) = r (i - 1) := by
      rw [h.inj, show i + (n - 1) = i - 1 + n by omega, Nat.add_mod_right]
    rw [e1] at hx
    refine ⟨h.rimIdx_eq (by omega) ?_, hx⟩
    rw [Nat.sub_add_cancel h1]
    exact joins_symm hx

/-! ### Closed sequences -/

/-- The degree sum of a vertex set. -/
theorem cut_add_inside (hd : ∀ v, G.degree v = 3) (S : Finset V) :
    cutCard G S + 2 * (Finset.univ.filter (Inside G S)).card = 3 * S.card := by
  have h := Second.sum_degreeIn G Finset.univ S
  have h1 : ∀ w ∈ S, G.degreeIn Finset.univ w = 3 := fun w _ ↦ by
    have := Iso.degreeIn_add_compl G Finset.univ w
    rw [hd] at this
    simpa [degreeIn] using this
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul] at h
  rw [mul_comm 3, h]
  unfold cutCard
  rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold Crosses Inside
  by_cases h0 : G.endAt e 0 ∈ S <;> by_cases h1 : G.endAt e 1 ∈ S <;> simp [h0, h1]

/-- A closed sequence of `m ≥ 3` different vertices contains a circuit. -/
theorem hasCycle_of_closed (hd : ∀ v, G.degree v = 3) {m : ℕ} (hm : 3 ≤ m)
    {q : ℕ → V} (hinj : ∀ i < m, ∀ j < m, q i = q j → i = j)
    (hadj : ∀ i < m, ∃ e, G.Joins e (q i) (q ((i + 1) % m))) :
    HasCycle G ((Finset.range m).image q) := by
  by_contra hcon
  have hcard : ((Finset.range m).image q).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact hinj i (by simpa using hi) j (by simpa using hj) e
  have hne : ((Finset.range m).image q).Nonempty := by
    rw [← Finset.card_pos, hcard]; omega
  have h1 := Forest.forestStatement V E G hd _ hne hcon
  have h2 := cut_add_inside hd ((Finset.range m).image q)
  have h3 : m ≤ (Finset.univ.filter (Inside G ((Finset.range m).image q))).card := by
    have h0 : ∃ e : E, True := by
      obtain ⟨e, _⟩ := hadj 0 (by omega)
      exact ⟨e, trivial⟩
    have hadj' : ∀ i, ∃ e, i < m → G.Joins e (q i) (q ((i + 1) % m)) := by
      intro i
      by_cases hi : i < m
      · obtain ⟨e, he⟩ := hadj i hi
        exact ⟨e, fun _ ↦ he⟩
      · exact ⟨h0.choose, fun h ↦ absurd h hi⟩
    choose ε hε using hadj'
    have hlt : ∀ i, (i + 1) % m < m := fun i ↦ Nat.mod_lt _ (by omega)
    have hcase : ∀ i < m, (i + 1 < m ∧ (i + 1) % m = i + 1) ∨ (i + 1 = m ∧ (i + 1) % m = 0) := by
      intro i hi
      by_cases h : i + 1 < m
      · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
      · have : i + 1 = m := by omega
        exact Or.inr ⟨this, by rw [this, Nat.mod_self]⟩
    calc m = ((Finset.range m).image ε).card := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro i hi j hj e
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          have a := hε i hi
          have b := hε j hj
          rw [← e] at b
          rcases joins_ends a b with ⟨e1, _⟩ | ⟨e1, e2⟩
          · exact hinj i hi j hj e1
          · have f1 := hinj i hi _ (hlt j) e1
            have f2 := hinj _ (hlt i) j hj e2
            rcases hcase i hi with c | c <;> rcases hcase j hj with d | d <;> omega
      _ ≤ _ := by
          refine Finset.card_le_card fun e he ↦ ?_
          rw [Finset.mem_image] at he
          obtain ⟨i, hi, rfl⟩ := he
          rw [Finset.mem_range] at hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have m1 : q i ∈ (Finset.range m).image q :=
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
          have m2 : q ((i + 1) % m) ∈ (Finset.range m).image q :=
            Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hlt i))
          unfold Inside
          rcases hε i hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
          · exact ⟨m1, m2⟩
          · exact ⟨m2, m1⟩
  rw [hcard] at h1 h2
  omega

/-! ### Gluing -/

/-- The edges at every vertex of `S` have different colours. -/
def ProperOn (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) : Prop :=
  ∀ v ∈ S, ∀ e f : E, e ≠ f → AtVertex G e v → AtVertex G f v → c e ≠ c f

omit [DecidableEq E] in
theorem glue {A : Finset V} {c c' : E → Fin 3} (h : ProperOn G A c) (h' : ProperOn G Aᶜ c')
    (hp : ∀ e ∈ ports G A, c e = c' e) : IsColourable G := by
  refine ⟨fun e ↦ if Meets G A e then c e else c' e, ?_⟩
  intro e f hef i j hij
  have ae : AtVertex G e (G.endAt e i) := ⟨i, rfl⟩
  have af : AtVertex G f (G.endAt e i) := ⟨j, hij.symm⟩
  have meets : ∀ e v, AtVertex G e v → v ∈ A → Meets G A e := by
    rintro e v ⟨i, rfl⟩ hv
    fin_cases i
    · exact Or.inl hv
    · exact Or.inr hv
  have out : ∀ e v, AtVertex G e v → v ∉ A →
      (if Meets G A e then c e else c' e) = c' e := by
    rintro e v ⟨i, rfl⟩ hv
    split_ifs with hm
    · refine hp e (ShoreFlow.mem_ports.mpr ?_)
      unfold Meets at hm
      unfold Crosses
      fin_cases i
      · exact Or.inr ⟨hv, hm.resolve_left hv⟩
      · exact Or.inl ⟨hm.resolve_right hv, hv⟩
    · rfl
  by_cases hv : G.endAt e i ∈ A
  · simp only [meets e _ ae hv, meets f _ af hv, ↓reduceIte]
    exact h _ hv e f hef ae af
  · simp only [out e _ ae hv, out f _ af hv]
    exact h' _ (Finset.mem_compl.mpr hv) e f hef ae af

/-- The permutation of the colours with `a ↦ a'`, `b ↦ b'`. -/
def recol (a b a' b' x : Fin 3) : Fin 3 := if x = a then a' else if x = b then b' else -(a' + b')

theorem recol_inj : ∀ a b a' b' x y : Fin 3, a ≠ b → a' ≠ b' →
    recol a b a' b' x = recol a b a' b' y → x = y := by decide

theorem third_colour : ∀ a b x : Fin 3, a ≠ b → x ≠ a → x ≠ b → x = -(a + b) := by decide

/-- A pair is not a state of both shores. -/
theorem not_both_states (hG : ¬ IsColourable G) {A : Finset V} {e f : E}
    (h : IsShoreState G A e f) (h' : IsShoreState G Aᶜ e f) : False := by
  obtain ⟨he, hf, hef, c, hc, o1, o2⟩ := h
  obtain ⟨_, _, _, c', hc', o3, o4⟩ := h'
  rw [ShoreFlow.ports_compl] at o3 o4
  have n1 : c e ≠ c f := o2 e he hef
  have n2 : c' e ≠ c' f := o4 e he hef
  refine hG (glue (A := A) (c := fun x ↦ recol (c e) (c f) (c' e) (c' f) (c x)) (c' := c') ?_
    hc'.1 ?_)
  · intro v hv x y hxy hx hy h
    exact hc.1 v hv x y hxy hx hy (recol_inj _ _ _ _ _ _ n1 n2 h)
  · intro x hx
    by_cases h1 : x = e
    · subst h1; simp [recol]
    · by_cases h2 : x = f
      · subst h2; simp [recol, Ne.symm n1]
      · have m1 : c x ≠ c e := o1 x hx h1
        have m2 : c x ≠ c f := o2 x hx h2
        simp only [recol, m1, m2, ↓reduceIte]
        exact (third_colour _ _ _ n2 (o3 x hx h1) (o4 x hx h2)).symm

end Finite
end FrankNonStrong
end GraphPuzzles
