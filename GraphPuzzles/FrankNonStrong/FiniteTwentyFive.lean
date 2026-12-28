module

public import GraphPuzzles.FrankNonStrong.FiniteGraph

@[expose] public section

/-!
# Lemma 5.14: a shore of a cyclic five-edge cut of a counterexample has at least 25 vertices

The positions `1, …, 2 k + 1` of the interval lemma are identified with the shore. A colouring of the
graph `H` of the positions gives a colouring of the shore with the same terminals, and the pair
`μ`, `{l, s}` of Lemma 5.7 is a candidate.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

omit [DecidableEq E] in
theorem port_of_joins {A : Finset V} {e : E} {x y : V} (h : G.Joins e x y) (hx : x ∈ A)
    (hy : y ∉ A) : e ∈ ports G A ∧ innerEnd G A e = x := by
  rw [ShoreFlow.mem_ports]
  unfold Crosses innerEnd
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp [hx, hy]
  · rw [h1, h2]; simp [hx, hy]

omit [DecidableEq E] in
theorem not_port_of_joins {A : Finset V} {e : E} {x y : V} (h : G.Joins e x y) (hx : x ∈ A)
    (hy : y ∈ A) : e ∉ ports G A := by
  rw [ShoreFlow.mem_ports]
  unfold Crosses
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [hx, hy]

omit [DecidableEq E] in
theorem atVertex_innerEnd (A : Finset V) (e : E) :
    AtVertex G e (innerEnd G A e) := by
  unfold innerEnd
  split_ifs
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

omit [DecidableEq V] [DecidableEq E] in
theorem joins_of_two {e : E} {x y : V} (hx : AtVertex G e x) (hy : AtVertex G e y) (h : x ≠ y) :
    G.Joins e x y := by
  obtain ⟨z, hz⟩ := atVertex_iff.mp hx
  obtain ⟨t, ht⟩ := atVertex_iff.mp hy
  rcases joins_ends hz ht with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1 h
  · rwa [h2] at hz

/-- The positions of the five terminals. -/
def tpos (k l s h : ℕ) : Fin 5 → ℕ := ![1, l, s, h, 2 * k + 1]

/-- The conclusions of Lemma 5.7 (i), (ii) with the facts on the reading that are used. -/
structure Iv (G : LoopMultigraph V E) (A : Finset V) (w : V) (C : Finset E) (n : ℕ) (r : ℕ → V)
    (k : ℕ) (μ : ℕ → ℕ) (l s h : ℕ) : Prop where
  rd : Rd G C n r
  rim : IsRim G w C
  long : 2 * k + 3 ≤ n
  mem : ∀ y, y ∈ A ↔ ∃ x, 1 ≤ x ∧ x ≤ 2 * k + 1 ∧ r x = y
  out : w ∉ A
  distinct : DistinctPorts G A
  bl : 1 < l ∧ l < 2 * k + 1
  bs : 1 < s ∧ s < 2 * k + 1
  bh : 1 < h ∧ h < 2 * k + 1
  ls : l ≠ s
  ends : ∀ y, (∃ e ∈ ports G A, innerEnd G A e = y) ↔ ∃ i, y = r (tpos k l s h i)
  mate : ∀ x y, 1 ≤ x → x ≤ 2 * k + 1 → 1 ≤ y → y ≤ 2 * k + 1 → IsMate G w C (r x) (r y) → μ x = y
  chord : ∀ x, 1 ≤ x → x ≤ 2 * k + 1 → x ≠ l → x ≠ s → x ≠ h → IsMate G w C (r x) (r (μ x))

namespace Iv

variable {A : Finset V} {w : V} {C : Finset E} {n : ℕ} {r : ℕ → V} {k : ℕ} {μ : ℕ → ℕ} {l s h : ℕ}

omit [DecidableEq E] in
theorem inA (I : Iv G A w C n r k μ l s h) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * k + 1) : r x ∈ A :=
  (I.mem _).mpr ⟨x, h1, h2, rfl⟩

omit [DecidableEq E] in
theorem notA (I : Iv G A w C n r k μ l s h) {x : ℕ} (h1 : x = 0 ∨ x = 2 * k + 2) : r x ∉ A := by
  intro h
  obtain ⟨y, h2, h3, e⟩ := (I.mem _).mp h
  have := I.long
  have := I.rd.inj_lt (by omega) (by omega) e
  omega

omit [DecidableEq E] in
theorem ne_w (I : Iv G A w C n r k μ l s h) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * k + 1) :
    r x ≠ w := fun e ↦ I.out (e ▸ I.inA h1 h2)

omit [DecidableEq E] in
/-- A cut edge at an inner position is a chord. -/
theorem port_not_rim (I : Iv G A w C n r k μ l s h) {x : ℕ} (h1 : 1 < x) (h2 : x < 2 * k + 1)
    {e : E} (he : e ∈ ports G A) (hx : innerEnd G A e = r x) : e ∉ C := by
  intro hC
  have hl := I.long
  have ha := atVertex_innerEnd (G := G) A e
  rw [hx] at ha
  rcases I.rd.at_vertex (by omega) (by omega) hC ha with ⟨_, j⟩ | ⟨_, j⟩
  · exact not_port_of_joins j (I.inA (by omega) (by omega)) (I.inA (by omega) (by omega)) he
  · exact not_port_of_joins j (I.inA (by omega) (by omega)) (I.inA (by omega) (by omega)) he

/-- A chord with both ends in `A` has no end at `l`, `s`, `h`. -/
theorem inner_chord (I : Iv G A w C n r k μ l s h) (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3)
    {x y : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * k + 1) (h3 : 1 ≤ y) (h4 : y ≤ 2 * k + 1) {e : E}
    (he : e ∉ C) (hj : G.Joins e (r x) (r y)) : x ≠ l ∧ x ≠ s ∧ x ≠ h := by
  have key : ∀ i : Fin 5, 1 < tpos k l s h i → tpos k l s h i < 2 * k + 1 →
      x ≠ tpos k l s h i := by
    intro i g1 g2 hx
    obtain ⟨f, hf, hfe⟩ := (I.ends _).mpr ⟨i, rfl⟩
    have hfC := I.port_not_rim g1 g2 hf hfe
    obtain ⟨g, _, _, hg⟩ := outside_unique hs hd (I.rim.two _ (I.ne_w h1 h2))
    have a1 := hg e he (atVertex_iff.mpr ⟨_, hj⟩)
    have a2 := hg f hfC (by rw [hx, ← hfe]; exact atVertex_innerEnd A f)
    rw [a1, ← a2] at hj
    exact not_port_of_joins hj (I.inA h1 h2) (I.inA h3 h4) hf
  exact ⟨key 1 I.bl.1 I.bl.2, key 2 I.bs.1 I.bs.2, key 3 I.bh.1 I.bh.2⟩

/-! ### Colourings -/

open Classical in
/-- A position at which the edge `e` has an end. -/
noncomputable def cpos (G : LoopMultigraph V E) (r : ℕ → V) (k : ℕ) (e : E) : ℕ :=
  if h : ∃ x, 1 ≤ x ∧ x ≤ 2 * k + 1 ∧ AtVertex G e (r x) then h.choose else 0

/-- **A colouring of `H` gives a colouring of the shore with the same terminals.** -/
theorem shore_of_H (I : Iv G A w C n r k μ l s h) (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3)
    {a b : ℕ → Fin 3} (hab : IsHColouring k μ l s h a b) :
    ∃ c, IsShoreColouring G A c ∧ ∀ e ∈ ports G A, ∀ i, innerEnd G A e = r (tpos k l s h i) →
      c e = hTerminals k l s h a b i := by
  classical
  have hn := I.long
  let c : E → Fin 3 := fun e ↦ if Meets G A e then
    (if e ∈ C then a (rimIdx G n r e) else b (cpos G r k e)) else 0
  have meets : ∀ e x, 1 ≤ x → x ≤ 2 * k + 1 → AtVertex G e (r x) → Meets G A e := by
    rintro e x h1 h2 ⟨j, hj⟩
    have := I.inA h1 h2
    rw [← hj] at this
    fin_cases j
    · exact Or.inl this
    · exact Or.inr this
  have cC : ∀ e x, 1 ≤ x → x ≤ 2 * k + 1 → AtVertex G e (r x) → e ∈ C →
      c e = a (rimIdx G n r e) := by
    intro e x h1 h2 he hC
    simp only [c, meets e x h1 h2 he, hC, ↓reduceIte]
  have cN : ∀ e x, 1 ≤ x → x ≤ 2 * k + 1 → AtVertex G e (r x) → e ∉ C → c e = b x := by
    intro e x h1 h2 he hC
    simp only [c, meets e x h1 h2 he, hC, ↓reduceIte]
    have hex : ∃ x, 1 ≤ x ∧ x ≤ 2 * k + 1 ∧ AtVertex G e (r x) := ⟨x, h1, h2, he⟩
    obtain ⟨g1, g2, g3⟩ := hex.choose_spec
    have hdef : cpos G r k e = hex.choose := by unfold cpos; simp only [hex, ↓reduceDIte]
    rw [hdef]
    generalize hex.choose = y at g1 g2 g3
    by_cases hxy : r x = r y
    · rw [I.rd.inj_lt (by omega) (by omega) hxy]
    · have hj := joins_of_two he g3 hxy
      obtain ⟨m1, m2, m3⟩ := I.inner_chord hs hd h1 h2 g1 g2 hC hj
      have hm := I.mate x y h1 h2 g1 g2 ⟨I.ne_w h1 h2, I.ne_w g1 g2, e, hC, hj⟩
      rw [← hm]
      exact hab.pairs x (Finset.mem_Icc.mpr ⟨h1, h2⟩) m1 m2 m3
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · intro v hv e f hef he hf
    obtain ⟨x, h1, h2, rfl⟩ := (I.mem v).mp hv
    obtain ⟨p1, p2, p3⟩ := hab.proper x (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have hval : ∀ e, AtVertex G e (r x) → e ∈ C →
        (c e = a x ∧ G.Joins e (r x) (r (x + 1))) ∨
          (c e = a (x - 1) ∧ G.Joins e (r x) (r (x - 1))) := by
      intro e he hC
      rw [cC e x h1 h2 he hC]
      rcases I.rd.at_vertex h1 (by omega) hC he with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact Or.inl ⟨by rw [g1], g2⟩
      · exact Or.inr ⟨by rw [g1], g2⟩
    by_cases heC : e ∈ C <;> by_cases hfC : f ∈ C
    · rcases hval e he heC with ⟨a1, j1⟩ | ⟨a1, j1⟩ <;>
        rcases hval f hf hfC with ⟨a2, j2⟩ | ⟨a2, j2⟩
      · exact absurd (joins_unique hs j1 j2) hef
      · rw [a1, a2]; exact p1.symm
      · rw [a1, a2]; exact p1
      · exact absurd (joins_unique hs j1 j2) hef
    · rw [cN f x h1 h2 hf hfC]
      rcases hval e he heC with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rw [a1]
      · exact p3
      · exact p2
    · rw [cN e x h1 h2 he heC]
      rcases hval f hf hfC with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rw [a1]
      · exact p3.symm
      · exact p2.symm
    · obtain ⟨g, _, _, hg⟩ := outside_unique hs hd (I.rim.two _ (I.ne_w h1 h2))
      exact absurd ((hg e heC he).trans (hg f hfC hf).symm) hef
  · intro e he
    simp only [c, he, ↓reduceIte]
  · intro e he i hi
    have hat := atVertex_innerEnd (G := G) A e
    rw [hi] at hat
    have mid : ∀ x, 1 < x → x < 2 * k + 1 → innerEnd G A e = r x → c e = b x := by
      intro x h1 h2 hx
      refine cN e x (by omega) (by omega) ?_ (I.port_not_rim h1 h2 he hx)
      rw [← hx]; exact atVertex_innerEnd A e
    fin_cases i
    · obtain ⟨f, hfC, hf⟩ := I.rd.step 0
      have hf' : G.Joins f (r 1) (r 0) := joins_symm hf
      obtain ⟨q1, q2⟩ := port_of_joins hf' (I.inA le_rfl (by omega)) (I.notA (Or.inl rfl))
      have hef : e = f := by
        by_contra hne
        exact I.distinct e he f q1 hne (by rw [q2]; exact hi)
      subst hef
      rw [cC e 1 le_rfl (by omega) hat hfC, I.rd.rimIdx_eq (by omega) hf]
      rfl
    · exact mid l I.bl.1 I.bl.2 hi
    · exact mid s I.bs.1 I.bs.2 hi
    · exact mid h I.bh.1 I.bh.2 hi
    · obtain ⟨f, hfC, hf⟩ := I.rd.step (2 * k + 1)
      obtain ⟨q1, q2⟩ := port_of_joins hf (I.inA (by omega) le_rfl) (I.notA (Or.inr rfl))
      have hef : e = f := by
        by_contra hne
        exact I.distinct e he f q1 hne (by rw [q2]; exact hi)
      subst hef
      rw [cC e (2 * k + 1) (by omega) le_rfl hat hfC, I.rd.rimIdx_eq (by omega) hf]
      rfl

/-- The circuit of the shore is carried to the positions. -/
theorem core_transfer (I : Iv G A w C n r k μ l s h) (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3)
    (hcore : HasCore fun e f : E ↦ e ∈ ports G A ∧ f ∈ ports G A ∧ e ≠ f ∧
      ¬ IsShoreState G A e f) :
    HasCore fun i j : Fin 5 ↦ i ≠ j ∧ ¬ IsHState k μ l s h i j := by
  classical
  have hφ : ∀ e : E, ∃ i : Fin 5, e ∈ ports G A → innerEnd G A e = r (tpos k l s h i) := by
    intro e
    by_cases he : e ∈ ports G A
    · obtain ⟨i, hi⟩ := (I.ends _).mp ⟨e, he, rfl⟩
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨0, fun h ↦ absurd h he⟩
  choose φ hφ using hφ
  have hinj : ∀ e ∈ ports G A, ∀ f ∈ ports G A, e ≠ f → φ e ≠ φ f := by
    intro e he f hf hne h
    exact I.distinct e he f hf hne (by rw [hφ e he, hφ f hf, h])
  have key : ∀ e f, e ∈ ports G A → f ∈ ports G A → e ≠ f → ¬ IsShoreState G A e f →
      φ e ≠ φ f ∧ ¬ IsHState k μ l s h (φ e) (φ f) := by
    intro e f he hf hne hn
    refine ⟨hinj e he f hf hne, ?_⟩
    rintro ⟨_, a, b, hab, o1, o2⟩
    obtain ⟨c, hc, ht⟩ := I.shore_of_H hs hd hab
    refine hn ⟨he, hf, hne, c, hc, ?_, ?_⟩
    · intro t ht' hte
      rw [ht t ht' _ (hφ t ht'), ht e he _ (hφ e he)]
      exact o1 _ (Finset.mem_univ _) (hinj t ht' e he hte)
    · intro t ht' hte
      rw [ht t ht' _ (hφ t ht'), ht f hf _ (hφ f hf)]
      exact o2 _ (Finset.mem_univ _) (hinj t ht' f hf hte)
  obtain ⟨X, hX, hX'⟩ := hcore
  refine ⟨X.image φ, hX.image φ, ?_⟩
  intro i hi
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨f, hf, g, hg, _, _, h3, ⟨p1, p2, p3, p4⟩, ⟨_, q2, q3, q4⟩⟩ := hX' e he
  have k1 := key e f p1 p2 p3 p4
  have k2 := key e g p1 q2 q3 q4
  exact ⟨φ f, Finset.mem_image_of_mem _ hf, φ g, Finset.mem_image_of_mem _ hg, k1.1.symm,
    k2.1.symm, hinj f p2 g q2 h3, k1, k2⟩

/-! ### The candidate -/

omit [DecidableEq E] in
theorem hadj_edge (I : Iv G A w C n r k μ l s h) (hμ : IsHoled k μ h) {x y : ℕ}
    (hxy : HAdj k μ l s x y) : ∃ e, G.Joins e (r x) (r y) := by
  obtain ⟨hx, hy, h1⟩ := hxy
  rw [Finset.mem_Icc] at hx hy
  rcases h1 with rfl | rfl | ⟨h1, h2, h3, h4⟩
  · obtain ⟨e, _, he⟩ := I.rd.step x
    exact ⟨e, he⟩
  · obtain ⟨e, _, he⟩ := I.rd.step y
    exact ⟨e, joins_symm he⟩
  · have hh : x ≠ h := fun e ↦ h1 (by rw [← h4, (hμ.2 x (Finset.mem_Icc.mpr hx)).mpr e])
    obtain ⟨_, _, e, _, he⟩ := I.chord x hx.1 hx.2 h2 h3 hh
    rw [h4] at he
    exact ⟨e, he⟩

theorem candidate (I : Iv G A w C n r k μ l s h) (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3)
    (hg : ∀ S : Finset V, HasCycle G S → 6 ≤ S.card) (hμ : IsHoled k μ h)
    (hP : PassesPathTest k μ) (hls : μ l = s)
    (hν : ∃ (ν : ℕ → ℕ) (t : ℕ), IsHoled (k + 1) ν t ∧ PassesPathTest (k + 1) ν ∧
      ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y ∈ Finset.Icc 1 (2 * k + 1),
        IsMate G w C (r x) (r y) → ν (x + 1) = y + 1) : IsCandidate k μ l s h where
  holed := hμ
  passes := hP
  memL := Finset.mem_Icc.mpr ⟨I.bl.1.le, I.bl.2.le⟩
  memS := Finset.mem_Icc.mpr ⟨I.bs.1.le, I.bs.2.le⟩
  ne := I.ls
  pair := hls
  c1 := by
    have h1 := I.bl
    have h2 := I.bs
    have h3 := I.bh
    rintro x (rfl | rfl | rfl) <;> omega
  noDouble := by
    intro x hx n1 n2 e
    rw [Finset.mem_Icc] at hx
    have hh : x ≠ h := fun e' ↦ by
      have := (hμ.2 x (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)).mpr e'
      omega
    obtain ⟨_, _, f, hf, hj⟩ := I.chord x hx.1 (by omega) n1 n2 hh
    rw [e] at hj
    obtain ⟨g, hg, hj'⟩ := I.rd.step x
    exact hf (joins_unique hs hj hj' ▸ hg)
  noShort := by
    intro m q h3 h5 hinj hadj
    have hn := I.long
    have hpos : ∀ i < m, 1 ≤ q i ∧ q i ≤ 2 * k + 1 := fun i hi ↦
      Finset.mem_Icc.mp (hadj i hi).1
    have hc := hasCycle_of_closed hd h3 (q := fun i ↦ r (q i))
      (fun i hi j hj e ↦ hinj i hi j hj (by
        have a := hpos i hi
        have b := hpos j hj
        exact I.rd.inj_lt (by omega) (by omega) e))
      fun i hi ↦ I.hadj_edge hμ (hadj i hi)
    have h6 := hg _ hc
    have h7 := Finset.card_image_le (s := Finset.range m) (f := fun i ↦ r (q i))
    rw [Finset.card_range] at h7
    omega
  c3 := by
    obtain ⟨ν, t, h1, h2, h3⟩ := hν
    refine ⟨ν, t, h1, h2, fun x hx n1 n2 n3 ↦ ?_⟩
    have hx' := Finset.mem_Icc.mp hx
    exact h3 x hx (μ x) (hμ.1 x hx).1 (I.chord x hx'.1 hx'.2 n1 n2 n3)

end Iv

/-- **Lemma 5.14** (`nh:twentyfive`). -/
theorem twentyFiveStatement (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hPo : PortsStatement.{u, v}) (hI : IntervalStatement.{u, v}) (hRe : ReachStatement.{u, v})
    (hGi : GirthSixStatement.{u, v}) (hF : FiniteStatement) (hSt : StatesStatement.{u, v}) :
    TwentyFiveStatement.{u, v} := by
  intro V E _ _ _ _ G hcx
  have hG := hcx.snark
  have hs := hG.simple
  have hd := hG.cubic
  have hg : ∀ S : Finset V, HasCycle G S → 6 ≤ S.card :=
    ((hB V E G).2 hG).2.2.2.2.1 6 (hGi V E G hcx)
  have key : ∀ A : Finset V, IsShore G A 5 → 2 * A.card ≤ Fintype.card V → A.card < 25 →
      False := by
    intro A hA hhalf hlt
    obtain ⟨hodd, hDi⟩ := hPo V E G hG hcx.five A hA
    have h6 := hg A hA.1.1
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨w, C, r, hbl⟩ := hRe V E G hcx A hA hhalf
    obtain ⟨l, s, h, hnd, hl, hs', hh, hends, ⟨μ, m1, m2, _, m4, m5, m6⟩, ν, t, _, _, n1, n2, n3⟩ :=
      hI V E G hG hcx.five hcx.noPair A w C r k hA hk hbl
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    rw [Finset.mem_Icc] at hl hs' hh
    have hn : (Finset.univ.erase w).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have I : Iv G A w C (Finset.univ.erase w).card r k μ l s h := by
      refine ⟨rd_of_reading hR hs hbl.rim hbl.reading, hbl.rim, by omega, ?_, hbl.outside, hDi,
        by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · intro y
        have hb := hbl.block
        unfold IsBlock at hb
        rw [hk] at hb
        rw [← hb, Finset.mem_image]
        simp only [Finset.mem_Icc, and_assoc]
      · intro y
        have : (∃ e ∈ ports G A, innerEnd G A e = y) ↔ y ∈ portEnds G A := by
          rw [portEnds, Finset.mem_image]
        rw [this, hends]
        constructor
        · intro hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp [tpos]
      · intro x y h1 h2 h3 h4 hm
        exact m5 x (Finset.mem_Icc.mpr ⟨h1, h2⟩) y (Finset.mem_Icc.mpr ⟨h3, h4⟩) hm
      · intro x h1 h2
        exact m6 x (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    have hcand := I.candidate hs hd hg m1 m2 m4 ⟨ν, t + 1, n1, n2, n3⟩
    exact hF k (by omega) (by omega) μ l s h hcand
      (I.core_transfer hs hd (hSt V E G hG hcx.five hcx.near hcx.noPair A hA))
  intro A hA
  by_contra hcon
  have hc := Finset.card_add_card_compl A
  by_cases h2 : 2 * A.card ≤ Fintype.card V
  · exact key A hA h2 (by omega)
  · refine key Aᶜ ⟨⟨hA.1.2, by rw [compl_compl]; exact hA.1.1⟩, ?_⟩ (by omega) (by omega)
    rw [Shore.cutCard_compl]; exact hA.2

end Finite
end FrankNonStrong
end GraphPuzzles
