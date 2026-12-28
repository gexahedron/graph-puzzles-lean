module

public import GraphPuzzles.FrankNonStrong.PreColour
public import GraphPuzzles.FrankPermutation.JPairOrbit

@[expose] public section

/-!
# Paths and circuits of two colours

`kempe`: the text after Lemma 2.10. The end of a path is unique by `JPair.exists_orbit`, applied to
the ends of the edges of the two colours; that there is another end follows by parity.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S : Finset V} {c : E → Fin 3} {a b : Fin 3}

/-- At a vertex of `S` an edge of the colours `a`, `b` has exactly one partner. -/
theorem partner (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) {v : V} (hv : v ∈ S) {e : E}
    (he : AtVertex G e v) (hea : c e = a ∨ c e = b) :
    ∃ f, f ≠ e ∧ AtVertex G f v ∧ (c f = a ∨ c f = b) ∧
      ∀ g, AtVertex G g v → (c g = a ∨ c g = b) → g = e ∨ g = f := by
  obtain ⟨x, hx, hxa⟩ := colour_surj h3 hl hc hv a
  obtain ⟨y, hy, hyb⟩ := colour_surj h3 hl hc hv b
  have hxy : x ≠ y := by
    rintro rfl
    exact hab (hxa.symm.trans hyb)
  rcases hea with h | h
  · obtain rfl := colour_inj hc hv he hx (h.trans hxa.symm)
    refine ⟨y, hxy.symm, hy, .inr hyb, fun g hg hgc ↦ ?_⟩
    rcases hgc with h' | h'
    · exact .inl (colour_inj hc hv hg hx (h'.trans hxa.symm))
    · exact .inr (colour_inj hc hv hg hy (h'.trans hyb.symm))
  · obtain rfl := colour_inj hc hv he hy (h.trans hyb.symm)
    refine ⟨x, hxy, hx, .inl hxa, fun g hg hgc ↦ ?_⟩
    rcases hgc with h' | h'
    · exact .inr (colour_inj hc hv hg hx (h'.trans hxa.symm))
    · exact .inl (colour_inj hc hv hg hy (h'.trans hyb.symm))

theorem same_symm {e f : E} (h : SameKempe G S c a b e f) : SameKempe G S c a b f e := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨hx, hy, v, hv, h1, h2⟩ := h
    exact .head ⟨hy, hx, v, hv, h2, h1⟩ ih

theorem same_step {e f : E} {v : V} (hv : v ∈ S) (he : AtVertex G e v) (hf : AtVertex G f v)
    (hea : c e = a ∨ c e = b) (hfa : c f = a ∨ c f = b) : SameKempe G S c a b e f :=
  .single ⟨hea, hfa, v, hv, he, hf⟩

theorem same_colour {e f : E} (h : SameKempe G S c a b e f) (hea : c e = a ∨ c e = b) :
    c f = a ∨ c f = b := by
  induction h with
  | refl => exact hea
  | tail _ h _ => exact h.2.1

theorem same_meets {e f : E} (h : SameKempe G S c a b e f) (he : Meets G S e) : Meets G S f := by
  induction h with
  | refl => exact he
  | tail _ h _ =>
    obtain ⟨-, -, v, hv, -, h'⟩ := h
    exact meets_iff.2 ⟨v, hv, h'⟩

/-- A path with two different edges has the two colours. -/
theorem colour_of_same_ne {e f : E} (h : SameKempe G S c a b e f) (hne : f ≠ e) :
    c e = a ∨ c e = b := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨x, hx, -⟩
  · exact absurd rfl hne
  · exact hx.1

/-! ### The other end of a path -/

/-- The ends of the edges of the two colours. -/
abbrev Flag (G : LoopMultigraph V E) (S : Finset V) (c : E → Fin 3) (a b : Fin 3) :=
  {x : E × Fin 2 // Meets G S x.1 ∧ (c x.1 = a ∨ c x.1 = b)}

/-- The other end of the same edge. -/
def flip (x : Flag G S c a b) : Flag G S c a b := ⟨(x.1.1, Fin.rev x.1.2), x.2⟩

/-- The vertex of an end. -/
def at_ (x : Flag G S c a b) : V := G.endAt x.1.1 x.1.2

theorem end_unique (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {e : E} {i j : Fin 2}
    (h : G.endAt e i = G.endAt e j) : i = j := by
  have key : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
  by_contra hne
  rcases key i j hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hl e h
  · exact hl e h.symm

theorem exists_turn (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) (x : Flag G S c a b) :
    ∃ y : Flag G S c a b, (at_ x ∉ S → y = x) ∧
      (at_ x ∈ S → y ≠ x ∧ at_ y = at_ x ∧ ∀ z, at_ z = at_ x → z = x ∨ z = y) := by
  by_cases hx : at_ x ∈ S
  · obtain ⟨f, hne, ⟨i, hi⟩, hfc, hall⟩ := partner h3 hl hc hab hx ⟨x.1.2, rfl⟩ x.2.2
    refine ⟨⟨(f, i), meets_iff.2 ⟨_, hx, i, hi⟩, hfc⟩, fun h ↦ absurd hx h, fun _ ↦
      ⟨fun h ↦ hne (congrArg (fun y : Flag G S c a b ↦ y.1.1) h), hi, ?_⟩⟩
    rintro ⟨⟨g, j⟩, hz⟩ hzx
    change G.endAt g j = at_ x at hzx
    rcases hall g ⟨j, hzx⟩ hz.2 with rfl | rfl
    · exact .inl (Subtype.ext (Prod.ext rfl (end_unique hl hzx)))
    · exact .inr (Subtype.ext (Prod.ext rfl (end_unique hl (hzx.trans hi.symm))))
  · exact ⟨x, fun _ ↦ rfl, fun h ↦ absurd h hx⟩

/-- A path has at most one other end. -/
theorem end_le_one (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) {e f g : E} (he : e ∈ ports G S)
    (hea : c e = a ∨ c e = b) (hf : f ∈ ports G S) (hg : g ∈ ports G S) (hfe : f ≠ e)
    (hge : g ≠ e) (hef : SameKempe G S c a b e f) (heg : SameKempe G S c a b e g) : f = g := by
  classical
  choose turn hout hin using exists_turn (G := G) (S := S) (c := c) (a := a) (b := b) h3 hl hc hab
  have hflip : Function.Involutive (flip : Flag G S c a b → Flag G S c a b) := fun x ↦
    Subtype.ext (Prod.ext rfl (Fin.rev_rev _))
  have hturn : Function.Involutive turn := by
    intro x
    by_cases hx : at_ x ∈ S
    · obtain ⟨h1, h2, -⟩ := hin x hx
      have hy : at_ (turn x) ∈ S := h2 ▸ hx
      obtain ⟨-, -, h6⟩ := hin (turn x) hy
      rcases h6 x h2.symm with h | h
      · exact absurd h.symm h1
      · exact h.symm
    · rw [hout x hx, hout x hx]
  have hfix : ∀ x, turn x = x ↔ at_ x ∉ S :=
    fun x ↦ ⟨fun h hx ↦ (hin x hx).1 h, hout x⟩
  -- the outer end of a terminal
  have houter : ∀ e ∈ ports G S, (c e = a ∨ c e = b) →
      ∃ x : Flag G S c a b, x.1.1 = e ∧ at_ x ∉ S := by
    intro e he hea
    have hm := meets_of_port he
    rcases ShoreFlow.mem_ports.1 he with h | h
    · exact ⟨⟨(e, 1), hm, hea⟩, rfl, h.2⟩
    · exact ⟨⟨(e, 0), hm, hea⟩, rfl, h.1⟩
  obtain ⟨x, hxe, hx⟩ := houter e he hea
  obtain ⟨y, hyf, hy⟩ := houter f hf (same_colour hef hea)
  obtain ⟨z, hzg, hz⟩ := houter g hg (same_colour heg hea)
  obtain ⟨W, hxW, hWf, hWt, -, hWu⟩ := JPair.exists_orbit flip turn hflip hturn x ((hfix x).2 hx)
  have two : ∀ (p q : Flag G S c a b), p.1.1 = q.1.1 → q = p ∨ q = flip p := by
    have key : ∀ i j : Fin 2, j = i ∨ j = Fin.rev i := by decide
    intro p q hpq
    rcases key p.1.2 q.1.2 with h | h
    · exact .inl (Subtype.ext (Prod.ext hpq.symm h))
    · exact .inr (Subtype.ext (Prod.ext hpq.symm h))
  have hall : ∀ f, SameKempe G S c a b e f → ∀ y : Flag G S c a b, y.1.1 = f → y ∈ W := by
    intro f hf
    induction hf with
    | refl =>
      intro y hy
      rcases two x y (hxe.trans hy.symm) with rfl | rfl
      · exact hxW
      · exact hWf _ hxW
    | @tail g f _ h ih =>
      obtain ⟨hgc, hfc, v, hv, ⟨i, hi⟩, j, hj⟩ := h
      let p : Flag G S c a b := ⟨(g, i), meets_iff.2 ⟨v, hv, i, hi⟩, hgc⟩
      let q : Flag G S c a b := ⟨(f, j), meets_iff.2 ⟨v, hv, j, hj⟩, hfc⟩
      have hp : p ∈ W := ih p rfl
      have hpv : at_ p = v := hi
      have hqv : at_ q = v := hj
      have hq : q ∈ W := by
        rcases (hin p (hpv ▸ hv)).2.2 q (hqv.trans hpv.symm) with h | h
        · rw [h]
          exact hp
        · rw [h]
          exact hWt p hp
      intro y hy
      rcases two q y hy.symm with rfl | rfl
      · exact hq
      · exact hWf _ hq
  have := hWu y (hall f hef y hyf) z (hall g heg z hzg) ((hfix y).2 hy) ((hfix z).2 hz)
    (fun h ↦ hfe (by rw [← hyf, h, hxe])) (fun h ↦ hge (by rw [← hzg, h, hxe]))
  rw [← hyf, ← hzg, this]

/-- A set of edges of the two colours that is closed at the vertices of `S` has an even number of
terminals. -/
theorem even_ports (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) (K : Finset E)
    (hK : ∀ e ∈ K, c e = a ∨ c e = b)
    (hcl : ∀ v ∈ S, ∀ e f, AtVertex G e v → AtVertex G f v → e ∈ K → (c f = a ∨ c f = b) → f ∈ K) :
    Even (K ∩ ports G S).card := by
  rw [ports_eq_dangling, Nat.even_iff, ← G.sum_degreeIn_mod_two, Finset.sum_nat_mod]
  refine (congrArg (· % 2) (Finset.sum_eq_zero fun v hv ↦ ?_)).trans (Nat.zero_mod 2)
  rw [degreeIn_eq_card hl]
  rcases (K ∩ star G v).eq_empty_or_nonempty with h | ⟨e, he⟩
  · rw [h, Finset.card_empty, Nat.zero_mod]
  · obtain ⟨he, hev⟩ := Finset.mem_inter.1 he
    rw [mem_star] at hev
    obtain ⟨f, hfe, hfv, hfc, hall⟩ := partner h3 hl hc hab hv hev (hK e he)
    have : K ∩ star G v = {e, f} := by
      ext g
      rw [Finset.mem_inter, mem_star, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact hall g h2 (hK g h1)
      · rintro (rfl | rfl)
        · exact ⟨he, hev⟩
        · exact ⟨hcl v hv e g hev hfv he hfc, hfv⟩
    rw [this, Finset.card_pair hfe.symm, Nat.mod_self]

/-- The path from a terminal ends at exactly one other terminal. -/
theorem exists_unique_end (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hc : IsShoreColouring G S c) (hab : a ≠ b) {e : E} (he : e ∈ ports G S)
    (hea : c e = a ∨ c e = b) : ∃! f, f ∈ ports G S ∧ f ≠ e ∧ SameKempe G S c a b e f := by
  classical
  have hev := even_ports h3 hl hc hab (Finset.univ.filter fun f ↦ SameKempe G S c a b e f)
    (fun f hf ↦ same_colour (Finset.mem_filter.1 hf).2 hea) (by
      intro v hv f g hf hg hfK hgc
      have h1 := (Finset.mem_filter.1 hfK).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        h1.trans (same_step hv hf hg (same_colour h1 hea) hgc)⟩)
  have hmem : e ∈ (Finset.univ.filter fun f ↦ SameKempe G S c a b e f) ∩ ports G S :=
    Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl⟩, he⟩
  have h1 : 1 < ((Finset.univ.filter fun f ↦ SameKempe G S c a b e f) ∩ ports G S).card := by
    have := Finset.card_pos.2 ⟨e, hmem⟩
    obtain ⟨k, hk⟩ := hev
    omega
  obtain ⟨f, hf, hne⟩ := Finset.exists_mem_ne h1 e
  rw [Finset.mem_inter, Finset.mem_filter] at hf
  exact ⟨f, ⟨hf.2, hne, hf.1.2⟩, fun g hg ↦
    end_le_one h3 hl hc hab he hea hg.1 hf.2 hg.2.1 hne hg.2.2 hf.1.2⟩

/-! ### Switches -/

theorem swap_mem (x : Fin 3) :
    (Equiv.swap a b x = a ∨ Equiv.swap a b x = b) ↔ (x = a ∨ x = b) := by
  revert a b x
  decide

theorem switchAt_mem (e f : E) :
    (switchAt G S c a b e f = a ∨ switchAt G S c a b e f = b) ↔ (c f = a ∨ c f = b) := by
  unfold switchAt
  split_ifs
  · exact swap_mem _
  · exact Iff.rfl

theorem same_congr {c' : E → Fin 3}
    (h : ∀ f, (c' f = a ∨ c' f = b) ↔ (c f = a ∨ c f = b)) (f g : E) :
    SameKempe G S c' a b f g ↔ SameKempe G S c a b f g := by
  unfold SameKempe
  simp only [h]

theorem same_switchAt (e f g : E) :
    SameKempe G S (switchAt G S c a b e) a b f g ↔ SameKempe G S c a b f g :=
  same_congr (switchAt_mem e) f g

theorem switchAt_of_same {e f : E} (h : SameKempe G S c a b e f) (hm : Meets G S f) :
    switchAt G S c a b e f = Equiv.swap a b (c f) := by
  simp [switchAt, h, hm]

theorem switchAt_of_not_same {e f : E} (h : ¬ SameKempe G S c a b e f) :
    switchAt G S c a b e f = c f := by
  simp [switchAt, h]

theorem switchAt_twice (e : E) : switchAt G S (switchAt G S c a b e) a b e = c := by
  funext f
  by_cases h : SameKempe G S c a b e f ∧ Meets G S f
  · rw [switchAt_of_same ((same_switchAt e e f).2 h.1) h.2, switchAt_of_same h.1 h.2,
      Equiv.swap_apply_self]
  · have h' : ¬ (SameKempe G S (switchAt G S c a b e) a b e f ∧ Meets G S f) := by
      rwa [same_switchAt]
    unfold switchAt at h' ⊢
    simp only [h, h', ↓reduceIte]

theorem switchAt_colouring (hc : IsShoreColouring G S c) (e : E) :
    IsShoreColouring G S (switchAt G S c a b e) := by
  refine ⟨fun v hv f g hne hf hg h ↦ ?_, fun f hf ↦ ?_⟩
  · have hfm : Meets G S f := meets_iff.2 ⟨v, hv, hf⟩
    have hgm : Meets G S g := meets_iff.2 ⟨v, hv, hg⟩
    have hcne := hc.1 v hv f g hne hf hg
    -- one edge is switched and the other is not
    have mixed : ∀ f g, AtVertex G f v → AtVertex G g v → SameKempe G S c a b e f →
        ¬ SameKempe G S c a b e g → c f ≠ c g → Equiv.swap a b (c f) ≠ c g := by
      intro f g hf hg h1 h2 hne h
      by_cases hfc : c f = a ∨ c f = b
      · have hgc : c g = a ∨ c g = b := h ▸ (swap_mem _).2 hfc
        exact h2 (h1.trans (same_step hv hf hg hfc hgc))
      · rw [not_or] at hfc
        rw [Equiv.swap_apply_of_ne_of_ne hfc.1 hfc.2] at h
        exact hne h
    by_cases h1 : SameKempe G S c a b e f <;> by_cases h2 : SameKempe G S c a b e g
    · rw [switchAt_of_same h1 hfm, switchAt_of_same h2 hgm] at h
      exact hcne ((Equiv.swap a b).injective h)
    · rw [switchAt_of_same h1 hfm, switchAt_of_not_same h2] at h
      exact mixed f g hf hg h1 h2 hcne h
    · rw [switchAt_of_not_same h1, switchAt_of_same h2 hgm] at h
      exact mixed g f hg hf h2 h1 hcne.symm h.symm
    · rw [switchAt_of_not_same h1, switchAt_of_not_same h2] at h
      exact hcne h
  · simp only [switchAt, hf, and_false, ↓reduceIte]
    exact hc.2 f hf

theorem kempe : KempeStatement.{u, v} := by
  intro V E _ _ _ _ G S c a b h3 hs hc hab
  refine ⟨fun e f ↦ same_symm, fun e he hea ↦ exists_unique_end h3 hs.loopless hc hab he hea,
    fun e ↦ ⟨switchAt_colouring hc e, same_switchAt e, switchAt_twice e, ?_⟩⟩
  intro f he hf hfe hef
  have hea := colour_of_same_ne hef hfe
  refine ⟨switchAt_of_same .refl (meets_of_port he), switchAt_of_same hef (meets_of_port hf),
    fun g hg hge hgf ↦ switchAt_of_not_same fun h ↦ hgf ?_⟩
  exact end_le_one h3 hs.loopless hc hab he hea hg hf hge hfe h hef

end Pre
end FrankNonStrong
end GraphPuzzles
