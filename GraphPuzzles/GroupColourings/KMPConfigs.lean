module

public import GraphPuzzles.GroupColourings.Subconfigs
public import GraphPuzzles.GroupColourings.Mitre
public import GraphPuzzles.GroupColourings.Transfer

@[expose] public section

/-!
# The configurations `A₅` and the mitre in `AG(2,3)`, and `A₅`-colourings (GP V.3)

Following Král', Máčajová, Pór and Sereni (Section 2), the affine plane `AG(2,3)` contains a copy
of `F₄` (four lines of the Fano plane covering its seven points), which covers seven of the nine
points of `AG(2,3)`.  Adding a fifth line of `AG(2,3)` contained in these seven points gives the
*mitre*, and adding a fifth line that contains exactly one further point gives `A₅`
(`IsMitreConfig`, `IsA5Config`).  We show:

* the configuration `A5` of `Subconfigs.lean` (the five lines `B₁, …, B₅`) is such an `A₅`, and
  `𝓜ₓ` (for a suitable `x`) is such a mitre (`isA5Config_A5`, `isMitreConfig_Mx`);
* each is unique up to isomorphism (`IsA5Config.isIso_A5`, `IsMitreConfig.isIso_mitre`,
  `isIso_of_isA5Config`, `isIso_of_isMitreConfig`);
* the blocks of `C(ℤ₃ × ℤ₃)` outside a triangle form a copy of `A₅` (`isIso_sdiff_triangle`),
  and a cubic graph is `A₅`-colourable if and only if it has a proper `ℤ₃ × ℤ₃`-colouring that
  leaves a triangle unused (`a5Colourable_iff`, `a5Colourable_iff'`; closing remark of
  Section 4).

The first two items are the description in the introduction (KMP+09, Section 2).

The uniqueness is a finite check, by `decide +kernel`, over the line sets of `AG(2,3)`: a copy
of `F₄` has a point on three of its lines; translating this point to `0` and applying one of the
`48` elements of `GL(2, 3)` carries every `A₅` (every mitre) onto a fixed one.  The lines of
`AG(2,3)` are indexed by `Fin 12` (`agLine`): first the eight blocks of `C(ℤ₃ × ℤ₃)`, then the
four lines through `0`.
-/

namespace GraphPuzzles.GroupColourings

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Isomorphisms of configurations -/

section Iso

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

theorem image_injOn_blocks {S : Finset (Finset P)} {φ : P → Q}
    (hφ : Set.InjOn φ (pointsOf S : Set P)) :
    Set.InjOn (Finset.image φ) (S : Set (Finset P)) := by
  intro b hb b' hb' h
  have hsub : ∀ {b b' : Finset P}, b ∈ S → b' ∈ S → b.image φ = b'.image φ → b ⊆ b' := by
    intro b b' hb hb' h x hx
    have : φ x ∈ b'.image φ := h ▸ Finset.mem_image_of_mem φ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
    have hx' : x ∈ (pointsOf S : Set P) := Finset.mem_coe.mpr (mem_pointsOf.mpr ⟨b, hb, hx⟩)
    have hy' : y ∈ (pointsOf S : Set P) := Finset.mem_coe.mpr (mem_pointsOf.mpr ⟨b', hb', hy⟩)
    rwa [← hφ hy' hx' hyx]
  exact Finset.Subset.antisymm (hsub hb hb' h) (hsub hb' hb h.symm)

/-- Isomorphic configurations have the same number of blocks. -/
theorem IsIso.card_eq {S : Finset (Finset P)} {T : Finset (Finset Q)} (h : IsIso S T) :
    S.card = T.card := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact (Finset.card_image_of_injOn (image_injOn_blocks hφ.injOn)).symm

/-- Isomorphic configurations have the same number of points. -/
theorem IsIso.card_points_eq {S : Finset (Finset P)} {T : Finset (Finset Q)} (h : IsIso S T) :
    (pointsOf S).card = (pointsOf T).card := by
  obtain ⟨φ, hφ, -⟩ := h
  exact Finset.card_nbij φ hφ.mapsTo hφ.injOn hφ.surjOn

/-- An isomorphism preserves the number of blocks through a point. -/
theorem IsIso.exists_deg {S : Finset (Finset P)} {T : Finset (Finset Q)} (h : IsIso S T)
    {y : Q} (hy : y ∈ pointsOf T) :
    ∃ x ∈ pointsOf S, (S.filter fun b ↦ x ∈ b).card = (T.filter fun b ↦ y ∈ b).card := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨x, hx, rfl⟩ := hφ.surjOn (Finset.mem_coe.mpr hy)
  refine ⟨x, hx, ?_⟩
  rw [Finset.filter_image]
  have hiff : ∀ b ∈ S, (φ x ∈ b.image φ ↔ x ∈ b) := by
    intro b hb
    constructor
    · intro h'
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp h'
      have hz' : z ∈ (pointsOf S : Set P) := Finset.mem_coe.mpr (mem_pointsOf.mpr ⟨b, hb, hz⟩)
      rwa [← hφ.injOn hz' hx hzx]
    · exact Finset.mem_image_of_mem φ
  rw [Finset.filter_congr (fun b hb ↦ hiff b hb), Finset.card_image_of_injOn]
  exact (image_injOn_blocks hφ.injOn).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

/-- Isomorphism is symmetric. -/
theorem IsIso.symm [Nonempty P] {S : Finset (Finset P)} {T : Finset (Finset Q)}
    (h : IsIso S T) : IsIso T S := by
  obtain ⟨φ, hφ, rfl⟩ := h
  have hinv := hφ.invOn_invFunOn
  refine ⟨Function.invFunOn φ (pointsOf S : Set P), hφ.symm ⟨hinv.2, hinv.1⟩, ?_⟩
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := S)]
  apply Finset.image_congr
  intro b hb
  simp only [Function.comp_apply, Finset.image_image, id]
  conv_rhs => rw [← Finset.image_id (s := b)]
  apply Finset.image_congr
  intro x hx
  exact hinv.1 (Finset.mem_coe.mpr (mem_pointsOf.mpr ⟨b, hb, hx⟩))

/-- A colouring by `S` gives a colouring by every configuration isomorphic to `S`. -/
theorem IsIso.configColouring {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {G : LoopMultigraph V E} {S : Finset (Finset P)} {T : Finset (Finset Q)} (h : IsIso S T)
    {c : E → P} (hc : IsConfigColouring G S c) : ∃ c' : E → Q, IsConfigColouring G T c' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨fun e ↦ φ (c e), fun v ↦ ⟨fun h₁ h₂ h ↦ ?_, ?_⟩⟩
  · have hmem : ∀ h : G.halfEdgesAt v, c h.1.1 ∈ (pointsOf S : Set P) := fun h ↦
      Finset.mem_coe.mpr (mem_pointsOf.mpr ⟨_, (hc v).2,
        Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩⟩)
    exact (hc v).1 (hφ.injOn (hmem h₁) (hmem h₂) h)
  · have : (Finset.univ.image fun h : G.halfEdgesAt v ↦ φ (c h.1.1)) =
        (Finset.univ.image fun h : G.halfEdgesAt v ↦ c h.1.1).image φ := by
      rw [Finset.image_image]; rfl
    rw [this]
    exact Finset.mem_image_of_mem _ (hc v).2

end Iso

/-! ### The lines of `AG(2,3)` -/

/-- The twelve lines of `AG(2,3)`: the blocks of `C(ℤ₃ × ℤ₃)`, then the lines through `0`. -/
def agLine (i : Fin 12) : Finset Pt :=
  if h : i.val < 8 then blk ⟨i.val, h⟩ else
    (![{0, (1, 0), (2, 0)}, {0, (0, 1), (0, 2)}, {0, (1, 1), (2, 2)}, {0, (1, 2), (2, 1)}] :
      Fin 4 → Finset Pt) ⟨i.val - 8, by omega⟩

theorem agLine_injective : Function.Injective agLine := by decide +kernel

theorem agLine_mem : ∀ i, agLine i ∈ AG23 := by
  intro i
  rw [mem_AG23]
  revert i
  decide +kernel

private theorem triple_agLine : ∀ x y z : Pt, x ≠ y → x ≠ z → y ≠ z → x + y + z = 0 →
    ∃ i, agLine i = {x, y, z} := by
  decide +kernel

theorem exists_agLine {t : Finset Pt} (ht : t ∈ AG23) : ∃ i, agLine i = t := by
  rw [mem_AG23] at ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.1
  have hs := ht.2
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton, ← add_assoc] at hs
  exact triple_agLine x y z hxy hxz hyz hs

theorem blk_mem_AG23 (i : Fin 8) : blk i ∈ AG23 := by
  have := agLine_mem ⟨i.val, by omega⟩
  simpa [agLine] using this

theorem C33_subset_AG23 : C33 ⊆ AG23 := by
  intro b hb
  obtain ⟨i, rfl⟩ := mem_C33.mp hb
  exact blk_mem_AG23 i

/-- The index set of a set of lines. -/
def agIdx (S : Finset (Finset Pt)) : Finset (Fin 12) := univ.filter fun i ↦ agLine i ∈ S

theorem image_agIdx {S : Finset (Finset Pt)} (hS : S ⊆ AG23) : (agIdx S).image agLine = S := by
  ext t
  simp only [agIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro ht
    obtain ⟨i, rfl⟩ := exists_agLine (hS ht)
    exact ⟨i, ht, rfl⟩

/-! ### The affine group on line indices -/

def glIdx : Fin 48 → Fin 12 → Fin 12 :=
  ![![2, 3, 0, 1, 5, 4, 6, 7, 9, 8, 10, 11], ![2, 3, 5, 4, 6, 7, 0, 1, 9, 10, 11, 8],
    ![2, 3, 6, 7, 0, 1, 5, 4, 9, 11, 8, 10], ![2, 3, 1, 0, 7, 6, 4, 5, 9, 8, 11, 10],
    ![2, 3, 4, 5, 1, 0, 7, 6, 9, 10, 8, 11], ![2, 3, 7, 6, 4, 5, 1, 0, 9, 11, 10, 8],
    ![3, 2, 0, 1, 6, 7, 5, 4, 9, 8, 11, 10], ![3, 2, 6, 7, 5, 4, 0, 1, 9, 11, 10, 8],
    ![3, 2, 5, 4, 0, 1, 6, 7, 9, 10, 8, 11], ![3, 2, 1, 0, 4, 5, 7, 6, 9, 8, 10, 11],
    ![3, 2, 7, 6, 1, 0, 4, 5, 9, 11, 8, 10], ![3, 2, 4, 5, 7, 6, 1, 0, 9, 10, 11, 8],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], ![1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 11, 10],
    ![5, 4, 2, 3, 7, 6, 0, 1, 10, 9, 11, 8], ![4, 5, 2, 3, 0, 1, 7, 6, 10, 9, 8, 11],
    ![6, 7, 2, 3, 1, 0, 5, 4, 11, 9, 8, 10], ![7, 6, 2, 3, 5, 4, 1, 0, 11, 9, 10, 8],
    ![0, 1, 4, 5, 6, 7, 2, 3, 8, 10, 11, 9], ![1, 0, 6, 7, 4, 5, 2, 3, 8, 11, 10, 9],
    ![4, 5, 0, 1, 7, 6, 2, 3, 10, 8, 11, 9], ![5, 4, 7, 6, 0, 1, 2, 3, 10, 11, 8, 9],
    ![6, 7, 1, 0, 5, 4, 2, 3, 11, 8, 10, 9], ![7, 6, 5, 4, 1, 0, 2, 3, 11, 10, 8, 9],
    ![0, 1, 6, 7, 2, 3, 4, 5, 8, 11, 9, 10], ![1, 0, 4, 5, 2, 3, 6, 7, 8, 10, 9, 11],
    ![5, 4, 0, 1, 2, 3, 7, 6, 10, 8, 9, 11], ![4, 5, 7, 6, 2, 3, 0, 1, 10, 11, 9, 8],
    ![7, 6, 1, 0, 2, 3, 5, 4, 11, 8, 9, 10], ![6, 7, 5, 4, 2, 3, 1, 0, 11, 10, 9, 8],
    ![0, 1, 3, 2, 7, 6, 5, 4, 8, 9, 11, 10], ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11],
    ![6, 7, 3, 2, 4, 5, 0, 1, 11, 9, 10, 8], ![7, 6, 3, 2, 0, 1, 4, 5, 11, 9, 8, 10],
    ![5, 4, 3, 2, 1, 0, 6, 7, 10, 9, 8, 11], ![4, 5, 3, 2, 6, 7, 1, 0, 10, 9, 11, 8],
    ![0, 1, 5, 4, 3, 2, 7, 6, 8, 10, 9, 11], ![1, 0, 7, 6, 3, 2, 5, 4, 8, 11, 9, 10],
    ![6, 7, 0, 1, 3, 2, 4, 5, 11, 8, 9, 10], ![7, 6, 4, 5, 3, 2, 0, 1, 11, 10, 9, 8],
    ![4, 5, 1, 0, 3, 2, 6, 7, 10, 8, 9, 11], ![5, 4, 6, 7, 3, 2, 1, 0, 10, 11, 9, 8],
    ![0, 1, 7, 6, 5, 4, 3, 2, 8, 11, 10, 9], ![1, 0, 5, 4, 7, 6, 3, 2, 8, 10, 11, 9],
    ![7, 6, 0, 1, 4, 5, 3, 2, 11, 8, 10, 9], ![6, 7, 4, 5, 0, 1, 3, 2, 11, 10, 8, 9],
    ![5, 4, 1, 0, 6, 7, 3, 2, 10, 8, 11, 9], ![4, 5, 6, 7, 1, 0, 3, 2, 10, 11, 8, 9]]

/-- The translations `x ↦ x - p` on line indices. -/
def trIdx (p : Pt) : Fin 12 → Fin 12 :=
  match (p.1 : Fin 3), (p.2 : Fin 3) with
  | 0, 0 => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  | 0, 1 => ![8, 0, 2, 3, 5, 10, 11, 6, 1, 9, 4, 7]
  | 0, 2 => ![1, 8, 2, 3, 10, 4, 7, 11, 0, 9, 5, 6]
  | 1, 0 => ![0, 1, 9, 2, 10, 4, 11, 6, 8, 3, 5, 7]
  | 1, 1 => ![8, 0, 9, 2, 4, 5, 7, 11, 1, 3, 10, 6]
  | 1, 2 => ![1, 8, 9, 2, 5, 10, 6, 7, 0, 3, 4, 11]
  | 2, 0 => ![0, 1, 3, 9, 5, 10, 7, 11, 8, 2, 4, 6]
  | 2, 1 => ![8, 0, 3, 9, 10, 4, 6, 7, 1, 2, 5, 11]
  | 2, 2 => ![1, 8, 3, 9, 4, 5, 11, 6, 0, 2, 10, 7]

theorem glIdx_spec : ∀ g : Fin 48, ∀ i : Fin 12,
    (agLine i).image (gmap (glMat g)) = agLine (glIdx g i) := by
  decide +kernel

theorem trIdx_spec : ∀ p : Pt, ∀ i : Fin 12,
    (agLine i).image (fun x ↦ x - p) = agLine (trIdx p i) := by
  decide +kernel

/-- The affine map `x ↦ g (x - p) + p'`. -/
def affMap (g : Fin 48) (p p' : Pt) (x : Pt) : Pt := gmap (glMat g) (x - p) + p'

theorem affMap_injective (g : Fin 48) (p p' : Pt) : Function.Injective (affMap g p p') := by
  intro x y h
  have := gmap_injective g (add_right_cancel h)
  exact sub_left_injective this

/-! ### Copies of `F₄`, the mitre and `A₅` in `AG(2,3)` -/

/-- A copy of `F₄` in `AG(2,3)`. -/
def IsAGF4 (S : Finset (Finset Pt)) : Prop := S ⊆ AG23 ∧ IsIso S F4

/-- **`A₅`** (KMP+09, Section 2): a copy of `F₄` in `AG(2,3)` together with a fifth line of
`AG(2,3)` that contains exactly one further point. -/
def IsA5Config (T : Finset (Finset Pt)) : Prop :=
  ∃ S L, IsAGF4 S ∧ L ∈ AG23 ∧ L ∉ S ∧ (L \ pointsOf S).card = 1 ∧ T = insert L S

/-- **The mitre** (KMP+09, Section 2): a copy of `F₄` in `AG(2,3)` together with a fifth line of
`AG(2,3)` contained in the seven points of the copy. -/
def IsMitreConfig (T : Finset (Finset Pt)) : Prop :=
  ∃ S L, IsAGF4 S ∧ L ∈ AG23 ∧ L ∉ S ∧ L ⊆ pointsOf S ∧ T = insert L S

/-- The point on three lines of `F₄`. -/
theorem F4_triple : (![1, 0, 0] : Fano) ∈ pointsOf F4 ∧
    (F4.filter fun b ↦ (![1, 0, 0] : Fano) ∈ b).card = 3 ∧ (pointsOf F4).card = 7 := by
  decide +kernel

/-- The data of a copy of `F₄` in `AG(2,3)` used by the finite check. -/
theorem IsAGF4.invariants {S : Finset (Finset Pt)} (h : IsAGF4 S) :
    S.card = 4 ∧ (pointsOf S).card = 7 ∧ ∃ p, (S.filter fun b ↦ p ∈ b).card = 3 := by
  obtain ⟨-, hiso⟩ := h
  refine ⟨hiso.card_eq.trans F4_description.1, hiso.card_points_eq.trans F4_triple.2.2, ?_⟩
  obtain ⟨p, -, hp⟩ := hiso.exists_deg F4_triple.1
  exact ⟨p, hp.trans F4_triple.2.1⟩

/-- The index sets of `A₅` and of `𝓜₍₂,₁₎` translated by `-(1, 2)`; `(1, 2)` is the point on three
lines of `{B₁, B₃, B₄, B₅}`. -/
def A5n : Finset (Fin 12) := {1, 7, 8, 9, 10}
def Mn : Finset (Fin 12) := {6, 7, 8, 9, 10}

/-- **The finite check.**  For four lines `a < b < c < d` of `AG(2,3)` covering seven points,
three of them through `0`, and a fifth line `j`: if `j` contains exactly one further point, some
`g ∈ GL(2,3)` carries the five lines onto `A5n`; if `j` lies in the seven points, onto `Mn`. -/
theorem normal_form_check : ∀ a b c d : Fin 12, a < b → b < c → c < d →
    (({a, b, c, d} : Finset (Fin 12)).filter fun i ↦ (0 : Pt) ∈ agLine i).card = 3 →
    (pointsOf (({a, b, c, d} : Finset (Fin 12)).image agLine)).card = 7 →
      ∀ j ∉ ({a, b, c, d} : Finset (Fin 12)),
        ((agLine j \ pointsOf (({a, b, c, d} : Finset (Fin 12)).image agLine)).card = 1 →
          ∃ g : Fin 48, (insert j ({a, b, c, d} : Finset (Fin 12))).image (glIdx g) = A5n) ∧
        (agLine j ⊆ pointsOf (({a, b, c, d} : Finset (Fin 12)).image agLine) →
          ∃ g : Fin 48, (insert j ({a, b, c, d} : Finset (Fin 12))).image (glIdx g) = Mn) := by
  decide +kernel

theorem A5n_back : (A5n.image agLine).image (Finset.image (fun x ↦ x + (1, 2))) = A5 := by
  decide +kernel

theorem Mn_back : (Mn.image agLine).image (Finset.image (fun x ↦ x + (1, 2))) = Mx (2, 1) := by
  decide +kernel

theorem image_affMap (g : Fin 48) (p p' : Pt) (J : Finset (Fin 12)) :
    (J.image agLine).image (Finset.image (affMap g p p')) =
      ((J.image (fun i ↦ glIdx g (trIdx p i))).image agLine).image
        (Finset.image (fun x ↦ x + p')) := by
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro i _
  simp only [Function.comp_apply]
  rw [← glIdx_spec, ← trIdx_spec, Finset.image_image, Finset.image_image]
  rfl

theorem trIdx_injective (p : Pt) : Function.Injective (trIdx p) := by
  intro i i' h
  have := congrArg agLine h
  rw [← trIdx_spec, ← trIdx_spec] at this
  exact agLine_injective (Finset.image_injective (sub_left_injective (b := p)) this)

theorem zero_mem_agLine_trIdx (p : Pt) (i : Fin 12) :
    (0 : Pt) ∈ agLine (trIdx p i) ↔ p ∈ agLine i := by
  rw [← trIdx_spec, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    rwa [sub_eq_zero.mp h] at hx
  · intro h
    exact ⟨p, h, sub_self p⟩

theorem image_trIdx_agLine (p : Pt) (J : Finset (Fin 12)) :
    (J.image (trIdx p)).image agLine = (J.image agLine).image (Finset.image fun x ↦ x - p) := by
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact (trIdx_spec p i).symm

theorem pointsOf_trIdx (p : Pt) (J : Finset (Fin 12)) :
    pointsOf ((J.image (trIdx p)).image agLine) =
      (pointsOf (J.image agLine)).image fun x ↦ x - p := by
  rw [image_trIdx_agLine, pointsOf_image]

/-- Four distinct elements in increasing order. -/
theorem exists_sorted_four {I : Finset (Fin 12)} (h : I.card = 4) :
    ∃ a b c d : Fin 12, a < b ∧ b < c ∧ c < d ∧ I = {a, b, c, d} := by
  let e := I.orderEmbOfFin h
  refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide), e.strictMono (by decide),
    e.strictMono (by decide), ?_⟩
  ext x
  constructor
  · intro hx
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem I h _

/-- **Normalisation.** A copy `S` of `F₄` in `AG(2,3)` and a fifth line `L` of `AG(2,3)`: an
affine map carries `S ∪ {L}` onto `A5` if `L` contains exactly one point outside `S`, and onto
`𝓜₍₂,₁₎` if `L` lies in the points of `S`. -/
theorem exists_affine_of_decomposition {S : Finset (Finset Pt)} {L : Finset Pt} (hS : IsAGF4 S)
    (hL : L ∈ AG23) (hLS : L ∉ S) :
    ∃ g : Fin 48, ∃ p : Pt,
      ((L \ pointsOf S).card = 1 →
        (insert L S).image (Finset.image (affMap g p (1, 2))) = A5) ∧
      (L ⊆ pointsOf S → (insert L S).image (Finset.image (affMap g p (1, 2))) = Mx (2, 1)) := by
  obtain ⟨hcard, hpts, p, hp⟩ := hS.invariants
  have hSI := image_agIdx hS.1
  set I := agIdx S with hI
  obtain ⟨j, rfl⟩ := exists_agLine hL
  have hjI : j ∉ I := fun h ↦ hLS (Finset.mem_filter.mp h).2
  -- the translated index sets
  set I' := I.image (trIdx p) with hI'
  have hIc : I.card = 4 := by
    rw [← hcard, ← hSI, Finset.card_image_of_injective _ agLine_injective]
  have hI'c : I'.card = 4 := by rw [hI', Finset.card_image_of_injective _ (trIdx_injective p), hIc]
  have hj' : trIdx p j ∉ I' := by
    rw [hI', Finset.mem_image]
    rintro ⟨i, hi, h⟩
    exact hjI (trIdx_injective p h ▸ hi)
  have hdeg : (I'.filter fun i ↦ (0 : Pt) ∈ agLine i).card = 3 := by
    rw [hI', Finset.filter_image, Finset.card_image_of_injective _ (trIdx_injective p),
      Finset.filter_congr fun i _ ↦ zero_mem_agLine_trIdx p i]
    have : (I.filter fun i ↦ p ∈ agLine i).card = (S.filter fun b ↦ p ∈ b).card := by
      rw [← hSI, Finset.filter_image, Finset.card_image_of_injective _ agLine_injective]
    exact this.trans hp
  have hτ : Function.Injective fun x : Pt ↦ x - p := sub_left_injective
  have hpts' : (pointsOf (I'.image agLine)).card = 7 := by
    rw [hI', pointsOf_trIdx, Finset.card_image_of_injective _ hτ, hSI, hpts]
  have hsd : agLine (trIdx p j) \ pointsOf (I'.image agLine) =
      (agLine j \ pointsOf S).image fun x ↦ x - p := by
    rw [hI', pointsOf_trIdx, ← trIdx_spec, hSI, Finset.image_sdiff _ _ hτ]
  obtain ⟨a, b, c, d, hab, hbc, hcd, hI'eq⟩ := exists_sorted_four hI'c
  rw [hI'eq] at hdeg hpts' hj' hsd
  have key := normal_form_check a b c d hab hbc hcd hdeg hpts' (trIdx p j) hj'
  rw [hsd, Finset.card_image_of_injective _ hτ] at key
  have himg : ∀ g : Fin 48, (insert (agLine j) S).image (Finset.image (affMap g p (1, 2))) =
      (((insert (trIdx p j) ({a, b, c, d} : Finset (Fin 12))).image (glIdx g)).image agLine).image
        (Finset.image fun x ↦ x + (1, 2)) := by
    intro g
    rw [← hSI, ← Finset.image_insert, image_affMap, ← hI'eq, hI', ← Finset.image_insert]
    simp only [Finset.image_image]
    rfl
  by_cases hA : (agLine j \ pointsOf S).card = 1
  · obtain ⟨g, hg⟩ := key.1 hA
    refine ⟨g, p, fun _ ↦ ?_, fun hM ↦ ?_⟩
    · rw [himg, hg, A5n_back]
    · exfalso
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hM, Finset.card_empty] at hA
      exact zero_ne_one hA
  · by_cases hM : agLine j ⊆ pointsOf S
    · have hM' :
          agLine (trIdx p j) ⊆ pointsOf (({a, b, c, d} : Finset (Fin 12)).image agLine) := by
        rw [← hI'eq, hI', pointsOf_trIdx, ← trIdx_spec, hSI]
        exact Finset.image_subset_image hM
      obtain ⟨g, hg⟩ := key.2 hM'
      exact ⟨g, p, fun h ↦ absurd h hA, fun _ ↦ by rw [himg, hg, Mn_back]⟩
    · exact ⟨0, p, fun h ↦ absurd h hA, fun h ↦ absurd h hM⟩

/-- **`A₅` is unique up to isomorphism:** every `A₅` is isomorphic to `A5`. -/
theorem IsA5Config.isIso_A5 {T : Finset (Finset Pt)} (h : IsA5Config T) : IsIso T A5 := by
  obtain ⟨S, L, hS, hL, hLS, h1, rfl⟩ := h
  obtain ⟨g, p, hg, -⟩ := exists_affine_of_decomposition hS hL hLS
  exact isIso_of_injOn _ _ _ (fun x _ y _ h ↦ affMap_injective g p (1, 2) h) (hg h1)

/-- **The mitre is unique up to isomorphism:** every mitre in `AG(2,3)` is isomorphic to the
mitre configuration. -/
theorem IsMitreConfig.isIso_mitre {T : Finset (Finset Pt)} (h : IsMitreConfig T) :
    IsIso T mitre := by
  obtain ⟨S, L, hS, hL, hLS, h1, rfl⟩ := h
  obtain ⟨g, p, -, hg⟩ := exists_affine_of_decomposition hS hL hLS
  exact (isIso_of_injOn _ _ _ (fun x _ y _ h ↦ affMap_injective g p (1, 2) h) (hg h1)).trans
    (Mx_isIso_mitre (by decide))

/-- **`A5` is an `A₅`:** the copy `{B₁, B₃, B₄, B₅}` of `F₄` and the fifth line `B₂`. -/
theorem isA5Config_A5 : IsA5Config A5 := by
  refine ⟨S4aI.image blk, blk 0, ⟨fun b hb ↦ ?_, S4a_isIso_F4⟩, blk_mem_AG23 0, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
  exact blk_mem_AG23 i

/-- **`𝓜₍₂,₁₎` is a mitre:** the copy `{B₁, B₃, B₄, B₅}` of `F₄` and a fifth line in its seven
points. -/
theorem isMitreConfig_Mx : IsMitreConfig (Mx (2, 1)) := by
  refine ⟨S4aI.image blk, blk 6, ⟨fun b hb ↦ ?_, S4a_isIso_F4⟩, blk_mem_AG23 6, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
  exact blk_mem_AG23 i

/-- Any two `A₅`s are isomorphic. -/
theorem isIso_of_isA5Config {T T' : Finset (Finset Pt)} (h : IsA5Config T) (h' : IsA5Config T') :
    IsIso T T' :=
  h.isIso_A5.trans h'.isIso_A5.symm

/-- Any two mitres in `AG(2,3)` are isomorphic. -/
theorem isIso_of_isMitreConfig {T T' : Finset (Finset Pt)} (h : IsMitreConfig T)
    (h' : IsMitreConfig T') : IsIso T T' :=
  h.isIso_mitre.trans h'.isIso_mitre.symm

/-! ### Triangles and `A₅`-colourings -/

/-- For every triangle of `C(ℤ₃ × ℤ₃)`, some element of `GL(2,3)` carries the five other blocks
onto `{B₁, …, B₅}` (finite check). -/
theorem triangle_check : ∀ i j k : Fin 8, IsTriangle (blk i) (blk j) (blk k) →
    ∃ g : Fin 48, (univ \ {i, j, k}).image (glPerm g) = S5I := by
  decide +kernel

/-- **The blocks outside a triangle form a copy of `A₅`** (proof of Theorem 1.2). -/
theorem isIso_sdiff_triangle {b₁ b₂ b₃ : Finset Pt} (h₁ : b₁ ∈ C33) (h₂ : b₂ ∈ C33)
    (h₃ : b₃ ∈ C33) (ht : IsTriangle b₁ b₂ b₃) : IsIso (C33 \ {b₁, b₂, b₃}) A5 := by
  obtain ⟨i, rfl⟩ := mem_C33.mp h₁
  obtain ⟨j, rfl⟩ := mem_C33.mp h₂
  obtain ⟨k, rfl⟩ := mem_C33.mp h₃
  obtain ⟨g, hg⟩ := triangle_check i j k ht
  refine isIso_of_injOn _ _ (gmap (glMat g)) (fun x _ y _ h ↦ gmap_injective g h) ?_
  have hsd : C33 \ {blk i, blk j, blk k} = (univ \ {i, j, k}).image blk := by
    rw [C33, Finset.image_sdiff _ _ blk_injective]
    simp [Finset.image_insert]
  rw [hsd, image_gmap, hg, A5_eq]

/-- The three blocks of `C(ℤ₃ × ℤ₃)` outside `A5` form a triangle. -/
theorem A5_sdiff : C33 \ A5 = {blk 3, blk 4, blk 6} ∧ IsTriangle (blk 3) (blk 4) (blk 6) := by
  decide +kernel

theorem A5_subset_C33 : A5 ⊆ C33 := by
  rw [A5_eq]
  intro b hb
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
  exact blk_mem_C33 i

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Closing remark of Section 4.** A cubic graph is `A₅`-colourable if and only if it has a
proper `ℤ₃ × ℤ₃`-colouring that leaves a triangle unused. -/
theorem a5Colourable_iff (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) :
    (∃ c : E → Pt, IsConfigColouring G A5 c) ↔
      ∃ c : E → Pt, IsProperColouring G c ∧ HasTriangle (C33 \ usedBlocks G c) := by
  constructor
  · rintro ⟨c, hc⟩
    have hC : IsConfigColouring G C33 c := fun v ↦ ⟨(hc v).1, A5_subset_C33 (hc v).2⟩
    refine ⟨c, (isProperColouring_iff_isConfigColouring_C33 G hcubic c).mpr hC, ?_⟩
    have hused : usedBlocks G c ⊆ A5 := by
      intro b hb
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hb
      exact (hc v).2
    have hsub : C33 \ A5 ⊆ C33 \ usedBlocks G c :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hused
    rw [A5_sdiff.1] at hsub
    exact ⟨blk 3, hsub (by simp), blk 4, hsub (by simp), blk 6, hsub (by simp), A5_sdiff.2⟩
  · rintro ⟨c, hc, b₁, hb₁, b₂, hb₂, b₃, hb₃, ht⟩
    obtain ⟨hb₁C, hb₁u⟩ := Finset.mem_sdiff.mp hb₁
    obtain ⟨hb₂C, hb₂u⟩ := Finset.mem_sdiff.mp hb₂
    obtain ⟨hb₃C, hb₃u⟩ := Finset.mem_sdiff.mp hb₃
    obtain ⟨i, rfl⟩ := mem_C33.mp hb₁C
    obtain ⟨j, rfl⟩ := mem_C33.mp hb₂C
    obtain ⟨k, rfl⟩ := mem_C33.mp hb₃C
    obtain ⟨g, hg⟩ := triangle_check i j k ht
    have hC := (isProperColouring_iff_isConfigColouring_C33 G hcubic c).mp hc
    refine ⟨fun e ↦ gmap (glMat g) (c e), fun v ↦ ⟨fun h₁ h₂ h ↦ (hC v).1
      (gmap_injective g h), ?_⟩⟩
    obtain ⟨l, hl⟩ := mem_C33.mp (hC v).2
    have hset : (Finset.univ.image fun h : G.halfEdgesAt v ↦ gmap (glMat g) (c h.1.1)) =
        blk (glPerm g l) := by
      rw [← glPerm_spec, hl, Finset.image_image]
      rfl
    rw [hset, A5_eq]
    have hused : blk l ∈ usedBlocks G c := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hl.symm⟩
    have hl' : l ∈ univ \ {i, j, k} := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact hb₁u hused
      · exact hb₂u hused
      · exact hb₃u hused
    rw [← hg]
    exact Finset.mem_image.mpr ⟨glPerm g l, Finset.mem_image_of_mem _ hl', rfl⟩

/-- `A₅`-colourability does not depend on the copy of `A₅`: for every configuration `T`
isomorphic to `A₅`, a cubic graph is `T`-colourable if and only if it has a proper
`ℤ₃ × ℤ₃`-colouring that leaves a triangle unused. -/
theorem a5Colourable_iff' {P : Type*} [DecidableEq P] (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) {T : Finset (Finset P)} (hT : IsIso T A5) :
    (∃ c : E → P, IsConfigColouring G T c) ↔
      ∃ c : E → Pt, IsProperColouring G c ∧ HasTriangle (C33 \ usedBlocks G c) := by
  rw [← a5Colourable_iff G hcubic]
  constructor
  · rintro ⟨c, hc⟩
    exact hT.configColouring hc
  · rintro ⟨c, hc⟩
    have hne : Nonempty P := by
      obtain ⟨φ, hφ, -⟩ := hT
      have : (pointsOf A5).Nonempty := ⟨(1, 0), by decide⟩
      obtain ⟨y, hy⟩ := this
      obtain ⟨x, -, -⟩ := hφ.surjOn (Finset.mem_coe.mpr hy)
      exact ⟨x⟩
    exact hT.symm.configColouring hc

end GraphPuzzles.GroupColourings
