module

public import GraphPuzzles.PrimitiveSnark.Defs

@[expose] public section

/-!
# A depth-first order (for Lemma 3.4)

The proof of Lemma 3.4 orders the vertices of `H'` by a depth-first search of a spanning tree
from a root `r`, and uses: *for every bridge `b`, the component of `H' − b` that avoids `r`
occupies consecutive positions* (it is the set of descendants of one end of `b`).

We build such an order by the depth-first recursion itself: from the root `r` of a connected
vertex set `W`, go to a neighbour `r'`, list the component `K` of `W − r` containing `r'`
recursively (from `r'`), and then continue from `r` in `W \ K`.  The list obtained is the
preorder of the depth-first search tree, and we prove directly the property used in the paper:
every set `Y ∌ r` with exactly one edge of `H[W]` leaving it (a side of a bridge) is a block of
consecutive entries (`exists_dfs_order`).

Components are handled in cut form: `K` is a smallest subset of `W \ {r}` containing `r'` that no
edge of `H[W \ {r}]` leaves.
-/

namespace GraphPuzzles
namespace PrimitiveSnark
namespace CompletionAux

open Finset FinGraph

variable {H : FinGraph}

/-- An edge has exactly one end in `Y`. -/
def Crosses (H : FinGraph) (Y : Finset ℕ) (e : ℕ) : Prop := ¬ (H.ends e 0 ∈ Y ↔ H.ends e 1 ∈ Y)

instance (H : FinGraph) (Y : Finset ℕ) (e : ℕ) : Decidable (Crosses H Y e) := by
  unfold Crosses; infer_instance

theorem fin2_eq_or_rev (i j : Fin 2) : j = i ∨ j = Fin.rev i := by
  revert i j; decide

theorem fin2_eq_rev_of_ne' {i j : Fin 2} (h : j ≠ i) : j = Fin.rev i :=
  (fin2_eq_or_rev i j).resolve_left h

/-- The edges of `H[W]` with exactly one end in `Y`. -/
def bdIn (H : FinGraph) (W Y : Finset ℕ) : Finset ℕ := (H.edgesIn W).filter (Crosses H Y)

theorem mem_bdIn {W Y : Finset ℕ} {e : ℕ} : e ∈ bdIn H W Y ↔ e ∈ H.edgesIn W ∧ Crosses H Y e := by
  simp [bdIn]

theorem crosses_iff {Y : Finset ℕ} {e : ℕ} :
    Crosses H Y e ↔ ∃ i, H.ends e i ∈ Y ∧ H.ends e (Fin.rev i) ∉ Y := by
  unfold Crosses
  constructor
  · intro h
    by_cases h0 : H.ends e 0 ∈ Y
    · exact ⟨0, h0, fun h1 ↦ h ⟨fun _ ↦ h1, fun _ ↦ h0⟩⟩
    · refine ⟨1, ?_, h0⟩
      by_contra h1
      exact h ⟨fun h ↦ (h0 h).elim, fun h ↦ (h1 h).elim⟩
  · rintro ⟨i, hi, hi'⟩ hiff
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with rfl | rfl
    · exact hi' (hiff.mp hi)
    · exact hi' (hiff.mpr hi)

/-- `Y` occupies a block of consecutive entries of `L`. -/
def Contig (L : List ℕ) (Y : Finset ℕ) : Prop :=
  ∃ L₁ L₂ L₃ : List ℕ, L = L₁ ++ L₂ ++ L₃ ∧ ∀ x, x ∈ L₂ ↔ x ∈ Y

theorem Contig.cons {L : List ℕ} {Y : Finset ℕ} (h : Contig L Y) (r : ℕ) : Contig (r :: L) Y := by
  obtain ⟨L₁, L₂, L₃, rfl, h₂⟩ := h
  exact ⟨r :: L₁, L₂, L₃, rfl, h₂⟩

theorem Contig.append_right {L : List ℕ} {Y : Finset ℕ} (h : Contig L Y) (M : List ℕ) :
    Contig (L ++ M) Y := by
  obtain ⟨L₁, L₂, L₃, rfl, h₂⟩ := h
  exact ⟨L₁, L₂, L₃ ++ M, by simp, h₂⟩

theorem Contig.append_left {L : List ℕ} {Y : Finset ℕ} (h : Contig L Y) (M : List ℕ) :
    Contig (M ++ L) Y := by
  obtain ⟨L₁, L₂, L₃, rfl, h₂⟩ := h
  exact ⟨M ++ L₁, L₂, L₃, by simp, h₂⟩

theorem Contig.of_cons {L : List ℕ} {Y : Finset ℕ} {r : ℕ} (h : Contig (r :: L) Y) (hr : r ∉ Y) :
    Contig L Y := by
  obtain ⟨L₁, L₂, L₃, hL, h₂⟩ := h
  cases L₁ with
  | nil =>
    cases L₂ with
    | nil => exact ⟨[], [], L, by simp, h₂⟩
    | cons a L₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hL
      exact absurd ((h₂ a).mp (by simp)) (hL.1 ▸ hr)
  | cons a L₁' =>
    simp only [List.cons_append, List.cons.injEq] at hL
    exact ⟨L₁', L₂, L₃, hL.2, h₂⟩

/-- A set of vertices that no edge of `H[S]` leaves. -/
def ClosedIn (H : FinGraph) (S K : Finset ℕ) : Prop :=
  ∀ e ∈ H.edgesIn S, (H.ends e 0 ∈ K ↔ H.ends e 1 ∈ K)

instance (H : FinGraph) (S K : Finset ℕ) : Decidable (ClosedIn H S K) := by
  unfold ClosedIn; infer_instance

theorem ClosedIn.other {S K : Finset ℕ} (hK : ClosedIn H S K) {e : ℕ} (he : e ∈ H.edgesIn S)
    {i : Fin 2} (hi : H.ends e i ∈ K) : H.ends e (Fin.rev i) ∈ K := by
  have h := hK e he
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · exact h.mp hi
  · exact h.mpr hi

/-- A smallest closed subset of `S` containing `a` is connected. -/
theorem inducedConnected_of_min {S K : Finset ℕ} {a : ℕ} (hKS : K ⊆ S) (haK : a ∈ K)
    (hmin : ∀ K' ⊆ S, a ∈ K' → ClosedIn H S K' → K.card ≤ K'.card) (hK : ClosedIn H S K) :
    InducedConnected H K := by
  refine ⟨⟨a, haK⟩, fun Y hYK hYne hYK' ↦ ?_⟩
  by_contra hno
  push Not at hno
  -- no edge of `H[K]` leaves `Y`
  have hY : ∀ e ∈ H.edgesIn K, (H.ends e 0 ∈ Y ↔ H.ends e 1 ∈ Y) := by
    intro e he
    by_contra h
    exact h (hno e he)
  set K' := if a ∈ Y then Y else K \ Y with hK'
  have hK'K : K' ⊆ K := by
    rw [hK']; split_ifs
    · exact hYK
    · exact sdiff_subset
  have haK' : a ∈ K' := by
    rw [hK']; split_ifs with h
    · exact h
    · exact mem_sdiff.mpr ⟨haK, h⟩
  have hcl : ClosedIn H S K' := by
    intro e he
    by_cases h0 : H.ends e 0 ∈ K
    · have h1 : H.ends e 1 ∈ K := (hK e he).mp h0
      have heK : e ∈ H.edgesIn K := by
        rw [mem_edgesIn] at he ⊢
        refine ⟨he.1, fun i ↦ ?_⟩
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · exact h0
        · exact h1
      have := hY e heK
      rw [hK']; split_ifs
      · exact this
      · simp only [mem_sdiff]; tauto
    · have h1 : H.ends e 1 ∉ K := fun h1 ↦ h0 ((hK e he).mpr h1)
      exact ⟨fun h ↦ absurd (hK'K h) h0, fun h ↦ absurd (hK'K h) h1⟩
  have hlt : K'.card < K.card := by
    apply Finset.card_lt_card
    refine ⟨hK'K, fun hsub ↦ ?_⟩
    rw [hK'] at hsub
    split_ifs at hsub
    · exact hYK' (Finset.Subset.antisymm hYK hsub)
    · obtain ⟨y, hy⟩ := hYne
      have := hsub (hYK hy)
      exact (mem_sdiff.mp this).2 hy
  have := hmin K' (hK'K.trans hKS) haK' hcl
  omega

/-- **The depth-first order.**  For a connected vertex set `W` and `r ∈ W` there is an ordering
`r :: L` of `W` in which every set `Y ⊆ W` avoiding `r` and left by exactly one edge of `H[W]`
occupies consecutive positions. -/
theorem exists_dfs_order (n : ℕ) : ∀ W : Finset ℕ, W.card = n → ∀ r ∈ W, InducedConnected H W →
    ∃ L : List ℕ, (r :: L).Nodup ∧ (∀ x, x ∈ r :: L ↔ x ∈ W) ∧
      ∀ Y ⊆ W, r ∉ Y → (bdIn H W Y).card = 1 → Contig (r :: L) Y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hWn r hr hW
  by_cases hsing : W = {r}
  · subst hsing
    refine ⟨[], by simp, fun x ↦ by simp, fun Y hY hrY _ ↦ ?_⟩
    have : Y = ∅ := by
      ext y; simp only [Finset.notMem_empty, iff_false]
      intro hy; have := hY hy; rw [mem_singleton] at this; exact hrY (this ▸ hy)
    subst this
    exact ⟨[], [], [r], rfl, fun x ↦ by simp⟩
  -- a neighbour `r'` of `r`
  have hr1 : ({r} : Finset ℕ) ≠ W := fun h ↦ hsing h.symm
  obtain ⟨e₀, he₀, hcr⟩ := hW.2 {r} (singleton_subset_iff.mpr hr) (singleton_nonempty r) hr1
  obtain ⟨i₀, hi₀, hi₀'⟩ := crosses_iff.mp hcr
  rw [mem_singleton] at hi₀
  set r' := H.ends e₀ (Fin.rev i₀) with hr'
  have hr'r : r' ≠ r := by rw [mem_singleton] at hi₀'; exact hi₀'
  have hr'W : r' ∈ W := (mem_edgesIn.mp he₀).2 _
  set S := W.erase r with hS
  have hr'S : r' ∈ S := mem_erase.mpr ⟨hr'r, hr'W⟩
  -- the component `K` of `W − r` containing `r'`
  have hfam : ((S.powerset).filter fun K ↦ r' ∈ K ∧ ClosedIn H S K).Nonempty := by
    refine ⟨S, mem_filter.mpr ⟨mem_powerset_self S, hr'S, fun e he ↦ ?_⟩⟩
    rw [mem_edgesIn] at he
    exact ⟨fun _ ↦ he.2 1, fun _ ↦ he.2 0⟩
  obtain ⟨K, hKmem, hKmin⟩ := Finset.exists_min_image _ Finset.card hfam
  rw [mem_filter, mem_powerset] at hKmem
  obtain ⟨hKS, hr'K, hKcl⟩ := hKmem
  have hKconn : InducedConnected H K := by
    refine inducedConnected_of_min hKS hr'K (fun K' hK'S hr'K' hK'cl ↦ ?_) hKcl
    exact hKmin K' (mem_filter.mpr ⟨mem_powerset.mpr hK'S, hr'K', hK'cl⟩)
  have hKW : K ⊆ W := hKS.trans (erase_subset _ _)
  have hrK : r ∉ K := fun h ↦ by have := hKS h; simp [hS] at this
  set R := W \ K with hR
  have hrR : r ∈ R := mem_sdiff.mpr ⟨hr, hrK⟩
  -- edges of `H[W]` from outside `K ∪ {r}` do not enter `K`
  have hsep : ∀ e ∈ H.edgesIn W, ∀ i, H.ends e i ∈ K → H.ends e (Fin.rev i) ≠ r →
      H.ends e (Fin.rev i) ∈ K := by
    intro e he i hi hne
    have heS : e ∈ H.edgesIn S := by
      rw [mem_edgesIn] at he ⊢
      refine ⟨he.1, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; exact hKS hi
      · have : j = Fin.rev i := fin2_eq_rev_of_ne' hj
        subst this
        exact mem_erase.mpr ⟨hne, he.2 _⟩
    exact hKcl.other heS hi
  have hRconn : InducedConnected H R := by
    refine ⟨⟨r, hrR⟩, fun Y hYR hYne hYR' ↦ ?_⟩
    set Z := if r ∈ Y then R \ Y else Y with hZ
    have hZR : Z ⊆ R := by rw [hZ]; split_ifs; exacts [sdiff_subset, hYR]
    have hrZ : r ∉ Z := by
      rw [hZ]; split_ifs with h
      · simp [h]
      · exact h
    have hZne : Z.Nonempty := by
      rw [hZ]; split_ifs with h
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hYR' (Finset.Subset.antisymm hYR hemp)
      · exact hYne
    have hZW : Z ⊆ W := hZR.trans sdiff_subset
    obtain ⟨e, he, hce⟩ := hW.2 Z hZW hZne (fun h ↦ hrZ (h ▸ hr))
    obtain ⟨i, hi, hi'⟩ := crosses_iff.mp hce
    have hiR := hZR hi
    have hother : H.ends e (Fin.rev i) ∉ K := by
      intro hK
      have hne : H.ends e (Fin.rev (Fin.rev i)) ≠ r := by
        rw [Fin.rev_rev]; intro h; exact hrZ (h ▸ hi)
      have := hsep e he (Fin.rev i) hK hne
      rw [Fin.rev_rev] at this
      exact (mem_sdiff.mp hiR).2 this
    have heR : e ∈ H.edgesIn R := by
      rw [mem_edgesIn] at he ⊢
      refine ⟨he.1, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; exact hiR
      · have : j = Fin.rev i := fin2_eq_rev_of_ne' hj
        subst this
        exact mem_sdiff.mpr ⟨he.2 _, hother⟩
    refine ⟨e, heR, ?_⟩
    have hR0 := (mem_edgesIn.mp heR).2 0
    have hR1 := (mem_edgesIn.mp heR).2 1
    rw [hZ] at hce
    split_ifs at hce
    · simp only [mem_sdiff] at hce; tauto
    · exact hce
  -- recursion
  have hKlt : K.card < n := by
    rw [← hWn]; exact Finset.card_lt_card ⟨hKW, fun h ↦ hrK (h hr)⟩
  have hRlt : R.card < n := by
    rw [← hWn]
    exact Finset.card_lt_card ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h hr'W)).2 hr'K⟩
  obtain ⟨LK, hLKnd, hLKmem, hLKc⟩ := ih K.card hKlt K rfl r' hr'K hKconn
  obtain ⟨LR, hLRnd, hLRmem, hLRc⟩ := ih R.card hRlt R rfl r hrR hRconn
  have hLRmem' : ∀ x, x ∈ LR ↔ x ∈ R ∧ x ≠ r := by
    intro x
    constructor
    · intro hx
      refine ⟨(hLRmem x).mp (List.mem_cons_of_mem _ hx), fun h ↦ ?_⟩
      subst h
      exact (List.nodup_cons.mp hLRnd).1 hx
    · rintro ⟨hx, hxr⟩
      have := (hLRmem x).mpr hx
      rcases List.mem_cons.mp this with h | h
      · exact absurd h hxr
      · exact h
  refine ⟨(r' :: LK) ++ LR, ?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [List.mem_append, not_or]
      exact ⟨fun h ↦ hrK ((hLKmem r).mp h), fun h ↦ ((hLRmem' r).mp h).2 rfl⟩
    · rw [List.nodup_append]
      refine ⟨hLKnd, (List.nodup_cons.mp hLRnd).2, fun a ha b hb hab ↦ ?_⟩
      subst hab
      exact (mem_sdiff.mp ((hLRmem' a).mp hb).1).2 ((hLKmem a).mp ha)
  · intro x
    simp only [List.mem_cons, List.mem_append]
    rw [hLRmem', ← List.mem_cons, hLKmem]
    constructor
    · rintro (rfl | hx | ⟨hx, -⟩)
      · exact hr
      · exact hKW hx
      · exact (mem_sdiff.mp hx).1
    · intro hx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · by_cases hxK : x ∈ K
        · exact Or.inr (Or.inl hxK)
        · exact Or.inr (Or.inr ⟨mem_sdiff.mpr ⟨hx, hxK⟩, hxr⟩)
  · intro Y hYW hrY hcard
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    have hbY : b ∈ bdIn H W Y := by rw [hb]; exact mem_singleton_self b
    have hYne : Y.Nonempty := by
      obtain ⟨-, hcb⟩ := mem_bdIn.mp hbY
      obtain ⟨i, hi, -⟩ := crosses_iff.mp hcb
      exact ⟨_, hi⟩
    by_cases hYK : Y ⊆ K
    · by_cases hYK' : Y = K
      · subst hYK'
        exact ⟨[r], r' :: LK, LR, by simp, fun x ↦ hLKmem x⟩
      · have hsub : bdIn H K Y ⊆ bdIn H W Y := by
          intro e he
          rw [mem_bdIn] at he ⊢
          exact ⟨edgesIn_mono hKW he.1, he.2⟩
        obtain ⟨e₁, he₁, hc₁⟩ := hKconn.2 Y hYK hYne hYK'
        have hne : (bdIn H K Y).Nonempty := ⟨e₁, mem_bdIn.mpr ⟨he₁, hc₁⟩⟩
        have hcardK : (bdIn H K Y).card = 1 := by
          have h1 := Finset.card_le_card hsub
          have h2 := hne.card_pos
          omega
        have hr'Y : r' ∉ Y := by
          intro hr'Y
          have he₀Y : e₀ ∈ bdIn H W Y := by
            refine mem_bdIn.mpr ⟨he₀, crosses_iff.mpr ⟨Fin.rev i₀, hr'Y, ?_⟩⟩
            rw [Fin.rev_rev, hi₀]; exact hrY
          have heq : bdIn H K Y = bdIn H W Y :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [← heq] at he₀Y
          have := (mem_edgesIn.mp (mem_bdIn.mp he₀Y).1).2 i₀
          rw [hi₀] at this
          exact hrK this
        obtain ⟨N₁, N₂, N₃, hN, hN₂⟩ := hLKc Y hYK hr'Y hcardK
        refine ⟨r :: N₁, N₂, N₃ ++ LR, ?_, hN₂⟩
        rw [hN]; simp
    · by_cases hYK0 : Disjoint Y K
      · have hYR : Y ⊆ R := by
          intro y hy
          exact mem_sdiff.mpr ⟨hYW hy, Finset.disjoint_left.mp hYK0 hy⟩
        have hsub : bdIn H R Y ⊆ bdIn H W Y := by
          intro e he
          rw [mem_bdIn] at he ⊢
          exact ⟨edgesIn_mono sdiff_subset he.1, he.2⟩
        obtain ⟨e₁, he₁, hc₁⟩ := hRconn.2 Y hYR hYne (fun h ↦ hrY (h ▸ hrR))
        have hne : (bdIn H R Y).Nonempty := ⟨e₁, mem_bdIn.mpr ⟨he₁, hc₁⟩⟩
        have hcardR : (bdIn H R Y).card = 1 := by
          have h1 := Finset.card_le_card hsub
          have h2 := hne.card_pos
          omega
        have hc := (hLRc Y hYR hrY hcardR).of_cons hrY
        exact ((hc.append_left (r' :: LK)).cons r)
      · exfalso
        obtain ⟨a, haY, haK⟩ := Finset.not_disjoint_iff.mp hYK0
        obtain ⟨b', hb'Y, hb'K⟩ := Finset.not_subset.mp hYK
        set Y₁ := Y ∩ K
        set Y₂ := Y \ K
        have hY₁W : Y₁ ⊆ W := inter_subset_left.trans hYW
        have hY₂W : Y₂ ⊆ W := sdiff_subset.trans hYW
        obtain ⟨f₁, hf₁, hcf₁⟩ := hW.2 Y₁ hY₁W ⟨a, mem_inter.mpr ⟨haY, haK⟩⟩
          (fun h ↦ hrY (mem_inter.mp (h ▸ hr)).1)
        obtain ⟨f₂, hf₂, hcf₂⟩ := hW.2 Y₂ hY₂W ⟨b', mem_sdiff.mpr ⟨hb'Y, hb'K⟩⟩
          (fun h ↦ hrY (mem_sdiff.mp (h ▸ hr)).1)
        obtain ⟨i₁, hi₁, hi₁'⟩ := crosses_iff.mp hcf₁
        obtain ⟨i₂, hi₂, hi₂'⟩ := crosses_iff.mp hcf₂
        have ho₁ : H.ends f₁ (Fin.rev i₁) ∉ Y := by
          intro hY
          have hK : H.ends f₁ (Fin.rev i₁) ∈ K := by
            by_contra hK
            have hne : H.ends f₁ (Fin.rev i₁) ≠ r := fun h ↦ hrY (h ▸ hY)
            exact hK (hsep f₁ hf₁ i₁ (mem_inter.mp hi₁).2 hne)
          exact hi₁' (mem_inter.mpr ⟨hY, hK⟩)
        have ho₂ : H.ends f₂ (Fin.rev i₂) ∉ Y := by
          intro hY
          have hK : H.ends f₂ (Fin.rev i₂) ∈ K := by
            by_contra hK
            exact hi₂' (mem_sdiff.mpr ⟨hY, hK⟩)
          have hne : H.ends f₂ (Fin.rev (Fin.rev i₂)) ≠ r := by
            rw [Fin.rev_rev]; intro h; exact hrY (h ▸ (mem_sdiff.mp hi₂).1)
          have := hsep f₂ hf₂ (Fin.rev i₂) hK hne
          rw [Fin.rev_rev] at this
          exact (mem_sdiff.mp hi₂).2 this
        have hm₁ : f₁ ∈ bdIn H W Y :=
          mem_bdIn.mpr ⟨hf₁, crosses_iff.mpr ⟨i₁, (mem_inter.mp hi₁).1, ho₁⟩⟩
        have hm₂ : f₂ ∈ bdIn H W Y :=
          mem_bdIn.mpr ⟨hf₂, crosses_iff.mpr ⟨i₂, (mem_sdiff.mp hi₂).1, ho₂⟩⟩
        have hne : f₁ ≠ f₂ := by
          rintro rfl
          -- the end `i₁` of `f₁` lies in `Y ∩ K`; the ends of `f₂` do not
          have hi : i₁ = i₂ ∨ i₁ = Fin.rev i₂ := by
            exact fin2_eq_or_rev i₂ i₁
          rcases hi with rfl | rfl
          · exact (mem_sdiff.mp hi₂).2 (mem_inter.mp hi₁).2
          · exact ho₂ (mem_inter.mp hi₁).1
        have : 2 ≤ (bdIn H W Y).card := by
          have := Finset.card_le_card (s := {f₁, f₂}) (t := bdIn H W Y) (by
            intro x hx
            rw [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hm₁
            · exact hm₂)
          rwa [Finset.card_pair hne] at this
        omega

end CompletionAux
end PrimitiveSnark
end GraphPuzzles
