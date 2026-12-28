module

public import GraphPuzzles.PfaffianPermutation.RecStatements
public import GraphPuzzles.PfaffianPermutation.WinMain

@[expose] public section

/-!
# Proposition 6.1 from the closed computation and the chain of `RecStatements.lean`

`reductionStatement` derives `ReductionStatement` from `WinSpec.records = true`, from Lemma 5.2
(`EasyStatement`) and from the statements of `WinStatements.lean` and `RecStatements.lean`, which
enter as hypotheses. The closed constants of the specification are never evaluated.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Rec

open RemovableCircuits BergeFulkersonPermutation WinSpec
open Win (Anchored rowB rowList Occurs WinOccurs MatesOn Describes point bits CodeAt colour)

/-- The statements used below, collected; `reductionStatement` has them as separate
hypotheses. -/
structure Chain : Prop where
  walk : Win.WindowWalkStatement
  parts : Win.WindowPartsStatement
  rows : Win.RowsStatement
  supp : Win.SupportsStatement
  sgn : Win.SupportSignStatement
  ext : Win.ExtendStatement
  col : Win.ColouringStatement
  choose : Win.ChooseStatement
  varSupp : VariantSupportStatement
  naming : NamingStatement
  interval : IntervalStatement
  units : UnitsStatement
  recAt : RecordAtStatement
  uniq : RecordUniqueStatement
  share : ShareStatement
  pair : PairStatement
  occ : OccupiedStatement
  ranked : RankedStatement
  lex : LexStatement
  cyclic : CyclicStatement
  round : RoundStatement
  init : InitialStatement
  gapsOf : GapsOfStatement
  excl : ExcludedStatement

/-- The situation of Section 9: the minimal copy `f`, and none of the three statements holds. -/
structure Setting {n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) : Prop where
  anch : Anchored π f rowB9b
  sign : SignRule π
  common : NoCommonAdjacency π
  square : ¬ AltSquare π
  notCol : ¬ Colourable π
  minimal : Minimal π f
  gaps : ∀ IJ ∈ threeStatements, ¬ GapStmt π f IJ.1 IJ.2

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin 9 → Fin n}

theorem rowList_9b : rowList rowB9b = H9b := by decide

/-! ### Variants -/

theorem isVariant_var (π : Equiv.Perm (Fin n)) (swap rev : Bool) :
    IsVariant π (varPerm π swap rev) (varName π swap rev) := by
  cases swap <;> cases rev <;> simp [IsVariant, varPerm, varName]

theorem copyMap_chosen (y : ℕ → Fin n) :
    copyMap (m := 8) π (point f y) chosen = f := by
  funext j
  have hj : j.val < 8 + 1 := j.isLt
  have h : (List.range 9).getD j.val 0 = j.val := by
    simp [List.getD_eq_getElem?_getD]
  simp only [copyMap, chosen, varName, h, point, hj, ↓reduceDIte]
  rfl

theorem three_le (hA : Anchored π f rowB9b) : 3 ≤ n := by
  have h1 := Fintype.card_le_of_injective f fun a b hab ↦
    hA.reads.1.injective (by simp only [hab])
  simp only [Fintype.card_fin] at h1
  omega

/-! ### The comparison of lengths does not reject a configuration that occurs -/

theorem describes (C : Chain) (hA : Anchored π f rowB9b) {y : ℕ → Fin n} {c : Conf}
    (hO : Occurs π f rowB9b y c) :
    Describes (f 0) (point f y) (9 + c.types.length) (rowsOf H9b c).A ∧
      Describes (rowB π f rowB9b 0) (fun p ↦ π (point f y p)) (9 + c.types.length)
        (rowsOf H9b c).B := by
  have h := C.rows n 8 π f rowB9b hA y c hO
  rwa [rowList_9b] at h

theorem signOK_of_occurs (C : Chain) (S : Setting π f) {y : ℕ → Fin n} {c : Conf}
    (hO : Occurs π f rowB9b y c) : signOK (rowsOf H9b c) = true := by
  obtain ⟨h1, h2⟩ := describes C S.anch hO
  exact C.supp n π _ _ _ _ _ S.anch.odd h1 h2 _ fun T _ hs ↦
    C.sgn n π _ _ _ _ _ S.sign h1 h2 T hs

/-- Item (2): Section 6, "A configuration that occurs in `G` is not rejected". -/
theorem lengthsOK_of_occurs (C : Chain) (hEasy : EasyStatement) (S : Setting π f)
    {y : ℕ → Fin n} {c : Conf} (hO : Occurs π f rowB9b y c) {units : List ℕ}
    (hu : ∀ u ∈ units, ivLen π (point f y) (rowsOf H9b c).points u = 1) :
    lengthsOK (rowsOf H9b c) units = true := by
  obtain ⟨h1, h2⟩ := describes C S.anch hO
  refine C.supp n π _ _ _ _ _ S.anch.odd h1 h2 _ fun T _ hs ↦ ?_
  cases hr : supportRejects (rowsOf H9b c).points units (pointsIn T (rowsOf H9b c).A)
      (pointsIn T (rowsOf H9b c).B) with
  | false => simp
  | true =>
    exfalso
    simp only [supportRejects, List.any_eq_true] at hr
    obtain ⟨swap, -, rev, -, k, -, hk⟩ := hr
    have hX : ∀ a b : List ℕ, orient rev (if swap = true then b else a) =
        orient rev (if (swap != false) = true then b else a) := by simp
    have hY : ∀ a b : List ℕ, orient rev (if swap = true then a else b) =
        orient rev (if (swap != true) = true then b else a) := by cases swap <;> simp
    rw [hX, hY] at hk
    change namingRejects _ units ⟨swap, rev, rotate k (orientedRow (rowsOf H9b c) T swap rev false)⟩
      (orientedRow (rowsOf H9b c) T swap rev true) = true at hk
    simp only [namingRejects, Bool.or_eq_true, Bool.and_eq_true] at hk
    have hv := isVariant_var π swap rev
    rcases hk with (hk | hk) | ⟨hk, hlex⟩
    · rw [← Win.rowList_9a] at hk
      obtain ⟨-, -, -, hR, hI⟩ := C.naming n 8 π _ _ _ _ _ h1 h2 rowB9a T swap rev k _ rfl hk
      exact S.notCol (hEasy n π S.anch.odd S.sign S.common S.square _ hs
        (.inl ⟨_, _, hv, _, hR, hI⟩))
    · rw [← Win.rowList_13] at hk
      obtain ⟨-, -, -, hR, hI⟩ := C.naming n 12 π _ _ _ _ _ h1 h2 rowB13 T swap rev k _ rfl hk
      exact S.notCol (hEasy n π S.anch.odd S.sign S.common S.square _ hs
        (.inr ⟨_, _, hv, _, hR, hI⟩))
    · rw [← rowList_9b] at hk
      obtain ⟨hlen, hnd, hlt, hR, hI⟩ :=
        C.naming n 8 π _ _ _ _ _ h1 h2 rowB9b T swap rev k _ rfl hk
      obtain ⟨hpos, hgap⟩ := C.interval n π _ _ _ _ _ h1 h2 (by omega)
      have hA' : Anchored (varPerm π swap rev) (copyMap (m := 8) π (point f y)
          ⟨swap, rev, rotate k (orientedRow (rowsOf H9b c) T swap rev false)⟩) rowB9b :=
        ⟨S.anch.odd, S.anch.two_le, hR, by
          rw [hI]; exact C.varSupp n π _ _ S.anch.odd hv _ hs⟩
      refine S.minimal _ _ _ hv hA' ?_
      have hg2 : ∀ g ∈ lexGaps, g.1 < 2 ∧ g.2 < 9 := by decide
      have key := C.lex _ units _ lexGaps _ (fun g hg ↦ (hg2 g hg).1) hpos hu hlex
      have e1 : ∀ N : Naming, N.names.length = 9 → N.names.Nodup →
          (∀ p ∈ N.names, p < 9 + c.types.length) →
          gapVec (varPerm π N.swap N.rev) (copyMap (m := 8) π (point f y) N) =
            lexGaps.map fun g ↦ ((gapIntervals (rowsOf H9b c).points N g).map
              (ivLen π (point f y) (rowsOf H9b c).points)).sum := fun N a1 a2 a3 ↦
        List.map_congr_left fun g hg ↦ hgap N a1 a2 a3 g.1 (hg2 g hg).1 g.2 (hg2 g hg).2
      have e2 := e1 chosen (by simp [chosen]) (by simpa [chosen] using List.nodup_range)
        (by simp only [chosen, List.mem_range]; omega)
      rw [copyMap_chosen] at e2
      have e3 : varPerm π chosen.swap chosen.rev = π := rfl
      rw [e3] at e2
      have e4 : gapVec (varPerm π swap rev) (copyMap (m := 8) π (point f y)
          ⟨swap, rev, rotate k (orientedRow (rowsOf H9b c) T swap rev false)⟩) = _ :=
        e1 ⟨swap, rev, rotate k (orientedRow (rowsOf H9b c) T swap rev false)⟩ hlen hnd hlt
      rw [e2, e4]
      exact key

/-- The comparison of lengths for a window that occurs. -/
theorem windowOK_of_occurs (C : Chain) (hEasy : EasyStatement) (S : Setting π f)
    {y : ℕ → Fin n} {w : WinSpec.Win} (hO : WinOccurs π f rowB9b y w) {empty : List (ℕ × ℕ)}
    (hE : ∀ g ∈ empty, g.1 < 2 ∧ g.2 < 9 ∧ gapLen π f g = 1) : windowOK empty w = true := by
  obtain ⟨hd, he⟩ := C.units n π f S.anch y w.conf hO.conf
  refine lengthsOK_of_occurs C hEasy S hO.conf fun u hu ↦ ?_
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    have hi' : i < w.len - 1 := List.mem_range.mp hi
    have hl : w.len = w.conf.types.length := rfl
    exact hd _ (Nat.mod_lt _ (by decide)) i (by omega) (i + 1) (by omega)
      (hO.mates i (by omega))
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    obtain ⟨a1, a2, a3⟩ := hE g hg
    exact he g.1 a1 g.2 a2 a3 _ (List.mem_singleton.mpr rfl)

/-! ### The windows of length six along the outside circuits -/

/-- A traversal of the outside circuit of `x` with its windows of length six. -/
structure Tour (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (x : Fin n) (r : Bool)
    (z : ℕ → Fin n) (p : ℕ) (w : ℕ → WinSpec.Win) : Prop where
  start : z 0 = x
  trav : IsTraversal π f rowB9b r z
  six_le : 6 ≤ p
  periodic : ∀ i, z (i + p) = z i
  closed : ∀ i y, MatesA f (z i) y ∨ MatesB π f rowB9b (z i) y → ∃ j < p, z j = y
  occ : ∀ i, WinOccurs π f rowB9b (fun j ↦ z (i + j)) (w i)
  len : ∀ i, (w i).len = 6
  wper : ∀ i, w (i + p) = w i
  next : ∀ i, (w i).back = (w (i + 1)).front

theorem exists_tour (C : Chain) (S : Setting π f) {x : Fin n} (hx : x ∉ Set.range f) (r : Bool) :
    ∃ z p w, Tour π f x r z p w := by
  obtain ⟨z, p, h0, hz, hout, hp, hpe, hper, hinj, hcl⟩ :=
    Circuit.circuitStatement n 8 π f rowB9b S.anch.odd S.anch.two_le S.anch.reads S.anch.support
      S.common S.square x hx r
  obtain ⟨w, hw⟩ := C.walk n 8 π f rowB9b S.anch r z p 6 hz hout hpe hper hinj hp
  exact ⟨z, p, w, h0, hz, hp, hper, hcl, fun i ↦ (hw i).1, fun i ↦ (hw i).2.1,
    fun i ↦ (hw i).2.2.2.1, fun i ↦ (hw i).2.2.2.2⟩

theorem mem_win6 {w : WinSpec.Win} (h1 : w ∈ extendAll H9b win5) (h2 : windowOK [] w = true) :
    w ∈ win6 := by
  rw [win6]; exact List.mem_filter.mpr ⟨h1, h2⟩

theorem mem_win6' {w : WinSpec.Win} (h1 : w ∈ win6) (h2 : avoids emptyGaps w.conf = true)
    (h3 : windowOK emptyGaps w = true) : w ∈ win6' := by
  rw [win6']; exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h1, h2⟩, h3⟩

variable {x : Fin n} {r : Bool} {z : ℕ → Fin n} {p : ℕ} {w : ℕ → WinSpec.Win}

theorem Tour.front (C : Chain) (T : Tour π f x r z p w) (i : ℕ) :
    WinOccurs π f rowB9b (fun j ↦ z (i + j)) (w i).front ∧ (w i).front.len = 5 :=
  ⟨(C.parts n 8 π f rowB9b _ _ (T.occ i)).1, by rw [Win.front_len, T.len]⟩

/-- Item (3): the windows of length six that occur are in `win6`. -/
theorem Tour.mem_win6 (C : Chain) (hEasy : EasyStatement) (S : Setting π f)
    (T : Tour π f x r z p w) (i : ℕ) : w i ∈ win6 := by
  refine Rec.mem_win6 ?_ (windowOK_of_occurs C hEasy S (T.occ i) (by simp))
  have h5 : (w i).front ∈ win5 := by
    have h := Win.mem_windows C.rows C.supp C.sgn C.ext C.parts S.anch S.sign 4
      (T.front C i).1 (T.front C i).2
    rw [rowList_9b] at h
    rw [win5]; exact h
  have h := Win.mem_extendAll C.rows C.supp C.sgn C.ext S.anch S.sign (T.occ i)
    (by rw [T.len]; decide) h5
  rwa [rowList_9b] at h

/-- The states along a circuit form a loop in the system on the cyclic states. -/
theorem Tour.loop (C : Chain) (hA : Anchored π f rowB9b) (T : Tour π f x r z p w)
    {W : List WinSpec.Win} {G G' : Graph} (h : G.ok W = true)
    (h' : G'.ok (cyclicWindows G W) = true) (hW : ∀ i, w i ∈ W) (idx : Conf → ℕ) :
    Loop (mkSystem idx G') p (fun i ↦ G'.idx (w i).front) ∧
      ∀ i, (mkSystem idx G').info (G'.idx (w i).front) = infoOf idx (w i).front := by
  have hp : 1 ≤ p := by have := T.six_le; omega
  have key : ∀ i, G'.states[G'.idx (w i).front]? = some (w i).front ∧
      G'.idx (w i).back ∈ G'.succ.getD (G'.idx (w i).front) [] := by
    intro i
    have h := List.all_eq_true.mp h' (w i) (C.cyclic G W p w h hp hW T.wper T.next i).1
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨h.1.1, h.2⟩
  have hlt : ∀ i, G'.idx (w i).front < G'.states.size := fun i ↦
    (Array.getElem?_eq_some_iff.mp (key i).1).1
  have hinfo : ∀ i, (mkSystem idx G').info (G'.idx (w i).front) = infoOf idx (w i).front := by
    intro i
    simp only [System.info, mkSystem, Array.getD_eq_getD_getElem?, Array.getElem?_map, (key i).1,
      Option.map_some, Option.getD_some]
  refine ⟨⟨hp, fun i ↦ by simp only [T.wper], hlt, fun i ↦ ?_, fun i ↦ ?_, ?_⟩, hinfo⟩
  · simpa [mkSystem] using hlt i
  · simp only [← T.next]; exact (key i).2
  · simp only [hinfo]
    exact C.ranked n π f hA z p (fun i ↦ (w i).front) idx hp T.periodic (T.front C)

/-! ### Records along a tour -/

/-- The record centred at the label `z (i + c)`, for an inner label `c` of a state. -/
theorem Tour.record (C : Chain) (T : Tour π f x r z p w) (i : ℕ) {c : ℕ} (h1 : 1 ≤ c)
    (h3 : c ≤ 3) : ∃ y, y 1 = z (i + c) ∧ TripleOccurs π f y (recordAt (w i).front c) :=
  C.recAt n π f _ _ c (T.front C i).1 h1 (by rw [(T.front C i).2]; omega)

theorem centre_out {y : ℕ → Fin n} {c : Conf}
    (h : TripleOccurs π f y c) : y 1 ∉ Set.range f :=
  h.conf.out 1 (by rw [h.len]; decide)

/-- Every record that occurs is the middle record of a state of a tour that starts at its
centre. -/
theorem Tour.centre (C : Chain) (hA : Anchored π f rowB9b) {y : ℕ → Fin n} {c : Conf}
    (h : TripleOccurs π f y c) (T : Tour π f (y 1) r z p w) :
    recordAt (w (p - 2)).front 2 = c := by
  obtain ⟨y', h1, h2⟩ := T.record C (p - 2) (c := 2) (by decide) (by decide)
  refine C.uniq n π f hA y' y _ _ h2 h ?_
  have := T.six_le
  rw [h1, show p - 2 + 2 = 0 + p by omega, T.periodic, T.start]

/-- Every outside label is the centre of a record that occurs. -/
theorem exists_record (C : Chain) (S : Setting π f) (hx : x ∉ Set.range f) :
    ∃ y c, y 1 = x ∧ TripleOccurs π f y c := by
  obtain ⟨z, p, w, T⟩ := exists_tour C S hx false
  obtain ⟨y, h1, h2⟩ := T.record C (p - 2) (c := 2) (by decide) (by decide)
  have := T.six_le
  exact ⟨y, _, by rw [h1, show p - 2 + 2 = 0 + p by omega, T.periodic, T.start], h2⟩

/-- The numbering of the records that occur. -/
theorem numbered (C : Chain) (S : Setting π f) {W : List WinSpec.Win} {G : Graph}
    (hG : G.ok W = true)
    (hW : ∀ x r z p w, Tour π f x r z p w → ∀ i, w i ∈ W) {recs : Array Conf} {idx : Conf → ℕ}
    (hN : recordsNumbered recs idx (cyclicStates G) = true) {y : ℕ → Fin n} {c : Conf}
    (h : TripleOccurs π f y c) : recs[idx c]? = some c := by
  obtain ⟨z, p, w, T⟩ := exists_tour C S (centre_out h) false
  have hp : 1 ≤ p := by have := T.six_le; omega
  have hs := (C.cyclic G W p w hG hp (hW _ _ _ _ _ T) T.wper T.next (p - 2)).2
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hN _ hs) (recordAt (w (p - 2)).front 2)
    (by simp [recordsOf])
  rw [T.centre C S.anch h] at h1
  simpa using h1

/-! ### Item (4): the initial relation -/

theorem occurs_of_pair (C : Chain) (hEasy : EasyStatement) (S : Setting π f) {y y' : ℕ → Fin n}
    {a b : Conf} (ha : TripleOccurs π f y a) (hb : TripleOccurs π f y' b)
    (hd : ∀ i < 3, ∀ j < 3, y i ≠ y' j) : compatible a b = true := by
  obtain ⟨u, hu, v, hv, hO⟩ := C.pair n π f S.anch y y' a b ha hb hd
  refine List.any_eq_true.mpr ⟨u, hu, List.any_eq_true.mpr ⟨v, hv, ?_⟩⟩
  have hl : (⟨pairTypes a b, u, v⟩ : Conf).types.length = 6 := by
    simp [pairTypes, ha.len, hb.len]
  obtain ⟨hun, -⟩ := C.units n π f S.anch _ _ hO
  have hA0 : ∀ i j, MatesA f (join y y' i) (join y y' j) → MatesOn π f rowB9b 0
      (join y y' i) (join y y' j) := fun i j h ↦ by simpa [MatesOn] using h
  have hB1 : ∀ i j, MatesB π f rowB9b (join y y' i) (join y y' j) → MatesOn π f rowB9b 1
      (join y y' i) (join y y' j) := fun i j h ↦ by simpa [MatesOn] using h
  simp only [pairOK, Bool.and_eq_true]
  refine ⟨signOK_of_occurs C S hO, lengthsOK_of_occurs C hEasy S hO fun q hq ↦ ?_⟩
  simp only [pairUnits, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hun 0 (by decide) 0 (by omega) 1 (by omega) (hA0 _ _ ha.mateA)
  · exact hun 1 (by decide) 1 (by omega) 2 (by omega) (hB1 _ _ ha.mateB)
  · exact hun 0 (by decide) 3 (by omega) 4 (by omega) (hA0 _ _ hb.mateA)
  · exact hun 1 (by decide) 4 (by omega) 5 (by omega) (hB1 _ _ hb.mateB)

/-- `D × D ⊆ P` for the initial relation. -/
theorem initial (C : Chain) (hEasy : EasyStatement) (S : Setting π f) {W : List WinSpec.Win}
    {G G' : Graph} (h : G.ok W = true) (h' : G'.ok (cyclicWindows G W) = true)
    (hW : ∀ x r z p w, Tour π f x r z p w → ∀ i, w i ∈ W) {recs : Array Conf} {idx : Conf → ℕ}
    (hN : recordsNumbered recs idx (cyclicStates G) = true) {near : Rel}
    (hnear : nearOK (symmetrize recs.size (lowerRel recs near)) (mkSystem idx G') = true)
    {a b : ℕ} (ha : InD π f idx a) (hb : InD π f idx b) :
    (symmetrize recs.size (lowerRel recs near)).holds a b = true := by
  obtain ⟨y, c, hc, rfl⟩ := ha
  obtain ⟨y', c', hc', rfl⟩ := hb
  have e := numbered C S h hW hN hc
  have e' := numbered C S h hW hN hc'
  have l := (Array.getElem?_eq_some_iff.mp e).1
  have l' := (Array.getElem?_eq_some_iff.mp e').1
  by_cases hs : ∃ i < 3, ∃ j < 3, y i = y' j
  · obtain ⟨i, hi, j, hj, hij⟩ := hs
    rcases C.share n π f S.anch y y' c c' hc hc' i hi j hj hij with h1 | ⟨r, hr⟩
    · rw [C.uniq n π f S.anch y y' c c' hc hc' h1]
      exact C.init recs near _ _ l' l' (.inl rfl)
    · obtain ⟨z, p, w, T⟩ := exists_tour C S (centre_out hc) r
      obtain ⟨hL, hI⟩ := T.loop C S.anch h h' (hW _ _ _ _ _ T) idx
      have h6 := T.six_le
      have hz : ∀ k, z (p - 1 + (k + 1)) = z k := fun k ↦ by
        rw [show p - 1 + (k + 1) = k + p by omega, T.periodic]
      -- the records of the state `z (p - 1), z 0, z 1, z 2, z 3`
      have hrec : ∀ k < 3, ∀ (y'' : ℕ → Fin n) (c'' : Conf), TripleOccurs π f y'' c'' →
          z k = y'' 1 → idx c'' ∈ ((mkSystem idx G').info (G'.idx (w (p - 1)).front)).three := by
        intro k hk y'' c'' h2 h3
        obtain ⟨u, hu, ho⟩ := T.record C (p - 1) (c := k + 1) (by omega) (by omega)
        have : recordAt (w (p - 1)).front (k + 1) = c'' :=
          C.uniq n π f S.anch u y'' _ _ ho h2 (by rw [hu, hz, h3])
        rw [hI, ← this]
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk' with rfl | rfl | rfl <;> simp [infoOf, recordsOf]
      have hall := Array.all_eq_true.mp hnear (G'.idx (w (p - 1)).front) (hL.lt_infos _)
      have hget : (mkSystem idx G').infos[G'.idx (w (p - 1)).front]'(hL.lt_infos _) =
          (mkSystem idx G').info (G'.idx (w (p - 1)).front) := by
        simp [System.info, Array.getD, hL.lt_infos (p - 1)]
      rw [hget] at hall
      refine List.all_eq_true.mp (List.all_eq_true.mp hall _
        (hrec 0 (by decide) y c hc T.start)) _ ?_
      rcases hr z T.trav T.start with h2 | h2
      · exact hrec 1 (by decide) y' c' hc' h2
      · exact hrec 2 (by decide) y' c' hc' h2
  · have hd : ∀ i < 3, ∀ j < 3, y i ≠ y' j := fun i hi j hj hij ↦ hs ⟨i, hi, j, hj, hij⟩
    have g : recs.getD (idx c) default = c := by simp [Array.getD_eq_getD_getElem?, e]
    have g' : recs.getD (idx c') default = c' := by simp [Array.getD_eq_getD_getElem?, e']
    refine C.init recs near _ _ l l' (.inr ?_)
    rw [g, g']
    exact ⟨occurs_of_pair C hEasy S hc hc' hd,
      occurs_of_pair C hEasy S hc' hc fun i hi j hj hij ↦ hd j hj i hi hij.symm⟩

/-! ### Item (6): the cases (ii) and (iii) do not apply -/

/-- The slot codes of the first label of a configuration that occurs. -/
theorem codes_of_occurs {y : ℕ → Fin n} {c : Conf} (hO : Occurs π f rowB9b y c) {i : ℕ}
    (hi : i < c.types.length) :
    CodeAt f (y i) (c.types.getD i (0, 0)).1 ∧
      CodeAt (rowB π f rowB9b) (π (y i)) (c.types.getD i (0, 0)).2 := by
  have hcA := hO.onA.code i (by simpa [Conf.codes] using hi)
  have hcB := hO.onB.code i (by simpa [Conf.codes] using hi)
  simp only [Conf.codes, codeOn, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Nat.reduceBEq,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hcA hcB
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact ⟨hcA, hcB⟩

/-- The gaps of a class that contains the states of a tour include the gaps of its labels. -/
theorem Tour.gaps (C : Chain) (hA : Anchored π f rowB9b) (T : Tour π f x r z p w) {Y : System}
    {idx : Conf → ℕ} {s : ℕ → ℕ} (hI : ∀ i, Y.info (s i) = infoOf idx (w i).front)
    {cls : List ℕ} (hs : ∀ i, s i ∈ cls) (i : ℕ) (j : Fin 9) :
    (InGapA f j (z i) → (Y.gapsOf cls).testBit j.val = true) ∧
      (InGapB π f rowB9b j (z i) → (Y.gapsOf cls).testBit (9 + j.val) = true) := by
  obtain ⟨ho, hl⟩ := T.front C i
  have hl' : 0 < (w i).front.conf.types.length := by
    have : (w i).front.conf.types.length = 5 := hl
    omega
  obtain ⟨hcA, hcB⟩ := codes_of_occurs ho.conf hl'
  have hm : (w i).front.conf.types.getD 0 (0, 0) ∈ (w i).front.conf.types := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl', Option.getD_some]
    exact List.getElem_mem hl'
  obtain ⟨g1, g2⟩ := C.gapsOf Y idx cls (s i) _ _ (hs i) (hI i) hm
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [← Win.code_gap hA.two_le hA.reads.1 hcA hj]; exact g1
  · rw [← Win.code_gap (h := rowB π f rowB9b) hA.two_le hA.reads.2 hcB hj]; exact g2

theorem not_excluded (C : Chain) (S : Setting π f) {Y : System} {idx : Conf → ℕ}
    {cl : List (List ℕ)}
    (hcl : ∀ x, x ∉ Set.range f → ∃ r z p w, Tour π f x r z p w ∧ ∃ s : ℕ → ℕ,
      (∀ i, Y.info (s i) = infoOf idx (w i).front) ∧ ∃ cls ∈ cl, ∀ i, s i ∈ cls) :
    excluded (cl.map Y.gapsOf) = false := by
  cases he : excluded (cl.map Y.gapsOf) with
  | false => rfl
  | true =>
    exfalso
    rcases C.excl _ he with ⟨c, hprop, hmiss⟩ | ⟨IJ, hIJ, hsub⟩
    · rw [← rowList_9b] at hprop
      obtain ⟨hPA, hv⟩ := C.col 8 rowB9b c hprop
      obtain ⟨d, h1, h2, h3, h4⟩ := C.choose n 8 π f rowB9b S.anch
        (fun j ↦ colour (c.linksA.getD j.val 0)) (fun j ↦ colour (c.linksB.getD j.val 0)) (by
          intro x hx
          obtain ⟨r, z, p, w, T, s, hI, cls, hc, hs⟩ := hcl x hx
          obtain ⟨v, hv⟩ := hv _ (hmiss _ (List.mem_map.mpr ⟨cls, hc, rfl⟩))
          refine ⟨v, fun y hy ↦ ?_⟩
          rw [← T.start] at hy
          obtain ⟨i, rfl⟩ := Win.circuit_subset T.closed hy
          exact ⟨fun j hj ↦ (hv j).1 ((T.gaps C S.anch hI hs i j).1 hj),
            fun j hj ↦ (hv j).2 ((T.gaps C S.anch hI hs i j).2 hj)⟩)
      exact S.notCol (Missing.missingStatement n 8 π f rowB9b S.anch.odd S.anch.two_le
        S.anch.reads S.anch.support _ _ _ d hPA h1 h2 h3 h4)
    · refine S.gaps IJ hIJ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · obtain ⟨x, hx, hg⟩ := (C.occ n π f S.anch j).1 hj
        obtain ⟨r, z, p, w, T, s, hI, cls, hc, hs⟩ := hcl x hx
        rw [← T.start] at hg
        exact (hsub _ (List.mem_map.mpr ⟨cls, hc, rfl⟩) j).1 ((T.gaps C S.anch hI hs 0 j).1 hg)
      · obtain ⟨x, hx, hg⟩ := (C.occ n π f S.anch j).2 hj
        obtain ⟨r, z, p, w, T, s, hI, cls, hc, hs⟩ := hcl x hx
        rw [← T.start] at hg
        exact (hsub _ (List.mem_map.mpr ⟨cls, hc, rfl⟩) j).2 ((T.gaps C S.anch hI hs 0 j).2 hg)

/-! ### The rounds keep `D × D ⊆ P` -/

theorem rounds_keep (C : Chain) (S : Setting π f) {W : List WinSpec.Win} {G G' : Graph}
    (h : G.ok W = true) (h' : G'.ok (cyclicWindows G W) = true)
    (hW : ∀ x r z p w, Tour π f x r z p w → ∀ i, w i ∈ W) {idx : Conf → ℕ} {R : ℕ}
    (hR : ∀ a, InD π f idx a → a < R) (k : ℕ) : ∀ P : Rel,
    (∀ a b, InD π f idx a → InD π f idx b → P.holds a b = true) →
    ∀ a b, InD π f idx a → InD π f idx b →
      (rounds (mkSystem idx G') R k P).holds a b = true := by
  induction k with
  | zero => exact fun P hP ↦ hP
  | succ k ih =>
    intro P hP
    refine ih _ ?_
    have ht : ∀ x : {x : Fin n // x ∉ Set.range f}, ∃ z p w, Tour π f x false z p w :=
      fun x ↦ exists_tour C S x.2 false
    choose z p w T using ht
    have hL := fun x ↦ (T x).loop C S.anch h h' (hW _ _ _ _ _ (T x)) idx
    refine C.round (mkSystem idx G') R P _ p (fun x i ↦ G'.idx (w x i).front) (InD π f idx)
      (fun x ↦ (hL x).1) hR (fun a ↦ ⟨?_, ?_⟩) (fun cl hcl ↦ ?_) hP
    · rintro ⟨y, c, hc, rfl⟩
      refine ⟨⟨y 1, centre_out hc⟩, p ⟨y 1, centre_out hc⟩ - 2, ?_⟩
      rw [(hL _).2]
      exact congrArg idx ((T ⟨y 1, centre_out hc⟩).centre C S.anch hc)
    · rintro ⟨x, i, rfl⟩
      obtain ⟨y, -, hy⟩ := (T x).record C i (c := 2) (by decide) (by decide)
      exact ⟨y, _, hy, by rw [(hL x).2]; rfl⟩
    · refine not_excluded C S (idx := idx) fun x hx ↦ ?_
      exact ⟨_, _, _, _, T ⟨x, hx⟩, _, (hL ⟨x, hx⟩).2, hcl ⟨x, hx⟩⟩

/-! ### Item (7): the refinement and the conclusion -/

theorem forDiagonal_apply {P : Rel} {test : Conf → Bool} (h : forDiagonal P test = true)
    {c : Conf} {a : ℕ} (hc : recs[a]? = some c) (hP : P.holds a a = true) : test c = true := by
  have hl := (Array.getElem?_eq_some_iff.mp hc).1
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr hl)
  have g : recs.getD a default = c := by simp only [Array.getD_eq_getD_getElem?, hc, Option.getD_some]
  rw [g, hP] at h1
  simpa using h1

/-- If no record that occurs has a label in the gap `g`, this gap has length one. -/
theorem gapLen_eq_one (C : Chain) (S : Setting π f)
    (hav : ∀ y c, TripleOccurs π f y c → avoids emptyGaps c = true) :
    ∀ g ∈ emptyGaps, gapLen π f g = 1 := by
  have key : ∀ y c, TripleOccurs π f y c → ∀ g ∈ emptyGaps,
      codeOn g.1 (c.types.getD 1 (0, 0)) / 2 ≠ g.2 := by
    intro y c hc g hg
    have hl : 1 < c.types.length := by rw [hc.len]; decide
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (hav y c hc) (c.types.getD 1 (0, 0)) (by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.getElem_mem hl)) g hg
    simpa using h1
  have hA : ∀ j : Fin 9, (0, j.val) ∈ emptyGaps → off (f j) (f (j + 1)) = 1 := by
    intro j hj
    by_contra hne
    obtain ⟨x, hx, hg⟩ := (C.occ n π f S.anch j).1 hne
    obtain ⟨y, c, rfl, hc⟩ := exists_record C S hx
    exact key y c hc _ hj (Win.code_gap S.anch.two_le S.anch.reads.1
      (codes_of_occurs hc.conf (by rw [hc.len]; decide)).1 hg)
  have hB : ∀ j : Fin 9, (1, j.val) ∈ emptyGaps →
      off (π (f (rowB9b j))) (π (f (rowB9b (j + 1)))) = 1 := by
    intro j hj
    by_contra hne
    obtain ⟨x, hx, hg⟩ := (C.occ n π f S.anch j).2 hne
    obtain ⟨y, c, rfl, hc⟩ := exists_record C S hx
    exact key y c hc _ hj (Win.code_gap (h := rowB π f rowB9b) S.anch.two_le S.anch.reads.2
      (codes_of_occurs hc.conf (by rw [hc.len]; decide)).2 hg)
  intro g hg
  have hg' := hg
  simp only [emptyGaps, List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl | rfl | rfl | rfl
  · exact hA 1 hg
  · exact hA 4 hg
  · exact hA 5 hg
  · exact hB 0 hg
  · exact hB 8 hg

/-- A label of a configuration that occurs does not lie in a gap of length one. -/
theorem avoids_of_occurs {y : ℕ → Fin n} {c : Conf} (hO : Occurs π f rowB9b y c)
    (h1 : ∀ g ∈ emptyGaps, gapLen π f g = 1) : avoids emptyGaps c = true := by
  refine List.all_eq_true.mpr fun t ht ↦ List.all_eq_true.mpr fun g hg ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨⟨j, hj, ej⟩, ⟨k, hk, ek⟩⟩ := codes_of_occurs hO hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at ej ek
  have hof : ∀ l : Fin 9, Fin.ofNat 9 l.val = l ∧ Fin.ofNat 9 (l.val + 1) = l + 1 := by decide
  have h2 := h1 g hg
  have hr : g.1 = 0 ∨ g.1 = 1 :=
    (by decide : ∀ g ∈ emptyGaps, g.1 = 0 ∨ g.1 = 1) g hg
  simp only [bne_iff_ne, ne_eq]
  intro he
  rcases hr with hr | hr
  · have e : g.2 = j.val := by
      rw [← he, hr]; simp only [codeOn, beq_self_eq_true, ↓reduceIte, ej]; omega
    simp only [gapLen, hr, e, ↓reduceIte, (hof j).1, (hof j).2] at h2
    have := hj.1; have := hj.2; omega
  · have e : g.2 = k.val := by
      rw [← he, hr]; simp only [codeOn, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, ek]; omega
    simp only [gapLen, hr, e, Nat.one_ne_zero, ↓reduceIte, (hof k).1, (hof k).2] at h2
    have := hk.1; have := hk.2; omega

theorem code_mem {u v : ℕ} (hu : u < 18) (hv : v < 18)
    (h : fifteenCodes.contains (typeCode (u, v)) = true) : (u, v) ∈ fifteenTypes := by
  have key : ∀ u v : Fin 18, fifteenCodes.contains (typeCode (u.val, v.val)) = true →
      (u.val, v.val) ∈ fifteenTypes := by decide
  exact key ⟨u, hu⟩ ⟨v, hv⟩ h

/-- Section 9: if none of the three statements holds, every outside label has one of the fifteen
types. -/
theorem allFifteen (h : WinSpec.records = true) (hEasy : EasyStatement) (C : Chain)
    (S : Setting π f) : AllFifteen π f := by
  simp only [records, graphsOK, numbersOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, ⟨hnA, -⟩, hnear⟩, h6⟩, h9⟩ := h
  have hW : ∀ x r z p w, Tour π f x r z p w → ∀ i, w i ∈ win6 :=
    fun _ _ _ _ _ T ↦ T.mem_win6 C hEasy S
  have hnum : ∀ y c, TripleOccurs π f y c → recs[recIdx c]? = some c :=
    fun _ _ hc ↦ numbered C S hA hW hnA hc
  have hR : ∀ a, InD π f recIdx a → a < recs.size := by
    rintro a ⟨y, c, hc, rfl⟩
    exact (Array.getElem?_eq_some_iff.mp (hnum y c hc)).1
  have p0 : ∀ a b, InD π f recIdx a → InD π f recIdx b → rel0.holds a b = true := by
    intro a b ha hb
    rw [systemB, rel0, lower] at hnear
    rw [rel0, lower]
    exact initial C hEasy S hA hB hW hnA hnear ha hb
  have p6 : ∀ a b, InD π f recIdx a → InD π f recIdx b → rel6.holds a b = true := by
    rw [rel6, systemB]
    exact rounds_keep C S hA hB hW hR 6 rel0 p0
  have hone := gapLen_eq_one C S fun y c hc ↦
    forDiagonal_apply h6 (hnum y c hc) (p6 _ _ ⟨y, c, hc, rfl⟩ ⟨y, c, hc, rfl⟩)
  have hrange : ∀ g ∈ emptyGaps, g.1 < 2 ∧ g.2 < 9 := by decide
  have hW' : ∀ x r z p w, Tour π f x r z p w → ∀ i, w i ∈ win6' := fun x r z p w T i ↦
    mem_win6' (hW x r z p w T i) (avoids_of_occurs (T.occ i).conf hone)
      (windowOK_of_occurs C hEasy S (T.occ i) fun g hg ↦
        ⟨(hrange g hg).1, (hrange g hg).2, hone g hg⟩)
  have p9 : ∀ a b, InD π f recIdx a → InD π f recIdx b → rel9.holds a b = true := by
    rw [rel9, systemD]
    exact rounds_keep C S hC hD hW' hR 3 rel6 p6
  intro x hx
  obtain ⟨y, c, rfl, hc⟩ := exists_record C S hx
  have ht := forDiagonal_apply h9 (hnum y c hc) (p9 _ _ ⟨y, c, hc, rfl⟩ ⟨y, c, hc, rfl⟩)
  obtain ⟨cA, cB⟩ := codes_of_occurs hc.conf (i := 1) (by rw [hc.len]; decide)
  refine ⟨c.types.getD 1 (0, 0), code_mem (Win.code_lt cA) (Win.code_lt cB) ht, ?_, ?_⟩
  · obtain ⟨j, ⟨h1, h2⟩, h3⟩ := cA
    exact ⟨j, h1, h2, h3⟩
  · obtain ⟨j, ⟨h1, h2⟩, h3⟩ := cB
    exact ⟨j, h1, h2, h3⟩

/-- **Proposition 6.1** from the closed computation `records`, Lemma 5.2 and the chains of
`WinStatements.lean` and `RecStatements.lean`. -/
theorem reductionStatement (h : WinSpec.records = true) (hEasy : EasyStatement)
    (hWalk : Win.WindowWalkStatement) (hPart : Win.WindowPartsStatement)
    (hRows : Win.RowsStatement) (hSup : Win.SupportsStatement) (hSgn : Win.SupportSignStatement)
    (hExt : Win.ExtendStatement) (hCol : Win.ColouringStatement) (hCh : Win.ChooseStatement)
    (hVar : Win.VariantAnchorsStatement) (hMin : MinimalStatement)
    (hVarS : VariantSupportStatement) (hNam : NamingStatement) (hInt : IntervalStatement)
    (hUnit : UnitsStatement) (hRec : RecordAtStatement) (hUniq : RecordUniqueStatement)
    (hShare : ShareStatement) (hPair : PairStatement) (hOcc : OccupiedStatement)
    (hRank : RankedStatement) (hLex : LexStatement) (hCyc : CyclicStatement)
    (hRound : RoundStatement) (hInit : InitialStatement) (hGaps : GapsOfStatement)
    (hExcl : ExcludedStatement) : ReductionStatement := by
  intro n π hn hS hN hQ hcol ⟨S, hS1, hS2⟩
  obtain ⟨π₀, σ₀, f₀, hv₀, hA₀⟩ := hVar n 8 π S rowB9b hn (by decide) hS1 hS2
  obtain ⟨π', σ, f, hv, hA, hmin⟩ := hMin n π π₀ σ₀ f₀ hv₀ hA₀
  obtain ⟨v1, v2, v3, v4⟩ := Variant.variantStatement n π π' σ hn (three_le hA) hv
  refine ⟨π', σ, hv, f, hA.reads, hA.support, ?_⟩
  by_cases hG : ∃ IJ ∈ threeStatements, GapStmt π' f IJ.1 IJ.2
  · obtain ⟨IJ, hm, hg⟩ := hG
    simp only [threeStatements, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact .inl hg
    · exact .inr (.inl hg)
    · exact .inr (.inr (.inl hg))
  · refine .inr (.inr (.inr (allFifteen h hEasy ⟨hWalk, hPart, hRows, hSup, hSgn, hExt, hCol, hCh,
      hVarS, hNam, hInt, hUnit, hRec, hUniq, hShare, hPair, hOcc, hRank, hLex, hCyc, hRound, hInit,
      hGaps, hExcl⟩ ⟨hA, v1 hS, v2 hN, fun h ↦ hQ (v3 h), fun h ↦ hcol (v4 h), hmin,
        fun IJ hm hg ↦ hG ⟨IJ, hm, hg⟩⟩)))

end Rec
end PfaffianPermutation
end GraphPuzzles
