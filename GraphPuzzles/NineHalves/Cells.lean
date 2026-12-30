module

public import GraphPuzzles.NineHalves.S3LabBasic
public import GraphPuzzles.NineHalves.S3IneqMain
public import GraphPuzzles.NineHalves.S2NumBasic
public import GraphPuzzles.NineHalves.S13PerMain
public import GraphPuzzles.FrankPermutation.Main
public import GraphPuzzles.FrankPermutation.SecondMain

@[expose] public section

/-! # Local form of a bipartising matching

There is one cell per vertex. A marked end belongs to the matching and presents
no sign. Every other end presents the sign of its vertex. Along each edge, the
two presentations have to be negatives of one another. -/

namespace GraphPuzzles.NineHalves

abbrev Pin := Option Bool

def opp (x : Pin) : Pin := x.map Bool.not

@[simp] theorem opp_opp (x : Pin) : opp (opp x) = x := by cases x <;> simp [opp]

theorem opp_swap {x y : Pin} (h : x = opp y) : y = opp x := by simp [h]

def pin (z m : Bool) : Pin := if m then none else some z

theorem pin_opp {x a y b : Bool} :
    pin x a = opp (pin y b) ↔ a = b ∧ (a = false → x ≠ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

def valSign (b : Bool) : ℤ := if b then 1 else -1

theorem valSign_sign (b : Bool) : valSign b = 1 ∨ valSign b = -1 := by cases b <;> decide

theorem valSign_neg {a b : Bool} (h : a ≠ b) : valSign a = -valSign b := by
  cases a <;> cases b <;> first | decide | contradiction

structure Cell where
  z : Bool
  l : Bool
  r : Bool
  s : Bool
  deriving DecidableEq, Repr

namespace Cell

def left (x : Cell) := pin x.z x.l
def right (x : Cell) := pin x.z x.r
def spoke (x : Cell) := pin x.z x.s
def wt (x : Cell) := x.l.toNat + x.r.toNat + x.s.toNat
def rev (x : Cell) : Cell := ⟨x.z,x.r,x.l,x.s⟩
def neg (x : Cell) : Cell := ⟨!x.z,x.l,x.r,x.s⟩

@[simp] theorem wt_rev (x : Cell) : x.rev.wt = x.wt := by simp [wt,rev,add_comm]
@[simp] theorem wt_neg (x : Cell) : x.neg.wt = x.wt := rfl
@[simp] theorem left_rev (x : Cell) : x.rev.left = x.right := rfl
@[simp] theorem right_rev (x : Cell) : x.rev.right = x.left := rfl
@[simp] theorem spoke_rev (x : Cell) : x.rev.spoke = x.spoke := rfl
@[simp] theorem left_neg (x : Cell) : x.neg.left = opp x.left := by
  simp [left,neg,pin,opp]; split <;> simp_all
@[simp] theorem right_neg (x : Cell) : x.neg.right = opp x.right := by
  simp [right,neg,pin,opp]; split <;> simp_all
@[simp] theorem spoke_neg (x : Cell) : x.neg.spoke = opp x.spoke := by
  simp [spoke,neg,pin,opp]; split <;> simp_all

end Cell

namespace Frame

variable {n : ℕ} [NeZero n] (F : Frame n)

structure Valid (w : Vertex n → Cell) : Prop where
  wt : ∀ v, (w v).wt ≤ 1
  rim : ∀ c u, (w (c,u)).right = opp (w (c,F.succ c u)).left
  spoke : ∀ u, (w (false,u)).spoke = opp (w (true,u)).spoke

def holes (w : Vertex n → Cell) := Finset.univ.filter fun v ↦ (w v).wt = 0

def marking (w : Vertex n → Cell) : Finset (Edge n) :=
  Finset.univ.filter fun e ↦ (match e with
  | .inl v => (w v).r
  | .inr u => (w (false,u)).s : Bool) = true

omit [NeZero n] in
@[simp] theorem rim_mark {w : Vertex n → Cell} {v : Vertex n} :
    Sum.inl v ∈ marking w ↔ (w v).r = true := by simp [marking]

omit [NeZero n] in
@[simp] theorem spoke_mark {w : Vertex n → Cell} {u : Fin n} :
    Sum.inr u ∈ marking w ↔ (w (false,u)).s = true := by simp [marking]

theorem degree_mark (hn : 2 ≤ n) (M : Finset (Edge n)) (c : Bool) (u : Fin n) :
    F.graph.degreeIn M (c,u) =
    (decide (Sum.inl (c,F.pred c u) ∈ M)).toNat + (decide (Sum.inl (c,u) ∈ M)).toNat +
      (decide (Sum.inr u ∈ M)).toNat := by
  let A := Finset.univ.filter (fun v : Vertex n ↦ Sum.inl v ∈ M)
  let B := Finset.univ.filter (fun i : Fin n ↦ Sum.inr i ∈ M)
  have he : M = A.disjSum B := by ext e; cases e <;> simp [A,B]
  have ha : (A.filter fun e ↦ e.1 = c ∧ F.Incident e u) =
      ({(c,F.pred c u), (c,u)} : Finset _).filter (· ∈ A) := by
    ext ⟨d,v⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Incident]
    by_cases h : d = c
    · subst d; simp [A, S2Dist.succ_eq_iff, or_comm, and_comm]
    · simp [h]
  have hne : (c,F.pred c u) ≠ (c,u) := by simp [S2Dist.pred_ne F c hn]
  conv => lhs; rw [he, S3Lab.degreeIn_disjSum F hn, ha, Finset.card_filter, Finset.sum_pair hne]
  simp [A,B,Bool.toNat]

def readCells (M : Finset (Edge n)) (b : Vertex n → Bool) (v : Vertex n) : Cell :=
  ⟨b v, decide (Sum.inl (v.1,F.pred v.1 v.2) ∈ M), decide (Sum.inl v ∈ M),
    decide (Sum.inr v.2 ∈ M)⟩

theorem read_wt (hn : 2 ≤ n) (M : Finset (Edge n)) (b : Vertex n → Bool) (v : Vertex n) :
    (F.readCells M b v).wt = F.graph.degreeIn M v := (F.degree_mark hn M v.1 v.2).symm

theorem read_valid (hn : 2 ≤ n) (M : Finset (Edge n)) (b : Vertex n → Bool)
    (hm : Frank.IsMatching F.graph M) (hb : Frank.IsBipartition F.graph M b) :
    F.Valid (F.readCells M b) := by
  refine ⟨fun v ↦ by rw [F.read_wt hn]; exact hm v, fun c u ↦ ?_, fun u ↦ ?_⟩
  · apply pin_opp.mpr
    simp only [readCells, S2Dist.pred_succ, decide_eq_false_iff_not]
    exact ⟨trivial, hb (.inl (c,u))⟩
  · apply pin_opp.mpr
    exact ⟨rfl, fun h ↦ hb (.inr u) (of_decide_eq_false h)⟩

/-- Apply the matching theorem of Graph Puzzles IV.9 to a completed frame. -/
theorem obtain_two (hn : 3 ≤ n) (hne : n ≠ 5) :
    ∃ w, F.Valid w ∧ (holes w).card = 2 := by
  obtain ⟨M,_,b,hm,hc,hb,-⟩ := FrankPermutation.matching F.graph (S2Num.display F)
    (S2Num.degree_graph F) (S2Num.graph_isSimple F hn)
    (fun ⟨f⟩ ↦ hne (S13Per.length_eq_five ((S2Num.permIso F).symm.trans f)))
  have ht := FrankPermutation.Second.card_missed hm
  refine ⟨_,F.read_valid (by omega) M b hm hb,?_⟩
  have he : holes (F.readCells M b) = Frank.missed F.graph M := by
    ext v; simp [holes,Frank.missed,F.read_wt (show 2 ≤ n by omega)]
  rw [he]
  omega

variable {F} {w : Vertex n → Cell}

theorem Valid.wt_eq (h : F.Valid w) (hn : 2 ≤ n) (v : Vertex n) :
    (w v).wt = F.graph.degreeIn (marking w) v := by
  obtain ⟨c,u⟩ := v
  have hl := (pin_opp.mp (h.rim c (F.pred c u))).1
  rw [S2Dist.succ_pred] at hl
  have hs : (w (false,u)).s = (w (c,u)).s := by
    cases c
    · rfl
    · exact (pin_opp.mp (h.spoke u)).1
  rw [F.degree_mark hn]
  simp [Cell.wt,hl,hs]

theorem Valid.missed (h : F.Valid w) (hn : 2 ≤ n) :
    Frank.missed F.graph (marking w) = holes w := by
  ext v; simp [holes,Frank.missed,h.wt_eq hn]

theorem Valid.alt (h : F.Valid w) (hn : 2 ≤ n) {k : ℕ} (hk : (holes w).card = k) :
    AlternatingWith F.graph (marking w) (fun v ↦ valSign (w v).z) k := by
  refine ⟨fun v ↦ by rw [← h.wt_eq hn]; exact h.wt v, by rw [h.missed hn, hk],
    fun _ ↦ valSign_sign _, ?_⟩
  rintro (⟨c,u⟩|u) he
  · exact valSign_neg ((pin_opp.mp (h.rim c u)).2 (by simpa using he))
  · exact valSign_neg ((pin_opp.mp (h.spoke u)).2 (by simpa using he))

theorem Valid.perfect (h : F.Valid w) (hn : 2 ≤ n) (hk : holes w = ∅) :
    HasBalancedSigning F.graph 9 5 := by
  have ha := h.alt hn (show (holes w).card = 0 by simp [hk])
  refine ⟨_,ha.sign,fun U ↦ ?_⟩
  have hi := S3Ineq.basic_ineq (S2Num.degree_graph F) ha U
  simp only [exposedSum, h.missed hn,hk, Finset.notMem_empty, Finset.filter_false,
    Finset.sum_empty, add_zero, abs_mul, show |(2 : ℤ)| = 2 by decide] at hi
  omega

end Frame
end GraphPuzzles.NineHalves
