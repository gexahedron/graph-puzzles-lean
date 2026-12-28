module

public import GraphPuzzles.BergeFulkersonPermutation.TravMult

@[expose] public section

/-!
# Lane Quad: the multiplicities of the four-label trial of a frame

`lm F p q r s` is the trial on the local labels `0, 1, 2, 3` whose selected arcs on `V` run from
the local position `p` to `q` and from `r` to `s`. `Conf` lists the order of the active vertices
on `V` in the form common to the three four-label statements; `exists_global` says that `lm` is a
trial `fourMult` with `FourValid`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

open LoopMultigraph RemovableCircuits Trav

variable {n : ℕ}

/-- The multiplicity of the edge of `U` with local number `k`. -/
def uval (k : ℕ) : ℕ := if k = 0 ∨ k = 2 then 2 else 1

/-- The multiplicity of the edge of `V` with local number `k`. -/
def vval (p q r s k : ℕ) : ℕ :=
  if p ≤ k ∧ k < q then (if (k - p) % 2 = 0 then 2 else 0)
  else if r ≤ k ∧ k < s then (if (k - r) % 2 = 0 then 2 else 0) else 1

/-- The multiplicity of the edge of the rim `b` with local number `k`. -/
def rval (p q r s : ℕ) : Bool → ℕ → ℕ
  | false, k => uval k
  | true, k => vval p q r s k

/-- The four-label trial in the local numbers of the frame. -/
def lm (F : Frame n) (p q r s : ℕ) : PEdge n → ℕ
  | .inr j => if F.num j ≤ 3 then 1 else 2
  | .inl (b, e) => rval p q r s b (eix (dir F b) (base F b) e)

/-- The local position `j` steps after the start of the first unselected arc, read from
`v_2`. -/
def g1 (q r : ℕ) (up1 : Bool) (j : ℕ) : ℕ := if up1 then q + j else r - j

/-- The local position `j` steps after `v_0` on the second unselected arc. -/
def g2 (n : ℕ) (up2 : Bool) (j : ℕ) : ℕ := if up2 then j else n - j

/-- The length of the second unselected arc. -/
def len2 (n p s : ℕ) (up2 : Bool) : ℕ := if up2 then p else n - s

/-- The arrangement of the active vertices on `V`: the selected arcs run from `p` to `q` and from
`r` to `s`; the unselected arc between `q` and `r` joins `v_2` to `v_{f₁}`, the other one joins
`v_0` to `v_{f₂}`. -/
structure Conf (F : Frame n) (p q r s : ℕ) (up1 up2 : Bool) (f1 f2 : ℕ) : Prop where
  api : FrameApi F
  odd : n % 2 = 1
  five : 5 ≤ n
  pq : p < q
  qr : q < r
  rs : r < s
  sn : s ≤ n
  sp : s < n + p
  oddq : (q - p) % 2 = 1
  odds : (s - r) % 2 = 1
  fd2 : F.fdn 2 = if up1 then q else r
  fd1 : F.fdn f1 = if up1 then r else q
  fd3 : F.fdn f2 = if up2 then p else s
  ends : if up2 then s = n else p = 0
  labs : (f1 = 1 ∧ f2 = 3) ∨ (f1 = 3 ∧ f2 = 1)

variable {F : Frame n} {p q r s : ℕ} {up1 up2 : Bool} {f1 f2 : ℕ}

theorem num_le_three (hF : FrameApi F) (h5 : 5 ≤ n) (j : Fin n) :
    F.num j ≤ 3 ↔ j = F.lab 0 ∨ j = F.lab 1 ∨ j = F.lab 2 ∨ j = F.lab 3 := by
  have h : ∀ k, k < n → (F.num j = k ↔ j = F.lab k) := by
    intro k hk
    constructor
    · intro h; rw [← h, hF.lab_num]
    · intro h; rw [h, hF.num_lab, Nat.mod_eq_of_lt hk]
  rw [← h 0 (by omega), ← h 1 (by omega), ← h 2 (by omega), ← h 3 (by omega)]
  omega

theorem fd_eq_fdn (hF : FrameApi F) (j : Fin n) (k : ℕ) : F.fd j = F.fdn k ↔ j = F.lab k :=
  ⟨fun h ↦ hF.fd_inj _ _ h, fun h ↦ by rw [h]; rfl⟩

/-- The local positions of the active vertices of `V`. -/
theorem Conf.act (C : Conf F p q r s up1 up2 f1 f2) (j : Fin n) :
    F.num j ≤ 3 ↔ F.fd j = p ∨ F.fd j = q ∨ F.fd j = r ∨ F.fd j = s ∨ (s = n ∧ F.fd j = 0) := by
  rw [num_le_three C.api C.five, ← fd_eq_fdn C.api, ← fd_eq_fdn C.api, ← fd_eq_fdn C.api,
    ← fd_eq_fdn C.api, C.api.fdn_zero]
  have h2 := C.fd2
  have h1 := C.fd1
  have h3 := C.fd3
  have he := C.ends
  have hsp := C.sp
  have hj := C.api.fd_lt j
  rcases C.labs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases up1 <;> cases up2 <;>
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 h3 he <;> omega

/-! ### Global form -/

theorem uval_true (a e : Fin n) :
    (if off a e = 0 ∨ off a e = 2 then 2 else 1) = uval (eix true a e) := by
  simp only [uval, eix, ↓reduceIte]

theorem uval_false (h5 : 5 ≤ n) (a e : Fin n) :
    (if off (pt false a 3) e = 0 ∨ off (pt false a 3) e = 2 then 2 else 1) =
      uval (eix false a e) := by
  have ha := a.isLt
  have he := e.isLt
  simp only [uval, eix, Bool.false_eq_true, ↓reduceIte, off_eq, pt_false a (show 3 ≤ n by omega),
    sh_val e (show 1 ≤ n by omega)]
  split_ifs <;> omega

/-- The multiplicity on a rim with two selected arcs. -/
def twoArc (s₁ : Fin n) (l₁ : ℕ) (s₂ : Fin n) (l₂ : ℕ) (e : Fin n) : ℕ :=
  if off s₁ e < l₁ then (if off s₁ e % 2 = 0 then 2 else 0)
  else if off s₂ e < l₂ then (if off s₂ e % 2 = 0 then 2 else 0) else 1

theorem twoArc_true (a e : Fin n) (h1 : p < q) (h2 : q < r) (h3 : r < s) (h4 : s ≤ n) :
    twoArc (pt true a p) (q - p) (pt true a r) (s - r) e = vval p q r s (eix true a e) := by
  have ha := a.isLt
  have he := e.isLt
  have e1 : off (pt true a p) e =
      if p ≤ eix true a e then eix true a e - p else eix true a e + n - p := by
    simp only [eix, ↓reduceIte, off_eq, pt_true a (show p ≤ n by omega)]
    split_ifs <;> omega
  have e2 : off (pt true a r) e =
      if r ≤ eix true a e then eix true a e - r else eix true a e + n - r := by
    simp only [eix, ↓reduceIte, off_eq, pt_true a (show r ≤ n by omega)]
    split_ifs <;> omega
  have hx := eix_lt true a e
  unfold twoArc vval
  rw [e1, e2]
  generalize eix true a e = k at *
  split_ifs <;> omega

theorem twoArc_false (a e : Fin n) (h1 : p < q) (h2 : q < r) (h3 : r < s) (h4 : s ≤ n)
    (h5 : (q - p) % 2 = 1) (h6 : (s - r) % 2 = 1) :
    twoArc (pt false a s) (s - r) (pt false a q) (q - p) e = vval p q r s (eix false a e) := by
  have ha := a.isLt
  have he := e.isLt
  have e1 : off (pt false a s) e =
      if eix false a e < s then s - 1 - eix false a e else s + n - 1 - eix false a e := by
    simp only [eix, Bool.false_eq_true, ↓reduceIte, off_eq, pt_false a (show s ≤ n by omega),
      sh_val e (show 1 ≤ n by omega)]
    split_ifs <;> omega
  have e2 : off (pt false a q) e =
      if eix false a e < q then q - 1 - eix false a e else q + n - 1 - eix false a e := by
    simp only [eix, Bool.false_eq_true, ↓reduceIte, off_eq, pt_false a (show q ≤ n by omega),
      sh_val e (show 1 ≤ n by omega)]
    split_ifs <;> omega
  have hx := eix_lt false a e
  unfold twoArc vval
  rw [e1, e2]
  generalize eix false a e = k at *
  split_ifs <;> omega

theorem block_true (h5 : 5 ≤ n) (a j : Fin n) :
    off a j ≤ 3 ↔ j = a ∨ j = sh a 1 ∨ j = sh a 2 ∨ j = sh a 3 := by
  have ha := a.isLt
  have hj := j.isLt
  simp only [off_eq, Fin.ext_iff, sh_val a (show 1 ≤ n by omega), sh_val a (show 2 ≤ n by omega),
    sh_val a (show 3 ≤ n by omega)]
  split_ifs <;> omega

theorem block_false (h5 : 5 ≤ n) (a j : Fin n) : off (pt false a 3) j ≤ 3 ↔ off j a ≤ 3 := by
  have ha := a.isLt
  have hj := j.isLt
  simp only [off_eq, pt_false a (show 3 ≤ n by omega)]
  split_ifs <;> omega

/-- The set of the ends of the selected arcs. -/
theorem ends_set (C : Conf F p q r s up1 up2 f1 f2) (i : Fin n)
    (hi : ∀ j, off i j ≤ 3 ↔ F.num j ≤ 3) (w x y z : Fin n)
    (hw : ∀ j, F.π j = w ∨ F.π j = x ∨ F.π j = y ∨ F.π j = z ↔
      F.fd j = p ∨ F.fd j = q ∨ F.fd j = r ∨ F.fd j = s ∨ (s = n ∧ F.fd j = 0)) :
    ({w, x, y, z} : Finset (Fin n)) = Finset.image F.π {i, sh i 1, sh i 2, sh i 3} := by
  ext t
  obtain ⟨j, rfl⟩ := F.π.surjective t
  have h := hi j
  rw [block_true C.five, C.act, ← hw] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  rw [← h]
  constructor
  · intro h'; exact ⟨j, h', rfl⟩
  · rintro ⟨j', h', e⟩
    rwa [F.π.injective e] at h'

theorem pi_pt (hF : FrameApi F) (j : Fin n) {k : ℕ} (hk : k ≤ n) :
    F.π j = pt F.fwdV (F.π (F.lab 0)) k ↔ F.fd j = k ∨ (k = n ∧ F.fd j = 0) := by
  have h := hF.fd_lt j
  rw [pi_eq F j]
  rcases Nat.lt_or_ge k n with h1 | h1
  · constructor
    · intro e; exact Or.inl (pt_inj _ _ h h1 e)
    · rintro (e | e)
      · rw [e]
      · omega
  · obtain rfl : k = n := le_antisymm hk h1
    rw [pt_n]
    constructor
    · intro e
      right
      refine ⟨rfl, pt_inj _ _ h (by omega) (e.trans (pt_zero _ _).symm)⟩
    · rintro (e | e)
      · omega
      · rw [e.2, pt_zero]

/-- The local multiplicities are those of a four-label trial. -/
theorem exists_global (C : Conf F p q r s up1 up2 f1 f2) :
    ∃ (i s₁ s₂ : Fin n) (l₁ l₂ : ℕ), FourValid F.π i s₁ l₁ s₂ l₂ ∧
      fourMult i s₁ l₁ s₂ l₂ = lm F p q r s := by
  have h5 := C.five
  have hpq := C.pq
  have hqr := C.qr
  have hrs := C.rs
  have hsn := C.sn
  have hsp := C.sp
  have ho1 := C.oddq
  have ho2 := C.odds
  have hU : ∃ i : Fin n, (∀ j, off i j ≤ 3 ↔ F.num j ≤ 3) ∧
      ∀ e, (if off i e = 0 ∨ off i e = 2 then 2 else 1) = uval (eix F.fwdU (F.lab 0) e) := by
    cases h : F.fwdU
    · refine ⟨pt false (F.lab 0) 3, fun j ↦ ?_, uval_false h5 _⟩
      rw [block_false h5, num_eq, h]; rfl
    · refine ⟨F.lab 0, fun j ↦ ?_, uval_true _⟩
      rw [num_eq, h]; rfl
  obtain ⟨i, hi, hiu⟩ := hU
  have hV : ∃ (s₁ s₂ : Fin n) (l₁ l₂ : ℕ), FourValid F.π i s₁ l₁ s₂ l₂ ∧
      ∀ e, twoArc s₁ l₁ s₂ l₂ e = vval p q r s (eix F.fwdV (F.π (F.lab 0)) e) := by
    have key := fun j k (hk : k ≤ n) ↦ pi_pt C.api j hk
    have hb := (F.π (F.lab 0)).isLt
    cases h : F.fwdV
    · rw [h] at key
      refine ⟨pt false _ s, pt false _ q, s - r, q - p, ⟨ho2, ho1, ?_, ?_, ?_⟩,
        fun e ↦ twoArc_false _ e hpq hqr hrs hsn ho1 ho2⟩
      · simp only [off_eq, pt_false _ hsn, pt_false _ (show q ≤ n by omega)]
        split_ifs <;> omega
      · simp only [off_eq, pt_false _ hsn, pt_false _ (show q ≤ n by omega)]
        split_ifs <;> omega
      · have e1 : sh (pt false (F.π (F.lab 0)) s) (s - r) = pt false (F.π (F.lab 0)) r := by
          apply Fin.ext
          rw [sh_val _ (by omega), pt_false _ hsn, pt_false _ (show r ≤ n by omega)]
          split_ifs <;> omega
        have e2 : sh (pt false (F.π (F.lab 0)) q) (q - p) = pt false (F.π (F.lab 0)) p := by
          apply Fin.ext
          rw [sh_val _ (by omega), pt_false _ (show q ≤ n by omega),
            pt_false _ (show p ≤ n by omega)]
          split_ifs <;> omega
        rw [e1, e2]
        refine ends_set C i hi _ _ _ _ fun j ↦ ?_
        rw [key j s hsn, key j r (by omega), key j q (by omega), key j p (by omega)]
        omega
    · rw [h] at key
      refine ⟨pt true _ p, pt true _ r, q - p, s - r, ⟨ho1, ho2, ?_, ?_, ?_⟩,
        fun e ↦ twoArc_true _ e hpq hqr hrs hsn⟩
      · simp only [off_eq, pt_true _ (show p ≤ n by omega), pt_true _ (show r ≤ n by omega)]
        split_ifs <;> omega
      · simp only [off_eq, pt_true _ (show p ≤ n by omega), pt_true _ (show r ≤ n by omega)]
        split_ifs <;> omega
      · have e1 : sh (pt true (F.π (F.lab 0)) p) (q - p) = pt true (F.π (F.lab 0)) q := by
          apply Fin.ext
          rw [sh_val _ (by omega), pt_true _ (show p ≤ n by omega),
            pt_true _ (show q ≤ n by omega)]
          split_ifs <;> omega
        have e2 : sh (pt true (F.π (F.lab 0)) r) (s - r) = pt true (F.π (F.lab 0)) s := by
          apply Fin.ext
          rw [sh_val _ (by omega), pt_true _ (show r ≤ n by omega), pt_true _ hsn]
          split_ifs <;> omega
        rw [e1, e2]
        refine ends_set C i hi _ _ _ _ fun j ↦ ?_
        rw [key j s hsn, key j r (by omega), key j q (by omega), key j p (by omega)]
        omega
  obtain ⟨s₁, s₂, l₁, l₂, hv, hve⟩ := hV
  refine ⟨i, s₁, s₂, l₁, l₂, hv, funext fun e ↦ ?_⟩
  rcases e with ⟨b, e⟩ | j
  · cases b
    · exact hiu e
    · exact hve e
  · simp only [fourMult, lm, hi]

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
