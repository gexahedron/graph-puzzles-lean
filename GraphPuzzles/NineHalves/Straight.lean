module

public import GraphPuzzles.NineHalves.Weave
public import GraphPuzzles.NineHalves.Clash

@[expose] public section

/-! # Alternating rows without an internal marked rim edge -/

namespace GraphPuzzles.NineHalves

def tipSign (k : Bool → Bool) (c e : Bool) := k c ^^ (c && e)

def straight (J p : Bool) (k : Bool → Bool) (b : Bool → Bool → Bool) (d : Bool) : Pattern :=
  ends5 (fun c e ↦ pin (tipSign k c e) (b c e)) (pin (k J ^^ p) d)

def oneFlag (g e c f : Bool) := decide (c = g ∧ f = e)

def twoFlags (g e h f c d : Bool) := oneFlag g e c d || oneFlag h f c d

namespace Row
variable {α : Type*} (R : Row α) [DecidableEq α]

def endpointCount (b : Bool → Bool) (v : α) : ℕ :=
  (if v = R.tip false then (b false).toNat else 0) +
  (if v = R.tip true then (b true).toNat else 0)

def wave (x : Bool) (v : α) := x ^^ bit (R.idx v)

theorem thread_plain (hn : 2 ≤ R.n) (x : Bool) (b : Bool → Bool) :
    R.Thread (R.wave x) (R.endpointCount b) b := by
  let f (i : ℕ) := if i = 0 then b false else if i = R.n then b true else false
  apply thread_bonds (by omega) f
  · intro i hi _
    simp [wave,R.pos i (by omega),R.pos _ hi]
  · intro i hi
    have hh : R.get i = R.tip true ↔ i+1 = R.n := by
      change R.get i = R.get (R.n-1) ↔ _
      rw [R.eq hi (by omega)]; omega
    have hl : R.get i = R.tip false ↔ i = 0 := R.eq (j:=0) hi (by omega)
    simp [f,endpointCount,hh,hl,ne_of_lt hi,Bool.toNat]
    grind
  · simp [f]
  · simp [f,show R.n ≠ 0 by omega]

theorem endpoint_one (g e c : Bool) (v : α) :
    R.endpointCount (oneFlag g e c) v = if c = g ∧ v = R.tip e then 1 else 0 := by
  cases e <;> simp [endpointCount,oneFlag,Bool.toNat] <;> grind

theorem endpoint_two {g e h f : Bool} (hd : rim g e ≠ rim h f) (c : Bool) (v : α) :
    R.endpointCount (twoFlags g e h f c) v = R.endpointCount (oneFlag g e c) v +
      R.endpointCount (oneFlag h f c) v := by
  have he (d : Bool) : (twoFlags g e h f c d).toNat =
      (oneFlag g e c d).toNat + (oneFlag h f c d).toNat := by
    simp only [twoFlags,oneFlag,Bool.toNat]
    rw [Ne,rim_eq] at hd
    grind
  simp only [endpointCount,he]
  split_ifs <;> omega

end Row

namespace Shore
variable {α : Type*} [DecidableEq α] (H : Shore α)

def wave (k : Bool → Bool) (c : Bool) := (H.row c).wave (k c)
def rimCount (b : Bool → Bool → Bool) (c : Bool) := (H.row c).endpointCount (b c)

omit [DecidableEq α] in
theorem wave_tip (k : Bool → Bool) (c e : Bool) :
    H.wave k c ((H.row c).tip e) = tipSign k c e := by
  simp [wave,Row.wave,H.bit_tip,tipSign]

omit [DecidableEq α] in
theorem wave_mate (k : Bool → Bool) (c e : Bool) :
    H.wave k (!c) ((H.row c).tip e) = (k (!c) ^^ H.mateBit c e) := rfl

omit [DecidableEq α] in
theorem straight_face (k : Bool → Bool) (b : Bool → Bool → Bool) (s : α → Bool) :
    H.face (H.wave k) b s = straight H.J H.p k b (s H.t) := by
  unfold face straight
  simp only [H.wave_tip]
  rfl

theorem one_count (g e c : Bool) (v : α) :
    H.rimCount (oneFlag g e) c v = if c = g ∧ v = (H.row g).tip e then 1 else 0 := by
  rw [rimCount,Row.endpoint_one]
  by_cases h : c = g <;> simp [h]

theorem two_count {g e h f : Bool} (hd : rim g e ≠ rim h f) (c : Bool) (v : α) :
    H.rimCount (twoFlags g e h f) c v =
      (if c = g ∧ v = (H.row g).tip e then 1 else 0) +
      (if c = h ∧ v = (H.row h).tip f then 1 else 0) :=
  (Row.endpoint_two _ hd c v).trans (congrArg₂ Nat.add (H.one_count g e c v) (H.one_count h f c v))

def Opposite (k : Bool → Bool) (g e : Bool) :=
  tipSign k g e ≠ (k (!g) ^^ H.mateBit g e)

omit [DecidableEq α] in
theorem opp_tip (k : Bool → Bool) (g e : Bool) (h : H.Opposite k g e) :
    H.wave k false ((H.row g).tip e) ≠ H.wave k true ((H.row g).tip e) := by
  have ht := H.wave_tip k g e
  have hm := H.wave_mate k g e
  unfold Opposite at h
  cases g
  · rw [ht]; exact h
  · rw [ht]; exact Ne.symm h

theorem wave_plan (k : Bool → Bool) (b : Bool → Bool → Bool) (s : α → Bool)
    (hs : ∀ v ∈ H.full, s v = false → H.wave k false v ≠ H.wave k true v) :
    H.Plan (H.wave k) (H.rimCount b) b s :=
  ⟨fun c ↦ (H.row c).thread_plain (le_trans (by decide) (H.four_le c)) _ _,hs⟩

variable [Fintype α]

theorem plain_all (k : Bool → Bool) :
    H.Offers 1 (straight H.J H.p k (fun _ _ ↦ false) false) := by
  let s (v : α) := decide (v ≠ H.t)
  have he (v : α) (hv : v ∈ H.full) : s v = true :=
    decide_eq_true (show v ≠ H.t from fun h ↦ H.split (h ▸ hv))
  have h := H.wave_plan k (fun _ _ ↦ false) s
    (by intro v hv h'; rw [he _ hv] at h'; contradiction)
  have hh := h.single _ _ H.t_mem (by
    intro c v hv
    have := (H.labels _ _).mp hv
    by_cases h' : v = H.t
    · subst v
      have hh := (H.label_or hv H.split).1
      simp [rimCount,Row.endpointCount,s,hh]
    · simp [rimCount,Row.endpointCount,s,h'])
  rw [straight_face,show s H.t = false by simp [s]] at hh
  exact hh.protected (by simp) (by
    intro c v hcv
    exact ⟨4,.inl ((H.site_t).trans (Finset.mem_singleton.mp hcv).symm)⟩)

end Shore
end GraphPuzzles.NineHalves
