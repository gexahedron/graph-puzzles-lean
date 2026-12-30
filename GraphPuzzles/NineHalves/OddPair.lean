module

public import GraphPuzzles.NineHalves.RootSigns
public import GraphPuzzles.NineHalves.PairRows
public import GraphPuzzles.NineHalves.Weave

@[expose] public section

/-! # Sliding on the odd row of a shore

In both applications pair the interior of the even row. Its ends are
a and b. The third omitted label on the odd row is the partner of t
in that pairing, taking t itself when t is outside the even row.
The one construction handles both parities of the number of full labels. -/

namespace GraphPuzzles.NineHalves.OddPair

variable {α : Type*} [DecidableEq α] (H : Shore α)

abbrev O := H.row false
abbrev E := H.row true
abbrev a := (E H).tip false
abbrev b := (E H).tip true
noncomputable abbrev inner := (E H).along 0
noncomputable abbrev q := inner H H.t
noncomputable abbrev fixed := (inner H).skip H.t

theorem ends_E : (inner H).ends (E H).set = {a H,b H} :=
  (E H).inner_end (H.parity true) (H.pos true)

theorem inner_a : inner H (a H) = a H :=
  (Pairing.mem_ends.mp (show a H ∈ (inner H).ends (E H).set by rw [ends_E]; simp)).2

theorem inner_b : inner H (b H) = b H :=
  (Pairing.mem_ends.mp (show b H ∈ (inner H).ends (E H).set by rw [ends_E]; simp)).2

theorem a_ne : a H ≠ q H := by
  intro he
  have hh := congrArg (inner H).run he
  rw [inner_a,show q H = inner H H.t from rfl,Pairing.back] at hh
  exact H.tip_ne _ _ hh

theorem b_ne : b H ≠ q H := by
  intro he
  have hh := congrArg (inner H).run he
  rw [inner_b,show q H = inner H H.t from rfl,Pairing.back] at hh
  exact H.tip_ne _ _ hh

theorem q_false (hj : H.J = false) : q H = H.t := by
  apply ((E H).picked 0).outside
  change H.t ∉ (H.row true).set
  simp [H.labels,H.split,hj]

theorem q_mem : q H ∈ (O H).set := by
  cases hj : H.J
  · rw [q_false H hj]
    change H.t ∈ (H.row false).set
    simp [H.labels,hj]
  · have hm : H.t ∈ (E H).set := by unfold E; rw [← hj]; exact H.t_mem
    have hne : q H ≠ H.t := by
      intro he
      have hh : H.t ∈ (inner H).ends (E H).set := Pairing.mem_ends.mpr ⟨hm,he⟩
      rw [ends_E,Finset.mem_insert,Finset.mem_singleton] at hh
      exact hh.elim (Ne.symm (H.tip_ne true false)) (Ne.symm (H.tip_ne true true))
    have h := ((E H).picked 0).stable _ hm
    exact H.mem _ (((H.labels _ _).mp h).resolve_right (fun k ↦ hne k.2))

theorem fixed_stable : (fixed H).Stable (O H).set := by
  intro v hv
  by_cases hn : v = H.t ∨ inner H v = H.t
  · change (if v = H.t ∨ inner H v = H.t then v else inner H v) ∈ (O H).set
    rwa [ite_eq_left hn]
  have hv' : v ∈ H.full := ((H.labels _ _).mp hv).resolve_right (fun k ↦ hn (.inl k.2))
  have hm := ((E H).picked 0).stable _ (H.mem true hv')
  have hf : inner H v ∈ H.full := ((H.labels _ _).mp hm).resolve_right (fun k ↦ hn (.inr k.2))
  rw [show fixed H v = inner H v from (inner H).skip_eq _ (not_or.mp hn).1 (not_or.mp hn).2]
  exact H.mem _ hf

theorem ends : (fixed H).ends (O H).set = {a H,b H,q H} := by
  ext v
  rw [Pairing.mem_ends,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  change (v ∈ (O H).set ∧ (inner H).skip H.t v = v) ↔ _
  rw [Pairing.skip_free]
  constructor
  · rintro ⟨hv,he⟩
    by_cases h : v ∈ H.full
    · rcases he with he|rfl|he
      · have hh : v ∈ (inner H).ends (E H).set :=
          Pairing.mem_ends.mpr ⟨H.mem true h,he⟩
        rw [ends_E,Finset.mem_insert,Finset.mem_singleton] at hh
        tauto
      · exact (H.split h).elim
      · exact .inr (.inr he)
    · obtain ⟨hj,rfl⟩ := H.label_or hv h
      exact .inr (.inr (q_false H hj.symm).symm)
  · rintro (rfl|rfl|rfl)
    · exact ⟨H.mem _ (H.tip_full true false),.inl (inner_a H)⟩
    · exact ⟨H.mem _ (H.tip_full true true),.inl (inner_b H)⟩
    · exact ⟨q_mem H,.inr (.inr rfl)⟩

theorem walk : Walk (O H) (fixed H) := by
  refine ⟨H.parity false,fixed_stable H,?_⟩
  have hn := (E H).tips_ne (show 2 ≤ _ by have := H.four_le true; unfold E; omega)
  rw [ends,Finset.card_insert_of_notMem (by simp [a_ne H,show a H ≠ b H from hn]),
    Finset.card_pair (b_ne H)]

noncomputable def signs (z : α → Bool) (c : Bool) (v : α) : Bool :=
  if c then if v = H.t then z (q H) else !z v else z v

theorem t_sign (z : α → Bool) : signs H z H.J H.t = z (q H) := by
  cases hj : H.J
  · simp [signs,q_false H hj]
  · simp [signs]

theorem end_sign (z : α → Bool) (e : Bool) : signs H z true ((E H).tip e) = !z ((E H).tip e) := by
  simp [signs,show (E H).tip e ≠ H.t from H.tip_ne true e]

theorem balance (z : α → Bool) (v : α) (hv : v ∈ H.full) :
    signs H z false v ≠ signs H z true v := by
  have hn : v ≠ H.t := fun h ↦ H.split (h ▸ hv)
  simp [signs,hn]

theorem even_row {z : α → Bool} (hz : (fixed H).Changes z) :
    (E H).Thread (signs H z true) (fun _ ↦ 1) (fun _ ↦ false) := by
  apply Row.even_middle (H.parity true) (H.pos true)
  intro i hi
  let v := (E H).get i
  let u := (E H).get (i+1)
  have he : inner H v = u := ((E H).picked 0).edge hi
  have hn : v ≠ u := by
    have hb := ((E H).picked 0).bound i hi
    exact fun h ↦ (by have := ((E H).eq (by omega : i < _) hb).mp h; omega)
  change signs H z true u = !signs H z true v
  by_cases hv : v = H.t
  · have hu : u ≠ H.t := by rw [← hv]; exact hn.symm
    have hq : q H = u := by unfold q; rwa [← hv]
    simp [signs,hv,hu,hq]
  by_cases hu : u = H.t
  · have hq : q H = v := by unfold q; rw [← hu,← he,Pairing.back]
    simp [signs,hv,hu,hq]
  have hk : fixed H v = u := ((inner H).skip_eq H.t hv (by rwa [he])).trans he
  have hh := hz v (by rw [hk]; exact hn.symm)
  rw [hk] at hh
  simp [signs,hv,hu,hh]

end GraphPuzzles.NineHalves.OddPair
