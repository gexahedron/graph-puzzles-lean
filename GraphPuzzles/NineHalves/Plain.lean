module

public import GraphPuzzles.NineHalves.Straight

@[expose] public section

/-! # One or two marked rim stubs, with no internal move

The two marked rim terminals may have a common label on the complementary
shore. Then their common spoke is retained and both vertices are covered. -/

namespace GraphPuzzles.NineHalves.Shore

variable {α : Type*} [DecidableEq α] [Fintype α] (H : Shore α)
  {k : Bool → Bool} {g e h f : Bool}

theorem plain_one (ho : H.Opposite k g e) (d : Bool) :
    H.Offers (if d then 1 else 2) (straight H.J H.p k (oneFlag g e) d) := by
  let u := (H.row g).tip e
  have hn : u ≠ H.t := H.tip_ne g e
  let s (v : α) := if v = H.t then d else decide (v ≠ u)
  let S : Finset (Bool × α) := if d then {(!g,u)} else {(!g,u),(H.J,H.t)}
  have hS (c : Bool) (v : α) :
      (c,v) ∈ S ↔ c = !g ∧ v = u ∨ d = false ∧ c = H.J ∧ v = H.t := by
    cases d <;> simp [S]
  have hw := H.wave_plan k (oneFlag g e) s (by
    intro v hv hs
    have h' : v ≠ H.t := fun h ↦ H.split (h ▸ hv)
    have he : v = u := by simpa [s,h'] using hs
    rw [he]; exact H.opp_tip _ _ _ ho)
  have he := hw.exactly S (by
    intro c v hv
    rcases (hS c v).mp hv with ⟨rfl,rfl⟩|⟨-,rfl,rfl⟩
    · exact H.mem _ (H.tip_full _ _)
    · exact H.t_mem) (by
    intro c v hv
    simp only [one_count,hS]
    change (if c = g ∧ v = u then 1 else 0) + _ = _
    by_cases h : v = H.t
    · subst v
      have hh := (H.label_or hv H.split).1
      cases d <;> simp [s,Ne.symm hn,hh]
    by_cases h' : v = u
    · subst v; cases c <;> cases g <;> simp [s,h]
    · simp [s,h,h'])
  rw [straight_face,show s H.t = d by simp [s]] at he
  refine he.protected ?_ ?_
  · have hh : (!g,u) ≠ (H.J,H.t) := fun h ↦ hn (Prod.mk.inj h).2
    cases d <;> simp [S,hh]
  · intro c v hv
    rcases (hS c v).mp hv with ⟨rfl,rfl⟩|⟨-,rfl,rfl⟩
    · exact ⟨rim g e,.inr ⟨by simp [u],by simp [straight,pin,oneFlag]⟩⟩
    · exact ⟨4,.inl H.site_t⟩

theorem plain_two (hd : rim g e ≠ rim h f) (ho : H.Opposite k g e) (ho' : H.Opposite k h f) :
    H.Offers 0 (straight H.J H.p k (twoFlags g e h f) true) ∨
      H.Offers 2 (straight H.J H.p k (twoFlags g e h f) true) := by
  let u := (H.row g).tip e
  let v := (H.row h).tip f
  have hu : u ≠ H.t := H.tip_ne _ _
  have hv : v ≠ H.t := H.tip_ne _ _
  have hne : u = v → g ≠ h := by
    intro h' he
    have hs : H.site (rim g e) = H.site (rim h f) := by
      rw [site_rim,site_rim]; exact Prod.ext he h'
    exact hd (H.site_inj hs)
  let s (x : α) := decide (x ≠ u ∧ x ≠ v)
  have hw := H.wave_plan k (twoFlags g e h f) s (by
    intro x _ hx
    by_cases he : x = u
    · rw [he]; exact H.opp_tip _ _ _ ho
    have he' : x = v := by simpa [s,he] using hx
    rw [he']; exact H.opp_tip _ _ _ ho')
  let S : Finset (Bool × α) := if u = v then ∅ else {(!g,u),(!h,v)}
  have hx := hw.exactly S (by
    intro c x hcx
    by_cases he : u = v
    · simp [S,he] at hcx
    · simp [S,he] at hcx
      rcases hcx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact H.mem _ (H.tip_full _ _)) (by
    intro c x _
    rw [two_count H hd]
    change (if c = g ∧ x = u then 1 else 0) + (if c = h ∧ x = v then 1 else 0) + _ = _
    simp only [s,S,Bool.toNat]
    by_cases he : u = v
    · have h' := hne he
      simp only [he,↓reduceIte,Finset.notMem_empty]
      cases c <;> cases g <;> cases h <;> simp_all <;> split <;> rfl
    · simp only [he,↓reduceIte,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
      cases c <;> cases g <;> cases h <;> simp only [Bool.not_false,Bool.not_true] <;> grind)
  rw [straight_face,show s H.t = true by simp [s,Ne.symm hu,Ne.symm hv]] at hx
  by_cases he : u = v
  · left; apply hx.protected (by simp [S,he]); simp [S,he]
  · right
    have h' : (!g,u) ≠ (!h,v) := fun h ↦ he (Prod.mk.inj h).2
    apply hx.protected (by simp [S,he,h'])
    intro c x hcx
    simp [S,he] at hcx
    rcases hcx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rim g e,.inr ⟨by simp [u],by simp [straight,pin,twoFlags,oneFlag]⟩⟩
    · exact ⟨rim h f,.inr ⟨by simp [v],by simp [straight,pin,twoFlags,oneFlag]⟩⟩

end GraphPuzzles.NineHalves.Shore
