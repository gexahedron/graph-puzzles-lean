module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Trial

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n : ℕ}

/-- The chosen arc is traversed forwards exactly when the forward distance is odd. -/
def inArc (d t : ℕ) : Prop := t = 0 ∨ (if d % 2 = 1 then t ≤ d else d ≤ t)

/-- Away from the initial vertex, even forward distance means that the
doubled edge goes to the successor, in either orientation of the selected arc. -/
def goUp (d t : ℕ) : Bool :=
  if t = 0 then decide (d % 2 = 1) else decide (t % 2 = 0)

def nextV (F : Frame n) (a : Fin n) (dir : Bool) : Fin n :=
  if dir then F.up a else F.dn a

theorem reverseDAdj {π : Equiv.Perm (Fin n)} {m : PEdge n → ℕ} {u v : Bool × Fin n}
    (h : DAdj π m u v) : DAdj π m v u := by
  obtain ⟨e, he, hj⟩ := h
  exact ⟨e, he, hj.symm⟩

private theorem forwardDAdj (F : Frame n) {ℓ : ℕ} (hD : DAdjStatement) (ho : n % 2 = 1)
    (hn : 3 ≤ n) (hl : ℓ % 2 = 1) (hlt : ℓ < n) (x : Fin n) (hpos : 0 < F.D 0 ℓ)
    (hd : (F.fdn ℓ : ℤ) = n - F.D 0 ℓ) (hod : F.fdn ℓ % 2 = 1)
    (h : F.fd x ≤ F.fdn ℓ) :
    DAdj F.π (F.mult ℓ) (true, F.π x) (true, F.π (nextV F x (goUp (F.fdn ℓ) (F.fd x)))) := by
  have E := (hD _ F ℓ ho hl hlt).2.2.1
  have A := Frame.frameStatement n F ho hn
  by_cases ht : F.fd x % 2 = 0
  · have hg : goUp (F.fdn ℓ) (F.fd x) = true := by simp [goUp, ht, hod]
    rw [hg]
    exact E x hpos (by omega) ht
  · have hltx := A.fd_lt x
    have hg : goUp (F.fdn ℓ) (F.fd x) = false := by simp [goUp, ht, show F.fd x ≠ 0 by omega]
    have hy : F.fd (F.dn x) = F.fd x - 1 := by
      rw [A.fd_dn, show F.fd x + (n - 1) = F.fd x - 1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have e := E (F.dn x) hpos (by omega) (by omega)
    rw [((F.dn_eq_iff x _).mp rfl)] at e
    rw [hg]
    exact reverseDAdj e

private theorem backwardDAdj (F : Frame n) {ℓ : ℕ} (hD : DAdjStatement) (ho : n % 2 = 1)
    (hn : 3 ≤ n) (hl : ℓ % 2 = 1) (hlt : ℓ < n) (x : Fin n) (hneg : F.D 0 ℓ < 0)
    (hd : (F.fdn ℓ : ℤ) = -F.D 0 ℓ) (hev : F.fdn ℓ % 2 = 0)
    (h : F.fd x = 0 ∨ F.fdn ℓ ≤ F.fd x) :
    DAdj F.π (F.mult ℓ) (true, F.π x) (true, F.π (nextV F x (goUp (F.fdn ℓ) (F.fd x)))) := by
  have E := (hD _ F ℓ ho hl hlt).2.2.2
  have A := Frame.frameStatement n F ho hn
  have hltx := A.fd_lt x
  have hltl := A.fd_lt (F.lab ℓ)
  change F.fdn ℓ < n at hltl
  by_cases hz : F.fd x = 0
  · have hg : goUp (F.fdn ℓ) (F.fd x) = false := by simp [goUp, hz, hev]
    rw [hg]
    exact E x hneg (by rw [hz, Nat.sub_zero, Nat.mod_self]; omega)
      (by rw [hz, Nat.sub_zero, Nat.mod_self])
  by_cases ht : F.fd x % 2 = 0
  · have hg : goUp (F.fdn ℓ) (F.fd x) = true := by simp [goUp, hz, ht]
    have hy : (n - F.fd (F.up x)) % n = n - F.fd x - 1 := by
      rw [A.fd_up]
      by_cases hlast : F.fd x + 1 = n
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt (show F.fd x + 1 < n by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have e := E (F.up x) hneg (by rw [hy]; omega) (by rw [hy]; omega)
    rw [(F.dn_eq_iff _ x).mpr rfl] at e
    rw [hg]
    exact reverseDAdj e
  · have hg : goUp (F.fdn ℓ) (F.fd x) = false := by simp [goUp, ht, hz]
    rw [hg]
    exact E x hneg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [Nat.mod_eq_of_lt (show n - F.fd x < n by omega)]; omega)

theorem arcDAdj (F : Frame n) {ℓ : ℕ} (hD : DAdjStatement) (ho : n % 2 = 1)
    (hn : 3 ≤ n) (hl : ℓ % 2 = 1) (hlt : ℓ < n) (x : Fin n) (h : inArc (F.fdn ℓ) (F.fd x)) :
    DAdj F.π (F.mult ℓ) (true, F.π x) (true, F.π (nextV F x (goUp (F.fdn ℓ) (F.fd x)))) := by
  have A := Frame.frameStatement n F ho hn
  have hd := A.fdn_eq ℓ (by rw [Nat.mod_eq_of_lt hlt]; omega)
  have he := A.D_even 0 ℓ
  have hz : F.D 0 ℓ ≠ 0 := by
    rw [ne_eq, A.D_eq_zero, Nat.zero_mod, Nat.mod_eq_of_lt hlt]
    omega
  unfold inArc at h
  split_ifs at hd
  · apply backwardDAdj F hD ho hn hl hlt x (by omega) hd (by omega)
    rwa [ite_eq_right (by omega)] at h
  · apply forwardDAdj F hD ho hn hl hlt x (by omega) hd (by omega)
    rw [ite_eq_left (by omega)] at h
    omega

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
