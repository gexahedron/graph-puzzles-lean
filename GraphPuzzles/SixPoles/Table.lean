module

public import GraphPuzzles.SixPoles.Types

@[expose] public section

/-!
# The set-complete family `𝓕` of Karabáš–Máčajová–Nedela

Table 2 of KMN13: the `38` colour sets `A₁, …, A₉, E₀, …, E₂₈` of degree `6`, given by the
decimal values of their characteristic vectors with respect to the order of Table 1
(`typeList`).
-/

namespace GraphPuzzles
namespace SixPoles

/-- The characteristic vectors of `E₀, …, E₂₈` (KMN13, Table 2). -/
def eMask : ℕ → ℕ
  | 0 => 15275 | 1 => 986027 | 2 => 1003880 | 3 => 1003955 | 4 => 1005470
  | 5 => 107940770 | 6 => 108429655 | 7 => 108429708 | 8 => 108431226 | 9 => 108441953
  | 10 => 108442042 | 11 => 108454116 | 12 => 108456866 | 13 => 259391628
  | 14 => 259394506 | 15 => 259407114 | 16 => 259415138 | 17 => 1112539354
  | 18 => 1112542108 | 19 => 1112554410 | 20 => 1113522412 | 21 => 1113525162
  | 22 => 1113543090 | 23 => 1113545460 | 24 => 1113545730 | 25 => 1186479009
  | 26 => 1186490916 | 27 => 112984273 | 28 => 127372309 | _ => 0

/-- The characteristic vectors of `A₁, …, A₉` (KMN13, Table 2). -/
def aMask : ℕ → ℕ
  | 1 => 1112539137 | 2 => 219 | 3 => 995328 | 4 => 1782 | 5 => 983094 | 6 => 983277
  | 7 => 1186463953 | 8 => 259394321 | 9 => 1186467169 | _ => 0

/-- The colour set `E_i` of KMN13, Table 2. -/
def Eset (i : ℕ) : ColourSet := ofMask (eMask i)

/-- The colour set `A_j` of KMN13, Table 2. -/
def Aset (j : ℕ) : ColourSet := ofMask (aMask j)

/-- The set `Ω` of all `31` colour types. -/
def Omega : ColourSet := Finset.univ

end SixPoles
end GraphPuzzles
