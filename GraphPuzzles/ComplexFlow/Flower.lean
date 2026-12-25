module

public import GraphPuzzles.ComplexFlow.Expansion

@[expose] public section

/-!
# The flower snark `J₃` is `P` with one vertex expanded

Isaacs' flower snark `J₃` (vertices `a_i = i`, `b_i = 3 + i`, `c_i = 6 + i`, `d_i = 9 + i`;
claws `a_i b_i, a_i c_i, a_i d_i`; the triangle `b₀ b₁ b₂`; the hexagon `c₀ c₁ c₂ d₀ d₁ d₂`) is
isomorphic to `PS {1}`, the expansion of `u₀ = 1`.  The complex flow number is invariant under
endpoint isomorphisms, so `φ_c(J₃) = φ_c(P)`.
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles LoopMultigraph

/-- **Isaacs' flower snark `J₃`.** -/
def flowerJ3 : LoopMultigraph (Fin 12) (Fin 18) :=
  ⟨![![0, 3], ![0, 6], ![0, 9], ![1, 4], ![1, 7], ![1, 10], ![2, 5], ![2, 8], ![2, 11],
     ![3, 4], ![4, 5], ![5, 3], ![6, 7], ![7, 8], ![8, 9], ![9, 10], ![10, 11], ![11, 6]]⟩

/-! ### Invariance of the flow number -/

section Congr

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  [DecidableEq V] [DecidableEq V']

theorem isRFlow_pullIso {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (σ : EndpointIso G G') {r : ℝ} {f : E' → ℂ} (hf : IsRFlow G' r f) :
    IsRFlow G r (pullIso σ f) :=
  ⟨isVFlow_pullIso σ hf.1, fun e => by rw [norm_pullIso]; exact hf.2 _⟩

/-- The complex flow number is invariant under endpoint isomorphisms. -/
theorem phiC_congr {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (σ : EndpointIso G G') : phiC G = phiC G' := by
  unfold phiC flowNum
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf⟩; exact ⟨_, isRFlow_pullIso σ.symm hf⟩
  · rintro ⟨f, hf⟩; exact ⟨_, isRFlow_pullIso σ hf⟩

end Congr

/-! ### The isomorphism `PS {1} ≅ J₃` -/

/-- The vertex map. -/
def j3V : Fin 10 → Fin 3 → Fin 12 :=
  ![![0, 0, 0], ![3, 4, 5], ![1, 0, 0], ![7, 0, 0], ![6, 0, 0], ![9, 0, 0], ![2, 0, 0],
    ![10, 0, 0], ![8, 0, 0], ![11, 0, 0]]

/-- The inverse vertex map. -/
def j3Vinv : Fin 12 → Fin 10 × Fin 3 :=
  ![(0, 0), (2, 0), (6, 0), (1, 0), (1, 1), (1, 2), (4, 0), (3, 0), (8, 0), (5, 0), (7, 0),
    (9, 0)]

theorem j3Vinv_mem : ∀ k, (j3Vinv k).1 ∈ ({1} : Finset (Fin 10)) ∨ (j3Vinv k).2 = 0 := by
  decide

/-- The vertex bijection `V(P_{u₀}) ≃ V(J₃)`. -/
def j3VE : VS {1} ≃ Fin 12 where
  toFun p := j3V p.1.1 p.1.2
  invFun k := ⟨j3Vinv k, j3Vinv_mem k⟩
  left_inv := by decide
  right_inv := by decide

/-- The edge map on old edges. -/
def j3Eo : Fin 15 → Fin 18 := ![0, 3, 4, 12, 1, 2, 6, 5, 13, 17, 15, 7, 16, 14, 8]

/-- The inverse edge map. -/
def j3Einv : Fin 18 → ES {1} :=
  ![Sum.inl 0, Sum.inl 4, Sum.inl 5, Sum.inl 1, Sum.inl 2, Sum.inl 7, Sum.inl 6, Sum.inl 11,
    Sum.inl 14, Sum.inr ⟨(1, 0), by decide⟩, Sum.inr ⟨(1, 1), by decide⟩,
    Sum.inr ⟨(1, 2), by decide⟩, Sum.inl 3, Sum.inl 8, Sum.inl 13, Sum.inl 10, Sum.inl 12,
    Sum.inl 9]

/-- The edge bijection `E(P_{u₀}) ≃ E(J₃)`. -/
def j3EE : ES {1} ≃ Fin 18 where
  toFun := Sum.elim j3Eo (fun q => (![9, 10, 11] : Fin 3 → Fin 18) q.1.2)
  invFun := j3Einv
  left_inv := by decide
  right_inv := by decide

/-- Which edges are reversed. -/
def j3flip : ES {1} → Bool :=
  Sum.elim ![false, true, false, true, true, false, true, false, false, true, false, false,
    false, false, true] (fun _ => false)

theorem j3_map : ∀ (e : ES {1}) (i : Fin 2),
    j3VE ((PS {1}).endAt e i) =
      flowerJ3.endAt (j3EE e) ((if j3flip e then Equiv.swap 0 1 else Equiv.refl (Fin 2)) i) := by
  decide +kernel

/-- **`P_{u₀} ≅ J₃`.** -/
def j3Iso : EndpointIso (PS {1}) flowerJ3 where
  vertexEquiv := j3VE
  edgeEquiv := j3EE
  endEquiv e := if j3flip e then Equiv.swap 0 1 else Equiv.refl (Fin 2)
  map_endAt := j3_map

/-- **Corollary 6.2 (flower).** `φ_c(P_Δ) > φ_c(P) = φ_c(J₃) = 1 + √(7/3)`. -/
theorem flower_J3 : phiC petersen < phiC PDelta ∧ phiC petersen = phiC flowerJ3 ∧
    phiC flowerJ3 = 1 + RR := by
  obtain ⟨h1, h2, h3⟩ := flower
  rw [← phiC_congr j3Iso]
  exact ⟨h1, h2, h3⟩

end GraphPuzzles.ComplexFlow
