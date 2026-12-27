module

public import GraphPuzzles.RemovableCircuits.TreeRead

@[expose] public section

/-!
# Every reducible pair read from a common starting slot has an admissible tree

Induction on the number of reductions.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Tree

open MarkedPair

variable {S S' : Type}

/-- The two readings of a marked pair, both starting with the link at the slot `b` of the root. -/
structure Reads (M : MarkedPair S) (b : Bool) (P : List S) (ε : S → Bool) (Q : List S)
    (η : S → Bool) : Prop where
  ndP : P.Nodup
  ndQ : Q.Nodup
  memP : ∀ s, s ∈ P ↔ s ≠ M.root
  memQ : ∀ s, s ∈ Q ↔ s ≠ M.root
  pathP : Path M.p ε (M.root, b) P (M.root, !b)
  pathQ : Path M.q η (M.root, b) Q (M.root, !b)

/-- The two orders, with the signs, have an admissible tree; the empty expression is allowed. -/
def HasTree (P Q : List S) (sg : S → Bool) : Prop :=
  P = [] ∨ ∃ t : T S, t.rP = P ∧ t.rQ = Q ∧ t.Admissible sg

section

variable [DecidableEq S] {M : MarkedPair S} {M' : MarkedPair S'}

theorem halfP (r : Reduction M M') : Half M.p M'.p r.f r.i r.j r.a := ⟨r.hij, r.hp, r.map_p⟩

theorem halfQ (r : Reduction M M') : Half M.q M'.q r.f r.i r.j r.c := ⟨r.hij, r.hq, r.map_q⟩

/-- A chosen site over every site of the reduced pair. -/
noncomputable def sec (r : Reduction M M') : S' → S := Function.surjInv r.f_surj

theorem f_sec (r : Reduction M M') (s : S') : r.f (sec r s) = s := Function.surjInv_eq r.f_surj s

theorem sec_f (r : Reduction M M') {x : S} (h1 : x ≠ r.i) (h2 : x ≠ r.j) :
    sec r (r.f x) = x := by
  rcases r.f_inj _ _ (f_sec r (r.f x)) with h | h | h
  · exact h
  · exact absurd h.2 h2
  · exact absurd h.2 h1

theorem f_ne (r : Reduction M M') {x : S} (h1 : x ≠ r.i) (h2 : x ≠ r.j) : r.f x ≠ r.f r.i := by
  intro h
  rcases r.f_inj _ _ h with h | h | h
  · exact h1 h
  · exact r.hij h.2
  · exact h2 h.1

theorem nodup_map (r : Reduction M M') {A : List S} (hA : ∀ x ∈ A, x ≠ r.i ∧ x ≠ r.j)
    (nd : A.Nodup) : (A.map r.f).Nodup :=
  List.Nodup.of_map (sec r) (by
    have e : (A.map r.f).map (sec r) = A := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id)
        (fun x hx ↦ sec_f r (hA x hx).1 (hA x hx).2)).trans (List.map_id _)
    rw [e]
    exact nd)

/-- An inner digon has a site whose sign is the inversion bit. -/
theorem inner_sign {ε η : S → Bool} {i j s t s' t' : S} {a c : Bool} {y y' : S × Bool}
    (hij : i ≠ j) (hst : (s = i ∧ t = j) ∨ (s = j ∧ t = i))
    (hst' : (s' = i ∧ t' = j) ∨ (s' = j ∧ t' = i))
    (h : Lk (i, a) y (s, !ε s) (t, ε t)) (h' : Lk (i, c) y' (s', !η s') (t', η t'))
    (inner : a = c ∨ y = y') :
    xor (ε s) (η s) = xor (decide (s = j)) (decide (s' = j)) ∨
      xor (ε t) (η t) = xor (decide (s = j)) (decide (s' = j)) := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Prod.mk.injEq, true_and, hij, false_and] at h1 h2 inner <;>
    rcases inner with inner | inner <;> simp_all

/-- An interior digon: the merged leaf becomes a node with two leaves. -/
theorem step_interior (r : Reduction M M') (hri : M.root ≠ r.i) (hrj : M.root ≠ r.j)
    (IH : ∀ b P ε Q η, Reads M' b P ε Q η → HasTree P Q (fun s ↦ xor (ε s) (η s)))
    {b : Bool} {P Q : List S} {ε η : S → Bool} (h : Reads M b P ε Q η) :
    HasTree P Q (fun s ↦ xor (ε s) (η s)) := by
  classical
  obtain ⟨A, s, t, B, rfl, hst, hl, hA, hB, hP⟩ := (halfP r).interior h.ndP
    (fun e ↦ (h.memP _).1 e rfl) hri hrj ((h.memP _).2 hri.symm) h.pathP
  obtain ⟨C, s', t', D, rfl, hst', hl', hC, hD, hQ⟩ := (halfQ r).interior h.ndQ
    (fun e ↦ (h.memQ _).1 e rfl) hri hrj ((h.memQ _).2 hri.symm) h.pathQ
  have sgn := inner_sign r.hij hst hst' hl hl' r.inner
  let ext (β : Bool) (e : S → Bool) : S' → Bool :=
    fun x ↦ if x = r.f r.i then β else e (sec r x)
  have ext1 : ∀ β e x, x ≠ r.i → x ≠ r.j → ext β e (r.f x) = e x := fun β e x h1 h2 ↦ by
    simp only [ext, ite_eq_right (f_ne r h1 h2), sec_f r h1 h2]
  have ext2 : ∀ β e, ext β e (r.f r.i) = β := fun β e ↦ by simp [ext]
  have mem : ∀ (A B : List S) (s t : S), ((s = r.i ∧ t = r.j) ∨ (s = r.j ∧ t = r.i)) →
      (∀ x ∈ A, x ≠ r.i ∧ x ≠ r.j) → (∀ x ∈ B, x ≠ r.i ∧ x ≠ r.j) →
      (∀ x, x ∈ A ++ s :: t :: B ↔ x ≠ M.root) → (A ++ s :: t :: B).Nodup →
      (A.map r.f ++ r.f r.i :: B.map r.f).Nodup ∧
        ∀ x, x ∈ A.map r.f ++ r.f r.i :: B.map r.f ↔ x ≠ M'.root := by
    intro A B s t hst hA hB hm nd
    have hAB : ∀ x ∈ A ++ B, x ≠ r.i ∧ x ≠ r.j := fun x hx ↦
      (List.mem_append.1 hx).elim (hA x) (hB x)
    have ndAB : (A ++ B).Nodup :=
      nd.sublist (List.Sublist.append_left ((List.sublist_cons_self _ _).trans
        (List.sublist_cons_self _ _)) A)
    have n1 := nodup_map r hAB ndAB
    constructor
    · rw [List.nodup_middle, List.nodup_cons, ← List.map_append]
      refine ⟨fun e ↦ ?_, n1⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 e
      exact f_ne r (hAB x hx).1 (hAB x hx).2 e
    · intro x
      rw [r.root]
      have hx := f_sec r x
      constructor
      · rintro h rfl
        rw [List.mem_append, List.mem_cons] at h
        have : r.f M.root ∈ (A ++ B).map r.f := by
          rw [List.map_append, List.mem_append]
          exact h.imp id (fun h ↦ h.resolve_left (f_ne r hri hrj))
        obtain ⟨y, hy, e⟩ := List.mem_map.1 this
        have e2 := congrArg (sec r) e
        rw [sec_f r (hAB y hy).1 (hAB y hy).2, sec_f r hri hrj] at e2
        refine (hm y).1 ?_ e2
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        exact hy.imp id (fun h ↦ Or.inr (Or.inr h))
      · intro h
        have h1 : sec r x ≠ M.root := fun e ↦ h (by rw [← hx, e])
        have h2 := (hm _).2 h1
        simp only [List.mem_append, List.mem_cons] at h2 ⊢
        have h3 : sec r x = r.i ∨ sec r x = r.j → x = r.f r.i := by
          rintro (e | e) <;> rw [← hx, e]
          exact r.f_ij.symm
        have h4 : ∀ {A : List S}, sec r x ∈ A → x ∈ A.map r.f := fun h ↦
          List.mem_map.2 ⟨_, h, hx⟩
        rcases h2 with h2 | h2 | h2 | h2
        · exact Or.inl (h4 h2)
        · exact Or.inr (Or.inl (h3 (by rw [h2]; exact hst.imp (·.1) (·.1))))
        · exact Or.inr (Or.inl (h3 (by rw [h2]; exact hst.symm.imp (·.2) (·.2))))
        · exact Or.inr (Or.inr (h4 h2))
  have mP := mem A B s t hst hA hB h.memP h.ndP
  have mQ := mem C D s' t' hst' hC hD h.memQ h.ndQ
  have hR : Reads M' b (A.map r.f ++ r.f r.i :: B.map r.f) (ext (decide (s = r.j)) ε)
      (C.map r.f ++ r.f r.i :: D.map r.f) (ext (decide (s' = r.j)) η) :=
    ⟨mP.1, mQ.1, mP.2, mQ.2, by rw [r.root]; exact hP _ (ext1 _ _) (ext2 _ _),
      by rw [r.root]; exact hQ _ (ext1 _ _) (ext2 _ _)⟩
  obtain h0 | ⟨τ, t1, t2, t3⟩ := IH _ _ _ _ _ hR
  · simp at h0
  let k := xor (decide (s = r.j)) (decide (s' = r.j))
  let σ : S' → T S := fun x ↦
    if x = r.f r.i then .node k (.leaf s) (.leaf t) else .leaf (sec r x)
  have σ1 : σ (r.f r.i) = .node k (.leaf s) (.leaf t) := by simp [σ]
  have σ2 : ∀ x, x ≠ r.i ∧ x ≠ r.j → σ (r.f x) = .leaf x := fun x h ↦ by
    simp only [σ, ite_eq_right (f_ne r h.1 h.2), sec_f r h.1 h.2]
  have flat : ∀ (F : T S → List S) (_ : ∀ x, F (.leaf x) = [x]) (A : List S),
      (∀ x ∈ A, x ≠ r.i ∧ x ≠ r.j) → (A.map r.f).flatMap (fun a ↦ F (σ a)) = A := by
    intro F hF A hA
    induction A with
    | nil => rfl
    | cons a A ih =>
      rw [List.map_cons, List.flatMap_cons, σ2 a (hA a (by simp)), hF,
        ih (fun x hx ↦ hA x (by simp [hx]))]
      rfl
  refine Or.inr ⟨τ.bind σ, ?_, ?_, ?_⟩
  · rw [T.bind_rP, t1, List.flatMap_append, List.flatMap_cons, flat T.rP (fun _ ↦ rfl) A hA,
      flat T.rP (fun _ ↦ rfl) B hB, σ1]
    simp [T.rP]
  · rw [T.bind_rQ, t2, List.flatMap_append, List.flatMap_cons, flat T.rQ (fun _ ↦ rfl) C hC,
      flat T.rQ (fun _ ↦ rfl) D hD, σ1]
    have hij := r.hij
    have hji := hij.symm
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [k, T.rQ, hij]
  · refine T.bind_sub σ (fun x ↦ ?_) (fun x k' ↦ ?_) false τ t3
    · by_cases hx : x = r.f r.i
      · subst hx
        rw [σ1, ext2, ext2]
        exact ⟨rfl, sgn⟩
      · simp only [σ, ext, ite_eq_right hx]; rfl
    · by_cases hx : x = r.f r.i
      · subst hx
        rw [σ1]
        exact ⟨Or.inr ⟨rfl, sgn⟩, trivial, trivial⟩
      · simp only [σ, ite_eq_right hx]; trivial

/-- A digon at the root: the other site is attached as a leaf at a new root. -/
theorem step_root (r : Reduction M M') {o : S}
    (hro : (M.root = r.i ∧ o = r.j) ∨ (M.root = r.j ∧ o = r.i))
    (IH : ∀ b P ε Q η, Reads M' b P ε Q η → HasTree P Q (fun s ↦ xor (ε s) (η s)))
    {b : Bool} {P Q : List S} {ε η : S → Bool} (h : Reads M b P ε Q η) :
    HasTree P Q (fun s ↦ xor (ε s) (η s)) := by
  classical
  have hor : o ≠ M.root := by
    rcases hro with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [r.hij.symm, r.hij]
  have hroot : M'.root = r.f r.i := by
    rw [r.root]
    rcases hro with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    exact r.f_ij.symm
  obtain ⟨A, hA, hP⟩ := (halfP r).root h.ndP
    (fun e ↦ (h.memP _).1 e rfl) ((h.memP _).2 hor) hro h.pathP
  obtain ⟨C, hC, hQ⟩ := (halfQ r).root h.ndQ
    (fun e ↦ (h.memQ _).1 e rfl) ((h.memQ _).2 hor) hro h.pathQ
  have ext1 : ∀ e : S → Bool, ∀ x, x ≠ r.i → x ≠ r.j → (e ∘ sec r) (r.f x) = e x :=
    fun e x h1 h2 ↦ by simp only [Function.comp, sec_f r h1 h2]
  -- the shortened orders read the sites other than the new root
  have mem : ∀ (A L : List S), (∀ x ∈ A, x ≠ r.i ∧ x ≠ r.j) →
      (L = o :: A ∨ L = A ++ [o]) → (∀ x, x ∈ L ↔ x ≠ M.root) → L.Nodup →
      (A.map r.f).Nodup ∧ ∀ x, x ∈ A.map r.f ↔ x ≠ M'.root := by
    intro A L hA hL hm nd
    have ndA : A.Nodup := by
      rcases hL with rfl | rfl
      · exact nd.of_cons
      · exact (List.nodup_append.1 nd).1
    have hm' : ∀ x, x ∈ A ∨ x = o ↔ x ≠ M.root := fun x ↦ by
      rw [← hm]; rcases hL with rfl | rfl <;> simp [or_comm]
    refine ⟨nodup_map r hA ndA, fun x ↦ ⟨fun hx e ↦ ?_, fun hx ↦ ?_⟩⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact f_ne r (hA y hy).1 (hA y hy).2 (e.trans hroot)
    · have hs := f_sec r x
      have h1 : ∀ y, r.f y = r.f r.i → sec r x ≠ y := fun y hy e ↦ hx (by
        rw [hroot, ← hs, e, hy])
      have h2 : r.f M.root = r.f r.i := by rw [← r.root, hroot]
      have h3 : r.f o = r.f r.i := by
        rcases hro with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
        exact r.f_ij.symm
      exact List.mem_map.2 ⟨_, ((hm' _).2 (h1 _ h2)).resolve_right (h1 _ h3), hs⟩
  have mP := mem A P hA (hP.imp (·.1) (·.1)) h.memP h.ndP
  have mQ := mem C Q hC (hQ.imp (·.1) (·.1)) h.memQ h.ndQ
  have back : ∀ (A : List S), (∀ x ∈ A, x ≠ r.i ∧ x ≠ r.j) →
      (A.map r.f).flatMap (fun a ↦ [sec r a]) = A := by
    intro A hA
    induction A with
    | nil => rfl
    | cons a A ih =>
      rw [List.map_cons, List.flatMap_cons, sec_f r (hA a (by simp)).1 (hA a (by simp)).2,
        ih (fun x hx ↦ hA x (by simp [hx]))]
      rfl
  -- pull a tree of the reduced pair back to the original sites
  have pull : ∀ {P' Q' : List S} {sg : S → Bool}, (∀ x ∈ P', x ≠ r.i ∧ x ≠ r.j) →
      (∀ x ∈ Q', x ≠ r.i ∧ x ≠ r.j) → HasTree (P'.map r.f) (Q'.map r.f) (sg ∘ sec r) →
      P' = [] ∨ ∃ t : T S, t.rP = P' ∧ t.rQ = Q' ∧ t.Sub sg false := by
    rintro P' Q' sg h1 h2 (h | ⟨t, t1, t2, t3⟩)
    · exact Or.inl (List.map_eq_nil_iff.1 h)
    · refine Or.inr ⟨t.bind fun x ↦ .leaf (sec r x), ?_, ?_, ?_⟩
      · rw [T.bind_rP, t1]; exact back P' h1
      · rw [T.bind_rQ, t2]; exact back Q' h2
      · exact T.bind_sub (sg := sg ∘ sec r) (sg' := sg) (fun x ↦ .leaf (sec r x))
          (fun _ ↦ rfl) (fun _ _ ↦ trivial) false t t3
  have nilQ : A = [] → C = [] := fun e ↦ by
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    have := (mQ.2 (r.f x)).1 (List.mem_map_of_mem hx)
    rw [← mP.2, e] at this
    simp at this
  by_cases hA0 : A = []
  · have hC0 := nilQ hA0
    subst hA0 hC0
    refine Or.inr ⟨.leaf o, ?_, ?_, trivial⟩
    · rcases hP with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e, T.rP]
    · rcases hQ with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e, T.rQ]
  have nn : (fun x ↦ !(fun x ↦ !η x) x) = η := by funext x; simp
  -- opposite extremes: the digon is inner only if the sign of `o` is one
  have sgn : ∀ d, Lk (r.i, r.a) (M.p (r.i, r.a)) (M.root, d) (o, xor (d ^^ b) (ε o)) →
      Lk (r.i, r.c) (M.q (r.i, r.c)) (M.root, !d) (o, !xor (d ^^ b) (η o)) →
      xor (ε o) (η o) = true := by
    intro d h1 h2
    have inner := r.inner
    have hij := r.hij
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h2 with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
      rw [e2, e4] at inner <;> simp only [Prod.mk.injEq] at e1 e3 inner
    · rcases inner with inner | inner
      · rw [e1.2, e3.2] at inner; simp at inner
      · revert inner; cases ε o <;> cases η o <;> cases d <;> cases b <;> simp
    · exact absurd (e3.1.symm.trans e1.1) hor
    · exact absurd (e1.1.symm.trans e3.1) hor
    · rcases inner with inner | inner
      · rw [e1.2, e3.2] at inner
        revert inner; cases ε o <;> cases η o <;> cases d <;> cases b <;> simp
      · simp at inner
  rcases hP with ⟨eP, lP, hP⟩ | ⟨eP, lP, hP⟩ <;> rcases hQ with ⟨eQ, lQ, hQ⟩ | ⟨eQ, lQ, hQ⟩
  · have R : Reads M' (decide (o = r.j)) (A.map r.f) (ε ∘ sec r) (C.map r.f) (η ∘ sec r) :=
      ⟨mP.1, mQ.1, mP.2, mQ.2, by rw [hroot]; exact hP _ (ext1 ε),
        by rw [hroot]; exact hQ _ (ext1 η)⟩
    obtain ⟨t, t1, t2, t3⟩ := (pull (sg := fun s ↦ xor (ε s) (η s)) hA hC
      (IH _ _ _ _ _ R)).resolve_left hA0
    exact Or.inr ⟨.node false (.leaf o) t, by simp [T.rP, t1, eP], by simp [T.rQ, t2, eQ],
      Or.inl rfl, trivial, t3⟩
  · have so := sgn b (by simpa using lP) (by simpa using lQ)
    have R : Reads M' (decide (o = r.j)) (A.map r.f) (ε ∘ sec r) (C.map r.f).reverse
        (fun x ↦ !(η ∘ sec r) x) :=
      ⟨mP.1, List.nodup_reverse.2 mQ.1, mP.2, fun x ↦ by rw [List.mem_reverse]; exact mQ.2 x,
        by rw [hroot]; exact hP _ (ext1 ε), by rw [hroot]; exact (hQ _ (ext1 η)).reverse⟩
    have R' := IH _ _ _ _ _ R
    rw [← List.map_reverse] at R'
    obtain ⟨t, t1, t2, t3⟩ := (pull (sg := fun s ↦ xor (ε s) (!η s)) hA
      (fun x hx ↦ hC x (List.mem_reverse.1 hx)) R').resolve_left hA0
    simp only [Bool.xor_not] at t3
    exact Or.inr ⟨.node true (.leaf o) t.comp, by simp [T.rP, T.comp_rP, t1, eP],
      by simp [T.rQ, T.comp_rQ, t2, eQ], Or.inr ⟨rfl, Or.inl so⟩, trivial,
      T.comp_sub (fun s ↦ xor (ε s) (η s)) false t t3⟩
  · have so := sgn (!b) (by simpa using lP) (by simpa using lQ)
    have R : Reads M' (!decide (o = r.j)) (A.map r.f) (ε ∘ sec r) (C.map r.f).reverse
        (fun x ↦ !(η ∘ sec r) x) :=
      ⟨mP.1, List.nodup_reverse.2 mQ.1, mP.2, fun x ↦ by rw [List.mem_reverse]; exact mQ.2 x,
        by rw [hroot, Bool.not_not]; exact hP _ (ext1 ε),
        by rw [hroot, Bool.not_not]; exact (hQ _ (ext1 η)).reverse⟩
    have R' := IH _ _ _ _ _ R
    rw [← List.map_reverse] at R'
    obtain ⟨t, t1, t2, t3⟩ := (pull (sg := fun s ↦ xor (ε s) (!η s)) hA
      (fun x hx ↦ hC x (List.mem_reverse.1 hx)) R').resolve_left hA0
    simp only [Bool.xor_not] at t3
    exact Or.inr ⟨.node true t.comp (.leaf o), by simp [T.rP, T.comp_rP, t1, eP],
      by simp [T.rQ, T.comp_rQ, t2, eQ], Or.inr ⟨rfl, Or.inr so⟩,
      T.comp_sub (fun s ↦ xor (ε s) (η s)) false t t3, trivial⟩
  · have R : Reads M' (!decide (o = r.j)) (A.map r.f) (ε ∘ sec r) (C.map r.f) (η ∘ sec r) :=
      ⟨mP.1, mQ.1, mP.2, mQ.2, by rw [hroot, Bool.not_not]; exact hP _ (ext1 ε),
        by rw [hroot, Bool.not_not]; exact hQ _ (ext1 η)⟩
    obtain ⟨t, t1, t2, t3⟩ := (pull (sg := fun s ↦ xor (ε s) (η s)) hA hC
      (IH _ _ _ _ _ R)).resolve_left hA0
    exact Or.inr ⟨.node false t (.leaf o), by simp [T.rP, t1, eP], by simp [T.rQ, t2, eQ],
      Or.inl rfl, t3, trivial⟩

end

/-- Every reducible pair read from a common starting slot has an admissible tree. -/
theorem hasTree_of_reducible {S : Type} [Fintype S] [DecidableEq S] {M : MarkedPair S}
    (h : Reducible M) : ∀ b P ε Q η, Reads M b P ε Q η → HasTree P Q (fun s ↦ xor (ε s) (η s)) := by
  induction h with
  | single M hc =>
    intro b P ε Q η h
    left
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    exact (h.memP x).1 hx (Fintype.card_le_one_iff.1 hc.le x M.root)
  | step M M' hr hv _ ih =>
    intro b P ε Q η h
    obtain ⟨r⟩ := hr
    by_cases h1 : M.root = r.i
    · exact step_root r (Or.inl ⟨h1, rfl⟩) ih h
    · by_cases h2 : M.root = r.j
      · exact step_root r (Or.inr ⟨h2, rfl⟩) ih h
      · exact step_interior r h1 h2 ih h

end Tree
end RemovableCircuits
end GraphPuzzles
