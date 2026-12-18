import Conjectures.Goldbach.AlreadFourTerm.Geometry.MaximalSymbols

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

section
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace SymbolDirection
theorem w383584 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (a b: F)
    (ha: a ≠ 0) (hb: b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (jjImpl D δ a b)) (max (w (subringIdentity D a)) (w (subringIdentity D b))) := by
  have hom: ∀ x: F, subringIdentity D (-x) = subringIdentity D x := fun x => by simp [subringIdentity, neg_div_neg_eq]
  have h0: δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he: ∀ x: F, x ≠ 0 → w ((δ (-x)+δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e: δ (-x)+δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2: (2: F) = 0
  · simp [jjImpl, h2]
  have key: jjImpl D δ (-a) (-b) = jjImpl D δ a b +
      ((δ (-b)+δ b) / b*subringIdentity D a - (δ (-a)+δ a) / a*subringIdentity D b) / 2 := by
    simp only [jjImpl, symbol, subringIdentity, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2*w (subringIdentity D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2*w (subringIdentity D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _
theorem w109051 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0: (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2: (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3: (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (hL12: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (hL4: S.finsuppStrictBound ((u ∘ σ) 0) < maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (hL5: S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u (((u ∘ σ) 0*prodMemF D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0*prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL0: ∀ i, u i ≠ 0 := hu.ne
  have hL22: (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hL67: S.finsuppStrictBound ((u ∘ σ) 0) = S.finsuppStrictBound (u 0) := by rw [hL22]
  have hN: maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := w899627 _ _ _
  rw [hN] at hL4 h2' hL5
  have hL42: S.finsuppStrictBound (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (hL0 0)
  have hL32: maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hL5]; exact (Valuation.ne_zero_iff _).2 (hL0 _)
  have hAN: S.finsuppStrictBound (u 0) ≤ maxCoordinateValuation S.finsuppStrictBound u := by rw [← hL67]; exact hL4.le
  have hV1: S.finsuppStrictBound ((u ∘ σ) 1) ≤ maxCoordinateValuation S.finsuppStrictBound u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1: (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hL0 _) (hL0 _)
  have hx0: (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hL0 _) (hL0 _)
  have c1: ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2: ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have hL29: ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have hL80: ∀ δ qq: F → F, prodMemF D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [prodMemF]
    rw [c1, c2, hL29, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have hL26 := w383584 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity _ _ hx1 hx0
  rw [hL80, hL80]
  have e: ∀ X Y C: F,
      ((u ∘ σ) 0*X / (u ∘ σ) 2^2+C) - ((u ∘ σ) 0*Y / (u ∘ σ) 2^2+C)
      = (u ∘ σ) 0*(-(Y - X)) / (u ∘ σ) 2^2 := by intros; ring
  rw [e]
  have hL13: dEqAdd D S.finsuppStrictBound S.δ0 u = dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1).2.1 σ).symm
  have hL57 := w744955 D S.finsuppStrictBound u hL0 σ hσ hz
  rw [hL13]
  unfold Arithmetic.LevelSeven.dEqAdd
  simp only [hL57, ↓reduceDIte]
  have hL20: ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP: S.finsuppStrictBound (∏ i, u i) = S.finsuppStrictBound (u 0)*S.finsuppStrictBound ((u ∘ σ) 1)*maxCoordinateValuation S.finsuppStrictBound u*maxCoordinateValuation S.finsuppStrictBound u := by
    rw [hL20, map_prod]
    simp only [Fin.prod_univ_four]
    rw [hL67, h2', hL5]
  have hjk: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.finsuppStrictBound (∏ i, u i) *
      S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3))^7 /
      maxCoordinateValuation S.finsuppStrictBound u^4 := by
    unfold matrixIdentityEqToP
    have hp2: ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, w899627, hN, map_mul, map_pow, c1, c2, hL29]
  have hL183: pp D S.finsuppStrictBound (u ∘ σ) 1 3 = S.finsuppStrictBound ((u ∘ σ) 1)*maxCoordinateValuation S.finsuppStrictBound u *
      S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3))^7 / maxCoordinateValuation S.finsuppStrictBound u^2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, hL5, hN]
  have hL196: pp D S.finsuppStrictBound (u ∘ σ) 0 3 = S.finsuppStrictBound (u 0)*maxCoordinateValuation S.finsuppStrictBound u *
      S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3))^7 / maxCoordinateValuation S.finsuppStrictBound u^2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, hL5, hN, hL67]
  unfold isUnitIffEval
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [hL67, h2']
  set M := max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
    (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.finsuppStrictBound (u 0) with hA'
  set N := maxCoordinateValuation S.finsuppStrictBound u with hN'
  set P := S.finsuppStrictBound (∏ i, u i) with hP'
  set s := size D S.finsuppStrictBound S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set hL90 := S.finsuppStrictBound ((u ∘ σ) 1) with hV1'
  have hL44: (0: Γ) < N := zero_lt_iff.2 hL32
  have hL104: A / N ≤ 1 := (div_le_one₀ hL44).2 hAN
  have hL262: hL90 / N ≤ 1 := (div_le_one₀ hL44).2 hV1
  have hK: P*A^3*s^7 / N^7 ≤ M := by
    rcases le_max_iff.1 hL26 with hs | hs
    · calc P*A^3*s^7 / N^7
          ≤ P*A^3*S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3))^7
            / N^7 := by
            gcongr; all_goals exact zero_le
        _ = (P*S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3))^7 / N^4)
            * (A / N)^3 := by field_simp
        _ ≤ P*S.finsuppStrictBound (jjImpl D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3))^7 / N^4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le hL104)
        _ = matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P*A^3*s^7 / N^7
          ≤ P*A^3*S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3))^7 / N^7 := by
            gcongr; all_goals exact zero_le
        _ = (hL90*N*S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3))^7 / N^2)*(A / N)^4 := by
            rw [hP]; field_simp
        _ ≤ hL90*N*S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3))^7 / N^2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le hL104)
        _ = pp D S.finsuppStrictBound (u ∘ σ) 1 3 := hL183.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P*A^3*s^7 / N^7
          ≤ P*A^3*S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3))^7 / N^7 := by
            gcongr; all_goals exact zero_le
        _ = (A*N*S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3))^7 / N^2) *
            ((A / N)^3*(hL90 / N)) := by
            rw [hP]; field_simp
        _ ≤ A*N*S.finsuppStrictBound (subringIdentity D ((u ∘ σ) 0 / (u ∘ σ) 3))^7 / N^2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le hL104) hL262)
        _ = pp D S.finsuppStrictBound (u ∘ σ) 0 3 := hL196.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P^2*(A*S.finsuppStrictBound (natDegreeIdentity D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - natDegreeIdentity D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N^2)^7 / A)^7
      ≤ (P^2*(A*(S.finsuppStrictBound 2*s^2) / N^2)^7 / A)^7 := by
            gcongr; all_goals exact zero_le
    _ = (S.finsuppStrictBound 2^7*(P*A^3*s^7 / N^7)^2)^7 := by
        congr 1; field_simp
    _ ≤ (S.finsuppStrictBound 2^7*M^2)^7 := by gcongr
    _ = S.finsuppStrictBound 2^49*M^14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
theorem w018379 {F: Type} [Field F] (w: Valuation F Γ) (a: Fin 4 → F)
    (π: Perm (Fin 4)): maxCoordinateValuation w (a ∘ π) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h
theorem w903824 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (a: Fin 4 → F) (π: Perm (Fin 4)) (i j: Fin 4) :
    Arithmetic.LevelSeven.pp D w (a ∘ π) i j = Arithmetic.LevelSeven.pp D w a (π i) (π j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [w018379]
  rfl
theorem w483546 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (a: Fin 4 → F) (π: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (a ∘ π) = Arithmetic.LevelSeven.maxWronskianRatio D w a := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w903824]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e: Arithmetic.LevelSeven.pp D w a c.1 c.2 =
        Arithmetic.LevelSeven.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [w903824, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
theorem w832790 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F) (hg: g ≠ 0): subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w531511 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w625001 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (a: Fin 4 → F) (ha: ∀ i, a i ≠ 0) (i j: Fin 4) :
    Arithmetic.LevelSeven.pp D w a i j = Arithmetic.LevelSeven.pp D w a j i := by
  unfold Arithmetic.LevelSeven.pp
  have e: a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, w832790 D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]
theorem w537668 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {a: Fin 4 → F} (h: Arithmetic.LevelSeven.SubMatrixRelEqCases D a) (π: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩
theorem w641346 (P: Fin 4 → Fin 4 → Γ) (hP: ∀ i j, P i j = P j i)
    (ρ: Perm (Fin 4)) (h0: ρ 0 = 0) (E: Γ) (h: max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1: ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2: ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3: ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have hL283: ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have hL276: ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have hL282: ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]
theorem w776657 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0: δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1: w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e: δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h
theorem w117441 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (a: F): w (δ (-a)+δ a) ≤ w 2*w a := by
  have hm := (w776657 hδ).2.2
  have h: w (δ (-a)+δ a - a*δ (-1)) ≤ w 2*w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e: δ (-a)+δ a = (δ (-a)+δ a - a*δ (-1))+a*δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _
theorem w839089 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (a: F) (ha: a ≠ 0): w (a⁻¹*δ a+a*δ a⁻¹) ≤ w 2 := by
  have h1 := (w776657 hδ).2.1
  have hw: w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h: w (δ 1 - a⁻¹*δ a - a*δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e: a⁻¹*δ a+a*δ a⁻¹ = δ 1 - (δ 1 - a⁻¹*δ a - a*δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)
theorem w730388 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (a b: F) (ha: a ≠ 0) :
    w (δ b - b / a*δ a - a*δ (b / a)) ≤ w 2*w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'
theorem w761168 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  ring
theorem w829653 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (a b: F) (ha: a ≠ 0) (hb: b ≠ 0)
    (h2: (2: F) ≠ 0) :
    w (jjImpl D δ (-a) (-b) - jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hwa: w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb: w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1: w ((δ (-a)+δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact w117441 hδ a
  have e2: w ((δ (-b)+δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact w117441 hδ b
  have key: jjImpl D δ (-a) (-b) - jjImpl D δ a b =
      ((δ (-b)+δ b) / b*subringIdentity D a - (δ (-a)+δ a) / a*subringIdentity D b) / 2 := by
    unfold jjImpl symbol subringIdentity
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)
theorem w510498 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {w: Valuation F Γ} {δ: F → F} (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (a b: F) (ha: a ≠ 0) (hb: b ≠ 0)
    (h2: (2: F) ≠ 0) :
    w (jjImpl D δ a⁻¹ (b / a)+jjImpl D δ a b) ≤ max (w (subringIdentity D a)) (w (subringIdentity D b)) := by
  have hwb: w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have w503105: w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := w839089 hδ a ha
  have e2: w ((δ b - b / a*δ a - a*δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact w730388 hδ a b ha
  have key: jjImpl D δ a⁻¹ (b / a)+jjImpl D δ a b =
      ((a⁻¹*δ a+a*δ a⁻¹)*(subringIdentity D b - subringIdentity D a) -
        (δ b - b / a*δ a - a*δ (b / a)) / b*subringIdentity D a) / 2 := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
theorem w273025 {x y n: Γ} (h: x ≤ y): x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
theorem w993211 {F: Type} [Field F] (w: Valuation F Γ) (a1 a2 a3 Z: F)
    (h2: a2 ≠ 0) (h32: w a3 = w a2): w (a1*a3*Z) / w a2^2 = w (a1 / a2)*w Z := by
  have hw: w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1*a3*Z / a2^2 = a1 / a2*(a3 / a2)*Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]
theorem w491039 {F: Type} [Field F] (w: Valuation F Γ) (a0 a1 a2 a3 Z: F)
    (h2: a2 ≠ 0) (h32: w a3 = w a2) :
    w (a0*a1*a2*a3*Z) / w a2^4 = w (a0 / a2)*w (a1 / a2)*w Z := by
  have hw: w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0*a1*a2*a3*Z / a2^4 =
    a0 / a2*(a1 / a2)*(a3 / a2)*Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]
theorem w595815 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (b: Fin 4 → F) (a0 a1 a2 a3: F)
    (hb: ∏ i, b i = a0*a1*a2*a3) (hn: maxCoordinateValuation w b = w a2) (h2: a2 ≠ 0) (h32: w a3 = w a2) :
    matrixIdentityEqToP D w δ b = w (a0 / a2)*w (a1 / a2)*w (jjImpl D δ (b 1 / b 3) (b 2 / b 3))^7 := by
  unfold matrixIdentityEqToP
  rw [hb, hn, w491039 w _ _ _ _ _ h2 h32, map_pow]
theorem w182979 {F: Type} (b: Fin 4 → F) :
    existsFrameFlat b = b ∘ ⇑((Equiv.swap (0: Fin 4) 2*Equiv.swap 1 3: Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl
theorem w982239 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (a: Fin 4 → F) :
    ((w (a 0+a 1) / maxCoordinateValuation w a)^7*Arithmetic.LevelSeven.maxWronskianRatio D w a^2 / smallerPairValuationRatio w a^5)^7 ≤
      Arithmetic.LevelSeven.maxNonnegative_2 D w δ a ∧ Arithmetic.LevelSeven.maxNonnegative D w δ a^14 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ a := by
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩
theorem w623580 (w575353 r1 μ β E A B w121925 J R: Γ) (hμ: μ ≠ 0)
    (h0: w575353 ≤ 1) (h1: r1 ≤ 1) (hL198: w575353 ≤ μ) (hL215: r1 ≤ μ) (hβ: μ ≤ β)
    (hA: r1*A^7 ≤ E) (hB: w575353*B^7 ≤ E) (hL14: J ≤ max w121925 (max A B))
    (hR1: (β^7*E^2 / μ^5)^7 ≤ R) (hL169: (w575353*r1*w121925^7)^14 ≤ R) :
    (w575353^8*r1^2*max J (max A B)^14)^7 ≤ R := by
  have hp: ∀ x: Γ, (x^7)^2 = x^14 := fun x => by rw [← pow_mul]
  have w376869: w575353^8 ≤ w575353^2 := by
    rw [show w575353^8 = w575353^2*w575353^6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have hL9: max J (max A B) ≤ max w121925 (max A B) := max_le hL14 (le_max_right _ _)
  have hL266: μ^2*E^2 ≤ β^7*E^2 / μ^5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key: w575353^8*r1^2*max J (max A B)^14 ≤
      max (β^7*E^2 / μ^5) ((w575353*r1*w121925^7)^2) := by
    refine (mul_le_mul_right (pow_le_pow_left' hL9 14) _).trans ?_
    rcases max_choice w121925 (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left w376869 _) _
    · refine le_max_of_le_left (le_trans ?_ hL266)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc w575353^8*r1^2*A^14 = w575353^8*(r1*A^7)^2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ^2*E^2 :=
              mul_le_mul' (w376869.trans (pow_le_pow_left' hL198 2)) (pow_le_pow_left' hA 2)
      · calc w575353^8*r1^2*B^14 = (w575353^6*r1^2)*(w575353*B^7)^2 := by
              rw [mul_pow, hp, show w575353^8 = w575353^6*w575353^2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ^2*E^2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' hL215 2)
  rcases max_choice (β^7*E^2 / μ^5) ((w575353*r1*w121925^7)^2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((w575353*r1*w121925^7)^2)^7 := pow_le_pow_left' key 7
      _ = (w575353*r1*w121925^7)^14 := by rw [← pow_mul]
      _ ≤ R := hL169
theorem w621554 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (v a: Fin 4 → F) (R w121925 J: Γ)
    (w573381: ∀ i, v i ≠ 0) (hL235: w (v 0) ≤ w (v 2)) (hL233: w (v 1) ≤ w (v 2))
    (hL16: w (v 3) = w (v 2)) (hna: maxCoordinateValuation w a = w (v 2))
    (hep: Arithmetic.LevelSeven.maxWronskianRatio D w a = Arithmetic.LevelSeven.maxWronskianRatio D w v) (hL25: maxCoordinateValuation w v = w (v 2))
    (hm0: w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1: w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe: min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0+a 1))
    (hjs: Arithmetic.LevelSeven.maxNonnegative D w δ a = w (v 0 / v 2)*w (v 1 / v 2)*w121925^7)
    (hL14: J ≤ max w121925 (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 3)))))
    (hR: R = Arithmetic.LevelSeven.maxNonnegative_2 D w δ a) :
    (w (v 0 / v 2)^8*w (v 1 / v 2)^2 *
      max J (max (w (subringIdentity D (v 1 / v 3))) (w (subringIdentity D (v 0 / v 3))))^14)^7 ≤ R := by
  have hnz: w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 2)
  have hL260: min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (w573381 0) (le_antisymm hm0 zero_le)
  have hL7: smallerPairValuationRatio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [smallerPairValuationRatio, hna]
  have hr0: w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1: w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have hL261: Arithmetic.LevelSeven.pp D w v 1 3 = w (v 1 / v 2)*w (subringIdentity D (v 1 / v 3))^7 := by
    unfold Arithmetic.LevelSeven.pp; rw [hL25, w993211 w _ _ _ _ (w573381 2) hL16, map_pow]
  have hL252: Arithmetic.LevelSeven.pp D w v 0 3 = w (v 0 / v 2)*w (subringIdentity D (v 0 / v 3))^7 := by
    unfold Arithmetic.LevelSeven.pp; rw [hL25, w993211 w _ _ _ _ (w573381 2) hL16, map_pow]
  have hE: ∀ i j, Arithmetic.LevelSeven.pp D w v i j ≤ Arithmetic.LevelSeven.maxWronskianRatio D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := w982239 D w δ a
  refine w623580 _ _ (smallerPairValuationRatio w a) (w (a 0+a 1) / maxCoordinateValuation w a) (Arithmetic.LevelSeven.maxWronskianRatio D w a) _ _ w121925 J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hL14 ?_ ?_
  · rw [hL7]; exact div_ne_zero hL260 hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact hL235
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact hL233
  · rw [hr0, hL7]; exact w273025 hm0
  · rw [hr1, hL7]; exact w273025 hm1
  · rw [hL7, hna]; exact w273025 hbe
  · rw [← hL261]; exact hE 1 3
  · rw [← hL252]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2
theorem w453913 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0: (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2: (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3: (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (hL12: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (hL4: S.finsuppStrictBound ((u ∘ σ) 0) < maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (hL5: S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u (((u ∘ σ) 0*prodMemF D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0*prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hL75: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have w573381: Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) := w537668 hu σ
  have hL125 := (hS K F D u hu S.finsuppStrictBound S.δ0 q0 hL75 S.subgroupEquivIdentity hL1).2.1
  have hL84: dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) = dEqAdd D S.finsuppStrictBound S.δ0 u := hL125 σ
  have hL13: ∀ τ: Perm (Fin 4), dEqAdd D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ τ) = dEqAdd D S.finsuppStrictBound S.δ0 u :=
    fun τ => hL125 (τ.trans σ)
  have hL258: Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound u = Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) :=
    (w483546 D S.finsuppStrictBound u σ).symm
  have hL20: ∏ i, u i = (u ∘ σ) 0*(u ∘ σ) 1*(u ∘ σ) 2*(u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0: u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have hL78: toFunInvFun i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [toFunInvFun]
  rw [hL78, hL258] at hi
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at hi
  simp only [w903824 D S.finsuppStrictBound (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have hL15: ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := w641346 (Arithmetic.LevelSeven.pp D S.finsuppStrictBound (u ∘ σ))
    (w625001 D S.finsuppStrictBound (u ∘ σ) w573381.ne) _ hL15 _ hi
  clear hi hL78 hL15
  generalize u ∘ σ = v at *
  have hL0 := w573381.ne
  have hL19: (2: F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).2 two_ne_zero
  have hL25: maxCoordinateValuation S.finsuppStrictBound v = S.finsuppStrictBound (v 2) := h2'.symm
  have hL16: S.finsuppStrictBound (v 3) = S.finsuppStrictBound (v 2) := hL5.trans h2'.symm
  have hnz: S.finsuppStrictBound (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (hL0 2)
  have hle: ∀ k, S.finsuppStrictBound (v k) ≤ S.finsuppStrictBound (v 2) := fun k => by
    rw [← hL25]; exact Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ k)
  have hx0: S.finsuppStrictBound (v 0) < S.finsuppStrictBound (v 2) := by rw [← hL25]; exact hL4
  have s1: (Equiv.swap (0: Fin 4) 2) 1 = 1 := by decide
  have s2: (Equiv.swap (0: Fin 4) 2) 2 = 0 := by decide
  have hL28: (Equiv.swap (0: Fin 4) 2) 3 = 3 := by decide
  have hhf: ∀ δ qq, prodMemF D δ qq (v ∘ Equiv.swap 0 2) =
      natDegreeIdentity D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [prodMemF, Function.comp_apply, s1, s2, hL28, neg_div]
  have hL95: v 1 / v 3 ≠ 0 := div_ne_zero (hL0 1) (hL0 3)
  have hL109: v 0 / v 3 ≠ 0 := div_ne_zero (hL0 0) (hL0 3)
  have hL35 := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 hL95) (neg_ne_zero.2 hL109)
  rw [hhf, hhf]
  generalize natDegreeIdentity D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at hL35 ⊢
  generalize natDegreeIdentity D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = w776185 at hL35 ⊢
  generalize subringIdentity D (v 1 / v 3)*gam D v / v 2 = c
  have hL26: size D S.finsuppStrictBound S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
    simp only [size, w531511]
  have hY: S.finsuppStrictBound (H0 - w776185) ≤ S.finsuppStrictBound 2*(max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))))^2 := by
    rw [Valuation.map_sub_swap, ← hL26]; exact hL35
  obtain ⟨Z, hL9⟩ : ∃ Z, Z = max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← hL9] at hY
  have hX: (∏ i, u i)^2*((v 0*H0 / v 2^2+c) - (v 0*w776185 / v 2^2+c))^7 / u 0 =
      (v 0 / v 2)^8*(v 1 / v 2)^2*(v 3 / v 2)^2*(H0 - w776185)^7 := by
    have := hL0 0; have := hL0 1; have := hL0 2; have := hL0 3
    rw [hL20, hu0, show (v 0*H0 / v 2^2+c) - (v 0*w776185 / v 2^2+c) =
      v 0*(H0 - w776185) / v 2^2 by ring]
    field_simp
  have hL189: S.finsuppStrictBound (v 3 / v 2) = 1 := by rw [map_div₀, hL16, div_self hnz]
  have hL46: isUnitIffEval S.finsuppStrictBound u ((v 0*H0 / v 2^2+c) - (v 0*w776185 / v 2^2+c)) ≤
      S.finsuppStrictBound 2^49*(S.finsuppStrictBound (v 0 / v 2)^8*S.finsuppStrictBound (v 1 / v 2)^2*Z^14)^7 := by
    unfold isUnitIffEval
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hL189, one_pow,
      mul_one]
    calc _ ≤ (S.finsuppStrictBound (v 0 / v 2)^8*S.finsuppStrictBound (v 1 / v 2)^2*(S.finsuppStrictBound 2*Z^2)^7)^7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine hL46.trans (mul_le_mul_right ?_ _)
  rw [hL9]
  have hL122: S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
    have e := w829653 D S.subgroupEquivIdentity (v 1 / v 3) (v 0 / v 3) hL95 hL109 hL19
    rw [show jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have hL50: ¬ Arithmetic.LevelSeven.CondSuccCondition D S.finsuppStrictBound v := by
      have h := hL12 0
      rwa [show toFunInvFun 0 v = v by funext x; simp [toFunInvFun]] at h
    have hnn: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound v < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound v := hc
    have hR := (hS K F D v w573381 S.finsuppStrictBound S.δ0 q0 hL75 S.subgroupEquivIdentity hL1).2.2 hnn
    have hjs: Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound (v 0 / v 2)*S.finsuppStrictBound (v 1 / v 2) *
        S.finsuppStrictBound (jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1))^7 := by
      rw [Arithmetic.LevelSeven.maxNonnegative, if_neg hL50, if_neg (ne_of_lt hL4),
        w595815 D S.finsuppStrictBound S.δ0 (existsFrameFlat v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (hL0 2) hL16]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2*v 3*v 0*v 1 = _; ring
      · rw [w182979, w018379, hL25]
    have hL14: S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.finsuppStrictBound (jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
      have e := w510498 D S.subgroupEquivIdentity (v 1 / v 3) (v 0 / v 3) hL95 hL109 hL19
      have e1: (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2: v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (hL0 3)]
      rw [e1, e2] at e
      refine hL122.trans (max_le ?_ (le_max_right _ _))
      rw [show jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1)+jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          jjImpl D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe: min (max (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 1))) (max (S.finsuppStrictBound (v 2)) (S.finsuppStrictBound (v 3))) ≤
        S.finsuppStrictBound (v 0+v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN: ¬ (S.finsuppStrictBound (v 0+v 1) < S.finsuppStrictBound (v 1) ∧ S.finsuppStrictBound (v 0+v 1) < S.finsuppStrictBound (v 3)) :=
        fun h => hL50 (by unfold Arithmetic.LevelSeven.CondSuccCondition; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e: v 0 = (v 0+v 1) - v 1 := by ring
        exact (congrArg S.finsuppStrictBound e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, hL16] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← hL84, hR]
    exact w621554 D S.finsuppStrictBound S.δ0 v v _ _ _ hL0 hx0.le (hle 1) hL16 hL25 rfl hL25
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs hL14 rfl
  ·
    obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ: Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2*Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0: (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1: (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2: (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3: (v ∘ τ) 3 = v 3 := by simp [w823203]
    have hnn: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (v ∘ τ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (v ∘ τ) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [w903824, w903824, w483546, t0, t1, t2, w823203]; exact hc
    have hR := (hS K F D (v ∘ τ) (w537668 w573381 τ) S.finsuppStrictBound S.δ0 q0 hL75 S.subgroupEquivIdentity hL1).2.2 hnn
    have hsum: S.finsuppStrictBound ((v ∘ τ) 0+(v ∘ τ) 1) = S.finsuppStrictBound (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.finsuppStrictBound hx0
    have hL50: ¬ Arithmetic.LevelSeven.CondSuccCondition D S.finsuppStrictBound (v ∘ τ) := by
      intro hN
      unfold Arithmetic.LevelSeven.CondSuccCondition at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna: maxCoordinateValuation S.finsuppStrictBound (v ∘ τ) = S.finsuppStrictBound (v 2) := by rw [w018379, hL25]
    have hjs: Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 (v ∘ τ) = S.finsuppStrictBound (v 0 / v 2)*S.finsuppStrictBound (v 1 / v 2) *
        S.finsuppStrictBound (jjImpl D S.δ0 (v 0 / v 3) (v 1 / v 3))^7 := by
      rw [Arithmetic.LevelSeven.maxNonnegative, if_neg hL50, if_pos (by rw [a0, hna]),
        w595815 D S.finsuppStrictBound S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (hL0 2) hL16, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have hL14: S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.finsuppStrictBound (jjImpl D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
      rwa [w761168 D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← hL13 τ, hR]
    refine w621554 D S.finsuppStrictBound S.δ0 v (v ∘ τ) _ _ _ hL0 hx0.le (hle 1) hL16 hna
      (w483546 D S.finsuppStrictBound v τ) hL25 ?_ ?_ ?_ hjs hL14 rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (hL16 ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ: Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0: (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1: (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2: (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3: (v ∘ τ) 3 = v 1 := by simp [w823203]
    have hnn: Arithmetic.LevelSeven.pairedWronskianRatio D S.finsuppStrictBound (v ∘ τ) < Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (v ∘ τ) := by
      unfold Arithmetic.LevelSeven.pairedWronskianRatio
      rw [w903824, w903824, w483546, t0, t1, t2, w823203]; exact hc
    have hR := (hS K F D (v ∘ τ) (w537668 w573381 τ) S.finsuppStrictBound S.δ0 q0 hL75 S.subgroupEquivIdentity hL1).2.2 hnn
    have hsum: S.finsuppStrictBound ((v ∘ τ) 0+(v ∘ τ) 1) = S.finsuppStrictBound (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.finsuppStrictBound
        (show S.finsuppStrictBound (v 0) < S.finsuppStrictBound (v 3) by rw [hL16]; exact hx0), hL16]
    have hL50: ¬ Arithmetic.LevelSeven.CondSuccCondition D S.finsuppStrictBound (v ∘ τ) := by
      intro hN
      unfold Arithmetic.LevelSeven.CondSuccCondition at hN
      have h := hN.2.1
      rw [hsum, a1, hL16] at h
      exact lt_irrefl _ h
    have hna: maxCoordinateValuation S.finsuppStrictBound (v ∘ τ) = S.finsuppStrictBound (v 2) := by rw [w018379, hL25]
    have hjs: Arithmetic.LevelSeven.maxNonnegative D S.finsuppStrictBound S.δ0 (v ∘ τ) = S.finsuppStrictBound (v 0 / v 2)*S.finsuppStrictBound (v 1 / v 2) *
        S.finsuppStrictBound (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3))^7 := by
      rw [Arithmetic.LevelSeven.maxNonnegative, if_neg hL50, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        w595815 D S.finsuppStrictBound S.δ0 (existsFrameFlat (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (hL0 2) hL16]
      · show _*_*S.finsuppStrictBound (jjImpl D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1))^7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2*(v ∘ τ) 3*(v ∘ τ) 0*(v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [w182979, w018379, hna]
    rw [← hL13 τ, hR]
    refine w621554 D S.finsuppStrictBound S.δ0 v (v ∘ τ) _ _ _ hL0 hx0.le (hle 1) hL16 hna
      (w483546 D S.finsuppStrictBound v τ) hL25 ?_ ?_ ?_ hjs (hL122) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (hL16 ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, hL16]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)
theorem w917635 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (τ: Perm (Fin 4)): maxCoordinateValuation w (u ∘ τ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this
theorem w038844 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) (i j: Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, w917635, Function.comp]
theorem w654134 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ τ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w038844]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [w038844] using this
theorem w830448 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D x⁻¹ = -subringIdentity D x := by
  by_cases hx: x = 0
  · simp [subringIdentity, hx]
  · simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
theorem w996106 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w830448,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]
end SymbolDirection
end Arithmetic.LevelSeven
end
end

/- P.M75425 · DirectionalValuations.SwapApplyDefSymbol -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
open Polynomial hiding map_ne_zero
open Classical
namespace SymbolDirection
theorem w571246 (a b c: Fin 4) (ha: a ≠ 0) (hb: b ≠ 0) (hc: c ≠ 0) (hab: a ≠ b)
    (hac: a ≠ c) (hbc: b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide
theorem w288267 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (τ: Perm (Fin 4)) (hτ: τ 0 = 0) :
    NonnegativeMaxNonnegativeCondition D w (u ∘ τ) → NonnegativeMaxNonnegativeCondition D w u := by
  rintro ⟨i, hi⟩
  set ρ: Perm (Fin 4) := (swap 1 i.succ).trans τ with w782590
  have hρ: toFunInvFun i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [toFunInvFun, ρ]
  have hL15: ρ 0 = 0 := by
    simp only [w782590, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have hL0: ∀ a b: Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1: ρ 1 ≠ 0 := hL15 ▸ hL0 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j: Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, w654134] at hi
  have e1: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, w038844, hL15]
  have e2: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have: toFunInvFun j u = u ∘ (swap 1 j.succ: Perm (Fin 4)) := rfl
    rw [this]
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, w038844, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have w694113: Arithmetic.LevelSeven.pairedWronskianRatio D w (toFunInvFun j u) = Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases w571246 (ρ 1) (ρ 2) (ρ 3) h1 (hL15 ▸ hL0 2 0 (by decide))
      (hL15 ▸ hL0 3 0 (by decide)) (hL0 1 2 (by decide)) (hL0 1 3 (by decide))
      (hL0 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, w996106 D w u (swap 1 (ρ 1) 3)]
  rw [w694113]
  exact hi
theorem w758949 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (two: (2: F) ≠ 0)
    (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have h2: w 2 ≠ 0 := by simpa using two
  have hL103: δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg: ∀ z: F, w (δ (-z)+δ z) ≤ w 2*w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, hL103, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x)+δ x with he1
  set e2 := δ (-y)+δ y with w441559
  have key: jjImpl D δ (-x) (-y) = jjImpl D δ x y+((e2 / y)*subringIdentity D x - (e1 / x)*subringIdentity D y) / 2 := by
    have a1: δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2: δ (-y) = e2 - δ y := by rw [w441559]; ring
    simp only [jjImpl, symbol, subringIdentity, map_neg, a1, a2]
    field_simp
    ring
  have b: ∀ (e z t: F), z ≠ 0 → w e ≤ w 2*w z → w (e / z*t) ≤ w 2*w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e*(w z)⁻¹*w t ≤ w 2*w z*(w z)⁻¹*w t := by gcongr
      _ = w 2*w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2*w (subringIdentity D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2*w (subringIdentity D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _
theorem w201500 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (π: Perm (Fin 4)): Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨π.symm i, π.symm j, by simpa using h⟩
theorem w199433 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w612021 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ g h = -jjImpl D δ h g := by
  unfold jjImpl symbol
  ring
theorem w347966 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  simp only [subringIdentity, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring
theorem w579853 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hq: ∀ g, w (q g) ≤ w g^2)
    (g h: F): w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2 := by
  have hr: ∀ z: F, w (q z / z^2) ≤ 1 := by
    intro z
    by_cases hz: z = 0
    · simp [hz]
    · have hz' : 0 < w z^2 := by
        have: w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj: w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg: w (subringIdentity D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh: w (subringIdentity D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1: w (jjImpl D δ g h^2) ≤ size D w δ g h^2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2: ∀ a b: F, w (subringIdentity D b) ≤ size D w δ g h →
      w (q a / a^2*subringIdentity D b^2) ≤ size D w δ g h^2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1*size D w δ g h^2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have w748634: w (subringIdentity D g*subringIdentity D h) ≤ size D w δ g h^2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold natDegreeIdentity
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) w748634)
theorem w064449 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0: (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2: (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3: (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (hL12: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (hL4: S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (hL5: S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0*prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have two: (2: F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero: (2: K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have hL93 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1
  have hL24: maxCoordinateValuation S.finsuppStrictBound (u ∘ σ) = maxCoordinateValuation S.finsuppStrictBound u := w917635 _ _ _
  have hL57: ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound (u ∘ σ) := fun h => hz (w288267 D S.finsuppStrictBound u σ hσ h)
  have hL13: Arithmetic.LevelSeven.dEqAdd D S.finsuppStrictBound S.δ0 u = (max (Arithmetic.LevelSeven.maxWronskianRatio D S.finsuppStrictBound (u ∘ σ))
      (Finset.univ.sup fun k => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ σ) ∘ swap 0 k)))^14 := by
    rw [← hL93.2.1 σ]
    simp only [Arithmetic.LevelSeven.dEqAdd, hL57, ↓reduceDIte]
  set τ: Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have hL247: maxCoordinateValuation S.finsuppStrictBound (u ∘ τ) = maxCoordinateValuation S.finsuppStrictBound u := w917635 _ _ _
  set v := u ∘ σ with w573381
  have c0: (u ∘ τ) 0 = v 2 := by simp [hτ, w573381, swap_apply_def]
  have c1: (u ∘ τ) 1 = v 0 := by simp [hτ, w573381, swap_apply_def]
  have c2: (u ∘ τ) 2 = v 1 := by simp [hτ, w573381, swap_apply_def]
  have hL29: (u ∘ τ) 3 = v 3 := by simp [hτ, w573381, swap_apply_def]
  set w := S.finsuppStrictBound with hw
  set N := maxCoordinateValuation w u with hN
  have hL3: ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have hL22: v 0 = u 0 := by simp [w573381, hσ]
  have hw0: w (v 0) = N := hL4.trans hL24
  have w503105: w (v 2) = N := h2'.trans hL24
  have hL56: w (v 3) = N := hL5.trans hL24
  have hL32: N ≠ 0 := by rw [← hw0]; simpa using hL3 0
  have hL44: 0 < N := zero_lt_iff.mpr hL32
  have hle: ∀ i, w (v i) ≤ N := fun i =>
    hL24 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hL20: ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have w188036: P = N*w (v 1)*N*N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, w503105, hL56]
  have ha0: v 1 / v 3 ≠ 0 := div_ne_zero (hL3 1) (hL3 3)
  have hL27: v 0 / v 3 ≠ 0 := div_ne_zero (hL3 0) (hL3 3)
  set s := max (max (w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (subringIdentity D (v 1 / v 3))) (max (w (subringIdentity D (v 0 / v 3))) (w (subringIdentity D (v 2 / v 3))))) with hs
  set M := max (Arithmetic.LevelSeven.maxWronskianRatio D w v) (Finset.univ.sup fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k))
    with hM
  have hL164: w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have hL186: w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have hL41: w (subringIdentity D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have constantCoeffEqAdd: w (subringIdentity D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc: w (subringIdentity D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hL265: w (v 1) / N ≤ 1 := (div_le_iff₀ hL44).2 (by simpa using hle 1)
  have hL137: ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta: P*w (subringIdentity D (v 1 / v 3))^7 / N^4 ≤ M := by
    have e: pp D w v 1 3 = P*w (subringIdentity D (v 1 / v 3))^7 / N^4 := by
      simp only [pp, map_mul, map_pow, hL24, hL56, w188036]
      field_simp
    exact e ▸ hL137 1 3
  have hL163: ∀ i: Fin 4, w (v i) = N → P*w (subringIdentity D (v i / v 3))^7 / N^4 ≤ M := by
    intro i hi
    have e: P*w (subringIdentity D (v i / v 3))^7 / N^4 = pp D w v i 3*(w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, hL24, hL56, hi, w188036]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3*1 := mul_le_mul' le_rfl hL265
      _ ≤ M := by rw [mul_one]; exact hL137 i 3
  have tb := hL163 0 hw0
  have hL216 := hL163 2 w503105
  have s1: (swap 0 2: Perm (Fin 4)) 1 = 1 := by decide
  have s2: (swap 0 2: Perm (Fin 4)) 2 = 0 := by decide
  have hL28: (swap 0 2: Perm (Fin 4)) 3 = 3 := by decide
  have hL200: P*w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3))^7 / N^4 ≤ M := by
    have e: matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 2) =
        P*w (jjImpl D S.δ0 (v 1 / v 3) (v 0 / v 3))^7 / N^4 := by
      simp only [matrixIdentityEqToP, map_mul, map_pow, w917635, hL24, Function.comp_apply, s1, s2, hL28,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have hL199: P*w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3))^7 / N^4 ≤ M := by
    have e: matrixIdentityEqToP D w S.δ0 v = P*w (jjImpl D S.δ0 (v 1 / v 3) (v 2 / v 3))^7 / N^4 := by
      simp only [matrixIdentityEqToP, map_mul, map_pow, hL24, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => matrixIdentityEqToP D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax: ∀ x y: Γ, P*x^7 / N^4 ≤ M → P*y^7 / N^4 ≤ M →
      P*(max x y)^7 / N^4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hL111: P*s^7 / N^4 ≤ M :=
    hmax _ _ (hmax _ _ hL200 hL199) (hmax _ _ ta (hmax _ _ tb hL216))
  have hL65: ∀ z: F, subringIdentity D (-z) = subringIdentity D z := fun z => by simp [subringIdentity, neg_div_neg_eq]
  have hL159: size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [hL65, hL65]
    exact max_le ((w758949 D w S.δ0 (by simpa using S.subgroupEquivIdentity) two _ _ ha0 hL27).trans
      (max_le hL164 (max_le hL41 constantCoeffEqAdd))) (max_le hL41 constantCoeffEqAdd)
  have hL250: ∀ δ q, prodMemF D δ q v = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [prodMemF, neg_div]
  have hL81: ∀ δ q, prodMemF D δ q (v ∘ swap 0 2) = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [prodMemF, Function.comp_apply, s1, s2, hL28, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr hL27)
  have hL195: w (prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) - prodMemF D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2*s^2 := by
    rw [hL81, hL81]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hL159 2))
  have hB0: w (prodMemF D S.δ0 q0 (v ∘ swap 0 2)) ≤ s^2 := by
    rw [hL81]
    exact (w579853 D w S.δ0 q0 hL1.bound _ _).trans (pow_le_pow_left₀ zero_le hL159 2)
  have t1: ((swap 0 1: Perm (Fin 4))) 1 = 0 := by decide
  have t2: ((swap 0 1: Perm (Fin 4))) 2 = 2 := by decide
  have w823203: ((swap 0 1: Perm (Fin 4))) 3 = 3 := by decide
  have hL213: prodMemF D S.δ0 q0 (u ∘ τ) = prodMemF D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [hL81]
    unfold prodMemF
    rw [c1, c2, hL29, neg_div, neg_div]
    exact w199433 D _ _ _ _
  have hL170: prodMemF D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = prodMemF D S.δ0 q0 v := by
    rw [hL250]
    unfold prodMemF
    simp only [Function.comp_apply, t1, t2, w823203]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, hL29, neg_div, neg_div]
    exact w199433 D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (w201500 D u hu τ) w S.δ0 q0 h2 S.subgroupEquivIdentity hL1
  have hL193: w ((u ∘ τ) 3) = maxCoordinateValuation w (u ∘ τ) := by rw [hL29, hL247, hL56]
  have hK' := (hK hL193).2
  rw [hL213, hL170, c0, c1, c2, hL29] at hK'
  have hL226: size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [w612021, Valuation.map_neg]
    exact max_le hL164 (max_le constantCoeffEqAdd hL41)
  have hL206: size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [w612021, Valuation.map_neg]
    exact max_le hL186 (max_le sc hL41)
  have hKs: max (max (w (v 0)*size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2)*size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3*subringIdentity D (v 1 / v 3))) ≤ N*s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl hL226
    · rw [w503105]; exact mul_le_mul' le_rfl hL206
    · rw [map_mul, hL56]; exact mul_le_mul' le_rfl hL41
  have hL223 := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG: gam D (u ∘ τ) - gam D v = 2*(subringIdentity D (v 1) - subringIdentity D (v 0)) := by
    unfold gam
    rw [c0, c1, c2, hL29, w347966 D _ _ (hL3 2) (hL3 0),
      w347966 D _ _ (hL3 1) (hL3 3), w347966 D _ _ (hL3 0) (hL3 1),
      w347966 D _ _ (hL3 2) (hL3 3)]
    ring
  have hL: w (subringIdentity D (v 1) - subringIdentity D (v 0)) ≤ s := by
    have e: subringIdentity D (v 1) - subringIdentity D (v 0) = subringIdentity D (v 1 / v 3) - subringIdentity D (v 0 / v 3) := by
      rw [w347966 D _ _ (hL3 1) (hL3 3), w347966 D _ _ (hL3 0) (hL3 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hL41 constantCoeffEqAdd)
  have final: ∀ Y: F, w Y ≤ w 2*s^2 / N → isUnitIffEval w u Y ≤ w 2^49*Arithmetic.LevelSeven.dEqAdd D w S.δ0 u := by
    intro Y hY
    rw [hL13]
    unfold isUnitIffEval
    rw [hL20, ← hL22]
    have w694113: w ((∏ i, v i)^2*Y^7 / v 0) = P^2*w Y^7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [w694113]
    have hL52: P^2*(w 2*s^2 / N)^7 / N = w 2^7*(P*s^7 / N^4)^2 := by
      field_simp
    calc (P^2*w Y^7 / N)^7 ≤ (P^2*(w 2*s^2 / N)^7 / N)^7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2^49*(P*s^7 / N^4)^14 := by rw [hL52, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2^49*M^14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hL111 14)
  refine final _ ?_
  have w759487: prodMemF D S.δ0 q0 v / v 0 - (v 0*prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) / v 2^2 +
      subringIdentity D (v 1 / v 3)*gam D v / v 2) =
      (v 0^2*prodMemF D S.δ0 q0 (v ∘ swap 0 2)+v 2^2*prodMemF D S.δ0 q0 v -
        v 2*v 0*subringIdentity D (v 1 / v 3)*gam D (u ∘ τ)) / (v 0*v 2^2) -
      (prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) - prodMemF D S.δ0 q0 (v ∘ swap 0 2))*v 0 / v 2^2 -
      2*v 0*prodMemF D S.δ0 q0 (v ∘ swap 0 2) / v 2^2 +
      subringIdentity D (v 1 / v 3)*(gam D (u ∘ τ) - gam D v) / v 2 := by
    have := hL3 0
    have := hL3 2
    field_simp
    ring
  rw [w759487]
  have w456038: w ((v 0^2*prodMemF D S.δ0 q0 (v ∘ swap 0 2)+v 2^2*prodMemF D S.δ0 q0 v -
      v 2*v 0*subringIdentity D (v 1 / v 3)*gam D (u ∘ τ)) / (v 0*v 2^2)) ≤ w 2*s^2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, w503105]
    calc _ ≤ w 2*(N*s)^2 / (N*N^2) := div_le_div_of_nonneg_right hL223 zero_le
      _ = _ := by field_simp
  have w475049: w ((prodMemF D (S.δ d) (q d) (v ∘ swap 0 2) - prodMemF D S.δ0 q0 (v ∘ swap 0 2))*v 0 / v 2^2)
      ≤ w 2*s^2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, w503105]
    calc _ ≤ w 2*s^2*N / N^2 := div_le_div_of_nonneg_right (mul_le_mul' hL195 le_rfl) zero_le
      _ = _ := by field_simp
  have w303567: w (2*v 0*prodMemF D S.δ0 q0 (v ∘ swap 0 2) / v 2^2) ≤ w 2*s^2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, w503105]
    calc _ ≤ w 2*N*s^2 / N^2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have w824431: w (subringIdentity D (v 1 / v 3)*(gam D (u ∘ τ) - gam D v) / v 2) ≤ w 2*s^2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, w503105]
    calc _ ≤ s*(w 2*s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' hL41 (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le w456038 w475049)) w303567)) w824431)
theorem w045252 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z*y := ⟨x / y, by field_simp⟩
  have hz: z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w636235 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w696236 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w090529 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ: F → F) (g h: F): jjImpl D δ h g = -jjImpl D δ g h := by
  unfold jjImpl symbol
  ring
theorem w528257 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ)
    (h2: w 2 ≠ 0) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ (-x) (-y)) ≤ max (w (jjImpl D δ x y)) (max (w (subringIdentity D x)) (w (subringIdentity D y))) := by
  have h0: δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex: ∀ g: F, g ≠ 0 → w ((δ (-g)+δ g) / (2*g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw: 0 < w 2*w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g)+δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have w759487: jjImpl D δ (-x) (-y) = jjImpl D δ x y - (δ (-x)+δ x) / (2*x)*subringIdentity D y +
      (δ (-y)+δ y) / (2*y)*subringIdentity D x := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [w759487]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))
theorem w225680 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (δ q: F → F) (hq: ∀ g, w (q g) ≤ w g^2)
    {g h: F} (hg: g ≠ 0) (hh: h ≠ 0): w (natDegreeIdentity D δ q g h) ≤ size D w δ g h^2 := by
  have hL119: ∀ x: F, x ≠ 0 → w (q x / x^2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1: w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2: w (subringIdentity D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3: w (subringIdentity D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold natDegreeIdentity
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (hL119 g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (hL119 h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3
theorem w457714 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (π: Perm (Fin 4)): maxCoordinateValuation w (u ∘ π) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this
theorem w560728 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (π: Perm (Fin 4))
    (i j: Fin 4): pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [w457714]
  rfl
theorem w971242 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (π: Perm (Fin 4)) :
    maxWronskianRatio D w (u ∘ π) = maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w560728]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [w560728] using this
theorem w103046 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (u: Fin 4 → F) (hu: ∀ i, u i ≠ 0)
    (i j: Fin 4): pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w045252 D (hu i) (hu j), w045252 D (hu j) (hu i),
    show u j*u i*(subringIdentity D (u j) - subringIdentity D (u i))^7 =
      -(u i*u j*(subringIdentity D (u i) - subringIdentity D (u j))^7) by ring, Valuation.map_neg]
theorem w208771 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (π: Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨π.symm i, π.symm j, by simpa using h⟩
theorem w703952 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (w: Valuation F Γ) (v: Fin 4 → F) (w573381: ∀ i, v i ≠ 0)
    (ρ: Perm (Fin 4)) (hρ: ρ 0 = 0) (X: Γ) (h: pairedWronskianRatio D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio at h
  rw [max_lt_iff, w560728, w560728, hρ] at h
  have key: ∀ x y z: Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi: ∀ a b: Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0: ∀ a: Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := w103046 D w v w573381
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ | ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ | ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ <;>
    rw [e1, e2, w694113] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)
theorem w042117 (hS: v652425) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D: Derivation K F F) (b: Fin 4 → F) (hb: SubMatrixRelEqCases D b)
    (w: Valuation F Γ) (δ q: F → F) (h2: w 2 < 1) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (hq: BoundMaxOfFnData w δ q)
    (hz: pairedWronskianRatio D w b < maxWronskianRatio D w b) (h0: w (b 0) = maxCoordinateValuation w b) (hL2: w (b 0+b 1) = maxCoordinateValuation w b)
    (h23: max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b) :
    maxWronskianRatio D w b^14 ≤ dEqAdd D w δ b ∧ matrixIdentityEqToP D w δ b^14 ≤ dEqAdd D w δ b := by
  have hL0: maxCoordinateValuation w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1: w (b 1) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have hL7: smallerPairValuationRatio w b = 1 := by
    unfold smallerPairValuationRatio; rw [h0, max_eq_left h1, h23, min_self, div_self hL0]
  have hL21: ¬ CondSuccCondition D w b := fun h => absurd h.2.1 (by rw [hL2]; exact not_lt.mpr h1)
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ b = matrixIdentityEqToP D w δ b := by
    unfold Arithmetic.LevelSeven.maxNonnegative; rw [if_neg hL21, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  rw [hjs, hL7, hL2, div_self hL0]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)
theorem w322879 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (hL22: v 0 ≠ 0) (T: Γ) (hT: w (v 0) = T) (i j: Fin 4) (e c: F) (R: Γ)
    (hL20: (∏ k, v k)^2 = (v i*v j)^2*v 0^4*c) (hc: w c ≤ 1)
    (hR: (w (v i*v j*e^7) / T^2)^14 ≤ R) :
    (w (∏ k, v k)^2*(w e^2 / T)^7 / T)^7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1: w (∏ k, v k)^2*(w e^2 / w (v 0))^7 / w (v 0) =
      (w (v i*v j*e^7) / w (v 0)^2)^2*w c := by
    have: (∏ k, v k)^2*(e^2 / v 0)^7 / v 0 = (v i*v j*e^7 / v 0^2)^2*c := by
      rw [hL20]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14: ℕ) = 2*7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7
theorem w024000 {F: Type} [Field F] (w: Valuation F Γ) (v: Fin 4 → F)
    (hL22: v 0 ≠ 0) (T: Γ) (hT: w (v 0) = T) (e: F) (R: Γ)
    (hR: (w ((∏ k, v k)*e^7) / T^4)^14 ≤ R) :
    (w (∏ k, v k)^2*(w e^2 / T)^7 / T)^7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1: w (∏ k, v k)^2*(w e^2 / w (v 0))^7 / w (v 0) =
      (w ((∏ k, v k)*e^7) / w (v 0)^4)^2 := by
    have: (∏ k, v k)^2*(e^2 / v 0)^7 / v 0 = ((∏ k, v k)*e^7 / v 0^4)^2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR
theorem w960138 (W T R a b: Γ) (hab: a ≤ b)
    (hb: (W^2*(b^2 / T)^7 / T)^7 ≤ R): (W^2*(a^2 / T)^7 / T)^7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7
theorem w771998 (W T R a b: Γ) (ha: (W^2*(a^2 / T)^7 / T)^7 ≤ R)
    (hb: (W^2*(b^2 / T)^7 / T)^7 ≤ R) :
    (W^2*(max a b^2 / T)^7 / T)^7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha
theorem w812597 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: (∀ i, ¬ CondSuccCondition D (S.w d) (toFunInvFun i (u ∘ σ)))) (h0: (S.w d) ((u ∘ σ) 0) < maxCoordinateValuation (S.w d) (u ∘ σ)) (h2: (S.w d) ((u ∘ σ) 2) = maxCoordinateValuation (S.w d) (u ∘ σ)) (h3: (S.w d) ((u ∘ σ) 3) = maxCoordinateValuation (S.w d) (u ∘ σ))
    (hL12: (∀ i, ¬ CondSuccCondition D S.finsuppStrictBound (toFunInvFun i (u ∘ σ)))) (hL4: S.finsuppStrictBound ((u ∘ σ) 0) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (h2' : S.finsuppStrictBound ((u ∘ σ) 2) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ)) (hL5: S.finsuppStrictBound ((u ∘ σ) 3) = maxCoordinateValuation S.finsuppStrictBound (u ∘ σ))
    (hz: NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) :
    isUnitIffEval S.finsuppStrictBound u ((prodMemF D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0*prodMemF D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2^2 +
      subringIdentity D ((u ∘ σ) 1 / (u ∘ σ) 3)*gam D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w503105: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL204: S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w573381: SubMatrixRelEqCases D (u ∘ σ) := w208771 D hu σ
  have hL192 := hS K F D u hu S.finsuppStrictBound S.δ0 q0 w503105 S.subgroupEquivIdentity hL1
  have hL84: dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ σ) = dEqAdd D S.finsuppStrictBound S.δ0 u := hL192.2.1 σ
  have hL157: maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) = maxWronskianRatio D S.finsuppStrictBound u := w971242 D S.finsuppStrictBound u σ
  have hL46: ∀ E, isUnitIffEval S.finsuppStrictBound u E =
      (S.finsuppStrictBound (∏ i, (u ∘ σ) i)^2*S.finsuppStrictBound E^7 / S.finsuppStrictBound ((u ∘ σ) 0))^7 := by
    intro E
    have hp: ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0: (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold isUnitIffEval
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have hL229: ∃ ρ: Perm (Fin 4), ρ 0 = 0 ∧ pairedWronskianRatio D S.finsuppStrictBound ((u ∘ σ) ∘ ρ) < maxWronskianRatio D S.finsuppStrictBound (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm*Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e: (u ∘ σ) ∘ ⇑(σ.symm*Equiv.swap 1 i.succ) = toFunInvFun i u := by
        funext j; simp [toFunInvFun]
      rw [e, hL157]; exact hi
  rw [hL46, ← hL84]
  clear hL46 hL84 hL157 hz
  set v := u ∘ σ with w624778
  clear_value v
  have hL3 := w573381.ne
  have hL268 := hS K F D v w573381 S.finsuppStrictBound S.δ0 q0 w503105 S.subgroupEquivIdentity hL1
  have hL71: Equiv.swap (0: Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hL82: Equiv.swap (0: Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hL70: Equiv.swap (0: Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hL94: Equiv.swap (0: Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [prodMemF, gam, Function.comp_apply, hL71, hL82, hL70]
  set T := maxCoordinateValuation S.finsuppStrictBound v with hT
  have hL68: T ≠ 0 := by rw [← hL4]; exact (Valuation.ne_zero_iff _).mpr (hL3 0)
  have hL112: 0 < T := lt_of_le_of_ne zero_le (Ne.symm hL68)
  have hv1: S.finsuppStrictBound (v 1) ≤ T := Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ 1)
  have hsum: v 0+v 1+v 2+v 3 = 0 := by have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set π: Perm (Fin 4) := Equiv.swap 0 1*Equiv.swap 0 2 with hπ
  have p0: π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1: π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2: π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have hL53: π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha: SubMatrixRelEqCases D (v ∘ π) := w208771 D w573381 π
  have hL242: S.finsuppStrictBound ((v ∘ π) 3) = maxCoordinateValuation S.finsuppStrictBound (v ∘ π) := by
    rw [w457714, Function.comp_apply, hL53]; exact hL5
  have hL231: Equiv.swap (0: Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hL249: Equiv.swap (0: Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hL225: Equiv.swap (0: Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hL273: Equiv.swap (0: Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.finsuppStrictBound S.δ0 q0 w503105 S.subgroupEquivIdentity hL1 hL242
  simp only [prodMemF, gam, Function.comp_apply, p0, p1, p2, hL53, hL231, hL249, hL225, hL273] at hK0 hK1
  rw [w696236 D S.δ0 q0 (-v 0 / v 3),
    w696236 D S.δ0 q0 (-v 2 / v 3)] at hK1
  have hL63: -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hL3 1)) (hL3 3)
  have hL141: -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hL3 0)) (hL3 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d (-v 1 / v 3) (-v 0 / v 3) hL63 hL141
  have hBs := w225680 D S.finsuppStrictBound S.δ0 q0 hL1.bound hL63 hL141
  have w759487: natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0*natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2^2 +
        subringIdentity D (v 1 / v 3)*(subringIdentity D (v 0 / v 1)+subringIdentity D (v 2 / v 3)) / v 2) =
      (v 0^2*natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2^2*natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2*v 0*subringIdentity D (v 1 / v 3)*(subringIdentity D (v 2 / v 0)+subringIdentity D (v 1 / v 3))) /
        (v 0*v 2^2) -
      v 0*(natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2^2 -
      2*(v 0*natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2^2) +
      2*(subringIdentity D (v 1 / v 3)*subringIdentity D (v 1 / v 0) / v 2) := by
    have hL22 := hL3 0
    have hL284 := hL3 1
    have hL279 := hL3 2
    have hL149 := hL3 3
    rw [w045252 D (hL3 1) (hL3 3), w045252 D (hL3 0) (hL3 1),
      w045252 D (hL3 2) (hL3 3), w045252 D (hL3 2) (hL3 0),
      w045252 D (hL3 1) (hL3 0)]
    field_simp
    ring
  rw [w759487, hL4]
  set s1 := size D S.finsuppStrictBound S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.finsuppStrictBound S.δ0 (v 2 / v 3) (v 1 / v 3) with hL135
  set hL89 := size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) (-v 0 / v 3) with w625366
  set Y := max (max s1 s2) (max hL89 (S.finsuppStrictBound (subringIdentity D (v 1 / v 0)))) with hY
  have hL217: S.finsuppStrictBound (subringIdentity D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have hL148: S.finsuppStrictBound (subringIdentity D (v 1 / v 3)) ≤ Y := hL217.trans (le_max_of_le_left (le_max_left _ _))
  have hL131: hL89 ≤ Y := le_max_of_le_right (le_max_left _ _)
  have hL272: S.finsuppStrictBound (subringIdentity D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG: S.finsuppStrictBound ((v 0^2*natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2^2*natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2*v 0*subringIdentity D (v 1 / v 3)*(subringIdentity D (v 2 / v 0)+subringIdentity D (v 1 / v 3))) /
        (v 0*v 2^2) -
      v 0*(natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2^2 -
      2*(v 0*natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2^2) +
      2*(subringIdentity D (v 1 / v 3)*subringIdentity D (v 1 / v 0) / v 2)) ≤ S.finsuppStrictBound 2*(Y^2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM: max (max (S.finsuppStrictBound (v 0)*s1) (S.finsuppStrictBound (v 2)*s2))
          (S.finsuppStrictBound (v 3*subringIdentity D (v 1 / v 3))) ≤ T*Y := by
        rw [map_mul, hL4, h2', hL5]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right hL148 T
      rw [map_div₀, map_mul, map_pow, hL4, h2']
      calc _ ≤ S.finsuppStrictBound 2*(T*Y)^2 / (T*T^2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.finsuppStrictBound 2*(Y^2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, hL4, h2']
      calc _ ≤ T*(S.finsuppStrictBound 2*Y^2) / T^2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hL131 2) _)) T) zero_le
        _ = S.finsuppStrictBound 2*(Y^2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, hL4, h2']
      calc _ ≤ S.finsuppStrictBound 2*(T*Y^2 / T^2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le hL131 2)) T) zero_le) _
        _ = S.finsuppStrictBound 2*(Y^2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.finsuppStrictBound 2*(Y*Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' hL148 hL272) zero_le) _
        _ = S.finsuppStrictBound 2*(Y^2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have hL255: (S.finsuppStrictBound (∏ i, v i)^2*(S.finsuppStrictBound 2*(Y^2 / T))^7 / T)^7 =
      S.finsuppStrictBound 2^49*(S.finsuppStrictBound (∏ i, v i)^2*(Y^2 / T)^7 / T)^7 := by field_simp; try ring
  rw [hL255]
  refine mul_le_mul_right ?_ _
  set hL11 := jjImpl D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set w153466 := jjImpl D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := w103046 D S.finsuppStrictBound v hL3
  obtain ⟨ρ, hρ, w970267⟩ := hL229
  have hL187 := w703952 D S.finsuppStrictBound v hL3 ρ hρ _ w970267
  have hL88: ∀ π' : Perm (Fin 4), dEqAdd D S.finsuppStrictBound S.δ0 (v ∘ π') = dEqAdd D S.finsuppStrictBound S.δ0 v := hL268.2.1
  have hL128: ∀ x: F, (-x)^7 = -x^7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have hL13: maxWronskianRatio D S.finsuppStrictBound v^14 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v ∧
      ((S.finsuppStrictBound ((∏ i, v i)*hL11^7) / T^4)^14 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v ∨
        (S.finsuppStrictBound ((∏ i, v i)*w153466^7) / T^4)^14 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v) := by
    rcases hL187 with hL9 | hL9 | hL9
    ·
      have hs: S.finsuppStrictBound (v 0+v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq hL4) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have hL115: S.finsuppStrictBound (v 1) = T := by
          by_contra hL0
          have hL97: S.finsuppStrictBound (v 1) < S.finsuppStrictBound (v 0) := by rw [hL4]; exact lt_of_le_of_ne hv1 hL0
          rw [Valuation.map_add_eq_of_lt_left S.finsuppStrictBound hL97, hL4] at hlt
          exact lt_irrefl _ hlt
        apply hL12 0
        have w368920: toFunInvFun 0 v = v := by funext j; simp [toFunInvFun]
        rw [w368920]
        refine ⟨?_, by rw [hL115]; exact hlt, by rw [hL5]; exact hlt⟩
        unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact max_lt hL9.1 hL9.2
      obtain ⟨hep, hjk⟩ := w042117 hS D v w573381 S.finsuppStrictBound S.δ0 q0 w503105 S.subgroupEquivIdentity hL1
        (by unfold Arithmetic.LevelSeven.pairedWronskianRatio; exact max_lt hL9.1 hL9.2) hL4 hs
        (by rw [h2', hL5, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound ((∏ i, v i)*w153466^7) / T^4 := by
        unfold matrixIdentityEqToP
        rw [w090529, hL128, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0: Equiv.swap (1: Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1: Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1: Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hL28: Equiv.swap (1: Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs: S.finsuppStrictBound (v 0+v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq hL4)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply hL12 1
        have w368920: toFunInvFun 1 v = v ∘ ⇑(Equiv.swap (1: Fin 4) 2) := rfl
        rw [w368920]
        refine ⟨?_, ?_, ?_⟩
        · unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [w560728, w560728, w971242, s0, s1', s2', hL28]
          exact max_lt hL9.1 hL9.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', hL28]; rw [hL5]; exact hlt
      obtain ⟨hep, hjk⟩ := w042117 hS D (v ∘ π) ha S.finsuppStrictBound S.δ0 q0 w503105 S.subgroupEquivIdentity hL1
        (by
          unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [w560728, w560728, w971242, p0, p1, p2, hL53,
            hpp 2 0]
          exact max_lt hL9.1 hL9.2)
        (by rw [w457714, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [w457714, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, hL53]; rw [w457714, hL5]
            exact max_eq_right hv1)
      rw [w971242, hL88] at hep
      rw [hL88] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (v ∘ π) = S.finsuppStrictBound ((∏ i, v i)*hL11^7) / T^4 := by
        unfold matrixIdentityEqToP
        simp only [Function.comp_apply, p1, p2, hL53]
        rw [w457714, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0: Equiv.swap (1: Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1: Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1: Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hL28: Equiv.swap (1: Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hL158: v 1+v 2 = -(v 0+v 3) := by linear_combination hsum
      have hs: S.finsuppStrictBound (v 0+v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq hL4)
          (le_of_eq hL5))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have hL115: S.finsuppStrictBound (v 1) = T := by
          by_contra hL0
          have hL97: S.finsuppStrictBound (v 1) < S.finsuppStrictBound (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 hL0
          have := Valuation.map_add_eq_of_lt_right S.finsuppStrictBound hL97
          rw [hL158, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply hL12 2
        have w368920: toFunInvFun 2 v = v ∘ ⇑(Equiv.swap (1: Fin 4) 3) := rfl
        rw [w368920]
        refine ⟨?_, ?_, ?_⟩
        · unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [w560728, w560728, w971242, s0, s1', s2', hL28,
            hpp 2 1]
          exact max_lt hL9.1 hL9.2
        · simp only [Function.comp_apply, s0, s1']; rw [hL5]; exact hlt
        · simp only [Function.comp_apply, s0, s1', hL28]; rw [hL115]; exact hlt
      have hs' : S.finsuppStrictBound (v 2+v 1) = T := by
        rw [add_comm, hL158, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := w042117 hS D (v ∘ Equiv.swap 0 2)
        (w208771 D w573381 _) S.finsuppStrictBound S.δ0 q0 w503105 S.subgroupEquivIdentity hL1
        (by
          unfold Arithmetic.LevelSeven.pairedWronskianRatio
          rw [w560728, w560728, w971242, hL94, hL71, hL82, hL70,
            hpp 2 1]
          exact max_lt hL9.2 hL9.1)
        (by rw [w457714, Function.comp_apply, hL94]; exact h2')
        (by simp only [Function.comp_apply, hL94, hL71]; rw [w457714]; exact hs')
        (by simp only [Function.comp_apply, hL82, hL70]; rw [w457714, hL4, hL5, max_self])
      rw [w971242, hL88] at hep
      rw [hL88] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e: matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (v ∘ Equiv.swap 0 2) = S.finsuppStrictBound ((∏ i, v i)*hL11^7) / T^4 := by
        unfold matrixIdentityEqToP
        simp only [Function.comp_apply, hL71, hL82, hL70]
        rw [w457714, Equiv.prod_comp, w090529, hL128, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := hL13
  have hL22 := hL3 0
  have hL85: ∀ (i j: Fin 4) (c: F), (∏ k, v k)^2 = (v i*v j)^2*v 0^4*c →
      S.finsuppStrictBound c ≤ 1 → (S.finsuppStrictBound (∏ i, v i)^2*(S.finsuppStrictBound (subringIdentity D (v i / v j))^2 / T)^7 / T)^7 ≤
        dEqAdd D S.finsuppStrictBound S.δ0 v := fun i j c hp hc =>
    w322879 S.finsuppStrictBound v hL22 T hL4 i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq: ∀ x: F, S.finsuppStrictBound x ≤ 1 → S.finsuppStrictBound (x^2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hL49 := hL85 1 3 ((v 2 / v 0)^2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', hL4, div_self hL68]))
  have hL108 := hL85 0 3 ((v 1*v 2 / v 0^2)^2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', hL4, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 hL68)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have w438494 := hL85 2 3 ((v 1 / v 0)^2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, hL4, div_le_one₀ hL112]; exact hv1))
  have hL240 := hL85 1 0 ((v 2*v 3 / v 0^2)^2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', hL5, hL4, ← sq,
      div_self (pow_ne_zero 2 hL68)]))
  have w656176 := w960138 (S.finsuppStrictBound (∏ i, v i)) T (dEqAdd D S.finsuppStrictBound S.δ0 v)
  have w507285 := w771998 (S.finsuppStrictBound (∏ i, v i)) T (dEqAdd D S.finsuppStrictBound S.δ0 v)
  have hL150: S.finsuppStrictBound (v 0*hL11+v 2*w153466) ≤ S.finsuppStrictBound (v 3*subringIdentity D (v 1 / v 3)) := hK0
  have hL224: S.finsuppStrictBound hL11 ≤ max (S.finsuppStrictBound w153466) (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) := by
    have h: S.finsuppStrictBound (v 0*hL11) ≤ max (S.finsuppStrictBound (v 3*subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (v 2*w153466)) := by
      rw [show v 0*hL11 = (v 0*hL11+v 2*w153466) - v 2*w153466 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max hL150 le_rfl)
    rw [map_mul, map_mul, map_mul, hL4, h2', hL5] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ hL112).mp h'
  have hL190: S.finsuppStrictBound w153466 ≤ max (S.finsuppStrictBound hL11) (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) := by
    have h: S.finsuppStrictBound (v 2*w153466) ≤ max (S.finsuppStrictBound (v 3*subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (v 0*hL11)) := by
      rw [show v 2*w153466 = (v 0*hL11+v 2*w153466) - v 0*hL11 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max hL150 le_rfl)
    rw [map_mul, map_mul, map_mul, hL4, h2', hL5] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ hL112).mp h'
  have hL102: (S.finsuppStrictBound (∏ i, v i)^2*(S.finsuppStrictBound hL11^2 / T)^7 / T)^7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v ∧
      (S.finsuppStrictBound (∏ i, v i)^2*(S.finsuppStrictBound w153466^2 / T)^7 / T)^7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v := by
    rcases hjk with h | h
    · have g1 := w024000 S.finsuppStrictBound v hL22 T hL4 hL11 _ h
      exact ⟨g1, w656176 _ _ hL190 (w507285 _ _ g1 hL49)⟩
    · have g2 := w024000 S.finsuppStrictBound v hL22 T hL4 w153466 _ h
      exact ⟨w656176 _ _ hL224 (w507285 _ _ g2 hL49), g2⟩
  have hL270: (S.finsuppStrictBound (∏ i, v i)^2*(s1^2 / T)^7 / T)^7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v :=
    w507285 _ _ hL102.1 (w507285 _ _ hL108 hL49)
  have hL228: (S.finsuppStrictBound (∏ i, v i)^2*(s2^2 / T)^7 / T)^7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v :=
    w507285 _ _ hL102.2 (w507285 _ _ w438494 hL49)
  have hL244: (S.finsuppStrictBound (∏ i, v i)^2*(hL89^2 / T)^7 / T)^7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 v := by
    have w694113: hL89 = max (S.finsuppStrictBound (jjImpl D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.finsuppStrictBound (subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (subringIdentity D (v 0 / v 3)))) := by
      rw [w625366]; unfold size
      rw [neg_div, neg_div, w636235, w636235]
    have hj := w528257 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity hL204 (div_ne_zero (hL3 1) (hL3 3))
      (div_ne_zero (hL3 0) (hL3 3))
    rw [w090529 D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [w694113]
    exact w507285 _ _ (w656176 _ _ hj (w507285 _ _ hL102.1 (w507285 _ _ hL49 hL108))) (w507285 _ _ hL49 hL108)
  exact w507285 _ _ (w507285 _ _ hL270 hL228) (w507285 _ _ hL244 hL240)
theorem w479907 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (σ: Perm (Fin 4)) (hu: SubMatrixRelEqCases D u): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
theorem w068320 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hδ: IsHomogeneousSubalgebraCondition 2 w δ) (g h: F) (hg: g ≠ 0) (hh: h ≠ 0)
    (h2: (2: F) ≠ 0): w (jjImpl D δ (-g) h) ≤ max (w (jjImpl D δ g h)) (w (subringIdentity D h)) := by
  have h0: δ 0 = 0 := by simpa using hδ.add 0 0
  have he: w (δ (-g)+δ g) ≤ w 2*w g := by
    have e: δ (-g)+δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key: jjImpl D δ (-g) h = jjImpl D δ g h+(-(δ (-g)+δ g) / (2*g))*subringIdentity D h := by
    simp only [jjImpl, symbol, subringIdentity, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have hL0: w 2*w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr hL0)]
  exact he
theorem w333482 {a b c: Γ} (hc: c ≠ 0) (h: a ≤ b): a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)
theorem w645021 (P x t t' : Γ) (hx: x ≠ 0) (h: t ≤ t') :
    (P^2*t^14 / x^8)^7 ≤ (P^2*t' ^ 14 / x^8)^7 :=
  pow_le_pow_left' (w333482 (pow_ne_zero 8 hx) (by gcongr)) 7
theorem w412601 (P a x N: Γ) (hx: x ≠ 0) (hL278: x ≤ N) :
    P^2*(a*x)^14 / x^8 ≤ (P*a^7*N^3)^2 := by
  have e: P^2*(a*x)^14 / x^8 = (P*a^7*x^3)^2 := by field_simp
  rw [e]; gcongr
theorem w075168 (x y s o N: Γ) (hx: x ≠ 0) (hy: y ≠ 0) (hsx: s ≤ x) (hsy: s ≤ y)
    (hN: (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x*x*y*y)^2*(s / y*o)^14 / x^8 ≤
      (s / N)^7*(x*y*o^7 / N^2)^2 / (min x y / N)^5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e: (N*N*y*y)^2*(s / y*o)^14 / N^8 =
        (s / N)^7*(N*y*o^7 / N^2)^2 / (y / N)^5*(s / y)^7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e: (x*x*N*N)^2*(s / N*o)^14 / x^8 =
        (s / N)^7*(x*N*o^7 / N^2)^2 / (x / N)^5*((s / x)*(s / N)^6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
theorem w245627 (x y t: Γ) (hx: x ≠ 0) :
    (x*x*y*y)^2*t^14 / x^8 = (y*y*t^7 / x^2)^2 := by
  field_simp
theorem w933856 (x y t: Γ) (hx: x ≠ 0) (hy: y ≠ 0) (hxy: x ≤ y) :
    (x*x*y*y)^2*(x / y*t)^14 / x^8 ≤ (x*x*t^7 / y^2)^2 := by
  have e: (x*x*y*y)^2*(x / y*t)^14 / x^8 =
      (x*x*t^7 / y^2)^2*(x / y)^6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy
theorem w036949 (hA: w851393) (hS: v652425) (hN: w558669) {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D: Derivation K F F) (u: Fin 4 → F) (hu: SubMatrixRelEqCases D u) (S: DualNumberInProof 2 K F D) (q0: F → F)
    (q: S.Dir → F → F) (hB: ∃ t, FieldCharZeroCharZeroQuotData S t) (hL1: BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0) (hq: ∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d))
    (d: S.Dir) (σ: Perm (Fin 4)) (hσ: σ 0 = 0)
    (h1: CondSuccCondition D (S.w d) (u ∘ σ)) (hL12: CondSuccCondition D S.finsuppStrictBound (u ∘ σ)) :
    isUnitIffEval S.finsuppStrictBound u ((gam_3 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (gam_3 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.finsuppStrictBound 2^49*dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hL19: (2: F) ≠ 0 := two_ne_zero
  have w573381: SubMatrixRelEqCases D (u ∘ σ) := w479907 D u σ hu
  have h2: S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hL13: dEqAdd D S.finsuppStrictBound S.δ0 u = maxNonnegative_2 D S.finsuppStrictBound S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1).2.1 σ]
    exact (hS K F D (u ∘ σ) w573381 S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity hL1).2.2 hL12.1
  have hL35 := hA.2.2.2 K F D u hu S q0 q hB hL1 hq d
  have hL20: ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0: u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.subgroupEquivIdentity
  rw [hL13]
  unfold isUnitIffEval
  rw [hL20, hu0]
  clear hL20 hu0 hL13 h1
  generalize u ∘ σ = v at w573381 hL12 ⊢
  obtain ⟨hnn, hs1, hL64⟩ := hL12
  have hL0: ∀ i, v i ≠ 0 := w573381.ne
  have hL22 := hL0 0
  have hv1 := hL0 1
  have hL149 := hL0 3
  have hw: ∀ i, S.finsuppStrictBound (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hL0 i)
  have hL2: v 0+v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hsum: v 2 = -(v 0+v 1) - v 3 := by
    have := w573381.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx: S.finsuppStrictBound (v 1) = S.finsuppStrictBound (v 0) := by
    have e: v 0 = (v 0+v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy: S.finsuppStrictBound (v 3) = S.finsuppStrictBound (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have hL27: (v 0+v 1) / v 3 ≠ 0 := div_ne_zero hL2 (hL0 3)
  have hU: -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hL0 1)) (hL0 3)
  have hwb: S.finsuppStrictBound ((v 0+v 1) / v 3) = S.finsuppStrictBound (v 0+v 1) / S.finsuppStrictBound (v 2) := by rw [map_div₀, hy]
  have hb1: S.finsuppStrictBound ((v 0+v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact hL64
  have h1b: S.finsuppStrictBound (1+(v 0+v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX: gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0 =
      ((v 0+v 1) / v 3)^2*(natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0+v 1) / v 3) -
        natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0+v 1) / v 3)) /
        ((1+(v 0+v 1) / v 3)^2*v 0) := by
    simp only [gam_3]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := hL35 _ _ hU hL27
  rw [Valuation.map_sub_swap] at hΔ
  have hL286: S.finsuppStrictBound (gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0) ≤
      S.finsuppStrictBound 2*(S.finsuppStrictBound ((v 0+v 1) / v 3) *
        size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0+v 1) / v 3))^2 / S.finsuppStrictBound (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply w333482 (hw 0)
    calc S.finsuppStrictBound ((v 0+v 1) / v 3)^2*S.finsuppStrictBound (natDegreeIdentity D S.δ0 q0 (-v 1 / v 3) ((v 0+v 1) / v 3) -
          natDegreeIdentity D (S.δ d) (q d) (-v 1 / v 3) ((v 0+v 1) / v 3))
        ≤ S.finsuppStrictBound ((v 0+v 1) / v 3)^2 *
          (S.finsuppStrictBound 2*size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0+v 1) / v 3)^2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom: subringIdentity D (-(v 1 / v 3)) = subringIdentity D (v 1 / v 3) := by
    simp only [subringIdentity, map_neg, neg_div_neg_eq]
  have hL210: S.finsuppStrictBound ((v 0+v 1) / v 3)*S.finsuppStrictBound (subringIdentity D ((v 0+v 1) / v 3)) =
      S.finsuppStrictBound (D ((v 0+v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [subringIdentity]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hL27, mul_one]
  have hjn := w068320 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity (v 1 / v 3) ((v 0+v 1) / v 3)
    (div_ne_zero (hL0 1) (hL0 3)) hL27 hL19
  have hL207: S.finsuppStrictBound ((v 0+v 1) / v 3)*size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0+v 1) / v 3) ≤
      max (S.finsuppStrictBound ((v 0+v 1) / v 3*jjImpl D S.δ0 (v 1 / v 3) ((v 0+v 1) / v 3)))
        (max (S.finsuppStrictBound ((v 0+v 1) / v 3*subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (D ((v 0+v 1) / v 3)))) := by
    have hm: Monotone (fun t: Γ => S.finsuppStrictBound ((v 0+v 1) / v 3)*t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← hL210]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have hL86: ∀ i, S.finsuppStrictBound (v i) ≤ maxCoordinateValuation S.finsuppStrictBound v := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (v i)) (Finset.mem_univ i)
  have hL32: maxCoordinateValuation S.finsuppStrictBound v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (hL86 0))
  have hL132: (maxCoordinateValuation S.finsuppStrictBound v = S.finsuppStrictBound (v 0) ∧ S.finsuppStrictBound (v 2) ≤ S.finsuppStrictBound (v 0)) ∨
      (maxCoordinateValuation S.finsuppStrictBound v = S.finsuppStrictBound (v 2) ∧ S.finsuppStrictBound (v 0) ≤ S.finsuppStrictBound (v 2)) := by
    have hL120: maxCoordinateValuation S.finsuppStrictBound v ≤ max (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) := by
      unfold maxCoordinateValuation; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (hL120.trans (max_eq_right h).le) (hL86 2), h⟩
    · exact Or.inl ⟨le_antisymm (hL120.trans (max_eq_left h).le) (hL86 0), h⟩
  have hL7: smallerPairValuationRatio S.finsuppStrictBound v = min (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) / maxCoordinateValuation S.finsuppStrictBound v := by
    unfold smallerPairValuationRatio; rw [hx, hy, max_self, max_self]
  have hL113: smallerPairValuationRatio S.finsuppStrictBound v ≠ 0 := by
    rw [hL7]; refine div_ne_zero ?_ hL32
    rcases min_choice (S.finsuppStrictBound (v 0)) (S.finsuppStrictBound (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs: maxNonnegative D S.finsuppStrictBound S.δ0 v = S.finsuppStrictBound ((∏ i, v i)*nonnegativeMaxNonnegative D S.δ0 v^7)*maxCoordinateValuation S.finsuppStrictBound v^3 := by
    unfold maxNonnegative; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, hL64⟩ h)]
  have hpp: ∀ i j, pp D S.finsuppStrictBound v i j ≤ maxWronskianRatio D S.finsuppStrictBound v := fun i j => by
    unfold maxWronskianRatio; exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => pp D S.finsuppStrictBound v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hL174: (maxWronskianRatio D S.finsuppStrictBound v*pairedWronskianRatio D S.finsuppStrictBound v)^7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    unfold maxNonnegative_2; exact le_max_of_le_left (le_max_left _ _)
  have hZ2: ((S.finsuppStrictBound (v 0+v 1) / maxCoordinateValuation S.finsuppStrictBound v)^7*maxWronskianRatio D S.finsuppStrictBound v^2 / smallerPairValuationRatio S.finsuppStrictBound v^5)^7 ≤
      maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    unfold maxNonnegative_2; exact le_max_of_le_left (le_max_right _ _)
  have hL167: maxNonnegative D S.finsuppStrictBound S.δ0 v^14 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    unfold maxNonnegative_2; exact le_max_of_le_right (le_max_right _ _)
  have hsq: ∀ a, a ≤ pairedWronskianRatio D S.finsuppStrictBound v → (a^2)^7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) hL174
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP: S.finsuppStrictBound (∏ i, v i) = S.finsuppStrictBound (v 0)*S.finsuppStrictBound (v 0)*S.finsuppStrictBound (v 2)*S.finsuppStrictBound (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have hL185: (S.finsuppStrictBound (∏ i, v i)^2*S.finsuppStrictBound ((v 0+v 1) / v 3 *
      jjImpl D S.δ0 (v 1 / v 3) ((v 0+v 1) / v 3))^14 / S.finsuppStrictBound (v 0)^8)^7 ≤
      maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    have e1: (v 0+v 1) / v 3*jjImpl D S.δ0 (v 1 / v 3) ((v 0+v 1) / v 3) =
        nonnegativeMaxNonnegative D S.δ0 v*v 1 := by
      have h1 := hL0 1
      have h3 := hL0 3
      unfold nonnegativeMaxNonnegative; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (w412601 _ _ _ _ (hw 0) (hL86 0)) 7) (le_trans ?_ hL167)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have hL136: (S.finsuppStrictBound (∏ i, v i)^2*S.finsuppStrictBound ((v 0+v 1) / v 3*subringIdentity D (v 1 / v 3))^14 /
      S.finsuppStrictBound (v 0)^8)^7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (w075168 _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact hL64.le) hL132) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [hL7]
    apply w333482 (by rw [← hL7]; exact pow_ne_zero 5 hL113)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have hL257: (S.finsuppStrictBound (∏ i, v i)^2*S.finsuppStrictBound (D ((v 0+v 1) / v 3))^14 /
      S.finsuppStrictBound (v 0)^8)^7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
    rcases hL132 with ⟨hL203, hyx⟩ | ⟨hL208, hxy⟩
    · have e2: v 2 / v 3 = -1 - (v 0+v 1) / v 3 := by
        rw [hsum, sub_div, div_self hL149]; ring
      have w694113: D (v 2 / v 3) = -D ((v 0+v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho: S.finsuppStrictBound (subringIdentity D (v 2 / v 3)) = S.finsuppStrictBound (D ((v 0+v 1) / v 3)) := by
        unfold subringIdentity
        rw [map_div₀ S.finsuppStrictBound, w694113, Valuation.map_neg, map_div₀ S.finsuppStrictBound (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23: pp D S.finsuppStrictBound v 2 3 ≤ pairedWronskianRatio D S.finsuppStrictBound v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, hL203] at h23
      rw [hP, w245627 _ _ _ (hw 0)]
      exact hsq _ h23
    · have hL52: D ((v 0+v 1) / v 3) =
          v 1 / v 3*D (v 0 / v 1)+(v 0+v 1) / v 3*subringIdentity D (v 1 / v 3) := by
        have e: (v 0+v 1) / v 3 = v 1 / v 3*(1+v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold subringIdentity; field_simp
      have hle := Valuation.map_add S.finsuppStrictBound (v 1 / v 3*D (v 0 / v 1))
        ((v 0+v 1) / v 3*subringIdentity D (v 1 / v 3))
      rw [← hL52] at hle
      refine le_trans (w645021 _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.finsuppStrictBound (v 1 / v 3*D (v 0 / v 1)))
        (S.finsuppStrictBound ((v 0+v 1) / v 3*subringIdentity D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho: S.finsuppStrictBound (subringIdentity D (v 0 / v 1)) = S.finsuppStrictBound (D (v 0 / v 1)) := by
          unfold subringIdentity
          rw [map_div₀ S.finsuppStrictBound (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.finsuppStrictBound (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have hL61: pp D S.finsuppStrictBound v 0 1 ≤ pairedWronskianRatio D S.finsuppStrictBound v := le_max_left _ _
        unfold pp at hL61
        rw [map_mul, map_mul, map_pow, hx, ho, hL208] at hL61
        rw [map_mul, map_div₀ S.finsuppStrictBound (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (w933856 _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ hL61)
      · exact hL136
  calc _ = (S.finsuppStrictBound (∏ i, v i)^2*S.finsuppStrictBound (gam_3 D S.δ0 q0 v / v 0 - gam_3 D (S.δ d) (q d) v / v 0)^7 /
        S.finsuppStrictBound (v 0))^7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.finsuppStrictBound (∏ i, v i)^2*(S.finsuppStrictBound 2*(S.finsuppStrictBound ((v 0+v 1) / v 3) *
        size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0+v 1) / v 3))^2 / S.finsuppStrictBound (v 0))^7 /
        S.finsuppStrictBound (v 0))^7 := by
      apply pow_le_pow_left'
      apply w333482 (hw 0)
      gcongr
    _ = S.finsuppStrictBound 2^49*(S.finsuppStrictBound (∏ i, v i)^2*(S.finsuppStrictBound ((v 0+v 1) / v 3) *
        size D S.finsuppStrictBound S.δ0 (-v 1 / v 3) ((v 0+v 1) / v 3))^14 / S.finsuppStrictBound (v 0)^8)^7 := by
      field_simp
    _ ≤ S.finsuppStrictBound 2^49*maxNonnegative_2 D S.finsuppStrictBound S.δ0 v := by
      gcongr
      refine le_trans (w645021 _ _ _ _ (hw 0) hL207) ?_
      rcases max_choice (S.finsuppStrictBound ((v 0+v 1) / v 3*jjImpl D S.δ0 (v 1 / v 3) ((v 0+v 1) / v 3)))
        (max (S.finsuppStrictBound ((v 0+v 1) / v 3*subringIdentity D (v 1 / v 3))) (S.finsuppStrictBound (D ((v 0+v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact hL185
      · rcases max_choice (S.finsuppStrictBound ((v 0+v 1) / v 3*subringIdentity D (v 1 / v 3)))
          (S.finsuppStrictBound (D ((v 0+v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact hL136
        · exact hL257
theorem w814957 {x y: Γ} (hx0: x ≠ 0) (hy0: y ≠ 0) (hx: primrecSucc x = 0) (hy: primrecSucc y = 0)
    (h: logLeNatAbs x ≤ logLeNatAbs y): x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [logLeNatAbs, primrecSucc, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩
theorem w068296 {x y: Γ} (hx0: x ≠ 0) (hy0: y ≠ 0) (h: x ≤ y): logLeNatAbs x ≤ logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [logLeNatAbs, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le
theorem w862197 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) (h: S.w d x < S.w d y) :
    S.finsuppStrictBound x ≤ S.finsuppStrictBound y := by
  apply w814957 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy) (S.hPrimrecSuccEqZero x)
      (S.hPrimrecSuccEqZero y)
  rw [← S.size d x, ← S.size d y]
  exact w068296 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le
theorem w043632 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    (S: DualNumberInProof 2 K F D) (d: S.Dir) {x y: F} (hx: x ≠ 0) (hy: y ≠ 0) (h: S.w d x = S.w d y) :
    S.finsuppStrictBound x = S.finsuppStrictBound y := by
  have hx0 := (S.finsuppStrictBound).ne_zero_iff.mpr hx
  have hy0 := (S.finsuppStrictBound).ne_zero_iff.mpr hy
  have hl: logLeNatAbs (S.finsuppStrictBound x) = logLeNatAbs (S.finsuppStrictBound y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (w814957 hx0 hy0 (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) hl.le)
    (w814957 hy0 hx0 (S.hPrimrecSuccEqZero y) (S.hPrimrecSuccEqZero x) hl.ge)
theorem w767378 {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
    {u: Fin 4 → F} (hu: SubMatrixRelEqCases D u) (σ: Perm (Fin 4)): SubMatrixRelEqCases D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hu.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
end SymbolDirection
end Arithmetic.LevelSeven
end
end
end
