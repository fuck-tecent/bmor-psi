import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M75336 · DirectionalValuations.HSGamIdentity -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers
open Classical Arithmetic.PadicValuationGraphs Equiv
namespace w661686
variable {K F: Type} [Field K] [Field F] [Algebra K F] {D: Derivation K F F}
theorem w274894 {u: Fin 4 → F} (h: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (σ: Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.SubMatrixRelEqCases D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  atTopAlgebraMap := by
    obtain ⟨i, j, hij⟩ := h.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩
theorem w901107 (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (E: F) :
    isUnitIffEval w (u ∘ σ) E = w ((∏ i, u i)^2*E^7 / u (σ 0))^7 := by
  unfold isUnitIffEval
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u]
theorem w355381 (w: Valuation F Γ) (v: Fin 4 → F) (E E' : F)
    (h: isUnitIffEval w v (E - E') < isUnitIffEval w v E): isUnitIffEval w v E' = isUnitIffEval w v E := by
  have key: ∀ X, isUnitIffEval w v X = (w ((∏ i, v i)^2 / v 0)*w X^7)^7 := by
    intro X
    unfold isUnitIffEval
    simp only [map_pow, map_mul, div_eq_mul_inv, mul_pow]
    ac_rfl
  have hlt: w (E - E') < w E := by
    by_contra hc
    push Not at hc
    rw [key, key] at h
    exact absurd h (not_lt.2 (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hc 7)) 7))
  have hE: w E' = w E := by
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [sub_sub_cancel] at this
  rw [key, key, hE]
theorem w265686 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hN: w558669) (hS: v652425)
    (k: Fin 4) (hr: w448512 D w δ q u k) (σ: Equiv.Perm (Fin 4)) (E: F) (hσ: σ 0 = k)
    (hE: GamEquivCondition D w δ q (u ∘ σ) E): isUnitIffEval w (u ∘ σ) E = dEqAdd D w δ u := by
  obtain ⟨τ, w465394, hτ, hL11, hL42⟩ := hr
  have w573381 := w274894 hu τ
  obtain ⟨-, hN2⟩ := hN K F D (u ∘ τ) w573381 w δ q h2 hA hF
  obtain ⟨hL40, w296263, -⟩ := hS K F D u hu w δ q h2 hA hF
  have hcomp: (u ∘ τ) ∘ (τ⁻¹*σ) = u ∘ σ := by
    funext i
    simp
  have h0: (τ⁻¹*σ) 0 = 0 := by
    simp [Equiv.Perm.mul_apply, hσ, ← hτ]
  have hle := (hN2 w465394 hL11).2 (τ⁻¹*σ) E h0 (by rwa [hcomp])
  rw [w296263 τ] at hle
  have hL115: 0 < dEqAdd D w δ u := zero_lt_iff.2 hL40
  have hL135: w 2^49*dEqAdd D w δ u < dEqAdd D w δ u :=
    mul_lt_of_lt_one_left hL115 (pow_lt_one₀ zero_le h2 (by norm_num))
  have heq := w355381 w (u ∘ τ) w465394 E (lt_of_le_of_lt hle (by rw [hL42]; exact hL135))
  calc isUnitIffEval w (u ∘ σ) E = isUnitIffEval w (u ∘ τ) E := by rw [w901107, w901107, hσ, hτ]
    _ = dEqAdd D w δ u := heq.trans hL42
theorem w373756 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    {a b: F} (ha: a ≠ 0) (hb: b ≠ 0): subringIdentity D (a / b) = D a / a - D b / b := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
theorem w198962 {N X Y m c m' : Γ} (hN: N ≠ 0) (h: N*X ≤ c*Y)
    (hm: m*c^7 ≤ m' * N^7): m*X^7 ≤ m' * Y^7 := by
  have h7: (N*X)^7 ≤ (c*Y)^7 := pow_le_pow_left' h 7
  have key: m*X^7*N^7 ≤ m' * Y^7*N^7 := by
    calc m*X^7*N^7 = m*(N*X)^7 := by rw [mul_pow]; ac_rfl
      _ ≤ m*(c*Y)^7 := mul_le_mul_right h7 m
      _ = m*c^7*Y^7 := by rw [mul_pow, mul_assoc]
      _ ≤ m' * N^7*Y^7 := mul_le_mul_left hm _
      _ = m' * Y^7*N^7 := by rw [mul_right_comm]
  have hL95: N^7 ≠ 0 := pow_ne_zero _ hN
  have := mul_le_mul_left key (N^7)⁻¹
  rwa [mul_inv_cancel_right₀ hL95, mul_inv_cancel_right₀ hL95] at this
theorem w058106 {N X w590009 w916073 m c1 c2 m1 w066881: Γ} (hN: N ≠ 0)
    (h: N*X ≤ max (c1*w590009) (c2*w916073)) (hm1: m*c1^7 ≤ m1*N^7)
    (hL123: m*c2^7 ≤ w066881*N^7): m*X^7 ≤ max (m1*w590009^7) (w066881*w916073^7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (w198962 hN h hm1)
  · exact le_max_of_le_right (w198962 hN h hL123)
theorem w306200 {p a c N: Γ} (ha: a ≤ N) (hc: c ≤ N) :
    p*a*c^7 ≤ p*c*N^7 := by
  calc p*a*c^7 = p*c*(a*c^6) := by
        rw [show (7: ℕ) = 6+1 from rfl, pow_succ]; ac_rfl
    _ ≤ p*c*(N*N^6) := mul_le_mul_right (mul_le_mul' ha (pow_le_pow_left' hc 6)) _
    _ = p*c*N^7 := by rw [← pow_succ']
theorem w716005 {F: Type} [Field F] (w: Valuation F Γ) {N: Γ} (hN: N ≠ 0)
    {s w615437 w177911 hL19 ub X P Q: F} (e: s*X = -(hL19*P+ub*Q)) (hs: N ≤ w s)
    (hi: w w615437 ≤ N) (hj: w w177911 ≤ N) (ha: w hL19 ≤ N) (hb: w ub ≤ N) :
    w w615437*w w177911*w X^7 ≤ max (w w615437*w hL19*w P^7) (w w177911*w ub*w Q^7) := by
  have h1: N*w X ≤ max (w hL19*w P) (w ub*w Q) := by
    calc N*w X ≤ w s*w X := mul_le_mul_left hs _
      _ = w (hL19*P+ub*Q) := by rw [← map_mul, e, Valuation.map_neg]
      _ ≤ max (w (hL19*P)) (w (ub*Q)) := Valuation.map_add _ _ _
      _ = max (w hL19*w P) (w ub*w Q) := by rw [map_mul, map_mul]
  exact w058106 hN h1 (w306200 hj ha)
    (by rw [mul_comm (w w615437) (w w177911)]; exact w306200 hi hb)
theorem w314132 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (hn: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) (h0: w (u 0) = maxCoordinateValuation w u) :
    w (u 0+u 1) < maxCoordinateValuation w u := by
  by_contra hc
  rw [not_lt] at hc
  have hW: ∀ k, w (u k) ≤ maxCoordinateValuation w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have hN: maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  obtain ⟨x, hx⟩ : ∃ x: Fin 4 → F, ∀ i, x i = D (u i) / u i := ⟨_, fun _ => rfl⟩
  have hom: ∀ i j, subringIdentity D (u i / u j) = x i - x j := fun i j => by
    rw [hx, hx]
    exact w373756 D (hu.ne i) (hu.ne j)
  have hL53: ∀ i, u i*x i = D (u i) := fun i => by
    rw [hx]
    exact mul_div_cancel₀ _ (hu.ne i)
  have hL35: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hsum: u 0*x 0+u 1*x 1+u 2*x 2+u 3*x 3 = 0 := by
    rw [hL53 0, hL53 1, hL53 2, hL53 3]
    simpa using congrArg D hL35
  obtain ⟨T, hT⟩ : ∃ T: Fin 4 → Fin 4 → Γ,
      ∀ i j, T i j = w (u i)*w (u j)*w (x i - x j)^7 := ⟨_, fun _ _ => rfl⟩
  have hTs: ∀ i j, T j i = T i j := fun i j => by
    rw [hT, hT, mul_comm (w (u j)), Valuation.map_sub_swap]
  have hpp: ∀ i j, Arithmetic.LevelSeven.pp D w u i j = T i j / maxCoordinateValuation w u^2 := fun i j => by
    rw [Arithmetic.LevelSeven.pp, hom, map_mul, map_mul, map_pow, hT]
  have hL176: (u 0+u 1)*(x 1 - x 2) = -(u 0*(x 0 - x 1)+u 3*(x 3 - x 2)) := by
    linear_combination hsum - x 2*hL35
  have hL144: (u 0+u 1)*(x 1 - x 3) = -(u 0*(x 0 - x 1)+u 2*(x 2 - x 3)) := by
    linear_combination hsum - x 3*hL35
  have hL121: (u 0+u 1)*(x 0 - x 2) = -(u 1*(x 1 - x 0)+u 3*(x 3 - x 2)) := by
    linear_combination hsum - x 2*hL35
  have hL185: (u 0+u 1)*(x 0 - x 3) = -(u 1*(x 1 - x 0)+u 2*(x 2 - x 3)) := by
    linear_combination hsum - x 3*hL35
  have h12: T 1 2 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN hL176 hc (hW 1) (hW 2) (hW 0) (hW 3)
    rw [mul_comm (w (u 1)) (w (u 0)), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h13: T 1 3 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN hL144 hc (hW 1) (hW 3) (hW 0) (hW 2)
    rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hL88: T 0 2 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN hL121 hc (hW 0) (hW 2) (hW 1) (hW 3)
    rw [Valuation.map_sub_swap w (x 1) (x 0), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have hL81: T 0 3 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN hL185 hc (hW 0) (hW 3) (hW 1) (hW 2)
    rw [Valuation.map_sub_swap w (x 1) (x 0), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hd: ∀ i, T i i ≤ max (T 0 1) (T 2 3) := fun i => by simp [hT]
  have key: ∀ i j, T i j ≤ max (T 0 1) (T 2 3) := by
    intro i j
    have h4: ∀ i: Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact hd _
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact h12 | exact h13 | exact hL88 | exact hL81
      | (rw [hTs 0 1]; exact le_max_left _ _)
      | (rw [hTs 2 3]; exact le_max_right _ _)
      | (rw [hTs 1 2]; exact h12) | (rw [hTs 1 3]; exact h13)
      | (rw [hTs 0 2]; exact hL88) | (rw [hTs 0 3]; exact hL81)
  have hL80: ∀ a b: Γ, a ≤ b → a / maxCoordinateValuation w u^2 ≤ b / maxCoordinateValuation w u^2 := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h _
  have hle: Arithmetic.LevelSeven.maxWronskianRatio D w u ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    refine Finset.sup_le fun c _ => ?_
    simp only [Arithmetic.LevelSeven.pairedWronskianRatio, hpp]
    rcases le_max_iff.1 (key c.1 c.2) with h | h
    · exact le_max_of_le_left (hL80 _ _ h)
    · exact le_max_of_le_right (hL80 _ _ h)
  exact absurd hn (not_lt.2 hle)
theorem w985177 {F: Type} [Field F] (w: Valuation F Γ) (u: Fin 4 → F)
    (σ: Equiv.Perm (Fin 4)): maxCoordinateValuation w (u ∘ σ) = maxCoordinateValuation w u := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this
theorem w012887 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F) (hx: x ≠ 0): subringIdentity D x⁻¹ = -subringIdentity D x := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp
theorem w155874 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (i j: Fin 4) (hi: u i ≠ 0) (hj: u j ≠ 0) :
    Arithmetic.LevelSeven.pp D w u j i = Arithmetic.LevelSeven.pp D w u i j := by
  unfold Arithmetic.LevelSeven.pp
  rw [show u j / u i = (u i / u j)⁻¹ from (inv_div _ _).symm,
    w012887 D _ (div_ne_zero hi hj), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]
theorem w197589 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) (i j: Fin 4) :
    Arithmetic.LevelSeven.pp D w (u ∘ σ) i j = Arithmetic.LevelSeven.pp D w u (σ i) (σ j) := by
  unfold Arithmetic.LevelSeven.pp
  rw [w985177]
  rfl
theorem w651347 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (u: Fin 4 → F) (σ: Equiv.Perm (Fin 4)) :
    Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ σ) = Arithmetic.LevelSeven.maxWronskianRatio D w u := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w197589]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w197589] using this
theorem w666886 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (h: w (v 1) < w (v 0)): ¬ CondSuccCondition D w v := by
  intro hN
  have := hN.2.1
  rw [Valuation.map_add_eq_of_lt_left w h] at this
  exact absurd h (not_lt.2 this.le)
theorem w718981 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (v: Fin 4 → F) (hN: ¬ CondSuccCondition D w v) (h2: w (v 2) < w (v 0))
    (h3: w (v 3) < w (v 0)): ∀ i, ¬ CondSuccCondition D w (toFunInvFun i v) := by
  intro i
  have hi: i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have e: toFunInvFun 0 v = v := by
      funext k
      simp [toFunInvFun]
    rwa [e]
  · exact w666886 D w _ (by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact w666886 D w _ (by simpa [toFunInvFun, Equiv.swap_apply_of_ne_of_ne] using h3)
theorem w618424 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (hn: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) (h0: w (u 0) = maxCoordinateValuation w u)
    (hL3: w (u 0+u 1) < maxCoordinateValuation w u) (δ q: F → F) :
    w (u 1) = maxCoordinateValuation w u ∧
    ((CondSuccCondition D w u ∧ w (u 2) = w (u 3) ∧ GamEquivCondition D w δ q u (gam_3 D δ q u / u 0) ∧
        GamEquivCondition D w δ q (u ∘ swap 0 1) (gam_3 D δ q (u ∘ swap 0 1) / u 1)) ∨
      (¬ CondSuccCondition D w u ∧ w (u 2) < maxCoordinateValuation w u ∧ w (u 3) < maxCoordinateValuation w u ∧ w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u ∧
        GamEquivCondition D w δ q u (prodMemF D δ q u / u 0) ∧
        GamEquivCondition D w δ q (u ∘ swap 0 1) (prodMemF D δ q (u ∘ swap 0 1) / u 1))) := by
  have hL1 := hu.ne
  have hle: ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hL48: maxCoordinateValuation w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (hL1 0)
  have h1: w (u 1) = maxCoordinateValuation w u := by
    refine le_antisymm (hle 1) ?_
    by_contra hc
    push Not at hc
    have e := Valuation.map_add_eq_of_lt_left w (show w (u 1) < w (u 0) by rwa [h0])
    rw [e, h0] at hL3
    exact lt_irrefl _ hL3
  have hsum: u 2 = -(u 0+u 1) - u 3 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hsum' : u 0+u 1 = -(u 2+u 3) := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hL18: (u ∘ swap 0 1) 0 = u 1 := by simp
  have hv1: (u ∘ swap 0 1) 1 = u 0 := by simp
  have hL122: (u ∘ swap 0 1) 2 = u 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hL63: (u ∘ swap 0 1) 3 = u 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hnA: maxCoordinateValuation w (u ∘ swap 0 1) = maxCoordinateValuation w u := w985177 w u _
  have hep: Arithmetic.LevelSeven.maxWronskianRatio D w (u ∘ swap 0 1) = Arithmetic.LevelSeven.maxWronskianRatio D w u := w651347 D w u _
  have hnn: Arithmetic.LevelSeven.pairedWronskianRatio D w (u ∘ swap 0 1) = Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    unfold Arithmetic.LevelSeven.pairedWronskianRatio
    have e2: (swap (0: Fin 4) 1) 2 = 2 := by decide
    have w694113: (swap (0: Fin 4) 1) 3 = 3 := by decide
    rw [w197589, w197589, swap_apply_left, swap_apply_right, e2, w694113,
      w155874 D w u 0 1 (hL1 0) (hL1 1)]
  refine ⟨h1, ?_⟩
  rcases lt_or_ge (w (u 0+u 1)) (w (u 3)) with h3 | h3
  · left
    have hN: CondSuccCondition D w u := ⟨hn, by rwa [h1], h3⟩
    have hL62: CondSuccCondition D w (u ∘ swap 0 1) := by
      refine ⟨by rw [hnn, hep]; exact hn, ?_, ?_⟩
      · rw [hL18, hv1, add_comm, h0]; exact hL3
      · rw [hL18, hv1, hL63, add_comm]; exact h3
    refine ⟨hN, ?_, Or.inl ⟨hN, rfl⟩, Or.inl ⟨hL62, by rw [hL18]⟩⟩
    rw [hsum, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right w
      (by rwa [Valuation.map_neg, Valuation.map_neg]), Valuation.map_neg]
  · right
    have hN: ¬ CondSuccCondition D w u := fun h => absurd h.2.2 (not_lt.2 h3)
    have hL4: w (u 3) < maxCoordinateValuation w u := lt_of_le_of_lt h3 hL3
    have hL87: w (u 2) ≤ w (u 0+u 1) := by
      rw [hsum]
      refine (Valuation.map_sub w _ _).trans ?_
      rw [Valuation.map_neg]
      exact max_le le_rfl h3
    have h2' : w (u 2) < maxCoordinateValuation w u := lt_of_le_of_lt hL87 hL3
    have hM: w (u 0+u 1) = max (w (u 2)) (w (u 3)) := by
      refine le_antisymm ?_ (max_le hL87 h3)
      rw [hsum', Valuation.map_neg]
      exact Valuation.map_add w _ _
    have hL2: smallerPairValuationRatio w u*maxCoordinateValuation w u = max (w (u 2)) (w (u 3)) := by
      unfold smallerPairValuationRatio
      rw [h0, h1, max_self, min_eq_right (max_le h2'.le hL4.le), div_mul_cancel₀ _ hL48]
    have hL62: ¬ CondSuccCondition D w (u ∘ swap 0 1) := fun h => by
      have := h.2.2
      rw [hL18, hv1, hL63, add_comm] at this
      exact absurd this (not_lt.2 h3)
    refine ⟨hN, h2', hL4, by rw [hL2, hM], Or.inr ⟨?_, Or.inl ⟨h0, rfl⟩⟩,
      Or.inr ⟨?_, Or.inl ⟨by rw [hL18, hnA, h1], by rw [hL18]⟩⟩⟩
    · exact w718981 D w u hN (by rwa [h0]) (by rwa [h0])
    · exact w718981 D w _ hL62 (by rwa [hL18, hL122, h1]) (by rwa [hL18, hL63, h1])
theorem w715087 {F: Type} [Field F] (w: Valuation F Γ) (x: F) (y: Γ)
    (h: w x ≤ w 2*y): w (x / 2) ≤ y := by
  by_cases h2: (2: F) = 0
  · rw [h2, div_zero, map_zero]
    exact zero_le
  · have hw: (0: Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
    rw [map_div₀, div_le_iff₀ hw, mul_comm]
    exact h
theorem w439139 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): δ 0 = 0 := by
  have h := hA.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
theorem w400300 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ 1) ≤ w 2 := by
  have h := hA.mul 1 1
  simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, Nat.cast_ofNat] at h
  exact h
theorem w082207 {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F}
    (hA: IsHomogeneousSubalgebraCondition 2 w δ): w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, w439139 hA, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e: δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (w400300 hA)
theorem w548889 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ: F → F) (g h: F): symbol D δ g h = δ g / g*subringIdentity D h - δ h / h*subringIdentity D g := by
  simp only [symbol, subringIdentity]
  ring
theorem w403727 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) :
    (∀ g g' h: F, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h) ≤ w (subringIdentity D h)) ∧
    (∀ g h: F, jjImpl D δ g h = -jjImpl D δ h g) ∧
    (∀ g: F, w (jjImpl D δ g 1) ≤ w (subringIdentity D g) ∧ w (jjImpl D δ g (-1)) ≤ w (subringIdentity D g)) ∧
    (∀ g h: F, g ≠ 0 → h ≠ 0 → 1+h ≠ 0 →
      w ((1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h) ≤ max 1 (w h)*w (subringIdentity D g)) ∧
    (∀ g: F, g ≠ 0 → g ≠ 1 → w (g - 1)*w (jjImpl D δ g (g - 1)) ≤ max (w g) 1*w (subringIdentity D g)) := by
  have w503105: w ((2: ℕ): F) = w 2 := by rw [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h hg hg' hh
    have e: jjImpl D δ (g*g') h - jjImpl D δ g h - jjImpl D δ g' h =
        ((δ (g*g') - g*δ g' - g' * δ g) / (g*g')*subringIdentity D h) / 2 := by
      simp only [jjImpl, w548889, subringIdentity, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    apply w715087
    have hm := hA.mul g g'
    rw [w503105] at hm
    have hpos: (0: Γ) < w (g*g') :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    rw [map_mul]
    refine mul_le_mul_left ?_ _
    rw [map_div₀, div_le_iff₀ hpos, map_mul]
    exact hm
  · intro g h
    simp only [jjImpl, symbol]
    ring
  · intro g
    constructor
    · have e: jjImpl D δ g 1 = (-(δ 1)*subringIdentity D g) / 2 := by
        simp only [jjImpl, symbol, subringIdentity, Derivation.map_one_eq_zero, mul_zero, zero_sub, mul_one]
        ring
      rw [e]
      apply w715087
      rw [map_mul, Valuation.map_neg]
      exact mul_le_mul_left (w400300 hA) _
    · have e: jjImpl D δ g (-1) = (δ (-1)*subringIdentity D g) / 2 := by
        simp only [jjImpl, symbol, subringIdentity, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
          zero_sub, mul_neg, mul_one]
        ring
      rw [e]
      apply w715087
      rw [map_mul]
      exact mul_le_mul_left (w082207 hA) _
  · intro g h hg hh h1
    have e: (1+h)*jjImpl D δ g (1+h) - h*jjImpl D δ g h = (-(δ (1+h) - δ h)*subringIdentity D g) / 2 := by
      simp only [jjImpl, symbol, subringIdentity, map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    apply w715087
    have ha := hA.add 1 h
    rw [w503105, map_one] at ha
    have hb: w (δ (1+h) - δ h) ≤ w 2*max 1 (w h) := by
      have e2: δ (1+h) - δ h = (δ (1+h) - δ 1 - δ h)+δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w ha
        ((w400300 hA).trans (le_mul_of_one_le_right zero_le (le_max_left _ _)))
    rw [map_mul, Valuation.map_neg, ← mul_assoc]
    exact mul_le_mul_left hb _
  · intro g hg hg1
    have hL191: g - 1 ≠ 0 := sub_ne_zero.2 hg1
    have e: (g - 1)*jjImpl D δ g (g - 1) = ((δ g - δ (g - 1))*subringIdentity D g) / 2 := by
      simp only [jjImpl, symbol, subringIdentity, map_sub, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [← map_mul, e]
    apply w715087
    have ha := hA.add (g - 1) 1
    rw [w503105, map_one, sub_add_cancel] at ha
    have hm: max (w (g - 1)) 1 ≤ max (w g) 1 := by
      refine max_le ?_ (le_max_right _ _)
      have := Valuation.map_sub w g 1
      rwa [map_one] at this
    have hb: w (δ g - δ (g - 1)) ≤ w 2*max (w g) 1 := by
      have e2: δ g - δ (g - 1) = (δ g - δ (g - 1) - δ 1)+δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w (ha.trans (mul_le_mul_right hm _))
        ((w400300 hA).trans (le_mul_of_one_le_right zero_le (le_max_right _ _)))
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left hb _
theorem w697965 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (h0: w (u 0) = maxCoordinateValuation w u) :
    isUnitIffEval w u (subringIdentity D (u 2 / u 3)^2 / u 0) ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u^14 := by
  unfold isUnitIffEval
  rw [show (14: ℕ) = 2*7 from rfl, pow_mul]
  apply pow_le_pow_left' _ 7
  by_cases hu0: u 0 = 0
  · simp [hu0]
  have hX: (∏ i, u i)^2*(subringIdentity D (u 2 / u 3)^2 / u 0)^7 / u 0 =
      (u 1 / u 0)^2*((u 2*u 3*subringIdentity D (u 2 / u 3)^7)^2 / u 0^4) := by
    rw [Fin.prod_univ_four]
    field_simp
  have hb: w (u 1) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  have hA: maxCoordinateValuation w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 hu0
  have h23: Arithmetic.LevelSeven.pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
  rw [hX]
  simp only [map_mul, map_div₀, map_pow, h0]
  calc (w (u 1) / maxCoordinateValuation w u)^2*((w (u 2)*w (u 3)*w (subringIdentity D (u 2 / u 3))^7)^2 / maxCoordinateValuation w u^4)
      ≤ 1*((w (u 2)*w (u 3)*w (subringIdentity D (u 2 / u 3))^7)^2 / maxCoordinateValuation w u^4) := by
        gcongr ?_*_
        exact pow_le_one' ((div_le_one₀ (zero_lt_iff.2 hA)).2 hb) 2
    _ = Arithmetic.LevelSeven.pp D w u 2 3^2 := by
        unfold Arithmetic.LevelSeven.pp
        rw [one_mul, div_pow, ← pow_mul, map_mul, map_mul, map_pow]
    _ ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u^2 := pow_le_pow_left' h23 2
theorem w607564 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (w: Valuation F Γ) (δ: F → F)
    (hn: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) (h0: w (u 0) = maxCoordinateValuation w u)
    (hL0: Arithmetic.LevelSeven.dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) (hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0) :
    isUnitIffEval w u (subringIdentity D (u 2 / u 3)^2 / u 0) < Arithmetic.LevelSeven.dEqAdd D w δ u := by
  have hle := w697965 D u w h0
  rw [hL0] at hR ⊢
  by_cases hL25: Arithmetic.LevelSeven.pairedWronskianRatio D w u = 0
  · rw [hL25, zero_pow (by norm_num)] at hle
    exact lt_of_le_of_lt hle (zero_lt_iff.2 hR)
  · refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ (le_max_of_le_left (le_max_left _ _)))
    rw [show (14: ℕ) = 2*7 from rfl, pow_mul, sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hn (zero_lt_iff.2 hL25)) zero_le
      (by norm_num)
theorem w089208 {F: Type} [Field F]
    (b h hL90 fU hL85 f1 w839341 hL96 j hL20 w657810 w557745 hL82 w419661: F) (hb1: 1+b ≠ 0) (hL23: 1+h ≠ 0)
    (ho: w419661^2 = b^2*w557745^2 / (1+b)^2) :
    (b^2*hL90+b*(hL20+w657810)*(w557745 - (hL20+w657810))) / (1+b)^2
        - (b^2*fU+b*hL20*(w557745 - hL20)) / (1+b)^2 - w419661^2
        - (b*w657810*(w557745 - 2*hL20 - w657810)
          + b^2*(h^2*(hL96 - j^2)+h*w557745*(hL82 - w557745)) / (1+h)^2) / (1+b)^2
        - b^2*h^2*j^2 / ((1+h)^2*(1+b)^2) =
      b^2 / (1+b)^2*((hL90 - fU - hL85)+(hL85 - f1 - w839341)+(f1 - w557745^2)
        + ((1+h)^2*w839341 - h^2*hL96 - h*w557745*(hL82 - w557745)) / (1+h)^2) := by
  rw [ho]
  field_simp
  ring
theorem w983145 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w120787 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g g' : F) (hg: g ≠ 0) (hg' : g' ≠ 0): subringIdentity D (g*g') = subringIdentity D g+subringIdentity D g' := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
theorem w537177 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (g: F): subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w245317 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x b: F) (hx: x ≠ 0) (hb: b ≠ 0) (hbx: 1+b = -x) :
    subringIdentity D x^2 = b^2*subringIdentity D b^2 / (1+b)^2 := by
  have hb' : b = -x - 1 := by linear_combination hbx
  have hD: D b = -D x := by rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  unfold subringIdentity
  rw [hbx, hD]
  field_simp
theorem w285344 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hL: v602443)
    (hN: CondSuccCondition D w u) (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u)
    (b U h: F) (hb: b = (u 0+u 1) / u 3) (hU: U = -u 1 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    w (gam_3 D δ q (u ∘ swap 0 1) - gam_3 D δ q u - subringIdentity D (u 2 / u 3)^2
        - (b*subringIdentity D (u 0 / u 1)*(subringIdentity D b - 2*subringIdentity D U - subringIdentity D (u 0 / u 1))
          + b^2*(h^2*(natDegreeIdentity D δ q b h - jjImpl D δ b h^2)+h*subringIdentity D b*(subringIdentity D h - subringIdentity D b))
            / (1+h)^2) / (1+b)^2
        - b^2*h^2*jjImpl D δ b h^2 / ((1+h)^2*(1+b)^2)) ≤
      w 2*w b^2*max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (jjImpl D δ b (1+h))) (w (subringIdentity D b))))^2 := by
  obtain ⟨-, hN1, w360284⟩ := hN
  have hL1 := hu.ne
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hL3: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := hL1 0
  have hu1 := hL1 1
  have hu2 := hL1 2
  have hu3 := hL1 3
  have hp: ∀ i, 0 < w (u i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hL1 i))
  set A := u 0 / u 1 with w948971
  have hL48: A ≠ 0 := div_ne_zero (hL1 0) (hL1 1)
  have hL8: U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 (hL1 1)) (hL1 3)
  have hL6: b ≠ 0 := by rw [hb]; exact div_ne_zero hL3 (hL1 3)
  have hL17: h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hL3) (hL1 1)
  have hA1: 1+h = -A := by rw [hH, w948971]; field_simp; ring
  have hL104: w A = 1 := by
    rw [w948971, map_div₀, h0, h1]; exact div_self (by rw [← h1]; exact (hp 1).ne')
  have hL14: w (1+h) = 1 := by rw [hA1, Valuation.map_neg, hL104]
  have hL12: w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hp 1)]; exact hN1
  have hwb: w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hp 3)]; exact w360284
  have hL34: w (1+b) = 1 := Valuation.map_one_add_of_lt w hwb
  have hb1: 1+b ≠ 0 := fun e => by rw [e, map_zero] at hL34; exact zero_ne_one hL34
  have hL23: 1+h ≠ 0 := fun e => by rw [e, map_zero] at hL14; exact zero_ne_one hL14
  have hbx: 1+b = -(u 2 / u 3) := by
    have e: u 0+u 1 = -u 2 - u 3 := by linear_combination hsum
    rw [hb, e]; field_simp; ring
  have hL65: -u 0 / u 3 = U*A := by
    rw [hU, w948971]; field_simp
  have hAn: (-1)*(1+h) = A := by rw [hA1]; ring
  have hL102 := w245317 D (u 2 / u 3) b (div_ne_zero (hL1 2) (hL1 3)) hL6 hbx
  have hom := w120787 D U A hL8 hL48
  have hL11: gam_3 D δ q u =
      (b^2*natDegreeIdentity D δ q U b+b*subringIdentity D U*(subringIdentity D b - subringIdentity D U)) / (1+b)^2 := by
    rw [hb, hU]; rfl
  have hL22: gam_3 D δ q (u ∘ swap 0 1) =
      (b^2*natDegreeIdentity D δ q (U*A) b+b*subringIdentity D (U*A)*(subringIdentity D b - subringIdentity D (U*A)))
        / (1+b)^2 := by
    rw [← hL65, hb, add_comm (u 0)]; rfl
  obtain hL51 := hL K F D u hu w δ q h2 hA hF
  have L1 := (hL51 U b A hL8 hL6 hL48).1
  have L2 := (hL51 (-1) b (1+h) (by norm_num) hL6 hL23).1
  rw [hAn] at L2
  have hL151 := (hL51 U b U hL8 hL6 hL8).2.1
  have hL112 := (hL51 b h b hL6 hL17 hL6).2.2.2 hL12.le hL14
  have key: gam_3 D δ q (u ∘ swap 0 1) - gam_3 D δ q u - subringIdentity D (u 2 / u 3)^2
        - (b*subringIdentity D (u 0 / u 1)*(subringIdentity D b - 2*subringIdentity D U - subringIdentity D (u 0 / u 1))
          + b^2*(h^2*(natDegreeIdentity D δ q b h - jjImpl D δ b h^2)+h*subringIdentity D b*(subringIdentity D h - subringIdentity D b))
            / (1+h)^2) / (1+b)^2
        - b^2*h^2*jjImpl D δ b h^2 / ((1+h)^2*(1+b)^2) =
      b^2 / (1+b)^2*((natDegreeIdentity D δ q (U*A) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q A b)
        + (natDegreeIdentity D δ q A b - natDegreeIdentity D δ q (-1) b - natDegreeIdentity D δ q (1+h) b)
        + (natDegreeIdentity D δ q (-1) b - subringIdentity D b^2)
        + ((1+h)^2*natDegreeIdentity D δ q b (1+h) - h^2*natDegreeIdentity D δ q b h
          - h*subringIdentity D b*(subringIdentity D h - subringIdentity D b)) / (1+h)^2) := by
    rw [hL22, hL11, hom, w983145 D δ q (1+h) b]
    exact w089208 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 hL23 hL102
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (jjImpl D δ b (1+h))) (w (subringIdentity D b)))) with hM
  have sU: size D w δ U b ≤ M := le_max_of_le_left (le_max_left _ _)
  have hL98: size D w δ A b ≤ M := le_max_of_le_left (le_max_right _ _)
  have s1: size D w δ (-1) b ≤ M := le_max_of_le_right (le_max_left _ _)
  have sj: w (jjImpl D δ b (1+h)) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hL45: w (subringIdentity D b) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hL159: size D w δ (1+h) b ≤ M := by
    have hj: jjImpl D δ (1+h) b = -jjImpl D δ b (1+h) := by unfold jjImpl symbol; ring
    have ho: subringIdentity D (1+h) = subringIdentity D A := by rw [hA1, w537177]
    unfold size
    rw [hj, Valuation.map_neg, ho]
    refine max_le sj (max_le ?_ hL45)
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL98
  have hL181: w (natDegreeIdentity D δ q (U*A) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q A b) ≤ w 2*M^2 :=
    L1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le sU hL98) 2))
  have E2: w (natDegreeIdentity D δ q A b - natDegreeIdentity D δ q (-1) b - natDegreeIdentity D δ q (1+h) b) ≤ w 2*M^2 :=
    L2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le s1 hL159) 2))
  have w209888: w (natDegreeIdentity D δ q (-1) b - subringIdentity D b^2) ≤ w 2*M^2 :=
    hL151.trans (mul_le_mul' le_rfl (pow_le_pow_left' hL45 2))
  have hL156: w (((1+h)^2*natDegreeIdentity D δ q b (1+h) - h^2*natDegreeIdentity D δ q b h
      - h*subringIdentity D b*(subringIdentity D h - subringIdentity D b)) / (1+h)^2) ≤ w 2*M^2 := by
    rw [map_div₀, map_pow, hL14, one_pow, div_one]
    refine hL112.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (max_le sj hL45)) hL45
  rw [key, map_mul, map_div₀, map_pow, map_pow, hL34, one_pow, div_one]
  have hS := Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w hL181 E2) w209888) hL156
  calc w b^2*_ ≤ w b^2*(w 2*M^2) := mul_le_mul' le_rfl hS
    _ = w 2*w b^2*M^2 := by rw [mul_left_comm, mul_assoc]
theorem w630371 (w: Valuation F Γ) (u: Fin 4 → F) (X: F) :
    isUnitIffEval w u (X / u 0) = (w ((∏ i, u i)^2 / u 0^8)*w X^7)^7 := by
  unfold isUnitIffEval
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring
theorem w768569 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (g b h: F) (hg: g ≠ 0) (hb: b ≠ 0)
    (hh: h ≠ 0) (e: g*h = -1*b) :
    w (jjImpl D δ b h) ≤ max (w (jjImpl D δ g b)) (w (subringIdentity D b)) := by
  obtain ⟨C1, w171972, hL148, -, -⟩ := w403727 D w δ hA
  have e1 := C1 g h b hg hh hb
  have e2 := C1 (-1) b b (neg_ne_zero.2 one_ne_zero) hb hb
  have w694113 := (hL148 b).2
  have hL70: jjImpl D δ b b = 0 := by
    unfold jjImpl symbol
    simp
  rw [e] at e1
  have key: jjImpl D δ b h = -(-jjImpl D δ g b+(jjImpl D δ (-1*b) b - jjImpl D δ (-1) b - jjImpl D δ b b)
      + jjImpl D δ (-1) b+jjImpl D δ b b - (jjImpl D δ (-1*b) b - jjImpl D δ g b - jjImpl D δ h b)) := by
    rw [w171972 b h]
    ring
  have hm: w (subringIdentity D b) ≤ max (w (jjImpl D δ g b)) (w (subringIdentity D b)) := le_max_right _ _
  rw [key, Valuation.map_neg]
  refine w.map_sub_le (w.map_add_le (w.map_add_le
    (w.map_add_le ?_ (e2.trans hm)) ?_) ?_) (e1.trans hm)
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · rw [w171972 (-1) b, Valuation.map_neg]
    exact w694113.trans hm
  · rw [hL70, Valuation.map_zero]
    exact zero_le
theorem w705509 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ: F → F)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hN: CondSuccCondition D w u) (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u)
    (hL0: Arithmetic.LevelSeven.dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) (hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0)
    (b U h: F) (hb: b = (u 0+u 1) / u 3) (hU: U = -u 1 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    isUnitIffEval w u (b^2*h^2*jjImpl D δ b h^2 / ((1+h)^2*(1+b)^2) / u 0) <
      Arithmetic.LevelSeven.dEqAdd D w δ u := by
  obtain ⟨hn, w239942, w491648⟩ := hN
  have hL188: CondSuccCondition D w u := ⟨hn, w239942, w491648⟩
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hL3: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum: u 0+u 1 = -(u 2+u 3) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hw0: w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hw1: w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have hL10: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have hL6: b ≠ 0 := by rw [hb]; exact div_ne_zero hL3 hu3
  have hL17: h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hL3) hu1
  have he: u 1 / u 3*h = -1*b := by
    rw [hH, hb]
    field_simp
  have hL13 := w768569 D w δ hA (u 1 / u 3) b h (div_ne_zero hu1 hu3) hL6 hL17 he
  have h23: w (u 2) = w (u 3) := by
    have hlt: w (u 2+u 3) < w (u 3) := by
      rw [← Valuation.map_neg, ← hsum]
      exact w491648
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [show u 3 - (u 2+u 3) = -u 2 by ring, Valuation.map_neg] at this
  have hL14: w (1+h) = 1 := by
    rw [show 1+h = -(u 0 / u 1) by rw [hH]; field_simp; ring, Valuation.map_neg, map_div₀,
      h0, h1, div_self (by rw [← h1]; exact hw1)]
  have hL34: w (1+b) = 1 := by
    rw [show 1+b = -(u 2 / u 3) by rw [hb, hsum]; field_simp; ring, Valuation.map_neg,
      map_div₀, h23, div_self hL10]
  have hL33: w (b^2*h^2*jjImpl D δ b h^2 / ((1+h)^2*(1+b)^2)) =
      w (b*h*jjImpl D δ b h)^2 := by
    rw [show b^2*h^2*jjImpl D δ b h^2 / ((1+h)^2*(1+b)^2) =
      (b*h*jjImpl D δ b h)^2 / ((1+h)^2*(1+b)^2) by ring, map_div₀, map_mul,
      map_pow, map_pow, map_pow, hL14, hL34, one_pow, one_mul, div_one]
  rw [w630371]
  rcases le_max_iff.1 hL13 with hL13 | hL13
  ·
    have hL125: w (b*h*jjImpl D δ (u 1 / u 3) b) = w ((u 0+u 1)*nonnegativeMaxNonnegative D δ u) := by
      have e: ∀ J: F, (u 0+u 1) / u 3*(-(u 0+u 1) / u 1)*J =
          -((u 0+u 1)*((u 0+u 1)*J / (u 1*u 3))) := by
        intro J
        field_simp
      unfold nonnegativeMaxNonnegative
      rw [hb, hH, e, Valuation.map_neg]
    have hX: w (b*h*jjImpl D δ b h)^2 ≤ w ((u 0+u 1)*nonnegativeMaxNonnegative D δ u)^2 := by
      refine pow_le_pow_left' ?_ 2
      rw [← hL125, map_mul, map_mul (w) (b*h)]
      exact mul_le_mul' le_rfl hL13
    have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ u = w ((∏ i, u i)*nonnegativeMaxNonnegative D δ u^7)*maxCoordinateValuation w u^3 := by
      unfold Arithmetic.LevelSeven.maxNonnegative
      rw [if_pos hL188]
    have w424931: w ((∏ i, u i)^2 / u 0^8)*(w (b*h*jjImpl D δ b h)^2)^7 ≤
        Arithmetic.LevelSeven.maxNonnegative D w δ u^2*w ((u 0+u 1) / u 0)^14 := by
      calc _ ≤ w ((∏ i, u i)^2 / u 0^8)*(w ((u 0+u 1)*nonnegativeMaxNonnegative D δ u)^2)^7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hX 7)
        _ = _ := by
          rw [hjs, ← h0]
          simp only [← map_pow, ← map_mul]
          congr 1
          field_simp
    have ht: w ((u 0+u 1) / u 0) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hw0), h0, ← h1]
      exact w239942
    have hL180: Arithmetic.LevelSeven.maxNonnegative D w δ u^14 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
      rw [hL0]
      unfold Arithmetic.LevelSeven.maxNonnegative_2
      exact le_max_of_le_right (le_max_right _ _)
    rw [hL33]
    refine lt_of_le_of_lt (pow_le_pow_left' w424931 7) ?_
    by_cases hj: Arithmetic.LevelSeven.maxNonnegative D w δ u = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 hj) _)
        (pow_lt_one₀ zero_le ht (by norm_num))) ?_
      exact hL180
  ·
    have hbe: b = -(u 2 / u 3) - 1 := by
      rw [hb, hsum]
      field_simp
      ring
    have hL67: D b = -D (u 2 / u 3) := by
      rw [hbe, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    have hL12: w h ≤ 1 := by
      rw [hH, map_div₀, Valuation.map_neg, div_le_one₀ (zero_lt_iff.2 hw1)]
      exact w239942.le
    have hL170: w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self hL10]
    have hom: w (b*h*subringIdentity D b) ≤ w (subringIdentity D (u 2 / u 3)) := by
      have e: b*h*subringIdentity D b = -(h*(u 2 / u 3)*subringIdentity D (u 2 / u 3)) := by
        unfold subringIdentity
        rw [hL67]
        field_simp
      rw [e, Valuation.map_neg, map_mul, map_mul, hL170, mul_one]
      exact mul_le_of_le_one_left zero_le hL12
    have hX: w (b^2*h^2*jjImpl D δ b h^2 / ((1+h)^2*(1+b)^2)) ≤
        w (subringIdentity D (u 2 / u 3)^2) := by
      rw [hL33, map_pow]
      refine pow_le_pow_left' (le_trans ?_ hom) 2
      rw [map_mul, map_mul (w) (b*h)]
      exact mul_le_mul' le_rfl hL13
    refine lt_of_le_of_lt ?_ (w607564 D u w δ hn h0 hL0 hR)
    rw [w630371]
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7
theorem w718964 (w: Valuation F Γ) (u: Fin 4 → F) (Y: F) :
    isUnitIffEval w u (Y / u 0) = w ((u 0*u 1*u 2*u 3)^2*Y^7 / u 0^8)^7 := by
  unfold isUnitIffEval
  rw [Fin.prod_univ_four]
  congr 2
  ring
theorem w208818 (w: Valuation F Γ) (u: Fin 4 → F) (X Y: F) (R: Γ)
    (hX: isUnitIffEval w u (X / u 0) < R) (hY: isUnitIffEval w u (Y / u 0) < R): isUnitIffEval w u ((X+Y) / u 0) < R := by
  have key: ∀ Z, isUnitIffEval w u (Z / u 0) = (w ((∏ i, u i)^2 / u 0^8)*w Z^7)^7 := by
    intro Z
    unfold isUnitIffEval
    congr 1
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [key] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX
theorem w182804 (w: Valuation F Γ) (u: Fin 4 → F) (Y: F) (c R: Γ)
    (hY: w ((u 0*u 1*u 2*u 3)^2*Y^7 / u 0^8) ≤ c) (hc: c^7 < R) :
    isUnitIffEval w u (Y / u 0) < R := by
  rw [w718964]
  exact lt_of_le_of_lt (pow_le_pow_left' hY 7) hc
theorem w058436 (w: Valuation F Γ) (u: Fin 4 → F) (Y: F) (c R: Γ)
    (hY: w ((u 0*u 1*u 2*u 3)^2*Y^7 / u 0^8) < c) (hc: c^7 ≤ R) :
    isUnitIffEval w u (Y / u 0) < R := by
  rw [w718964]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hY zero_le (by norm_num)) hc
theorem w415113 (w: Valuation F Γ) (V W M: F) (c: Γ) (e: V = W*M) (hW: w W ≤ 1)
    (hM: w M ≤ c): w V ≤ c := by
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' hW).trans hM
theorem w885562 (w: Valuation F Γ) (V W M K: F) (c: Γ) (e: V = W*M*K)
    (hW: w W ≤ 1) (hM: w M < c) (hK: 0 < w K): w V < c*w K := by
  rw [e, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (mul_le_of_le_one_left' hW) le_rfl)
    (mul_lt_mul_of_pos_right hM hK)
theorem w504103 (w: Valuation F Γ) (q: F → F) (hq: ∀ g, w (q g) ≤ w g^2) (V g N: F)
    (e: V = q g^7*N): w V ≤ w (g^14*N) := by
  rw [e, map_mul, map_mul, map_pow, map_pow, show 14 = 2*7 from rfl, pow_mul]
  exact mul_le_mul' (pow_le_pow_left' (hq g) 7) le_rfl
theorem w368347 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (hF: BoundMaxOfFnData w δ q) (hN: CondSuccCondition D w u) (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u)
    (hL0: Arithmetic.LevelSeven.dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) (hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0)
    (b U h: F) (hb: b = (u 0+u 1) / u 3) (hU: U = -u 1 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    isUnitIffEval w u ((b*subringIdentity D (u 0 / u 1)*(subringIdentity D b - 2*subringIdentity D U - subringIdentity D (u 0 / u 1))
          + b^2*(h^2*(natDegreeIdentity D δ q b h - jjImpl D δ b h^2)+h*subringIdentity D b*(subringIdentity D h - subringIdentity D b))
            / (1+h)^2) / (1+b)^2 / u 0) < Arithmetic.LevelSeven.dEqAdd D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have hL5 := hu.ne 3
  have hs0: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  obtain ⟨hL41, hb1, w924906⟩ := hN
  have hw: ∀ {x: F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  have hpos: ∀ {x: F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.2 (hw hx)
  have hL66: w (u 3) ≤ w (u 0) :=
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)).trans_eq h0.symm
  have hL57: w (u 2) = w (u 3) := by
    have e: u 2 = -(u 0+u 1) + -u 3 := by linear_combination hsum
    have h' : w (-(u 0+u 1)) < w (-u 3) := by
      rw [Valuation.map_neg, Valuation.map_neg]
      exact w924906
    rw [e, Valuation.map_add_eq_of_lt_right w h', Valuation.map_neg]
  have hL21: w (u 2 / u 3) = 1 := by rw [map_div₀, hL57, div_self (hw hL5)]
  have hL43: w (u 0 / u 1) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have hL100: w (u 1 / u 0) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have hL72: w (u 3 / u 0) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (hpos n0)).2 hL66
  have hL52: w ((u 0+u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos hL5)).2 w924906
  have hL46: w ((u 0+u 1) / u 0) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos n0)).2 (hb1.trans_eq (h1.trans h0.symm))
  have hL175: w b < 1 := hb ▸ hL52
  have w132972: w h < 1 := by
    rw [hH, neg_div, Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ (hpos n1)).2 hb1
  have hL15: w ((1+b)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w hL175, inv_one]
  have hL16: w ((1+h)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w w132972, inv_one]
  have w187560: w (2: F) ≤ 1 := by
    have := w.map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have hL6: b ≠ 0 := by
    rw [hb]
    exact div_ne_zero hs0 hL5
  have hL8: U ≠ 0 := by
    rw [hU]
    exact div_ne_zero (neg_ne_zero.2 n1) hL5
  have hL17: h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hs0) n1
  have h1b: 1+b ≠ 0 := fun e => by
    have := hL15
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have hL7: 1+h ≠ 0 := fun e => by
    have := hL16
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have hL67: D b = -(u 2 / u 3)*subringIdentity D (u 2 / u 3) := by
    have e: b = -(u 2 / u 3) - 1 := by
      rw [hb]
      field_simp
      linear_combination hsum
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold subringIdentity
    field_simp
  have hL64: D h = -(u 0 / u 1)*subringIdentity D (u 0 / u 1) := by
    have e: h = -(u 0 / u 1) - 1 := by
      rw [hH]
      field_simp
      ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold subringIdentity
    field_simp
  have hUo: subringIdentity D U = subringIdentity D (u 1 / u 3) := by
    simp only [subringIdentity, hU, neg_div, map_neg, div_neg, neg_neg]
  have hL182: ∀ g k: F, g ≠ 0 → k ≠ 0 → subringIdentity D (g / k) = subringIdentity D g - subringIdentity D k := by
    intro g k hg hk
    simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hL145: subringIdentity D h - subringIdentity D b = -subringIdentity D (u 1 / u 3) := by
    have e: h = b / U := by
      rw [hH, hb, hU]
      field_simp
    rw [e, hL182 b U hL6 hL8, hUo]
    ring
  have hL131: natDegreeIdentity D δ q b h - jjImpl D δ b h^2 =
      q b / b^2*subringIdentity D h^2+q h / h^2*subringIdentity D b^2+subringIdentity D b*subringIdentity D h := by
    unfold natDegreeIdentity
    ring
  have hL189: subringIdentity D b = -(u 2 / u 3)*subringIdentity D (u 2 / u 3) / b := by
    rw [show subringIdentity D b = D b / b from rfl, hL67]
  have hL158: subringIdentity D h = -(u 0 / u 1)*subringIdentity D (u 0 / u 1) / h := by
    rw [show subringIdentity D h = D h / h from rfl, hL64]
  rw [hL131, hL145, hUo, hL189, hL158]
  have hL105: w (u 2 / u 0) ≤ 1 := by
    rw [map_div₀, hL57]
    exact (div_le_one₀ (hpos n0)).2 hL66
  have hp: ∀ i j, Arithmetic.LevelSeven.pp D w u i j = w (u i*u j*subringIdentity D (u i / u j)^7 / u 0^2) := by
    intro i j
    unfold Arithmetic.LevelSeven.pp
    rw [← h0, map_div₀, map_pow]
  have hL49: w (u 0*u 1*subringIdentity D (u 0 / u 1)^7 / u 0^2) ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    rw [← hp]
    exact le_max_left _ _
  have hL26: w (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 0^2) ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    rw [← hp]
    exact le_max_right _ _
  have hL55: w (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 0^2) ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u := by
    rw [← hp]
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have hL31 := hL49.trans_lt hL41
  have hL94 := hL26.trans_lt hL41
  have hL44: 0 < Arithmetic.LevelSeven.maxWronskianRatio D w u := lt_of_le_of_lt zero_le hL41
  have hL37: (Arithmetic.LevelSeven.pairedWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)^7 < Arithmetic.LevelSeven.dEqAdd D w δ u := by
    have hle: (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
      rw [hL0]
      exact le_max_of_le_left (le_max_left _ _)
    rcases eq_or_ne (Arithmetic.LevelSeven.pairedWronskianRatio D w u) 0 with e | e
    · rw [e, mul_zero, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · exact lt_of_lt_of_le (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hL41 (zero_lt_iff.2 e))
        zero_le (by norm_num)) hle
  have hL2: smallerPairValuationRatio w u = w (u 3) / w (u 0) := by
    unfold smallerPairValuationRatio
    rw [h1, ← h0, max_self, hL57, max_self, min_eq_right hL66]
  obtain ⟨hL9, w841292⟩ : ∃ hL9: F, hL9 = ((u 0+u 1) / u 0)^7 / (u 3 / u 0)^5 := ⟨_, rfl⟩
  have hz2: (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.maxWronskianRatio D w u*w hL9)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
    have hle: ((w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5)^7 ≤
        Arithmetic.LevelSeven.dEqAdd D w δ u := by
      rw [hL0]
      exact le_max_of_le_left (le_max_right _ _)
    have e: (w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5 =
        Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.maxWronskianRatio D w u*w hL9 := by
      rw [hL2, ← h0, w841292, sq]
      simp only [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
      ac_rfl
    rwa [e] at hle
  have hK1: w hL9 ≤ 1 := by
    rw [w841292, show ((u 0+u 1) / u 0)^7 / (u 3 / u 0)^5 =
      ((u 0+u 1) / u 3)^5*((u 0+u 1) / u 0)^2 by field_simp, map_mul, map_pow,
      map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le hL52.le) (pow_le_one₀ zero_le hL46.le)
  have hK0: 0 < w hL9 := by
    rw [w841292]
    exact hpos (div_ne_zero (pow_ne_zero _ (div_ne_zero hs0 n0))
      (pow_ne_zero _ (div_ne_zero hL5 n0)))
  suffices hS: isUnitIffEval w u ((-(u 2 / u 3)*subringIdentity D (u 2 / u 3)*subringIdentity D (u 0 / u 1)*(1+b)⁻¹^2
      + -(2*b*subringIdentity D (u 0 / u 1)*subringIdentity D (u 1 / u 3))*(1+b)⁻¹^2
      + -(b*subringIdentity D (u 0 / u 1)^2)*(1+b)⁻¹^2
      + q b*(u 0 / u 1)^2*subringIdentity D (u 0 / u 1)^2*(1+h)⁻¹^2*(1+b)⁻¹^2
      + q h*(u 2 / u 3)^2*subringIdentity D (u 2 / u 3)^2*(1+h)⁻¹^2*(1+b)⁻¹^2
      + b*h*(u 2 / u 3)*(u 0 / u 1)*subringIdentity D (u 2 / u 3)*subringIdentity D (u 0 / u 1)*(1+h)⁻¹^2
        * (1+b)⁻¹^2
      + b*h*(u 2 / u 3)*subringIdentity D (u 2 / u 3)*subringIdentity D (u 1 / u 3)*(1+h)⁻¹^2
        * (1+b)⁻¹^2) / u 0) < Arithmetic.LevelSeven.dEqAdd D w δ u by
    convert hS using 3
    field_simp
    ring
  generalize (1+b)⁻¹ = w246440 at hL15 ⊢
  generalize (1+h)⁻¹ = ch at hL16 ⊢
  generalize subringIdentity D (u 0 / u 1) = w191182 at hL49 hL31 ⊢
  generalize subringIdentity D (u 2 / u 3) = w419661 at hL26 hL94 ⊢
  generalize subringIdentity D (u 1 / u 3) = w955852 at hL55 ⊢
  subst hb hH
  refine w208818 w u _ _ _ (w208818 w u _ _ _ (w208818 w u _ _ _
    (w208818 w u _ _ _ (w208818 w u _ _ _
      (w208818 w u _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine w182804 w u _ _ _ (w415113 w _
      (-((u 2 / u 3)^7*w246440^14*(u 1 / u 0)*(u 2 / u 0)*(u 3 / u 0)))
      (u 0*u 1*w191182^7 / u 0^2*(u 2*u 3*w419661^7 / u 0^2)) _ ?_ ?_ ?_) hL37
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hL21, hL15, hL100, one_pow, one_mul, mul_one]
      exact mul_le_one' hL105 hL72
    · rw [map_mul]
      exact mul_le_mul' hL49 hL26
  · refine w058436 w u _ _ _ (w885562 w _
      (-(2^7*w246440^14*(u 2 / u 3)^2*(u 3 / u 0)))
      (u 0*u 1*w191182^7 / u 0^2*(u 1*u 3*w955852^7 / u 0^2)) hL9 _ ?_ ?_ ?_ hK0) hz2
    · rw [w841292]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hL21, hL15, one_pow, mul_one]
      exact mul_le_one' (pow_le_one₀ zero_le w187560) hL72
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hL55) (mul_lt_mul_of_pos_right hL31 hL44)
  · refine w058436 w u _ _ _ (w885562 w _
      (-(w246440^14*(u 2 / u 3)^2*(u 3 / u 0)^2))
      (u 0*u 1*w191182^7 / u 0^2*(u 0*u 1*w191182^7 / u 0^2)) hL9 _ ?_ ?_ ?_ hK0) hz2
    · rw [w841292]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hL21, hL15, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le hL72
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hL31.le) (mul_lt_mul_of_pos_right hL31 hL44)
  · refine w058436 w u _ _ _ (lt_of_le_of_lt (w504103 w q hF.bound _ ((u 0+u 1) / u 3)
      ((u 0 / u 1)^14*w191182^14*ch^14*w246440^14*(u 0*u 1*u 2*u 3)^2 / u 0^8) ?_)
      (w885562 w _ ((u 0 / u 1)^14*ch^14*w246440^14*(u 2 / u 3)^2*hL9)
      (u 0*u 1*w191182^7 / u 0^2*(u 0*u 1*w191182^7 / u 0^2)) hL9 _ ?_ ?_ ?_ hK0)) hz2
    · ring
    · rw [w841292]
      field_simp
    · simp only [map_mul, map_pow, hL43, hL21, hL15, hL16, one_pow, one_mul]
      exact hK1
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hL31.le) (mul_lt_mul_of_pos_right hL31 hL44)
  · refine w182804 w u _ _ _ (le_trans (w504103 w q hF.bound _ (-(u 0+u 1) / u 1)
      ((u 2 / u 3)^14*w419661^14*ch^14*w246440^14*(u 0*u 1*u 2*u 3)^2 / u 0^8) ?_)
      (w415113 w _ ((u 2 / u 3)^14*ch^14*w246440^14*((u 0+u 1) / u 0)^14
        * (u 0 / u 1)^12)
      (u 2*u 3*w419661^7 / u 0^2*(u 2*u 3*w419661^7 / u 0^2)) _ ?_ ?_ ?_)) hL37
    · ring
    · field_simp
    · simp only [map_mul, map_pow, hL43, hL21, hL15, hL16, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le hL46.le
    · rw [map_mul]
      exact mul_le_mul' hL26 hL26
  · refine w182804 w u _ _ _ (w415113 w _
      (-((u 2 / u 3)^8*(u 0 / u 1)^13*ch^14*w246440^14*((u 0+u 1) / u 3)^5
        * ((u 0+u 1) / u 0)^9))
      (u 0*u 1*w191182^7 / u 0^2*(u 2*u 3*w419661^7 / u 0^2)) _ ?_ ?_ ?_) hL37
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hL43, hL21, hL15, hL16, one_pow, one_mul]
      exact mul_le_one' (pow_le_one₀ zero_le hL52.le) (pow_le_one₀ zero_le hL46.le)
    · rw [map_mul]
      exact mul_le_mul' hL49 hL26
  · refine w058436 w u _ _ _ (w885562 w _
      (-((u 2 / u 3)^8*(u 0 / u 1)^6*ch^14*w246440^14*((u 0+u 1) / u 3)
        * ((u 0+u 1) / u 0)^6))
      (u 2*u 3*w419661^7 / u 0^2*(u 1*u 3*w955852^7 / u 0^2)) hL9 _ ?_ ?_ ?_ hK0) hz2
    · rw [w841292]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, hL43, hL21, hL15, hL16, one_pow, one_mul]
      exact mul_le_one' hL52.le (pow_le_one₀ zero_le hL46.le)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hL55) (mul_lt_mul_of_pos_right hL94 hL44)
theorem w766640 {F: Type} [Field F] (w: Valuation F Γ) (h2: w 2 < 1) (c x R: Γ)
    (hR: R ≠ 0) (hx: (c*x^14)^7 ≤ R): (c*(w 2*x^2)^7)^7 < R := by
  have e: (c*(w 2*x^2)^7)^7 = w 2^49*(c*x^14)^7 := by
    rw [mul_pow (w 2), ← pow_mul, mul_left_comm, mul_pow (w 2^7), ← pow_mul]
  rw [e]
  by_cases hy: (c*x^14)^7 = 0
  · rw [hy, mul_zero]
    exact zero_lt_iff.2 hR
  · exact lt_of_lt_of_le
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hy) (pow_lt_one₀ zero_le h2 (by norm_num))) hx
theorem w597084 {F: Type} [Field F] (w: Valuation F Γ) (a x y z: F) (m: Γ)
    (e: a = x+y+z) (hx: w x ≤ m) (hy: w y ≤ m) (hz: w z ≤ m): w a ≤ m := by
  rw [e]
  exact w.map_add_le (w.map_add_le hx hy) hz
theorem w341410 {F: Type} [Field F] (w: Valuation F Γ) (X Y Z: F) (n: ℕ)
    (hL0: w Z = 1) (e: X = Y*Z^n): w X = w Y := by
  rw [e, map_mul, map_pow, hL0, one_pow, mul_one]
theorem w812663 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ: F → F)
    (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hN: CondSuccCondition D w u) (h0: w (u 0) = maxCoordinateValuation w u)
    (h1: w (u 1) = maxCoordinateValuation w u)
    (hL0: Arithmetic.LevelSeven.dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) (hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0)
    (b U h: F) (hb: b = (u 0+u 1) / u 3) (hU: U = -u 1 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    (w ((∏ i, u i)^2 / u 0^8) *
      (w 2*w b^2*max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (jjImpl D δ b (1+h))) (w (subringIdentity D b))))^2)^7)^7 <
      Arithmetic.LevelSeven.dEqAdd D w δ u := by
  obtain ⟨hmul, hanti, hL124, hshift, -⟩ := w403727 D w δ hA
  have hN' := hN
  obtain ⟨hnn, w213027, w302605⟩ := hN'
  have hu0: u 0 ≠ 0 := hu.ne 0
  have hu1: u 1 ≠ 0 := hu.ne 1
  have hu2: u 2 ≠ 0 := hu.ne 2
  have hu3: u 3 ≠ 0 := hu.ne 3
  have hs: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hpos: ∀ x: F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23: w (u 2) = w (u 3) := by
    have e: u 2 = -(u 0+u 1) - u 3 := by linear_combination hsum
    rw [e, Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])]
  have hle: ∀ i, w (u i / u 0) ≤ 1 := by
    intro i
    rw [map_div₀, div_le_one₀ (hpos _ hu0), h0]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hL50: w (u 1 / u 0) = 1 := by
    rw [map_div₀, h0, h1, div_self (h0 ▸ (Valuation.ne_zero_iff w).2 hu0)]
  have h32: w (u 2 / u 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hu3)]
  have hb1: w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hpos _ hu3)]
    exact w302605
  have hL23: w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hpos _ hu1)]
    exact w213027
  have hL32: b ≠ 0 := by rw [hb]; exact div_ne_zero hs hu3
  have hUne: U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have hL47: h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hs) hu1
  have hL27: 1+h = -(u 0 / u 1) := by rw [hH]; field_simp; try ring
  have hL7: 1+h ≠ 0 := by rw [hL27]; exact neg_ne_zero.2 (div_ne_zero hu0 hu1)
  have hL110: b = h*U := by rw [hb, hH, hU]; field_simp; try ring
  set j := jjImpl D δ (u 1 / u 3) b with hj
  set m := max (w j) (w (subringIdentity D b)) with hm
  have hL70: jjImpl D δ b b = 0 := by simp [Arithmetic.LevelSeven.jjImpl, Arithmetic.FourTermSeventhPowers.symbol]
  have hm1: w (jjImpl D δ (-1) b) ≤ w (subringIdentity D b) := by
    rw [hanti, Valuation.map_neg]
    exact (hL124 b).2
  have hL126: w (jjImpl D δ U b) ≤ m := by
    have e: U = u 1 / u 3*(-1) := by rw [hU]; ring
    have hx := hmul (u 1 / u 3) (-1) b (div_ne_zero hu1 hu3) (by norm_num) hL32
    rw [← e] at hx
    exact w597084 w _ j (jjImpl D δ (-1) b) _ m (by ring) (le_max_left _ _)
      (hm1.trans (le_max_right _ _)) (hx.trans (le_max_right _ _))
  have hL71: w (jjImpl D δ b h) ≤ m := by
    have hx := hmul h U b hL47 hUne hL32
    rw [← hL110] at hx
    rw [hanti, Valuation.map_neg]
    refine w597084 w _ (jjImpl D δ b b) (-jjImpl D δ U b)
      (-(jjImpl D δ b b - jjImpl D δ h b - jjImpl D δ U b))
      m (by ring) (by rw [hL70, map_zero]; exact zero_le) (by rw [Valuation.map_neg]; exact hL126)
      (by rw [Valuation.map_neg]; exact hx.trans (le_max_right _ _))
  have hL143: w (jjImpl D δ b (1+h)) ≤ m := by
    have hx := hshift b h hL32 hL47 hL7
    rw [max_eq_left hL23.le, one_mul] at hx
    have e: w (jjImpl D δ b (1+h)) = w ((1+h)*jjImpl D δ b (1+h)) := by
      rw [map_mul, Valuation.map_one_add_of_lt w hL23, one_mul]
    rw [e]
    refine w597084 w _ (h*jjImpl D δ b h) ((1+h)*jjImpl D δ b (1+h) - h*jjImpl D δ b h) 0 m
      (by ring) ?_ (hx.trans (le_max_right _ _)) (by rw [map_zero]; exact zero_le)
    rw [map_mul]
    exact (mul_le_of_le_one_left' hL23.le).trans hL71
  have hL193: w (jjImpl D δ (u 0 / u 1) b) ≤ m := by
    have e: u 0 / u 1 = -1*(1+h) := by rw [hL27]; ring
    have hx := hmul (-1) (1+h) b (by norm_num) hL7 hL32
    rw [← e] at hx
    refine w597084 w _ (jjImpl D δ (-1) b) (jjImpl D δ (1+h) b) _ m (by ring)
      (hm1.trans (le_max_right _ _)) ?_ (hx.trans (le_max_right _ _))
    rw [hanti, Valuation.map_neg]
    exact hL143
  set Y := max (max (w (b*j)) (w (subringIdentity D (u 2 / u 3))))
    (max (w (b*subringIdentity D U)) (w (subringIdentity D (u 0 / u 1)))) with hY
  have hL172: b = -(u 2 / u 3) - 1 := by rw [hb]; field_simp; linear_combination hsum
  have hL141: w (b*subringIdentity D b) = w (subringIdentity D (u 2 / u 3)) := by
    have e1: b*subringIdentity D b = -D (u 2 / u 3) := by
      unfold Arithmetic.LevelSeven.subringIdentity
      rw [mul_div_cancel₀ _ hL32]
      rw [hL172, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero]
    have e2: subringIdentity D (u 2 / u 3)*(u 2 / u 3) = D (u 2 / u 3) := by
      unfold Arithmetic.LevelSeven.subringIdentity
      field_simp
    rw [e1, Valuation.map_neg, ← e2, map_mul, h32, mul_one]
  have hL68: ∀ x, x ≤ m → w b*x ≤ Y := by
    intro x hx
    refine (mul_le_mul_right hx (w b)).trans ?_
    rw [hm, Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b)), ← map_mul, ← map_mul,
      hL141]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have hL149: w b*w (subringIdentity D U) ≤ Y := by
    rw [← map_mul]
    exact le_max_of_le_right (le_max_left _ _)
  have hL117: w b*w (subringIdentity D (u 0 / u 1)) ≤ Y :=
    (mul_le_of_le_one_left' hb1.le).trans (le_max_of_le_right (le_max_right _ _))
  have hL127: w b*w (subringIdentity D (-1: F)) ≤ Y := by
    have: subringIdentity D (-1: F) = 0 := by simp [Arithmetic.LevelSeven.subringIdentity]
    rw [this, map_zero, mul_zero]
    exact zero_le
  have hL186: ∀ x y: Γ, w b*max x y = max (w b*x) (w b*y) :=
    fun x y => Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b))
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (jjImpl D δ b (1+h))) (w (subringIdentity D b)))) with w357003
  have hM: w b*M ≤ Y := by
    rw [w357003]
    simp only [Arithmetic.LevelSeven.size, hL186, max_le_iff]
    and_intros
    all_goals first
      | exact hL68 _ ‹_›
      | exact hL149
      | exact hL117
      | exact hL127
      | exact hL68 _ (le_max_right _ _)
      | exact hL68 _ (hm1.trans (le_max_right _ _))
  set c := w ((∏ i, u i)^2 / u 0^8) with hc
  have hpp: ∀ i k, Arithmetic.LevelSeven.pp D w u i k = w (u i*u k*subringIdentity D (u i / u k)^7 / u 0^2) := by
    intro i k
    rw [Arithmetic.LevelSeven.pp, map_div₀, map_pow, h0]
  have hpn: ∀ i k, Arithmetic.LevelSeven.pp D w u i k ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u := fun i k =>
    Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (i, k))
  have hA' : (c*w (b*j)^14)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
    have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ u =
        w ((∏ i, u i)*Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ u^7*u 0^3) := by
      rw [Arithmetic.LevelSeven.maxNonnegative, ite_cond_eq_true _ _ (eq_true hN), ← h0]
      simp only [map_mul, map_pow]
    have e: c*w (b*j)^14 = Arithmetic.LevelSeven.maxNonnegative D w δ u^2 := by
      rw [hjs, hc, ← map_pow, ← map_mul, ← map_pow]
      refine w341410 w _ _ (u 1 / u 0) 14 hL50 ?_
      rw [Arithmetic.LevelSeven.nonnegativeMaxNonnegative, ← hb, ← hj, hb]
      field_simp
      try ring
    rw [e, ← pow_mul, hL0, Arithmetic.LevelSeven.maxNonnegative_2]
    exact le_max_of_le_right (le_max_right _ _)
  have hB' : (c*w (subringIdentity D (u 2 / u 3))^14)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
    have e: c*w (subringIdentity D (u 2 / u 3))^14 = Arithmetic.LevelSeven.pp D w u 2 3^2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      refine w341410 w _ _ (u 1 / u 0) 2 hL50 ?_
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    have hp: Arithmetic.LevelSeven.pp D w u 2 3^2 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have hL36: Arithmetic.LevelSeven.pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
      rw [sq]
      exact mul_le_mul' (hL36.trans hnn.le) hL36
    rw [e, hL0, Arithmetic.LevelSeven.maxNonnegative_2]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' hp 7))
  have hD' : (c*w (subringIdentity D (u 0 / u 1))^14)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
    have e: c*w (subringIdentity D (u 0 / u 1))^14 ≤ Arithmetic.LevelSeven.pp D w u 0 1^2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      have e' : (∏ i, u i)^2 / u 0^8*subringIdentity D (u 0 / u 1)^14 =
          (u 0*u 1*subringIdentity D (u 0 / u 1)^7 / u 0^2)^2 *
            ((u 2 / u 0)^2*(u 3 / u 0)^2) := by
        rw [Fin.prod_univ_four]
        field_simp
        try ring
      rw [e', map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' (hle 3) 2)).trans (pow_le_one' (hle 2) 2)
    have hp: Arithmetic.LevelSeven.pp D w u 0 1^2 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      have hL36: Arithmetic.LevelSeven.pp D w u 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_left _ _
      rw [sq]
      exact mul_le_mul' (hL36.trans hnn.le) hL36
    rw [hL0, Arithmetic.LevelSeven.maxNonnegative_2]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' (e.trans hp) 7))
  have hL2: smallerPairValuationRatio w u = w (u 3 / u 0) := by
    have hmax: max (w (u 0)) (w (u 1)) = maxCoordinateValuation w u := by rw [h0, h1, max_self]
    have hL109: w (u 3) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
    rw [Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio, hmax, h23, max_self, min_eq_right hL109, map_div₀, h0]
  have hC' : (c*w (b*subringIdentity D U)^14)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
    have hL184: subringIdentity D U = subringIdentity D (u 1 / u 3) := by
      rw [hU, neg_div]
      unfold Arithmetic.LevelSeven.subringIdentity
      rw [Derivation.map_neg, neg_div_neg_eq]
    have e1: c*w (b*subringIdentity D U)^14 ≤ w (((u 0+u 1) / u 0)^7 *
        (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 0^2)^2 / (u 3 / u 0)^5) := by
      rw [hc, ← map_pow, ← map_mul, hL184]
      have e' : (∏ i, u i)^2 / u 0^8*(b*subringIdentity D (u 1 / u 3))^14 =
          ((u 0+u 1) / u 0)^7*(u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 0^2)^2 /
            (u 3 / u 0)^5*((u 2 / u 3)^2*b^7) := by
        rw [Fin.prod_univ_four, hb]
        field_simp
        try ring
      rw [e', map_mul w _ ((u 2 / u 3)^2*b^7), map_mul w ((u 2 / u 3)^2),
        map_pow w (u 2 / u 3),
        h32, one_pow, one_mul, map_pow w b]
      exact mul_le_of_le_one_right' (pow_le_one' hb1.le 7)
    have e2: w (((u 0+u 1) / u 0)^7*(u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 0^2)^2 /
        (u 3 / u 0)^5) ≤
          (w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, ← hpp, hL2, map_div₀ w (u 0+u 1),
        h0]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hpn 1 3) 2) _) _
    rw [hL0, Arithmetic.LevelSeven.maxNonnegative_2]
    exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' (e1.trans e2) 7))
  have hlt: ∀ x y: Γ, (c*(w 2*x^2)^7)^7 < Arithmetic.LevelSeven.dEqAdd D w δ u →
      (c*(w 2*y^2)^7)^7 < Arithmetic.LevelSeven.dEqAdd D w δ u →
      (c*(w 2*max x y^2)^7)^7 < Arithmetic.LevelSeven.dEqAdd D w δ u := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hy
    · rw [max_eq_left hxy]; exact hx
  calc (c*(w 2*w b^2*M^2)^7)^7 = (c*(w 2*(w b*M)^2)^7)^7 := by
        rw [mul_pow (w b) M, ← mul_assoc]
    _ ≤ (c*(w 2*Y^2)^7)^7 :=
        pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
          (mul_le_mul_right (pow_le_pow_left' hM 2) _) 7) _) 7
    _ < Arithmetic.LevelSeven.dEqAdd D w δ u := by
      rw [hY]
      exact hlt _ _ (hlt _ _ (w766640 w h2 c _ _ hR hA') (w766640 w h2 c _ _ hR hB'))
        (hlt _ _ (w766640 w h2 c _ _ hR hC') (w766640 w h2 c _ _ hR hD'))
theorem w384419 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w948743 {K F: Type} [Field K] [Field F] [Algebra K F]
    (D: Derivation K F F) (δ q: F → F) (g h: F): natDegreeIdentity D δ q g h = natDegreeIdentity D δ q h g := by
  unfold natDegreeIdentity jjImpl symbol
  ring
theorem w565605 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (g h: F): w (jjImpl D δ g h) = w (jjImpl D δ h g) := by
  rw [show jjImpl D δ g h = -jjImpl D δ h g by unfold jjImpl symbol; ring, Valuation.map_neg]
theorem w985269 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hL: v602443)
    (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u) (hL3: w (u 0+u 1) < maxCoordinateValuation w u)
    (U B h: F) (hU: U = -u 1 / u 3) (hB: B = -u 2 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    w (prodMemF D δ q (u ∘ swap 0 1) - prodMemF D δ q u - subringIdentity D (u 2 / u 3)^2
        - (h^2*(natDegreeIdentity D δ q B h - jjImpl D δ B h^2)+h*subringIdentity D B*(subringIdentity D h - subringIdentity D B)) / (1+h)^2
        - h^2*jjImpl D δ B h^2 / (1+h)^2) ≤
      w 2*max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (jjImpl D δ B (1+h))) (w (subringIdentity D B))))^2 := by
  have hL' := hL K F D u hu w δ q h2 hA hF
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hoff: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hUne: U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have hL56: B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 hu2) hu3
  have hL47: h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hoff) hu1
  have hL84: u 0 / u 1 ≠ 0 := div_ne_zero hu0 hu1
  have hL7: 1+h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have hL103: 1+h ≠ 0 := by rw [hL7]; exact neg_ne_zero.2 hL84
  have hA1: u 0 / u 1 = -1*(1+h) := by rw [hL7]; ring
  have hL65: -u 0 / u 3 = U*(u 0 / u 1) := by rw [hU]; field_simp
  have hw1: w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have hL14: w (1+h) = 1 := by
    rw [hL7, Valuation.map_neg, Valuation.map_div, h0, ← h1, div_self hw1]
  have hL12: w h ≤ 1 := by
    rw [hH, Valuation.map_div, Valuation.map_neg]
    exact div_le_one_of_le₀ (hL3.trans_eq h1.symm).le zero_le
  have hom: subringIdentity D (u 2 / u 3) = subringIdentity D B := by rw [hB, neg_div, w384419]
  have hL99: subringIdentity D (1+h) = subringIdentity D (u 0 / u 1) := by rw [hL7, w384419]
  have hL113: prodMemF D δ q (u ∘ swap 0 1) = natDegreeIdentity D δ q (-u 0 / u 3) B := by
    rw [hB]; unfold prodMemF; simp [Equiv.swap_apply_def]
  have hL132: prodMemF D δ q u = natDegreeIdentity D δ q U B := by rw [hU, hB]; rfl
  obtain ⟨e1, -, -, -⟩ := hL' U B (u 0 / u 1) hUne hL56 hL84
  obtain ⟨e2, w694113, -, -⟩ := hL' (-1) B (1+h) (neg_ne_zero.2 one_ne_zero) hL56 hL103
  obtain ⟨-, -, -, hL39⟩ := hL' B h 1 hL56 hL47 one_ne_zero
  have hL140 := hL39 hL12 hL14
  set M := max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
    (max (size D w δ (-1) B) (max (w (jjImpl D δ B (1+h))) (w (subringIdentity D B)))) with hM
  have hMU: size D w δ U B ≤ M := le_max_of_le_left (le_max_left _ _)
  have hL74: size D w δ (u 0 / u 1) B ≤ M := le_max_of_le_left (le_max_right _ _)
  have hL137: size D w δ (-1) B ≤ M := le_max_of_le_right (le_max_left _ _)
  have hL91: w (jjImpl D δ B (1+h)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hL38: w (subringIdentity D B) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hL106: size D w δ (1+h) B ≤ M := by
    have hL111: w (subringIdentity D (u 0 / u 1)) ≤ M :=
      le_trans (by unfold size; exact le_max_of_le_right (le_max_left _ _)) hL74
    unfold size
    rw [w565605, hL99]
    exact max_le hL91 (max_le hL111 hL38)
  have w747348: w (natDegreeIdentity D δ q (U*(u 0 / u 1)) B - natDegreeIdentity D δ q U B - natDegreeIdentity D δ q (u 0 / u 1) B) ≤
      w 2*M^2 :=
    e1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMU hL74) 2))
  have hL153: w (natDegreeIdentity D δ q (-1*(1+h)) B - natDegreeIdentity D δ q (-1) B - natDegreeIdentity D δ q (1+h) B) ≤
      w 2*M^2 :=
    e2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hL137 hL106) 2))
  have hL138: w (natDegreeIdentity D δ q (-1) B - subringIdentity D B^2) ≤ w 2*M^2 :=
    w694113.trans (mul_le_mul' le_rfl (pow_le_pow_left' hL38 2))
  have hL171: w (((1+h)^2*natDegreeIdentity D δ q B (1+h) - h^2*natDegreeIdentity D δ q B h
      - h*subringIdentity D B*(subringIdentity D h - subringIdentity D B)) / (1+h)^2) ≤ w 2*M^2 := by
    rw [Valuation.map_div, map_pow, hL14, one_pow, div_one]
    refine hL140.trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul' le_rfl (mul_le_mul' (max_le hL91 hL38) hL38)
  have hc: (1+h)^2*natDegreeIdentity D δ q B (1+h) / (1+h)^2 = natDegreeIdentity D δ q B (1+h) := by
    field_simp
  rw [hL113, hL65, hL132, hom]
  refine le_trans (le_of_eq (congrArg w ?_))
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w w747348 hL153) hL138) hL171)
  rw [← hA1, w948743 D δ q (1+h) B]
  linear_combination (-1: F)*hc
theorem w436050 (a b c z: Γ) (hab: a ≤ c*b) (hc: c < 1) (hb: b^7 ≤ z) (hz: z ≠ 0) :
    a^7 < z := by
  by_cases hL6: b = 0
  · have ha: a = 0 := le_antisymm (by simpa [hL6] using hab) zero_le
    rw [ha, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hz
  · have hlt: a < b := lt_of_le_of_lt hab (mul_lt_of_lt_one_left (zero_lt_iff.2 hL6) hc)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hb
theorem w387480 {F: Type} [Field F] (w: Valuation F Γ) (x y: F) (hy: y ≠ 0)
    (h: w x ≤ w y): w (x / y) ≤ 1 := by
  rw [map_div₀]
  by_contra hc
  have hc' := not_le.1 hc
  have hy' : 0 < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  have := mul_lt_mul_of_pos_right hc' hy'
  rw [one_mul, div_mul_cancel₀ _ hy'.ne'] at this
  exact absurd h (not_le.2 this)
theorem w251159 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (a b c: F) (ha: a ≠ 0) (hb: b ≠ 0)
    (hc: c ≠ 0) (hbc: b+c ≠ 0) (hB1: w (-b / c - 1) = max (w (-b / c)) 1) :
    w (jjImpl D δ (-b / c) ((-b / c - 1)*(-a / c)⁻¹)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := w403727 D w δ hA
  have hB0: -b / c ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) hc
  have hL8: -a / c ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hc
  have hL73: -b / c - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (fun e => hbc (by linear_combination -e)) hc
  have hL173: -b / c ≠ 1 := fun e => hL73 (by rw [e, sub_self])
  have hac: a / c ≠ 0 := div_ne_zero ha hc
  have hbc' : b / c ≠ 0 := div_ne_zero hb hc
  have hom: subringIdentity D (-b / c) = subringIdentity D (b / c) := by
    rw [neg_div]
    unfold subringIdentity
    rw [map_neg, neg_div_neg_eq]
  have hL30: w (subringIdentity D (-b / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
    rw [hom]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hL79: w (subringIdentity D (a / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hL130: w (jjImpl D δ (a / c) (b / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) :=
    le_max_left _ _
  have hL129: w (jjImpl D δ (-b / c - 1) (-b / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
    have hL76 := h5 (-b / c) hB0 hL173
    rw [hB1] at hL76
    have hpos: (0: Γ) < max (w (-b / c)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [h2, Valuation.map_neg]
    exact (le_of_mul_le_mul_left hL76 hpos).trans hL30
  have hL116: w (jjImpl D δ 1 (-b / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).1.trans hL30
  have hL166: w (jjImpl D δ (-1) (-b / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans hL30
  have ha4: w (jjImpl D δ (-1) (a / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans hL79
  have hL178: w (jjImpl D δ (b / c) (a / c)) ≤
      max (w (jjImpl D δ (a / c) (b / c))) (max (w (subringIdentity D (a / c))) (w (subringIdentity D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact hL130
  have e1 := (h1 (-b / c - 1) (-a / c)⁻¹ (-b / c) hL73 (inv_ne_zero hL8) hB0).trans hL30
  have e2 := (h1 (-a / c)⁻¹ (-a / c) (-b / c) (inv_ne_zero hL8) hL8 hB0).trans hL30
  have w694113 := (h1 (-1) (a / c) (-b / c) (by norm_num) hac hB0).trans hL30
  have hL39 := (h1 (-1) (b / c) (a / c) (by norm_num) hbc' hac).trans hL79
  rw [inv_mul_cancel₀ hL8] at e2
  rw [show -1*(a / c) = -a / c by ring] at w694113
  rw [show -1*(b / c) = -b / c by ring] at hL39
  have key: jjImpl D δ (-b / c) ((-b / c - 1)*(-a / c)⁻¹) =
      -((jjImpl D δ ((-b / c - 1)*(-a / c)⁻¹) (-b / c) - jjImpl D δ (-b / c - 1) (-b / c)
          - jjImpl D δ (-a / c)⁻¹ (-b / c))+jjImpl D δ (-b / c - 1) (-b / c)
        + (jjImpl D δ 1 (-b / c) - (jjImpl D δ 1 (-b / c) - jjImpl D δ (-a / c)⁻¹ (-b / c)
            - jjImpl D δ (-a / c) (-b / c))
          - ((jjImpl D δ (-a / c) (-b / c) - jjImpl D δ (-1) (-b / c) - jjImpl D δ (a / c) (-b / c))
            + jjImpl D δ (-1) (-b / c)
            - ((jjImpl D δ (-b / c) (a / c) - jjImpl D δ (-1) (a / c) - jjImpl D δ (b / c) (a / c))
              + jjImpl D δ (-1) (a / c)+jjImpl D δ (b / c) (a / c))))) := by
    rw [h2 (-b / c) ((-b / c - 1)*(-a / c)⁻¹), h2 (a / c) (-b / c)]
    ring
  rw [key, Valuation.map_neg]
  exact w.map_add_le (w.map_add_le e1 hL129) (w.map_sub_le (w.map_sub_le hL116 e2)
    (w.map_sub_le (w.map_add_le w694113 hL166) (w.map_add_le (w.map_add_le hL39 ha4) hL178)))
theorem w995499 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ: F → F)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hn: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) (hN: ¬ CondSuccCondition D w u)
    (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u) (h2' : w (u 2) < maxCoordinateValuation w u)
    (hL4: w (u 3) < maxCoordinateValuation w u) (hL2: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u)
    (hL0: Arithmetic.LevelSeven.dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) (hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0)
    (U B h: F) (hU: U = -u 1 / u 3) (hB: B = -u 2 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    isUnitIffEval w u (h^2*jjImpl D δ B h^2 / (1+h)^2 / u 0) < Arithmetic.LevelSeven.dEqAdd D w δ u := by
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hsum: u 0+u 1+u 2+u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hL3: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL54: maxCoordinateValuation w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 hu0
  have hm: max (w (u 2)) (w (u 3)) < maxCoordinateValuation w u := max_lt h2' hL4
  have hsN: smallerPairValuationRatio w u*maxCoordinateValuation w u = max (w (u 2)) (w (u 3)) := by
    unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
    rw [h0, h1, max_self, min_eq_right hm.le, div_mul_cancel₀ _ hL54]
  have hL12: w h = smallerPairValuationRatio w u := by
    rw [hH, map_div₀, Valuation.map_neg, hL2, h1, mul_div_cancel_right₀ _ hL54]
  have hL17: h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hL3) hu1
  have hs1: w h < 1 := by
    rw [hL12]
    by_contra hc
    have := mul_le_mul' (not_lt.1 hc) (le_refl (maxCoordinateValuation w u))
    rw [one_mul, hsN] at this
    exact absurd hm (not_lt.2 this)
  have hL7: w (1+h) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hs1), map_one]
  have hL86: B - 1 = (u 0+u 1) / u 3 := by
    rw [hB, div_sub_one hu3]
    congr 1
    linear_combination -hsum
  have hB1: w (B - 1) = max (w B) 1 := by
    have hL10: w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
    apply mul_right_cancel₀ hL10
    rw [hL86, map_div₀, div_mul_cancel₀ _ hL10, hL2, hsN, ← max_mul_mul_right, one_mul, hB,
      map_div₀, Valuation.map_neg, div_mul_cancel₀ _ hL10]
  have hL160: h = (B - 1)*U⁻¹ := by
    rw [hL86, hH, hU, inv_div]
    field_simp
  have hL157: w (jjImpl D δ B h) ≤ max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) := by
    have := w251159 D w δ hA (u 1) (u 2) (u 3) hu1 hu2 hu3 (hu.off 2 3 (by decide))
      (by rw [← hB]; exact hB1)
    rw [hL160, hB, hU]
    exact this
  rw [hL0]
  have hL58: Arithmetic.LevelSeven.maxNonnegative_2 D w δ u ≠ 0 := hL0 ▸ hR
  have hjs: Arithmetic.LevelSeven.maxNonnegative D w δ u = Arithmetic.LevelSeven.matrixIdentityEqToP D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative
    simp only [hN, h0, ↓reduceIte]
  have hzJ: (Arithmetic.LevelSeven.matrixIdentityEqToP D w δ u^2)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    rw [← pow_mul, ← hjs]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hL37: (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs0: smallerPairValuationRatio w u ≠ 0 := by
    rw [← hL12]
    exact (Valuation.ne_zero_iff w).2 hL17
  have hz2: (w h^2*Arithmetic.LevelSeven.maxWronskianRatio D w u^2)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    have e: (w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5 =
        w h^2*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 := by
      rw [hL2, mul_div_cancel_right₀ _ hL54, hL12,
        show smallerPairValuationRatio w u^7 = smallerPairValuationRatio w u^2*smallerPairValuationRatio w u^5 by rw [← pow_add],
        mul_right_comm (smallerPairValuationRatio w u^2), mul_div_cancel_right₀ _ (pow_ne_zero 5 hs0)]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    rw [e]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hL42: isUnitIffEval w u (h^2*jjImpl D δ B h^2 / (1+h)^2 / u 0) =
      (w ((u 0*u 1*u 2*u 3)^2 / u 0^8)*(w h^2*w (jjImpl D δ B h)^2)^7)^7 := by
    unfold isUnitIffEval
    rw [Fin.prod_univ_four]
    congr 1
    rw [show (u 0*u 1*u 2*u 3)^2*(h^2*jjImpl D δ B h^2 / (1+h)^2 / u 0)^7 / u 0 =
      (u 0*u 1*u 2*u 3)^2 / u 0^8*(h^2*jjImpl D δ B h^2 / (1+h)^2)^7 by ring,
      map_mul]
    congr 1
    simp only [map_pow, map_div₀, map_mul, hL7, one_pow, div_one]
  rw [hL42]
  have hle: (w ((u 0*u 1*u 2*u 3)^2 / u 0^8)*(w h^2*w (jjImpl D δ B h)^2)^7)^7 ≤
      (w ((u 0*u 1*u 2*u 3)^2 / u 0^8) *
        (w h^2*max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
        (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))))^2)^7)^7 :=
    pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' hL157 2)) 7)) 7
  refine lt_of_le_of_lt hle ?_
  have key: ∀ z: F, w ((u 0*u 1*u 2*u 3)^2 / u 0^8)*(w h^2*w z^2)^7 =
      w ((u 0*u 1*u 2*u 3)^2 / u 0^8*(h^2*z^2)^7) := by
    intro z
    simp only [map_mul, map_pow]
  have hL13: (w ((u 0*u 1*u 2*u 3)^2 / u 0^8) *
      (w h^2*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^2)^7)^7 < Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    rw [key]
    refine w436050 _ (Arithmetic.LevelSeven.matrixIdentityEqToP D w δ u^2) (w h^14) _ (le_of_eq ?_)
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hzJ hL58
    have hk: Arithmetic.LevelSeven.matrixIdentityEqToP D w δ u =
        w (u 0*u 1*u 2*u 3*jjImpl D δ (u 1 / u 3) (u 2 / u 3)^7 / u 0^4) := by
      unfold Arithmetic.LevelSeven.matrixIdentityEqToP
      rw [Fin.prod_univ_four, map_div₀ w _ (u 0^4), map_pow w (u 0), h0]
    rw [hk, show (u 0*u 1*u 2*u 3)^2 / u 0^8 *
        (h^2*jjImpl D δ (u 1 / u 3) (u 2 / u 3)^2)^7 =
        h^14*(u 0*u 1*u 2*u 3*jjImpl D δ (u 1 / u 3) (u 2 / u 3)^7 / u 0^4)^2 by
      ring]
    simp only [map_mul, map_pow]
  have h13: (w ((u 0*u 1*u 2*u 3)^2 / u 0^8) *
      (w h^2*w (subringIdentity D (u 1 / u 3))^2)^7)^7 < Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    rw [key]
    have hp: Arithmetic.LevelSeven.pp D w u 1 3 = w (u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 0^2) := by
      unfold Arithmetic.LevelSeven.pp
      rw [map_div₀ w _ (u 0^2), map_pow w (u 0), h0]
    have hpe: Arithmetic.LevelSeven.pp D w u 1 3 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u :=
      Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hL165: w (u 2 / u 0) ≤ 1 := w387480 w _ _ hu0 (by rw [h0]; exact h2'.le)
    refine w436050 _ (w h^2*Arithmetic.LevelSeven.maxWronskianRatio D w u^2) (w h^12) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hz2 hL58
    rw [show (u 0*u 1*u 2*u 3)^2 / u 0^8*(h^2*subringIdentity D (u 1 / u 3)^2)^7 =
        (u 2 / u 0)^2*h^12*(h^2*(u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 0^2)^2) by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp]
    calc w (u 2 / u 0)^2*w h^12*(w h^2*Arithmetic.LevelSeven.pp D w u 1 3^2)
        ≤ 1*w h^12*(w h^2*Arithmetic.LevelSeven.maxWronskianRatio D w u^2) :=
          mul_le_mul' (mul_le_mul' (pow_le_one₀ zero_le hL165) le_rfl)
            (mul_le_mul' le_rfl (pow_le_pow_left' hpe 2))
      _ = w h^12*(w h^2*Arithmetic.LevelSeven.maxWronskianRatio D w u^2) := by rw [one_mul]
  have h23: (w ((u 0*u 1*u 2*u 3)^2 / u 0^8) *
      (w h^2*w (subringIdentity D (u 2 / u 3))^2)^7)^7 < Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    rw [key]
    have hp: Arithmetic.LevelSeven.pp D w u 2 3 = w (u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 0^2) := by
      unfold Arithmetic.LevelSeven.pp
      rw [map_div₀ w _ (u 0^2), map_pow w (u 0), h0]
    have hpn: Arithmetic.LevelSeven.pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
    have hL50: w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hL54]
    refine w436050 _ (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u) (w h^14) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hL37 hL58
    rw [show (u 0*u 1*u 2*u 3)^2 / u 0^8*(h^2*subringIdentity D (u 2 / u 3)^2)^7 =
        (u 1 / u 0)^2*h^14*(u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 0^2)^2 by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp, hL50, one_pow, one_mul]
    exact mul_le_mul' le_rfl (by rw [sq]; exact mul_le_mul' (hpn.trans hn.le) hpn)
  rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3)))) with e | e
  · rw [e]
    exact hL13
  · rcases max_choice (w (subringIdentity D (u 1 / u 3))) (w (subringIdentity D (u 2 / u 3))) with e' | e'
    · rw [e, e']
      exact h13
    · rw [e, e']
      exact h23
theorem w715360 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x y: F): subringIdentity D (-x / y) = subringIdentity D (x / y) := by
  unfold subringIdentity
  rw [neg_div, map_neg, neg_div_neg_eq]
theorem w703642 (x y: Γ) (h: x ≤ y): x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (div_le_one₀ (zero_lt_iff.2 hy)).2 h
theorem w086576 {F: Type} [Field F] (w: Valuation F Γ) (c x y: F) (m: Γ) (hc: w c ≤ 1)
    (hx: w x ≤ m) (hy: w y ≤ m): w (c*(x*y)) ≤ m^2 := by
  rw [map_mul, map_mul]
  calc w c*(w x*w y) ≤ 1*(m*m) := mul_le_mul' hc (mul_le_mul' hx hy)
    _ = m^2 := by rw [one_mul, sq]
theorem w843730 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ q: F → F)
    (hF: BoundMaxOfFnData w δ q) (hn: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u) (hN: ¬ CondSuccCondition D w u)
    (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u) (h2' : w (u 2) < maxCoordinateValuation w u)
    (hL4: w (u 3) < maxCoordinateValuation w u) (hL2: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u)
    (hL0: Arithmetic.LevelSeven.dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) (hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0)
    (U B h: F) (hU: U = -u 1 / u 3) (hB: B = -u 2 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    isUnitIffEval w u ((h^2*(natDegreeIdentity D δ q B h - jjImpl D δ B h^2)+h*subringIdentity D B*(subringIdentity D h - subringIdentity D B))
      / (1+h)^2 / u 0) < Arithmetic.LevelSeven.dEqAdd D w δ u := by
  have hL1 := hu.ne
  have hu0 := hL1 0
  have hu1 := hL1 1
  have hu2 := hL1 2
  have hu3 := hL1 3
  have hnA: maxCoordinateValuation w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (hL1 0)
  have hL190: 0 < maxCoordinateValuation w u := zero_lt_iff.2 hnA
  have hL17: h ≠ 0 := by
    rw [hH]; exact div_ne_zero (neg_ne_zero.2 (hu.off 0 1 (by decide))) (hL1 1)
  have hB0: B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 (hL1 2)) (hL1 3)
  have hw01: w (u 0*u 1) = maxCoordinateValuation w u^2 := by rw [map_mul, h0, h1, sq]
  have hs: w h ≤ 1 := by
    rw [hH, map_div₀, Valuation.map_neg]
    exact w703642 _ _ ((w.map_add _ _).trans (max_le (h0.trans h1.symm).le le_rfl))
  have hL7: w (1+h) = 1 := by
    have e: 1+h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h0, h1, div_self hnA]
  have hL64: w (h*subringIdentity D h) = w (subringIdentity D (u 0 / u 1)) := by
    have hL187: h*subringIdentity D h = D h := by unfold subringIdentity; field_simp
    have hq: u 0 / u 1 ≠ 0 := div_ne_zero (hL1 0) (hL1 1)
    have hL133: subringIdentity D (u 0 / u 1)*(u 0 / u 1) = D (u 0 / u 1) := by unfold subringIdentity; field_simp
    have hL167: D h = -(subringIdentity D (u 0 / u 1)*(u 0 / u 1)) := by
      have e1: h = -(u 0 / u 1) - 1 := by rw [hH]; field_simp; ring
      rw [hL133, e1, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    rw [hL187, hL167, Valuation.map_neg, map_mul, map_div₀ w (u 0), h0, h1, div_self hnA, mul_one]
  have hL119: w (subringIdentity D B) = w (subringIdentity D (u 2 / u 3)) := by rw [hB, w715360]
  have hL163: w (q B / B^2) ≤ 1 := by
    rw [map_div₀, map_pow]; exact w703642 _ _ (hF.bound B)
  have hL128: w (q h / h^2*h^2) ≤ 1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hL17)]
    exact (hF.bound h).trans (pow_le_one' hs 2)
  have hL120: h^2*(natDegreeIdentity D δ q B h - jjImpl D δ B h^2)+h*subringIdentity D B*(subringIdentity D h - subringIdentity D B) =
      q B / B^2*((h*subringIdentity D h)*(h*subringIdentity D h))+(q h / h^2*h^2)*(subringIdentity D B*subringIdentity D B)
      + h*((h*subringIdentity D h)*subringIdentity D B)+1*((h*subringIdentity D h)*subringIdentity D B)
      - h*(subringIdentity D B*subringIdentity D B) := by
    unfold natDegreeIdentity; ring
  have hL33: w ((h^2*(natDegreeIdentity D δ q B h - jjImpl D δ B h^2)+h*subringIdentity D B*(subringIdentity D h - subringIdentity D B))
      / (1+h)^2) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3)))^2 := by
    rw [map_div₀, map_pow, hL7, one_pow, div_one, hL120]
    have hx: w (h*subringIdentity D h) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      rw [hL64]; exact le_max_left _ _
    have hy: w (subringIdentity D B) ≤ max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := by
      rw [hL119]; exact le_max_right _ _
    refine w.map_sub_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
    · exact w086576 w _ _ _ _ hL163 hx hx
    · exact w086576 w _ _ _ _ hL128 hy hy
    · exact w086576 w _ _ _ _ hs hx hy
    · exact w086576 w _ _ _ _ (by rw [map_one]) hx hy
    · exact w086576 w _ _ _ _ hs hy hy
  generalize (h^2*(natDegreeIdentity D δ q B h - jjImpl D δ B h^2)+h*subringIdentity D B*(subringIdentity D h - subringIdentity D B))
      / (1+h)^2 = X at hL33 ⊢
  have hL161: (∏ i, u i)^2*(X / u 0)^7 / u 0 =
      (u 2*u 3 / (u 0*u 1))^2*(u 1 / u 0)^4*X^7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hρ: w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hnA]
  have hc: w (u 2*u 3 / (u 0*u 1)) ≤ 1 := by
    rw [map_div₀]
    refine w703642 _ _ ?_
    rw [map_mul, map_mul, h0, h1]
    exact mul_le_mul' h2'.le hL4.le
  have hL101: Arithmetic.LevelSeven.pp D w u 0 1 = w (subringIdentity D (u 0 / u 1))^7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [← hw01, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have hL177: Arithmetic.LevelSeven.pp D w u 2 3 =
      w (u 2*u 3 / (u 0*u 1))*w (subringIdentity D (u 2 / u 3))^7 := by
    unfold Arithmetic.LevelSeven.pp
    rw [← hw01, ← map_div₀, ← map_pow, ← map_mul]
    congr 1
    ring
  have hY: w ((∏ i, u i)^2*(X / u 0)^7 / u 0) ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u^2 := by
    rw [hL161, map_mul, map_mul, map_pow, map_pow, map_pow, hρ, one_pow, mul_one]
    have hL169: Arithmetic.LevelSeven.pp D w u 0 1 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_left _ _
    have hL183: Arithmetic.LevelSeven.pp D w u 2 3 ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u := le_max_right _ _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' hL33 7)).trans ?_
    rcases le_total (w (subringIdentity D (u 2 / u 3))) (w (subringIdentity D (u 0 / u 1))) with hab | hab
    · rw [max_eq_left hab]
      calc w (u 2*u 3 / (u 0*u 1))^2*(w (subringIdentity D (u 0 / u 1))^2)^7
          ≤ 1*(w (subringIdentity D (u 0 / u 1))^7)^2 := by
            refine mul_le_mul' (pow_le_one' hc 2) (le_of_eq ?_)
            rw [← pow_mul, ← pow_mul]
        _ ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u^2 := by
            rw [one_mul, ← hL101]; exact pow_le_pow_left' hL169 2
    · rw [max_eq_right hab]
      calc w (u 2*u 3 / (u 0*u 1))^2*(w (subringIdentity D (u 2 / u 3))^2)^7
          = Arithmetic.LevelSeven.pp D w u 2 3^2 := by
            rw [hL177, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u^2 := pow_le_pow_left' hL183 2
  have hz: (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)^7 ≤ Arithmetic.LevelSeven.dEqAdd D w δ u := by
    rw [hL0]; unfold Arithmetic.LevelSeven.maxNonnegative_2; exact le_trans (le_max_left _ _) (le_max_left _ _)
  unfold isUnitIffEval
  refine lt_of_le_of_lt (pow_le_pow_left' hY 7) ?_
  rcases eq_or_ne (Arithmetic.LevelSeven.pairedWronskianRatio D w u) 0 with hL25 | hL25
  · rw [hL25]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact zero_lt_iff.2 hR
  · have hlt: Arithmetic.LevelSeven.pairedWronskianRatio D w u^2 < Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
      rw [sq]; exact mul_lt_mul_of_pos_right hn (zero_lt_iff.2 hL25)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hz
theorem w598186 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (w: Valuation F Γ) (δ: F → F) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (x y: F) (hx: x ≠ 0) (hy: y ≠ 0) :
    w (jjImpl D δ (-x) y) ≤ max (w (jjImpl D δ x y)) (w (subringIdentity D y)) := by
  obtain ⟨c1, c2, hL69, -, -⟩ := w403727 D w δ hA
  have e1 := c1 (-1) x y (by norm_num) hx hy
  have e2: w (jjImpl D δ (-1) y) ≤ w (subringIdentity D y) := by
    rw [c2 (-1) y, Valuation.map_neg]
    exact (hL69 y).2
  rw [neg_one_mul] at e1
  have e: jjImpl D δ (-x) y =
      (jjImpl D δ (-x) y - jjImpl D δ (-1) y - jjImpl D δ x y)+jjImpl D δ (-1) y+jjImpl D δ x y := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact e1.trans (le_max_right _ _)
  · exact e2.trans (le_max_right _ _)
  · exact le_max_left _ _
theorem w991884 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (x: F): subringIdentity D (-x) = subringIdentity D x := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]
theorem w917004 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ: F → F)
    (hA: IsHomogeneousSubalgebraCondition 2 w δ) (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u)
    (h2' : w (u 2) < maxCoordinateValuation w u) (hL4: w (u 3) < maxCoordinateValuation w u) (hL2: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u)
    (U B h: F) (hU: U = -u 1 / u 3) (hB: B = -u 2 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (jjImpl D δ B (1+h))) (w (subringIdentity D B)))) ≤
      max (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3))))
        (max (w (subringIdentity D (u 2 / u 3))) (w (subringIdentity D (u 0 / u 1)))) := by
  obtain ⟨c1, c2, hL69, w905775, hL134⟩ := w403727 D w δ hA
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have hL5 := hu.ne 3
  have hL83: u 0+u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hL192: u 2+u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hsum: u 0+u 1+u 2+u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hL24: maxCoordinateValuation w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hm: w (u 0+u 1) = max (w (u 2)) (w (u 3)) := by
    rw [hL2, Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio, h0, h1, max_self, min_eq_right (max_le h2'.le hL4.le),
      div_mul_cancel₀ _ hL24]
  have eB: B = -(u 2 / u 3) := by rw [hB, neg_div]
  have hL75: U = -(u 1 / u 3) := by rw [hU, neg_div]
  have hL29: B ≠ 0 := by rw [eB]; exact neg_ne_zero.2 (div_ne_zero w570428 hL5)
  have hL60: u 1 / u 3 ≠ 0 := div_ne_zero n1 hL5
  have hL150: u 2 / u 3 ≠ 0 := div_ne_zero w570428 hL5
  have hL97: h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hL83) n1
  have hL27: 1+h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have hL93: 1+h ≠ 0 := by rw [hL27]; exact neg_ne_zero.2 (div_ne_zero n0 n1)
  have hL16: w (1+h) = 1 := by
    rw [hL27, Valuation.map_neg, map_div₀, h0, h1, div_self hL24]
  have w132972: w h ≤ 1 := by
    have e: h = (1+h) - 1 := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_eq hL16) (le_of_eq (map_one w)))
  have hL28: w (subringIdentity D B) = w (subringIdentity D (u 2 / u 3)) := by rw [eB, w991884]
  have hL20: w (subringIdentity D U) = w (subringIdentity D (u 1 / u 3)) := by rw [hL75, w991884]
  have hL142: subringIdentity D (-1: F) = 0 := by unfold subringIdentity; simp
  have jx: w (jjImpl D δ (u 1 / u 3) B) ≤
      max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3))) := by
    rw [c2 (u 1 / u 3) B, Valuation.map_neg, eB]
    have := w598186 D w δ hA (u 2 / u 3) (u 1 / u 3) hL150 hL60
    rwa [c2 (u 2 / u 3), Valuation.map_neg] at this
  have hL61: B - 1 = (u 0+u 1) / u 3 := by
    rw [hB, eq_div_iff hL5, sub_mul, div_mul_cancel₀ _ hL5]
    linear_combination -hsum
  have hL59: B ≠ 1 := by
    intro e
    have e' : B - 1 = 0 := by rw [e, sub_self]
    rw [hL61] at e'
    exact div_ne_zero hL83 hL5 e'
  have hL10: 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hL5)
  have hmax: max (w B) 1 ≤ w (B - 1) := by
    rw [hL61, map_div₀, hm, eB, Valuation.map_neg, map_div₀]
    refine max_le ((div_le_div_iff_of_pos_right hL10).2 (le_max_left _ _)) ?_
    rw [← div_self hL10.ne']
    exact (div_le_div_iff_of_pos_right hL10).2 (le_max_right _ _)
  have hL152: w (jjImpl D δ B (B - 1)) ≤ w (subringIdentity D B) := by
    have hpos: 0 < w (B - 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 hL59))
    have := (hL134 B hL29 hL59).trans (mul_le_mul_left hmax _)
    by_contra hc
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hc) hpos))
  have hL108: w (jjImpl D δ h B) ≤ max (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (w (subringIdentity D (u 1 / u 3)))) (w (subringIdentity D (u 2 / u 3))) := by
    have hL107: h*(u 1 / u 3) = -(B - 1) := by
      rw [hH, hL61]
      field_simp
    have d1 := c1 h (u 1 / u 3) B hL97 hL60 hL29
    rw [hL107] at d1
    have a1: w (jjImpl D δ (-(B - 1)) B) ≤ w (subringIdentity D B) := by
      refine (w598186 D w δ hA (B - 1) B (sub_ne_zero.2 hL59) hL29).trans (max_le ?_ le_rfl)
      rw [c2, Valuation.map_neg]
      exact hL152
    have e: jjImpl D δ h B = jjImpl D δ (-(B - 1)) B - jjImpl D δ (u 1 / u 3) B -
        (jjImpl D δ (-(B - 1)) B - jjImpl D δ h B - jjImpl D δ (u 1 / u 3) B) := by ring
    rw [e, ← hL28]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact a1.trans (le_max_right _ _)
    · exact jx.trans (le_max_left _ _)
    · exact d1.trans (le_max_right _ _)
  have hL92: w (jjImpl D δ B (1+h)) ≤ max (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (w (subringIdentity D (u 1 / u 3)))) (w (subringIdentity D (u 2 / u 3))) := by
    have d := w905775 B h hL29 hL97 hL93
    rw [max_eq_left w132972, one_mul, hL28] at d
    have hL71: w (h*jjImpl D δ B h) ≤ w (jjImpl D δ h B) := by
      rw [map_mul, c2 B h, Valuation.map_neg]
      exact mul_le_of_le_one_left zero_le w132972
    have e: (1+h)*jjImpl D δ B (1+h) =
        ((1+h)*jjImpl D δ B (1+h) - h*jjImpl D δ B h)+h*jjImpl D δ B h := by ring
    calc w (jjImpl D δ B (1+h)) = w ((1+h)*jjImpl D δ B (1+h)) := by rw [map_mul, hL16, one_mul]
      _ ≤ _ := by
        rw [e]
        exact (w.map_add _ _).trans (max_le (d.trans (le_max_right _ _))        (hL71.trans hL108))
  have hL146: w (jjImpl D δ (u 0 / u 1) B) ≤ max (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (w (subringIdentity D (u 1 / u 3)))) (w (subringIdentity D (u 2 / u 3))) := by
    have e: u 0 / u 1 = -(1+h) := by rw [hL27, neg_neg]
    rw [e]
    refine (w598186 D w δ hA (1+h) B hL93 hL29).trans (max_le ?_ ?_)
    · rw [c2 (1+h) B, Valuation.map_neg]
      exact hL92
    · rw [hL28]
      exact le_max_right _ _
  have hL139: w (jjImpl D δ U B) ≤ max (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3)))
      (w (subringIdentity D (u 1 / u 3)))) (w (subringIdentity D (u 2 / u 3))) := by
    rw [hL75]
    refine (w598186 D w δ hA (u 1 / u 3) B hL60 hL29).trans
      (max_le (jx.trans (le_max_left _ _)) ?_)
    rw [hL28]
    exact le_max_right _ _
  have hL114: w (jjImpl D δ (-1) B) ≤ w (subringIdentity D (u 2 / u 3)) := by
    rw [c2 (-1) B, Valuation.map_neg, ← hL28]
    exact (hL69 B).2
  have up: max (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3))))
      (w (subringIdentity D (u 2 / u 3))) ≤
      max (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3))))
        (max (w (subringIdentity D (u 2 / u 3))) (w (subringIdentity D (u 0 / u 1)))) :=
    max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
  unfold size
  rw [hL28, hL20, hL142, map_zero]
  refine max_le (max_le (max_le (hL139.trans up) (max_le ?_ ?_))
      (max_le (hL146.trans up) (max_le ?_ ?_)))
    (max_le (max_le (hL114.trans ?_) (max_le zero_le ?_)) (max_le (hL92.trans up) ?_))
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]
theorem w959442 (c x T t R: Γ) (ht: t < 1) (hR: R ≠ 0) (hT: c*x^14 ≤ T)
    (hTR: T^7 ≤ R): (c*(t*x^2)^7)^7 < R := by
  have e: c*(t*x^2)^7 = t^7*(c*x^14) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
  rcases eq_or_ne T 0 with h0 | h0
  · have hc: c*x^14 = 0 := le_antisymm (h0 ▸ hT) zero_le
    rw [e, hc, mul_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hR
  · have hL164: 0 < T := zero_lt_iff.2 h0
    have hlt: c*(t*x^2)^7 < T := by
      rw [e]
      calc t^7*(c*x^14) ≤ t^7*T := mul_le_mul_right hT _
        _ < T := mul_lt_of_lt_one_left hL164 (pow_lt_one₀ zero_le ht (by norm_num))
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hTR
theorem w467745 {K F: Type} [Field K] [Field F] [Algebra K F] (D: Derivation K F F)
    (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ) (δ: F → F)
    (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hn: Arithmetic.LevelSeven.pairedWronskianRatio D w u < Arithmetic.LevelSeven.maxWronskianRatio D w u)
    (hN: ¬ CondSuccCondition D w u) (h0: w (u 0) = maxCoordinateValuation w u) (h1: w (u 1) = maxCoordinateValuation w u)
    (h2' : w (u 2) < maxCoordinateValuation w u) (hL4: w (u 3) < maxCoordinateValuation w u) (hL2: w (u 0+u 1) = smallerPairValuationRatio w u*maxCoordinateValuation w u)
    (hL0: Arithmetic.LevelSeven.dEqAdd D w δ u = Arithmetic.LevelSeven.maxNonnegative_2 D w δ u) (hR: Arithmetic.LevelSeven.dEqAdd D w δ u ≠ 0)
    (U B h: F) (hU: U = -u 1 / u 3) (hB: B = -u 2 / u 3) (hH: h = -(u 0+u 1) / u 1) :
    (w ((∏ i, u i)^2 / u 0^8) *
      (w 2*max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (jjImpl D δ B (1+h))) (w (subringIdentity D B))))^2)^7)^7 <
      Arithmetic.LevelSeven.dEqAdd D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have hL5 := hu.ne 3
  have hL24: maxCoordinateValuation w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hL78: 0 < maxCoordinateValuation w u := zero_lt_iff.2 hL24
  have hscv: smallerPairValuationRatio w u = max (w (u 2)) (w (u 3)) / maxCoordinateValuation w u := by
    rw [Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio, h0, h1, max_self, min_eq_right (max_le h2'.le hL4.le)]
  have hL179: smallerPairValuationRatio w u ≠ 0 := by
    intro e
    rw [e, zero_mul] at hL2
    exact hu.off 0 1 (by decide) ((Valuation.zero_iff w).1 hL2)
  have hpe: ∀ i j, Arithmetic.LevelSeven.pp D w u i j ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u := fun i j => by
    unfold Arithmetic.LevelSeven.maxWronskianRatio
    exact Finset.le_sup (f := fun c: Fin 4 × Fin 4 => Arithmetic.LevelSeven.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hpn: ∀ x, x ≤ Arithmetic.LevelSeven.pairedWronskianRatio D w u → x ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u →
      x^2 ≤ Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u := fun x a b => by
    rw [pow_two]
    exact mul_le_mul' b a
  have hL89: ∀ i, w (u i) ≤ maxCoordinateValuation w u → w (u i / u 0) ≤ 1 := fun i hi => by
    rw [map_div₀, h0, ← div_self hL24]
    exact (div_le_div_iff_of_pos_right hL78).2 hi
  have hb := w917004 D u hu w δ hA h0 h1 h2' hL4 hL2 U B h hU hB hH
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_mul_right (pow_le_pow_left₀ zero_le
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hb 2) _) 7) _) 7) ?_
  have fin: ∀ X T: Γ, w ((∏ i, u i)^2 / u 0^8)*X^14 ≤ T →
      T^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u →
      (w ((∏ i, u i)^2 / u 0^8)*(w 2*X^2)^7)^7 < Arithmetic.LevelSeven.dEqAdd D w δ u :=
    fun X T hT hTR => w959442 _ X T _ _ h2 hR hT (by rw [hL0]; exact hTR)
  have hL147: w ((∏ i, u i)^2 / u 0^8)*w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))^14 ≤
      Arithmetic.LevelSeven.maxNonnegative D w δ u^2 := by
    have e := congrArg w (show (∏ i, u i)^2 / u 0^8*jjImpl D δ (u 1 / u 3) (u 2 / u 3)^14 =
      ((∏ i, u i)*jjImpl D δ (u 1 / u 3) (u 2 / u 3)^7 / u 0^4)^2 by ring)
    simp only [Arithmetic.LevelSeven.maxNonnegative, hN, h0, ↓reduceIte]
    rw [Arithmetic.LevelSeven.matrixIdentityEqToP, ← h0]
    simp only [map_mul, map_pow, map_div₀] at e ⊢
    exact e.le
  have hL118: w ((∏ i, u i)^2 / u 0^8)*w (subringIdentity D (u 2 / u 3))^14 ≤
      Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    have e := congrArg w (show (∏ i, u i)^2 / u 0^8*subringIdentity D (u 2 / u 3)^14 =
      (u 1 / u 0)^2*(u 2*u 3*subringIdentity D (u 2 / u 3)^7 / u 0^2)^2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2: w ((∏ i, u i)^2 / u 0^8)*w (subringIdentity D (u 2 / u 3))^14 =
        w (u 1 / u 0)^2*Arithmetic.LevelSeven.pp D w u 2 3^2 := by
      rw [Arithmetic.LevelSeven.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    rw [e2, map_div₀, h0, h1, div_self hL24, one_pow, one_mul]
    exact hpn _ (le_max_right _ _) (hpe 2 3)
  have hL136: w ((∏ i, u i)^2 / u 0^8)*w (subringIdentity D (u 0 / u 1))^14 ≤
      Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u := by
    have e := congrArg w (show (∏ i, u i)^2 / u 0^8*subringIdentity D (u 0 / u 1)^14 =
      (u 2 / u 0*(u 3 / u 0))^2*(u 0*u 1*subringIdentity D (u 0 / u 1)^7 / u 0^2)^2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2: w ((∏ i, u i)^2 / u 0^8)*w (subringIdentity D (u 0 / u 1))^14 =
        w (u 2 / u 0*(u 3 / u 0))^2*Arithmetic.LevelSeven.pp D w u 0 1^2 := by
      rw [Arithmetic.LevelSeven.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hq: w (u 2 / u 0*(u 3 / u 0)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (hL89 2 h2'.le) (hL89 3 hL4.le)
    rw [e2]
    calc w (u 2 / u 0*(u 3 / u 0))^2*Arithmetic.LevelSeven.pp D w u 0 1^2
        ≤ 1*Arithmetic.LevelSeven.pp D w u 0 1^2 := mul_le_mul_left (pow_le_one₀ zero_le hq) _
      _ = Arithmetic.LevelSeven.pp D w u 0 1^2 := one_mul _
      _ ≤ _ := hpn _ (le_max_left _ _) (hpe 0 1)
  have hL154: w ((∏ i, u i)^2 / u 0^8)*w (subringIdentity D (u 1 / u 3))^14 ≤
      (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^2 := by
    have e := congrArg w (show (∏ i, u i)^2 / u 0^8*subringIdentity D (u 1 / u 3)^14 =
      (u 2 / u 0)^2*(u 1*u 3*subringIdentity D (u 1 / u 3)^7 / u 0^2)^2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2: w ((∏ i, u i)^2 / u 0^8)*w (subringIdentity D (u 1 / u 3))^14 =
        w (u 2 / u 0)^2*Arithmetic.LevelSeven.pp D w u 1 3^2 := by
      rw [Arithmetic.LevelSeven.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hL162: w (u 2 / u 0) ≤ smallerPairValuationRatio w u := by
      rw [map_div₀, h0, hscv]
      exact (div_le_div_iff_of_pos_right hL78).2 (le_max_left _ _)
    rw [e2, mul_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hL162 2) (pow_le_pow_left₀ zero_le (hpe 1 3) 2)
  have hL168: (Arithmetic.LevelSeven.maxNonnegative D w δ u^2)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    rw [← pow_mul]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_max_of_le_right (le_max_right _ _)
  have hL77: (Arithmetic.LevelSeven.maxWronskianRatio D w u*Arithmetic.LevelSeven.pairedWronskianRatio D w u)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    exact le_max_of_le_left (le_max_left _ _)
  have hL155: ((smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^2)^7 ≤ Arithmetic.LevelSeven.maxNonnegative_2 D w δ u := by
    have e: (w (u 0+u 1) / maxCoordinateValuation w u)^7*Arithmetic.LevelSeven.maxWronskianRatio D w u^2 / smallerPairValuationRatio w u^5 =
        (smallerPairValuationRatio w u*Arithmetic.LevelSeven.maxWronskianRatio D w u)^2 := by
      rw [hL2, mul_div_cancel_right₀ _ hL24, div_eq_iff (pow_ne_zero 5 hL179), mul_pow,
        mul_right_comm, ← pow_add]
    unfold Arithmetic.LevelSeven.maxNonnegative_2
    rw [← e]
    exact le_max_of_le_left (le_max_right _ _)
  rcases max_choice (max (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3))))
      (max (w (subringIdentity D (u 2 / u 3))) (w (subringIdentity D (u 0 / u 1)))) with e | e <;> rw [e]
  · rcases max_choice (w (jjImpl D δ (u 1 / u 3) (u 2 / u 3))) (w (subringIdentity D (u 1 / u 3))) with e' | e' <;>
      rw [e']
    · exact fin _ _ hL147 hL168
    · exact fin _ _ hL154 hL155
  · rcases max_choice (w (subringIdentity D (u 2 / u 3))) (w (subringIdentity D (u 0 / u 1))) with e' | e' <;> rw [e']
    · exact fin _ _ hL118 hL77
    · exact fin _ _ hL136 hL77
theorem prodIdentity_29 (w: Valuation F Γ) (u: Fin 4 → F) (X: F) :
    isUnitIffEval w u (X / u 0) = (w ((∏ i, u i)^2 / u 0^8)*w X^7)^7 := by
  unfold isUnitIffEval
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring
theorem w429320 (w: Valuation F Γ) (u: Fin 4 → F) (X Y: F) (R: Γ)
    (hX: isUnitIffEval w u (X / u 0) < R) (hY: isUnitIffEval w u (Y / u 0) < R): isUnitIffEval w u ((X+Y) / u 0) < R := by
  rw [prodIdentity_29] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX
theorem w216334 (w: Valuation F Γ) (u: Fin 4 → F) (X: F) (x R: Γ) (hX: w X ≤ x)
    (hx: (w ((∏ i, u i)^2 / u 0^8)*x^7)^7 < R): isUnitIffEval w u (X / u 0) < R := by
  rw [prodIdentity_29]
  exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7) hx
theorem w849550 (w: Valuation F Γ) (u: Fin 4 → F) (Δ a X J: F) (x R: Γ)
    (ha: isUnitIffEval w u (a / u 0) < R) (hX: isUnitIffEval w u (X / u 0) < R) (hL13: isUnitIffEval w u (J / u 0) < R)
    (hE: w (Δ - a - X - J) ≤ x) (hx: (w ((∏ i, u i)^2 / u 0^8)*x^7)^7 < R) :
    isUnitIffEval w u (Δ / u 0) < R := by
  have e: Δ = ((a+X)+J)+(Δ - a - X - J) := by ring
  rw [e]
  exact w429320 w u _ _ R (w429320 w u _ _ R (w429320 w u _ _ R ha hX) hL13)
    (w216334 w u _ x R hE hx)
theorem w815903 {K F: Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D: Derivation K F F) (u: Fin 4 → F) (hu: Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (w: Valuation F Γ)
    (δ q: F → F) (h2: w 2 < 1) (hA: IsHomogeneousSubalgebraCondition 2 w δ) (hF: BoundMaxOfFnData w δ q) (hN: w558669) (hS: v652425)
    (hr: w448512 D w δ q u 0) (H0 H1: F) (hL3: w (u 0) = w (u 1))
    (hL11: GamEquivCondition D w δ q u (H0 / u 0)) (hL22: GamEquivCondition D w δ q (u ∘ swap 0 1) (H1 / u 1))
    (hlt: isUnitIffEval w u ((H1 - H0) / u 0) < Arithmetic.LevelSeven.dEqAdd D w δ u): w448512 D w δ q u 1 := by
  have hL40: isUnitIffEval w u (H0 / u 0) = Arithmetic.LevelSeven.dEqAdd D w δ u :=
    w265686 D u hu w δ q h2 hA hF hN hS 0 hr (Equiv.refl _) (H0 / u 0) rfl hL11
  have hneg: isUnitIffEval w u (H0 / u 0 - H1 / u 0) = isUnitIffEval w u ((H1 - H0) / u 0) := by
    rw [show H0 / u 0 - H1 / u 0 = -((H1 - H0) / u 0) by ring]
    unfold isUnitIffEval
    rw [Odd.neg_pow ⟨3, by norm_num⟩, mul_neg, neg_div, Valuation.map_neg]
  have hR1 := w355381 w u (H0 / u 0) (H1 / u 0) (by rw [hneg, hL40]; exact hlt)
  refine ⟨swap 0 1, H1 / u 1, by simp, hL22, ?_⟩
  rw [w901107, ← hL40, ← hR1]
  unfold isUnitIffEval
  simp only [swap_apply_left, map_div₀, map_mul, map_pow, hL3]
end w661686
theorem w661686: w876747 := by
  intro hL174 K F _ _ _ _ _ D u hu w δ q h2 hA hF hn h0 hr
  obtain ⟨⟨-, hL, -, -⟩, hS, -, w188591, -, -⟩ := hL174
  have hS' := hS K F D u hu w δ q h2 hA hF
  have hR := hS'.1
  have hL0 := hS'.2.2 hn
  have hL3 := w661686.w314132 D u hu w hn h0
  obtain ⟨h1, hc⟩ := w661686.w618424 D u hu w hn h0 hL3 δ q
  have he: w (u 0) = w (u 1) := h0.trans h1.symm
  rcases hc with ⟨hN, -, hL11, hL22⟩ | ⟨hN, h2', hL4, hL2, hL11, hL22⟩
  · refine w661686.w815903 D u hu w δ q h2 hA hF w188591 hS hr _ _ he hL11 hL22 ?_
    exact w661686.w849550 w u _ _ _ _ _ _
      (w661686.w607564 D u w δ hn h0 hL0 hR)
      (w661686.w368347 D u hu w δ q hF hN h0 h1 hL0 hR _ _ _ rfl rfl rfl)
      (w661686.w705509 D u hu w δ hA hN h0 h1 hL0 hR _ _ _ rfl rfl rfl)
      (w661686.w285344 D u hu w δ q h2 hA hF hL hN h0 h1 _ _ _ rfl rfl rfl)
      (w661686.w812663 D u hu w δ h2 hA hN h0 h1 hL0 hR _ _ _ rfl rfl rfl)
  · refine w661686.w815903 D u hu w δ q h2 hA hF w188591 hS hr _ _ he hL11 hL22 ?_
    exact w661686.w849550 w u _ _ _ _ _ _
      (w661686.w607564 D u w δ hn h0 hL0 hR)
      (w661686.w843730 D u hu w δ q hF hn hN h0 h1 h2' hL4 hL2 hL0 hR _ _ _ rfl rfl rfl)
      (w661686.w995499 D u hu w δ hA hn hN h0 h1 h2' hL4 hL2 hL0 hR _ _ _ rfl rfl rfl)
      (w661686.w985269 D u hu w δ q h2 hA hF hL h0 h1 hL3 _ _ _ rfl rfl rfl)
      (w661686.w467745 D u hu w δ h2 hA hn hN h0 h1 h2' hL4 hL2 hL0 hR _ _ _ rfl rfl rfl)
end Arithmetic.LevelSeven
end
end
