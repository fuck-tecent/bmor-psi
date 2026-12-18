import Conjectures.Goldbach.AlreadSlopeOne.WittWeights

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 利用二元型的消失条件推出严格高度界。对三个一次因子确定消元次数和维特深度。 -/

section -- P.M40843
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module

namespace BinaryHeightAssembly

/-- 当 θ 大于给定的平方门槛且 q 至多按 θ 的十次幂增长时，用 1000k⁴θ 控制含 log q 的归一化误差。 -/
theorem logErrorBound (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * arithmeticFlat_2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (hqUpper : (q : ℝ) ≤ 2 * ((arithmeticFlat_2 k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ arithmeticFlat_2 k * θ := by
  set K : ℝ := ((arithmeticFlat_2 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, arithmeticFlat_2]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hCoeffNormEqMulPos : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hs2Aux : 0 ≤ s ^ 2 := sq_nonneg _
  have sqLeTheta : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right hs2Aux hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have hValuePos_26 : 0 ≤ θ := le_trans (sq_nonneg _) sqLeTheta
  have hr2Aux : r ^ 2 = θ := Real.sq_sqrt hValuePos_26
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le sqLeTheta
  have hr0 : 0 < r := by linarith
  have hIsIntegralEqTowerTop : K * θ ≤ r ^ 3 := by rw [← hr2Aux]; nlinarith
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have diffExp : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log hq0Aux hqUpper
    have hMulEqLtOfLtOfLe_3 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left sqLeTheta (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log hMulEqLtOfLtOfLe_3 hIsIntegralEqTowerTop
    rw [Real.log_pow] at e2
    have e3A := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have negYAux : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have hPowEqPowNonneg_22 : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left diffExp (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right hPowEqPowNonneg_22 (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← hr2Aux]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

/-- 对加权齐次多项式逐个单项式提出总权对应的缩放因子。 -/
theorem scaleWeightedForm {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

/-- 线性项 jX 只有一个可能非零的系数，其绝对值至多为 j。 -/
theorem linearMonomialCoeffLe {σ' : Type} (j : ℕ) (s : σ') :
    ArithFlatCond.CoeffSubmodDepCond ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

/-- 区分保留的关系、直线关系和新增乘法关系，合并所有系数的上界。 -/
theorem extendedCoefficientsBounded {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, ArithFlatCond.CoeffSubmodDepCond (ρ i) (2 ^ k)) (hΛ : ∀ f, ArithFlatCond.CoeffSubmodDepCond (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, ArithFlatCond.CoeffSubmodDepCond (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    ArithFlatCond.CoeffSubmodDepCond (extendedEquations ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((ArithFlatCond.useCard k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((ArithFlatCond.mvPolyAux_635 _).midFldGt (ArithFlatCond.mvPolyAux_635 _)).midFldGt
        (linearMonomialCoeffLe j _)).mono (by nlinarith)
    · exact (((ArithFlatCond.mvPolyAux_635 _).midFldGt ((ArithFlatCond.mvPolyAux_635 _).genMvPoly _)).midFldGt
        ((ArithFlatCond.mvPolyAux_635 _).genMvPoly _)).mono (by nlinarith)
  · simp only [extendedEquations]
    split_ifs with hψ
    · exact (((ArithFlatCond.mvPolyAux_635 _).genMvPoly _).midFldGt
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).genMvPoly _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

/-- 原式与辅助式总次数均至多为 k 时，扩张系统的总次数至多增加三。 -/
theorem extendedDegreeLe {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (extendedEquations ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have ec2 : ∀ s t : ExtendedVariables ι Φ Ψ, (X s * X t : MvPolynomial (ExtendedVariables ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    ArithFlatCond.totalDegreeLeAdd_12 s (by rw [totalDegree_X])
  have hX : ∀ s : ExtendedVariables ι Φ Ψ, (X s : MvPolynomial (ExtendedVariables ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have hRatFuncEqHahnSeries : ∀ s : ExtendedVariables ι Φ Ψ, ((j : MvPolynomial (ExtendedVariables ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (ExtendedVariables ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (ArithFlatCond.useLeAdd k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((hRatFuncEqHahnSeries _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((ec2 _ _).trans (by omega)))) ((ec2 _ _).trans (by omega)))
  · simp only [extendedEquations]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((ec2 _ _).trans (by omega))
        ((ArithFlatCond.totalDegreeLeAdd_12 _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

/-- 利用 θ 的下界控制放大 Q 倍后的线性误差。 -/
theorem linearErrorBound (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * arithmeticFlat_2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ arithmeticFlat_2 k * θ := by
  have hSMemQ : Q * (4 * k + 3) ≤ 100 * arithmeticFlat_2 k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * arithmeticFlat_2 k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < arithmeticFlat_2 k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * arithmeticFlat_2 k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hSMemQ.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hValuePos_26 : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ arithmeticFlat_2 k := by exact_mod_cast (show 1 ≤ arithmeticFlat_2 k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ arithmeticFlat_2 k * θ := le_mul_of_one_le_left hValuePos_26 hK

end BinaryHeightAssembly

set_option maxHeartbeats 1000000 in
/-- 假设 θ 达到门槛。把次数放大为 1000k⁴，选择归一化整数和各坐标的分母，应用数域消失估计。再用两层消元推出被选作非零的乘积消失，得到矛盾。 -/
theorem assembleBinaryHeight : BinaryHeightAssembly := by
  intro useAux_2 useAux_3 midAux_2 mulPos_22 useAux_4 E n a B hE hn ha placeCarrier_2
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ hMatrixEq_33 hak hx hform
  -- 假设相反的条件 hlt，以下推出矛盾。
  by_contra hlt
  push Not at hlt
  have hk3 : 3 ≤ k := ha.trans hak
  have hHouseEq_2 : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := useAux_2 F ι κ Φ Ψ n k c hn hHouseEq_2
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, hAddMembershipDisjSum, hUse_7, hUse_5, hMulEqBy_50, hvalAux⟩ := midAux_2 F ι κ Φ Ψ n k c H x hn hk3 hHouseEq_2 hx
  set k' : ℕ := arithmeticFlat_2 k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with hJA
  set t : ℝ := c.θ / J with ht
  have hd1Aux : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ hd1Aux
  have overAux_24 : ((arithmeticFlat B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hd1Aux (by omega)) (by positivity)) hlt
  have hPowEq_718 : (((100 * arithmeticFlat_2 k * (B (arithmeticFlat_2 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have hPowBound_102 : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have hOneLeExp : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * arithmeticFlat_2 k * (B (arithmeticFlat_2 k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) hPowEq_718
  have hValuePos_26 : 0 < c.θ := by linarith
  have hJ0Aux : 0 < J := by positivity
  have ht1Aux : t = 1 / k' := by rw [ht, hJA]; field_simp
  have ht0Aux : 0 ≤ t := by rw [ht1Aux]; positivity
  let τ : ExtendedVariables ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → ExtendedVariables ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let sigmaAux : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set DenAct : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have hlocNoeth := Arithmetic.AllDegreesForm.FpDual.Data.finrankFinrankPos_5 F
  have hNormLeMul : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hPowLeT_2 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have hPowEq_89 : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hPowEqPowLePowRight_84 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_185 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hUse : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hAddEqHk_2 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [hPowEq_89]; push_cast; ring
  have hPowEqPowLePowRight_207 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have hLeMulOfOneLeLeftEq : c.θ ≤ J := by rw [hJA]; exact le_mul_of_one_le_left hValuePos_26.le hPowBound_102
  have hPowEqOneLePow_97 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hpowA : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ hValuePos_26.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left hUse (by positivity)
  have hp0 := hpowA 0
  have hp1 := hpowA 1
  have hp2 := hpowA 2
  have hp3 := hpowA 3
  norm_num at hp0 hp1 hp2 hp3
  have hfsImpl : logFinrank_4 n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have hcard1 : Fintype.card (ExtendedVariables ι Φ Ψ) ≤ 7 * a := by
    simp only [ExtendedVariables, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [hMatrixEq_33]
  have hcard2 : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [hMatrixEq_33]
  have top63 : B k' ≤ arithmeticFlat B k := by
    unfold arithmeticFlat
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have hBLeSubmodSystem : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 top63
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (arithmeticFlat B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := hLeMulOfOneLeLeftEq
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → logFinrank_4 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 hValuePos_26.le; linarith
    · rw [ht1Aux, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hLogFinrankEqBy_4 : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → logFinrank_4 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [hAddEqHk_2]; linarith
  have hMulEqFieldSimp_7 : (k' : ℝ) / 4 * t = 1 / 4 := by rw [ht1Aux]; field_simp
  have hτ : ∀ l, logFinrank_4 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have depCond_6 : logFinrank_4 n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [hAddEqHk_2]; linarith) le_rfl
      rwa [hMulEqFieldSimp_7] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact hLogFinrankEqBy_4 (c.w l) h1 (by omega)
    · show logFinrank_4 n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using hLogFinrankEqBy_4 1 le_rfl (by omega)
      · exact depCond_6
    · exact depCond_6
    · cases b
      · have algebraMapAux_166 := hNormLeMul f
        exact hLogFinrankEqBy_4 (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact depCond_6
    · show logFinrank_4 n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using hLogFinrankEqBy_4 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [hAddEqHk_2]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact depCond_6
    · have algebraMapAux_166 := hNormLeMul f
      exact hLogFinrankEqBy_4 (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have hNeA := H.ne
  have hUse_2 : DenAct ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hNeA.2.2.1 hNeA.2.2.2) hNeA.2.1) ha₁) hM₁) hβ
  have hNormFinrankEqHlocNoeth : ∀ y : 𝓞 F, y ≠ 0 → logNorm y ≤ varLocalHeight y := fun y hy => (hlocNoeth y y hy hy).2.1
  have hNormFinrankEqSmall : logNorm H.U ≤ 14 * k ^ 3 * c.θ := (hNormFinrankEqHlocNoeth _ hNeA.2.1).trans H.small.2.2.2.1
  have hNormFinrankEq_6 : logNorm a₁ ≤ 2 * c.θ := (hNormFinrankEqHlocNoeth _ ha₁).trans hUse_7
  have hXMemBound : ∀ jjImpl < 2, g jjImpl ≤ k' ∧ sigmaAux jjImpl ∣ DenAct ∧ logNorm (sigmaAux jjImpl) ≤ J / 4 ∧ 0 ≤ γ jjImpl ∧
      γ jjImpl + 1 / k' ≤ g jjImpl * (logNorm (sigmaAux jjImpl) / J) := by
    intro jjImpl hjj
    have hJLeLog : J = k' * c.θ := hJA
    have hPowEqOneLePow_4 : (1 : ℝ) / k' = c.θ / J := by rw [hJLeLog]; field_simp
    interval_cases jjImpl
    · simp only [g, sigmaAux, γ, ite_eq_left rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [hJLeLog, hAddEqHk_2]; linarith
      · have hp := H.place.2
        rw [← ht1Aux, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ hJ0Aux.le
        push_cast at hp ⊢; linarith
    · simp only [g, sigmaAux, γ, ite_eq_right one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [hJLeLog, hAddEqHk_2]; linarith
      · rw [hPowEqOneLePow_4, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (logNorm a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * logNorm a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ hJ0Aux.le
        push_cast
        have := mul_le_mul_of_nonneg_left hAddMembershipDisjSum (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have hNormFinrankEqBy_3 : logNorm DenAct ≤ k' * J := by
    have e1 := (hlocNoeth _ _ hNeA.2.2.1 hNeA.2.2.2).2.2.1
    have n1 := mul_ne_zero hNeA.2.2.1 hNeA.2.2.2
    have e2 := (hlocNoeth _ _ n1 hNeA.2.1).2.2.1
    have n2A := mul_ne_zero n1 hNeA.2.1
    have e3A := (hlocNoeth _ _ n2A ha₁).2.2.1
    have toNNRealSubm := mul_ne_zero n2A ha₁
    have e4 := (hlocNoeth _ _ toNNRealSubm hM₁).2.2.1
    have powBdA3 := mul_ne_zero toNNRealSubm hM₁
    have e5 := (hlocNoeth _ _ powBdA3 hβ).2.2.1
    have b1A := (hNormFinrankEqHlocNoeth _ hNeA.2.2.1).trans H.small.2.2.1
    have b2A := H.small.2.2.2.2
    have b4A := (hNormFinrankEqHlocNoeth _ hM₁).trans hUse_5
    have ptLePow := (hNormFinrankEqHlocNoeth _ hβ).trans hMulEqBy_50
    rw [hMb, e5, e4, e3A, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [hJA, hAddEqHk_2]
    rw [this]
    have hsum : logNorm H.M + logNorm Θ + logNorm H.U + logNorm a₁ + logNorm M₁ + logNorm β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have h0Aux : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left h0Aux (by linarith)
  have hcalc := placeCarrier_2 F (ExtendedVariables ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J hcard1 hcard2 (by omega)
    (by omega) hBLeSubmodSystem
  obtain ⟨q, hq, hqUpper, hq'⟩ := hcalc pl sigmaAux g τ γ DenAct (by linarith) hτ hXMemBound hUse_2 hNormFinrankEqBy_3
  obtain ⟨hlq, hLogBoundArithFlat⟩ := ArithFlatCond.logBound_222 k (B (arithmeticFlat_2 k)) c.θ hk3 hPowEq_718 q hq.two_le hqUpper
  have hLqNonneg : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hPowEqLeMulOfPosRight : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg hValuePos_26.le hLqNonneg.le)
    rw [← hi] at this
    exact (le_div_iff₀ hLqNonneg).1 this
  have hLogEqBy_252 : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ hLqNonneg).1 this.le)
  have hi0Aux : 0 < i := Nat.floor_pos.2 ((one_le_div hLqNonneg).2 hlq)
  obtain ⟨Y, e, hUse_4, hPosEq_2, ⟨hYLeMax, hOneLeMul_6⟩, ec3, ⟨hLamEq, hSingleEqDivisibility⟩, ⟨hUse_12, hUse_9⟩, hLamEq_24, hSizeBoundEq, hcommAux_2⟩ :=
    hvalAux q i hq.two_le hPowEqLeMulOfPosRight hLogEqBy_252 hi0Aux
  have hptAux : ∀ l, RedBaseCond n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (varLocalHeight (Y l) - e l * Real.log q) ≤ J := by
    have hErrBd := BinaryHeightAssembly.logErrorBound k (B k') c.θ (1 + Real.log (finrank ℚ F)) hk3 hd1Aux overAux_24 q hq.two_le hqUpper
    have eqnCond_7 : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (hSizeBoundEq l).2.1
      have hPowEq_845 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [hJA, hAddEqHk_2]; linarith
    have hTendstoGtLog : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPowEqLeMulOfPosRight (by positivity)
    intro l
    obtain ⟨hf, hOneEq_13, hlh⟩ := hSizeBoundEq l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact hTendstoGtLog (c.w l) _ (hUse_4 l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using hTendstoGtLog 1 _ (by rw [hOneLeMul_6, one_mul])
        · exact eqnCond_7 _
      · exact eqnCond_7 _
      · cases b
        · exact hTendstoGtLog _ _ (ec3 f ψ)
        · exact eqnCond_7 _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using hTendstoGtLog 1 _ (by rw [hSingleEqDivisibility, one_mul])
        · subst h3
          rw [hUse_9]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact eqnCond_7 _
      · exact hTendstoGtLog _ _ (hLamEq_24 f).2
    · calc ((B k' : ℕ) : ℝ) * (varLocalHeight (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := hErrBd
  have toNatAux_17 : ∀ r, CharZeroH k' (B k') J (extendedEquations c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have continuousAux_99 : ∀ i, ArithFlatCond.CoeffSubmodDepCond (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have hCardLePow_2 : ∀ f, ArithFlatCond.CoeffSubmodDepCond (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have hNormBound_3 : ∀ f, ∀ ψ ∈ c.use f, ArithFlatCond.CoeffSubmodDepCond (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(BinaryHeightAssembly.extendedDegreeLe k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := BinaryHeightAssembly.extendedCoefficientsBounded k j _ _ _ _ x continuousAux_99 hCardLePow_2 hNormBound_3 r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hlpAux := ArithFlatCond.logBound_84 (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left hlpAux (Nat.cast_nonneg _)) ?_
    apply BinaryHeightAssembly.linearErrorBound k (B k') c.θ (1 + Real.log (finrank ℚ F)) hk3 hd1Aux overAux_24
    have hd0Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (ArithFlatCond.logLeMul_14 k hk3)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hHouseEq_2
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have h8Aux : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h8Aux
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have hAlgNeZero := Real.log_nonneg hd0Aux
      push_cast at h8Aux
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, hCardEq_15, hkp, hkill⟩ := hq' Y e (extendedEquations c.ρ c.Λ c.μ c.use x j) hptAux
    (fun r => ⟨toNatAux_17 r, hcommAux_2 r⟩) (fun jjImpl hjj => by interval_cases jjImpl <;> simp [pl, sigmaAux, hPosEq_2, hLamEq])
  obtain ⟨submodMatrix_20, hDegreeOfNeZero⟩ : ∃ submodMatrix_20 : WittVectorSubfieldCarrier p, (q : WittVectorSubfieldCarrier p) * submodMatrix_20 = 1 := by
    have hNeA : ((q : ℕ) : ResGeo.PFC p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (ResGeo.PFC p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : WittVectorSubfieldCarrier p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) q
      rw [show (q : WittVectorSubfieldCarrier p).coeff 0 = WittVector.constantCoeff (q : WittVectorSubfieldCarrier p) from rfl, this]
      exact hNeA)
    exact hu.exists_right_inv
  let z' : ExtendedVariables ι Φ Ψ → WittVectorSubfieldCarrier p := fun l => submodMatrix_20 ^ e l * σ (Y l)
  have hz' : ∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, hDegreeOfNeZero, one_pow, one_mul]
  have hK := hkill z' hz'
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := hform p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨hOneBound_33, hHkk_2⟩ := mulPos_22 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' ht0Aux
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := hNormLeMul f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) ht0Aux)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := hNormLeMul f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) ht0Aux)
    hmem
  let powBdBdLe : Fin 6 → ExtendedVariables ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := useAux_4 p n k (2 * k + 2) k' (60 * k ^ 4) j δ (ExtendedVariables ι Φ Ψ) _ powBdBdLe (.inr (.inl false)) (.inr (.inl true))
    (extendedEquations c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn listHeightLog hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : arithmeticFlat_2 k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, powBdBdLe]) (by simp [g]) hOneBound_33 (by
      apply le_of_eq
      simp [τ, γ, powBdBdLe]
      ring) hHkk_2
  have h0 := hK _ h2
  rw [(useAux_3 p n k' (ExtendedVariables ι Φ Ψ) _ (extendedEquations c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (powBdBdLe 2) ^ k * X (powBdBdLe 5) ^ (60 * k ^ 4 + k))) := by
    have hIsUnitEqSubmodMatrix : IsUnit submodMatrix_20 := ⟨⟨submodMatrix_20, q, by rw [mul_comm]; exact hDegreeOfNeZero, hDegreeOfNeZero⟩, rfl⟩
    have hUse_3 := hCardEq_15
    simp only [hMb, map_mul] at hUse_3
    have uβ := isUnit_of_mul_isUnit_right hUse_3
    have r1 := isUnit_of_mul_isUnit_left hUse_3
    have hIsUnitOfMulIsUnitRightEq := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have arithmeticActionDistBound := isUnit_of_mul_isUnit_right r2
    have addBound := isUnit_of_mul_isUnit_left r2
    have zMod_4 := isUnit_of_mul_isUnit_left addBound
    have matA133 := isUnit_of_mul_isUnit_left zMod_4
    have hIsUnitOfMulIsUnitRightEq_2 := isUnit_of_mul_isUnit_right zMod_4
    have htermA : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        submodMatrix_20 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (submodMatrix_20 ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (hUse_4 l).1, (hUse_4 l).2, ← pow_mul, mul_comm i]
      rw [hcomp, BinaryHeightAssembly.scaleWeightedForm σ (c.lead f).1.2.2.1]
      simp only [z', (hLamEq_24 f).1, (hLamEq_24 f).2, map_mul]
      have algebraMapAux_166 := hNormLeMul f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul submodMatrix_20 i]
      ring
    have mvPowerSeriesPderiv : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (submodMatrix_20 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, htermA]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, mvPowerSeriesPderiv]
    refine ((IsUnit.mul ?_ (hIsUnitEqSubmodMatrix.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (hIsUnitEqSubmodMatrix.pow _).mul (by rw [hYLeMax]; exact matA133)
    · rw [map_mul]; exact uβ.mul hIsUnitOfMulIsUnitRightEq_2
    · exact ((hIsUnitEqSubmodMatrix.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [hLamEq]; exact arithmeticActionDistBound)).pow _
    · exact ((hIsUnitEqSubmodMatrix.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [hUse_12]; exact hIsUnitOfMulIsUnitRightEq)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))).ne_zero
  exact pow_ne_zero _ hc h0

end Arithmetic.Flat
end
end

section -- P.M21334
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

/-- 把代入后的两个维特坐标写成矩阵作用于由三个坐标构造的一对向量。 -/
def WittSubstitutionIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : psIdl K (depA 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (finrankEqDep p K m θ e) =
      WVD.arActA (linearFormMatrix θ)
        ![Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 1 ^ e *
            Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 2,
          Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 0]

/-- 由消失条件限制求导并代入后各单项式中指定变量的指数。 -/
def DerivativeExponentBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : psIdl K (depA 2 (m + 1))),
    WVD.elim2 (fun v => linearFormMatrix (θ v)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : ProjH (depA 2 (m + 1))) (a : ProjH (depA 3 (m + 1))),
      a ∈ (ev K _ (finrankEqDep p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * XNeZeroWt.wt p I ≤ a (succPos m)

/-- 去除截断指标的附加信息后，以 p^m 除整数权得到归一化权。 -/
def NormalizedWeightIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : ProjH (depA 2 (m + 1))),
    idlEqP p 1 a = (Finsupp.weight (WVD.dep15 p) (a.mapDomain fun v : inrE (depA 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

/-- 从矩阵消元条件构造在无限域上满足各个一次型限制的非零多项式。 -/
def AuxiliaryPolynomialCriterion : Prop := ∀ q c m l : ℕ, SimultaneousVanishing 2 q c m l → DerivativeSupportBound q (c + 2) m l

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M40234
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

/-- 限制求导指标的权，使求导后将参数 s 放宽为 s+1 即可。 -/
def DerivativeStability : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (I : ProjH (depA 2 (m + 1))),
    P ∈ submodAux_78 p K m θ r l T s → 2 * (m + 1) * idlEqP p 1 I ≤ T → D p K I P ∈ submodAux_78 p K m θ r l T (s + 1)

/-- 要求从非零多项式中提取一个仍满足消失条件的非零加权齐次分量。 -/
def PrimeWittVectorCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))), P ∈ submodAux_78 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : psIdl K (depA 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ submodAux_78 p K m θ r l T s ∧ P₁ ∈ smDep2 p _ K 1 γ

/-- 将非零辅助多项式的存在性与导数理想的消元结合，给出非零齐次二元型及其次数上界。 -/
def FactorialCond : Prop :=
  ∀ q s m l κ : ℕ, DerivativeSupportBound q s m l → BinaryExtraction m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    PrimeInfiniteCond_2 q (s + 1) l m κ

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M17180
namespace Arithmetic.BinaryForms.MonicCond

/-- 把消元参数依次代入矩阵作用和导数理想的估计，核对次数下界后得到任意 q 对应的二元型结论。 -/
theorem binaryFormFromElimination (hA : AuxiliaryPolynomialCriterion) (hC : FactorialCond)
    (naturalAux_51 : ∀ q l : ℕ, SimultaneousVanishing 2 q (combinedLoss q) (lastWittIndex q l) l)
    (naturalAux_54 : ∀ m N : ℕ, 2 * m + 3 ≤ N → BinaryExtraction m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    IhCasesCond q (eliminationLoss q) (lastWittIndex q) (characteristicBound q) := fun l =>
  hC q (combinedLoss q + 2) (lastWittIndex q l) l (characteristicBound q l) (hA q (combinedLoss q) (lastWittIndex q l) l (naturalAux_51 q l))
    (naturalAux_54 _ _ (by nlinarith [Nat.zero_le ((lastWittIndex q l + 1) ^ 2 * (l + combinedLoss q))]))

end Arithmetic.BinaryForms.MonicCond
end

section -- P.M06993
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace WittSubstitutionIdentity

/-- 将常量嵌入多项式环再作代数同态，等于直接按结构映射嵌入目标代数。此等式逐层适用于维特向量。 -/
theorem mapWittConstants {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end WittSubstitutionIdentity

/-- 分两个坐标展开矩阵乘法，核对所给代入恰好对应一次型的线性作用。 -/
theorem wittSubstitutionIdentity : WittSubstitutionIdentity := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [finrankEqDep, linearFormMatrix, WVD.arActA, WVD.coeffEqSupp, Matrix.mulVec, dotProduct, Pt.map, Fin.sum_univ_two]
  · simp [finrankEqDep, linearFormMatrix, WVD.arActA, WVD.coeffEqSupp, Matrix.mulVec, dotProduct, Pt.map, Fin.sum_univ_two,
      WittSubstitutionIdentity.mapWittConstants]
    ring

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M53563
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace DerivativeExponentBound

/-- 逐个矩阵元相乘，验证行向量为 (−θ,1) 与 (1,0) 的矩阵给出右逆。 -/
theorem linearShiftRightInverse {A : Type} [CommRing A] (θ : A) : linearFormMatrix θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linearFormMatrix]

end DerivativeExponentBound

set_option maxHeartbeats 900000 in
/-- 把通用变量所在的多项式环视为无限环。利用矩阵可逆性和指数不被 p 整除，得到指定坐标的整除阶下界。 -/
theorem derivativeExponentBound (hF : WittSubstitutionIdentity) : DerivativeExponentBound := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (XNeZeroWt.BindD K m) :=
    Infinite.of_injective _ (algebraMap K (XNeZeroWt.BindD K m)).injective
  refine XNeZeroWt.mLeSuccPos ?_ ha
  have hNeA : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, hF p K m _ (XNeZeroWt.polynomialMapAlgHom K m) (θ v) e]
  refine XNeZeroWt.polynomialDvdArithAction hP v (DerivativeExponentBound.linearShiftRightInverse (θ v)) he ?_ ?_ ?_ I
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.succPosEqPoly
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.evalNeZero_16 (hNeA 2 (by decide))
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.evalNeZero_16 (hNeA 0 (by decide))

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M32179
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

/-- 把有限支撑函数转为加权和，逐项除以 p^m 后得到各层的归一化权。 -/
theorem normalizedWeightIdentity : NormalizedWeightIdentity := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WVD.dep15, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M13051
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

/-- 将尺度 T 放大 p^m 倍应用矩阵消元，再除以 p^m。由 e 小于特征可知 p 不整除 e，因此每个一次型的消失估计均可使用。 -/
theorem auxiliaryPolynomialFromMatrix (hL : DerivativeExponentBound) (hD : NormalizedWeightIdentity) : AuxiliaryPolynomialCriterion := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => linearFormMatrix (θ v))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨depIffSupp.2 fun a ha => ?_, fun v e he torsionPoints_2 => ?_⟩
  · have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M40076
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace DerivativeStability

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

/-- 将复合求导展开为导数的线性组合。导数指标权相加，所以损失至多为 (e+m+1) 乘以新增指标的权。 -/
theorem composedDerivativeLoss {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : psIdl K (depA 2 (m + 1))}
    (h : P ∈ submodAux_85 p K m θ e g) (I : ProjH (depA 2 (m + 1))) :
    D p K I P ∈ submodAux_85 p K m θ e (g - (e + m + 1) * idlEqP p 1 I) := by
  simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, mulEqDep, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdegAux : idlEqP p 1 L = idlEqP p 1 J + idlEqP p 1 I := by
    have htwAux : domDeg p L = domDeg p J + domDeg p I := by simpa using hL
    simp only [depE, htwAux, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [sm101, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hdegAux]; ring

end DerivativeStability

open DerivativeStability in
/-- 由 e+m+1 ≤ 2(m+1)e 和求导指标上界得到损失至多为 Te，放宽参数 s 一个单位即可。 -/
theorem derivativeStability : DerivativeStability := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hvAux⟩ := hP
  refine ⟨?_, fun v e he torsionPoints_2 => ?_⟩
  · have h := depMem I hd
    rw [depIffSupp] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := composedDerivativeLoss (hvAux v e he torsionPoints_2) I
    simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hJA := h J
    rw [sm101, mem_restrictSupport_iff] at hJA ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hJA ha)
    have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M22014
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace PrimeWittVectorCond_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
/-- 在三个变量族中令中间一族权为零，其余两族按层号 j 赋权 p^j。 -/
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
/-- 计算通用坐标各层的权，允许同时乘以任意整数 σ。 -/
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w

/-- 常系数维特向量在每一层都具有零权。 -/
private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) 0 m (WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _

/-- 代入的两个表达式具有同一权，中间变量的任意幂均不改变该权。 -/
private theorem mulGt_18 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (finrankEqDep p K m θ e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((wittVectorGt_3 σ θ).mul h0).ofeqA (zero_add σ)
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

/-- 分别取 σ 为一和负一，从互反的两个不等式得到代入后单项式权的精确公式。 -/
private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (finrankEqDep p K m θ e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v) (WVD.monotoneMvP _)
        (fun c => ?_) (z := finrankEqDep p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact mulGt_18 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

/-- 从求导和代入后的支撑追溯原单项式，原权由剩余权和求导指标权确定。 -/
private theorem recoverMonomialWeight {θ : WittVector p K} {e : ℕ} {I : ProjH (depA 2 (m + 1))}
    {P : psIdl K (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      idlEqP p 1 a = (Finsupp.weight (depAux_41 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + idlEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb']
  simp only [depE, htwAux, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

/-- 不同原权产生的支撑不交，因此一个齐次分量中的项不会与其余部分相消。 -/
private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : psIdl K (depA 2 (m + 1))}
    (h : P + P' ∈ submodAux_85 p K m θ e g) (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ submodAux_85 p K m θ e g := by
  simp only [submodAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankEqDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := recoverMonomialWeight hb
    obtain ⟨a', ha', hd'⟩ := recoverMonomialWeight hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end PrimeWittVectorCond_2

open PrimeWittVectorCond_2 in
/-- 任选一个支撑元素，取与它同权的齐次分量。该分量非零，且保留所有消失条件。 -/
theorem supportNonemptyWeightedHomog : PrimeWittVectorCond_2 := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (idlEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, idlEqP p 1 a = idlEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, idlEqP p 1 a ≠ idlEqP p 1 a₀ := fun a ha hdegAux => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegAux, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, ?_, depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [submodAux_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupp.2 fun a ha => depIffSupp.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M07435
noncomputable section
namespace Arithmetic.BinaryForms.MonicCond
open APF APF.PPM.WCP MvPolynomial

namespace FactorialCond

/-- 导数指标的权若至多为 4m+3，则乘以 2(m+1) 后不超过 8(m+1)²。 -/
theorem derivativeScaleBound {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end FactorialCond

/-- 取尺度 8(m+1)² 并选出非零齐次分量。从其支撑读出权界，应用导数理想消元，再逐项核对求导损失。 -/
theorem binaryFormFromHomogeneousPart : ∀ (_ : DerivativeStability) (_ : PrimeWittVectorCond_2), FactorialCond := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hCardEqPowMem⟩ := hκ p hp K P₁ γ h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hCardEqPowMem)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have valuationSubringAux_116 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact FactorialCond.derivativeScaleBound hIc)
  simpa using valuationSubringAux_116

end Arithmetic.BinaryForms.MonicCond
end
end

section -- P.M46888
namespace Arithmetic.BinaryForms.MonicCond

/-- 用两个以二为底的幂控制矩阵消元中的维数因子。 -/
def MatrixDimensionBounds : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ firstLoss q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((firstLoss q + 1) * 2) ≤ 2 ^ secondLoss q

/-- 固定一次因子的个数，要求截断深度和特征下界均为可计算函数。 -/
def ComputableEliminationParameters : Prop := ∀ q : ℕ, Computable (lastWittIndex q) ∧ Computable (characteristicBound q)

end Arithmetic.BinaryForms.MonicCond
end

section -- P.M81174
namespace Arithmetic.BinaryForms.MonicCond

namespace MatrixDimensionBounds

/-- 用二的 q 次幂控制 q+1。 -/
theorem succLeTwoPow (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end MatrixDimensionBounds

/-- 分别提出 16 和 2^(2q+16)，归结到同一个线性项与指数项的比较。 -/
theorem matrixDimensionBounds : MatrixDimensionBounds := by
  intro q
  have h := MatrixDimensionBounds.succLeTwoPow q
  unfold firstLoss secondLoss
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end Arithmetic.BinaryForms.MonicCond
end

section -- P.M28580
namespace Arithmetic.BinaryForms.MonicCond

namespace ComputableEliminationParameters

/-- 从一开始反复乘四，迭代 n 次得到 4^n。 -/
theorem iterateMulFour (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

/-- 把指数的整除、有限次迭代和最后的减一组合成原始递归函数。 -/
theorem primrecTruncationDepth (q : ℕ) : Primrec (lastWittIndex q) := by
  have hexpAux : Primrec fun l : ℕ => (l + firstLoss q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate hexpAux (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [lastWittIndex, iterateMulFour]

/-- 用截断长度的平方和线性因子构造消元所需的原始递归参数。 -/
theorem primrecEliminationScale (q : ℕ) :
    Primrec fun l => 2 * (8 * (lastWittIndex q l + 1) ^ 2 * (l + (combinedLoss q + 2))) := by
  have hsucc : Primrec fun l => lastWittIndex q l + 1 :=
    Primrec.nat_add.comp (primrecTruncationDepth q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (combinedLoss q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

/-- 底数与指数均为原始递归函数，故二者复合成的次数上界也是原始递归的。 -/
theorem primrecEliminationDegree (q : ℕ) : Primrec (characteristicBound q) :=
  have pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (Primrec.nat_add.comp (primrecEliminationScale q) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) (primrecTruncationDepth q)) (.const 2))

end ComputableEliminationParameters

open ComputableEliminationParameters in
/-- 由原始递归函数的可计算性，同时得到截断深度与特征下界的算法。 -/
theorem computableEliminationParameters : ComputableEliminationParameters :=
  fun q => ⟨(primrecTruncationDepth q).to_comp, (primrecEliminationDegree q).to_comp⟩

end Arithmetic.BinaryForms.MonicCond
end

section -- P.M90615
namespace Arithmetic.BinaryForms.MonicCond

/-- 用阶乘不超过相应幂次的估计，把二元消元所需的特征下界放宽为 (N+1)^(4m+2)。 -/
theorem eliminationWithPowerBound (m N : ℕ) (hN : 2 * m + 3 ≤ N) : BinaryExtraction m N ((N + 1) ^ (4 * m + 2)) := by
  have le : WittVan.fac5 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := WittVan.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

/-- 将矩阵作用给出的消失阶与齐次分量上的消元结合，产生非零齐次二元型及其次数界。 -/
theorem binaryElimination (q : ℕ) : IhCasesCond q (eliminationLoss q) (lastWittIndex q) (characteristicBound q) :=
  binaryFormFromElimination (auxiliaryPolynomialFromMatrix (derivativeExponentBound wittSubstitutionIdentity) normalizedWeightIdentity) (binaryFormFromHomogeneousPart derivativeStability supportNonemptyWeightedHomog)
    (fun q l => Arithmetic.E.MonicCond.ExpBd.outPrime_3 2 q _ _ l
      (Arithmetic.E.MonicCond.ExpBd.arithmeticBddDegree 2 (q + 1) (firstLoss q) (secondLoss q) (matrixDimensionBounds q).1 (matrixDimensionBounds q).2 l))
    eliminationWithPowerBound q

/-- 截断深度公式由原始递归运算组成，故可计算。 -/
theorem computableTruncationDepth (q : ℕ) : Computable (lastWittIndex q) := (computableEliminationParameters q).1

/-- 消元次数上界是截断深度与参数的可计算函数。 -/
theorem computableEliminationDegree (q : ℕ) : Computable (characteristicBound q) := (computableEliminationParameters q).2

/-- 对三个一次型同时记录截断深度、次数上界的可计算性以及非零二元型的存在性。 -/
theorem threeFormElimination :
    Computable (lastWittIndex 3) ∧ Computable (characteristicBound 3) ∧ IhCasesCond 3 (eliminationLoss 3) (lastWittIndex 3) (characteristicBound 3) :=
  ⟨computableTruncationDepth 3, computableEliminationDegree 3, binaryElimination 3⟩

end Arithmetic.BinaryForms.MonicCond
end
