import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders
import Conjectures.Goldbach.AlreadSlopeTwo.UnipotentAverages2
import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits3
import Conjectures.Goldbach.AlreadSlopeTwo.LatticeRules
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds4
import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits3
import Conjectures.Goldbach.AlreadSlopeTwo.IdealNorms2
import Conjectures.Goldbach.AlreadSlopeTwo.NullSpaceCertificates2
import Conjectures.Goldbach.AlreadSlopeTwo.IntegralRestriction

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

/-! 通过整本原元作限制标量，以判别式控制坐标和特征多项式的大小。 分解理想的绝对范数，比较有限素位的对数和与无穷位的大小。 把维特向量的各分量作为多项式变量，记录截断深度与权。 -/

section -- P.M40973
open scoped BigOperators
noncomputable section
namespace Arithmetic
open NumberField
namespace ModByMonicEqOfDvdSubModByMonicEqTheory
/-- 改写后证明左端表达式等于 Polynomial.X ^ n。 -/ theorem polynomialEq_141 {f : Polynomial ℤ} {d n : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hn : n < d) :
    Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f = Polynomial.X ^ n := by
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf.ne_zero, hd]
  exact_mod_cast hn
/-- 借助整数运算证明 (Polynomial.modByMonic p f).natDegree < d。 -/ theorem natDegreeLtD_2 {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (p : Polynomial ℤ) : (Polynomial.modByMonic p f).natDegree < d := by
  have h1 : f ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  exact hd ▸ Polynomial.natDegree_modByMonic_lt p hf h1
/-- 求出 Polynomial.modByMonic (Polynomial.X * r) f 的等价表达式。 -/ theorem polynomialEq_212 {f r : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (hr : r.natDegree < d) : Polynomial.modByMonic (Polynomial.X * r) f = Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f := by
  have h := Polynomial.modByMonic_eq_of_dvd_sub hf
    (show f ∣ Polynomial.X * r - (Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f) from
      ⟨Polynomial.C (r.coeff (d - 1)), by ring⟩)
  rw [h]
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_eq_natDegree hf.ne_zero, hd, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rcases Nat.lt_or_ge (k + 1) (d + 1) with h' | h'
  · have hk : k = d - 1 := by omega
    have hk1Aux : k + 1 = f.natDegree := by omega
    rw [hk1Aux, hf.coeff_natDegree, hk]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1)]
    ring
/-- 化简后得到 |a - b| ≤ |a| + |b|。 -/ theorem subLeAdd_17 (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b
set_option maxHeartbeats 450000 in
/-- 以 (1 + E) ^ (n + 1 - d) 为上界。 -/ theorem polynomialLePow_5 {f : Polynomial ℤ} {d : ℕ} {E : ℝ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (hE0 : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) : ∀ n b, |(((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have hMemFilterEq_3 : (1 : ℝ) ≤ 1 + E := by linarith
  have small : ∀ n, n < d → ∀ b,
      |(((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    intro n hn b
    rw [polynomialEq_141 hf hd hn, Polynomial.coeff_X_pow]
    refine le_trans ?_ (one_le_pow₀ hMemFilterEq_3)
    split_ifs <;> simp
  intro n
  -- 对 n 作归纳，分别处理初始情形与归纳步骤。
  induction n with
  | zero => exact small 0 (by omega)
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact small _ hn
    · intro b
      have hdivAux : Polynomial.modByMonic (Polynomial.X ^ (n + 1) : Polynomial ℤ) f
          = Polynomial.modByMonic (Polynomial.X * (Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f)) f := by
        apply Polynomial.modByMonic_eq_of_dvd_sub hf
        refine ⟨Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) /ₘ f), ?_⟩
        have := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f
        linear_combination (-Polynomial.X) * this
      rw [hdivAux, polynomialEq_212 hf hd hd1Aux (natDegreeLtD_2 hf hd hd1Aux _), Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hX : |((((Polynomial.X * (Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f)).coeff b) : ℤ) : ℝ)|
          ≤ (1 + E) ^ (n + 1 - d) := by
        rcases b with _ | b
        · rw [Polynomial.coeff_X_mul_zero, Int.cast_zero, abs_zero]
          positivity
        · rw [Polynomial.coeff_X_mul]
          exact ih b
      have hexpAux : n + 1 + 1 - d = (n + 1 - d) + 1 := by omega
      rw [hexpAux, pow_succ]
      have step (a c z : ℤ) (B : ℝ) (ha : |(a : ℝ)| ≤ B) (hc : |(c : ℝ)| ≤ B)
          (hz : |(z : ℝ)| ≤ E) : |((a - c * z : ℤ) : ℝ)| ≤ B * (1 + E) := by
        rw [Int.cast_sub, Int.cast_mul]
        calc _ ≤ |(a : ℝ)| + |(c : ℝ) * (z : ℝ)| := subLeAdd_17 _ _
          _ = |(a : ℝ)| + |(c : ℝ)| * |(z : ℝ)| := by rw [abs_mul]
          _ ≤ B + B * E := (add_le_add) ha (mul_le_mul hc hz (abs_nonneg _) ((abs_nonneg _).trans ha))
          _ = B * (1 + E) := by ring
      apply step
      · exact hX
      · exact ih _
      · exact hE _
/-- 用多项式定义 polynomialCoeff_7。 -/ def polynomialCoeff_7 (f : Polynomial ℤ) (d : ℕ) (i j a : Fin d) : ℤ :=
  (Polynomial.modByMonic (Polynomial.X ^ ((a : ℕ) + j) : Polynomial ℤ) f).coeff i
/-- 给出 matrixAux_234 的逐点定义。 -/ def matrixAux_234 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * polynomialCoeff_7 f d i j a
/-- 给出 mvPolyAux_729 的逐点定义。 -/ def mvPolyAux_729 (f : Polynomial ℤ) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))),
    MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i)) * ∏ i, MvPolynomial.X (φ i)
/-- 求出 MvPolynomial.eval m (mvPolyAux_729 f d) 的等价表达式。 -/ theorem mvPolyEqMatrix_15 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (mvPolyAux_729 f d) = (matrixAux_234 f d m).det := by
  rw [Matrix.det_apply]
  simp only [mvPolyAux_729, matrixAux_234, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_univ_sum, Units.smul_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring
/-- 逐步推得 (mvPolyAux_729 f d).totalDegree ≤ d。 -/ theorem mvPolyLeD_4 (f : Polynomial ℤ) (d : ℕ) : (mvPolyAux_729 f d).totalDegree ≤ d := by
  unfold mvPolyAux_729
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]
/-- 以 1 为上界。 -/ theorem mvPolyCoeff_15 {d : ℕ} (φ : Fin d → Fin d) (e : Fin d →₀ ℕ) :
    |(((∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ)
      = MvPolynomial.monomial s 1 := by
    refine Finset.prod_induction _ (fun q => ∃ s, q = MvPolynomial.monomial s (1 : ℤ)) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by rw [← MvPolynomial.C_apply, MvPolynomial.C_1]⟩
    · intro i _
      exact ⟨Finsupp.single _ 1, rfl⟩
  rw [hs, MvPolynomial.coeff_monomial]
  split_ifs <;> simp
/-- 给出 |((mvPolyAux_729 f d).coeff e : ℝ)| 的上界。 -/ theorem mvPolyCoeff_14 (f : Polynomial ℤ) (d : ℕ) (T : ℝ) (hT0Aux : 0 ≤ T)
    (hT : ∀ i j a, |(polynomialCoeff_7 f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((mvPolyAux_729 f d).coeff e : ℝ)| ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * T ^ d := by
  have ha : ∀ σ : Equiv.Perm (Fin d), ∀ φ : Fin d → Fin d,
      |(((MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ T ^ d := by
    intro σ φ
    rw [MvPolynomial.coeff_C_mul, Int.cast_mul, abs_mul]
    have h2 : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i) : ℤ) : ℝ)| ≤ T ^ d := by
      rw [Int.cast_mul, Int.cast_prod, abs_mul, Finset.abs_prod]
      have hs : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ)) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      calc ∏ i, |(polynomialCoeff_7 f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr with i hi
            exact hT _ _ _
        _ = T ^ d := by simp
    calc _ ≤ T ^ d * 1 := mul_le_mul h2 (mvPolyCoeff_15 φ e) (abs_nonneg _) (by positivity)
      _ = T ^ d := mul_one _
  unfold mvPolyAux_729
  simp only [MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))), T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => ha σ φ)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Fintype.card_piFinset, Finset.card_univ, Fintype.card_perm]
        simp
        ring
/-- 求出 θ ^ n 的等价表达式。 -/ theorem powEqPoly_2 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, (Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (Polynomial.aeval θ) (Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f)
  rw [map_add, map_mul, oneLeExpExp, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
  rw [← h, Polynomial.aeval_eq_sum_range' (natDegreeLtD_2 hf hd hd1Aux _), Finset.sum_range]
/-- 逐步推得和式的等式。 -/ theorem sumEqMatrix_10 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) = ∑ i : Fin d, matrixAux_234 f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, m a • θ ^ ((a : ℕ) + j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_mul_assoc, pow_add]
    _ = ∑ a : Fin d, ∑ i : Fin d, (m a * polynomialCoeff_7 f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [powEqPoly_2 θ hf hd hd1Aux oneLeExpExp ((a : ℕ) + j), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        rfl
    _ = ∑ i : Fin d, matrixAux_234 f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [matrixAux_234, Matrix.of_apply, Finset.sum_smul]
/-- 逐点验证左端表达式等于 (matrixAux_234 f d m).det。 -/ theorem lamEq_9 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) {f : Polynomial ℤ}
    (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0)
    (hrank : Module.finrank ℚ F = d) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (m : Fin d → ℤ) : Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (matrixAux_234 f d m).det := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hAlgIndependentEq_2 : LinearIndependent ℤ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) := by
    have h := hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    convert h using 1
    funext a
    simp
  have hAlgIndependentEqRestrict : LinearIndependent ℚ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hAlgIndependentEq_2
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let B : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hAlgIndependentEqRestrict (by simp [hrank])
  have hB : ∀ a, B a = (algebraMap (𝓞 F) F θ) ^ (a : ℕ) := fun a => by simp [B]
  have hx : ∀ j, algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j
      = ∑ i : Fin d, ((matrixAux_234 f d m i j : ℤ) : ℚ) • B i := by
    intro j
    rw [hB j, ← map_pow, ← map_mul, sumEqMatrix_10 θ hf hd hd1Aux oneLeExpExp m j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_pow, hB i]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)))
      = (matrixAux_234 f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  have := RingHom.map_det (Int.castRingHom ℚ) (matrixAux_234 f d m)
  simpa using this.symm
/-- 给出 intHt ((mvPolyAux_729 f d).coeff e) 的上界。 -/ theorem mvPolyLeNormFormConstant (F : Type) [Field F] [NumberField F] (d : ℕ) {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (coeffAux_64 : ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F)
    (e : Fin d →₀ ℕ) : intHt ((mvPolyAux_729 f d).coeff e) ≤ normFormConstant d * logDiscr_7 F := by
  have hX1 : 1 ≤ logDiscr_7 F := by
    unfold logDiscr_7
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc0 : 0 ≤ (primitiveElementConstant d : ℝ) * logDiscr_7 F := by positivity
  have hE1 : 1 ≤ Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F) := by linarith [Real.add_one_le_exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)]
  have hE : ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F) := fun i =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (coeffAux_64 i))
  have cofNorm : (1 : ℝ) ≤ (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hell : ∀ i j a, |(polynomialCoeff_7 f d i j a : ℝ)| ≤ (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1) := by
    intro i j a
    have hi := i.isLt
    have hj := j.isLt
    have ha := a.isLt
    unfold polynomialCoeff_7
    exact (polynomialLePow_5 hf hd hd1Aux (by linarith) hE _ _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hc := mvPolyCoeff_14 f d _ (by linarith) hell e
  have hK1 : (1 : ℝ) ≤ ((d.factorial * d ^ d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d ^ d := Nat.mul_pos (Nat.factorial_pos d) (pow_pos (by omega) d)
    exact_mod_cast this
  have hKle : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * d) := by
    have : d.factorial * d ^ d ≤ d ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow d)
    exact_mod_cast this
  have hOneLeMul_2 : 1 ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1)) ^ d :=
    one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ cofNorm)
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have realAux_80 : Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    calc Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.log ((d : ℝ) ^ (2 * d)) := Real.log_le_log (by linarith) hKle
      _ = ((2 * d : ℕ) : ℝ) * Real.log d := Real.log_pow _ _
      _ ≤ ((2 * d : ℕ) : ℝ) * ((d : ℝ) - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ 2 * (d : ℝ) ^ 2 := by push_cast; nlinarith
  have hLog20 : Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
    calc Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F))
        ≤ Real.log (2 * Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      _ ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
  have hLogNonneg : 0 ≤ Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) := Real.log_nonneg (by linarith)
  unfold intHt
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc Real.log (max 1 |((mvPolyAux_729 f d).coeff e : ℝ)|)
      ≤ Real.log (((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1)) ^ d) :=
        Real.log_le_log (by positivity) (max_le hOneLeMul_2 hc)
    _ = Real.log ((d.factorial * d ^ d : ℕ) : ℝ)
        + (d : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F))) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ 2 * (d : ℝ) ^ 2 + (d : ℝ) * (((d : ℝ) - 1) * (1 + 16 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F)) := by
        have hPrimitiveElementConstantEqUnfold : (primitiveElementConstant d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant; push_cast; ring
        rw [Nat.cast_sub hd1Aux, Nat.cast_one]
        have hLogEqBy_258 : Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ≤ 1 + 16 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
          calc _ ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := hLog20
            _ = _ := by rw [hPrimitiveElementConstantEqUnfold]
        have hd0Aux : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        gcongr
    _ ≤ (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3) * logDiscr_7 F := by
        have h3 : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by positivity
        have h4 : 0 ≤ (d : ℝ) ^ 2 * (logDiscr_7 F - 1) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
    _ ≤ (normFormConstant d : ℝ) * logDiscr_7 F := by
        have hNormFormConstantEqUnfold : (normFormConstant d : ℝ) = 16 * ((d : ℝ) + 2) ^ 5 := by unfold normFormConstant; push_cast; ring
        rw [hNormFormConstantEqUnfold]
        have aevalEqEvalEval : 16 * ((d : ℝ) + 2) ^ 5 - (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3)
            = 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by ring
        have hp0 : 0 ≤ 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by
          positivity
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
end ModByMonicEqOfDvdSubModByMonicEqTheory
open ModByMonicEqOfDvdSubModByMonicEqTheory in
/-- 借助整数运算证明条件 NumFieldPolyCond_20。 -/ theorem finrankFinrankPos_28 : NumFieldPolyCond_20 := by
  intro F _ _ d θ f Δ co hT
  have hd1Aux : 1 ≤ d := by
    have h0 : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [hT.rank] at h0
    omega
  refine ⟨mvPolyAux_729 f d, mvPolyLeD_4 f d, fun e => mvPolyLeNormFormConstant F d hT.monic hT.hNatDegreeEqD hd1Aux hT.hCoeffLePrimitiveElementConstant e, fun m => ?_⟩
  rw [mvPolyEqMatrix_15, lamEq_9 F d θ hT.monic hT.hNatDegreeEqD hd1Aux hT.root hT.rank hT.indep m]
end Arithmetic
end
end

section -- P.M28980
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
namespace AbsAbsCoeffRenameEqZeroTheory
/-- 化简后得到 intHt 0 = 0。 -/ theorem valueEqZero_439 : intHt 0 = 0 := by simp [intHt]
/-- 改写后证明 intHt (x * y) ≤ intHt x + intHt y。 -/ theorem arithmeticBound (x y : ℤ) : intHt (x * y) ≤ intHt x + intHt y := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
/-- 证明 intHt x ≤ intHt y。 -/ theorem unfoldLogLeLogLe_2 {x y : ℤ} (h : |x| ≤ |y|) : intHt x ≤ intHt y := by
  unfold intHt
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h
/-- 改写后证明 intHt |x| = intHt x。 -/ theorem unfoldCastAbsEq (x : ℤ) : intHt |x| = intHt x := by
  unfold intHt
  rw [Int.cast_abs, abs_abs]
/-- 用归纳法证明 intHt (x ^ n) ≤ n * intHt x。 -/ theorem powLeMul_5 (x : ℤ) (n : ℕ) : intHt (x ^ n) ≤ n * intHt x := by
  induction n with
  | zero => simp [intHt]
  | succ n ih =>
    rw [pow_succ]
    have := arithmeticBound (x ^ n) x
    push_cast
    linarith
/-- 分情况证明 intHt ((if b then 1 else -1) * r) = intHt r。 -/ theorem mulEq_559 (b : Prop) [Decidable b] (r : ℤ) : intHt ((if b then 1 else -1) * r) = intHt r := by
  split_ifs
  · rw [one_mul]
  · unfold intHt
    rw [neg_one_mul, Int.cast_neg, abs_neg]
/-- 证明 1 ≤ primitiveElementConstant k。 -/
theorem oneLePrimitiveElementConstant (k : ℕ) : 1 ≤ primitiveElementConstant k := Nat.succ_le_of_lt (by unfold primitiveElementConstant; positivity)
/-- 给出 primitiveElementConstant d 的上界。 -/ theorem primitiveElementConstantBound_3 {d k : ℕ} (h : d ≤ k) : primitiveElementConstant d ≤ primitiveElementConstant k := by
  unfold primitiveElementConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
/-- 借助整数运算证明 normFormConstant d ≤ normFormConstant k。 -/ theorem normFormConstantBound {d k : ℕ} (h : d ≤ k) : normFormConstant d ≤ normFormConstant k := by
  unfold normFormConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
/-- 借助整数运算证明 kappa1 d k ≤ kappa1 k k。 -/ theorem unfoldMulLeMulLeftLe {d k : ℕ} (h : d ≤ k) : kappa1 d k ≤ kappa1 k k := by
  unfold kappa1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
/-- 以 blockSize k 为上界。 -/ theorem primitiveElementConstantLeBlock (k : ℕ) : 32 * (k + 1) ^ 2 * primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  exact Nat.mul_le_mul_left _ (by omega)
/-- 给出 kappa1 k k + primitiveElementConstant k 的上界。 -/ theorem primitiveElementConstantLeBlock_2 (k : ℕ) : kappa1 k k + primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc kappa1 k k + primitiveElementConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul_right _ h1
/-- 逐步推得 normFormConstant k ≤ blockSize k。 -/ theorem normFormConstantLeBlockSize (k : ℕ) : normFormConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc normFormConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)    := Nat.mul_le_mul_right _ h1
/-- 逐步推得乘方的比较关系。 -/ theorem primitiveElementConstantLeBlock_3 {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * primitiveElementConstant d ≤ blockSize k ∧ kappa1 d k + 1 ≤ blockSize k ∧ normFormConstant d ≤ blockSize k ∧ 20 * d * primitiveElementConstant d ≤ blockSize k ∧
      2 * k + 2 ≤ blockSize k ∧ primitiveElementConstant d ≤ blockSize k := by
  have b := primitiveElementConstantLeBlock k
  have c1 := primitiveElementConstantBound_3 hdk
  have t1 := oneLePrimitiveElementConstant k
  have kkA : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * primitiveElementConstant d ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (normFormConstantBound hdk).trans (normFormConstantLeBlockSize k), ?_, ?_, ?_⟩
  · have := unfoldMulLeMulLeftLe (k := k) hdk
    have := primitiveElementConstantLeBlock_2 k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans kkA))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k := Nat.mul_le_mul_left _ t1
    have e3A : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : primitiveElementConstant d ≤ 20 * k ^ 2 * primitiveElementConstant d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)
/-- 求出 ((eval g P : ℤ) : R) 的等价表达式。 -/ theorem castRingHomEqEval {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all
/-- 求出 eval g (aeval h P) 的等价表达式。 -/ theorem evalEq_147 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
/-- 求出 eval (fun l => Δ * x l) (evalNe2 Δ e P) 的等价表达式。 -/ theorem evalDistinctEqEval_2 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (evalNe2 Δ e P) = Δ ^ e * eval x P := by
  unfold evalNe2
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hdegAux : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hdegAux]
  rw [this]
  ring
/-- 求出 Algebra.norm ℤ ((Δ : 𝓞 F)) 的等价表达式。 -/ theorem normEqFinrank_3 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1
end AbsAbsCoeffRenameEqZeroTheory
open AbsAbsCoeffRenameEqZeroTheory in
/-- 分情况证明条件 NumFieldPolyCond_19。 -/ theorem pairEq_10 : NumFieldPolyCond_19 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk hn0Aux hnk _ hTotalDegreeLeD succLeOfLt hEvalEqNorm normAux_3 succLeOfLt_3 succLeOfLt_2 hC hJ₀ hJA hz hρ hst hM hMJ
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, f3A, f4, f5, pairEq_2⟩ := primitiveElementConstantLeBlock_3 hdk hk
  have hD : 1 ≤ logDiscr_7 F := oneLeLogDiscr F
  have hD0 : 0 ≤ logDiscr_7 F := by linarith only [hD]
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (blockSize k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (blockSizePos k)
  have hWdef : (((Q + 1) * blockSize k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (blockSize k : ℝ) := by push_cast; ring
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hWD : (((Q + 1) * blockSize k : ℕ) : ℝ) * logDiscr_7 F ≤ J := hJA
  have num5 : (blockSize k : ℝ) * logDiscr_7 F ≤ J := by
    have : (blockSize k : ℝ) ≤ (((Q + 1) * blockSize k : ℕ) : ℝ) := by
      rw [hWdef]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [hAevalGtElim])
    exact (mul_le_mul_of_nonneg_right this hD0).trans hWD
  have hJ0Aux : 0 < J := by nlinarith only [num5, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ blockSize k → (c : ℝ) * logDiscr_7 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans num5
  have hQ : ∀ y : ℝ, y ≤ (blockSize k : ℝ) * logDiscr_7 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((blockSize k : ℝ) * logDiscr_7 F) := mul_le_mul_of_nonneg_left hy hAevalGtElim
    have h2 : 0 ≤ (blockSize k : ℝ) * logDiscr_7 F := mul_nonneg (by positivity) hD0
    rw [hWdef] at hWD
    linarith only [h1, h2, hWD]
  -- 用 W 代表上式，随后只需处理这个新变量。
  generalize hTotalDegreeLeG : (((Q + 1) * blockSize k : ℕ) : ℝ) = W at hWdef hWD succLeOfLt_3
  have aevalDerivative_7 : arithmeticAux_66 k * J = J / (20 * (k : ℝ) ^ 2) := by unfold arithmeticAux_66; ring
  have hByEq_381 : arithmeticAux_66 k ≤ 1 / 20 := by
    unfold arithmeticAux_66
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hValueEqZero_15]
  have hUnfoldEq_24 : 0 ≤ arithmeticAux_66 k := by unfold arithmeticAux_66; positivity
  have hzC : ∀ q : ι × Fin d, intHt (co (z q.1) q.2) ≤ (τ q.1 + arithmeticAux_66 k) * J ∧ τ q.1 + arithmeticAux_66 k ≤ 1 / 4 := by
    intro q
    have h1 := hT.hLogBound_22 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (primitiveElementConstant d : ℝ) * logDiscr_7 F ≤ arithmeticAux_66 k * J := by
      rw [aevalDerivative_7, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, hByEq_381]⟩
  have algebraMapAux_170 : ∀ q : κ × Fin d, CharZeroH (blockSize k) Q J (ρ' q) := by
    intro q
    refine ⟨(normAux_3 q).trans (by omega), fun m => ?_⟩
    have h1 := succLeOfLt_3 q m
    have hWpos : 0 < W := by rw [hWdef]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg hJ0Aux.le hWpos.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J hWpos.ne'
    have hDx : logDiscr_7 F ≤ J / W := by rw [le_div_iff₀ hWpos]; linarith only [hWD]
    have c2 : (1 : ℝ) + kappa1 d k ≤ blockSize k := by exact_mod_cast (by omega : 1 + kappa1 d k ≤ blockSize k)
    have h2 : (kappa1 d k : ℝ) * logDiscr_7 F ≤ kappa1 d k * (J / W) := mul_le_mul_of_nonneg_left hDx (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + kappa1 d k) * (J / W) ≤ blockSize k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : intHt ((ρ' q).coeff m) ≤ blockSize k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * intHt ((ρ' q).coeff m) ≤ Q * (blockSize k * (J / W)) := mul_le_mul_of_nonneg_left h4 hAevalGtElim
    have hBlockSizeEqHWdef : ((Q : ℝ) + 1) * blockSize k * (J / W) = J := by rw [← hWdef]; exact hxW
    have h6Aux : 0 ≤ (blockSize k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, hBlockSizeEqHWdef, h6Aux]
  have hzeroA : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (succLeOfLt_2 i)
    rw [evalEq_147] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, evalDistinctEqEval_2 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, castRingHomEqEval]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [hEvalEqNorm, ← hT.coord x, map_mul, normEqFinrank_3, hT.rank]
  have hUMemO : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold mvPolyAux_367
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hCardBoundEqBy : ∀ j < s, (∀ _f : Unit, CharZeroH (blockSize k) Q J (mvPolyAux_367 co Nf z u j) ∧ g j ≤ blockSize k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j) ∧ intHt (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j))) ∧ 0 ≤ γ j + arithmeticAux_66 k * k ∧
      γ j + arithmeticAux_66 k * k + 1 / (blockSize k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) * (intHt (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, hNLeJ, hValueNonneg_24, hMatBd⟩ := hst j hj
    have inlInr : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, valueEqZero_439, zero_div, mul_zero] at hMatBd
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatBd, hValueNonneg_24, this]
    have hv0Aux : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) inlInr
    have hlowAux : intHt (Algebra.norm ℤ (z (u j))) ≤ intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply unfoldLogLeLogLe_2
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have hupAux : intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := arithmeticBound (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := powLeMul_5 Δ d
      have e3A : (d : ℝ) * intHt Δ ≤ d * (primitiveElementConstant d * logDiscr_7 F) := mul_le_mul_of_nonneg_left hT.hPrimitiveElementConstantBound (Nat.cast_nonneg _)
      have e4 := hA _ f4
      push_cast at e4
      linarith only [e1, e2, e3A, e4, hNLeJ]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      (add_nonneg) hValueNonneg_24 (mul_nonneg hUnfoldEq_24 (Nat.cast_nonneg _)), ?_⟩
    · unfold mvPolyAux_367
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold mvPolyAux_367
      rw [coeff_C_mul, mulEq_559]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : intHt ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ normFormConstant d * logDiscr_7 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact succLeOfLt b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), valueEqZero_439]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (normFormConstant d : ℝ) ≤ blockSize k := by exact_mod_cast f3A
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [hUMemO]
      exact abs_pos.mpr hv0Aux
    · rw [hUMemO, unfoldCastAbsEq]
      exact hupAux
    · rw [Fintype.sum_unique, hUMemO, unfoldCastAbsEq]
      have hk0Aux : (k : ℝ) ≠ 0 := by positivity
      have e1 : arithmeticAux_66 k * k = 1 / 20 * (1 / k) := by
        unfold arithmeticAux_66
        field_simp
      have hAddLePmin : (2 * k : ℝ) ≤ blockSize k := by exact_mod_cast (by omega : 2 * k ≤ blockSize k)
      have e2 : 1 / (blockSize k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) hAddLePmin
      have e3A : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (intHt (Algebra.norm ℤ (z (u j))) / J) ≤ (g j : ℝ) * (intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlowAux hJ0Aux.le) (Nat.cast_nonneg _)
      have hk1Aux : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatBd, e1, e2, e3A, hmono, hk1Aux]
  have hMC : intHt (M * Δ) ≤ (blockSize k : ℝ) * J := by
    have e1 := arithmeticBound M Δ
    have e2 := hT.hPrimitiveElementConstantBound
    have e3A := hA _ pairEq_2
    have e4 : ((k : ℝ) + 1) * J ≤ blockSize k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ blockSize k)) hJ0Aux.le
    linarith only [e1, e2, e3A, e4, hMJ]
  obtain ⟨p, hp, hPDvdM, hpk, hvAux⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => mvPolyAux_367 co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨algebraMapAux_170 q, hzeroA q⟩) hCardBoundEqBy (mul_ne_zero hM hT.ne) hMC
  exact ⟨p, hp, hPDvdM, hpk, fun G hG => hvAux G hG⟩
end Arithmetic
end
end

section -- P.M54797
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace EmbeddingsMatrixDiscrIsIntegralTheory
open NumberField
/-- 给出 ‖A.det‖ 的上界。 -/ theorem detLeCard_28 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i j, ‖A i j‖ ≤ c) : ‖A.det‖ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n := by
  rw [Matrix.det_apply']
  have perm11 : (Fintype.card (Equiv.Perm n) : ℝ) ≤ (Fintype.card n : ℝ) ^ Fintype.card n := by
    have h : Fintype.card (Equiv.Perm n) ≤ Fintype.card (n → n) := Fintype.card_le_of_injective (fun σ : Equiv.Perm n => (σ : n → n)) DFunLike.coe_injective
    rw [Fintype.card_fun] at h
    exact_mod_cast h
  calc ‖∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖
      ≤ ∑ σ : Equiv.Perm n, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm n, c ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : n, c := by
              gcongr with i
              exact hc _ _
          _ = c ^ Fintype.card n := by simp
    _ = (Fintype.card (Equiv.Perm n) : ℝ) * c ^ Fintype.card n := by simp
    _ ≤ (Fintype.card n : ℝ) ^ Fintype.card n * c ^ Fintype.card n := mul_le_mul_of_nonneg_right perm11 (pow_nonneg hc0 _)
/-- 化简后得到 ‖φ y‖ ≤ house y。 -/ theorem normLeMulHeight {F : Type} [Field F] [NumberField F] (φ : F →ₐ[ℚ] ℂ) (y : F) : ‖φ y‖ ≤ house y := by
  unfold house
  have := norm_le_pi_norm (canonicalEmbedding F y) (φ : F →+* ℂ)
  simpa using this
/-- 由定义直接得到 (x : F) = algebraMap (𝓞 F) F x。 -/ theorem aevalEqMvPowerSeries {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl
end EmbeddingsMatrixDiscrIsIntegralTheory
open NumberField
/-- 分情况证明条件 NumFieldPolyCond_12。 -/ theorem logDiscrMax : NumFieldPolyCond_12 := by
  intro F _ _ d θ f Δ hd hmonAux hfd oneLeExpExp hind hθ hΔ hArithLeAdd x v hx a
  have hX1 : 1 ≤ logDiscr_7 F := oneLeLogDiscr F
  have : Nonempty (Fin d) := ⟨a⟩
  set H : ℝ := max 1 (house (θ : F)) with hH
  set X : ℝ := max 1 (house (x : F)) with hAlgEqEval
  have exp149 : 1 ≤ H := le_max_left _ _
  have hLeMaxLeftEq_20 : 1 ≤ X := le_max_left _ _
  have hZImpl : LinearIndependent ℤ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := by
    have h := hind.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective (𝓞 F) F))
    convert h using 1
    funext j
    simp
  have hQ : LinearIndependent ℚ (fun a : Fin d => ((θ : F) ^ (a : ℕ))) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZImpl
  let b : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hd])
  have hb : ∀ j, b j = (θ : F) ^ (j : ℕ) := fun j => by simp [b]
  have hcard : Fintype.card (Fin d) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, hd, Fintype.card_fin]
  let e : Fin d ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let M : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => e i ((θ : F) ^ (j : ℕ))
  have hM : Algebra.embeddingsMatrixReindex ℚ ℂ b e = M.transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, M, hb]
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  rw [hM, Matrix.det_transpose] at hdisc
  have hint : IsIntegral ℤ (Algebra.discr ℚ b) := by
    refine Algebra.discr_isIntegral ℚ (fun j => ?_)
    rw [hb]
    exact (RingOfIntegers.isIntegral_coe θ).pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hn0Aux : n ≠ 0 := by
    rintro rfl
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [← hn]
    simp
  have hdetAux : 1 ≤ ‖M.det‖ := by
    have h2 : ‖M.det‖ ^ 2 = |(n : ℝ)| := by
      rw [← norm_pow, ← hdisc, ← hn]
      simp
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0Aux
    nlinarith [norm_nonneg M.det]
  have hEval6 : ∀ i, (Δ : ℂ) * e i (x : F) = ∑ j, M i j * (v j : ℂ) := by
    intro i
    have h := congrArg (fun y : 𝓞 F => e i (algebraMap (𝓞 F) F y)) hx
    simp only [map_mul, map_intCast, map_sum, zsmul_eq_mul, map_pow] at h
    rw [EmbeddingsMatrixDiscrIsIntegralTheory.aevalEqMvPowerSeries x, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [M, mul_comm]
  have periodPair : M.mulVec (fun j => (v j : ℂ)) = fun i => (Δ : ℂ) * e i (x : F) := by
    funext i
    rw [hEval6 i]
    rfl
  have hcrAux : M.det • (fun j => (v j : ℂ)) = M.adjugate.mulVec (fun i => (Δ : ℂ) * e i (x : F)) := by
    rw [← periodPair, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  have hca : M.det * (v a : ℂ) = ∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F)) := by
    have h := congrFun hcrAux a
    simpa [Matrix.mulVec, dotProduct] using h
  have realAux_46 : 0 < H := lt_of_lt_of_le one_pos exp149
  have hXPos : 0 < X := lt_of_lt_of_le one_pos hLeMaxLeftEq_20
  have hNormLeX : ∀ i j, ‖M i j‖ ≤ H ^ d := by
    intro i j
    simp only [M, Matrix.of_apply, map_pow, norm_pow]
    calc ‖e i (θ : F)‖ ^ (j : ℕ) ≤ H ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) ((EmbeddingsMatrixDiscrIsIntegralTheory.normLeMulHeight (e i) _).trans (le_max_right _ _)) _
      _ ≤ H ^ d := pow_le_pow_right₀ exp149 (le_of_lt j.isLt)
  have hadj : ∀ i, ‖M.adjugate a i‖ ≤ (d : ℝ) ^ d * (H ^ d) ^ d := by
    intro i
    rw [Matrix.adjugate_apply]
    have hc : ∀ k l, ‖M.updateRow i (Pi.single a 1) k l‖ ≤ H ^ d := by
      intro k l
      by_cases hk : k = i
      · subst hk
        rw [Matrix.updateRow_self]
        have h1 : ‖(Pi.single a (1 : ℂ) : Fin d → ℂ) l‖ ≤ 1 := by
          by_cases hl : l = a
          · subst hl
            simp
          · simp [hl]
        exact h1.trans (one_le_pow₀ exp149)
      · rw [Matrix.updateRow_ne hk]
        exact hNormLeX k l
    have h := EmbeddingsMatrixDiscrIsIntegralTheory.detLeCard_28 _ (H ^ d) (le_of_lt (pow_pos realAux_46 _)) hc
    simpa [Fintype.card_fin] using h
  have hw : ∀ i, ‖(Δ : ℂ) * e i (x : F)‖ ≤ max 1 |(Δ : ℝ)| * X := by
    intro i
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (le_max_right _ _) ((EmbeddingsMatrixDiscrIsIntegralTheory.normLeMulHeight (e i) _).trans (le_max_right _ _))
      (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))
  have hbound : |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
    have h1 : ‖M.det * (v a : ℂ)‖ ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
      rw [hca]
      calc ‖∑ i, M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖
          ≤ ∑ i, ‖M.adjugate a i * ((Δ : ℂ) * e i (x : F))‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hadj i) (hw i) (norm_nonneg _) (le_trans (norm_nonneg _) (hadj i))
        _ = (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    rw [norm_mul, Complex.norm_intCast] at h1
    have h2 : |(v a : ℝ)| ≤ ‖M.det‖ * |(v a : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hdetAux
    linarith
  have hd1Aux : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact a.elim0)
    exact_mod_cast this
  have hDPos : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd1Aux
  have hCPos : (0 : ℝ) < max 1 |(Δ : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hBLtP : (0 : ℝ) < (d : ℝ) ^ d := pow_pos hDPos _
  have hHp : (0 : ℝ) < (H ^ d) ^ d := pow_pos (pow_pos realAux_46 _) _
  have hR1 : (1 : ℝ) ≤ (d : ℝ) ^ d * (H ^ d) ^ d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1Aux) (one_le_pow₀ (one_le_pow₀ exp149))
  have hmax : max 1 |(v a : ℝ)| ≤ (d : ℝ) * ((d : ℝ) ^ d * (H ^ d) ^ d) * (max 1 |(Δ : ℝ)| * X) :=
    max_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Aux hR1)
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hLeMaxLeftEq_20)) hbound
  have hL : Real.log (max 1 |(v a : ℝ)|) ≤ Real.log (d : ℝ) + ((d : ℝ) * Real.log d + (d : ℝ) * ((d : ℝ) * Real.log H))
      + (Real.log (max 1 |(Δ : ℝ)|) + Real.log X) := by
    have h := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    rw [Real.log_mul (mul_ne_zero hDPos.ne' (mul_ne_zero hBLtP.ne' hHp.ne')) (mul_ne_zero hCPos.ne' hXPos.ne'),
      Real.log_mul hDPos.ne' (mul_ne_zero hBLtP.ne' hHp.ne'), Real.log_mul hBLtP.ne' hHp.ne', Real.log_mul hCPos.ne' hXPos.ne'] at h
    simp only [Real.log_pow] at h
    exact h
  have hLogEqBy : Real.log (d : ℝ) ≤ d := by
    have := Real.log_le_sub_one_of_pos hDPos
    linarith
  have hLogEqLogNonneg_19 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1Aux
  have logDiscr_22 : Real.log H ≤ 2 * ((d : ℝ) + 1) * logDiscr_7 F := hθ
  have hLogEq_185 : Real.log (max 1 |(Δ : ℝ)|) ≤ 4 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := hArithLeAdd
  have hc : (primitiveElementConstant d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by
    unfold primitiveElementConstant
    push_cast
    ring
  have hd0Aux : (0 : ℝ) ≤ d := le_of_lt hDPos
  have t1 : (d : ℝ) * Real.log d ≤ (d : ℝ) * d := mul_le_mul_of_nonneg_left hLogEqBy hd0Aux
  have t2 : (d : ℝ) * ((d : ℝ) * Real.log H) ≤ (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logDiscr_22 hd0Aux) hd0Aux
  have t3A : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
    have h1 : (d : ℝ) + (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
    have h2 : ((d : ℝ) + 1) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have univPiFinset : (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) ≤ 2 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
    have h1 : (d : ℝ) * d ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1) * logDiscr_7 F := mul_nonneg (by positivity) (by linarith)
    calc (d : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) + 1) * logDiscr_7 F)) = ((d : ℝ) * d) * (2 * ((d : ℝ) + 1) * logDiscr_7 F) := by ring
      _ ≤ ((d : ℝ) + 1) ^ 2 * (2 * ((d : ℝ) + 1) * logDiscr_7 F) := mul_le_mul_of_nonneg_right h1 h2
      _ = 2 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by ring
  show Real.log (max 1 |(v a : ℝ)|) ≤ Real.log X + (primitiveElementConstant d : ℝ) * logDiscr_7 F
  rw [hc]
  have ltOfLeOfNeSubAddCancel : 0 ≤ ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := mul_nonneg (by positivity) (by linarith)
  linarith
end Arithmetic
end
end

section -- P.M89042
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF NumberField
/-- 给出 4 * ((d : ℝ) + 1) ^ 3 的上界。 -/ theorem powLePrimitiveElementConstant (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith
/-- 给出 2 * ((d : ℝ) + 1) 的上界。 -/ theorem addLePrimitiveElementConstant (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith
/-- 逐点验证条件 ArithCond_298。 -/ theorem logDiscrZeroLeOne : ArithCond_298 := by
  intro coeToRingHomAux_2 hMin hMulEqBy_2 hAnalyticAtLeMax F _ _ d hd
  have hX : 0 ≤ logDiscr_7 F := zero_le_one.trans (oneLeLogDiscr F)
  obtain ⟨θ, hdegAux, hθ⟩ := coeToRingHomAux_2 F d hd
  obtain ⟨f, hmonAux, hfd, oneLeExpExp, hind, coeffAux_64⟩ := hMin F d θ hd hdegAux hθ
  obtain ⟨Δ, hNeA, hrootsAux_8, hArithLeAdd, hcoord⟩ := hMulEqBy_2 F d θ f hd hmonAux hfd oneLeExpExp hind hθ
  choose c hc using hcoord
  have huniq : ∀ v w : Fin d → ℤ, ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have haddAux : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c haddAux
  have hcoAux : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := hmonAux
      hNatDegreeEqD := hfd
      root := oneLeExpExp
      indep := hind
      norm2 := hrootsAux_8
      ne := hNeA
      hPrimitiveElementConstantBound := le_trans hArithLeAdd (mul_le_mul_of_nonneg_right (powLePrimitiveElementConstant d) hX)
      hCoeffLePrimitiveElementConstant := coeffAux_64
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (addLePrimitiveElementConstant d) hX)
      coord := fun x => by rw [hcoAux]; exact hc x
      hLogBound_22 := fun x a => by
        rw [hcoAux]
        exact hAnalyticAtLeMax F d θ f Δ hd hmonAux hfd oneLeExpExp hind hθ hNeA hArithLeAdd x (c x) (hc x) a }
end Arithmetic
end
end

section -- P.M22165
noncomputable section
namespace Arithmetic.F
open NumberField Module IsDedekindDomain Arithmetic.modularCard
namespace DvdOfMemNormalizedFactorsCoprimeOfTheory
variable {F : Type} [Field F] [NumberField F]
/-- 用绝对范数定义 wt。 -/ def wt (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
/-- 证明 wt v 非负。 -/ theorem valNonneg26 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ wt v := Real.log_natCast_nonneg _
/-- 记录与赋值有关的约束。 -/ def notInPr (x : F) (v : HeightOneSpectrum (𝓞 F)) : Prop := v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1
/-- 证明 v.valuation F (a : F) ≤ 1。 -/ theorem valLeMul2 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) ≤ 1 := v.valuation_le_one a
/-- 证明赋值的等价条件。 -/ theorem comapIffVal_14 (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) < 1 ↔ a ∈ v.asIdeal :=
  v.valuation_lt_one_iff_mem a
/-- 由双向不等式得到赋值的等价条件。 -/ theorem evalEqC (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : v.valuation F (a : F) = 1 ↔ a ∉ v.asIdeal := by
  rw [← comapIffVal_14, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (valLeMul2 v a) h⟩
/-- 选取 T 使 v ∈ T。 -/ theorem vMemT_2 {y : 𝓞 F} (hy : y ≠ 0) : ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v hvAux =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 hvAux)⟩
open Classical in
/-- 用反证法证明左端表达式等于 ∑ v ∈ T, if notInPr x v then wt v else 0。 -/ theorem finrankEqNotInPrime (x : F) {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, notInPr x v → v ∈ T) :
    finrank ℚ F * AbcStatement.logarithmicRadical x = ∑ v ∈ T, if notInPr x v then wt v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have e : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) = if notInPr x v then wt v else 0 := fun v =>
    finsum_eq_if (p := notInPr x v) (x := wt v)
  rw [AbcStatement.logarithmicRadical, mul_div_cancel₀ _ hd, finsum_congr e]
  refine finsum_eq_sum_of_support_subset _ fun v hvAux => h v ?_
  by_contra hb
  exact hvAux (if_neg hb)
open Classical in
/-- 给出 ∑ v ∈ T, (if P v then wt v else 0) 的上界。 -/ theorem sumLeLog_24 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) : ∑ v ∈ T, (if P v then wt v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 := fun hJA => mt Ideal.absNorm_eq_zero_iff.1 hJA
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I := Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v hvAux => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 hvAux).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, wt v = Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v hvAux => (h3 v hvAux).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)
open Classical in
/-- 利用外延性证明理想的比较关系。 -/ theorem idealLeAsIdeal_4 {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    uniqueFactorMonoidAux (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then wt v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), wt v = ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal), Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, uniqueFactorMonoidAux]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩
/-- 清除分母后证明赋值的等价条件。 -/ theorem valuationIff_82 (v : HeightOneSpectrum (𝓞 F)) {a c : 𝓞 F} (hc : c ≠ 0) :
    (v.valuation F ((a : F) / c) = 1 ↔ v.valuation F (a : F) = v.valuation F (c : F)) ∧
    (v.valuation F ((a : F) / c - 1) = 1 ↔ v.valuation F ((c - a : 𝓞 F) : F) = v.valuation F (c : F)) := by
  have hc' : (c : F) ≠ 0 := by exact_mod_cast hc
  have h0 : v.valuation F (c : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hc'
  have e : (a : F) / c - 1 = -(((c - a : 𝓞 F) : F) / c) := by
    push_cast
    field_simp
    ring
  rw [e, Valuation.map_neg, map_div₀, map_div₀, div_eq_one_iff_eq h0, div_eq_one_iff_eq h0]
  exact ⟨Iff.rfl, Iff.rfl⟩
/-- 用反证法证明 a * (c - a) * c ∈ v.asIdeal。 -/ theorem mulMemAsIdeal_3 {a c : 𝓞 F} (hc : c ≠ 0) {v : HeightOneSpectrum (𝓞 F)} (h : notInPr ((a : F) / c) v) :
    a * (c - a) * c ∈ v.asIdeal := by
  by_contra hn
  have h1 := (evalEqC v a).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := (evalEqC v (c - a)).2 fun h => hn (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := (evalEqC v c).2 fun h => hn (v.asIdeal.mul_mem_left _ h)
  rcases h with h | h
  · exact h ((valuationIff_82 v hc).1.2 (h1.trans h3.symm))
  · exact h ((valuationIff_82 v hc).2.2 (h2.trans h3.symm))
end DvdOfMemNormalizedFactorsCoprimeOfTheory
open DvdOfMemNormalizedFactorsCoprimeOfTheory
/-- 分情况证明条件 CastRingHomSeparableCond_2。 -/ theorem mulNeZeroIdeal : CastRingHomSeparableCond_2 := by
  classical
  intro F _ _ a c ha hc hb
  obtain ⟨T, hT⟩ := vMemT_2 (mul_ne_zero (mul_ne_zero ha hb) hc)
  have hJA : (Ideal.span {a, c} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hc (Ideal.span_eq_bot.1 h c (by simp))
  have h1 := idealLeAsIdeal_4 (y := a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_right _ h))
  have h2 := idealLeAsIdeal_4 (y := c - a) fun v h => hT v (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ h))
  have h3 := idealLeAsIdeal_4 (y := c) fun v h => hT v (v.asIdeal.mul_mem_left _ h)
  have h4 := sumLeLog_24 hJA T (P := fun v => Ideal.span {a, c} ≤ v.asIdeal) fun _ h => h
  rw [finrankEqNotInPrime _ fun v h => hT v (mulMemAsIdeal_3 hc h)]
  refine (add_le_add (add_le_add h1 h2) h3).trans
    (le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := valNonneg26 v
  -- 按条件 hj 是否成立分支。
  by_cases hj : Ideal.span {a, c} ≤ v.asIdeal
  · rw [if_pos hj]
    split_ifs <;> linarith
  have hac : a ∈ v.asIdeal → c ∈ v.asIdeal → False := fun x y => hj (Ideal.span_le.2 (by
    rintro _ (rfl | rfl)
    exacts [x, y]))
  rw [if_neg hj]
  by_cases pa : a ∈ v.asIdeal
  · have pc : c ∉ v.asIdeal := hac pa
    have pb : c - a ∉ v.asIdeal := fun h => pc (by simpa using v.asIdeal.add_mem h pa)
    have suppLeLog : notInPr ((a : F) / c) v := .inl fun h =>
      (evalEqC v a).1 (((valuationIff_82 v hc).1.1 h).trans ((evalEqC v c).2 pc)) pa
    rw [if_pos pa, if_neg pb, if_neg pc, if_pos suppLeLog]
    linarith
  by_cases pc : c ∈ v.asIdeal
  · have pb : c - a ∉ v.asIdeal := fun h => pa (by simpa using v.asIdeal.sub_mem pc h)
    have suppLeLog : notInPr ((a : F) / c) v := .inl fun h =>
      (evalEqC v c).1 (((valuationIff_82 v hc).1.1 h).symm.trans ((evalEqC v a).2 pa)) pc
    rw [if_neg pa, if_neg pb, if_pos pc, if_pos suppLeLog]
    linarith
  by_cases pb : c - a ∈ v.asIdeal
  · have suppLeLog : notInPr ((a : F) / c) v := .inr fun h =>
      (evalEqC v (c - a)).1 (((valuationIff_82 v hc).2.1 h).trans ((evalEqC v c).2 pc)) pb
    rw [if_neg pa, if_pos pb, if_neg pc, if_pos suppLeLog]
    linarith
  · rw [if_neg pa, if_neg pb, if_neg pc]
    split_ifs <;> linarith
end Arithmetic.F
end
end

section -- P.M07728
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard MvPolynomial
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
namespace NumFieldMvPolyRelInfinite
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r)
/-- 求出 (R.M₁ : 𝓞 F) 的等价表达式。 -/ theorem mulBoundEq_5 : (R.M₁ : 𝓞 F) = (R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.notBallCountable := by
  simp only [M₁]; push_cast; ring
/-- 化简后得到 (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁。 -/ theorem mulEq_998 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring
/-- 求出 R.α ^ r * (R.U * R.a₁) 的等价表达式。 -/ theorem powEqMul : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
  have hz : R.ζ ^ r * R.α ^ r = (R.mulBd : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [mulBoundEq_5]; simp only [a₁]
  linear_combination (R.U * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂) * hz -
    ((R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable) * singleIdentity
/-- 求出 R.β ^ r * (R.V * R.b₁) 的等价表达式。 -/ theorem powEqMul2 : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
  have hx : R.ξ ^ r * R.β ^ r = (R.constantCoeffEqAdd : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [mulBoundEq_5]; simp only [b₁]
  linear_combination (R.V * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂) * hx -
    ((R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable) * evalIdentity
/-- 改写后证明 R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c。 -/ theorem mulEq_70 : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = R.W * R.c₂ := R.polynomialEqMvPolynomial
  rw [mulBoundEq_5]; simp only [c₁]
  linear_combination -((R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb) * polynomialEqMvPolynomial
end NumFieldMvPolyRelInfinite
section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r)
/-- 由定义直接得到 totalDegreeMul R LtA.coeffGt = R.α。 -/ theorem coeffGtEq_13 : totalDegreeMul R LtA.coeffGt = R.α := rfl
/-- 由定义直接得到 totalDegreeMul R LtA.equivPerm_2 = R.β。 -/ theorem equivPermEq_36 : totalDegreeMul R LtA.equivPerm_2 = R.β := rfl
/-- 求出 totalDegreeMul R LtA.aevalEqCoeff 的等价表达式。 -/ theorem mulEq_1146 : totalDegreeMul R LtA.aevalEqCoeff = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
/-- 求出 totalDegreeMul R LtA.b0A 的等价表达式。 -/ theorem mulEq_936 : totalDegreeMul R LtA.b0A = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
/-- 求出 totalDegreeMul R LtA.a 的等价表达式。 -/ theorem mulEq_1178 : totalDegreeMul R LtA.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
/-- 求出 totalDegreeMul R LtA.b 的等价表达式。 -/ theorem mulEq_1045 : totalDegreeMul R LtA.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
/-- 求出 totalDegreeMul R LtA.c 的等价表达式。 -/ theorem mulEq_1282 : totalDegreeMul R LtA.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
/-- 由定义直接得到 totalDegreeMul R LtA.m = (R.μ : 𝓞 F) ^ 2。 -/ theorem powEq_1223 : totalDegreeMul R LtA.m = (R.μ : 𝓞 F) ^ 2 := rfl
/-- 由定义直接得到 totalDegreeMul R LtA.s = R.t₀。 -/ theorem relEq_2 : totalDegreeMul R LtA.s = R.t₀ := rfl
/-- 由定义直接得到 totalDegreeMul R LtA.t = R.s₀ + R.t₀。 -/ theorem addEq_681 : totalDegreeMul R LtA.t = R.s₀ + R.t₀ := rfl
/-- 由定义直接得到 totalDegreeMul R LtA.maxLeRange = R.φ。 -/ theorem relEq : totalDegreeMul R LtA.maxLeRange = R.φ := rfl
/-- 由定义直接得到 totalDegreeMul R (LtA.q 0) = R.t' * R.c₁。 -/ theorem mulEq_1466 : totalDegreeMul R (LtA.q 0) = R.t' * R.c₁ := rfl
/-- 由定义直接得到 totalDegreeMul R (LtA.q 1) = R.s' * R.c₁。 -/ theorem mulEq_1540 : totalDegreeMul R (LtA.q 1) = R.s' * R.c₁ := rfl
/-- 求出 totalDegreeMul R (LtA.q 2) 的等价表达式。 -/ theorem mulEq_1380 : totalDegreeMul R (LtA.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl
/-- 化简后得到 aeval (totalDegreeMul R) (rkEqSm r 0) = R.U。 -/ theorem aevalEq_585 : aeval (totalDegreeMul R) (rkEqSm r 0) = R.U := by
  simp only [rkEqSm, map_prod, map_pow, aeval_X]; rfl
/-- 化简后得到 aeval (totalDegreeMul R) (rkEqSm r 1) = R.V。 -/ theorem aevalEq_677 : aeval (totalDegreeMul R) (rkEqSm r 1) = R.V := by
  simp only [rkEqSm, map_prod, map_pow, aeval_X]; rfl
/-- 化简后得到 aeval (totalDegreeMul R) (rkEqSm r 2) = R.W。 -/ theorem aevalEq_534 : aeval (totalDegreeMul R) (rkEqSm r 2) = R.W := by
  simp only [rkEqSm, map_prod, map_pow, aeval_X]; rfl
/-- 化简后得到 aeval (totalDegreeMul R) (mvP4 r) = R.φ。 -/ theorem aevalEq_512 : aeval (totalDegreeMul R) (mvP4 r) = R.φ := by
  simp only [mvP4, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl
/-- 改写后证明 aeval (totalDegreeMul R) (rel r 0) = 0。 -/ theorem aevalEqZero_135 : aeval (totalDegreeMul R) (rel r 0) = 0 := by
  have e : rel r 0 = X LtA.aevalEqCoeff - rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aevalEq_585, aevalEq_677, aevalEq_534, mulEq_1146, mulEq_1540,
    mulEq_1380, equivPermEq_36, NumFieldMvPolyRelInfinite.s', NumFieldMvPolyRelInfinite.t']
  linear_combination (R.U * R.a₁) * R.mulEq_998 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.mulBoundAux_3 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.mulEq_70 + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.powEqMul2
/-- 改写后证明 aeval (totalDegreeMul R) (rel r 1) = 0。 -/ theorem aevalEqZero_193 : aeval (totalDegreeMul R) (rel r 1) = 0 := by
  have e : rel r 1 = X LtA.b0A - rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aevalEq_585, aevalEq_677, aevalEq_534, mulEq_936, mulEq_1466,
    mulEq_1380, coeffGtEq_13, NumFieldMvPolyRelInfinite.s', NumFieldMvPolyRelInfinite.t']
  linear_combination (R.V * R.b₁) * R.mulEq_998 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.mulBoundAux_3 -
    (R.V * R.t₀ * R.b₁) * R.mulEq_70 + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.powEqMul
/-- 改写后证明 aeval (totalDegreeMul R) (rel r 2) = 0。 -/ theorem aevalEqZero_201 : aeval (totalDegreeMul R) (rel r 2) = 0 := by
  have e : rel r 2 = X LtA.a - X LtA.coeffGt ^ r * X LtA.aevalEqCoeff := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, mulEq_1178, coeffGtEq_13, mulEq_1146]
  linear_combination (-(R.μ : 𝓞 F)) * R.powEqMul
/-- 改写后证明 aeval (totalDegreeMul R) (rel r 3) = 0。 -/ theorem aevalEqZero_182 : aeval (totalDegreeMul R) (rel r 3) = 0 := by
  have e : rel r 3 = X LtA.b - X LtA.equivPerm_2 ^ r * X LtA.b0A := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, mulEq_1045, equivPermEq_36, mulEq_936]
  linear_combination (-(R.μ : 𝓞 F)) * R.powEqMul2
/-- 改写后证明 aeval (totalDegreeMul R) (rel r 4) = 0。 -/ theorem aevalEqZero_195 : aeval (totalDegreeMul R) (rel r 4) = 0 := by
  have e : rel r 4 = X LtA.c - (X LtA.a + X LtA.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, mulEq_1178, mulEq_1045, mulEq_1282]
  ring
/-- 改写后证明 aeval (totalDegreeMul R) (rel r 5) = 0。 -/ theorem aevalEqZero_142 : aeval (totalDegreeMul R) (rel r 5) = 0 := by
  have e : rel r 5 = X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, powEq_1223, relEq_2, addEq_681, mulEq_1178, mulEq_1045]
  linear_combination (R.μ : 𝓞 F) * R.mulEq_998 - ((R.μ : 𝓞 F) * R.M₁) * R.mulBoundAux_3
/-- 改写后证明 aeval (totalDegreeMul R) (rel r 6) = 0。 -/ theorem aevalEqZero_171 : aeval (totalDegreeMul R) (rel r 6) = 0 := by
  have e : rel r 6 = X LtA.maxLeRange - mvP4 r := rfl
  rw [e]
  simp only [map_sub, aeval_X, relEq, aevalEq_512, sub_self]
end
/-- 由 F 推出 NumFieldMvPolyCond_46。 -/ theorem finCasesExacts_3 : NumFieldMvPolyCond_46 := by
  intro F _ _ r R i
  fin_cases i
  exacts [aevalEqZero_135 R, aevalEqZero_193 R, aevalEqZero_201 R, aevalEqZero_182 R, aevalEqZero_195 R, aevalEqZero_142 R, aevalEqZero_171 R]
end Arithmetic.F
end
end

section -- P.M75144
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
section
variable {F : Type} [Field F] [NumberField F]
/-- 用线性估计证明 logDiscr F 非负。 -/ lemma logDiscrNonneg_6 : 0 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
/-- 改写后证明 varLocalHeight x ≤ s。 -/ lemma sBound_11 (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : varLocalHeight x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1
/-- 证明 Real.log (Ideal.absNorm I : ℝ) 非负。 -/ lemma logNonneg_94 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this
end
/-- 清除分母后证明条件 ArithCondCond_43。 -/ theorem unfoldFinrank : ArithCondCond_43 := by
  unfold ArithCondCond_43 NumFieldInfinitePlaceCond_25
  intro matrixCond_93 hIsFractionRingEqHB placeCarrier_2 F _ _ X B hB hX
  have hDPos : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hFderivDistinct : (finrank ℚ F : ℝ) ≠ 0 := hDPos.ne'
  obtain ⟨a', c', hIsFractionRingDivSurjective, hdivAux⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hIsFractionRingDivSurjective
  have blowupAux : (a' : F) / (c' : F) = X := hdivAux
  have hAbsNorm : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hOneStrictBound_4 : (a' : F) = X * c' := by rw [← blowupAux]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hJA⟩ := (Ideal.dvd_iff_le).2 hle
  have hIdealDistinct_8 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJne : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hJA; exact hIdealDistinct_8 hJA
  have hDne : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hJA; exact hIdealDistinct_8 hJA
  have hMulEq_95 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hJA]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ hAbsNorm
    rw [hz', hOneStrictBound_4]; ring
  have hIdealEqPosOfNeZero_4 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hIdealEqBy_12 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hDne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hL0Aux : 0 ≤ L := hL ▸ logNonneg_94 J hJne
  have hExpEqIdeal : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log hIdealEqPosOfNeZero_4]
  have hnorm : logNorm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) = (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hJA, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold logNorm
    rw [← hL, ← Real.log_mul hIdealEqBy_12.ne' hIdealEqPosOfNeZero_4.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hF1Aux := hIsFractionRingEqHB F a' c' hc0
  rw [blowupAux, hS, hnorm] at hF1Aux
  have hRkE : (finrank ℚ F : ℝ) * AbcStatement.ht X = L + S := by linarith
  have hDifferentiableOnStrictBound : L / (finrank ℚ F : ℝ) ≤ AbcStatement.ht X := by
    rw [div_le_iff₀ hDPos, mul_comm]; linarith
  have hELeL : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, hcJ, hExpFinrank, algebraMapAux_149⟩ := matrixCond_93 F J hJne (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hELeL, hExpEqIdeal])
  obtain ⟨a, ha⟩ := hMulEq_95 c hcJ
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hExpFinrank
  have hscAux : 0 ≤ logDiscr F + L / (finrank ℚ F : ℝ) := by
    have := logDiscrNonneg_6 (F := F); have := div_nonneg hL0Aux hDPos.le; linarith
  have hCoeffEqHBound : varLocalHeight c ≤ logDiscr F + L / (finrank ℚ F : ℝ) := by
    refine sBound_11 c _ hscAux fun w => ?_
    rw [Real.exp_add]; exact algebraMapAux_149 w
  have hLogEqBy_76 : varLocalHeight a ≤ B + (logDiscr F + L / (finrank ℚ F : ℝ)) := by
    refine sBound_11 a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (algebraMapAux_149 w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have hMap_2 := hIsFractionRingEqHB F a c hExpFinrank
  rw [hac, hS] at hMap_2
  have hLogNonnegEq_3 := logNonneg_94 (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact hExpFinrank (h c (by simp)))
  have hneg : varLocalHeight (-a) = varLocalHeight a := (placeCarrier_2 F a a).2.2.1
  have hsub : varLocalHeight (c + -a) ≤ max (varLocalHeight c) (varLocalHeight (-a)) + 1 := (placeCarrier_2 F c (-a)).2.1
  have hNBound_5 : logNorm c ≤ (finrank ℚ F : ℝ) * varLocalHeight c := ((placeCarrier_2 F c c).2.2.2.2.2.1 hExpFinrank).2
  have hMulLeMulOfNonnegLeftEq_66 := mul_le_mul_of_nonneg_left hCoeffEqHBound hDPos.le
  rw [mul_add, hELeL] at hMulLeMulOfNonnegLeftEq_66
  refine ⟨a, c, hExpFinrank, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (varLocalHeight c) (varLocalHeight a) ≤ AbcStatement.ht X + logDiscr F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
end Arithmetic.F
end
end

section -- P.M82907
noncomputable section
namespace Arithmetic.F
open NumberField UniqueFactorizationMonoid
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex idlInc down)
namespace ProdMultisetCountCountPosTheory
/-- 化简后得到 ex r (idlInc r v) = v 等条件。 -/ theorem idealInclusionEq_17 {r v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧ down r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, down, h, ↓reduceDIte, ↓reduceIte, this, and_self]
/-- 化简后得到 ex r (idlInc r v) = r 等条件。 -/ theorem idealInclusionEq_14 {r v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ down r v = v / r := by
  simp only [ex, idlInc, down, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
/-- 改写后证明 ex r (idlInc r v) * down r v ≤ v。 -/ theorem idealInclusionLeV {r v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * down r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
/-- 给出 (v : ℝ) - 1 - 2 / r * v 的上界。 -/ theorem mulLeIdealInclusion {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * down r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]
/-- 用连乘积定义 idealAux_22。 -/ def idealAux_22 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j, P ^ down r ((normalizedFactors I).count P)
/-- 证明 (normalizedFactors I).count P 为正。 -/ theorem normalizedFactorsPos {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P := Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
/-- 证明 (Ideal.absNorm P : ℝ) 非零。 -/ theorem idealNeZero_2 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)
/-- 改写后证明绝对范数的归属条件。 -/ theorem logEq_74 (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) : Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) = ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)
/-- 改写后证明连乘积的归属条件。 -/ theorem normalizedFactorsEqI {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)
/-- 求出 ∏ j, idealAux_22 r I j ^ ex r j 的等价表达式。 -/ theorem idealEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, idealAux_22 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset, P ^ (ex r (idlInc r ((normalizedFactors I).count P)) * down r ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => idlInc r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [idealAux_22, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
/-- 改写后证明绝对范数的归属条件。 -/ theorem logEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
        (down r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [idealAux_22]
  exact logEq_74 _ _ fun P hP => idealNeZero_2 (Finset.mem_filter.1 hP).1
end ProdMultisetCountCountPosTheory
open ProdMultisetCountCountPosTheory in
/-- 逐步推得条件 PrimePowerGroupingBound。 -/ theorem group_prime_powers_with_radical_bound : PrimePowerGroupingBound := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨idealAux_22 r I, ?_, ?_⟩
  · rw [idealEqNormalizedFactors]
    conv_rhs => rw [← normalizedFactorsEqI hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (idealInclusionLeV (normalizedFactorsPos hP))
  · have hLogEqArith : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset, ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← normalizedFactorsEqI hI]
      exact logEq_74 _ _ fun P hP => idealNeZero_2 hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset, ((ex r (idlInc r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((down r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [logEqNormalizedFactors, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => idlInc r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, hLogEqArith, uniqueFactorMonoidAux, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := mulLeIdealInclusion hr1 (normalizedFactorsPos hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ)) - Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) * Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
end Arithmetic.F
end
end

section -- P.M30469
noncomputable section
namespace Arithmetic.F
open NumberField Module
section
variable {F : Type} [Field F] [NumberField F]
/-- 化简后得到 AbcStatement.ht (0 : F) = 0。 -/ private theorem abcStatementEqZero_7 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]
/-- 化简后得到 AbcStatement.ht (1 : F) = 0。 -/ private theorem abcStatementEqZero_6 : AbcStatement.ht (1 : F) = 0 := by
  simp [AbcStatement.ht]
/-- 化简后得到 AbcStatement.ht (-1 : F) = 0。 -/ private theorem abcStatementEqZero_5 : AbcStatement.ht (-1 : F) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_neg, Height.logHeight₁_one]
/-- 改写后证明 X ≠ 0 等条件。 -/ private theorem xDistinct_7 (X : F) (h : 5 ≤ AbcStatement.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [abcStatementEqZero_7] at h; norm_num at h
  · rw [abcStatementEqZero_6] at h; norm_num at h
  · rw [abcStatementEqZero_5] at h; norm_num at h
/-- 化简后得到 φ (maxLeRange X) = mvPolyChart (φ X)。 -/ private theorem mapDivMapMulEq_2 (φ : F →+* ℂ) (X : F) : φ (maxLeRange X) = mvPolyChart (φ X) := by
  simp only [maxLeRange, mvPolyChart, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]
/-- 求出 φ (maxLeRange^[k] X) 的等价表达式。 -/ private theorem powEq_1134 (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (maxLeRange^[k] X) = mvPolyChart^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mapDivMapMulEq_2, ih]
/-- 给出 Fintype.card (InfinitePlace F) 的上界。 -/ private theorem cardLeFinrank_17 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h
/-- 构造满足维数条件的 k。 -/ private theorem infinitePlaceLeFinrank_13 (x : F) (hC : ArithCond_161) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖mvPolyChart^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra hNeA
  push_neg at hNeA
  choose g hg using fun i : Fin (finrank ℚ F + 1) => hNeA (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have hvAux : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne hvAux with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := cardLeFinrank_17 (F := F)
  omega
end
/-- 利用单调性证明 (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1)。 -/ private theorem powLeExp_31 (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have e3A : (16 : ℝ) ≤ Real.exp 3 := by
    have memComplSingletonIff_3 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr
section
variable {F : Type} [Field F] [NumberField F]
/-- 用归纳法证明 5 ≤ AbcStatement.ht (maxLeRange^[k] x) 等条件。 -/
private theorem abcStatementBound_20 (hH : NumFieldAbcStatementCond_8) (hN : NumFieldAbcStatementCond_3) (x : F) (hx : 5 ≤ AbcStatement.ht x) (k : ℕ) :
    5 ≤ AbcStatement.ht (maxLeRange^[k] x) ∧ AbcStatement.ht x ≤ AbcStatement.ht (maxLeRange^[k] x) ∧ AbcStatement.ht (maxLeRange^[k] x) + 5 ≤ 2 ^ k * (AbcStatement.ht x + 5) ∧
    AbcStatement.ht x - AbcStatement.logarithmicRadical x - 7 * k ≤ AbcStatement.ht (maxLeRange^[k] x) - AbcStatement.logarithmicRadical (maxLeRange^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, hupAux, hdefAux⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := xDistinct_7 _ h5
    have hHAux := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [hHAux.1], by linarith [hHAux.1], ?_, by linarith [hHAux.1, hN']⟩
    rw [pow_succ]
    linarith [hHAux.2]
end
/-- 清除分母后证明条件 BddDegreeCond_4。 -/ theorem unfoldBddDegree : BddDegreeCond_4 := by
  unfold BddDegreeCond_4 BddDegA
  intro hH hN hC F _ _ x δ hValueNonneg hδ1 hradAux hx
  obtain ⟨k, hk, hw⟩ := infinitePlaceLeFinrank_13 x hC
  obtain ⟨h5, hle, hupAux, hdefAux⟩ := abcStatementBound_20 hH hN x hx k
  obtain ⟨h0, h1, -⟩ := xDistinct_7 _ h5
  refine ⟨maxLeRange^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (maxLeRange^[k] x), powEq_1134]
    exact (hw w).trans (powLeExp_31 _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ AbcStatement.ht x + 5 := by linarith
    have hAddLePmin : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : AbcStatement.ht (maxLeRange^[k] x) ≤ 2 ^ finrank ℚ F * (AbcStatement.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right hAddLePmin hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (maxLeRange^[k] x) ≤ δ * (AbcStatement.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (maxLeRange^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (AbcStatement.ht x + 5)) := mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (AbcStatement.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * AbcStatement.ht x := mul_nonneg hValueNonneg (by linarith)
    nlinarith
end Arithmetic.F
end
end

section -- P.M89463
noncomputable section
namespace Arithmetic.F
/-- 用多项式估计证明 ‖mvPolyChart X‖ * ‖X‖ ≤ 16。 -/ lemma normBoundAux_173 (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖mvPolyChart X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖mvPolyChart X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold mvPolyChart
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
/-- 用多项式估计证明 ‖mvPolyChart Y‖ ≤ 16 * ‖Y‖。 -/ lemma normBoundAux_123 (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖mvPolyChart Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖mvPolyChart Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold mvPolyChart
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have hY0Aux : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith
/-- 给出 ‖mvPolyChart^[m + 1] X‖ * ‖X‖ 的上界。 -/ lemma normLePow_53 (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖mvPolyChart^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have exp148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using normBoundAux_173 X (by linarith)
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    set Y := mvPolyChart^[m + 1] X with hAlgebraMapEqAeval
    have hpowA : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hXPos : 0 < ‖X‖ := by linarith
    have hY0Aux : 0 ≤ ‖Y‖ := norm_nonneg Y
    have hYLeS : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hstepA : mvPolyChart^[m + 1 + 1] X = mvPolyChart Y := by
      rw [Function.iterate_succ_apply']
    rw [hstepA]
    have := normBoundAux_123 Y hYLeS
    calc ‖mvPolyChart Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring
/-- 用反证法证明条件 ArithCond_161。 -/ theorem addCommIterateAddApply : ArithCond_161 := by
  intro d z i j hij hjd hbig
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := mvPolyChart^[i] z with hAlgEqEval
  have hb := normLePow_53 d X hbig m hm
  have exp148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have hpowA : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have hXPos : 0 < ‖X‖ := by linarith
  have hY0Aux : 0 ≤ ‖mvPolyChart^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith
end Arithmetic.F
end
end

section -- P.M62478
noncomputable section
namespace Arithmetic
/-- 证明 BlockSizeCardCond blockSize。 -/ theorem blockSizeAux :
    BlockSizeCardCond blockSize :=
  blockSizeAux_8 (logDiscrZeroLeOne) (finrankEqSum) (isIntegralRingOfIntegers) (mvPolyDistinct_2) (logDiscrMax) (finrankFinrankPos_28) (mvPolyEqAeval_13) (monicInjective) (haveICharP_8) (pairEq_10) (inlInr_74) (aevalMonomMapOne) (mvPolyAlgHomExt) (aevalEqCoeff) (keyNull_2) (submodMemInf_2) (algHomToLinearMapApply aevalMonomMapOne mvPolyAlgHomExt) (hunitWittVector) (charZeroWittVector)
end Arithmetic
end
end

section -- P.M09342
namespace Arithmetic.F
/-- 证明关于NumFieldLmulCharpolyCond的断言。 -/ theorem arithmeticAux_48 : Arithmetic.modularCard.NumFieldLmulCharpolyCond arithmeticAux_18 :=
  hunitAux finrankBoundFinrankNonneg finrankFinrankPos_7 finrankCastPos_2 mulNeZeroIdeal group_prime_powers_with_radical_bound norm2 finrankFinrankPos_2 finrankCastPos_7 addCommIterateAddApply finCasesExacts_3 eqNegOfAddEqZeroLeftAddComm unfoldBddDegree
    unfoldFinrank splitAux finrankFinrankPos_37 finrankRingOfIntegers gcdIdealMembership lmulFinrank
end Arithmetic.F
end

section -- P.M44421
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
section chain
variable {ι κ φ : Type} {n s k : ℕ}
/-- 求出 null p (ResGeo.PFC p) n k r τ γ U (j + 1) 的等价表达式。 -/ theorem nullEq_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
    null p (ResGeo.PFC p) n k r τ γ U (j + 1) = null p (ResGeo.PFC p) n k r τ γ U j ⊔ submodSubfield_8 p n k r τ γ U j := rfl
/-- 分情况证明与子域有关的存在性结论。 -/ theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (w : Pt p ι (ResGeo.PFC p)) :
    ∀ (j : ℕ) (F : psIdl (ResGeo.PFC p) fun _ : ι => n), F ∈ null p (ResGeo.PFC p) n k r τ γ U j → ev (ResGeo.PFC p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodSubfield_8 p n k r τ γ U i, ev (ResGeo.PFC p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeA => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeA (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeA => by
    rw [nullEq_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Aux : ev (ResGeo.PFC p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResGeo.PFC p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeA (by rw [map_add, h, hb0Aux, add_zero])
      obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Aux⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Aux⟩
/-- 逐点验证ev的等式。 -/ theorem subfieldWittVector (p : ℕ) [Fact p.Prime] (y : sgA ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : psIdl (ResGeo.PFC p) fun _ : ι => n) :
    ev (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) (wittVec2 p (ResGeo.PFC p) y) (supId (κ := κ) (φ := φ) (s := s) p n F) =
      ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F := by
  unfold supId ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := wittVecE5 (p := p) (S := ResGeo.PFC p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact DepVec.wittIffCoeff.1 ht v.1.2 v.2
/-- 证明 subgroupAux_11 ι κ φ n s l ≤ n。 -/ private theorem coordinateDepthLe (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u
  all_goals first | exact le_rfl | exact hn
end chain
section constants
/-- 分情况证明 mvPolyBound k s j 非负。 -/ private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ mvPolyBound k s j := by
  unfold mvPolyBound mvPolyGt eCImpl
  split_ifs
  · exact le_rfl
  · positivity
/-- 证明 eCImpl k 非负。 -/ theorem valueNonneg_99 (k : ℕ) : 0 ≤ eCImpl k := by
  unfold eCImpl; positivity
/-- 给出 intermediateFieldAux_2 k s 的上界。 -/
theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < intermediateFieldAux_2 k s) (j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s j := by
  unfold intermediateFieldIoc
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)
/-- 给出 intermediateFieldAux_2 k s 的上界。 -/ theorem intermediateFieldBound_2 (k s j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc_2 k s j := by
  unfold intermediateFieldIoc_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold mvPolyGt; positivity
/-- 用线性估计证明 arTuple k s i ≤ arTuple k s j。 -/ theorem unfoldDivLeDivOfNonnegRightLe {k s i j : ℕ} (hij : i ≤ j) : arTuple k s i ≤ arTuple k s j := by
  unfold arTuple
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (valueNonneg_52 k s 1) (valueNonneg_99 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eCImpl k) := div_nonneg (sq_nonneg _) (by have := valueNonneg_99 k; positivity)
  linarith
/-- 证明 (0 : ℝ) < constantSizeC k。 -/ private theorem tupleSizeConstantPos (k : ℕ) : (0 : ℝ) < constantSizeC k := by
  unfold constantSizeC; positivity
end constants
section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 利用外延性证明差的等式。 -/ theorem univMemFilter (hs : 0 < s) : subgroupAux_10 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | castGt | matrixMvPoly | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrixMvPoly.1.isLt; simp only; omega)
  · trivial
/-- 以 (4 * k ^ 2 + 2 * k + 1) * k 为上界。 -/ theorem cardLePow_7 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : inrE (subgroupAux_11 ι κ φ n s) ≃ Σ l, Fin (subgroupAux_11 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, subgroupAux_11, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith
/-- 改写后证明维数的比较关系。 -/ theorem finrankPos_2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : psIdl (ResGeo.PFC p) dep) ∈ smDep5 p dep (ResGeo.PFC p) N := by
    rw [depIffSupp4]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [idlEqP] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
/-- 分情况证明 R ∈ smDep p dep K (valLtOne2 T) (μ * N) 等条件。 -/ theorem rMemSubmodDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : psIdl K dep} (hR : R ∈ smDep6 p dep K 1 (θ * N)) :
    R ∈ smDep p dep K (valLtOne2 T) (μ * N) ∧ R ∈ smDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupp]
    intro a ha
    have h1 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a := suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith [(depIffSupp4.1 hR) a ha]
  · rw [depIffSupp]
    intro a ha
    linarith [(depIffSupp4.1 hR) a ha]
end count
section htdefLeTrans
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 逐步推得乘方的归属条件。 -/ theorem inrInl_35 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ)
    (hc : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ subgroupAux_10 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := by
  intro l hl
  have key : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [eisensteinSeriesUpperHalfPlane, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (coordinateDepthLe hn l)) h
/-- 用反证法证明条件 EvalDistinctCardCond。 -/ theorem hcongAux : EvalDistinctCardCond := by
  intro h1 lamAux_79 h1f h2 h9Aux h10Aux h11Aux ι κ φ _ _ _ n s k hι hκ hφ hn0Aux hnk hsk z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    hPowBd4 hcong hdpImpl hMatBd hOneBound_44 elimSym_2 F hF
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p _ τ γ _ _ s F hF hNeA
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  obtain ⟨hCountEq, hθ, -, hLeIffValLeVal_2, -, hPowEqBy_19, -⟩ := h11Aux k s hk hsk
  have hNpos : 0 < N := lt_of_lt_of_le (tupleSizeConstantPos k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have hLeIffValLeVal := h9Aux ι κ φ n s k hι hκ hφ hn0Aux hnk hsk z ρ u g τ γ x p N y' elimSym_2 (fun c => (hρ c).1) hu hp hN hPowBd4
    hcong i' (fun _ => G) (fun _ => hG)
  have htRank : ev (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inl L))))
      (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [subfieldWittVector p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  have hE := lamAux_79 p (subgroupAux_11 ι κ φ n s) N y' (.inr (.inl L)) (intermediateFieldAux_2 k s) (sgElim κ n x i')
    (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := φ) (s := s) p n G) htRank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (sm6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldAux_2 k s)) :
      sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = submodSubgroup_2 κ n L := by
    simp only [submodSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Aux h1 h1f h2 h11Aux ι κ φ n s k hι hκ hφ hn0Aux hnk hsk z ρ u x p N y' dp dq hρ hu hp hN hPowBd4 hcong
    hdpImpl hMatBd hOneBound_44 i'
  have hMem_22 : smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i') ≤ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n L) := by
    have hsub : subgroupAux_10 (ι := ι) (φ := φ) κ i' ⊆ subgroupAux_10 (ι := ι) (φ := φ) κ L := by
      rw [show subgroupAux_10 (ι := ι) (φ := φ) κ L = Finset.univ from univMemFilter hs]; exact Finset.subset_univ _
    have hInrEq_21 := h1f p (subgroupAux_11 ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (subgroupAux_10 (ι := ι) (φ := φ) κ i') (subgroupAux_10 (ι := ι) (φ := φ) κ L)
      (intermediateFieldAux_2 k s * N) (inrInl_35 p hn0Aux z ρ u y' hcong i' L hiL) hsub
    exact fun Q hQ => hInrEq_21 hQ
  have hcomapA := h1 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n L) (submodSubgroup_2 κ n i') (sgElim κ n x i')
  have hzeroA := hcomapA.2.2.2.2.1 hMem_22
  have htriAux := hcomapA.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) : ℝ) ≤ N := (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupAux_11 ι κ φ n s) (K := ResGeo.PFC p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupAux_11 ι κ φ n s) hNpos
  have hlowAux : (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤
      (Module.finrank (ResGeo.PFC p) (smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 (intermediateFieldAux_2 k s * N)) : ℝ) /
        Module.finrank (ResGeo.PFC p) (DualCarrier p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) := (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hOneLeExp : intermediateFieldAux_2 k s / 2 ≤ 1 := by linarith [intermediateFieldBound_2 k s 0]
  have hpowA : (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ≤ (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) :=
    pow_le_pow_of_le_one (by positivity) hOneLeExp hcard
  have bAux_3 : arTuple k s (i' : ℕ) / (constantSizeC k : ℝ) ≤ arTuple k s s / (constantSizeC k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (tupleSizeConstantPos k).le
  linarith
end htdefLeTrans
end Arithmetic.ConstTuple
end
end

section -- P.M38226
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 用线性估计证明 s.erA a ≤ s.erA a' 等条件。 -/ private theorem lamBound_58 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    s.erA a ≤ s.erA a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩
/-- 证明 SubIffFamCond_3 d n C₀ j a' c'。 -/
private theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, lamBound_58 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
/-- 证明 SubIffFamCond_2 d n C₀ j a c'。 -/ private theorem SubIffFamCond_2.mono {j a c c' : ℕ} (h : SubIffFamCond_2 d n C₀ j a c) (hc : c ≤ c') : SubIffFamCond_2 d n C₀ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩
/-- 用线性估计证明 SubIffFam4 d n C₀ C₁ j a c'。 -/
private theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') : SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
/-- 选取 c 使 SubIffFamCond_3 d n C₀ j a c。 -/ private theorem succPosLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCond_3 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, unusedSectionVarsAux hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := existsUnusedSectionVars_2 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := existsUnusedSectionVars hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := existsAevalEq hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := existsStarEqAevalEq hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨diagonalAux_6, hCBd3⟩ := h₅ c₄
    exact ⟨diagonalAux_6, hCBd3 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩
/-- 选取 c 使 SubIffFam4 d n C₀ C₁ j a c。 -/ private theorem monoZeroLeLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFam4 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, ar30 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := succPosLe hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
/-- 构造满足乘方条件的 c。 -/ theorem zLeValEq (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in subIff2, ∀ j : Fin n,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erA 5) (s.val5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end APF.ResGeo
end
end

section -- P.M71132
end

section -- P.M09089
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
/-- 要求 v₀ ≤ G.relDep s ζ E σ 等条件。 -/ def PrimeNeZeroCond_87 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
    (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ), PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) → PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
      |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
        1 / k * G.relDep s ζ E σ
/-- 用存在条件刻画与乘方有关的性质。 -/ def DepCond_14 : Prop := G.DepNeZeroDep → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k → ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → DepCondDepCond dep C 1 → ε ≤ 1 → 100 * ((sgEval dep : ℝ) + 1) * ε ≤ 1 → C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ → (∀ σ, σ₀ ≤ σ → ∃ P : PPM.WittGeo.BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam (PPM.WittGeo.fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N)) → PrimeNeZeroCond_87 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
/-- 规定乘方所需满足的全称条件。 -/ def MaxMinMaxCond : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ maxAux_15 b ∧ maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧ maxAux_15 b * k * minMax_2 b k ≤ 1 / k
/-- 要求 1 ≤ maxSqrt b n (minMax_2 b k) 等条件。 -/ def ComparisonConstantMaxCond : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ maxSqrt b n (minMax_2 b k) ∧ 1 ≤ (comparisonConstant b n k : ℝ) * (minMax_2 b k / maxSqrt b n (minMax_2 b k)) ∧ maxSqrt b n (minMax_2 b k) ≤ comparisonConstant b n k ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (maxMaxSqrt b n (minMax_2 b k) / 2) ∧ max (maxMaxSqrt_2 b n (minMax_2 b k)) (maxMaxSqrt_3 b n (minMax_2 b k)) ≤ comparisonConstant b n k
/-- 要求满足 ComparisonConstantMaxCond。 -/ def ArithConstantFamilyCond_12 : Prop := MaxMinMaxCond → ComparisonConstantMaxCond
/-- 限制 comparisonConstant b n k 的上界。 -/
def ComparisonConstantComputable : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstant b n k ≤ comparisonConstant b' n' k'
/-- 引入条件 Computable comparisonConstantDiagonal。 -/ def ComputableComparisonConstant : Prop := Computable comparisonConstantDiagonal
end Arithmetic.E.ConstantFamily
end
end

section -- P.M83757
namespace Arithmetic.A
/-- 由 hcertSubfield 推出 Arithmetic.modularCard.CardPrimeCond。 -/ theorem arithmeticAux_39 : Arithmetic.modularCard.CardPrimeCond :=
  hcertSubfield submodSubgroupEquiv haveICharP arithmeticAux_125 outPrime_27
    (hESubmodUniv haveICharP truncateAux_3 outPrime_21 submodAux_440 outPrime_27 arithmeticLe
      grpOverSubfield)
    finrankBoundLeRfl depthAux_2 subfieldSubgroupEquiv univFilter_46 subfieldGrpOver univFilter_28
end Arithmetic.A
end
