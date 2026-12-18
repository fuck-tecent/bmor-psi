import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates3
import Conjectures.Goldbach.AlreadSlopeTwo.WittLinearExtensions2
import Conjectures.Goldbach.AlreadSlopeTwo.HeightTransfer2
import Conjectures.Goldbach.AlreadSlopeTwo.TowerBounds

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

/-! 在各个素数处比较子模与其像的秩，用行列式和互素条件估计局部次数的损失。 把直线上的剩余类模型延拓到维特向量上，检验矩阵作用和坐标的相容性。 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 -/

section -- P.M40766
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.RealDep.LamLowDepData
open APF
variable {A : SmMask} {n : ℕ} {K : RealDep A n} (h : K.LamLowDepData)
include h
/-- 证明 (100 : ℝ) ≤ K.Q。 -/ theorem leTransOnePosLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
/-- 证明 (1 : ℝ) ≤ K.Q。 -/ theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.leTransOnePosLe
/-- 证明 (0 : ℝ) < K.Q。 -/ theorem starPos : (0 : ℝ) < K.Q := one_pos.trans_le h.leTransOnePosLe_2
/-- 证明 (n : ℝ) ≤ K.Q。 -/ theorem addBoundPowPosLe : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBd6
/-- 证明 (0 : ℝ) < (K.Q : ℝ) ^ i。 -/ theorem powBd2 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
/-- 证明 (1 : ℝ) ≤ (K.Q : ℝ) ^ i。 -/ theorem oneLeLam (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
/-- 证明 (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j。 -/ theorem relLe {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j := pow_le_pow_right₀ h.leTransOnePosLe_2 hij
/-- 逐步推得 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j。 -/ theorem powLeF {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i := mul_le_mul_of_nonneg_right h.leTransOnePosLe (h.powBd2 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.relLe hij
/-- 证明 100 * K.Q ^ i ≤ K.Q ^ j。 -/ theorem powBoundAux_13 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by exact_mod_cast h.powLeF hij
/-- 证明 1 ≤ K.Q ^ i。 -/ theorem oneLePow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.oneLeLam i
/-- 逐步推得 1 ≤ K.J。 -/ theorem oneBound_6 : 1 ≤ K.J := (h.oneLeLam 60).trans h.hJBound
/-- 证明 K.J 为正。 -/ theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
/-- 逐步推得 1 ≤ K.lam。 -/ theorem lamBound_3 : 1 ≤ K.lam := (h.oneLeLam 60).trans h.powBd15
/-- 证明 K.lam 为正。 -/ theorem lamStrictBd : 0 < K.lam := one_pos.trans_le h.lamBound_3
/-- 给出 100 * (x / (K.Q : ℝ) ^ j) 的上界。 -/ theorem powBoundAux_20 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powBd2 j) (h.powBd2 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.powLeF hij) hx
/-- 求出 (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) 的等价表达式。 -/
theorem powEq_15 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.powBd2 a).ne'
  have h₂ := (h.powBd2 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
/-- 由定义直接得到 K.erA i = K.lam / (K.Q : ℝ) ^ i。 -/ theorem lamEq_4 (i : ℕ) : K.erA i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
/-- 改写后证明 K.erA 0 = K.lam。 -/ theorem lamEq_3 : K.erA 0 = K.lam := by rw [lamEq_4, pow_zero, div_one]
/-- 证明 K.erA i 为正。 -/ theorem valPos4 (i : ℕ) : 0 < K.erA i := div_pos h.lamStrictBd (h.powBd2 i)
/-- 证明 K.erA j ≤ K.erA i。 -/ theorem powLeLeOneInvPosLe {i j : ℕ} (hij : i ≤ j) : K.erA j ≤ K.erA i :=
  div_le_div_of_nonneg_left h.lamStrictBd.le (h.powBd2 i) (h.relLe hij)
/-- 证明 100 * K.erA j ≤ K.erA i。 -/ theorem mulBoundAux_6 {i j : ℕ} (hij : i < j) : 100 * K.erA j ≤ K.erA i := h.powBoundAux_20 h.lamStrictBd.le hij
/-- 证明 (K.Q : ℝ) ^ a * K.erA j = K.erA i。 -/ theorem powEq_4 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.erA j = K.erA i := h.powEq_15 _ e
/-- 化简后得到 K.Q * K.erA (i + 1) = K.erA i。 -/ theorem addEq_58 (i : ℕ) : K.Q * K.erA (i + 1) = K.erA i := by simpa using h.powEq_4 (a := 1) (i := i) rfl
omit h in
/-- 化简后得到 K.erA i * K.erA j = K.erA (i + j) * K.lam。 -/ theorem mulEqLam (i j : ℕ) : K.erA i * K.erA j = K.erA (i + j) * K.lam := by
  simp only [lamEq_4, pow_add]
  ring
/-- 证明 1 ≤ K.erA i。 -/ theorem oneBound_7 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.erA i :=
  le_trans ((one_le_div (h.powBd2 60)).2 h.powBd15) (h.powLeLeOneInvPosLe hi)
/-- 证明 K.L 为正。 -/ theorem valuePos_8 : 0 < K.L := div_pos h.valuePos_3 (h.powBd2 13)
/-- 证明 (K.Q : ℝ) ^ 13 * K.L = K.J。 -/ theorem powEq_14 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.powBd2 13).ne'
omit h in
/-- 化简后得到 K.L * K.erA i = K.erA (i + 13) * K.J。 -/ theorem mulEqAdd_2 (i : ℕ) : K.L * K.erA i = K.erA (i + 13) * K.J := by
  simp only [lamEq_4, RealDep.L, pow_add]
  ring
/-- 逐步推得 K.S.algIndepEqZero ≤ 1。 -/ theorem oneBound_26 : K.S.algIndepEqZero ≤ 1 := h.tr.1.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 逐步推得 K.S.η ≤ 1。 -/ theorem levelLeOne : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 证明 K.D₀ 为正。 -/ theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
/-- 逐步推得 K.S.lamBinEntropy_2 ≤ K.μ。 -/
theorem leMulOfOneLeLeftMulLeMulOfNonnegLe : K.S.lamBinEntropy_2 ≤ K.μ := (le_mul_of_one_le_left h.lamBinEntropy_2.1 (h.oneLeLam 20)).trans h.lamBinEntropy_2.2.1
/-- 逐步推得 K.μ 非负。 -/ theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.leMulOfOneLeLeftMulLeMulOfNonnegLe
/-- 逐步推得 (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ。 -/ theorem powLeMul_9 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.valuePos_12.le (h.lamBound_3.trans h.low.2.2.2)) (h.powBd2 20).le).trans
    h.lamBinEntropy_2.2.2
/-- 逐步推得 (K.Q : ℝ) ^ 20 * K.J ≤ K.μ。 -/ theorem powBoundAux_83 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powBd2 20).le).trans h.powLeMul_9).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
/-- 逐步推得 1 ≤ K.μ。 -/ theorem oneBound_22 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.oneLeLam 20) h.oneBound_6).trans h.powBoundAux_83
/-- 证明 x < K.S.card。 -/ theorem xLtCard {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.logBd
/-- 逐步推得 1 ≤ K.ρ。 -/ theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.lamBound_3.trans h.low.2.2.2
omit h in
/-- 证明 K.sig ^ 2 = K.S.κ。 -/ theorem sigEq_2 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.hValueNonneg_3
/-- 用多项式估计证明 57 / 100 * K.lam ≤ K.sig 等条件。 -/ theorem lamLeSig : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lamStrictBd
  obtain ⟨h₁, h₂⟩ := h.zilberHeights
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
/-- 用线性估计证明 K.sig 为正。 -/ theorem sigPosAux : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lamStrictBd]) h.lamLeSig.1
/-- 逐步推得 n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2。 -/ theorem mulLeLam : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul h.addBoundPowPosLe h.zilberHeights.2 K.S.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
/-- 逐步推得 K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) 等条件。 -/
theorem mulBoundAux_13 : K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) ∧ (⌈K.erA 4⌉₊ : ℝ) ≤ 2 * K.erA 4 ∧ 0 < ⌈K.erA 4⌉₊ ∧ ⌈K.erA 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.valPos4 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.valPos4 4).le, h.oneBound_7 (i := 4) (by norm_num)]
  · exact ((h.powLeLeOneInvPosLe (Nat.zero_le 4)).trans_eq lamEq_3).trans h.low.2.2.2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.RealDep.LamLowDepData
end
end

section -- P.M11164
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace MatrixCondCond_9
open SMS SMS.Sub Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 改写后证明 A.B.op ℓ t X ≤ A.B.op ℓ t Y。 -/ theorem opSupSupEqRightLe (t : Matrix κ ι A.psIdl) {X Y : (A.natNeEval2 ℓ).T.toSMS.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left
omit [Fintype ι] [Fintype μ] in
/-- 求出 mvPolyFractionRing (s * t) 的等价表达式。 -/
theorem mulEq_230 (s : Matrix μ κ A.psIdl) (t : Matrix κ ι A.psIdl) : mvPolyFractionRing (s * t) = mvPolyFractionRing s * mvPolyFractionRing t :=
  Matrix.map_mul (f := algebraMap A.psIdl A.F)
omit [Fintype ι] in
/-- 分情况证明矩阵的等式。 -/ theorem matrixEqOne_80 [DecidableEq ι] : mvPolyFractionRing (1 : Matrix ι ι A.psIdl) = 1 := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] in
/-- 分情况证明左端表达式等于 (c : A.F) • (1 : Matrix ι ι A.F)。 -/ theorem matrixEq_269 [DecidableEq ι] (c : A.psIdl) :
    mvPolyFractionRing (c • (1 : Matrix ι ι A.psIdl)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [mvPolyFractionRing, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
/-- 求出 mvPolyFractionRing (matZ (𝓞 A.F) t) 的等价表达式。 -/ theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext i j
  simp [mvPolyFractionRing, matZ]
/-- 改写后证明 A.B.op ℓ (1 : Matrix ι ι A.psIdl) X = X。 -/
theorem matrixEqX [DecidableEq ι] (X : (A.natNeEval2 ℓ).T.toSMS.Sub ι) : A.B.op ℓ (1 : Matrix ι ι A.psIdl) X = X := by
  have e := A.B.matrixAux_101 ℓ (1 : Matrix ι ι ℤ) X
  rwa [show matZ (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS] at e
/-- 由双向不等式得到左端表达式等于 A.B.op ℓ t (A.B.grpOver ℓ S)。 -/
theorem leAntisymmMulEqOneCommEq [DecidableEq ι] {t t' : Matrix ι ι A.psIdl} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.grpOver ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t (A.B.grpOver ℓ S) := by
  refine le_antisymm ?_ (A.B.matrixSub_2 ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.grpOver ℓ (S.map (mvPolyFractionRing t)) = A.B.op ℓ t (A.B.op ℓ t' (A.B.grpOver ℓ (S.map (mvPolyFractionRing t)))) := by
        rw [← A.B.op_mul, h', matrixEqX]
    _ ≤ A.B.op ℓ t (A.B.grpOver ℓ ((S.map (mvPolyFractionRing t)).map (mvPolyFractionRing t'))) := opSupSupEqRightLe A ℓ t (A.B.matrixSub_2 ℓ t' _)
    _ = A.B.op ℓ t (A.B.grpOver ℓ S) := by
        rw [SMS.Sub.hIdL, ← mulEq_230, h, matrixEqOne_80, SMS.Sub.matEqS]
/-- 求出 BinFm.linMat (1 : A.psIdl) 0 e 的等价表达式。 -/
theorem matrixMapApplyEq_2 (e : ℕ) : BinFm.linMat (1 : A.psIdl) 0 e = matZ (𝓞 A.F) (BinFm.linMat (1 : ℤ) 0 e) := by
  ext i j
  simp only [BinFm.linMat, matZ, Matrix.map_apply]
  split_ifs <;> simp
/-- 选取 r 使 r * BinFm.linMat (1 : ℤ) 0 e = 1。 -/ theorem mulEqOne_63 (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ, r * BinFm.linMat (1 : ℤ) 0 e = 1 :=
  BinFm.matEqOne15 isCoprime_one_left e
/-- 改写后证明A.B.grpOver的等式。 -/ theorem arithmeticAllDegreesFormEq (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (Y.map (mvPolyFractionRing (BinFm.linMat (1 : A.psIdl) 0 e))) = (A.B.grpOver ℓ Y).map (BinFm.linMat (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [matrixMapApplyEq_2, matrixEq_108]
  exact Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory.PrimesPadicValIntCond.grpOverEq_8 A ℓ hr Y
/-- 选取 u、u' 使 u' * u = 1。 -/ theorem evalEqEval (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.psIdl) (w w' : Matrix (Fin e) (Fin e) A.psIdl),
      u' * u = 1 ∧ w' * w = 1 ∧ BinFm.linMat Q (-s) e = u' * (BinFm.linMat (1 : A.psIdl) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.psIdl s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]
/-- 改写后证明A.B.grpOver的等式。 -/ theorem mulEqSubmodSystemEq (hM : IsCoprimeMatrixCond) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.grpOver ℓ (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) = A.B.op ℓ (BinFm.linMat Q (-s) e) (A.B.grpOver ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    leAntisymmMulEqOneCommEq A ℓ (mul_eq_one_comm.1 hu), arithmeticAllDegreesFormEq, leAntisymmMulEqOneCommEq A ℓ hw,
    ← A.B.matrixAux_101, ← matrixMapApplyEq_2, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]
/-- 改写后证明左端表达式等于 A.B.grpPrimes q S n。 -/
theorem mulEqSubmodSystemEq_2 (hM : IsCoprimeMatrixCond) (hL : RelMatrixSubMixedEmbeddingData A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.IsStable q n) {s Q : A.psIdl} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.grpPrimes q (S.map (mvPolyFractionRing (BinFm.linMat Q (-s) e))) n = A.B.grpPrimes q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := evalEqEval A hM hc e
  obtain ⟨r, hr⟩ := mulEqOne_63 e
  rw [hl, mulEq_230, mulEq_230, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL,
    hL.hMulEq_2 q u' u _ n (mul_eq_one_comm.1 hu) hn, NumFieldPrimesPlaceDegData.grpPrimes, arithmeticAllDegreesFormEq,
    CSys.limEqInfCommEq hr (A.B.isPurerank q _).1 n.pt.2, ← NumFieldPrimesPlaceDegData.grpPrimes, hL.hMulEq_2 q w w' S n hw hn]
omit [Fintype ι] in
/-- 分情况证明左端表达式等于 (c : A.psIdl) • (1 : Matrix ι ι A.psIdl)。 -/ theorem matrixEq_165 [DecidableEq ι] (c : ℤ) :
    matZ (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.psIdl) • (1 : Matrix ι ι A.psIdl) := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 改写后证明S.map的等式。 -/ theorem sEq_26 {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl} {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) : (S.map (mvPolyFractionRing l)).map (mvPolyFractionRing r) = S := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [SMS.Sub.hIdL, ← mulEq_230, hr, matrixEq_269, SMS.Sub.smulSmulEq hu, SMS.Sub.matEqS]
/-- 改写后证明下确界的等式。 -/ theorem smsEqBot {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.psIdl} {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.psIdl) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (mvPolyFractionRing l) ⊓ SMS.Sub.comap (mvPolyFractionRing r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.psIdl) ^ e : A.psIdl) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mulEq_230, hr, matrixEq_269, SMS.Sub.comapSm6 hu, SMS.Sub.comapIffVal4, inf_bot_eq, SMS.Sub.subEqBot2]
/-- 改写后证明素进赋值的等式。 -/ theorem eNNRealEq_14 (hM : IsCoprimeMatrixCond) {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hc : IsCoprime s (Q : A.psIdl)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.psIdl} (hr : r * BinFm.linMat (Q : A.psIdl) (-s) e = (Q : A.psIdl) ^ e • 1)
    (S : A.M.Sub (Fin e)) : A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * FMS.rank S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := PrimesMatrixCond_5.relEqReal14 A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (subEq_23 A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [SMS.Sub.matEqS, show matZ A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, SMS.Sub.matEqS] at hk
  rw [NumFieldPrimesPlaceDegData.relGrpOver_4, sEq_26 A hQ hr, mulEqSubmodSystemEq A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.psIdl) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.psIdl) by push_cast; rfl, ← matrixEq_165, A.B.matrixAux_101, A.B.normLeN ℓ _ (A.B.isPurerank ℓ S).1.1 _ hq]
  exact hk
/-- 用素数定义 primesAux_6。 -/ def primesAux_6 (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime
/-- 借助整数运算证明左端表达式等于 e * Real.log Q。 -/ theorem primesEqLog_2 {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (hasInt ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp
/-- 给出 varLocalHeight x 的上界。 -/ theorem logBound_127 {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.psIdl}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.psIdl) ^ (e - 1 - a)) : varLocalHeight x ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ hQ1Aux) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.psIdl) ^ (e - 1 - a) : A.psIdl) : A.F) = ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤ (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc varLocalHeight x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _
/-- 改写后证明 FMS.rank S ≤ Fintype.card ι。 -/ theorem cardBound_204 (S : A.M.Sub ι) : FMS.rank S ≤ Fintype.card ι := by
  have h := FMS.strictrank.monotone (le_top : S ≤ ⊤)
  rwa [FMS.rankmass, A.eNNRealLeMetric, mul_one] at h
end MatrixCondCond_9
open MatrixCondCond_9 in
/-- 由双向不等式得到条件 MatrixCondCond_9。 -/ theorem logMulNonneg : MatrixCondCond_9 := by
  intro hM hD A q n s Q e S himageA hn hQ hc hs hS
  obtain ⟨r, hr, hNormLeX⟩ := hD A.psIdl s (Q : A.psIdl) e
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hQ1Aux)
  obtain ⟨-, K⟩ := himageA.2 r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e))) _ (primesAux_6 Q)
    (SMS.GeneratedBy.map _ hS) hc0 fun k i => logBound_127 A hQ hs (hNormLeX k i)
  have hsum : ∑ ℓ ∈ primesAux_6 Q, Real.log ℓ *
      (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal = e * Real.log Q * FMS.rank S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.relGrpOver_4 ℓ r (S.map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * FMS.rank S := fun ℓ => by
      rw [eNNRealEq_14 A ℓ hM hQ hc hr, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)), mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, primesEqLog_2 hQ]
  rw [smsEqBot A hQ hr, sEq_26 A hQ hr, (Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity.degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold degLog logFinrank_10
  rw [mulEqSubmodSystemEq_2 A hM himageA.1 hn hc]
  have hlg := cardBound_204 A S
  rw [Fintype.card_fin] at hlg
  have hValueNonneg_53 := FMS.valNonneg5 S
  have hσ : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have diffExp := Real.log_nonneg hQ1Aux
  have hmid : FMS.rank S * Real.log Q ≤ e * Real.log Q * FMS.rank S - FMS.rank S * (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : FMS.rank S = 0 := le_antisymm (by simpa using hlg) hValueNonneg_53
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : FMS.rank S * logFinrank_6 A.F ≤ e * logFinrank_6 A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M58006
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmodCond_4
section Lattice
variable {L : Type} [CRL L]
/-- 证明 e • (t • x) = t • (e • x)。 -/ theorem lineEqAux (e : sg17 L) (t : ℝ≥0) (x : L2F L) : e • (t • x) = t • (e • x) :=
  L2F.lipschitzOneEq _ _ _ t x
/-- 证明 e • (0 : L2F L) = 0。 -/ theorem valueEqZero_396 (e : sg17 L) : e • (0 : L2F L) = 0 :=
  L2F.valEqZero47 _ _ _
/-- 用归纳法证明e的等式。 -/ theorem spanEq_96 (e : sg17 L) {σ : Type} (s : Finset σ) (x : σ → L2F L) :
    e • ResGeo.boxSum s x = ResGeo.boxSum s fun α => e • x α := by
  simp only [ResGeo.boxSum]
  induction s.toList with
  | nil => exact valueEqZero_396 e
  | cons b l ih => simp only [List.map_cons, List.foldr_cons]; rw [sg17.boxE, ih]
/-- 清除分母后证明 SuccH (t • x) (t • y) (t * c)。 -/ theorem eqOrNeNNReal {x y : L2F L} {c : ℝ} (h : SuccH x y c) (t : ℝ≥0) : SuccH (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [L2F.arLeftMat, L2F.arLeftMat, L2F.evalIffEqConst, L2F.evalIffEqConst, NNReal.coe_zero, zero_mul]
    exact SuccH.reflA _ le_rfl
  · have key : ∀ a : ℝ, (a - t * c) / t = a / t - c := fun a => by
      have : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht
      field_simp
    refine ⟨fun a => ?_, fun a => ?_⟩
    · rw [L2F.stepBd ht, L2F.stepBd ht, key]
      exact h.1 _
    · rw [L2F.stepBd ht, L2F.stepBd ht, key]
      exact h.2 _
/-- 用归纳法证明关于基数的断言。 -/ theorem spanUniv16 {σ : Type} (s : Finset σ) {x y : σ → L2F L} {c : ℝ} (h : ∀ α, SuccH (x α) (y α) c) :
    SuccH (ResGeo.boxSum s x) (ResGeo.boxSum s y) (s.card * c) := by
  have lists : ∀ l : List σ, SuccH ((l.map x).foldr (APF.RMA.box · ·) 0) ((l.map y).foldr (APF.RMA.box · ·) 0) (l.length * c) := by
    intro l
    induction l with
    | nil => simpa using SuccH.reflA (0 : L2F L) le_rfl
    | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
      exact ((h b).box ih).mono (le_of_eq (by ring))
  simpa [ResGeo.boxSum, Finset.length_toList] using lists s.toList
end Lattice
section NameKind
variable {p : ℕ} [Fact p.Prime] {A : Type} [Fintype A]
/-- 改写后证明和式的等式。 -/ theorem sumEq_66 (r : A → WittVectorSubfieldCarrier p) (n : ℕ) : finsuppSingle_7 r n = ∑ k, if matA57 A k = n then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
/-- 改写后证明 finsuppSingle_7 r (matA57 A k) = r k。 -/
theorem finsuppFinsetSumApplyEq (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matA57 A k) = r k := by
  rw [sumEq_66, Finset.sum_eq_single k (fun k' _ hk' => by simp [(matA57 A).injective.ne hk'])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp
/-- 改写后证明 finsuppSingle_7 r n = 0。 -/
theorem valueEqZero_178 (r : A → WittVectorSubfieldCarrier p) {n : ℕ} (hn : ∀ k, matA57 A k ≠ n) : finsuppSingle_7 r n = 0 := by
  rw [sumEq_66]
  simp [hn]
/-- 化简后得到 matA57 A k 非零。 -/ theorem matrixNeZero_5 (k : A) : matA57 A k ≠ 0 := by
  simp [matA57]
/-- 求出 finsuppSingle_7 (matrixAux_90 l t w α) 的等价表达式。 -/
theorem updateEq_13 [DecidableEq A] {σ : Type} (l : A) (t : (PFC p)ˣ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) :
    finsuppSingle_7 (matrixAux_90 l t w α) = (finsuppSingle_7 (w α)).update (matA57 A l)
      (WittVector.teichmuller p (t : PFC p) * finsuppSingle_7 (w α) (matA57 A l)) := by
  ext n
  rw [Finsupp.update_apply]
  by_cases hn : ∃ k, matA57 A k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [finsuppFinsetSumApplyEq, (matA57 A).injective.eq_iff]
    by_cases hk : k = l
    · subst hk
      simp [matrixAux_90]
    · simp [matrixAux_90, hk]
  · push Not at hn
    rw [valueEqZero_178 _ hn, valueEqZero_178 _ hn, ite_eq_right_iff.2 fun e => absurd e.symm (hn l)]
/-- 改写后证明关于finsuppSingle_7的断言。 -/ theorem coeffLinearIndependent {σ : Type} {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : IsFrame w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODCondCond := by
  have ne : (fun l => (w α l).coeff 0) ≠ 0 := LinearIndependent.ne_zero α hw
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ne
  exact ⟨matA57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩
omit [Fintype A] in
/-- 分情况证明 IsFrame (matrixAux_90 l t w)。 -/
theorem subfieldToFun [NeZero p] {σ : Type} [DecidableEq A] (l : A) (t : (PFC p)ˣ) {w : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : IsFrame w) : IsFrame (matrixAux_90 l t w) := by
  let f : (A → PFC p) →ₗ[PFC p] (A → PFC p) :=
    { toFun := fun v k => if k = l then (t : PFC p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algMap6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algMap6
    · simpa [f, hk] using algMap6
  have mvPIffEval : (fun α k => (matrixAux_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixAux_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixAux_90, hk]
  unfold IsFrame
  rw [mvPIffEval]
  exact hw.map' f ker
end NameKind
end LamSubmodCond_4
open LamSubmodCond_4 in
/-- 分情况证明条件 LamSubmodCond_4。 -/ theorem moveLam : LamSubmodCond_4 := by
  intro dataAux_12 move p _ _ W _ D S U lam m hU hI ok R A _ _ Z h g l hZImpl hg0 hgh hCenterEqTop σ _ w a t hw
  set H := act4 m Z with hP3
  have hH := dataAux_12 p m Z hZImpl
  let B : Matrix σ A (WittVectorSubfieldCarrier p) → R.Ω.F := fun u => ResGeo.boxSum Finset.univ fun α =>
    ResGeo.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)
  have hj : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≤ m + 1 := fun j => by omega
  have hv0Aux : ∀ r : A → WittVectorSubfieldCarrier p, finsuppSingle_7 r 0 = 0 := fun r => valueEqZero_178 r fun k => matrixNeZero_5 k
  have term : ∀ u : Matrix σ A (WittVectorSubfieldCarrier p), IsFrame u → ∀ α (j : Fin (m + 1)),
      H • isHomA R.hφ (R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) = h • isHomA R.hφ (R.X.a g • R.Λ.line (finsuppSingle_7 (u α)) ((j : ℕ) + 1)) := by
    intro u hu α j
    rw [R.Λ.hSubmodSubfieldEq g _ _ (hv0Aux _) (coeffLinearIndependent hu α) (hj j) hg0 hgh]
    refine move p W D S U lam m hU hI ok R h H g _ _ (hv0Aux _) (coeffLinearIndependent hu α) (hj j) hg0 hgh ?_
    intro n hn
    by_cases hk : ∃ k, matA57 A k = n
    · obtain ⟨k, rfl⟩ := hk
      rw [hH k, hCenterEqTop k]
    · push Not at hk
      exact absurd (valueEqZero_178 _ hk) hn
  have expand : ∀ u : Matrix σ A (WittVectorSubfieldCarrier p), IsFrame u → actSpan R Z u a = isHomA (R.hφ.comp (W.rank_act h)) (R.X.a g • B u) := by
    intro u hu
    show H • _ = h • isHomA R.hφ (R.X.a g • B u)
    simp only [B, spanEq_96, lineEqAux]
    show isHomA (W.rank_act H) _ = isHomA (W.rank_act h) (isHomA R.hφ _)
    simp only [ResGeo.span16, FMS.cone2]
    refine congrArg _ (funext fun α => congrArg _ (funext fun j => congrArg _ ?_))
    exact term u hu α j
  have pull : ∀ (TrdegOverCondition : ℕ) (s : (PFC p)ˣ) (Y : R.Ω.F),
      sgSub ((factorialMatrixMatrix R h g (matA57 A l)).tor p TrdegOverCondition s) • isHomA (R.hφ.comp (W.rank_act h)) (R.X.a g • Y) =
        isHomA (R.hφ.comp (W.rank_act h)) (R.X.a g • (sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition s) • Y)) := by
    intro TrdegOverCondition s Y
    have maxE : factorialMatrixMatrix R h g (matA57 A l) = MatMod.map (R.hφ.comp (W.rank_act h)) (R.X.sf8 g (R.X.nlA (matA57 A l))) := rfl
    rw [maxE, ← MatMod.unitsEqTor _ (R.hφ.comp (W.rank_act h)), ← isHomEqSgSub, smul_smul, ← R.X.torEqSF, mul_smul]
  have line : ∀ i : σ × Fin (m + 1), AtTopCond_2 p
      (fun TrdegOverCondition => sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) •
        R.Λ.line (finsuppSingle_7 (w i.1)) ((i.2 : ℕ) + 1))
      (R.Λ.line (finsuppSingle_7 (matrixAux_90 l t w i.1)) ((i.2 : ℕ) + 1)) := by
    intro i
    rw [updateEq_13]
    exact R.Λ.hJLeAdd _ t _ _ (matrixNeZero_5 l) (hv0Aux _) (coeffLinearIndependent hw i.1) (hj i.2)
  choose c hc using line
  set C : ℝ := ∑ i, |c i| with hC
  set mat19 : ℝ := ∑ i, (a i : ℝ) with isCoprimeAlgebraMap_2
  have hC0Aux : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hci : ∀ i, c i ≤ C := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  have hai : ∀ i, (a i : ℝ) ≤ mat19 := fun i =>
    Finset.single_le_sum (f := fun i => (a i : ℝ)) (fun i _ => (a i).2) (Finset.mem_univ i)
  refine ⟨(Finset.univ : Finset σ).card * ((Finset.univ : Finset (Fin (m + 1))).card * (mat19 * C)), ?_⟩
  filter_upwards [eventually_all.2 hc] with TrdegOverCondition hD
  have hpD : (0 : ℝ) < (p : ℝ) ^ TrdegOverCondition := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hCD : 0 ≤ C / (p : ℝ) ^ TrdegOverCondition := div_nonneg hC0Aux hpD.le
  rw [expand w hw, expand _ (subfieldToFun l t hw), pull]
  refine (isHomIff _).2 (SuccH.smul _ ?_)
  simp only [B, spanEq_96, lineEqAux]
  have inner : ∀ α, SuccH
      (ResGeo.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        (sgSub ((R.X.nlA (matA57 A l)).tor p TrdegOverCondition (adjoinRoot TrdegOverCondition t)) • R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)))
      (ResGeo.boxSum Finset.univ fun j : Fin (m + 1) => a (α, j) •
        R.Λ.line (finsuppSingle_7 (matrixAux_90 l t w α)) ((j : ℕ) + 1))
      ((Finset.univ : Finset (Fin (m + 1))).card * (mat19 * (C / (p : ℝ) ^ TrdegOverCondition))) := by
    intro α
    refine spanUniv16 _ fun j => ?_
    refine (eqOrNeNNReal ((hD (α, j)).mono (div_le_div_of_nonneg_right (hci _) hpD.le)) _).mono ?_
    exact mul_le_mul_of_nonneg_right (hai _) hCD
  refine (spanUniv16 _ inner).mono (le_of_eq ?_)
  ring
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M05520
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamZModCond
variable {p m : ℕ}
/-- 逐点验证和式的等式。 -/ theorem sumEq_231 (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → VecPow p m) :
    isHomE ι (∑ k, c k • u k) = fun ω => ∑ k, c k * isHomE ι (u k) ω := by
  funext ω
  let L : VecPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => isHomE ι a ω
      map_add' := fun a b => congrFun (ResGeo.fmEqSym ι a b) ω
      map_smul' := fun r a => congrFun (ResGeo.mulEqMvP ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
/-- 化简后得到 matA57 A k 非零。 -/ theorem matrixNeZero_5 {A : Type} [Fintype A] (k : A) : matA57 A k ≠ 0 := by
  simp [matA57]
/-- 改写后证明左端表达式等于 c k。 -/ theorem sumEq_190 {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • bVec (j k') : VecPow p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, bVec, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]
/-- 化简后得到和式的等式。 -/ theorem sumEqZero_3 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • bVec (matA57 A k) : VecPow p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (matrixNeZero_5 k).symm]
/-- 改写后证明 (sm42 a u).1 (bVec b) = bVec b。 -/ theorem submodEqSubmodSubfield {a b : ℕ} (u : VecPow p m) (h : b ≠ a) : (sm42 a u).1 (bVec b) = bVec b := by
  rw [smEqErase]
  simp [h]
/-- 改写后证明 (sm42 a u).1 (bVec a) = u。 -/ theorem uEq_15 {a : ℕ} {u : VecPow p m} (h : u a = 1) : (sm42 a u).1 (bVec a) = u := by
  rw [smEqErase]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp
/-- 利用外延性证明 valStrictBd (sm42 a u) (hyp 1 a) = hyp 1 a。 -/ theorem submodMemMapEq_2 (a : ℕ) (u : VecPow p m) : valStrictBd (sm42 a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [valStrictBd, Submodule.mem_map, sgModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((sm42 a u).1 x) a = 0
    rw [smEqErase]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (sm42 a u).1 w = w; rw [smEqErase, hw, zero_smul, add_zero]⟩
/-- 利用外延性证明 valStrictBd (sm42 a u) (hyp 1 0) = hyp 1 0。 -/ theorem submodMemMapEq {a : ℕ} {u : VecPow p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    valStrictBd (sm42 a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [valStrictBd, Submodule.mem_map, sgModIff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((sm42 a u).1 x) 0 = 0
    rw [smEqErase]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(sm42 a (-u)).1 w, ?_, ?_⟩
    · rw [smEqErase]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (sm42 a u).1 ((sm42 a (-u)).1 w) = w
      rw [smEqErase, smEqErase]
      simp
variable [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}
/-- 求出 S.wittLow γ lam ι (eval2 u) 的等价表达式。 -/
theorem lamEqAdd (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : VecPow p m} (hu : SgRk u) :
    S.wittLow γ lam ι (eval2 u) = S.G γ (m + 1) (m + 1) (isHomE ι u) := by
  rw [show eval2 u = isHomMap u (m + 1) from (addEqSpan u).symm, S.lamEqVec (smSingleton _ _), S.wittEqAdd hγ hu le_rfl]
end LamZModCond
open LamZModCond in
/-- 分情况证明条件 LamZModCond。 -/ theorem moveComapBound : LamZModCond := by
  intro namesEmbedding move comapBdL dataAux_13 hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : VecPow p m := ∑ k, c k • bVec (i k) with hValPoly
  set v' : VecPow p m := ∑ k, c k • bVec (matA57 A k) with submodSubfieldMatrix_2
  have hvAux : v (i l) = 1 := by rw [hValPoly, sumEq_190, hc]
  have hv' : v' (matA57 A l) = 1 := by rw [submodSubfieldMatrix_2, sumEq_190, hc]
  have extend_apply : ∀ k, Function.extend (matA57 A) (fun k => ι (i k)) id (matA57 A k) = ι (i k) := fun k => (matA57 A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : MAI => (n.1, Function.extend (matA57 A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => ResGeo.coordIdx (p ^ (m + 1)) (matA57 A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [ResGeo.coordIdx, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, hyyAux, cardAux_130⟩ := RenamingMemIm.nId7 _ _ inj fun _ _ => rfl
  have hMatrixEqPow : ∀ k, σ (ResGeo.coordIdx (p ^ (m + 1)) (matA57 A k)) = ResGeo.coordIdx (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hyyAux _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hEval4, happ, homMove⟩ := renamingEqBd σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T cardAux_130
  let h : ResGeo.MixRen := ⟨h₀, ⟨T, hEval4⟩⟩
  have hvar : ∀ k, ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) (bVec (matA57 A k) : VecPow p m)) = isHomE ι (bVec (i k)) := by
    intro k
    funext ω
    simp only [isHomE, bVec, ResGeo.finsuppEqCoord, ResGeo.moveVar, Function.comp_apply, ResGeo.coordVar, Function.Embedding.refl_apply]
    rw [← hMatrixEqPow k, ← happ (h₀.symm ω)]
    simp
  have hform : ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) v') = isHomE ι v := by
    rw [submodSubfieldMatrix_2, hValPoly, sumEq_231, sumEq_231]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hvar k]
    rfl
  set g : stabPow p m := sm42 (matA57 A l) v'
  have hg0 : g.1 (bVec 0) = bVec 0 := submodEqSubmodSubfield v' (matrixNeZero_5 l).symm
  have hg1 : valStrictBd g (hyp 1 0) = hyp 1 0 := submodMemMapEq (matrixNeZero_5 l) (by rw [submodSubfieldMatrix_2]; exact sumEqZero_3 c)
  have hZImpl : ∀ k, ResGeo.moveVar h (isHomE (Function.Embedding.refl ℕ) (g.1 (bVec (matA57 A k)))) =
      Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l (isHomE ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [uEq_15 hv', Function.update_self, hform]
    · rw [submodEqSubmodSubfield v' ((matA57 A).injective.ne hk), Function.update_of_ne hk, hvar k]
  have hZu : ResGeo.LocU (fun ω α => Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l (isHomE ι v) α ω) := by
    have := (ResGeo.RenamingSubset.coordGtLocGt (Function.Embedding.refl ℕ) g (matA57 A)).locA h
    convert this using 1
    funext ω α
    rw [← hZImpl α]
    rfl
  refine ⟨factorialMatrixMatrix R h g (matA57 A l), ⟨comapBdL p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl,
    dataAux_13 namesEmbedding move p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZImpl⟩, ?_, ?_⟩
  · change h • isHomA R.hφ (R.X.a g • (R.X.nlA (matA57 A l)).up) = _
    rw [SFModules.aevalId2L, R.X.zModSubfldEq g (.inl (Submodule.fg_span_singleton _)), eval2, span21, Set.image_singleton,
      uEq_15 hv', R.val _ (.inl (Submodule.fg_span_singleton _)), lamEqAdd S ok.pf lam _ (isUnitOneLike hv'),
      lamEqAdd S ok.pf lam _ (isUnitOneLike hvAux), (S.eqvReflMat ok.pf le_rfl).eqv h _ (lowDepends (isUnitOneLike hv')), hform]
  · change h • isHomA R.hφ (R.X.a g • (R.X.nlA (matA57 A l)).degEv) = _
    have hneg : h • ResGeo.negFil W {elimBind p m (Function.Embedding.refl ℕ) (matA57 A l)} = ResGeo.negFil W {elimBind p m ι (i l)} := by
      have e := ResGeo.InrD.subBackEq (W := W) (B := ⟨h, {elimBind p m (Function.Embedding.refl ℕ) (matA57 A l)}⟩)
        (B' := ResGeo.InrD.cardLeMul {elimBind p m ι (i l)}) (by
          show SampPart.move h₀ (outsidePartL _) = SampPart.move (1 : Equiv.Perm MSS) (outsidePartL _)
          rw [(homMove _).2, Finset.image_singleton, SampPart.tag3]
          exact congrArg (fun n => outsidePartL ({n} : Finset MAI)) (hMatrixEqPow l))
      simpa [ResGeo.InrD.exAlgClos, ResGeo.InrD.cardLeMul] using e
    rw [SFModules.smBdEq, R.X.zModSubfldEq g (.inr (filterNeTop 1 _)), submodMemMapEq_2, R.val _ (.inr (filterNeTop 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (matA57 A l) hU hI ok).1, (hz p W D S U lam m ι (i l) hU hI ok).1, ResGeo.isoWithEq, smul_comm h lam,
      (S.lam15 ok.pf lam (m + 1)).eqv h _ (lowDepends smSF7), hvar l, hneg]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M53782
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmodCond_6
/-- 用归纳法证明 N.DifferentiableIcc (ResGeo.boxSum s u)。 -/
theorem spanAux_4 {K : Type} [Field K] {M : FMS.{0} K} (N : MatMod M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.DifferentiableIcc (u α)) : N.DifferentiableIcc (ResGeo.boxSum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.DifferentiableIcc (u α)) → N.DifferentiableIcc ((l.map u).foldr (APF.RMA.box · ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.topA.smulStep N.topA.constSmul 0
    | cons a l ih =>
      intro hl
      exact N.topA.stepA (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)
/-- 由双向不等式得到关于ConstStmt的断言。 -/ theorem finsuppSingle_23 {p m : ℕ} (a c : ℕ) (i : ℕ) :
    ConstStmt (Finsupp.single a 1) (isHomMap (bVec c : VecPow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => isHomMap (bVec c : VecPow p m) i ⊓ sr44 p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Dg : DigMod W} [W.IsDense] (S : PrSys Dg) {U : Set ℝ} {lam : ℝ≥0} (ok : SrLam p (gam U) lam)
include ok
/-- 改写后证明和的等式。 -/ private theorem gam5 {m : ℕ} (ι : ℕ ↪ ℕ) (g : ResGeo.MixRen) {a : VecPow p m} (ha : SgRk a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.wittLow (gam U) lam ι (isHomMap a i) = S.G (gam U) (m + 1) i (moveVar g (isHomE ι a)) := by
  rw [S.lamEqVec (smSingleton a i), S.wittEqAdd ok.pf ha hi, (S.eqvReflMat ok.pf hi).eqv g _ (lowDepends ha)]
end LamSubmodCond_6
open LamSubmodCond_6 in
/-- 改写后证明条件 LamSubmodCond_6。 -/ theorem lamSpan : LamSubmodCond_6 := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ hEval4 a
  refine spanAux_4 _ _ _ fun k _ => spanAux_4 _ _ _ fun j _ => (factorialMatrixMatrix R h g (matA57 A l)).topA.smulStep ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (gam U) (m + 1) ((j : ℕ) + 1) (Z k) = FMS.mapF _ ((R.hφ.comp (W.rank_act h)) Unit)
      (R.X.act.lmIff g (R.X.ζ (isHomMap (bVec (matA57 A k)) ((j : ℕ) + 1)))) := by
    rw [← hEval4 k, ← gam5 S ok _ h (rk4 g _) hj, ← R.val _ (.inl (smSingleton _ _)), R.X.zMod_5 g _ (.inl (smSingleton _ _)), spanSingletonEq]
    rfl
  rw [e]
  refine (ResGeo.cone4 _ _).2 ((ResGeo.cone4 _ _).2 ?_)
  exact R.X.powBd24 (.inl (smSingleton _ _)) (finsuppSingle_23 _ _ _)
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M74211
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 由 suppAlg 推出 LamCond_4。 -/ theorem linesLam (data : LamCond_7) (dataAux_12 : PrimeNeZeroCond_11) (move : ArithAllDegreesFormCond_34) (base : LamSubmodCond_10)
    (congr : LamSubmodCond_7) (zMod_5 : LamSubmodCond_3) (names : PrimeSubmodCond_3) (pull : LamSubmodCond_8) (comapBdL : LamSubmodCond_6)
    (dataAux_13 : LamSubmodCond_4) (indepFunGt : LamSubmodCond_5) (mvPDvdEval : SubmodZModCond_16) (second : LamZModCond) (dataAux_14 : PrimeNeZeroCond_4)
    (maxE : PrimeNeZeroCond_7) : LamCond_4 := by
  intro _ suppAlg lines p _ _ W _ D S U lam m hU hI ok
  have hCardEqBy_5 : LamSubgroupEquivCond := move suppAlg
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨actSpan R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base dataAux_12 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
    exact pull dataAux_12 hCardEqBy_5 names p W D S U lam m hU hI ok R Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  · intro A σ _ _ _ Z w a g hZImpl hw
    exact zMod_5 dataAux_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z w a g hZImpl hw
  · intro A σ _ _ _ Z w w' a hZImpl hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hZImpl hw hc
  · intro A _ _ Z l hZImpl
    have e0 : (1 : stabPow p m).1 (bVec 0) = bVec 0 := rfl
    have e1 : valStrictBd (1 : stabPow p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, moveVar (act4 m Z) (isHomE (Function.Embedding.refl ℕ) ((1 : stabPow p m).1 (bVec (matA57 A k)))) = Z k := dataAux_12 p m Z hZImpl
    exact ⟨_, comapBdL p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec,
      dataAux_13 dataAux_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hZImpl hZ'
    exact indepFunGt dataAux_12 hCardEqBy_5 comapBdL dataAux_13 dataAux_14 maxE p W D S U lam m hU hI ok R Z Z' hZImpl hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact mvPDvdEval p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second dataAux_12 hCardEqBy_5 comapBdL dataAux_13 dataAux_14 maxE p W D S U lam m hU hI ok R ι i l c hc
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M87903
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace LamSubmodCond_5
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W}
/-- 求出 (factorialMatrixMatrix R h 1 a).up 的等价表达式。 -/
theorem gamEq_24 {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : sgEquiv) (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).up = h • S.wittLow (gam U) lam (Function.Embedding.refl ℕ) (eval2 (bVec a : VecPow p m)) := by
  have one : isHomA (R.X.act.coneStep 1) (R.X.nlA a).up = (R.X.nlA a).up := L2F.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← SFModules.aevalId2L, ← one]
  exact L2F.ext (funext fun _ => rfl)
/-- 求出 (factorialMatrixMatrix R h 1 a).degEv 的等价表达式。 -/
theorem gamEq_20 {S : PrSys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : sgEquiv) (a : ℕ) :
    (factorialMatrixMatrix R h 1 a).degEv = h • S.wittLow (gam U) lam (Function.Embedding.refl ℕ) (hyp (1 : stabPow p m) a) := by
  have one : isHomA (R.X.act.coneStep 1) (R.X.nlA a).degEv = (R.X.nlA a).degEv := L2F.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (filterNeTop 1 a)), ← SFModules.smBdEq, ← one]
  exact L2F.ext (funext fun _ => rfl)
/-- 逐点验证关于ResGeo.RenamingDisjoint的断言。 -/ theorem elimBindLam [W.IsDense] (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    ResGeo.RenamingDisjoint {elimBind p m ι a} (S.wittLow γ lam ι (eval2 (bVec a : VecPow p m))) := by
  rw [S.lamEqVec (Submodule.fg_span_singleton _)]
  refine (S.matCondEqBot hγ (Submodule.fg_span_singleton _)).2.1.renamingZ fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show isHomE ι v.1 ω = isHomE ι v.1 ω'
  rw [← hc, isHomE, ResGeo.mulEqMvP]
  exact congrArg (c * ·) (dependsSF (Finset.mem_singleton_self _) e)
/-- 改写后证明 ResGeo.RenamingDisjoint {σ n} (g • y)。 -/
theorem subringInvSmulSmul {X : Type} [MulAction ResGeo.MixRen X] {y : X} {n : MAI} (hy : ResGeo.RenamingDisjoint {n} y) (σ : Equiv.Perm MAI) (g : ResGeo.MixRen)
    (hg : ∀ I : Finset MAI, SampPart.move g.1 (coordPart I) = coordPart (I.image σ) ∧ SampPart.move g.1 (outsidePartL I) = outsidePartL (I.image σ)) :
    ResGeo.RenamingDisjoint {σ n} (g • y) := by
  have hB : (ResGeo.InrD.mk g {n}).sr3 (g • y) := by
    show ResGeo.RenamingDisjoint {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (ResGeo.InrD.srIff2 (B := ⟨g, {n}⟩) (B' := ResGeo.InrD.cardLeMul {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [ResGeo.InrD.sr3, ResGeo.InrD.cardLeMul] using this
  · show SampPart.move g.1 (coordPart {n}) = SampPart.move (1 : ResGeo.MixRen).1 (coordPart {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show SampPart.move g.1 (outsidePartL {n}) = SampPart.move (1 : ResGeo.MixRen).1 (outsidePartL {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl
end LamSubmodCond_5
open LamSubmodCond_5 in
/-- 逐点验证条件 LamSubmodCond_5。 -/ theorem zModIdeal : LamSubmodCond_5 := by
  intro cs zMod_10 idealA2 tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' hZImpl hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → ResGeo.MSS → ZMod (p ^ (m + 1)) := fun l => isHomE ι (bVec l : VecPow p m)
  obtain ⟨I, hI⟩ := (act4 m Z).2
  obtain ⟨I', hI'⟩ := (act4 m Z').2
  set M := (I ∪ I').sup (fun n : MAI => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have signE : ∀ b, ResGeo.coordIdx (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : MAI => n.2) hb
    simp only [ResGeo.coordIdx, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (matA57 A) F
  have fEqZero_4 : Function.Injective t := by
    have low : ∀ x, matA57 A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((matA57 A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := matA57 (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : MAI → MAI := fun n => (n.1, τ n.2)
  let I₀ : Finset MAI := Finset.univ.image fun k => ResGeo.coordIdx (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [fEqZero_4 this]
  obtain ⟨σ, S₀, keep, hSetoidEqMove, fix⟩ := RenamingMemIm.nId7 I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (ResGeo.coordIdx (p ^ (m + 1)) (c k)) = ResGeo.coordIdx (p ^ (m + 1)) (t k) := fun k => by
    rw [hSetoidEqMove _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, atTopAlgebraMap⟩ := renamingEqBd σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : ResGeo.MixRen := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, ResGeo.moveVar π (E (c k)) = E (t k) := fun k => by
    funext ω
    show isHomE ι (bVec (c k)) (g₀.symm ω) = isHomE ι (bVec (t k)) ω
    simp only [isHomE, bVec, ResGeo.finsuppEqCoord]
    show (((g₀.symm ω (ResGeo.coordIdx (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (ResGeo.coordIdx (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (ResGeo.coordIdx (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → ResGeo.MSS → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have hJSubsetUnion : ∀ {J : Finset MAI} {g : ResGeo.MixRen}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ b, ResGeo.moveVar g (V b) = V b := fun hJA sub b =>
    ResGeo.Renaming.zId2 hJA (Finset.disjoint_singleton_right.2 fun h => signE b (sub h))
      (dependsSF (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1))), ResGeo.LocU (fun ω α => Y α ω) → (∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) →
      ∀ k, ResGeo.moveVar (act4 m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show ResGeo.moveVar (act4 m Y) (ResGeo.moveVar π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have valE2 : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1))), ResGeo.LocU (fun ω α => Y α ω) →
      (∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) → ResGeo.LocU (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (ResGeo.RenamingSubset.coordGtLocGt ι (1 : stabPow p m) c).locA (act4 m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → ResGeo.MSS → ZMod (p ^ (m + 1))) (hY : ResGeo.LocU (fun ω α => Y α ω))
      (hc : ∀ b, ResGeo.moveVar (act4 m Y) (V b) = V b) (b : B), MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Y V) (.inr b)
        (factorialMatrixMatrix R (act4 m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨idealA2 p W D S U lam m hU hUI ok R (Sum.elim Y V) (act4 m Y * π) 1 (.inr b) (valE2 Y hY hc) rfl (nId2 _)
             (carry Y hY hc), tm cs zMod_10 p W D S U lam m hU hUI ok R (Sum.elim Y V) (act4 m Y * π) 1 (.inr b) (valE2 Y hY hc) rfl (nId2 _)
        (carry Y hY hc)⟩
  have hV := hJSubsetUnion hI Finset.subset_union_left
  have hV' := hJSubsetUnion hI' Finset.subset_union_right
  refine ⟨V, valE2 Z hZImpl hV, valE2 Z' hZ' hV', fun b => ⟨_, level Z hZImpl hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset MAI} {g : ResGeo.MixRen}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      ResGeo.RenamingDisjoint {ResGeo.coordIdx (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hJA sub y hy
    rw [mul_smul]
    refine subringInvSmulSmul hy σ π atTopAlgebraMap g J hJA (Finset.disjoint_singleton_left.2 fun h => signE b (sub ?_))
    rw [hσ] at h
    exact h
  have up := elimBindLam S ok.pf lam ι m (c (.inr b))
  have degEv := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine MatMod.ext ?_ ?_
  · rw [gamEq_24, gamEq_24, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [gamEq_20, gamEq_20, move hI Finset.subset_union_left degEv, move hI' Finset.subset_union_right degEv]
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M01781
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm
/-- 由 linesLam 推出 LamCond_4。 -/ theorem lamHZ : LamCond_4 :=
  linesLam lamGamEq namesEmbedding lamKey lamUnfold lamLine lamHZ_2 zModCEq specMove lamSpan
    moveLam zModIdeal lamMeasurableSet moveComapBound lamSubmodSubfield comapBoundTor
end Arithmetic.AllDegreesForm.ModuleRealization
end
end

section -- P.M32153
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
/-- 由 hqNatCastNeZero 推出 MatrixSubCond。 -/ theorem subEqGrpOver : MatrixSubCond :=
  hqNatCastNeZero (VolumePositivity.divisorsBoundMatrixEq (VolumePositivity.grpOverSubmodSystem VolumePositivity.subEq_23)) (VolumePositivity.evalDistinctMulLeMulOfNonnegLeft VolumePositivity.degEqEquivFin)
    (VolumePositivity.cutDirectSumSubmods VolumePositivity.degEqEquivFin)
    (VolumePositivity.submodSystemSub_15 (VolumePositivity.matrixGrpOver VolumePositivity.subEq_23) (VolumePositivity.castRingHomMatrix VolumePositivity.subEq_23) VolumePositivity.degEqEquivFin)
    (VolumePositivity.unfoldTsumCongrMap (VolumePositivity.grpOver_4 VolumePositivity.subEq_23))
/-- 由 oneBoundOneLePow 推出 PrimesLogCond_2。 -/
theorem arithmeticAllDegreesForm_18 : PrimesLogCond_2 := oneBoundOneLePow (subDirectSumSubmods_2 subEqGrpOver submodSystemInf_2) lamDegEq
/-- 由 gamSumEmpty 推出 PadicValIntENNRealTheory.LogDegCond_2。 -/
theorem arithmeticAllDegreesForm_27 : PadicValIntENNRealTheory.LogDegCond_2 := PadicValIntENNRealTheory.gamSumEmpty arithmeticAllDegreesForm_18
/-- 由 detCastDet 推出 InjectiveSupportMonomCond。 -/ theorem arithmeticAllDegreesForm_32 : InjectiveSupportMonomCond := detCastDet
/-- 由 fiberSumMap 推出 LogFinrankLogCond。 -/ theorem finAux_9 : LogFinrankLogCond :=
  fiberSumMap finAux_10 integralFinsetSumIntegrable submodSystemSub_10 matrixFinCases logLogBound arithmeticAllDegreesForm_18
/-- 由 valueNonnegUnit 推出 PrimesBelowCond。 -/ theorem injInjective_4 : PrimesBelowCond :=
  valueNonnegUnit pairwiseSubDivisibility subNonnegTransGe distLeRange injInjective_2 arithmeticAllDegreesForm_18
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end

section -- P.M27126
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ColumnAxioms SMS.Sub
namespace PrimesIntegralEqCond_6
section Graph
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- 求出 RedEmptyLeft.evalNeEqSm t Λ 的等价表达式。 -/ theorem comapSubmodEq_55 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    RedEmptyLeft.evalNeEqSm t Λ = (Λ.comap t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine aEqB fun x => ?_
  rw [RedEmptyLeft.comapIffInr]
  simp only [specIffTop, sysActIff, arEqElim, arEqEval]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩
end Graph
variable (A : SmMask) (q : Nat.Primes) {n : A.X q}
/-- 改写后证明 A.B.grpPrimes q (⊥ : A.M.Sub ι) n = 0。 -/ theorem subEqZero5 {ι : Type} [Fintype ι] (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub ι) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明 A.B.grpPrimes q (⊤ : A.M.Sub ι) n = 0。 -/
theorem subEqZero4 {ι : Type} [Fintype ι] (hn : (A.natNeEval2 q).intE n = 0) : A.B.grpPrimes q (⊤ : A.M.Sub ι) n = 0 := by
  have intE : (A.natNeEval2 q).T.toLatSys.logIdx n.pt.1 = 0 := hn
  rw [NumFieldPrimesPlaceDegData.grpPrimes, SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.subE2, CSys.card6 n.pt.2, intE, mul_zero]
/-- 改写后证明左端表达式等于 A.B.grpPrimes q S n + A.B.grpPrimes q S' n。 -/
theorem directSumSubmodsEqAdd_4 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.grpPrimes q (S.directSum S' : A.M.Sub (ι ⊕ κ)) n = A.B.grpPrimes q S n + A.B.grpPrimes q S' n := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_directSum, CSys.dirEqAdd3 (A.B.isPurerank q S).1 (A.B.isPurerank q S').1 n.pt.2]
  rfl
/-- 求出 A.B.grpPrimes q (S.map (matZ A.F t)) n 的等价表达式。 -/
theorem closedEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) : A.B.grpPrimes q (S.map (matZ A.F t)) n = A.B.grpPrimes q S n := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, PadicValIntENNRealTheory.PrimesPadicValIntCond.grpOverEq_8 A q h S, CSys.limEqInfCommEq h (A.B.isPurerank q S).1 n.pt.2]
  rfl
/-- 逐步推得 A.B.grpPrimes q T n = A.B.grpPrimes q S n。 -/ theorem actArithActionEq {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.grpPrimes q T n = A.B.grpPrimes q S n := by
  classical
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) := arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (matZ A.F (reindexMat ℤ e)) := by
    rw [applyCastEq]
    refine aEqB fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, closedEq_2 A q (matEqOne36 e)]
/-- 改写后证明 A.B.grpPrimes q S n = 0。 -/ theorem valueEqZero_702 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.grpPrimes q S n = 0 := by
  have eq : S = ⊥ := aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, subEqZero5]
/-- 逐步推得左端表达式等于 ∑ j, A.B.grpPrimes q (S j) n。 -/ theorem subEqSum_3 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine actArithActionEq A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (valueEqZero_702 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← directSumSubmodsEqAdd_4]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine actArithActionEq A q e _ (fun x => ?_) n
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl
/-- 求出 A.B.grpPrimes q (BinFm.piSp U) n 的等价表达式。 -/ theorem sum69 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.grpPrimes q (BinFm.piSp U) n = ∑ j, A.B.grpPrimes q (U j) n := by
  rw [← subEqSum_3 A q n ι U]
  refine actArithActionEq A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [smsIff, BinFm.iffEquiv]
  rfl
variable {A q} {k : ℕ} (E : A.B.SuppDeg k)
/-- 求出 A.B.grpPrimes q (RedEmptyLeft.lam E.z E.R) n 的等价表达式。 -/ theorem lamEqSum_2 (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (RedEmptyLeft.lam E.z E.R) n = ∑ v, (A.natNeEval2 q).b (E.z v) n := by
  rw [RedEmptyLeft.lam, sum69 A q (fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PadicValIntENNRealTheory.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn,
    PadicValIntENNRealTheory.PrimesIsCoprimeCond_2.iocEqRange2 (E.R v) fun a => A.B.grpPrimes q ((E.z v).step a) n, Finset.sum_range]
/-- 改写后证明关于A.B.toGsGeo.StepGen的断言。 -/ theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, BinFm.piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _
/-- 以 A.B.grpPrimes q (E.sections e) n 为上界。 -/ theorem subBound_12 (hn : (A.natNeEval2 q).intE n = 0) {e : ℕ} (he : 2 * E.sumR ≤ e) :
    ∑ v, (A.natNeEval2 q).b (E.z v) n - (A.B.localReal q (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal ≤ A.B.grpPrimes q (E.sections e) n := by
  classical
  set co := RedEmptyLeft.co E.exIsFac E.R e
  set Λ := RedEmptyLeft.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ RedEmptyLeft.TruncCarrier E.R) := (⊤ : A.M.Sub (Fin e)).directSum Λ
  set t := RedEmptyLeft.evalNeElim co
  have word : A.B.toGsGeo.StepGen S := SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)
  have fin : A.B.localReal q t S ≠ ∞ := PadicValIntENNRealTheory.PrimesSupportMonomCond.matNe A q (A.dg.summable t S word)
  have hK : (A.natNeEval2 q).T.IsPure ((A.B.grpOver q S) ⊓ SMS.Sub.comap t ⊥) := by
    rw [← SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.sms4]
    exact (A.B.isPurerank q _).1
  have law := CSys.smsBd2 t (A.B.isPurerank q S).1 hK (A.B.isPurerank q (S.map (matZ A.F t))).1
    (SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.grpOverBound_5 A q t S) fin n.pt.2
  rw [← SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.sms4] at law
  change A.B.grpPrimes q S n ≤ A.B.grpPrimes q _ n + A.B.grpPrimes q (S.map (matZ A.F t)) n + (A.B.localReal q t S).toReal at law
  have evalNe : S.map (matZ A.F t) = ⊤ := by
    rw [RedEmptyLeft.oneApplyEq]
    exact RedEmptyLeft.subEqTop14 _ _ (RedEmptyLeft.subEqTop12 E.toData E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (RedEmptyLeft.TruncCarrier E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) = Matrix.fromRows 1 (matZ A.F co) := by
    ext (i | i) j <;> simp [matZ, Matrix.one_apply]
  have ker : S ⊓ SMS.Sub.comap (matZ A.F t) ⊥ = (E.sections e).map (matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [RedEmptyLeft.oneApplyEq, cast, RedEmptyLeft.lam7 E.toData E.cast E.one e]
    exact comapSubmodEq_55 _ _
  rw [ker, closedEq_2 A q split, evalNe, subEqZero4 A q hn, add_zero] at law
  rw [directSumSubmodsEqAdd_4, subEqZero4 A q hn, zero_add, lamEqSum_2 E hn] at law
  linarith
end PrimesIntegralEqCond_6
open PrimesIntegralEqCond_6 in
/-- 用多项式估计证明条件 PrimesIntegralEqCond_6。 -/ theorem logLogNonneg : PrimesIntegralEqCond_6 := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.logAux_2 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.natNeEval2 q).b (E.z v) n := fun v => by
    rw [SmMask.logAux_2]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hValueEqZero_16 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := SubBigOperatorsTheory.DegLamCond.iocEq_5 A (E.z v) (E.int v)
      rw [hValueEqZero_16 v] at this
      simpa using this
    have hb : ∀ v, (A.natNeEval2 q).b (E.z v) n = 0 := fun v => by
      have := PadicValIntENNRealTheory.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn
      rw [hValueEqZero_16 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [degLog, hR, mul_zero, SubBigOperatorsTheory.DegLamCond.degEqZero3, valueEqZero_702 A q]
    simp
  · have gam := SubBigOperatorsTheory.arithmeticAllDegreesForm_18 A E (2 * E.sumR) {q} hR (by omega)
    rw [Finset.sum_singleton] at gam
    have twist := subBound_12 E hn (le_refl (2 * E.sumR))
    have diffExp := PadicValIntENNRealTheory.LogDegCond_2.logNonneg_19 E.H E.sumR hR
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
    have facBd := mul_nonneg hsq diffExp
    have domDeg := mul_le_mul_of_nonneg_left twist hL
    rw [degLog]
    nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M70281
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm Arithmetic.AllDegreesForm.ColumnAxioms
namespace PrimesBelowCond_2
variable {A : SmMask}
/-- 逐步推得秩的比较关系。 -/ private theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E')
    (s q : A.psIdl) (e : ℕ) : RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, π.rkBd q) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), (q : A.F)) e))) ≤ FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, q) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e), ← FMS.relEqSub (SubBigOperatorsTheory.DataResCond.resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)
/-- 化简后得到 E.saMvP ((s : A.F), (q : A.F))。 -/ private theorem extIffInt {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E')
    {s q : A.psIdl} (hs : E'.saMvP (π.rkBd s, π.rkBd q)) : E.saMvP ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int
/-- 用多项式估计证明秩的比较关系。 -/ private theorem distLeRange {k : ℕ} (E : A.B.SuppDeg k) (π : A.PrA) (E' : BinFm.Data (A.rkBd π).M k) (s q : A.psIdl)
    (h : E.ResH π E') (hs' : E'.saMvP (π.rkBd s, π.rkBd q)) : dist (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) (E'.rHBd (π.rkBd s, π.rkBd q)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  have hp := extIffInt E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, π.rkBd q)) 1 E.sumR := suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) 1 E.sumR := suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, π.rkBd q)).mom1 = (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _ fun a => RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR, RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s q _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]
/-- 逐点验证 D.saMvP (c • p) 等条件。 -/ private theorem matMatIdEq {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ} (D : BinFm.Data M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.saMvP p) : D.saMvP (c • p) ∧ D.rHBd (c • p) = D.rHBd p := by
  have off : D.saMvP (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [BinFm.Data.degNeEval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.stepVarEq off, ← D.stepVarEq hp]
  exact L2F.ext (funext fun a => (D.saturatedHull (D.sectionAt a)).matMatIdEq p hc)
end PrimesBelowCond_2
open PrimesBelowCond_2
/-- 逐步推得条件 PrimesBelowCond_2。 -/ theorem valueNonnegUnit_2 : PrimesBelowCond_2 := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast PrimesBelowCond.rangeInclusionCast C
  refine ⟨PrimesBelowCond.intCoeff C.E, PrimesBelowCond.imageSubsetLhs C.E,
    ⟨PrimesBelowCond.valNonneg65 SubBigOperatorsTheory.subNonnegTransGe C.E, PrimesBelowCond.sumLeDim SubBigOperatorsTheory.subNonnegTransGe C.E⟩,
    ⟨PrimesBelowCond.valueNonneg_130 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (PrimesBelowCond.logBound_128 SubBigOperatorsTheory.arithmeticAllDegreesForm_18 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := SubBigOperatorsTheory.pairwiseSubDivisibility A C P hP
  have hE := hex.choose_spec
  have hFinrankBoundEqPair : P.rkBd (Q : A.psIdl) = (Q : AlgClosZMod P.1) := by simp [Pair.rkBd]
  have hc : (Q : AlgClosZMod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have hFinrankBoundEqCoeff_2 : P.rkBd s = (Q : AlgClosZMod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have hPowEq_337 : (Q : AlgClosZMod P.1) ^ ((P.1 : ℕ) - 2) * (Q : AlgClosZMod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.psIdl := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.psIdl) * s with hsAux_2
  have hFinrankBoundEqCoeff : P.rkBd s' = σ.coeff 0 := by
    rw [hsAux_2, map_mul, map_natCast, hFinrankBoundEqCoeff_2, Nat.cast_pow, ← mul_assoc, hPowEq_337, one_mul]
  have hTop4 : hex.choose.saMvP (P.rkBd s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [BinFm.Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, hFinrankBoundEqCoeff, sub_eq_add_neg] using hu
  have hptAux : (P.rkBd s, P.rkBd (Q : A.psIdl)) = (Q : AlgClosZMod P.1) • (P.rkBd s', (1 : AlgClosZMod P.1)) := by
    rw [hFinrankBoundEqCoeff, hFinrankBoundEqCoeff_2, hFinrankBoundEqPair]
    simp [Prod.smul_mk]
  obtain ⟨hCanonicalHeightsFinrankBound, canonicalHeights_26⟩ := matMatIdEq hex.choose (P.rkBd s', 1) hc hTop4
  rw [← hptAux] at hCanonicalHeightsFinrankBound canonicalHeights_26
  have d := distLeRange C.E P hex.choose s (Q : A.psIdl) hE hCanonicalHeightsFinrankBound
  have hres : onePointSubfield_2 σ = onePointSubfield_2 (P.2 s') := by
    simp only [onePointSubfield_2]
    rw [← hFinrankBoundEqCoeff]
    rfl
  have powLeDist := SubBigOperatorsTheory.injInjective_2 A C P hex.choose s' hE inj hTop4
  rw [hres, powLeDist, ← canonicalHeights_26, PrimesBelowCond.rangeEq_46 C.E hex, ← rr]
  simpa [arFm2] using d
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M09646
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
/-- 由 frobBGt 推出 NumFieldCond_14。 -/ theorem frobBGtSubAnti : NumFieldCond_14 :=
  frobBGt basisFinrankCharPrime (cardCond_21 degLogStep logLogNonneg
    (logMulNonneg matrixMatrix_7 matrixCond_33) (logInsert matrixMatrix_7) finAux_8
    (subNeZeroLog subAnti relGrpOver_8 subStep isEmptyOrNonemptyIsEmptyElim_2 mulOneStep finAux_8) valueNonnegUnit_2)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

section -- P.M18522
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace TopAddHasSumLeTheory
open Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
/-- 改写后证明 ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b)。 -/ theorem natAbsLePow_2 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)
/-- 给出 (BinFm.matA290 α β e j m).natAbs 的上界。 -/ theorem natAbsLePow_7 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.matA290 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.matA290
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbsLePow_2 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp
/-- 给出 (BinFm.mat296 α β e j m).natAbs 的上界。 -/ theorem natAbsLePow_6 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (BinFm.mat296 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinFm.mat296
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbsLePow_2 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp
variable (A : SmMask) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
omit [Fintype ι] [Fintype μ] in
/-- 证明 matZ A.F (s * t) = matZ A.F s * matZ A.F t。 -/ theorem mul45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matZ A.F (s * t) = matZ A.F s * matZ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)
omit [Fintype ι] [Fintype κ] in
/-- 求出 matZ A.F (q • (1 : Matrix ι ι ℤ)) 的等价表达式。 -/ theorem matrixEq_165 [DecidableEq ι] (q : ℤ) : matZ A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 改写后证明 (S.map (matZ A.F l)).map (matZ A.F t) = S。 -/ theorem sEq_26 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matZ A.F l)).map (matZ A.F t) = S := by
  rw [SMS.Sub.hIdL, ← mul45, h, matrixEq_165, SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.matEqS]
/-- 改写后证明下确界的等式。 -/ theorem smsEqBot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : S.map (matZ A.F l) ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, ← mul45, h, matrixEq_165,
    SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit, SMS.Sub.comapIffVal4, inf_bot_eq, SMS.Sub.subEqBot2]
/-- 给出 S.map (matZ A.F l) 的上界。 -/ theorem submodSystemBound_13 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) : S.map (matZ A.F l) ≤ SMS.Sub.comap (matZ A.F t - matZ A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SMS.Sub.comapSmIff3, SMS.Sub.comapEqV, ← PrimesMatrixCond_7.subEq_48, ← mul45, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matZ A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, SMS.Sub.comapEqTop]
  exact le_top
/-- 给出 padicValInt ℓ q * FMS.rank S 的上界。 -/ theorem padicValIntLeToReal [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) : padicValInt ℓ q * FMS.rank S ≤ (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
  have hNeA : A.B.localReal ℓ t (S.map (matZ A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hslAux : (S.map (matZ A.F l)).map (matZ A.F s) = S := by
    simpa using sEq_26 A one_ne_zero (by rw [hs, one_smul]) S
  have e := grpOver_4 subEq_23 A ℓ t (q • s) (S.map (matZ A.F l)) (submodSystemBound_13 A h hs S)
  rw [e, matrixGrpOver subEq_23 A ℓ q s _ hq, hslAux] at hNeA ⊢
  rw [ENNReal.toReal_add (fun h' => hNeA (by rw [h', top_add])) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
/-- 给出 FMS.rank S * Real.log |(q : ℝ)| 的上界。 -/
theorem logBound_265 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l))) :
    FMS.rank S * Real.log |(q : ℝ)| ≤ A.B.rankLeMinpoly t (S.map (matZ A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.localReal ℓ t (S.map (matZ A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasInt q).mul_left (FMS.rank S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicValIntLeToReal A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith
/-- 给出 L * m 的上界。 -/ theorem mulBoundAux_180 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith
/-- 给出 A.dg.deg (S.map (matZ A.F l)) 的上界。 -/
theorem degBoundAux_7 (comonAux : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toGsGeo.StepGen S) :
    A.dg.deg (S.map (matZ A.F l)) ≤ A.dg.deg S - FMS.rank S * Real.log (c.natAbs : ℝ) + 2 * lamBinEnt (2 * e + 1) := by
  have hX : A.B.toGsGeo.StepGen (S.map (matZ A.F l)) := SMS.GeneratedBy.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := comonAux A t (S.map (matZ A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [smsEqBot A hq h, sEq_26 A hq h, (degEqEquivFin A).1, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at K
  have T := logBound_265 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := mulBoundAux_180 e (L := FMS.rank S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SMS.Sub.sId2 S ⊥, FMS.rank_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith
end TopAddHasSumLeTheory
open TopAddHasSumLeTheory in
/-- 在给定条件下推出 SubIsCoprimeCond。 -/
theorem arithmeticAllDegreesForm_42 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond), SubIsCoprimeCond := by
  intro comonAux A p e S hcop hS
  obtain ⟨s, hs⟩ := BinFm.matEqOne15 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow6 _ _ e)
      (natAbsLePow_7 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundAux_7 A comonAux hc hs (BinFm.matEqPow3 _ _ e)
      (natAbsLePow_6 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M78692
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace NotIsCoprimeZeroZeroCeilIntCastTheory
/-- 证明 A.B.toGsGeo.StepGen (E.sections e)。 -/ theorem finAux_5 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 用反证法证明 1 ≤ max p.1.natAbs p.2.natAbs。 -/ theorem oneLeMax2 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h
/-- 给出 (monomialRow p (j + 1) u i).natAbs 的上界。 -/ theorem matrixLeMax (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (monomialRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [monomialRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)
/-- 借助整数运算证明和的等式。 -/ theorem addEqStepAux (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ} (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.sections (j + 1)).map (matZ A.F (monomialRow p (j + 1))) = (E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j) := by
  have hidx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.sumR : ℝ) - j⌉ = (E.sumR : ℤ) - j := by
      rw [show (E.sumR : ℝ) - j = (((E.sumR : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapNe hp, hidx]
  exact congrArg (fun t => (E.sections (j + 1)).map t) (mat69 (Int.castRingHom A.F) p (j + 1))
end NotIsCoprimeZeroZeroCeilIntCastTheory
open NotIsCoprimeZeroZeroCeilIntCastTheory in
/-- 在给定条件下推出 IsCoprimeSupportMonomCond。 -/
theorem arithmeticAllDegreesForm_35 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond), IsCoprimeSupportMonomCond := by
  intro comonAux A k E p j hcop hp hj
  have pos := oneLeMax2 hcop
  have K := comonAux A (monomialRow p (j + 1)) (E.sections (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (finAux_5 A E (j + 1)) (pow_ne_zero j (by omega)) (matrixLeMax p j)
  rw [addEqStepAux A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : lamBinEnt (j + 1 + 1) ≤ lamBinEnt (4 * E.sumR + 1) := monotone4 (by omega)
  have h₀ := valNonneg22 (4 * E.sumR + 1)
  have hK : addLeCard A (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) * (j * ht p) + 2 * lamBinEnt (j + 1 + 1) := by
    unfold addLeCard
    rw [ht, addEqStepAux A E hp j]
    exact K
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M83420
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace CardUnitLogOneTheory
/-- 改写后证明 (PadicPure.ev 0 e k i).natAbs ≤ 1。 -/ theorem natAbsLeOne (e : ℕ) (k : Unit) (i : Fin e) : (PadicPure.ev 0 e k i).natAbs ≤ 1 := by
  rw [PadicPure.dep2]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']
end CardUnitLogOneTheory
/-- 在给定条件下推出 SubDegCond_4。 -/
theorem arithmeticAllDegreesForm_41 : ∀ (_ : Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.MatrixSubCond), SubDegCond_4 := by
  intro comonAux A e S hS
  have h := comonAux A (PadicPure.ev 0 e) S 1 hS one_ne_zero (CardUnitLogOneTheory.natAbsLeOne e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M77668
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
/-- 由 imageSubsetLhs 推出 PrimesLogCond_4。 -/ theorem iocIntegrable_2 : PrimesLogCond_4 :=
  imageSubsetLhs (partToReal (arithmeticAllDegreesForm_41 SubBigOperatorsTheory.subEqGrpOver) matrixSubmodSystem) SubBigOperatorsTheory.arithmeticAllDegreesForm_27 iocIntegrable
/-- 由 mapNatCastMapIntCast 推出 LogCond_7。 -/ theorem intFinDivFin : LogCond_7 :=
  mapNatCastMapIntCast (intFin (divFin (arithmeticAllDegreesForm_42 SubBigOperatorsTheory.subEqGrpOver) finTransEq)
    (arithmeticAllDegreesForm_35 SubBigOperatorsTheory.subEqGrpOver) iocIntegrable) SubBigOperatorsTheory.arithmeticAllDegreesForm_27
/-- 由 kposSupportMonom 推出 PrimesLogCond_5。 -/ theorem iocIntegrableFinLab : PrimesLogCond_5 := kposSupportMonom iocIntegrable_2 (finLab finDet)
/-- 由 toRealZero 推出 PrimesStepCond。 -/ theorem iocIntegrableHsSub : PrimesStepCond := toRealZero iocIntegrable_2 (hsSub matrixDet_13)
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end

section -- P.M03402
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 由 Box.sumRed 推出 LogLog。 -/ theorem mes4 : LogLog :=
  Box.sumRed
    (Box.finSumLeTsum
      (ConvIndexTheory.hyLeRfl ConvIndexTheory.valuationCondVal (ConvIndexTheory.goodKey ConvIndexTheory.valuationCondVal) ConvIndexTheory.hyLeRfl_2)
      SummableNeTopOfTsumNeTopTheory.subCond_2 (Box.hyHz ConvIndexTheory.hyLeRfl_2) (Box.goodStep ConvIndexTheory.valuationCondVal))
    (Box.primesCastNonneg
      (Box.boundSumLeSum (Box.stepSupportMonom (Box.goodStep ConvIndexTheory.valuationCondVal))
        (Box.hyHz ConvIndexTheory.hyLeRfl_2)))
/-- 由 boxSums 推出 ModelCondCond_3。 -/ theorem measureBox : ModelCondCond_3 :=
  boxSums mes4 (partsHU ⟨SummableNeTopOfTsumNeTopTheory.subCond_2, SummableNeTopOfTsumNeTopTheory.finSummable, Box.supBelow⟩) stepNegNonneg
    derivationDerivationEq polynomialLog hnPolyLog logPoly (ConvIndexTheory.boxAux_18 mes4)
    SummableNeTopOfTsumNeTopTheory.finSummableHSClosed SummableNeTopOfTsumNeTopTheory.subBound_26 arithmeticAux_122 ConvIndexTheory.submodHN CMS.constantFamilyComparisonConstant_4 unfoldSumAddDistrib
    CMS.assembleSupFinSummable SubBigOperatorsTheory.arithmeticAllDegreesForm_32 SubBigOperatorsTheory.finAux_9 SubBigOperatorsTheory.injInjective_4 PadicValIntENNRealTheory.intFinDivFin
    PadicValIntENNRealTheory.iocIntegrableFinLab PadicValIntENNRealTheory.iocIntegrableHsSub
end Arithmetic.AllDegreesForm.ColumnAxioms
end

section -- P.M99063
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
/-- 用乘方定义 maxConstantFamily。 -/ def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExpThry.max5 n * 530) ^ 2
/-- 以 (200 * m ^ 3) ^ maxConstantFamily n 定义此量。 -/ def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField Module
open Arithmetic.E (PrimesPmin PowSqLe LogScale max18)
/-- 记录与维数有关的约束。 -/ def HermiteH (n m : ℕ) (F : Type) [Field F] [NumberField F] (J : ℝ) : Prop :=
  constantFamilyComparisonConstant n m * (1 + Real.log (finrank ℚ F)) ^ maxConstantFamily n ≤ J ∧ logFinrank_4 n F ≤ J
/-- 用乘方定义 IndicatorEqNumFieldCarrier。 -/ abbrev IndicatorEqNumFieldCarrier (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  NumFieldRLeIndicatorEqData F n (U ^ 13) (indicatorEqLog F n (U ^ 13)) (indicatorEq_3 F n)
/-- 将 hLe_4、depth 等组织成一组数据。 -/ structure NumFieldDepthCountPminData (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  hLe_4 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * indicator2 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : indicator2 F ≤ U ∧ logFinrank_5 F ≤ t
  size : 4 * indicatorEqLog F n (U ^ 13) ≤ V * J ∧ logRootDiscr F ≤ J ∧ logFinrank_2 F ≤ J ∧ logFinrank_4 n F ≤ J ∧ (Q : ℝ) ^ 100 * indicatorEq_3 F n ≤ J
  level : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.WidthExpThry.max5 n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
/-- 给出 insertRange 的逐点定义。 -/ def insertRange (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ => LiftData.cardMembership (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : SmMask} {n : ℕ}
/-- 用指数函数定义 expLogFinrank。 -/ def expLogFinrank (S : SubRead A n) (V U : ℕ) (J t : ℝ) : LiftData A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
/-- 用指数函数定义 insertRangeSubmod。 -/ def insertRangeSubmod (S : SubRead A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : ValEqElimCond A.F n) : RealDep A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  hMonEqOne := Ω.one
  x := Ω.x
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realAux_2 := t ^ 2
  realAux_5 := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expLogFinrank S V U J t).ρ
  ρ₁ := (expLogFinrank S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
/-- 将 par、num 等组织成一组数据。 -/ structure sm22 (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q V U p j₀ : ℕ) (J t : ℝ) (G : IndicatorEqNumFieldCarrier A.F n U)
    (Ω : ValEqElimCond A.F n) : Prop where
  par : NumFieldDepthCountPminData A.F n Q V U p j₀ J t
  num : PowSqLe S₀ b J t
  facBd : LogScale n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = insertRange p G.r (V * J) G.ℓ t
  elimA3 : FinSupportMonomMvPolyData A 2000
/-- 用存在条件刻画与乘方有关的性质。 -/ def NumFieldLogFinrankCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m → HermiteH n m F J →
  (100 * m ^ 3) ^ 13 ≤ constantFamilyComparisonConstant n m ∧ ∃ V U p j₀ t, NumFieldDepthCountPminData F n (100 * m ^ 3) V U p j₀ J t
/-- 规定基数所需满足的全称条件。 -/
def ContainsSpecialLinearCardCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) (G : IndicatorEqNumFieldCarrier F n U),
  NumFieldDepthCountPminData F n Q V U p j₀ J t → (∀ z ∈ insertRange p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤ t ^ 3
/-- 要求 t ^ 20 ≤ (S.lam : ℝ) 等条件。 -/ def LamExpCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F n}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.lamBinEnt ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤ 24 * J ^ 5 ∧ S.algIndepEqZero ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.ratFuncSubmodule ∧ (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
/-- 规定expLogFinrank所需满足的全称条件。 -/ def SubmodCond_19 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F n}, sm22 S₀ S b C Q V U p j₀ J t G Ω → (expLogFinrank S V U J t).FieldEqSubmatrixCond
/-- 要求满足 (expLogFinrank S V U J t).Base z。 -/
def SubmodInsertRangeCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F n}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ insertRange p G.r (V * J) G.ℓ t, (expLogFinrank S V U J t).Base z
/-- 规定乘方所需满足的全称条件。 -/ def SubmodCond_21 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F n}, sm22 S₀ S b C Q V U p j₀ J t G Ω → SignVec (expLogFinrank S V U J t) G (6 * n * (p + 1) ^ n)
/-- 规定insertRangeSubmod所需满足的全称条件。 -/
def LogFinrankSubmodCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F n}, sm22 S₀ S b C Q V U p j₀ J t G Ω → (insertRangeSubmod S Q V U j₀ J t Ω).LamLowDepData
/-- 规定insertRangeSubmod所需满足的全称条件。 -/
def LogFinrankSubmodCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F n}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  (insertRangeSubmod S Q V U j₀ J t Ω).SubmodLamCond_3 ∧ (insertRangeSubmod S Q V U j₀ J t Ω).CardExpCond
/-- 规定NormFinrankPrimeCond所需满足的全称条件。 -/ def SlopeEstimate : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : PPM.UFRep) (m : ℕ) (J : ℝ),
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → HermiteH T.n m F J → NormFinrankPrimeCond F T s m (constantFamilyComparisonConstant T.n m) J
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M89658
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
/-- 要求满足 SubmodSubgroupEquivCond。 -/
def HeightTransferCond_5 : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmodDecCond → SubmodSubgroupEquivCond
/-- 要求满足 BaseLiftCond。 -/ def HeightTransferCond_21 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodSubgroupEquivCond → BaseLiftCond
/-- 要求满足 BddDeg。 -/ def HeightTransferCond_25 : Prop := NumFieldCond_3 → HtTransferA → SubmodFamCond → SubmodCond_15 → SubmodSubgroupEquivCond → BddDeg
/-- 要求满足 ElimLogCond。 -/
def TypCondCardCondCond : Prop := NumFieldCond_3 → NumFieldExpCond_2 → TypCond_2 → SubmodDecCond → SubmodFamCond → PminInjectiveCond → MetricSpaceDistCond → SubmodSubgroupEquivCond →
  ElimLogCond
/-- 要求满足 CardCond_9。 -/
def TypCondCardCondCond_3 : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodCardCond_7 → SubmodSubgroupEquivCond → CardCond_9
/-- 要求满足 ElimLogCond_2。 -/ def CardCondCond_6 : Prop := NumFieldCond_3 → SubmodDecCond → SubmodFamCond → SubmodElimCond → SubmodSubgroupEquivCond → ElimLogCond_2
/-- 要求满足 NumFieldCond_7。 -/
def TypCondCond : Prop := ArithAllDegreesFormCond_7 → NumFieldDifferentIdealCond → NumFieldFinrankCond_75 → NormedAddCommGroupInnerProduct_5 → NumFieldCond_7
/-- 引入条件 RankInjOnCond。 -/ def TypCondCond_7 : Prop := RankInjOnCond
/-- 要求满足 MatrixMatrixCondCond。 -/ def TypCondCond_2 : Prop := RankInjOnCond → MatrixMatrixCondCond
/-- 要求满足 SubmodIsUnitCond。 -/ def TypCondCond_3 : Prop := TypCond_2 → RankInjOnCond → SubmodIsUnitCond
/-- 要求满足 TopBotCond_4。 -/ def TypCondCond_8 : Prop := TypCond_2 → RankInjOnCond → TopBotCond_4
/-- 要求满足 TopBotCond_3。 -/ def TypCondCond_4 : Prop := SubmodFamCond → TopBotCond_3
/-- 要求满足 SubmodTopCond_3。 -/ def TypCondCond_10 : Prop := NumFieldCond_3 → SubmodTopCond → RankInjOnCond → SubmodTopCond_3
/-- 要求满足 SubmodTopCond_2。 -/
def TypCondCond_9 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → SubmodFamCond → SubmodFamCond_2 → ArithAllDegreesFormCond_12 → SubmodIsUnitCond →
  SubmodTopCond_3 → SubmodTopCond_2
/-- 引入条件 PrimesSubgroupEquivCond_2。 -/ def TypCondCond_6 : Prop := PrimesSubgroupEquivCond_2
/-- 要求满足 TopBotCond_2。 -/
def TypCondCond_5 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodFamCond_2 → ArithAllDegreesFormCond_12 →
  MetricSpaceDistCond → SubmodSubgroupEquivCond → RankInjOnCond → TopBotCond_4 → SubmodTopCond_3 → SubmodTopCond_2 → PrimesSubgroupEquivCond_2 → TopBotCond_2
/-- 要求满足 BddDegreeCond_5。 -/
def CardCondCond_15 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → SubmodFamCond → SubmodFamCond_2 → ArithAllDegreesFormCond_12 → SubmodSubgroupEquivCond →
  RankInjOnCond → SubmodIsUnitCond → SubmodTopCond_3 → SubmodTopCond_2 → PrimesSubgroupEquivCond_2 → BddDegreeCond_5
/-- 要求满足 MatrixCondCond_2。 -/
def CardCondCond_12 : Prop := NumFieldCond_3 → SubmodDecCond → SubmodFamCond → SubmodSubgroupEquivCond → BaseLiftCond → BddDeg → RankInjOnCond → MatrixMatrixCondCond →
  MatrixCondCond_2
/-- 要求满足 BaseCardCond。 -/
def CardCondCond_13 : Prop := NumFieldExpCond_2 → BaseLiftCond → CardCond_9 → RankInjOnCond → TopBotCond_3 → BddDegreeCond_5 → MatrixCondCond_2 → BaseCardCond
/-- 要求满足 LiftSingleCond。 -/ def CardCondCond_9 : Prop := BaseLiftCond → BddDeg → ElimLogCond → CardCond_9 → ElimLogCond_2 → LiftSingleCond
/-- 要求满足 CardMembershipBaseCond。 -/ def CardCondHeightTransferCond_3 : Prop := BaseLiftCond → LiftSingleCond → CardMembershipBaseCond
/-- 要求满足 CardSubmodEqCond。 -/
def CardCondHeightTransferCond_4 : Prop := BaseLiftCond → RankInjOnCond → TopBotCond_3 → TopBotCond_2 → MatrixCondCond_2 → CardSubmodEqCond
/-- 要求满足 SubmodEqPhaseCond。 -/ def CardCondHeightTransferCond_2 : Prop := CardSubmodEqCond → BaseCardCond → MatrixCondCond_2 → SubmodEqPhaseCond
/-- 要求满足 CardCond_58。 -/ def CardCondHeightTransferCond_5 : Prop := BaseCardCond → MatrixCondCond_2 → CardCond_58
/-- 要求满足 CardCond_17。 -/
def CardCondHeightTransferCond : Prop := ArithAllDegreesFormCond_7 → NumFieldExpCond_2 → RankInjOnCond → TopBotCond_3 → BddDegreeCond_5 → BaseCardCond → SubmodEqPhaseCond → CardCond_58 →
  MatrixCondCond_2 → CardCond_17
/-- 要求满足 ArithCond_8。 -/ def HeightTransferDepCondCond_4 : Prop := HtTransferA → ArithCond_8
/-- 要求满足 ArithCond_7。 -/
def HeightTransferDepCondCond_3 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodDecCond → SubmodLocCond_2 → ArithCond_8 → ArithCond_7
/-- 引入条件 DepMatrixDepCond。 -/ def DepCondCond_25 : Prop := DepMatrixDepCond
/-- 要求满足 SubmodLocCond。 -/ def DepCondCond_27 : Prop := NumFieldCond_3 → TypCond_2 → ArithCond_7 → DepMatrixDepCond → SubmodLocCond
/-- 要求满足 DepCond_10。 -/ def DepCondCond_11 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10
/-- 要求满足 SubmodCardCond_5。 -/ def ArithCondTypCond_2 : Prop := SubmodFamCond → SubmodCardCond_5
/-- 要求满足 FamDistCond。 -/ def ArithCondTypCond : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → SubmodDecCond → SubmodFamCond_2 → ArithCond_8 → FamDistCond
/-- 引入条件 PrimesLocCond。 -/ def HeightTransferCond_6 : Prop := PrimesLocCond
/-- 要求满足 StdSubmodCond。 -/ def HeightTransferCond_7 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → SubmodCardCond_7 → DepMatrixDepCond → StdSubmodCond
/-- 要求满足 SubmodSubgroupEquivCond_3。 -/
def HeightTransferCond_24 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → SubmodTopCond → SubmodSubgroupEquivCond_3
/-- 要求满足 StdLogCond。 -/
def HeightTransferDepCondCond_2 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → SubmodSubgroupEquivCond_3 → StdLogCond
/-- 要求满足 SubmodSubgroupEquivCond_2。 -/
def HeightTransferDepCondCond_6 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodDecCond → ArithCond_8 → SubmodSubgroupEquivCond_2
/-- 要求满足 BlockCopies。 -/ def DepH : Prop := ArithCond_8 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → SubmodSubgroupEquivCond_2 → BlockCopies
/-- 引入条件 PrimesSubCond_2。 -/ def DepCondHeightTransferCond : Prop := PrimesSubCond_2
/-- 引入条件 PrimesSubgroupEquivCond。 -/ def DepCondHeightTransferCond_7 : Prop := PrimesSubgroupEquivCond
/-- 引入条件 DepCond_3。 -/ def DepCondHeightTransferCond_3 : Prop := DepCond_3
/-- 要求满足 DepCond_4。 -/ def DepCondHeightTransferCond_6 : Prop := DepCond_3 → DepCond_4
/-- 要求满足 DepCond_5。 -/ def DepCondHeightTransferCond_5 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5
/-- 要求满足 DepCond_8。 -/ def DepCondHeightTransferCond_4 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5 → DepCond_8
/-- 要求满足 DepStdCond_4。 -/ def DepCondHeightTransferCond_2 : Prop := DepCond_3 → StdSubmodCond → SubmodLocCond → BlockCopies → DepStdCond_4
/-- 要求满足 DepStdCond。 -/ def HeightTransferDepCondCond : Prop := NumFieldCond_3 → HtTransferA → DepCond_3 → ArithCond_8 → StdLogCond → DepStdCond
/-- 要求满足 DepPrimesCond。 -/ def DepCondCond_10 : Prop := DepCond_3 → PrimesLocCond → DepPrimesCond
/-- 要求满足 DepPrimesCond_4。 -/
def DepCondCond_9 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → PrimesLocCond → DepPrimesCond → DepPrimesCond_4
/-- 要求满足 DepPrimesCond_2。 -/ def DepCondCond_6 : Prop := NumFieldCond_3 → NeZeroSubmodCond_13 → DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_2
/-- 要求满足 ExplicitInequalitiesCond。 -/ def DepCondCond_28 : Prop := PlaceMatrixCond → DepCond_5 → ExplicitInequalitiesCond
/-- 要求满足 DepPrimesCond_5。 -/ def DepCondCond_17 : Prop := DepPrimesCond_4 → ExplicitInequalitiesCond → DepPrimesCond_5
/-- 要求满足 DepPrimesCond_3。 -/
def DepCondCond_4 : Prop := SubmodSubgroupEquivCond_11 → SubgroupEquivCond_2 → ArithCond_8 → DepPrimesCond_4 → DepPrimesCond_2 → DepPrimesCond_5 → DepPrimesCond_3
/-- 要求满足 DepPrimesCond_7。 -/ def DepCondCond_7 : Prop := DepCond_3 → DepCond_5 → DepCond_8 → SubmodLocCond → SubmodCardCond_5 → FamDistCond → DepPrimesCond_7
/-- 要求满足 DepPrimesCond_9。 -/ def DepCondCond_2 : Prop := DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_4 → DepPrimesCond_9
/-- 要求满足 DepPrimesCond_6。 -/ def DepCondCond_5 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → DepPrimesCond_6
/-- 要求满足 DepPrimesCond_8。 -/ def DepCondCond_8 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → DepPrimesCond_8
/-- 要求满足 DepPrimesCond_10。 -/ def DepCondCond_3 : Prop := DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_10
/-- 要求满足 DepSpecialisesElimCond。 -/ def DepCondCond_14 : Prop := TypCond_2 → DepMatrixDepCond → DepSpecialisesElimCond
/-- 要求满足 DepMatrixCond_3。 -/
def DepCondCond_13 : Prop := SubmodLocCond_2 → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → DepMatrixCond_3
/-- 要求满足 DepMatrixCond_4。 -/ def DepCondCond_12 : Prop := SubmodLocCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixCond_4
/-- 要求满足 DepStdCond_5。 -/
def DepCondCond_20 : Prop := DepCond_3 → DepCond_5 → StdSubmodCond → ArithCond_7 → SubmodCardCond_5 → FamDistCond → ArithCond_8 → DepMatrixCond_4 → DepStdCond_5
/-- 要求满足 DepCond_7。 -/ def DepCondCond_15 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → ArithCond_8 → DepCond_7
/-- 要求满足 DepSubCond_2。 -/ def DepCondCond_19 : Prop := NumFieldCond_3 → DepSubCond_2
/-- 要求满足 DepSubCond。 -/ def DepCondCond_26 : Prop := NumFieldCond_3 → DepCond_3 → SubmodCardCond_5 → DepSubCond_2 → DepSubCond
/-- 要求满足 DepSubgroupEquivCond。 -/ def DepCondCond_21 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10 → DepCond_7 → DepSubCond_2 → DepSubgroupEquivCond
/-- 要求满足 DepForAllDataCond。 -/ def DepCondCond_22 : Prop := NumFieldCond_3 → DepSpecialisesElimCond → DepSubCond → DepSubgroupEquivCond → DepForAllDataCond
/-- 要求满足 DepIntegralEqCond。 -/ def DepCondCond_23 : Prop := SubmodLocCond_2 → ArithCond_8 → ArithCond_7 → DepForAllDataCond → PrimesSubCond_2 → DepIntegralEqCond
/-- 要求满足 DepDist。 -/
def DepCondCond_16 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → DepDist
/-- 要求满足 DepCond_9。 -/ def DepCondCond_18 : Prop := SubmodLocCond_2 → ArithCond_8 → DepMatrixDepCond → DepForAllDataCond → DepCond_9
/-- 要求满足 DepDepCondCond。 -/ def DepCondLiouvilleCond_3 : Prop := DepMatrixDepCond → DepSubCond → DepSubgroupEquivCond → DepDepCondCond
/-- 要求满足 ToBlocksCond。 -/
def DepCondLiouvilleCond_6 : Prop := NumFieldExpCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmodSubgroupEquivCond_3 → DepMatrixCond_3 →
  DepCond_7 → DepSubCond → DepSubgroupEquivCond → ToBlocksCond
/-- 要求满足 Liouville。 -/
def DepCondLiouvilleCond_4 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmodCardCond_5 → FamDistCond → PrimesSubgroupEquivCond → DepForAllDataCond →
  DepIntegralEqCond → DepDist → Liouville
/-- 要求满足 NumRk。 -/ def DepLiouville : Prop := NumFieldCond_3 → NumFieldExpCond_2 → DepCond_3 → SubmodCardCond_5 → DepSubCond → DepSubgroupEquivCond → NumRk
/-- 引入条件 OrderReductionHypothesesDepCond。 -/ def DepCondLiouvilleCond_9 : Prop := OrderReductionHypothesesDepCond
/-- 要求满足 DepStdCond_2。 -/ def DepCondLiouvilleCond_2 : Prop := ArithAllDegreesFormCond_7 → NumFieldExpCond_2 → DepStdCond_2
/-- 要求满足 DepOrderReductionHypothesesCond。 -/
def DepCondLiouvilleCond_8 : Prop := NumFieldExpCond_2 → OrderReductionHypothesesDepCond → DepOrderReductionHypothesesCond
/-- 要求满足 DepMatrixCond_2。 -/ def DepCondLiouvilleCond_5 : Prop := DepMatrixDepCond → DepMatrixCond_2
/-- 要求满足 StdOrderReductionHypothesesCond。 -/
def DepCondLiouvilleCond_7 : Prop := OrderReductionHypothesesDepCond → DepStdCond_2 → DepMatrixCond_2 → DepStdCond_3 → DepStdCond_5 → DepCond_9 →
  DepDepCondCond → ToBlocksCond → Liouville → NumRk → DepOrderReductionHypothesesCond → StdOrderReductionHypothesesCond
/-- 引入条件 NumFieldLogFinrankCond_2。 -/ def SubmodCondCond_14 : Prop := NumFieldLogFinrankCond_2
/-- 要求满足 ContainsSpecialLinearCardCond_10。 -/ def ArithAllDegreesFormCond_19 : Prop := CardMembershipCardCond → ContainsSpecialLinearCardCond_10
/-- 引入条件 LamExpCond。 -/ def ArithAllDegreesFormCond_21 : Prop := LamExpCond
/-- 要求满足 SubmodCond_19。 -/ def CardCondCond_10 : Prop := LamExpCond → SubmodCond_19
/-- 要求满足 SubmodInsertRangeCond。 -/
def ArithAllDegreesFormCond_51 : Prop := NumFieldPrimesCond → ContainsSpecialLinearCardCond_10 → LamExpCond → SubmodInsertRangeCond
/-- 要求满足 SubmodCond_21。 -/ def CardCondCond_8 : Prop := LamExpCond → SubmodCond_19 → SubmodInsertRangeCond → CardMembershipBaseCond → SubmodCond_21
/-- 要求满足 LogFinrankSubmodCond。 -/ def ArithAllDegreesFormCond_36 : Prop := NumFieldExpCond_2 → LamExpCond → LogFinrankSubmodCond
/-- 要求满足 LogFinrankSubmodCond_2。 -/
def ArithAllDegreesFormCond_46 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → CardCond_17 → LamExpCond → SubmodCond_19 → SubmodCond_21 →
  LogFinrankSubmodCond_2
/-- 将 finish、liouvilleAux_54 等组织成一组数据。 -/ structure BirationalData : Prop where
  finish : HeightTransferCond_5
  liouvilleAux_54 : HeightTransferCond_21
  liouvilleAux_50 : HeightTransferCond_25
  liouvilleAux_65 : TypCondCardCondCond
  liouvilleAux_70 : TypCondCardCondCond_3
  liouvilleAux_47 : CardCondCond_6
  liouvilleAux_53 : TypCondCond
  codeEquivFin : TypCondCond_7
  liouvilleAux_68 : TypCondCond_2
  swapAt : TypCondCond_3
  liouvilleAux_58 : TypCondCond_8
  hflatCharZero : TypCondCond_4
  liouvilleAux_66 : TypCondCond_10
  liouvilleAux_69 : TypCondCond_9
  liouvilleAux_31 : TypCondCond_6
  hMap_30 : TypCondCond_5
  liouvilleAux_64 : CardCondCond_15
  liouvilleAux_51 : CardCondCond_12
  liouvilleAux_55 : CardCondCond_13
  liouvilleAux_61 : CardCondCond_9
  liouvilleAux_46 : CardCondHeightTransferCond_3
  liouvilleAux_62 : CardCondHeightTransferCond_4
  liouvilleAux_60 : CardCondHeightTransferCond_2
  liouvilleAux_79 : CardCondHeightTransferCond_5
  liouvilleAux_56 : CardCondHeightTransferCond
  depInd : SubmodSubgroupEquivCond_10
  existsDisjointRenaming : NeZeroSubmodCond_13
  liouvilleAux_81 : HeightTransferCond_56
  liouvilleAux_82 : HeightTransferCond_53
  liouvilleAux_80 : HeightTransferCond_55
  liouvilleAux_83 : HeightTransferCond_54
  arithmeticCond : HeightTransferDepCondCond_4
  liouvilleAux_2 : HeightTransferDepCondCond_3
  liouvilleAux_6 : DepCondCond_25
  liouvilleAux_26 : DepCondCond_27
  liouvilleAux_9 : DepCondCond_11
  liouvilleAux_5 : ArithCondTypCond_2
  liouvilleAux_3 : ArithCondTypCond
  liouvilleAux_13 : HeightTransferCond_6
  liouvilleAux_45 : HeightTransferCond_7
  liouvilleAux_29 : HeightTransferCond_24
  liouvilleAux_17 : HeightTransferDepCondCond_2
  liouvilleAux_67 : HeightTransferDepCondCond_6
  exMatDiagonal : DepH
  upperBound : DepCondHeightTransferCond
  linearIndependentFintypeCardLe : DepCondHeightTransferCond_7
  liouvilleAux : DepCondHeightTransferCond_3
  liouvilleAux_38 : DepCondHeightTransferCond_6
  liouvilleAux_4 : DepCondHeightTransferCond_5
  liouvilleAux_12 : DepCondHeightTransferCond_4
  liouvilleAux_41 : DepCondHeightTransferCond_2
  pointRep : HeightTransferDepCondCond
  liouvilleAux_14 : DepCondCond_10
  liouvilleAux_15 : DepCondCond_9
  liouvilleAux_11 : DepCondCond_6
  denDom : DepCondCond_28
  liouvilleAux_16 : DepCondCond_17
  liouvilleAux_40 : DepCondCond_4
  liouvilleAux_42 : DepCondCond_7
  liouvilleAux_36 : DepCondCond_2
  liouvilleAux_34 : DepCondCond_5
  liouvilleAux_39 : DepCondCond_8
  liouvilleAux_37 : DepCondCond_3
  liouvilleAux_32 : DepCondCond_14
  liouvilleAux_19 : DepCondCond_13
  liouvilleAux_33 : DepCondCond_12
  liouvilleAux_22 : DepCondCond_20
  liouvilleAux_20 : DepCondCond_15
  liouvilleAux_35 : DepCondCond_19
  liouvilleAux_8 : DepCondCond_26
  liouvilleAux_7 : DepCondCond_21
  liouvilleAux_10 : DepCondCond_22
  liouvilleAux_21 : DepCondCond_23
  corner : DepCondCond_16
  liouvilleAux_23 : DepCondCond_18
  liouvilleAux_27 : DepCondLiouvilleCond_3
  congruence : DepCondLiouvilleCond_6
  liouville : DepCondLiouvilleCond_4
  reduction : DepLiouville
  liouvilleAux_28 : DepCondLiouvilleCond_9
  othersAux : DepCondLiouvilleCond_2
  liouvilleAux_24 : DepCondLiouvilleCond_8
  liouvilleAux_25 : DepCondLiouvilleCond_5
  liouvilleAux_43 : DepCondLiouvilleCond_7
  liouvilleAux_52 : SubmodCondCond_14
  liouvilleAux_18 : ArithAllDegreesFormCond_19
  liouvilleAux_30 : ArithAllDegreesFormCond_21
  liouvilleAux_57 : CardCondCond_10
  liouvilleAux_63 : ArithAllDegreesFormCond_51
  liouvilleAux_49 : CardCondCond_8
  liouvilleAux_48 : ArithAllDegreesFormCond_36
  liouvilleAux_59 : ArithAllDegreesFormCond_46
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

section -- P.M98376
open scoped NNReal
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
/-- 分情况证明 0 ≤ K.exMvPEval I 等条件。 -/ theorem RealDep.LamLowDepData.valueNonneg_291 (hN : K.LamLowDepData) (I : K.C) : 0 ≤ K.exMvPEval I ∧ K.exMvPEval I ≤ K.x := by
  unfold RealDep.exMvPEval
  split_ifs
  exacts [⟨le_rfl, hN.logDetEqMax.2.2.2.2.2⟩, ⟨hN.logDetEqMax.2.2.2.2.2, le_rfl⟩]
/-- 给出 K.logBd t I 的上界。 -/
theorem RealDep.LamLowDepData.logBoundLePow (hN : K.LamLowDepData) (t : ℝ) (I : K.C) : K.logBd t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I := by
  unfold RealDep.logBd
  split_ifs
  · exact le_rfl
  · linarith [(hN.valueNonneg_291 I).2, hN.flat.2, hN.valuePos_3, div_pos hN.valuePos_3 (hN.powBd2 12)]
/-- 逐步推得 z = 0。 -/ theorem RealDep.LamLowDepData.zEqZero_2 (hN : K.LamLowDepData) {t c : ℝ} {I : K.C} {z : ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.logBd t I))) : z = 0 := by
  have hJA : 100 ≤ K.J := by
    have h := hN.powBoundAux_20 hN.valuePos_3.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.1, hN.logDetEqMax.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.logBd t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, RealDep.logBd, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)
/-- 以 3 * K.x 为上界。 -/ theorem rangeInclusionLtMul {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.LamLowDepData)
    (hR : RangeInclusionDepDepData K dep τ) {R : DepSmDep K dep τ} {q : Nat.Primes} {m : ℕ} (hg : ValH R q m) {l : ι}
    (h : top K τ l ≠ rangeInc K τ l) : (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.logDetEqMax.1])) (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

section -- P.M01931
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
set_option maxRecDepth 5000 in
/-- 逐步推得条件 ArithCondTypCond。 -/ theorem hyHi : ArithCondTypCond := by
  intro parAux_21 fderivAux_19 lamAux_85 hyAux_4 hyAux_3 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.valueNonneg_10
  have hByEq_2 := hK.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have hTraceIntermediateField : 0 ≤ K.S.algIndepEqZero := Real.sqrt_nonneg _
  have hTrdegEq := hK.oneBound_26
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.powLeF (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.oneLeLam 59
    push_cast at h₁
    linarith
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 < K.S.card := by
    refine hK.xLtCard ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hPowEq_34 : c + c' ≤ K.Q ^ 200 := hc.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num))
  have hlowAux := (hyAux_3 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hPowEq_34)
  have hLow3 := (hyAux_3 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hPowEq_34)
  have hπ := hK.arithmeticOrder.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.ssrMvP Z w d x f j m → K.S.SmBd Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (parAux_21 K.S).mono hx.2 le_rfl fun P hP hR => (lamAux_85 K.S P Z w d x f _ hP hR).opTgt x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hyAux_4 K.S Z w a b y y' e e' _ _ _ hF hlowAux hLow3 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hAddLeFoldl
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2, (fderivAux_19 K.S a b).2.2⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
