import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.BinaryHeight
import Conjectures.Goldbach.AlreadRidoutPlaces.EliminationIdeals
import Conjectures.Goldbach.AlreadRidoutPlaces.WittPolynomialMaps
import Conjectures.Goldbach.AlreadRidoutPlaces.WittScalars

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 建立齐次型取值的算术条件并把逼近误差与取值上界连接起来。 -/

/- P.M33002 → P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomialDataCondition
   直接导入 P.M56484、P.M97282。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 为两个变量各取两层向量坐标。 原名 w439130.v447140.w184290。-/
abbrev twoDepths : Fin 2 → ℕ := fun _ => 2
/-- 用两个自然数定义二元多项式的实权向量。 原名 w439130.v447140.w755173。-/
def binaryWeights (a b : ℕ) : Fin 2 → ℝ := ![(a : ℝ), (b : ℝ)]
/-- 在素域的代数闭包上，把二元式代入两组通用向量坐标。 原名 w439130.v447140.w582686。-/
def liftBinaryForm (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ) : WittVector p (psIdl (ResGeo.PFC p) twoDepths) :=
  aeval (aevalId p twoDepths (ResGeo.PFC p)) Φ
end Arithmetic.Roth
end
end

/- P.M72417 → P.AbcPolynomialMethod.BinaryFormValueBounds.IsRelPrimeExpand
   直接导入 P.M33002。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
section
variable (p : ℕ)
/-- 用列号和层号指定两列两层中的一个坐标。 原名 w439130.v447140.w851393.w321856。-/
def coordIndex (i j : Fin 2) : inrE twoDepths := ⟨(i, (j : ℕ)), j.isLt⟩
/-- 把变量升至素数次幂与全式乘方之差逐系数除以该素数。 原名 w439130.v447140.w851393.w861641。-/
def frobeniusError (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))
/-- 构造在给定整数点消失的加权齐次二项式。 原名 w439130.v447140.w851393.w652651。-/
def pointBinomial (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a
/-- 统计指定加权次数的二元单项式指数对。 原名 w439130.v447140.w851393.w247045。-/
def weightCount (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w).card
variable [Fact p.Prime]
/-- 素域的代数闭包，用作约化后的系数域。 原名 w439130.v447140.w851393.w646443。-/
abbrev PrimeClosure : Type := ResGeo.PFC p
/-- 在素域的代数闭包上取二元多项式环。 原名 w439130.v447140.w851393.w669257。-/
abbrev BinaryRing : Type := MvPolynomial (Fin 2) (PrimeClosure p)
/-- 以二元式为系数的辅助一元多项式环。 原名 w439130.v447140.w851393.w101355。-/
abbrev AuxPoly : Type := Polynomial (BinaryRing p)
/-- 把整系数二元式约化到正特征的系数域。 原名 w439130.v447140.w851393.w454857。-/
def reduceForm (Φ : MvPolynomial (Fin 2) ℤ) : BinaryRing p := map (Int.castRingHom (PrimeClosure p)) Φ
/-- 对整除所得的弗罗贝尼乌斯误差再作约化。 原名 w439130.v447140.w851393.w116538。-/
def reduceError (Φ : MvPolynomial (Fin 2) ℤ) : BinaryRing p := map (Int.castRingHom (PrimeClosure p)) (frobeniusError p Φ)
/-- 要求约化后无重因子，权不全为一时还须避开坐标轴因子。 原名 w439130.v447140.w851393.w032595。-/
def GoodReduction (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (reduceForm p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : BinaryRing p) ∣ reduceForm p Φ ∧ ¬ (X 1 : BinaryRing p) ∣ reduceForm p Φ))
/-- 将二元式的两个变量分别嵌入两列底层坐标。 原名 w439130.v447140.w851393.lo。-/
def lo : BinaryRing p →ₐ[PrimeClosure p] psIdl (PrimeClosure p) twoDepths := rename fun i => coordIndex i 0
/-- 将两列的底层幂和上层坐标交叉相乘后取加权差。 原名 w439130.v447140.w851393.w847231。-/
def crossCoordinate (a b : ℕ) : psIdl (PrimeClosure p) twoDepths :=
  C (b : PrimeClosure p) * X (coordIndex 1 0) ^ p * X (coordIndex 0 1) - C (a : PrimeClosure p) * X (coordIndex 0 0) ^ p * X (coordIndex 1 1)
/-- 对系数使用底层嵌入，以交叉坐标代入辅助变量。 原名 w439130.v447140.w851393.v602423。-/
def liftAux (a b : ℕ) : AuxPoly p →+* psIdl (PrimeClosure p) twoDepths := Polynomial.eval₂RingHom (lo p).toRingHom (crossCoordinate p a b)
/-- 把辅助式提升到两层坐标，再用整数点对应的向量求值。 原名 w439130.v447140.w851393.w271110。-/
def evalAux (a b : ℕ) (x : Fin 2 → ℤ) (f : AuxPoly p) : PrimeClosure p := ev (PrimeClosure p) twoDepths (wittVec2 p (PrimeClosure p) x) (liftAux p a b f)
/-- 对系数求第一偏导，再减去指定单项式乘一元导数。 原名 w439130.v447140.w851393.w908460。-/
def twistedDeriv (b : ℕ) (f : AuxPoly p) : AuxPoly p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f
/-- 用第一偏导的素数次幂和约化误差构造一次式。 原名 w439130.v447140.w851393.w603970。-/
def firstLinear (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : AuxPoly p :=
  Polynomial.C (pderiv 0 (reduceForm p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p * reduceError p Ψ)
/-- 用第二偏导的素数次幂取负作斜率构造一次式。 原名 w439130.v447140.w851393.w989800。-/
def secondLinear (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : AuxPoly p :=
  -(Polynomial.C (pderiv 1 (reduceForm p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a : PrimeClosure p) * X 0 ^ p * reduceError p Ψ)
/-- 取约化二元式两个偏导的素域线性组合。 原名 w439130.v447140.w851393.w697402。-/
def directional (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : BinaryRing p :=
  C (algebraMap (ZMod p) (PrimeClosure p) l) * pderiv 0 (reduceForm p Ψ) + C (algebraMap (ZMod p) (PrimeClosure p) m) * pderiv 1 (reduceForm p Ψ)
/-- 用给定方向的两系数组合两个辅助一次式。 原名 w439130.v447140.w851393.w988498。-/
def directionalLinear (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : AuxPoly p :=
  Polynomial.C (C (algebraMap (ZMod p) (PrimeClosure p) l)) * firstLinear p b Ψ - Polynomial.C (C (algebraMap (ZMod p) (PrimeClosure p) m)) * secondLinear p a Ψ
/-- 规定各系数的加权次数，要求超出权预算的系数为零。 原名 w439130.v447140.w851393.w239030。-/
def WeightedCoeffs (a b E : ℕ) (f : AuxPoly p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)
/-- 乘以互素的齐次因子后按指定式展开，逐项要求相应幂整除。 原名 w439130.v447140.w851393.w166059。-/
def OrderAtLeast (a b : ℕ) (h : BinaryRing p) (om : AuxPoly p) (r : ℕ) (Q : AuxPoly p) : Prop :=
  ∃ (s : BinaryRing p) (w n : ℕ) (c : ℕ → BinaryRing p), s.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j
/-- 要求一次项系数齐次且互素，扭曲求导的结果含指定高次因子。 原名 w439130.v447140.w851393.w299659。-/
def AdaptedLinear (a b : ℕ) (h : BinaryRing p) (om : AuxPoly p) : Prop :=
  ∃ (u v g : BinaryRing p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w ∧ IsRelPrime u h ∧ twistedDeriv p b om = Polynomial.C (h ^ (p - 1) * g)
/-- 矩阵第 k 行记录对辅助式迭代求导 k 次后的各系数。 原名 w439130.v447140.w851393.v778588。-/
def jetMatrix (b T : ℕ) (Q : AuxPoly p) : Matrix (Fin (T + 1)) (Fin (T + 1)) (BinaryRing p) := fun k j => ((twistedDeriv p b)^[k] Q).coeff j
end
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M05058 → P.AbcPolynomialMethod.BinaryFormValueBounds.ArithmeticRothCondition
   直接导入 P.M23309、P.M97282、P.M64819。-/
section
namespace Arithmetic.Roth
/-- 取次数参数与阶数参数的乘积型尺度。 原名 w439130.v447140.w772693。-/
def rothSize (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
end Arithmetic.Roth
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
end Arithmetic.Roth
end
end

/- P.M10391 → P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition
   直接导入 P.M21204、P.M05058。-/
section
namespace Arithmetic.Roth
/-- 以变量数、次数的平方和精度参数规定初始规模。 原名 w439130.v447140.w886195。-/
def baseDegree (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)
/-- 取初始值加一，再按层数反复平方。 原名 w439130.v447140.w858573。-/
def squaredScale (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S
/-- 用次数和变量数构造规模估计中的修正项。 原名 w439130.v447140.w356611。-/
def degreeCorrection (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (baseDegree n d t + 1)
/-- 把反复平方所得的界与次数修正项、线性项相加。 原名 w439130.v447140.w210011。-/
def combinedScale (n d t : ℕ) : ℕ := squaredScale (2 * (n - 1)) (baseDegree n d t) + degreeCorrection n d t + 4 * n
/-- 放大合成尺度并补入初始规模和次数项。 原名 w439130.v447140.w581183。-/
def enlargedScale (n d t : ℕ) : ℕ := 6 * combinedScale n d t + baseDegree n d t + 8 * (d + 2)
/-- 按两个基准量之和及阶数的平方设置上界。 原名 w439130.v447140.w283155。-/
def quadraticBudget (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2
/-- 按给定常数和次数的平方定义上界。 原名 w439130.v447140.w836684。-/
def degreeBudget (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2
/-- 用次数的二进制位数和精度的平方规定规模。 原名 w439130.v447140.w591814。-/
def binaryLogScale (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2
/-- 将精度参数变换为十二倍再加十一。 原名 w439130.v447140.w149115。-/
def linearPrecision (t : ℕ) : ℕ := 12 * t + 11
end Arithmetic.Roth
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 给第零项指定一个值，其余各项使用另一个值。 原名 w439130.v447140.w209927。-/
def firstAndRest (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁
end Arithmetic.Roth
end
end

/- P.M30919 → P.AbcPolynomialMethod.BinaryFormValueBounds.OneBound
   直接导入 P.M05058。-/
section
namespace Arithmetic.Roth
/-- 非零整系数二元式的系数绝对值之和至少为一。 原名 w439130.v447140.w981920。-/
theorem formMassLower {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ formMass F := by
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hF (MvPolynomial.support_eq_empty.mp h)
  have hc : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  unfold formMass
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)
end Arithmetic.Roth
end

/- P.M34166 → P.AbcPolynomialMethod.BinaryFormValueBounds.Polynomial
   直接导入 P.M10391。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 把二元整系数式的第二变量置为一，得到一元多项式。 原名 w439130.v447140.w612610。-/
def affineForm (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)
/-- 一元切片在整数处的值等于原式在相应仿射点的值。 原名 w439130.v447140.w665223。-/
theorem affineEval (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (affineForm F).eval t = evalPair F t 1 := by
  unfold affineForm evalPair
  rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]
/-- 齐次二元式的支撑中每一项的两指数之和相同。 原名 w439130.v447140.w734854。-/
theorem homogeneousSum {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]
/-- 切片次数不超过原二元式的齐次次数。 原名 w439130.v447140.w172585。-/
theorem affineDegree {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (affineForm F).natDegree ≤ d := by
  unfold affineForm
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := homogeneousSum hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
/-- 由齐次性恢复切片各项在原二元式中的系数。 原名 w439130.v447140.w261434。-/
theorem affineCoeff {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (affineForm F).coeff (m 0) = F.coeff m := by
  unfold affineForm
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeInProof
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply hNeInProof
      have h1 := homogeneousSum hF hm
      have h2 := homogeneousSum hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h
/-- 非零齐次式在第二变量取一后不会恒为零。 原名 w439130.v447140.w335041。-/
theorem affineNonzero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : affineForm F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := affineCoeff hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm
/-- 用一元根数上界在绝对值至多为次数加一的负整数中选取非零见证。 原名 w439130.v447140.w043097。-/
theorem negativeWitness {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeBinary d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ evalPair F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra hallImpl
  push_neg at hallImpl
  apply affineNonzero hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (affineForm F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [affineEval]
    have := hallImpl ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (affineDegree hF.1)
end Arithmetic.Roth
end
end

/- P.M56035 → P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomialPolynomial
   直接导入 P.M30919。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 补入第二变量的幂，将一元整系数多项式齐次化。 原名 w439130.v447140.w946152。-/
def homogenizeBinary (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)
/-- 把有理系数二元式改写为以另一变量多项式为系数的一元式。 原名 w439130.v447140.w766725。-/
def rationalSplit : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1
/-- 展开齐次化后在整数点处的求值和式。 原名 w439130.v447140.w624964。-/
theorem homogenizedEval (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    evalPair (homogenizeBinary d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [evalPair, homogenizeBinary, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
/-- 第二坐标可逆时，齐次式的值等于一元式在比值处的值乘分母幂。 原名 w439130.v447140.w422515。-/
theorem homogenizedRatio {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((evalPair (homogenizeBinary d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval ((x : K) / y) := by
  rw [homogenizedEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi2Impl : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have distInProof_13 : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi2Impl]
  rw [distInProof_13, div_pow]
  simp only [eq_intCast]
  field_simp
/-- 将齐次化表示为由原支撑索引的二元单项式之和。 原名 w439130.v447140.w323738。-/
theorem homogenizedTerms (d : ℕ) (f : Polynomial ℤ) :
    homogenizeBinary d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold homogenizeBinary
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]
/-- 从齐次式的互补指数项读回原多项式的系数。 原名 w439130.v447140.w124793。-/
theorem homogenizedCoeff (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (homogenizeBinary d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [homogenizedTerms, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [if_neg]
    intro h
    apply hik
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]
/-- 齐次化保持系数绝对值之和。 原名 w439130.v447140.w909631。-/
theorem homogenizedMass (d : ℕ) (f : Polynomial ℤ) : formMass (homogenizeBinary d f) = coefficientNorm f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (homogenizeBinary d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, homogenizedTerms, coeff_sum] at hm
    obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at hNeInProof
    split_ifs at hNeInProof with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl hNeInProof
  unfold formMass coefficientNorm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [homogenizedCoeff]
/-- 一元次数不超过 d 时，齐次化给出 d 次齐次式。 原名 w439130.v447140.w797842。-/
theorem homogenizedDegree {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (homogenizeBinary d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have hi2Impl : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h
/-- 将整数系数映入有理数域后逐项展开齐次化。 原名 w439130.v447140.w440354。-/
theorem homogenizeRational (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (homogenizeBinary d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [homogenizeBinary, map_sum]
/-- 将常数乘两个变量幂的单项式转为一元表示。 原名 w439130.v447140.w422030。-/
theorem splitMonomialPower (a : ℚ) (i j : ℕ) :
    rationalSplit (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : rationalSplit (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : rationalSplit (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : rationalSplit (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := rationalSplit.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [rationalSplit, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring
/-- 在有理数域上证明齐次化所得二元式无重因子。 原名 w439130.v447140.w241449。-/
theorem homogenizedSquarefree {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (homogenizeBinary d f)) := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, hPdef⟩ : ∃ P, P = rationalSplit (MvPolynomial.map (Int.castRingHom ℚ) (homogenizeBinary d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [hPdef, homogenizeRational, map_sum]
    simp only [splitMonomialPower]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr rEqZero
    exact_mod_cast this
  have hNatDegreeLeN : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have hLeadingCoeffEqCoeff_2 : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, hNatDegreeLeN, hPc, Nat.sub_self, pow_zero, mul_one]
  have hAsIdealIff : IsUnit P.leadingCoeff := by
    rw [hLeadingCoeffEqCoeff_2]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have hSubringGtMvPolynomial : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, hAEqAdd⟩ : ∃ A, A = rationalSplit a := ⟨_, rfl⟩
  have hA : P = A * A * rationalSplit b := by
    rw [hPdef, hb, map_mul, map_mul, hAEqAdd]
  have hYMembership : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ hAsIdealIff
    exact ⟨A.leadingCoeff * (rationalSplit b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) * (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(rationalSplit b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← hSubringGtMvPolynomial, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have hdegImpl : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hYMembership.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← hdegImpl]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have hIsUnitEqBy_12 : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [hAEqAdd] at hIsUnitEqBy_12
  simpa using hIsUnitEqBy_12.map rationalSplit.symm
/-- 利用有理根限制排除第二坐标非零时的整数零点。 原名 w439130.v447140.w069626。-/
theorem homogenizedNonzero {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    evalPair (homogenizeBinary d f) x y ≠ 0 := by
  intro h0
  have hyqImpl : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := homogenizedRatio (K := ℚ) hd.le x y hyqImpl
  rw [h0, Int.cast_zero] at h
  have oneLeExpExp : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hyqImpl)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr oneLeExpExp
  have hdegImpl : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdegImpl] at h1
  have : d = 1 := by exact_mod_cast h1
  omega
/-- 把整系数多项式在实数处的值写为支撑上的有限和。 原名 w439130.v447140.w729142。-/
theorem evalRealExpansion (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp
/-- 用系数绝对值之和控制实根的绝对值。 原名 w439130.v447140.w529157。-/
theorem realRootBound {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (hd1Impl : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ coefficientNorm f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ coefficientNorm f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [evalRealExpansion, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have hi2Impl : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ coefficientNorm f := by
    unfold coefficientNorm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ coefficientNorm f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos
/-- 递推估计有界区间上两个同次幂的差。 原名 w439130.v447140.v848100。-/
theorem powerDifferenceBound {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (hvAux : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := powerDifferenceBound hR hu hvAux i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have hviImpl : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hvAux i
    have hCastSuccIdentity_2 : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right hCastSuccIdentity_2 hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| := add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right hviImpl (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]
/-- 逐项使用幂差估计，控制实数处多项式值的变化。 原名 w439130.v447140.w312723。-/
theorem evalDifferenceBound {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (hvAux : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * coefficientNorm f * R ^ d * |u - v| := by
  rw [evalRealExpansion, evalRealExpansion, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hi2Impl : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := powerDifferenceBound hR hu hvAux i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast hi2Impl) (pow_le_pow_right₀ hR hi2Impl)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * coefficientNorm f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold coefficientNorm
        ring
end Arithmetic.Roth
end
end

/- P.M56132 → P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomial
   直接导入 P.M10391。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 以两个整系数线性式同时替换二元式的两个变量。 原名 w439130.v447140.w505077。-/
def binaryChange (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F
end Arithmetic.Roth
end
end

/- P.M77217 → P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtConditionCondition
   直接导入 P.M35311、P.M10391。-/
section
namespace Arithmetic.Roth
/-- 用层数、次数及精度参数确定重数分组的尺度。 原名 w439130.v447140.w298934。-/
def groupingScale (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)
/-- 合并各项辅助上界，设置整数消失判据的规模参数。 原名 w439130.v447140.w117626。-/
def integerBudget (n d t : ℕ) : ℕ :=
  (groupingScale n d t ^ 2 + 1) * (enlargedScale n d t + (d + 2 * rothSize d t + 2) ^ 8 + 1) + 2 * groupingScale n d t ^ 2 + 7
/-- 将消失判据的界函数代入二元式的高度估计。 原名 w439130.v447140.w617737。-/
def binaryHeightBudget (B : ℕ → ℕ) (n d t : ℕ) : ℕ := degreeBudget (quadraticBudget (B (integerBudget n d t)) (B (integerBudget n d t)) (integerBudget n d t)) d
/-- 把二元式判据常数换算为含二进制位数的逼近界。 原名 w439130.v447140.w591566。-/
def ridoutBound (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * binaryLogScale (d + 2) t
/-- 在固定的二层三次情形下放大精度并换算常数。 原名 w439130.v447140.w830069。-/
def cubicBound (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10
end Arithmetic.Roth
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 以五个主变量及每个重数组的两个因子变量编码点值。 原名 w439130.v447140.w502142。-/
abbrev ValueVariables (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)
/-- 为两条基本关系和各组的分解关系编号。 原名 w439130.v447140.w689035。-/
abbrev RelationIndex (R : ℕ) : Type := Fin 2 ⊕ Fin R
/-- 为两项基本生成元和各组附加生成元编号。 原名 w439130.v447140.w688348。-/
abbrev GeneratorIndex (R : ℕ) : Type := Fin 2 ⊕ Fin R
/-- 将原来两个变量嵌入扩大的主变量组。 原名 w439130.v447140.w173391。-/
def originalIndex (R : ℕ) (i : Fin 2) : ValueVariables R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
/-- 用多项式等式记录原式求值、第二坐标分解和各组幂分解。 原名 w439130.v447140.w549034。-/
def valueRelations (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : RelationIndex R → MvPolynomial (ValueVariables R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (originalIndex R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))
/-- 依阶段选取关系理想所需的坐标变量或常数生成元。 原名 w439130.v447140.w326793。-/
def groupGenerators (R : ℕ) : ℕ → GeneratorIndex R → MvPolynomial (ValueVariables R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1
/-- 按阶段和分组重数规定各生成元的幂次。 原名 w439130.v447140.w068731。-/
def generatorPowers (R μ K g t₀ : ℕ) : ℕ → GeneratorIndex R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0
/-- 从第二坐标挑出素数幂，要求底数整除点值且重数不超过首项中的重数。 原名 w439130.v447140.w274711。-/
def commonValuationPart (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l
/-- 从第二坐标的绝对值中除去选定的素数幂乘积。 原名 w439130.v447140.w348110。-/
def residualCoordinate (a₀ y m : ℤ) : ℕ := y.natAbs / commonValuationPart a₀ y m
/-- 保留点值分解中与剩余坐标互素的素数幂。 原名 w439130.v447140.w375659。-/
def separatedValuePart (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ residualCoordinate a₀ y m), l ^ m.natAbs.factorization l
/-- 小重数取单位步长，大重数按分组尺度取商。 原名 w439130.v447140.w870789。-/
def valuationStep (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
/-- 将原重数除以步长得到组号。 原名 w439130.v447140.w166787。-/
def valuationBucket (r v : ℕ) : ℕ := v / valuationStep r v
/-- 收集同一组的素数，每个素数按自身步长取幂后相乘。 原名 w439130.v447140.w351046。-/
def bucketBase (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (separatedValuePart a₀ y m).primeFactors.filter (fun l => valuationBucket r (m.natAbs.factorization l) = e),
    l ^ valuationStep r (m.natAbs.factorization l)
/-- 用两坐标、原式点值以及各组的底数和商构造整数元组。 原名 w439130.v447140.w551180。-/
def encodedPoint (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ValueVariables (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, evalPair F x y, residualCoordinate (evalPair F 1 0) y (evalPair F x y), commonValuationPart (evalPair F 1 0) y (evalPair F x y)]
    fun q => if q.2 = 0 then (bucketBase r q.1 (evalPair F 1 0) y (evalPair F x y) : ℤ)
      else evalPair F x y / (bucketBase r q.1 (evalPair F 1 0) y (evalPair F x y) : ℤ) ^ (q.1 : ℕ)
/-- 要求消失空间内有多项式在编码点处取非零值。 原名 w439130.v447140.w921077。-/
def NullWitness (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : ValueVariables R → ℤ)
    (τ : ValueVariables R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (ResGeo.PFC p) n k
      (fun j => aeval (aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p)) (valueRelations F R j)) τ (firstAndRest γ₀ γ₁)
      (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (groupGenerators R j f)) ^
        generatorPowers R (n - 1) K (3 * h) t₀ j f) 2,
    ev (ResGeo.PFC p) (fun _ : ValueVariables R => n) (wittVec2 p (ResGeo.PFC p) z) P ≠ 0
/-- 排除高度受控的坏素数后，对允许的权和参数要求局部非零见证。 原名 w439130.v447140.w099654。-/
def LocalHeightCriterion (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → evalPair F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ intHt D ≤ k * (1 + Real.log (formMass F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → evalPair F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * evalPair F x y * D →
  ∀ (lam s M : ℝ) (τ : ValueVariables (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    NullWitness p n k (r ^ 2 + 1) K h t₀ F (encodedPoint r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))
/-- 配置分组尺度及两个实参数，使损失满足目标不等式。 原名 w439130.v447140.w526686。-/
def HeightParameterBounds (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)
/-- 把允许的逼近指数转化为满足高度判据的一组整数参数。 原名 w439130.v447140.w828922。-/
def AdmissibleBudget (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, HeightParameterBounds n d (integerBudget n d t) (groupingScale n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      LocalHeightCriterion n d (integerBudget n d t) (groupingScale n d t) K h e t₀
/-- 对尾和或平方根允许条件要求相应参数的存在。 原名 w439130.v447140.w351741。-/
def TailBudget : Prop := AdmissibleBudget TailOrQuadratic
/-- 用正互素坐标的较小者给出点值截断素因子高度的下界。 原名 w439130.v447140.w596537。-/
def PositivePointEstimate (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → evalPair F x y ≠ 0 →
    C * (1 + Real.log (formMass F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < truncatedLogVal (n - 1) (evalPair F x y)
/-- 由局部消失判据导出正互素点处的高度下界。 原名 w439130.v447140.w297435。-/
def LocalToPositive : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → HeightParameterBounds n d k r K h e t₀ (κ + β) β →
    LocalHeightCriterion n d k r K h e t₀ →
    IntegerPrimeVanishingCriterion (ValueVariables (r ^ 2 + 1)) (RelationIndex (r ^ 2 + 1)) (GeneratorIndex (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → evalPair F 1 0 ≠ 0 → PositivePointEstimate n d κ β (quadraticBudget J₀ Q k) F
/-- 用变量变换放宽首项及坐标限制并调整高度常数。 原名 w439130.v447140.w584951。-/
def RemoveAxisRestriction : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → evalPair F 1 0 ≠ 0 → PositivePointEstimate n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeBinary d F → TruncatedFormBound n d κ β (degreeBudget C d) F
/-- 由完整截断高度估计推出排除指定素数集合后的不等式。 原名 w439130.v447140.w966372。-/
def TransferAdmissible : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), TruncatedFor adm C → OutsideFor adm C
/-- 由集合外的估计控制所有素因子均在给定集合内时的坐标高度。 原名 w439130.v447140.w791917。-/
def TransferToPolynomial : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), OutsideFor adm C → SupportedFor adm C
/-- 利用平方根型允许条件推出具有给定常数的多处逼近界。 原名 w439130.v447140.w732108。-/
def SqrtToRidout : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, OutsideFor PowerOrQuadratic C → RidoutWith (ridoutBound C)
/-- 将平方根型估计专用于二层三次情形。 原名 w439130.v447140.w488267。-/
def SqrtToCubic : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, TruncatedFor PowerOrQuadratic C → RadicalForPrecision (cubicBound C)
/-- 将平方根型允许条件纳入含尾和的允许条件。 原名 w439130.v447140.w780902。-/
def SqrtToTail : Prop := ∀ (n d : ℕ) (κ : ℝ), PowerOrQuadratic n d κ → TailOrQuadratic n d κ
end Arithmetic.Roth
end
end

/- P.M94467 → P.AbcPolynomialMethod.BinaryFormValueBounds.LtOfLtOfLe
   直接导入 P.M05058、P.M30919。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
namespace Liouville
/-- 两整数乘积的对数高度不超过两项高度之和。 原名 w439130.v447140.Liouville.w469918。-/
theorem productLogHeight (u v : ℤ) : intHt (u * v) ≤ intHt u + intHt v := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)
/-- 非零整数的对数高度等于绝对值的对数。 原名 w439130.v447140.Liouville.w269138。-/
theorem logHeightOfNonzero {c : ℤ} (h : c ≠ 0) : intHt c = Real.log |(c : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h
/-- 绝对值至多为一的整数具有零对数高度。 原名 w439130.v447140.Liouville.w805544。-/
theorem smallLogHeight {c : ℤ} (h : |c| ≤ 1) : intHt c = 0 := by
  unfold intHt
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]
/-- 由绝对值上界得到整数对数高度上界。 原名 w439130.v447140.Liouville.w406082。-/
theorem logHeightUpper {c : ℤ} {R : ℝ} (h1 : 1 ≤ R) (h : |(c : ℝ)| ≤ R) : intHt c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)
/-- 二元式的系数绝对值之和非负。 原名 w439130.v447140.Liouville.w450468。-/
theorem massNonnegative (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ formMass Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
/-- 每个系数的绝对值不超过全部系数绝对值之和。 原名 w439130.v447140.Liouville.w180868。-/
theorem singleCoeffBound (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ formMass Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact massNonnegative Φ
end Liouville
end Arithmetic.Roth
end
end

/- P.M71457 → P.AbcPolynomialMethod.BinaryFormValueBounds.MvPolynomialLeMax
   直接导入 P.M56132。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 两个整系数线性式给出二元变量的变换。 原名 w439130.v447140.w569179。-/
private def integralLinearPair (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]
/-- 将两个整数线性式的系数映入有理数域。 原名 w439130.v447140.w201382。-/
private def rationalLinearPair (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]
/-- 用伴随矩阵和行列式构造反向的线性代入。 原名 w439130.v447140.w379542。-/
private def inverseLinearPair (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]
/-- 二元变量变换等于在整系数线性式组上代入。 原名 w439130.v447140.w195305。-/
private theorem changeAsEval (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    binaryChange a b c e F = aeval (integralLinearPair a b c e) F := rfl
/-- 在整数点求代入式的值，等于先计算各替换式再代入原式。 原名 w439130.v447140.w741659。-/
private theorem evaluateSubstitution (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
/-- 将二元式的线性代入改写为对整数点坐标的线性变换。 原名 w439130.v447140.w316350。-/
theorem changePoint (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    evalPair (binaryChange a b c e F) x y = evalPair F (a * x + b * y) (c * x + e * y) := by
  unfold evalPair
  have hvAux : (fun l => eval ![x, y] (integralLinearPair a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [integralLinearPair]
  rw [changeAsEval, evaluateSubstitution, hvAux]
/-- 用互逆环同态证明像保持无重因子性。 原名 w439130.v447140.w979820。-/
private theorem squarefreeByInverse {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2
/-- 将整系数的线性变换映到有理数域，与有理系数代入相容。 原名 w439130.v447140.w611548。-/
private theorem changeRational (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (binaryChange a b c e F) = aeval (rationalLinearPair a b c e) (map (Int.castRingHom ℚ) F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (integralLinearPair a b c e i) = rationalLinearPair a b c e i := by
    intro i
    fin_cases i <;> simp [integralLinearPair, rationalLinearPair]
  rw [changeAsEval]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]
/-- 可逆整系数变量变换保持齐次次数和有理数域上的无重因子性。 原名 w439130.v447140.w419824。-/
theorem changePreservesData {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (hdetImpl : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : SquarefreeBinary d F) : SquarefreeBinary d (binaryChange a b c e F) := by
  refine ⟨?_, ?_⟩
  · have hvAux : ∀ i, (integralLinearPair a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (integralLinearPair a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) hvAux
    rw [one_mul] at h
    rw [changeAsEval, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases hdetImpl with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (rationalLinearPair a b c e) (aeval (inverseLinearPair a b c e) p) = p := by
      have h : (aeval (rationalLinearPair a b c e)).comp (aeval (inverseLinearPair a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (rationalLinearPair a b c e) (aeval (inverseLinearPair a b c e) (X 0 : MvPolynomial (Fin 2) ℚ)) = X 0 := by
          simp only [rationalLinearPair, inverseLinearPair, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (rationalLinearPair a b c e) (aeval (inverseLinearPair a b c e) (X 1 : MvPolynomial (Fin 2) ℚ)) = X 1 := by
          simp only [rationalLinearPair, inverseLinearPair, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (inverseLinearPair a b c e) (aeval (rationalLinearPair a b c e) p) = p := by
      have h : (aeval (inverseLinearPair a b c e)).comp (aeval (rationalLinearPair a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (inverseLinearPair a b c e) (aeval (rationalLinearPair a b c e) (X 0 : MvPolynomial (Fin 2) ℚ)) = X 0 := by
          simp only [rationalLinearPair, inverseLinearPair, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (inverseLinearPair a b c e) (aeval (rationalLinearPair a b c e) (X 1 : MvPolynomial (Fin 2) ℚ)) = X 1 := by
          simp only [rationalLinearPair, inverseLinearPair, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [changeRational]
    exact squarefreeByInverse (aeval (rationalLinearPair a b c e)) (aeval (inverseLinearPair a b c e))
      e1 e2 hF.2
/-- 二元式的系数总量为非负实数。 原名 w439130.v447140.w199718。-/
private theorem massNonneg (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ formMass p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
/-- 把系数绝对值和扩展到任一包含支撑的有限集合。 原名 w439130.v447140.w095030。-/
private theorem massOnSuperset {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : formMass p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold formMass
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]
/-- 用逐系数三角不等式估计两式之和的系数总量。 原名 w439130.v447140.w472870。-/
private theorem massAdd (p q : MvPolynomial (Fin 2) ℤ) : formMass (p + q) ≤ formMass p + formMass q := by
  rw [massOnSuperset (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    massOnSuperset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    massOnSuperset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _
/-- 将系数总量的次可加性推广到有限和。 原名 w439130.v447140.w154911。-/
private theorem massSum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    formMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, formMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formMass]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (massAdd _ _).trans (add_le_add le_rfl ih)
/-- 单项式的系数总量不超过其标量系数的绝对值。 原名 w439130.v447140.w673925。-/
private theorem massMonomial (s : Fin 2 →₀ ℕ) (c : ℤ) : formMass (monomial s c) ≤ |(c : ℝ)| := by
  rw [massOnSuperset MvPolynomial.support_monomial_subset]
  simp
/-- 乘积的系数总量不超过因子的系数总量之积。 原名 w439130.v447140.w578213。-/
private theorem massMul (p q : MvPolynomial (Fin 2) ℤ) : formMass (p * q) ≤ formMass p * formMass q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc formMass (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, formMass (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (massSum _ _).trans (Finset.sum_le_sum fun i _ => massSum _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (massMonomial _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = formMass p * formMass q := by simp only [formMass, Finset.sum_mul_sum]
/-- 单位多项式的系数总量至多为一。 原名 w439130.v447140.w232079。-/
private theorem massOne : formMass (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (massMonomial _ _).trans (by simp)
/-- 由乘积估计控制多项式幂的系数总量。 原名 w439130.v447140.w862348。-/
private theorem massPower (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : formMass (p ^ k) ≤ formMass p ^ k := by
  induction k with
  | zero => simpa using massOne
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (massMul _ _).trans (mul_le_mul_of_nonneg_right ih (massNonneg _))
/-- 有限乘积的系数总量以各项系数总量之积为上界。 原名 w439130.v447140.w598757。-/
private theorem massProduct {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    formMass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, formMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using massOne
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (massMul _ _).trans (mul_le_mul_of_nonneg_left ih (massNonneg _))
/-- 乘入整数常数时，系数总量至多按其绝对值放大。 原名 w439130.v447140.w418231。-/
private theorem massScalar (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : formMass (C c * p) ≤ |(c : ℝ)| * formMass p :=
  (massMul _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact massMonomial _ _) (massNonneg _))
/-- 用两个整数系数的绝对值之和估计线性式的系数总量。 原名 w439130.v447140.w102030。-/
private theorem massLinear (a b : ℤ) :
    formMass (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (massAdd _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact massMonomial _ _
/-- 线性变量变换对系数总量的放大倍数由最大行和的次数次幂控制。 原名 w439130.v447140.w292945。-/
theorem massChange {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    formMass (binaryChange a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * formMass F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have hvAux : ∀ i, formMass (integralLinearPair a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (massLinear a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (massLinear c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : binaryChange a b c e F =
      ∑ m ∈ F.support, aeval (integralLinearPair a b c e) (monomial m (F.coeff m)) := by
    rw [changeAsEval]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (massSum _ _).trans ?_
  rw [formMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hdegImpl : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have hprodImpl : formMass (m.prod fun i k => integralLinearPair a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (massProduct _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => massNonneg _)
      (fun i _ => (massPower _ _).trans (pow_le_pow_left₀ (massNonneg _) (hvAux i) _))).trans (le_of_eq ?_)
    rw [Finset.prod_pow_eq_pow_sum, hdegImpl]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (massScalar _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left hprodImpl (abs_nonneg _)
end Arithmetic.Roth
end
end

/- P.M96789 → P.AbcPolynomialMethod.BinaryFormValueBounds.AdmCondition
   直接导入 P.M77217。-/
section
namespace Arithmetic.Roth
/-- 指定集合中的截断贡献不超过截断阶乘该集合的素数对数和。 原名 w439130.v447140.w767777。-/
theorem truncatedHeightSplit (r : ℕ) (S : Finset ℕ) (m : ℤ) :
    truncatedLogVal r m ≤ logAway S m + (r : ℝ) * logSum S := by
  unfold truncatedLogVal logAway logSum
  rw [← Finset.sum_filter_add_sum_filter_not m.natAbs.primeFactors (· ∈ S), Finset.sdiff_eq_filter,
    Finset.mul_sum, add_comm (∑ l ∈ m.natAbs.primeFactors.filter (· ∉ S), _)]
  gcongr ?_ + ?_
  · calc ∑ l ∈ m.natAbs.primeFactors.filter (· ∈ S),
          ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l
        ≤ ∑ l ∈ m.natAbs.primeFactors.filter (· ∈ S), (r : ℝ) * Real.log l :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) (Real.log_natCast_nonneg l)
      _ ≤ ∑ l ∈ S, (r : ℝ) * Real.log l :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
            fun l _ _ => mul_nonneg (Nat.cast_nonneg r) (Real.log_natCast_nonneg l)
  · exact Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) (Real.log_natCast_nonneg l)
/-- 把完整截断高度的估计转化为排除给定素数集合后的估计。 原名 w439130.v447140.w755930。-/
theorem allowExcludedPrimes : TransferAdmissible := by
  intro adm C hC n d t hn hd κ hκ F hF S _ x y hxy hm hH
  exact (hC n d t hn hd κ hκ F hF x y hxy hm hH).trans_le (truncatedHeightSplit _ _ _)
end Arithmetic.Roth
end

/- P.M35341 → P.AbcPolynomialMethod.BinaryFormValueBounds.UnfoldMaxIdentity
   直接导入 P.M71457、P.M34166。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 选取绝对值为一的符号，由整数的绝对值恢复原整数。 原名 w439130.v447140.w929465。-/
private theorem integerSign (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
/-- 通过整系数变量变换把互素点归一化，并保持原式的点值。 原名 w439130.v447140.w819138。-/
theorem normalizePoint {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeBinary d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), SquarefreeBinary d G ∧ formMass G ≤ formMass F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ evalPair G u v = evalPair F x y := by
  obtain ⟨s, hs, hsx⟩ := integerSign x
  obtain ⟨r, hr, hryImpl⟩ := integerSign y
  have hdetImpl : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨binaryChange s 0 0 r F, |x|, |y|, changePreservesData ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * hryImpl⟩, ?_⟩
    · rcases hdetImpl with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using massChange s 0 0 r hF.1
    · rw [changePoint]
      simp only [zero_mul, add_zero, zero_add, hsx, hryImpl]
  · refine ⟨binaryChange 0 s r 0 F, |y|, |x|, changePreservesData ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * hryImpl⟩, ?_⟩
    · rcases hdetImpl with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using massChange 0 s r 0 hF.1
    · rw [changePoint]
      simp only [zero_mul, add_zero, zero_add, hsx, hryImpl]
/-- 吸收变量变换对系数总量的放大，调整对数高度常数。 原名 w439130.v447140.w278640。-/
theorem transformedHeight {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) + 2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤ H := by
  have differentiableOnEqExp : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg hd0Impl
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have hClosedBallMembership : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have hC0Impl : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX hC0Impl
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH
end Arithmetic.Roth
end
end

/- P.M93580 → P.AbcPolynomialMethod.BinaryFormValueBounds.MaxIdentityHF
   直接导入 P.M77217、P.M35341。-/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 无重因子条件排除零式，因此整数系数绝对值之和至少为一。 原名 w439130.v447140.w443295。-/
theorem squarefreeMassLower {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeBinary d F) : 1 ≤ formMass F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)
/-- 通过可逆变量变换，把正点处的估计转化为一般互素坐标的高度界。 原名 w439130.v447140.w288308。-/
theorem normalizeHeightEstimate : RemoveAxisRestriction := by
  intro n d C κ β _ hPos F hF x y hxy hNeInProof hFieldTermLeMul
  obtain ⟨G, u, v, hG, monicInProof_37, hu, huv, hvAux, hcop, logHeightLeFinrank⟩ := normalizePoint hF hxy
  obtain ⟨j, hj1, hjd, hj⟩ := negativeWitness hG
  have hF' : SquarefreeBinary d (binaryChange (-(j : ℤ)) 1 1 0 G) := changePreservesData (Or.inr (by ring)) hG
  have h10Impl : evalPair (binaryChange (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [changePoint]
    simpa using hj
  have hxv : |x| ≤ v := hvAux ▸ le_max_left _ _
  have hyv : |y| ≤ v := hvAux ▸ le_max_right _ _
  have hv0Impl : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have hCardEqMulLeMul_2 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hFinrankIdentity_13 : (j : ℤ) ≤ d + 1 := by exact_mod_cast hjd
  have hd0Impl : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have hIsCoprimeEqPowLeft : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have hvalImpl : evalPair (binaryChange (-(j : ℤ)) 1 1 0 G) v (u + j * v) = evalPair F x y := by
    rw [changePoint, ← logHeightLeFinrank]
    congr 1 <;> ring
  have hLF : 1 ≤ formMass F := squarefreeMassLower hF
  have hLocIdentity_5 : 0 < formMass (binaryChange (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (squarefreeMassLower hF')
  have hSumNonnegIdentity_19 : 0 ≤ formMass G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have logDiscr_23 : formMass (binaryChange (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * formMass F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have hMaxEqDivNonneg : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast hMaxEqDivNonneg
    calc formMass (binaryChange (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * formMass G := massChange _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * formMass F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) monicInProof_37 hSumNonnegIdentity_19 (by positivity)
  have hMaxIdentity_13 : pairHeight x y = (v : ℝ) := by
    simp only [pairHeight, hvAux, Int.cast_max, Int.cast_abs]
  have hsh : ((degreeBudget C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold degreeBudget
    push_cast
    ring
  rw [hsh, hMaxIdentity_13] at hFieldTermLeMul
  rw [hMaxIdentity_13]
  have hLogLeR : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have hminImpl : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left hLogLeR
  have hC : (C : ℝ) * (1 + Real.log (formMass (binaryChange (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [hminImpl]
    exact transformedHeight hLF hLocIdentity_5 logDiscr_23 hFieldTermLeMul
  have key := hPos (binaryChange (-(j : ℤ)) 1 1 0 G) hF' h10Impl v (u + j * v) hv0Impl (by linarith) hIsCoprimeEqPowLeft
    (by nlinarith) hw' (by rw [hvalImpl]; exact hNeInProof) hC
  rw [hminImpl, hvalImpl] at key
  exact key
end Arithmetic.Roth
end
end
