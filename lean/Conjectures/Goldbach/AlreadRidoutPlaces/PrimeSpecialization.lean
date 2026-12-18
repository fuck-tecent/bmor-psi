import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.WittSupportDecomposition
import Conjectures.Goldbach.AlreadRidoutPlaces.FormEvaluation

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 转到素特征，以单项式隶属条件表述特化后的要求。 -/

/- P.M67784 → P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep
   直接导入 P.M96923。-/
section
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
/-- 每个坐标变量按列权与层权之积齐次。 原名 w357961.w560388.w846893.w360855.w143506。-/
theorem variableHomogeneous (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) :=
  depIffSupp2.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, idlEqP, Finsupp.weight_apply]
variable [DecidableEq ι]
section point
variable {d m : ℕ}
end point
end APF.PPM.WCP.SuppWt
end
end

/- P.M35376 → P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition
   直接导入 P.M35199。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 各列按深度同余并扩大选列集合时，原空间包含于新空间。 原名 w439130.w949381.w335713。-/
def CongruenceTransfer : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y) (valLtOne2 T) θ ≤
    smDep4 dep (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) y') (valLtOne2 T') θ
end Arithmetic.ConstTuple
end
end

/- P.M38318 → P.AbcPolynomialMethod.NullSpaceVanishing.DepCharP
   直接导入 P.M35199。-/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6)
/-- 把多项式组在检验点上的高阶条件推广到所有整数点。 原名 w439130.w949381.w171972。-/
def TupleExtension : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : psIdl K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ smDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) →
        Q ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) (valLtOne2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ smDep4 dep K (wittVec2 p K fun l => eval z (Ξ l)) (valLtOne2 T) θ'
/-- 要求元组规模界随参数单调，且满足显式幂上界。 原名 w439130.w949381.w106873。-/
def TupleSizeBounds : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → arTuple4 l M ≤ arTuple4 l' M') ∧
  ∀ l M, arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
end Arithmetic.ConstTuple
end
end

/- P.M53251 → P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition
   直接导入 P.M72417。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 提升后二元式的首坐标是约化二元式的底层嵌入。 原名 w439130.v447140.w851393.w474073。-/
def BaseCoordinateLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ), (liftBinaryForm p Φ).coeff 0 = lo p (reduceForm p Φ)
/-- 第二坐标由两项偏导的素数次幂和约化误差给出。 原名 w439130.v447140.w851393.w138148。-/
def NextCoordinateLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (Φ : MvPolynomial (Fin 2) ℤ),
  (liftBinaryForm p Φ).coeff 1 = lo p (pderiv 0 (reduceForm p Φ)) ^ p * X (coordIndex 0 1) + lo p (pderiv 1 (reduceForm p Φ)) ^ p * X (coordIndex 1 1) +
    lo p (reduceError p Φ)
/-- 把两个辅助一次式的提升写成由原式两个坐标构成的组合。 原名 w439130.v447140.w851393.w118111。-/
def LiftLinearLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ δ →
  liftAux p a b (firstLinear p b Ψ) = C (b : PrimeClosure p) * X (coordIndex 1 0) ^ p * (liftBinaryForm p Ψ).coeff 1 -
          C (δ : PrimeClosure p) * (liftBinaryForm p Ψ).coeff 0 ^ p * X (coordIndex 1 1) ∧
  liftAux p a b (secondLinear p a Ψ) = C (a : PrimeClosure p) * X (coordIndex 0 0) ^ p * (liftBinaryForm p Ψ).coeff 1 -
          C (δ : PrimeClosure p) * (liftBinaryForm p Ψ).coeff 0 ^ p * X (coordIndex 0 1)
/-- 辅助常多项式在整数点的取值等于其系数的普通求值。 原名 w439130.v447140.w851393.w362078。-/
def EvalConstantLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ) (f : BinaryRing p),
  evalAux p a b x (Polynomial.C f) = eval (fun i => (x i : PrimeClosure p)) f
/-- 把逐系数的齐次条件转为提升后的归一化权上界。 原名 w439130.v447140.w851393.w878540。-/
def LiftWeightBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : AuxPoly p), WeightedCoeffs p a b E Q →
  liftAux p a b Q ∈ smDep p twoDepths (PrimeClosure p) (binaryWeights a b) ((E : ℝ) / p)
/-- 把生成元展开中的各乘子替换为具有相应权上界的乘子。 原名 w439130.v447140.w851393.w517786。-/
def BoundedExpansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (ω : Fin 2 → ℝ) (n : ℕ) (F : psIdl (PrimeClosure p) twoDepths) (G A : ℕ → psIdl (PrimeClosure p) twoDepths)
  (w : ℝ) (g : ℕ → ℝ), F ∈ smDep2 p twoDepths (PrimeClosure p) ω w → (∀ j, G j ∈ smDep2 p twoDepths (PrimeClosure p) ω (g j)) →
  F = ∑ j ∈ Finset.range (n + 1), G j * A j →
  ∃ A' : ℕ → psIdl (PrimeClosure p) twoDepths, (∀ j, A' j ∈ smDep p twoDepths (PrimeClosure p) ω (w - g j)) ∧ F = ∑ j ∈ Finset.range (n + 1), G j * A' j
/-- 计算一次式的扭曲导数，并要求方向组合的导数被指定幂整除。 原名 w439130.v447140.w851393.w618295。-/
def LinearDerivativeLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ),
  twistedDeriv p b (firstLinear p b Ψ) = -Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p * reduceForm p Ψ ^ (p - 1) * pderiv 0 (reduceForm p Ψ)) ∧
  (IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ δ → ∀ l m : ZMod p,
    ∃ g : BinaryRing p, twistedDeriv p b (directionalLinear p a b l m Ψ) = Polynomial.C (reduceForm p Ψ ^ (p - 1) * g))
/-- 扭曲算子迭代素数次等于固定系数乘以普通一元导数。 原名 w439130.v447140.w851393.w567037。-/
def DerivationCycle : Prop := ∀ (p : ℕ) [Fact p.Prime] (b : ℕ) (f : AuxPoly p),
  (twistedDeriv p b)^[p] f = Polynomial.C (C (b : PrimeClosure p) * X 1 ^ p) * Polynomial.derivative f
/-- 扭曲算子不增次数，保持加法且满足乘积法则。 原名 w439130.v447140.w851393.w732475。-/
def DerivationRules : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E : ℕ) (f g : AuxPoly p),
  (WeightedCoeffs p a b E f → WeightedCoeffs p a b (E - a) (twistedDeriv p b f)) ∧ (twistedDeriv p b f).natDegree ≤ f.natDegree ∧
  twistedDeriv p b (f * g) = twistedDeriv p b f * g + f * twistedDeriv p b g ∧ twistedDeriv p b (f + g) = twistedDeriv p b f + twistedDeriv p b g
/-- 对满足适配条件的一次式，任意辅助多项式的阶至少为零。 原名 w439130.v447140.w851393.w783950。-/
def OrderZero : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (h : BinaryRing p) (om Q : AuxPoly p), AdaptedLinear p a b h om → OrderAtLeast p a b h om 0 Q
/-- 施加一次扭曲导数，阶的下界至多损失一。 原名 w439130.v447140.w851393.w952228。-/
def OrderDerivative : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r : ℕ) (h : BinaryRing p) (om Q : AuxPoly p),
  AdaptedLinear p a b h om → OrderAtLeast p a b h om r Q → OrderAtLeast p a b h om (r - 1) (twistedDeriv p b Q)
/-- 乘入指定因子的 k 次幂后，阶的下界可提高 k。 原名 w439130.v447140.w851393.w298411。-/
def OrderFactor : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r k : ℕ) (h g : BinaryRing p) (om Q : AuxPoly p),
  OrderAtLeast p a b h om r Q → OrderAtLeast p a b h om (r + k) (Polynomial.C (h ^ k * g) * Q)
/-- 给定互素条件下，换用另一个允许方向保留阶的下界。 原名 w439130.v447140.w851393.w716917。-/
def OrderChangeDirection : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ r : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m l' m' : ZMod p) (Q : AuxPoly p),
  WeightedFormHyp a b δ Φ → GoodReduction p a b Φ → δ + 2 < p →
  IsRelPrime (directional p l m Φ) (reduceForm p Φ) → (a = b ∨ l * m = 0) → IsRelPrime (directional p l' m' Φ) (reduceForm p Φ) → (a = b ∨ l' * m' = 0) →
  OrderAtLeast p a b (reduceForm p Φ) (directionalLinear p a b l m Φ) r Q → OrderAtLeast p a b (reduceForm p Φ) (directionalLinear p a b l' m' Φ) r Q
/-- 由方向偏导与原式互素等条件得到适配的一次式。 原名 w439130.v447140.w851393.w833813。-/
def DirectionAdapted : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (l m : ZMod p),
  IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ → IsRelPrime (directional p l m Φ) (reduceForm p Φ) → (a = b ∨ l * m = 0) →
  AdaptedLinear p a b (reduceForm p Φ) (directionalLinear p a b l m Φ)
/-- 坐标乘积模素数非零时，点二项式的第一辅助式满足适配要求。 原名 w439130.v447140.w851393.w406868。-/
def PointAdapted : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : Fin 2 → ℤ), 0 < a → 0 < b → Nat.Coprime a b → a * b < p →
  ¬ (p : ℤ) ∣ x 0 * x 1 → AdaptedLinear p a b (reduceForm p (pointBinomial a b x)) (firstLinear p b (pointBinomial a b x))
/-- 由整数点处的非零条件保证点二项式与约化原式互素。 原名 w439130.v447140.w851393.w137002。-/
def PointCoprime : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  WeightedFormHyp a b δ Φ → GoodReduction p a b Φ → δ < p → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ → IsRelPrime (reduceForm p (pointBinomial a b x)) (reduceForm p Φ)
/-- 阶恰为 i 时，迭代求导 i 次后的点值非零。 原名 w439130.v447140.w851393.w831683。-/
def ExactOrderNonzero : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E i : ℕ) (x : Fin 2 → ℤ) (Q : AuxPoly p),
  0 < a → 0 < b → Nat.Coprime a b → a * b < p → ¬ (p : ℤ) ∣ x 0 * x 1 → WeightedCoeffs p a b E Q → i + 1 < p →
  OrderAtLeast p a b (reduceForm p (pointBinomial a b x)) (firstLinear p b (pointBinomial a b x)) i Q →
  ¬ OrderAtLeast p a b (reduceForm p (pointBinomial a b x)) (firstLinear p b (pointBinomial a b x)) (i + 1) Q →
  evalAux p a b x ((twistedDeriv p b)^[i] Q) ≠ 0
/-- 辅助式次数恰为 T 且低于特征时，给出导数矩阵行列式的非零条件。 原名 w439130.v447140.w851393.w516981。-/
def JetNonzero : Prop := ∀ (p : ℕ) [Fact p.Prime] (b T : ℕ) (Q : AuxPoly p), 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p →
  (jetMatrix p b T Q).det ≠ 0
/-- 利用阶的下界和逐行求导的损失估计行列式所含的因子幂。 原名 w439130.v447140.w851393.w157103。-/
def JetDivisible : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b T r m : ℕ) (h : BinaryRing p) (om Q : AuxPoly p),
  AdaptedLinear p a b h om → Q.natDegree ≤ T → OrderAtLeast p a b h om r Q →
  m + T * (T + 1) / 2 ≤ ∑ j ∈ Finset.range (T + 1), (r - p * j) → h ^ m ∣ (jetMatrix p b T Q).det
/-- 由各列的权预算控制导数矩阵行列式的齐次权。 原名 w439130.v447140.w851393.w293752。-/
def JetWeight : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T : ℕ) (Q : AuxPoly p), WeightedCoeffs p a b E Q →
  ∃ w : ℕ, (jetMatrix p b T Q).det.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w ∧
    w ≤ ∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j)
/-- 两两互素的齐次因子按重数加权的次数和不超过被除式的次数。 原名 w439130.v447140.w851393.w794096。-/
def CoprimeWeightSum : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b w r : ℕ) (f : BinaryRing p) (h : Fin r → BinaryRing p) (δ m : Fin r → ℕ),
  0 < a → 0 < b → f ≠ 0 → f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w →
  (∀ s, (h s).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ s) ∧ h s ^ m s ∣ f) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) → ∑ s, δ s * m s ≤ w
/-- 汇总各互素因子的阶下界，得到次数与总权控制的二次不等式。 原名 w439130.v447140.w851393.w533093。-/
def OrderSumBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T r : ℕ) (h : Fin r → BinaryRing p) (om : Fin r → AuxPoly p) (δ i : Fin r → ℕ)
  (Q : AuxPoly p), 0 < a → 0 < b → b < p → Q ≠ 0 → Q.natDegree = T → T < p → WeightedCoeffs p a b E Q →
  (∀ s, (h s).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (δ s) ∧ AdaptedLinear p a b (h s) (om s) ∧ OrderAtLeast p a b (h s) (om s) (i s) Q) →
  Pairwise (fun s t => IsRelPrime (h s) (h t)) →
  ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
    (T + 1) * (2 * E - p * (a + b) * T)
/-- 用两权互素性给出指定权单项式个数的下界。 原名 w439130.v447140.w851393.w618893。-/
def WeightCountLower : Prop := ∀ a b w : ℕ, 0 < a → 0 < b → Nat.Coprime a b → w + 1 ≤ a * b * (weightCount a b w + 1)
/-- 寻找非零的受限次数辅助式，使其满足系数齐次性和指定阶下界。 原名 w439130.v447140.w851393.w876595。-/
def AuxiliaryExistence : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ E T n : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ),
  0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ → δ < p → IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ → reduceForm p Φ ≠ 0 →
  IsRelPrime (directional p l m Φ) (reduceForm p Φ) → (a = b ∨ l * m = 0) →
  ∑ j ∈ Finset.range (T + 1), p * (n - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then weightCount a b (E - p * (a + b) * j) else 0) →
  ∃ Q : AuxPoly p, Q ≠ 0 ∧ WeightedCoeffs p a b E Q ∧ Q.natDegree ≤ T ∧ OrderAtLeast p a b (reduceForm p Φ) (directionalLinear p a b l m Φ) (p * n) Q
/-- 从阶数不等式推出特征限制及总权的平方根估计。 原名 w439130.v447140.w851393.v448086。-/
def ParameterEstimate : Prop := ∀ a b δ ν p : ℕ, 0 < a → a ≤ b → Nat.Coprime a b → a + b < δ → a * b ∣ δ → 1 ≤ ν →
  (δ + ν + 2) ^ 5 < p → ∃ T E : ℕ, 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧
  ∑ j ∈ Finset.range (T + 1), p * (ν - j) * (δ / (a * b)) < ∑ j ∈ Finset.range (T + 1), (if p * (a + b) * j ≤ E then weightCount a b (E - p * (a + b) * j) else 0) ∧
  ∀ T' i : ℕ, T' ≤ T →
    (δ : ℤ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((p * ν - p * j : ℕ) : ℤ) - T' * (T' + 1)) +
      (a * b : ℕ) * (2 * ∑ j ∈ Finset.range (T' + 1), ((i - p * j : ℕ) : ℤ) - T' * (T' + 1)) ≤
      (T' + 1) * (2 * E - p * (a + b) * T') →
    i + 1 < p ∧ ((E + i * (δ - a) : ℕ) : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)
/-- 在总权界及指定阶条件下选取在给定点不消失的辅助式。 原名 w439130.v447140.w851393.w329879。-/
def AuxiliaryNonzero : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν : ℕ) (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ),
  WeightedFormHyp a b δ Φ → GoodReduction p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p →
  IsRelPrime (directional p l m Φ) (reduceForm p Φ) → (a = b ∨ l * m = 0) → ¬ (p : ℤ) ∣ x 0 * x 1 * eval x Φ →
  ∃ (Q : AuxPoly p) (E T : ℕ), Q.natDegree ≤ T ∧ 2 * δ * T ≤ (δ + ν + 2) ^ 3 ∧ WeightedCoeffs p a b E Q ∧
    (E : ℝ) ≤ p * (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1) ∧
    OrderAtLeast p a b (reduceForm p Φ) (directionalLinear p a b l m Φ) (p * ν) Q ∧ evalAux p a b x Q ≠ 0
/-- 按一次式重新展开后，逐项规定新系数的加权次数。 原名 w439130.v447140.w851393.w213354。-/
def ShiftedCoeffWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b E T isUnitInProof : ℕ) (u v : BinaryRing p) (Q : AuxPoly p), Q.natDegree ≤ T →
  ∃ c : ℕ → BinaryRing p, Polynomial.C (u ^ T) * Q =
      ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j ∧
    (WeightedCoeffs p a b E Q → u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) isUnitInProof →
      v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (isUnitInProof + p * (a + b)) →
      ∀ j, (c j).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E + T * isUnitInProof - j * (isUnitInProof + p * (a + b))))
/-- 清除一次式斜率产生的分母，保留各系数所需的因子幂。 原名 w439130.v447140.w851393.w586370。-/
def ShiftedCoeffFactors : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b r T : ℕ) (h u v : BinaryRing p) (c : ℕ → BinaryRing p) (Q : AuxPoly p),
  IsRelPrime u h → OrderAtLeast p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v) r Q → Q.natDegree ≤ T →
  Polynomial.C (u ^ T) * Q =
    ∑ j ∈ Finset.range (T + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j →
  ∀ j ≤ T, h ^ (r - p * j) ∣ c j
/-- 展开线性组合的幂并合并同次项，使每项保留指定幂因子。 原名 w439130.v447140.w851393.w326355。-/
def CollectPowers : Prop := ∀ (R : Type) [CommRing R] (A B β γ : R) (ν T : ℕ) (e : ℕ → R), ∃ A' : ℕ → R,
  ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j =
    ∑ j ∈ Finset.range (ν + 1), A ^ (ν - j) * B ^ j * A' j
/-- 在次数界下把变量的指定幂表示为两个互素齐次式的线性组合。 原名 w439130.v447140.w851393.w946769。-/
def CoprimeElimination : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b wf matrixInProof_104 K : ℕ) (f g : BinaryRing p) (i : Fin 2), 0 < a → 0 < b → Nat.Coprime a b →
  f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) wf → g.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) matrixInProof_104 → IsRelPrime f g →
  wf + matrixInProof_104 < Arithmetic.Roth.wt a b i * K + a + b → ∃ A B : BinaryRing p, X i ^ K = A * f + B * g
/-- 选取两个允许方向，使方向偏导的权较小并满足互素条件。 原名 w439130.v447140.w851393.w372629。-/
def GoodDirections : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), WeightedFormHyp a b δ Φ → GoodReduction p a b Φ →
  δ + 2 < p → ∃ (l₁ m₁ l₂ m₂ : ZMod p) (w₁ w₂ : ℕ), w₁ < δ ∧ w₂ < δ ∧
    IsRelPrime (directional p l₁ m₁ Φ) (reduceForm p Φ) ∧ (a = b ∨ l₁ * m₁ = 0) ∧ (directional p l₁ m₁ Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w₁ ∧
    IsRelPrime (directional p l₂ m₂ Φ) (reduceForm p Φ) ∧ (a = b ∨ l₂ * m₂ = 0) ∧ (directional p l₂ m₂ Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w₂ ∧
    IsRelPrime (directional p l₁ m₁ Φ) (directional p l₂ m₂ Φ)
/-- 乘入坐标幂后，用提升式的头两个坐标展开辅助式。 原名 w439130.v447140.w851393.w290315。-/
def LiftedExpansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ ν E T : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (Q : AuxPoly p),
  WeightedFormHyp a b δ Φ → GoodReduction p a b Φ → 1 ≤ ν → (δ + ν + 2) ^ 5 < p → Q.natDegree ≤ T → 2 * δ * T ≤ (δ + ν + 2) ^ 3 →
  WeightedCoeffs p a b E Q →
  (∀ l m : ZMod p, IsRelPrime (directional p l m Φ) (reduceForm p Φ) → (a = b ∨ l * m = 0) →
    OrderAtLeast p a b (reduceForm p Φ) (directionalLinear p a b l m Φ) (p * ν) Q) →
  ∀ i : Fin 2, ∃ (K : ℕ) (A : ℕ → psIdl (PrimeClosure p) twoDepths), K ≤ (δ + ν + 2) ^ 3 ∧
    (∀ j, A j ∈ smDep p twoDepths (PrimeClosure p) (binaryWeights a b) ((E : ℝ) / p + binaryWeights a b i * K - δ * ν)) ∧
    grpOver p twoDepths (PrimeClosure p) (X i) ^ K * liftAux p a b Q = ∑ j ∈ Finset.range (ν + 1),
      (liftBinaryForm p Φ).coeff 0 ^ (p * (ν - j)) * (liftBinaryForm p Φ).coeff 1 ^ j * A j
/-- 构造高度受控的非零整数，使足够大且不整除它的素数满足良好约化。 原名 w439130.v447140.w851393.w409826。-/
def BadPrimeBound : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), WeightedFormHyp a b δ Φ →
  ∃ D : ℤ, D ≠ 0 ∧ intHt D ≤ 8 * δ * (Real.log (max 1 (formMass Φ)) + δ) ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ D → δ < p → GoodReduction p a b Φ
/-- 从给定二元式的条件推出两权之积整除其齐次次数。 原名 w439130.v447140.w851393.w366460。-/
def WeightProductDvd : Prop := ∀ (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ), WeightedFormHyp a b δ Φ → a * b ∣ δ
/-- 用有限维线性映射检测齐次式是否被给定因子幂整除。 原名 w439130.v447140.w851393.w797495。-/
def PowerTestMap : Prop := ∀ (p : ℕ) [Fact p.Prime] (a b δ m w : ℕ) (h : BinaryRing p), 0 < a → 0 < b → Nat.Coprime a b → a * b ∣ δ →
  h ≠ 0 → h.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ →
  ∃ L : BinaryRing p →ₗ[PrimeClosure p] (Fin (m * (δ / (a * b))) → PrimeClosure p),
    ∀ f : BinaryRing p, f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w → L f = 0 → h ^ m ∣ f
end Arithmetic.Roth.WittDerivationOperator
end
end
