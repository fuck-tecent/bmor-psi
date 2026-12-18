import Mathlib

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-! 在有理函数域的有限扩张中选取整基，控制乘法表的次数并构造迹配对的对偶基。 -/

/- P.M52362 · CurveFunctionFields.IsModel -/
section
noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField
section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]
/- 取超越元使扩张有限，并要求常数域在函数域中相对代数闭。 -/
def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
/- 对所有包含常数域的赋值环取局部微分空间的交。 -/
def regularDifferentials : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
/- 正则微分空间在常数域上的维数。 -/
def functionFieldGenus : ℕ := finrank k (regularDifferentials k K)
/- 选出每个剩余类都可由常数表示的赋值环。 -/
def pointsImpl : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
/- 记录二元方程的根、生成元和扩张次数。 -/
structure w887255 (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K
/- 同时约束外层次数和各系数的次数。 -/
def w027929 (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs
/- 对平方自由的二次覆盖给出亏格公式。 -/
def w500844 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → w887255 (X ^ 2 - C f) t y → IsCurveFunctionField k K ∧ functionFieldGenus k K = (f.natDegree - 1) / 2
/- 表示允许指定极点的函数空间在充分大次数下的维数。 -/
def w283900 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + functionFieldGenus k K = n * finrank k⟮t⟯ K + 1
end Corollaries.Curves
end
end

/- P.M38282 · CurveFunctionFields.Smooth -/
section
noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField Finset
/- 记录整基、次数、乘法表、迹对偶基和归一化导子。 -/
structure v354052 (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  w692732 : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  w412264 : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  w495396 : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  w075722 : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  w308399 : D t = 1
section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 判定乘上参数微分后所得的微分是否正则。 -/
def v024771 (k : Type) [Field k] [Algebra k K] (t s : K) : Prop := s • KaehlerDifferential.D k K t ∈ regularDifferentials k K
/- 用基向量和参数幂次标记候选正则微分。 -/
abbrev v354052.indices (𝓑 : v354052 k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)
/- 由参数幂与对偶基向量的乘积给出系数。 -/
def v354052.s (𝓑 : v354052 k K) (a : 𝓑.indices) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1
/- 要求全部候选系数给出正则微分。 -/
def v354052.v374654 (𝓑 : v354052 k K) : Prop := ∀ a, v024771 k 𝓑.t (𝓑.s a)
end Defs
/- 在参数与逆参数两张仿射图上分别给出整元展开。 -/
def w861408 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : v354052 k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)
/- 将有限处的微分正则性化为对整元的迹条件。 -/
def w187995 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})
/- 由对偶基的候选系数控制亏格并给出等号条件。 -/
def w389901 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K),
  LinearIndependent k 𝓑.s ∧ (∀ s, v024771 k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.s)) ∧
    functionFieldGenus k K ≤ Fintype.card 𝓑.indices ∧ (𝓑.v374654 → functionFieldGenus k K = Fintype.card 𝓑.indices) ∧
      Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t
/- 记录迹判据到微分基结论的推导。 -/
def w260052 : Prop := w187995 → w389901
/- 由整基和迹判据推出二次覆盖亏格与极点空间维数。 -/
def w022811 : Prop := w861408 → w187995 → w389901 → w500844 ∧ w283900
end Corollaries.Curves
end
end

/- P.M45999 · CurveFunctionFields.Genus -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Module
section Curves
variable (F K : Type) [Field F] [Field K] [Algebra F K]
/- 用有限生成、超越次数一和常数相对代数闭刻画曲线函数域。 -/
structure w106222 : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)
/- 赋值环包含常数域的像。 -/
def w358831 (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O
/- 微分能写成赋值环中有限个元素与微分的乘积之和。 -/
def RegularAt (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)
/- 要求微分在每个含常数域的赋值环处正则。 -/
def RegularEverywhere (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, w358831 F K O → RegularAt F K O s
/- 取处处正则微分所张成空间的维数。 -/
def functionFieldGenus : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | RegularEverywhere F K s})
/- 用剩余域中的常数代表刻画有理位置。 -/
def rationalPlaces : Set (ValuationSubring K) :=
  {O | w358831 F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}
end Curves
end Arithmetic.FunctionFields
end
end

/- P.M06334 · CurveFunctionFields.PosTraceZeroTraceReducedData -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
section Reduced
variable (k K : Type) [Field k] [Field K] [Algebra k K]
/- 取参数没有极点的所有赋值环之交。 -/
def w848205 (t : K) : Set K := {x | ∀ O : ValuationSubring K, w358831 k K O → t ∈ O → x ∈ O}
/- 取参数有极点的所有赋值环之交。 -/
def w780280 (t : K) : Set K := {x | ∀ O : ValuationSubring K, w358831 k K O → t ∉ O → x ∈ O}
open Classical in
/- 取相对于指定参数微分的系数，不存在时取零。 -/
def derivativeIn (t u : K) : K :=
  if h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t then h.choose else 0
/- 整基在无穷处经参数幂缩放后仍给出正则展开。 -/
structure ReducedBasis {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) : Prop where
  indep : LinearIndependent k⟮t⟯ ω
  span : Submodule.span k⟮t⟯ (Set.range ω) = ⊤
  fin : ∀ x : K, x ∈ w848205 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω l
  inf : ∀ x : K, x ∈ w780280 k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
    x = ∑ l, aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))
/- 固定常数基向量，其余向量的次数为正且迹为零。 -/
structure NormalizedBasis {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) (l₀ : ι) : Prop
    extends ReducedBasis k K t ω d where
  one : ω l₀ = 1
  zero : d l₀ = 0
  pos : ∀ l, l ≠ l₀ → 0 < d l
  trace_zero : ∀ l, l ≠ l₀ → Algebra.trace k⟮t⟯ K (ω l) = 0
end Reduced
end Arithmetic.FunctionFields
end
end

/- P.M87428 · CurveFunctionFields.MatrixRatFuncCondition -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial
/- 用高阶行列式消失表述幂级数的有理性判据。 -/
def HankelRationality : Prop := ∀ (k : Type) [Field k] (a : ℕ → k),
  (∃ D₀ : ℕ, ∀ D ≥ D₀, (Matrix.of fun i j : Fin D => a (i + j + 1)).det = 0) →
    ∃ P Q : k[X], Q.coeff 0 = 1 ∧ (Q : PowerSeries k) * PowerSeries.mk a = (P : PowerSeries k)
/- 要求有限组多项式能检测全体多项式的公共零点。 -/
def FiniteEquations : Prop := ∀ (k : Type) [Field k] (n : ℕ) (ι : Type) (H : ι → MvPolynomial (Fin n) k),
  ∃ s : Finset ι, ∀ (L : Type) [Field L] [Algebra k L] (y : Fin n → L),
    (∀ i ∈ s, MvPolynomial.aeval y (H i) = 0) → ∀ i, MvPolynomial.aeval y (H i) = 0
/- 记录带权子空间族对乘法和权重放大的相容性。 -/
structure WeightedSpaces (A : Type) [CommRing A] [Algebra ℚ A] (M : ℕ) where
  V : (Fin M → ℤ) → ℝ → Submodule ℚ A
  mono : ∀ α ρ σ, 0 ≤ ρ → ρ ≤ σ → V α ρ ≤ V α σ
  one_mem : (1 : A) ∈ V 0 0
  mul_mem : ∀ α β ρ σ x y, 0 ≤ ρ → 0 ≤ σ → x ∈ V α ρ → y ∈ V β σ → x * y ∈ V (α + β) (ρ + σ)
/- 将矩阵元素的行列权重界传给行列式。 -/
def WeightedDeterminant : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (M : ℕ) (S : WeightedSpaces A M) (D : ℕ)
  (r c : Fin D → Fin M → ℤ) (ρ σ : Fin D → ℝ), (∀ i, 0 ≤ ρ i) → (∀ j, 0 ≤ σ j) →
    ∀ B : Matrix (Fin D) (Fin D) A, (∀ i j, B i j ∈ S.V (r i + c j) (ρ i + σ j)) →
      B.det ∈ S.V (∑ i, r i + ∑ j, c j) (∑ i, ρ i + ∑ j, σ j)
/- 把有理函数矩阵分解为多项式可逆矩阵、对角幂与无穷处可逆矩阵。 -/
def RationalMatrixSplit : Prop := ∀ (k : Type) [Field k] (m : ℕ) (A : Matrix (Fin m) (Fin m) (RatFunc k)), A.det ≠ 0 →
  ∃ (P : Matrix (Fin m) (Fin m) k[X]) (Q : Matrix (Fin m) (Fin m) (RatFunc k)) (d : Fin m → ℤ),
    IsUnit P.det ∧ (∀ i j, (Q i j).intDegree ≤ 0) ∧ Q.det ≠ 0 ∧ Q.det.intDegree = 0 ∧
      A = P.map (algebraMap k[X] (RatFunc k)) * Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ d l) * Q
end Arithmetic.FunctionFields
end
end

/- P.M26827 · CurveFunctionFields.CharZeroTranscendentalCondition -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
/- 处处正则的函数是常数。 -/
def GlobalConstants : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], w106222 k K →
  ∀ x : K, (∀ O : ValuationSubring K, w358831 k K O → x ∈ O) → x ∈ Set.range (algebraMap k K)
/- 用整性刻画有限处正则。 -/
def AffineIntegrality : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (t x : K),
  x ∈ w848205 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x
/- 超越元的微分非零并生成全部微分。 -/
def DifferentialLine : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w106222 k K →
  ∀ t : K, Transcendental k t → KaehlerDifferential.D k K t ≠ 0 ∧
    ∀ w : Ω[K⁄k], ∃ s : K, w = s • KaehlerDifferential.D k K t
/- 亏格至少二时用两个正则微分的比值选取参数。 -/
def RatioParameter : Prop := DifferentialLine → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w106222 k K → 2 ≤ functionFieldGenus k K → ∃ (s₁ s₂ : Ω[K⁄k]) (t : K), RegularEverywhere k K s₁ ∧ RegularEverywhere k K s₂ ∧
    s₂ ≠ 0 ∧ s₁ = t • s₂ ∧ Transcendental k t
/- 在有限处以多项式系数给出整基。 -/
def FiniteBasis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w106222 k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (e : Fin m → K), LinearIndependent k⟮t⟯ e ∧
    Submodule.span k⟮t⟯ (Set.range e) = ⊤ ∧ ∀ x : K, x ∈ w848205 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l
/- 在无穷处用分子次数不超过分母的有理函数展开。 -/
def InfinityBasis : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w106222 k K →
  ∀ t : K, Transcendental k t → ∃ (m : ℕ) (f : Fin m → K), LinearIndependent k⟮t⟯ f ∧
    Submodule.span k⟮t⟯ (Set.range f) = ⊤ ∧ ∀ x : K, x ∈ w780280 k K t ↔ ∃ a b : Fin m → k[X],
      (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l
/- 由矩阵分解同时处理有限处和无穷处的基。 -/
def ReduceBases : Prop := RationalMatrixSplit → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w106222 k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (e f : Fin m → K),
    LinearIndependent k⟮t⟯ e → Submodule.span k⟮t⟯ (Set.range e) = ⊤ →
    (∀ x : K, x ∈ w848205 k K t ↔ ∃ p : Fin m → k[X], x = ∑ l, aeval t (p l) * e l) →
    LinearIndependent k⟮t⟯ f → Submodule.span k⟮t⟯ (Set.range f) = ⊤ →
    (∀ x : K, x ∈ w780280 k K t ↔ ∃ a b : Fin m → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * f l) →
    ∃ (ω : Fin m → K) (d : Fin m → ℤ), ReducedBasis k K t ω d
/- 将约化基变成首项为一且其余项迹为零的基。 -/
def NormalizeBasis : Prop := GlobalConstants → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w106222 k K → ∀ t : K, Transcendental k t → ∀ (m : ℕ) (ω : Fin m → K) (d : Fin m → ℤ),
    ReducedBasis k K t ω d → ∃ (ω' : Fin m → K) (d' : Fin m → ℤ) (l₀ : Fin m), NormalizedBasis k K t ω' d' l₀
end Arithmetic.FunctionFields
end
end

/- P.M52733 · CurveFunctionFields.PlaneModel -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open NumberField Module Polynomial Corollaries.Curves
/- 把有限扩张表述换成超越次数一的表述。 -/
def CurveFieldCriterion : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IsCurveFunctionField F K → w106222 F K
end Arithmetic.FunctionFields
end
end

/- P.M60066 · CurveFunctionFields.HclosedIntermediateField -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open IntermediateField
namespace CurveFieldCriterion
variable {F K : Type} [Field F] [Field K] [Algebra F K]
/- 基础域添入一个元再作有限扩张仍为有限生成。 -/
theorem topFg (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K
/- 以单个超越元构成超越基并计算基数。 -/
theorem functionFieldTrdeg (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm
end CurveFieldCriterion
open CurveFieldCriterion in
/- 汇总有限生成性、超越次数及常数条件。 -/
theorem curveFieldOfFinite : CurveFieldCriterion := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨topFg t, functionFieldTrdeg t ht, fun x hx => hclosed x hx⟩
end Arithmetic.FunctionFields
end
end

/- P.M34278 · CurveFunctionFields.AdjoinEqRingClosureMemIntegral -/
section
noncomputable section
namespace Arithmetic.FunctionFields
namespace AffineIntegrality
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 分别检验常数域和参数属于赋值环。 -/
theorem containsGenerators (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ w358831 k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl
/- 用含生成元的赋值环之交刻画整闭包。 -/
theorem integralAtFinite (t x : K) :
    x ∈ w848205 k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (containsGenerators t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (containsGenerators t O).2 ⟨hO, ht⟩⟩
end AffineIntegrality
open AffineIntegrality in
/- 把子环生成改写为代数生成，得到有限处整性。 -/
theorem affineIntegrality : AffineIntegrality := by
  intro k K _ _ _ t x
  rw [integralAtFinite, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl
end Arithmetic.FunctionFields
end
end

/- P.M23781 · CurveFunctionFields.Basis -/
section
noncomputable section
namespace Arithmetic.FunctionFields
namespace DifferentialLine
open Polynomial
/- 取多项式环上的单元微分基。 -/
def polyDifferentialBasis {k : Type} [Field k] : Module.Basis Unit k[X] Ω[k[X]⁄k] :=
  (Module.Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm
/- 计算唯一基向量为不定元的微分。 -/
theorem polyBasisApply {k : Type} [Field k] (u : Unit) :
    polyDifferentialBasis (k := k) u = KaehlerDifferential.D k k[X] X := by
  simp [polyDifferentialBasis, KaehlerDifferential.polynomialEquiv_symm]
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
/- 利用可分代数扩张把微分基提升到函数域。 -/
theorem basisOfTranscendental (w592256 : Algebra.trdeg k K = 1) (t : K) (ht : Transcendental k t) :
    ∃ b : Module.Basis Unit K Ω[K⁄k], b () = KaehlerDifferential.D k K t := by
  let _ : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) := (transcendental_iff_injective).1 ht
  let _ : Algebra (FractionRing k[X]) K := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower k[X] (FractionRing k[X]) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun c => (aeval_C t c).symm
  have : IsScalarTower k (FractionRing k[X]) K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]),
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hbasis : IsTranscendenceBasis k (fun _ : Unit => t) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff ()).2 ht) (by simp [w592256])
  have : Algebra.IsAlgebraic (FractionRing k[X]) K := by
    refine (hbasis.isAlgebraic_iff).2 fun _ => ?_
    have : t = algebraMap (FractionRing k[X]) K (algebraMap k[X] (FractionRing k[X]) X) := by
      rw [← IsScalarTower.algebraMap_apply]; exact (aeval_X t).symm
    rw [this]; exact isAlgebraic_algebraMap _
  have : Algebra.IsSeparable (FractionRing k[X]) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (FractionRing k[X]) K := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] (FractionRing k[X]) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale k[X] K := Algebra.FormallyEtale.comp k[X] (FractionRing k[X]) K
  refine ⟨(Algebra.TensorProduct.basis K polyDifferentialBasis).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] K), ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, polyBasisApply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  congr 1
  exact aeval_X t
end DifferentialLine
open DifferentialLine in
/- 由基的线性无关和生成性得到一维结论。 -/
theorem differentialLine : DifferentialLine := by
  intro k K _ _ _ _ hK t ht
  obtain ⟨b, hb⟩ := basisOfTranscendental hK.trdeg t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp
end Arithmetic.FunctionFields
end
end

/- P.M83310 · CurveFunctionFields.FiniteDimensionalCharZero -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
namespace FiniteBasis
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 参数有限处正则等价于在参数环上整。 -/
theorem integralAtFinite (t x : K) :
    x ∈ w848205 k K t ↔ IsIntegral (Algebra.adjoin k ({t} : Set K)) x := by
  have h := iInf_valuationSubring_superset (s := Set.range (algebraMap k K) ∪ {t})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have key : x ∈ w848205 k K t ↔ x ∈ (⨅ V : {V : ValuationSubring K //
      Set.range (algebraMap k K) ∪ {t} ⊆ V.toSubring}, V.1.toSubring) := by
    simp only [Subring.mem_iInf, Subtype.forall, Set.union_subset_iff, Set.singleton_subset_iff,
      Set.range_subset_iff]
    exact ⟨fun hx V hV ↦ hx V hV.1 hV.2, fun hx V hk ht ↦ hx V ⟨hk, ht⟩⟩
  rw [key, h]
  exact Iff.rfl
/- 利用超越性把参数环与多项式环等同。 -/
theorem principalAdjoin {t : K} (ht : Transcendental k t) :
    IsPrincipalIdealRing (Algebra.adjoin k ({t} : Set K)) :=
  IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k t ht).toRingHom
    (Polynomial.algEquivOfTranscendental k t ht).surjective
/- 用有限生成性和超越次数一得到参数域上的有限维性。 -/
theorem finiteOverParameter (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k ![t] :=
    (algebraicIndependent_iff_transcendental.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![t] = {t} := by simp
  rw [hr] at halg
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
end FiniteBasis
open FiniteBasis in
/- 对整闭包取自由模基并局部化到函数域。 -/
theorem finiteBasis : FiniteBasis := by
  intro k K _ _ _ _ hK t ht
  have := principalAdjoin ht
  have := finiteOverParameter hK ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable k⟮t⟯ K := inferInstance
  let A := Algebra.adjoin k ({t} : Set K)
  let C := integralClosure A K
  have : Module.Free A C := IsIntegralClosure.module_free A k⟮t⟯ K C
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮t⟯ K C
  have := IsIntegralClosure.isLocalization_of_isSeparable A k⟮t⟯ K C
  let b := (Module.Free.chooseBasis A C).reindex (Fintype.equivFin _)
  let b' := b.localizationLocalization k⟮t⟯ (nonZeroDivisors A) K
  have hb' : ∀ l, b' l = (b l : K) := fun l ↦ b.localizationLocalization_apply _ _ _ l
  refine ⟨_, fun l ↦ (b l : K), ?_, ?_, fun x ↦ ?_⟩
  · have := b'.linearIndependent
    rwa [show (b' : _ → K) = fun l ↦ (b l : K) from funext hb'] at this
  · have := b'.span_eq
    rwa [show (b' : _ → K) = fun l ↦ (b l : K) from funext hb'] at this
  · rw [integralAtFinite]
    constructor
    · intro hx
      have hsum := congrArg (fun c : C ↦ (c : K)) (b.sum_repr ⟨x, hx⟩)
      choose p hp using fun l ↦ Algebra.adjoin_mem_exists_aeval k t (b.repr ⟨x, hx⟩ l).2
      refine ⟨p, ?_⟩
      simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at hsum
      rw [← hsum]
      simp [hp]
    · rintro ⟨p, rfl⟩
      refine Subalgebra.sum_mem C fun l _ ↦ Subalgebra.mul_mem C ?_ (b l).2
      exact (integralClosure A K).algebraMap_mem ⟨aeval t (p l), aeval_mem_adjoin_singleton k t⟩
end Arithmetic.FunctionFields
end
end

/- P.M49292 · CurveFunctionFields.Matrix -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial
namespace RationalMatrixSplit
variable {k : Type} [Field k]
/- 逐项相乘，同时归纳次数上界和该次项的系数。 -/
theorem productTopCoeff {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → k[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨natDegree_mul_le.trans (add_le_add ha' h1), by rw [coeff_mul_add_eq_of_natDegree_le ha' h1, h2]⟩
variable {m : ℕ}
/- 一行内的最大多项式次数。 -/
def rowDegree (B : Matrix (Fin m) (Fin m) k[X]) (i : Fin m) : ℕ :=
  Finset.univ.sup fun j => (B i j).natDegree
/- 每项次数都不超过所在行的上界。 -/
theorem entryDegreeLe (B : Matrix (Fin m) (Fin m) k[X]) (i j : Fin m) :
    (B i j).natDegree ≤ rowDegree B i :=
  Finset.le_sup (f := fun j => (B i j).natDegree) (Finset.mem_univ j)
/- 在各行最大次数处取系数。 -/
def rowLead (B : Matrix (Fin m) (Fin m) k[X]) : Matrix (Fin m) (Fin m) k :=
  Matrix.of fun i j => (B i j).coeff (rowDegree B i)
/- 展开置换和，计算行次数之和处的行列式系数。 -/
theorem detTopCoeff (B : Matrix (Fin m) (Fin m) k[X]) :
    B.det.natDegree ≤ ∑ i, rowDegree B i ∧
      B.det.coeff (∑ i, rowDegree B i) = (rowLead B).det := by
  have w220495 : ∀ σ : Equiv.Perm (Fin m), (∏ i, B (σ i) i).natDegree ≤ ∑ i, rowDegree B i ∧
      (∏ i, B (σ i) i).coeff (∑ i, rowDegree B i) = ∏ i, rowLead B (σ i) i := by
    intro σ
    have h := productTopCoeff Finset.univ (fun i => B (σ i) i) (fun i => rowDegree B (σ i))
      fun i _ => entryDegreeLe B (σ i) i
    rw [Equiv.sum_comp σ (rowDegree B)] at h
    simpa [rowLead] using h
  rw [Matrix.det_apply, Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans (w220495 σ).1, ?_⟩
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply, (w220495 σ).2]
/- 首项矩阵退化时用可逆行变换降低总次数。 -/
theorem reduceRowDegree (B : Matrix (Fin m) (Fin m) k[X]) (hB : B.det ≠ 0)
    (hlt : B.det.natDegree < ∑ i, rowDegree B i) :
    ∃ V : Matrix (Fin m) (Fin m) k[X], IsUnit V.det ∧ (V * B).det ≠ 0 ∧
      ∑ i, rowDegree (V * B) i < ∑ i, rowDegree B i := by
  classical
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
    (by rw [← (detTopCoeff B).2]; exact coeff_eq_zero_of_natDegree_lt hlt)
  have w713276 : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hc0 (funext fun i => by simpa using h (Finset.mem_univ i))
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ (rowDegree B) w713276
  have w898310 : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  set d := rowDegree B with hd
  set w : Fin m → k[X] := fun i => C (c i) * X ^ (d i₀ - d i) with hw
  set r : Fin m → k[X] := ∑ i, w i • B i with hr
  have w221249 : (1 : Matrix (Fin m) (Fin m) k[X]).updateRow i₀ w * B = B.updateRow i₀ r := by
    ext i j
    by_cases hi : i = i₀
    · subst hi
      simp [r, Matrix.mul_apply, Finset.sum_apply]
    · simp [hi, Matrix.mul_apply, Matrix.one_apply]
  have w670680 : (B.updateRow i₀ r).det = C (c i₀) * B.det := by
    rw [hr, Matrix.det_updateRow_sum, hw]
    simp
  have w220495 : ∀ j i, (w i * B i j).natDegree ≤ d i₀ ∧
      (w i * B i j).coeff (d i₀) = c i * rowLead B i j := by
    intro j i
    by_cases hci : c i = 0
    · simp [hw, hci]
    have hdi : d i ≤ d i₀ := hmax i (by simp [hci])
    have hle : (B i j).natDegree ≤ d i := entryDegreeLe B i j
    refine ⟨?_, ?_⟩
    · refine natDegree_mul_le.trans ?_
      have : (w i).natDegree ≤ d i₀ - d i :=
        natDegree_mul_le.trans (by simp)
      omega
    · rw [hw, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hdi]
      rfl
  have w908846 : ∀ j, (r j).natDegree ≤ d i₀ ∧ (r j).coeff (d i₀) = 0 := by
    intro j
    have hrj : r j = ∑ i, w i * B i j := by simp [hr, Finset.sum_apply]
    rw [hrj]
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => (w220495 j i).1, ?_⟩
    rw [finsetSum_coeff, Finset.sum_congr rfl fun i _ => (w220495 j i).2]
    simpa [Matrix.vecMul, dotProduct] using congrFun hc j
  have hpos : 0 < d i₀ := by
    by_contra h0
    have w579418 : r = 0 := funext fun j => by
      have h1 := w908846 j
      rw [eq_C_of_natDegree_le_zero (by omega : (r j).natDegree ≤ 0)]
      simpa [show d i₀ = 0 by omega] using h1.2
    have : (B.updateRow i₀ r).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => by simp [w579418]
    rw [w670680] at this
    exact mul_ne_zero (C_ne_zero.mpr w898310) hB this
  have w800715 : rowDegree (B.updateRow i₀ r) i₀ < d i₀ := by
    have hle : rowDegree (B.updateRow i₀ r) i₀ ≤ d i₀ - 1 := by
      unfold rowDegree
      refine Finset.sup_le fun j _ => ?_
      simp only [Matrix.updateRow_self]
      by_cases hz : r j = 0
      · simp [hz]
      · have h1 := w908846 j
        have w713276 : (r j).natDegree ≠ d i₀ := fun h =>
          hz (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact h1.2))
        omega
    omega
  have w792005 : IsUnit (C (c i₀)) := isUnit_C.mpr (Ne.isUnit w898310)
  refine ⟨(1 : Matrix (Fin m) (Fin m) k[X]).updateRow i₀ w, ?_, ?_, ?_⟩
  · have h := Matrix.det_mul ((1 : Matrix (Fin m) (Fin m) k[X]).updateRow i₀ w) B
    rw [w221249, w670680] at h
    rw [mul_right_cancel₀ hB h.symm]
    exact w792005
  · rw [w221249, w670680]
    exact mul_ne_zero w792005.ne_zero hB
  · rw [w221249]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, w800715⟩
    by_cases hi : i = i₀
    · subst hi
      exact w800715.le
    · show rowDegree _ i ≤ rowDegree B i
      simp [rowDegree, Matrix.updateRow_ne hi]
/- 对总行次数归纳，直至行列式次数等于总行次数。 -/
theorem rowReduced (n : ℕ) (B : Matrix (Fin m) (Fin m) k[X]) (hB : B.det ≠ 0)
    (hn : ∑ i, rowDegree B i = n) :
    ∃ U : Matrix (Fin m) (Fin m) k[X], IsUnit U.det ∧ (U * B).det.natDegree = ∑ i, rowDegree (U * B) i := by
  induction n using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  rcases (detTopCoeff B).1.lt_or_eq with hlt | heq
  · obtain ⟨V, hV, w221249, hlt'⟩ := reduceRowDegree B hB hlt
    obtain ⟨U, hU, w109544⟩ := ih _ (hn ▸ hlt') (V * B) w221249 rfl
    exact ⟨U * V, by rw [Matrix.det_mul]; exact hU.mul hV, by rwa [Matrix.mul_assoc]⟩
  · exact ⟨1, by simp, by simpa using heq⟩
/- 非零多项式商的有理函数次数等于次数差。 -/
theorem ratioIntDegree {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((algebraMap k[X] (RatFunc k) p)⁻¹ * algebraMap k[X] (RatFunc k) q).intDegree =
      (q.natDegree : ℤ) - p.natDegree := by
  rw [RatFunc.intDegree_mul (inv_ne_zero (RatFunc.algebraMap_ne_zero hp)) (RatFunc.algebraMap_ne_zero hq),
    RatFunc.intDegree_inv, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  ring
/- 非零有理函数的幂令次数成倍增长。 -/
theorem powerIntDegree {x : RatFunc k} (hx : x ≠ 0) (n : ℕ) : (x ^ n).intDegree = n * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring
/- 提取每行最高次幂，余下矩阵在无穷处可逆。 -/
theorem splitPolynomial (A : Matrix (Fin m) (Fin m) k[X]) (hA : A.det ≠ 0) :
    ∃ (P : Matrix (Fin m) (Fin m) k[X]) (Q : Matrix (Fin m) (Fin m) (RatFunc k)) (d : Fin m → ℤ),
      IsUnit P.det ∧ (∀ i j, (Q i j).intDegree ≤ 0) ∧ Q.det ≠ 0 ∧ Q.det.intDegree = 0 ∧
        A.map (algebraMap k[X] (RatFunc k)) =
          P.map (algebraMap k[X] (RatFunc k)) * Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ d l) * Q := by
  obtain ⟨U, hU, w418967⟩ := rowReduced _ A hA rfl
  set B := U * A with w332491
  have hB : B.det ≠ 0 := by
    rw [w332491, Matrix.det_mul]
    exact mul_ne_zero hU.ne_zero hA
  set φ := algebraMap k[X] (RatFunc k) with hφ
  have w876650 : ∀ n : ℕ, φ (X ^ n) ≠ 0 := fun n => RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)
  set e : Fin m → RatFunc k := fun i => (φ (X ^ rowDegree B i))⁻¹ with he
  have w728137 : ∏ i, e i = (φ (X ^ ∑ i, rowDegree B i))⁻¹ := by
    rw [he, Finset.prod_inv_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have w223737 : (Matrix.diagonal e * B.map φ).det = (φ (X ^ ∑ i, rowDegree B i))⁻¹ * φ B.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal, w728137, RingHom.map_det]
    rfl
  refine ⟨U⁻¹, Matrix.diagonal e * B.map φ, fun l => (rowDegree B l : ℤ), Matrix.isUnit_nonsing_inv_det U hU,
    fun i j => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul, Matrix.map_apply]
    by_cases hij : B i j = 0
    · simp [hij]
    · rw [he, ratioIntDegree (pow_ne_zero _ X_ne_zero) hij, natDegree_X_pow]
      have := entryDegreeLe B i j
      omega
  · rw [w223737]
    exact mul_ne_zero (inv_ne_zero (w876650 _)) (RatFunc.algebraMap_ne_zero hB)
  · rw [w223737, ratioIntDegree (pow_ne_zero _ X_ne_zero) hB, natDegree_X_pow, w418967]
    ring
  · have w739702 : Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ (rowDegree B l : ℤ)) * Matrix.diagonal e = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext l
      simp only [he, zpow_natCast, map_pow, hφ, RatFunc.algebraMap_X]
      exact mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (U⁻¹.map φ), w739702, Matrix.mul_one, ← Matrix.map_mul, w332491,
      Matrix.nonsing_inv_mul_cancel_left U A hU]
/- 用全体分母的乘积同时清分母。 -/
theorem commonDenominator (A : Matrix (Fin m) (Fin m) (RatFunc k)) :
    ∃ c : k[X], c ≠ 0 ∧ ∀ i j, ∃ p : k[X],
      algebraMap k[X] (RatFunc k) p = algebraMap k[X] (RatFunc k) c * A i j := by
  refine ⟨∏ i, ∏ j, (A i j).denom, Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _, fun i j => ?_⟩
  obtain ⟨r, hr⟩ : (A i j).denom ∣ ∏ i, ∏ j, (A i j).denom :=
    (Finset.dvd_prod_of_mem (fun l => (A i l).denom) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).denom) (Finset.mem_univ i))
  refine ⟨(A i j).num * r, ?_⟩
  have h := RatFunc.num_div_denom (A i j)
  rw [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))] at h
  rw [hr, map_mul, map_mul, h]
  ring
end RationalMatrixSplit
open RationalMatrixSplit in
/- 清分母后分解多项式矩阵，再调节对角幂。 -/
theorem rationalMatrixSplit : RationalMatrixSplit := by
  intro k _ m A hA
  set φ := algebraMap k[X] (RatFunc k) with hφ
  obtain ⟨c, hc, hex⟩ := commonDenominator A
  choose A' hA' using hex
  have hφc : φ c ≠ 0 := RatFunc.algebraMap_ne_zero hc
  have w428092 : (Matrix.of A').map φ = φ c • A := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact hA' i j
  have w557112 : (Matrix.of A').det ≠ 0 := by
    intro h0
    have h := RingHom.map_det φ (Matrix.of A')
    rw [h0, map_zero, RingHom.mapMatrix_apply, w428092, Matrix.det_smul] at h
    exact mul_ne_zero (pow_ne_zero _ hφc) hA h.symm
  obtain ⟨P, Q, d, hP, w146387, w376242, w853793, w943554⟩ := splitPolynomial (Matrix.of A') w557112
  set u : RatFunc k := (φ c)⁻¹ * φ (X ^ c.natDegree) with hu
  have hu0 : u ≠ 0 := mul_ne_zero (inv_ne_zero hφc) (RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero))
  have w795580 : u.intDegree = 0 := by
    rw [hu, ratioIntDegree hc (pow_ne_zero _ X_ne_zero), natDegree_X_pow, sub_self]
  refine ⟨P, u • Q, fun l => d l - c.natDegree, hP, fun i j => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul]
    by_cases h : Q i j = 0
    · simp [h]
    · rw [RatFunc.intDegree_mul hu0 h, w795580, zero_add]
      exact w146387 i j
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hu0) w376242
  · rw [Matrix.det_smul, RatFunc.intDegree_mul (pow_ne_zero _ hu0) w376242, w853793, powerIntDegree hu0, w795580]
    simp
  · have hD : Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ (d l - c.natDegree)) * (u • Q) =
        (φ c)⁻¹ • (Matrix.diagonal (fun l => (RatFunc.X : RatFunc k) ^ d l) * Q) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hu, map_pow, hφ, RatFunc.algebraMap_X]
      rw [zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast]
      field_simp
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) hφc) hφc]
      ring
    rw [Matrix.mul_assoc, hD, Matrix.mul_smul, ← Matrix.mul_assoc, ← w943554, w428092, inv_smul_smul₀ hφc]
end Arithmetic.FunctionFields
end
end

/- P.M31752 · CurveFunctionFields.ToAlgebra -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
namespace InfinityBasis
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 由变量生成的原点理想。 -/
abbrev originIdeal (k : Type) [Field k] : Ideal k[X] := Ideal.span {X}
/- 变量不可约，因此原点理想为素理想。 -/
instance originPrime : (originIdeal k).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
/- 在原点素理想处局部化多项式环。 -/
abbrev OriginRing (k : Type) [Field k] := Localization.AtPrime (originIdeal k)
/- 原点局部环为离散赋值环。 -/
instance originDvr : IsDiscreteValuationRing (OriginRing k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := originIdeal k) (by simp [originIdeal]) _
/- 分母允许局部化当且仅当常数项非零。 -/
theorem unitAtOrigin {q : k[X]} : q ∈ (originIdeal k).primeCompl ↔ q.coeff 0 ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, originIdeal, Ideal.mem_span_singleton, X_dvd_iff]
/- 允许的分母不为零。 -/
theorem denominatorNe {q : k[X]} (hq : q ∈ (originIdeal k).primeCompl) : q ≠ 0 := by
  rintro rfl
  exact unitAtOrigin.mp hq (coeff_zero _)
/- 用逆元代入反向多项式恢复原多项式。 -/
theorem reflectEval {x : K} (hx : x ≠ 0) {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ (reflect N p) * x ^ N = aeval x p := by
  let _ := invertibleOfNonzero hx
  simpa only [aeval_def, invOf_eq_inv] using eval₂_reflect_mul_pow (algebraMap k K) x N p hp
/- 反向多项式的常数项等于原来的指定次项。 -/
theorem reflectConstant (N : ℕ) (p : k[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
/- 原多项式的常数项出现在反向后的指定次数。 -/
theorem reflectLast (N : ℕ) (p : k[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
/- 反向操作保持指定次数上界。 -/
theorem reflectDegree {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hp)
/- 超越元必不为零。 -/
theorem parameterNe {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero
/- 超越元的逆仍为超越元。 -/
theorem inverseTranscendental {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := by
  rintro ⟨q, w190203, hq⟩
  have w846707 := parameterNe ht
  apply ht
  refine ⟨reflect q.natDegree q, by rwa [Ne, reflect_eq_zero_iff], ?_⟩
  have h := reflectEval (inv_ne_zero w846707) (le_refl q.natDegree)
  rw [inv_inv, hq] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero w846707))
/- 在单生成中间域中取生成元的逆。 -/
def inverseGenerator (t : K) : k⟮t⟯ := (AdjoinSimple.gen k t)⁻¹
/- 展开中间域中的逆到原域。 -/
theorem coeInverseGenerator (t : K) : (inverseGenerator (k := k) t : K) = t⁻¹ := by
  simp [inverseGenerator]
/- 在中间域与原域中代入参数逆元相容。 -/
theorem evalInverseGenerator (t : K) (p : k[X]) : ((aeval (inverseGenerator (k := k) t) p : k⟮t⟯) : K) = aeval t⁻¹ p := by
  rw [← coeInverseGenerator (k := k) t]
  exact (aeval_algebraMap_apply K (inverseGenerator (k := k) t) p).symm
/- 超越参数的逆不会使非零分母消失。 -/
theorem originDenominatorUnit {t : K} (ht : Transcendental k t) (q : (originIdeal k).primeCompl) :
    IsUnit (aeval (inverseGenerator (k := k) t) (q : k[X])) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have h' := congrArg (fun z : k⟮t⟯ => (z : K)) h
  simp only [evalInverseGenerator, ZeroMemClass.coe_zero] at h'
  exact inverseTranscendental ht ⟨q, denominatorNe q.2, h'⟩
/- 把原点局部环映入参数域，变量映到参数的逆。 -/
def evalAtInfinity {t : K} (ht : Transcendental k t) : OriginRing k →+* k⟮t⟯ :=
  IsLocalization.lift (M := (originIdeal k).primeCompl) (g := (aeval (inverseGenerator (k := k) t)).toRingHom)
    (originDenominatorUnit ht)
/- 将无穷处的取值映射复合到函数域。 -/
def infinityMap {t : K} (ht : Transcendental k t) : OriginRing k →+* K :=
  (algebraMap k⟮t⟯ K).comp (evalAtInfinity ht)
/- 由无穷处的取值映射给出代数结构。 -/
abbrev infinityAlgebra {t : K} (ht : Transcendental k t) : Algebra (OriginRing k) k⟮t⟯ :=
  (evalAtInfinity ht).toAlgebra
/- 在局部化分式上分别代入分子和分母。 -/
theorem evalOriginFraction {t : K} (ht : Transcendental k t) (p : k[X]) (q : (originIdeal k).primeCompl) :
    (evalAtInfinity ht (IsLocalization.mk' (OriginRing k) p q) : K) = aeval t⁻¹ p / aeval t⁻¹ (q : k[X]) := by
  have hq := originDenominatorUnit ht q
  have h : evalAtInfinity ht (IsLocalization.mk' _ p q) = aeval (inverseGenerator (k := k) t) p / aeval (inverseGenerator (k := k) t) (q : k[X]) := by
    rw [evalAtInfinity, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hq.ne_zero]
  rw [h, IntermediateField.coe_div, evalInverseGenerator, evalInverseGenerator]
/- 在原点局部环中的多项式取值等于代入参数逆。 -/
theorem evalOriginPoly {t : K} (ht : Transcendental k t) (p : k[X]) :
    (evalAtInfinity ht (algebraMap k[X] (OriginRing k) p) : K) = aeval t⁻¹ p := by
  rw [evalAtInfinity, IsLocalization.lift_eq]
  exact evalInverseGenerator t p
/- 无穷处的取值映射保持常数。 -/
theorem evalOriginConstant {t : K} (ht : Transcendental k t) (c : k) :
    (evalAtInfinity ht (algebraMap k[X] (OriginRing k) (C c)) : K) = algebraMap k K c := by
  rw [evalOriginPoly, aeval_C]
/- 用反向多项式把局部环元素表示为次数受控的商。 -/
theorem asBoundedRatio {t : K} (ht : Transcendental k t) (r : OriginRing k) :
    ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ (evalAtInfinity ht r : K) = aeval t a / aeval t b := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (originIdeal k).primeCompl r
  have w846707 := inv_ne_zero (parameterNe ht)
  set N := max p.natDegree (q : k[X]).natDegree
  have w190203 : (reflect N (q : k[X])).coeff N ≠ 0 := by
    rw [reflectLast]
    exact unitAtOrigin.mp q.2
  refine ⟨reflect N p, reflect N q, fun h => w190203 (by rw [h, coeff_zero]),
    (reflectDegree (le_max_left _ _)).trans (le_natDegree_of_ne_zero w190203), ?_⟩
  rw [evalOriginFraction, ← reflectEval w846707 (le_max_left _ _ : p.natDegree ≤ N),
    ← reflectEval w846707 (le_max_right _ _ : (q : k[X]).natDegree ≤ N), inv_inv,
    mul_div_mul_right _ _ (pow_ne_zero _ w846707)]
/- 将次数受控的商写成局部环元素的像。 -/
theorem ofBoundedRatio {t : K} (ht : Transcendental k t) {a b : k[X]} (hb : b ≠ 0)
    (hab : a.natDegree ≤ b.natDegree) :
    ∃ r : OriginRing k, (evalAtInfinity ht r : K) = aeval t a / aeval t b := by
  have w846707 := parameterNe ht
  have hq : reflect b.natDegree b ∈ (originIdeal k).primeCompl := by
    rw [unitAtOrigin, reflectConstant]
    exact leadingCoeff_ne_zero.mpr hb
  refine ⟨IsLocalization.mk' _ (reflect b.natDegree a) ⟨_, hq⟩, ?_⟩
  rw [evalOriginFraction, ← reflectEval w846707 hab, ← reflectEval w846707 le_rfl]
  exact (mul_div_mul_right _ _ (pow_ne_zero _ w846707)).symm
/- 用分子在超越元处的取值判定零元。 -/
theorem infinityInjective {t : K} (ht : Transcendental k t) : Function.Injective (evalAtInfinity ht) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (originIdeal k).primeCompl r
  have h := congrArg (fun z : k⟮t⟯ => (z : K)) hr
  simp only [evalOriginFraction, ZeroMemClass.coe_zero, div_eq_zero_iff] at h
  have hp : p = 0 := by
    by_contra hp
    rcases h with h | h
    · exact inverseTranscendental ht ⟨p, hp, h⟩
    · exact inverseTranscendental ht ⟨q, denominatorNe q.2, h⟩
  rw [hp, IsLocalization.mk'_zero]
/- 参数域是无穷处局部环的分式域。 -/
theorem infinityFractionField {t : K} (ht : Transcendental k t) :
    letI := infinityAlgebra ht; IsFractionRing (OriginRing k) k⟮t⟯ := by
  let _ := infinityAlgebra ht
  have w846707 := parameterNe ht
  have : FaithfulSMul (OriginRing k) k⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (infinityInjective ht)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, hz⟩ := (mem_adjoin_simple_iff k (z : K)).mp z.2
  set N := max p.natDegree q.natDegree
  have hX : (X ^ N : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  obtain ⟨x, hx⟩ := ofBoundedRatio ht (a := p) hX (by rw [natDegree_X_pow]; exact le_max_left _ _)
  obtain ⟨y, hy⟩ := ofBoundedRatio ht (a := q) hX (by rw [natDegree_X_pow]; exact le_max_right _ _)
  refine ⟨x, y, Subtype.ext ?_⟩
  change (z : K) = (evalAtInfinity ht x : K) / (evalAtInfinity ht y : K) at *
  rw [hz, hx, hy, map_pow, aeval_X, div_div_div_cancel_right₀ (pow_ne_zero _ w846707)]
/- 参数构成超越基，其上扩张代数。 -/
theorem algebraicOverParameter (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    Algebra.IsAlgebraic k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have h := hb.isAlgebraic_field
  rwa [Set.range_const] at h
/- 有限生成的代数扩张为有限维。 -/
theorem parameterDegreeFinite (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have := algebraicOverParameter hK ht
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
/- 对多项式归纳，代入赋值环元素仍在赋值环。 -/
theorem w713358 {V : ValuationSubring K} (hk : w358831 k K V) {y : K} (hy : y ∈ V) (p : k[X]) :
    aeval y p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hk _) (pow_mem hy _)
/- 利用非零常数及其逆都在赋值环，推出赋值为一。 -/
theorem constantValue {V : ValuationSubring K} (hk : w358831 k K V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k K c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).mpr (hk c)
  have h2 := (V.valuation_le_one_iff _).mpr (hk c⁻¹)
  have w713276 : V.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr w713276)).mp h2)
/- 若参数有极点，局部环的像包含在对应赋值环。 -/
theorem infinityMapMem {t : K} (ht : Transcendental k t) {V : ValuationSubring K} (hk : w358831 k K V)
    (htV : t ∉ V) (r : OriginRing k) : (evalAtInfinity ht r : K) ∈ V := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (originIdeal k).primeCompl r
  have hu : t⁻¹ ∈ V := (V.mem_or_inv_mem t).resolve_left htV
  have hvu : V.valuation t⁻¹ < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr hu) fun h => htV ?_
    rw [← V.valuation_le_one_iff, ← inv_inv t, map_inv₀, h, inv_one]
  have hc := constantValue hk (unitAtOrigin.mp q.2)
  have hq : V.valuation (aeval t⁻¹ (q : k[X])) = 1 := by
    rw [← divX_mul_X_add (q : k[X]), map_add, map_mul, aeval_X, aeval_C, add_comm,
      Valuation.map_add_eq_of_lt_left _ ?_, hc]
    rw [hc, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (w713358 hk hu _))).trans_lt hvu
  rw [evalOriginFraction, div_eq_mul_inv]
  refine mul_mem (w713358 hk hu p) ?_
  rw [← V.valuation_le_one_iff, map_inv₀, hq, inv_one]
/- 对子环生成集应用整闭包的赋值判据。 -/
theorem integralOverClosure (s : Set K) (x : K) :
    (∀ V : ValuationSubring K, s ⊆ V → x ∈ V) ↔ IsIntegral (Subring.closure s) x := by
  have h := congrArg (x ∈ ·) (iInf_valuationSubring_superset (s := s))
  simp only [eq_iff_iff, Subring.mem_iInf, Subtype.forall, Subalgebra.mem_toSubring,
    mem_integralClosure_iff] at h
  exact h
/- 沿单射把像环上的整性换回原环上的整性。 -/
theorem integralOverRange {R : Type} [CommRing R] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (x : K) :
    IsIntegral (Subring.closure (Set.range (algebraMap R K))) x ↔ IsIntegral R x := by
  rw [← RingHom.coe_range, Subring.closure_eq]
  let e := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id K)
      (RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)) h
  · intro h
    exact IsIntegral.map_of_comp_eq (algebraMap R K).rangeRestrict (RingHom.id K) rfl h
/- 含参数域的赋值环包含其上的所有代数元。 -/
theorem allOfParameterField (hK : w106222 k K) {t : K} (ht : Transcendental k t)
    {V : ValuationSubring K} (hV : (k⟮t⟯ : Set K) ⊆ V) (y : K) : y ∈ V := by
  have := algebraicOverParameter hK ht
  have hy : IsIntegral k⟮t⟯ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  refine (integralOverClosure _ y).mpr ?_ V hV
  exact IsIntegral.map_of_comp_eq
    ((algebraMap k⟮t⟯ K).codRestrict _ fun z => Subring.subset_closure z.2) (RingHom.id K) rfl hy
/- 由无穷处局部环及参数本身得到整个参数域。 -/
theorem parameterFieldSubset {t : K} (ht : Transcendental k t) {V : ValuationSubring K}
    (hV : ∀ r, (evalAtInfinity ht r : K) ∈ V) (htV : t ∈ V) : (k⟮t⟯ : Set K) ⊆ V := by
  intro z hz
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k z).mp hz
  have hk : w358831 k K V := fun c => by
    simpa only [evalOriginConstant] using hV (algebraMap k[X] _ (C c))
  rw [div_eq_mul_inv]
  refine mul_mem (w713358 hk htV p) ?_
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨r, hr⟩ := ofBoundedRatio ht (a := 1) hq (by simp)
    rw [map_one, one_div] at hr
    exact hr ▸ hV r
/- 用包含局部环像的赋值环刻画无穷处正则。 -/
theorem infinityCriterion (hK : w106222 k K) {t : K} (ht : Transcendental k t) (x : K) :
    x ∈ w780280 k K t ↔ ∀ V : ValuationSubring K, Set.range (infinityMap ht) ⊆ V → x ∈ V := by
  simp only [w780280, Set.mem_ofPred_eq]
  constructor
  · intro hx V hV
    have hV' : ∀ r, (evalAtInfinity ht r : K) ∈ V := fun r => hV ⟨r, rfl⟩
    by_cases htV : t ∈ V
    · exact allOfParameterField hK ht (parameterFieldSubset ht hV' htV) x
    · exact hx V (fun c => by simpa only [evalOriginConstant] using hV' (algebraMap k[X] _ (C c))) htV
  · intro hx O hk w686547
    exact hx O (Set.range_subset_iff.mpr (infinityMapMem ht hk w686547))
end InfinityBasis
open InfinityBasis in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 250000 in
/- 在原点局部环的整闭包取基，再改写系数的次数条件。 -/
theorem infinityBasis : InfinityBasis := by
  intro k K _ _ _ _ hK t ht
  let _ := infinityAlgebra ht
  let _ : Algebra (OriginRing k) K := (infinityMap ht).toAlgebra
  have : IsScalarTower (OriginRing k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := infinityFractionField ht
  have := parameterDegreeFinite hK ht
  have := algebraicOverParameter hK ht
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : FaithfulSMul (OriginRing k) k⟮t⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact infinityInjective ht
  have : Module.IsTorsionFree (OriginRing k) K := .trans_faithfulSMul (OriginRing k) k⟮t⟯ K
  have : Module.Free (OriginRing k) (integralClosure (OriginRing k) K) :=
    IsIntegralClosure.module_free (OriginRing k) k⟮t⟯ K (integralClosure (OriginRing k) K)
  have : Module.Finite (OriginRing k) (integralClosure (OriginRing k) K) :=
    IsIntegralClosure.finite (OriginRing k) k⟮t⟯ K (integralClosure (OriginRing k) K)
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure (OriginRing k) K)
      (nonZeroDivisors (OriginRing k))) K :=
    IsIntegralClosure.isLocalization (OriginRing k) k⟮t⟯ K (integralClosure (OriginRing k) K)
  let b := (Module.Free.chooseBasis (OriginRing k) (integralClosure (OriginRing k) K)).reindex
    (Fintype.equivFin _)
  let w892533 := b.localizationLocalization k⟮t⟯ (nonZeroDivisors (OriginRing k)) K
  have w791419 : ⇑w892533 = fun l => (b l : K) := funext fun l => b.localizationLocalization_apply _ _ _ l
  have hinj : Function.Injective (algebraMap (OriginRing k) K) :=
    (algebraMap k⟮t⟯ K).injective.comp (infinityInjective ht)
  refine ⟨_, fun l => (b l : K), w791419 ▸ w892533.linearIndependent, w791419 ▸ w892533.span_eq, fun x => ?_⟩
  have hmem : x ∈ w780280 k K t ↔ x ∈ integralClosure (OriginRing k) K := by
    rw [infinityCriterion hK ht, integralOverClosure, mem_integralClosure_iff]
    exact integralOverRange hinj x
  rw [hmem]
  constructor
  · intro hx
    choose a c hc0 w795580 heq using fun l => asBoundedRatio ht (b.repr ⟨x, hx⟩ l)
    refine ⟨a, c, hc0, w795580, ?_⟩
    refine (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← heq l]
    rfl
  · rintro ⟨a, c, hc0, w795580, rfl⟩
    refine sum_mem fun l _ => ?_
    obtain ⟨r, hr⟩ := ofBoundedRatio ht (hc0 l) (w795580 l)
    rw [← hr]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (b l).2
end Arithmetic.FunctionFields
end
end

/- P.M34739 · CurveFunctionFields.AlgebraMapIdentity -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
namespace ReduceBases
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 以次数非正的有理函数组成无穷处的局部环。 -/
def infinityRing (k : Type) [Field k] : Subring (RatFunc k) :=
  { add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hy0 : y = 0
      · simpa [hy0] using hx
      exact (RatFunc.intDegree_add_le hxy).trans (max_le hx hy)
    carrier := {r | r.intDegree ≤ 0}
    zero_mem' := by simp
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      rw [RatFunc.intDegree_mul hx0 hy0]
      omega
    neg_mem' := by
      intro x hx
      simpa using hx }
/- 取多项式环在有理函数域中的像。 -/
def polynomialRing (k : Type) [Field k] : Subring (RatFunc k) := (algebraMap k[X] (RatFunc k)).range
/- 用多项式的像刻画元素属于多项式子环。 -/
theorem memPolynomialRing {r : RatFunc k} : r ∈ polynomialRing k ↔ ∃ p : k[X], algebraMap k[X] (RatFunc k) p = r :=
  RingHom.mem_range
/- 代入各行的线性展开，将系数化为行向量乘矩阵。 -/
theorem combineRows (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (r : ι → RatFunc k)
    (M : Matrix ι ι (RatFunc k)) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j) :
    ∑ l, φ (r l) * u l = ∑ j, φ (Matrix.vecMul r M j) * v j := by
  simp only [hu, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
/- 连续两次展开由两个系数矩阵的乘积给出。 -/
theorem combineMatrices (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (M N : Matrix ι ι (RatFunc k))
    (v w : ι → K) (w573381 : ∀ j, v j = ∑ l, φ (N j l) * w l) (i : ι) :
    ∑ j, φ (M i j) * v j = ∑ l, φ ((M * N) i l) * w l := by
  rw [combineRows φ (M i) N v w w573381]
  rfl
/- 单位矩阵的各行分别还原原向量。 -/
theorem identityCombination (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → K) (i : ι) :
    ∑ l, φ ((1 : Matrix ι ι (RatFunc k)) i l) * w l = w i := by
  simp [Matrix.one_apply]
/- 只要两次展开的系数都在子环中，复合展开的系数也在其中。 -/
theorem transportCoefficients (φ : RatFunc k →ₐ[k] K) {ι : Type} [Fintype ι] (S : Subring (RatFunc k))
    (M : Matrix ι ι (RatFunc k)) (hM : ∀ i j, M i j ∈ S) (u v : ι → K) (hu : ∀ l, u l = ∑ j, φ (M l j) * v j)
    (x : K) (hx : ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * u l) :
    ∃ r : ι → RatFunc k, (∀ l, r l ∈ S) ∧ x = ∑ l, φ (r l) * v l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨Matrix.vecMul r M, fun j => ?_, combineRows φ r M u v hu⟩
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hr l) (hM l j)
/- 用分子与分母的次数差刻画无穷处正则。 -/
theorem memInfinityRing {r : RatFunc k} : r ∈ infinityRing k ↔ r.intDegree ≤ 0 := Iff.rfl
/- 行列式次数为零时，矩阵的逆仍在无穷处正则。 -/
theorem inverseAtInfinity {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι (RatFunc k))
    (hQ : ∀ i j, Q i j ∈ infinityRing k) (w795580 : Q.det.intDegree = 0) (i j : ι) :
    Q⁻¹ i j ∈ infinityRing k := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Subring.mul_mem _ ?_ ?_
  · rw [memInfinityRing, RatFunc.intDegree_inv, w795580, neg_zero]
  · let Q' : Matrix ι ι (infinityRing k) := fun a b => ⟨Q a b, hQ a b⟩
    have hQ' : (infinityRing k).subtype.mapMatrix Q' = Q := by
      ext a b
      rfl
    rw [← hQ', ← RingHom.map_adjugate]
    exact (Q'.adjugate i j).2
/- 在超越元处代入有理函数。 -/
def v710062 (t : K) (ht : Transcendental k t) : RatFunc k →ₐ[k] K :=
  RatFunc.liftAlgHom (aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp ht))
/- 代入有理函数域中的多项式等于直接计算该多项式。 -/
theorem evalPolynomial {t : K} (ht : Transcendental k t) (p : k[X]) :
    v710062 t ht (algebraMap k[X] (RatFunc k) p) = aeval t p := by
  rw [v710062, RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]
/- 代入多项式之商等于代入值之商。 -/
theorem evalFraction {t : K} (ht : Transcendental k t) (a b : k[X]) :
    v710062 t ht (algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) = aeval t a / aeval t b :=
  RatFunc.liftAlgHom_apply_div _ _ a b
/- 用规范分子和分母计算代入值。 -/
theorem evalNumDenom {t : K} (ht : Transcendental k t) (r : RatFunc k) :
    v710062 t ht r = aeval t r.num / aeval t r.denom :=
  RatFunc.liftAlgHom_apply _ _ r
/- 有理函数变量的代入值为参数本身。 -/
theorem evalVariable {t : K} (ht : Transcendental k t) : v710062 t ht RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, evalPolynomial, aeval_X]
/- 有理函数的代入值位于单生成中间域中。 -/
theorem evalMemParameterField {t : K} (ht : Transcendental k t) (r : RatFunc k) : v710062 t ht r ∈ k⟮t⟯ := by
  have h : ∀ p : k[X], aeval t p ∈ k⟮t⟯ := fun p => by
    rw [← AdjoinSimple.algebraMap_gen k t, aeval_algebraMap_apply, IntermediateField.algebraMap_apply]
    exact (aeval (AdjoinSimple.gen k t) p).2
  rw [evalNumDenom]
  exact div_mem (h _) (h _)
/- 参数域中每个元素都是某个有理函数的代入值。 -/
theorem parameterIsImage {t : K} (ht : Transcendental k t) (c : k⟮t⟯) : ∃ r, v710062 t ht r = c := by
  have h : k⟮t⟯ ≤ (v710062 t ht).fieldRange := adjoin_simple_le_iff.mpr ⟨RatFunc.X, evalVariable ht⟩
  exact AlgHom.mem_fieldRange.mp (h c.2)
/- 单生成中间域的标量作用是原域中的乘法。 -/
theorem scalarAsProduct {t : K} (c : k⟮t⟯) (x : K) : c • x = (c : K) * x := by
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
/- 张成族允许把向量展开成有理函数的线性组合。 -/
theorem rationalCoordinates {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range v) = ⊤) (x : K) : ∃ r : ι → RatFunc k, x = ∑ l, v710062 t ht (r l) * v l := by
  have hx : x ∈ Submodule.span k⟮t⟯ (Set.range v) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mp hx
  choose r hr using fun l => parameterIsImage ht (c l)
  refine ⟨r, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [scalarAsProduct, hr]
/- 线性无关时，零向量的各有理函数坐标都为零。 -/
theorem coordinatesUnique {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {v : ι → K}
    (hi : LinearIndependent k⟮t⟯ v) (r : ι → RatFunc k) (h : ∑ l, v710062 t ht (r l) * v l = 0) : r = 0 := by
  have h0 := Fintype.linearIndependent_iff.mp hi (fun l => ⟨v710062 t ht (r l), evalMemParameterField ht _⟩) (by
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [scalarAsProduct])
  funext l
  have h1 := congrArg Subtype.val (h0 l)
  simpa using h1
/- 若某张成族可由给定向量组展开，该向量组也张成全空间。 -/
theorem spanningOfExpansion {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] {u v : ι → K}
    (hs : Submodule.span k⟮t⟯ (Set.range u) = ⊤) (M : Matrix ι ι (RatFunc k))
    (hu : ∀ l, u l = ∑ j, v710062 t ht (M l j) * v j) : Submodule.span k⟮t⟯ (Set.range v) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨r, hr⟩ := rationalCoordinates ht hs x
  obtain ⟨r', -, hr'⟩ := transportCoefficients (v710062 t ht) ⊤ M (fun _ _ => Subring.mem_top _) u v hu x
    ⟨r, fun _ => Subring.mem_top _, hr⟩
  refine (Submodule.mem_span_range_iff_exists_fun k⟮t⟯).mpr ⟨fun l => ⟨v710062 t ht (r' l), evalMemParameterField ht _⟩, ?_⟩
  rw [hr']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [scalarAsProduct]
/- 用多项式坐标刻画有限处正则。 -/
theorem finiteExpansion {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ polynomialRing k) ∧ x = ∑ l, v710062 t ht (r l) * v l := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun l => algebraMap _ _ (p l), fun l => memPolynomialRing.mpr ⟨p l, rfl⟩, by simp only [evalPolynomial]⟩
  · rintro ⟨r, hr, rfl⟩
    simp only [memPolynomialRing] at hr
    choose p hp using hr
    exact ⟨p, by simp only [← hp, evalPolynomial]⟩
/- 用局部环坐标刻画无穷处正则。 -/
theorem infinityExpansion {t : K} (ht : Transcendental k t) {ι : Type} [Fintype ι] (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
      ∃ r : ι → RatFunc k, (∀ l, r l ∈ infinityRing k) ∧ x = ∑ l, v710062 t ht (r l) * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩
    refine ⟨fun l => algebraMap _ _ (a l) / algebraMap _ _ (b l), fun l => ?_, by simp only [evalFraction]⟩
    rw [memInfinityRing]
    by_cases ha : a l = 0
    · simp [ha]
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero ha) (RatFunc.algebraMap_ne_zero (hb l)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    have := hab l
    omega
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun l => (r l).num, fun l => (r l).denom, fun l => (r l).denom_ne_zero, fun l => ?_,
      by simp only [evalNumDenom]⟩
    have := memInfinityRing.mp (hr l)
    unfold RatFunc.intDegree at this
    show (r l).num.natDegree ≤ (r l).denom.natDegree
    omega
end ReduceBases
open ReduceBases in
/- 根据两张仿射图上的基构造约化整基。 -/
theorem reducedBasis : ReduceBases := by
  intro hB k K _ _ _ _ _ t ht m e f he w162504 w664095 hf w596599 w945661
  classical
  choose A hA using fun i => rationalCoordinates ht w596599 (e i)
  have w557112 : (Matrix.of A).det ≠ 0 := by
    intro h0
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hw0
    apply coordinatesUnique ht he
    rw [combineRows (v710062 t ht) w (Matrix.of A) e f hA, hw]
    simp
  obtain ⟨P, Q, d, hP, hQ, w307765, w382668, hPQ⟩ := hB k m (Matrix.of A) w557112
  set φ := v710062 t ht with hφ
  set w682678 := P.map (algebraMap k[X] (RatFunc k)) with w895930
  set w391023 := P⁻¹.map (algebraMap k[X] (RatFunc k)) with w439222
  have w402315 : w682678 * w391023 = 1 := by
    rw [w895930, w439222, ← Matrix.map_mul, Matrix.mul_nonsing_inv P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have w595306 : w391023 * w682678 = 1 := by
    rw [w895930, w439222, ← Matrix.map_mul, Matrix.nonsing_inv_mul P hP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let ω : Fin m → K := fun i => ∑ j, φ (w391023 i j) * e j
  have w963597 : ∀ i, e i = ∑ j, φ (w682678 i j) * ω j := fun i => by
    rw [combineMatrices φ w682678 w391023 ω e (fun j => rfl) i, w402315, identityCombination]
  have w906309 : ∀ i, ω i = ∑ j, φ ((Matrix.diagonal (fun l => RatFunc.X ^ d l) * Q : Matrix (Fin m) (Fin m) (RatFunc k)) i j) * f j := by
    intro i
    show ∑ j, φ (w391023 i j) * e j = _
    rw [combineMatrices φ w391023 (Matrix.of A) e f hA i, hPQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w595306, Matrix.one_mul]
  have w846707 : t ≠ 0 := by
    rw [← evalVariable ht]
    exact (map_ne_zero _).mpr RatFunc.X_ne_zero
  let ω' : Fin m → K := fun i => ω i * t ^ (-d i)
  have w696383 : ∀ i, ω' i = ∑ j, φ (Q i j) * f j := by
    intro i
    simp only [ω', w906309 i, Matrix.diagonal_mul, map_mul, map_zpow₀, hφ, evalVariable, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm, mul_assoc, ← zpow_add₀ w846707, neg_add_cancel, zpow_zero, mul_one]
  have w325471 : ∀ i, f i = ∑ j, φ (Q⁻¹ i j) * ω' j := fun i => by
    rw [combineMatrices φ Q⁻¹ Q ω' f w696383 i, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr w307765), identityCombination]
  have w477261 : Submodule.span k⟮t⟯ (Set.range ω) = ⊤ := spanningOfExpansion ht w162504 w682678 w963597
  refine ⟨ω, d, ⟨?_, w477261, fun x => ?_, fun x => ?_⟩⟩
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank w477261.ge ?_
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he w162504.ge)]
  · refine (w664095 x).trans ((finiteExpansion ht e x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (finiteExpansion ht ω x).symm))
    · exact transportCoefficients φ _ w682678 (fun i j => memPolynomialRing.mpr ⟨P i j, rfl⟩) e ω w963597 x h
    · exact transportCoefficients φ _ w391023 (fun i j => memPolynomialRing.mpr ⟨P⁻¹ i j, rfl⟩) ω e (fun i => rfl) x h
  · refine (w945661 x).trans ((infinityExpansion ht f x).trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (infinityExpansion ht ω' x).symm))
    · exact transportCoefficients φ _ Q⁻¹ (inverseAtInfinity Q hQ w382668) f ω' w325471 x h
    · exact transportCoefficients φ _ Q hQ ω' f w696383 x h
end Arithmetic.FunctionFields
end
end

/- P.M06403 · CurveFunctionFields.Transfer -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
namespace NormalizeBasis
section w712526
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
/- 表示某个多项式在参数处的取值。 -/
def IsPolynomial (t r : K) : Prop := ∃ p : k[X], r = aeval t p
/- 表示分子次数不超过分母次数的商在参数处的取值。 -/
def BoundedRatio (t r : K) : Prop :=
  ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ r = aeval t a / aeval t b
variable {k}
/- 对有限和归纳，验证加法封闭性质。 -/
theorem sumClosure {ι : Type} (P : K → Prop) (h0 : P 0) (w081924 : ∀ x y, P x → P y → P (x + y))
    (s : Finset ι) (f : ι → K) (hf : ∀ i, P (f i)) : P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact w081924 _ _ (hf a) ih
/- 代入多项式所得值在参数域中。 -/
theorem polyMemParameter (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ := by
  rw [← AdjoinSimple.coe_aeval_gen_apply]; exact SetLike.coe_mem _
/- 参数的任意整数次幂仍在参数域中。 -/
theorem powerMemParameter (t : K) (z : ℤ) : t ^ z ∈ k⟮t⟯ := by
  have := (AdjoinSimple.gen k t ^ z).2
  rwa [← IntermediateField.algebraMap_apply, map_zpow₀, IntermediateField.algebraMap_apply,
    AdjoinSimple.coe_gen] at this
/- 非零多项式在超越元处不消失。 -/
theorem w765690 {t : K} (ht : Transcendental k t) {b : k[X]} (hb : b ≠ 0) : aeval t b ≠ 0 :=
  fun h => hb (transcendental_iff.mp ht b h)
/- 超越元非零。 -/
theorem parameterNe {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  simpa using w765690 ht (X_ne_zero (R := k))
/- 超越元的代入映射为单射。 -/
theorem evalInjective {t : K} (ht : Transcendental k t) {f g : k[X]} (h : aeval t f = aeval t g) : f = g :=
  sub_eq_zero.mp (transcendental_iff.mp ht _ (by rw [map_sub, h, sub_self]))
/- 多项式取值在参数域中。 -/
theorem IsPolynomial.memParameter {t r : K} (h : IsPolynomial k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨p, rfl⟩ := h; exact polyMemParameter t p
/- 次数受限的有理函数取值在参数域中。 -/
theorem BoundedRatio.memParameter {t r : K} (h : BoundedRatio k t r) : r ∈ k⟮t⟯ := by
  obtain ⟨a, b, -, -, rfl⟩ := h; exact div_mem (polyMemParameter t a) (polyMemParameter t b)
/- 零是多项式取值。 -/
theorem IsPolynomial.aevalIff (t : K) : IsPolynomial k t 0 := ⟨0, by simp⟩
/- 两个多项式取值之和还是多项式取值。 -/
theorem IsPolynomial.add {t x y : K} (hx : IsPolynomial k t x) (hy : IsPolynomial k t y) : IsPolynomial k t (x + y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, by rw [map_add]⟩
/- 两个多项式取值之积还是多项式取值。 -/
theorem IsPolynomial.mul {t x y : K} (hx : IsPolynomial k t x) (hy : IsPolynomial k t y) : IsPolynomial k t (x * y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, by rw [map_mul]⟩
/- 可以用零多项式与常数一之商表示零。 -/
theorem BoundedRatio.aevalIff (t : K) : BoundedRatio k t 0 := ⟨0, 1, one_ne_zero, by simp, by simp⟩
/- 次数受限的有理函数之和仍满足次数限制。 -/
theorem BoundedRatio.add {t : K} (ht : Transcendental k t) {x y : K} (hx : BoundedRatio k t x)
    (hy : BoundedRatio k t y) : BoundedRatio k t (x + y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * b' + a' * b, b * b', mul_ne_zero hb hb', ?_, ?_⟩
  · rw [natDegree_mul hb hb']
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  · rw [div_add_div _ _ (w765690 ht hb) (w765690 ht hb')]
    simp only [map_add, map_mul]; ring
/- 次数受限的有理函数之积仍满足次数限制。 -/
theorem BoundedRatio.mul {t x y : K} (hx : BoundedRatio k t x) (hy : BoundedRatio k t y) : BoundedRatio k t (x * y) := by
  obtain ⟨a, b, hb, hab, rfl⟩ := hx
  obtain ⟨a', b', hb', hab', rfl⟩ := hy
  refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, by rw [map_mul, map_mul, div_mul_div_comm]⟩
  rw [natDegree_mul hb hb']; exact natDegree_mul_le.trans (by omega)
/- 使用参数的逆幂消去多项式在无穷处的极点。 -/
theorem boundedOfDegree (t : K) {p : k[X]} {e : ℤ} (h : (p.natDegree : ℤ) ≤ e) :
    BoundedRatio k t (aeval t p * t ^ (-e)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ e)
  refine ⟨p, X ^ n, pow_ne_zero _ X_ne_zero, by rw [natDegree_X_pow]; omega, ?_⟩
  rw [zpow_neg, zpow_natCast, map_pow, aeval_X, div_eq_mul_inv]
/- 参数的非正次幂在无穷处正则。 -/
theorem boundedPower (t : K) {e : ℤ} (h : e ≤ 0) : BoundedRatio k t (t ^ e) := by
  simpa using boundedOfDegree (k := k) t (p := 1) (e := -e)
    (by simp only [natDegree_one, Nat.cast_zero]; omega)
/- 由乘以逆幂后在无穷处正则推出分子次数上界。 -/
theorem degreeOfBounded {t : K} (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) {e : ℤ}
    (h : BoundedRatio k t (aeval t p * t ^ (-e))) : (p.natDegree : ℤ) ≤ e := by
  obtain ⟨a, b, hb, hab, he⟩ := h
  have hb' := w765690 ht hb
  have w846707 := parameterNe ht
  have key : ∀ n₁ n₂ : ℕ, p * X ^ n₂ * b = a * X ^ n₁ → (p.natDegree : ℤ) ≤ n₁ - n₂ := by
    intro n₁ n₂ hpa
    have h1 := congrArg natDegree hpa
    rw [natDegree_mul (mul_ne_zero hp (pow_ne_zero _ X_ne_zero)) hb,
      natDegree_mul hp (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at h1
    have h2 : (a * X ^ n₁).natDegree ≤ a.natDegree + n₁ :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow])
    omega
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · have := key n 0 (evalInjective ht ?_)
    · simpa using this
    rw [zpow_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he
  · have := key 0 n (evalInjective ht ?_)
    · simpa using this
    rw [neg_neg, zpow_natCast] at he
    simp only [map_mul, map_pow, aeval_X, pow_zero, mul_one]
    field_simp at he
    linear_combination he
end w712526
section Basis
variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}
/- 有限处正则元之积仍正则。 -/
theorem finiteMul {x y : K} (hx : x ∈ w848205 k K t) (hy : y ∈ w848205 k K t) : x * y ∈ w848205 k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)
/- 无穷处正则元之积仍正则。 -/
theorem infinityMul {x y : K} (hx : x ∈ w780280 k K t) (hy : y ∈ w780280 k K t) : x * y ∈ w780280 k K t :=
  fun O hO ht => mul_mem (hx O hO ht) (hy O hO ht)
/- 常数一在有限处正则。 -/
theorem oneFinite : (1 : K) ∈ w848205 k K t := fun O _ _ => one_mem O
/- 常数一在无穷处正则。 -/
theorem oneInfinite : (1 : K) ∈ w780280 k K t := fun O _ _ => one_mem O
/- 参数在有限处正则。 -/
theorem parameterFinite : t ∈ w848205 k K t := fun _ _ ht => ht
/- 同时在有限处和无穷处正则的函数是常数。 -/
theorem globallyConstant (hC : GlobalConstants) (hK : w106222 k K) {x : K} (hf : x ∈ w848205 k K t)
    (hi : x ∈ w780280 k K t) : x ∈ Set.range (algebraMap k K) :=
  hC k K hK x fun O hO => by
    by_cases ht : t ∈ O
    exacts [hf O hO ht, hi O hO ht]
omit [DecidableEq ι] in
/- 改写有限处展开，使系数直接取值于函数域。 -/
theorem finiteCoefficients (v : ι → K) (x : K) :
    (∃ p : ι → k[X], x = ∑ l, aeval t (p l) * v l) ↔
      ∃ r : ι → K, (∀ l, IsPolynomial k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨fun l => aeval t (p l), fun l => ⟨p l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose p hp using hr
    exact ⟨p, Finset.sum_congr rfl fun l _ => by rw [hp l]⟩
omit [DecidableEq ι] in
/- 改写无穷处展开，使系数直接取值于函数域。 -/
theorem infinityCoefficients (v : ι → K) (x : K) :
    (∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
      x = ∑ l, aeval t (a l) / aeval t (b l) * v l) ↔
    ∃ r : ι → K, (∀ l, BoundedRatio k t (r l)) ∧ x = ∑ l, r l * v l := by
  constructor
  · rintro ⟨a, b, hb, hab, rfl⟩; exact ⟨_, fun l => ⟨a l, b l, hb l, hab l, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    choose a b hb hab hr using hr
    exact ⟨a, b, hb, hab, Finset.sum_congr rfl fun l _ => by rw [hr l]⟩
/- 在两组向量间传递带有系数约束的展开。 -/
theorem transfer (P : K → Prop) (h0 : P 0) (w081924 : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) {v v' w : ι → K} (l₀ : ι) (hw : ∀ l, P (w l))
    (w573381 : ∀ l, v l = v' l + w l * v' l₀) {x : K} (hx : ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v l) :
    ∃ r : ι → K, (∀ l, P (r l)) ∧ x = ∑ l, r l * v' l := by
  obtain ⟨r, hr, rfl⟩ := hx
  refine ⟨fun l => r l + if l = l₀ then ∑ j, r j * w j else 0, fun l => w081924 _ _ (hr l) ?_, ?_⟩
  · split_ifs
    exacts [sumClosure P h0 w081924 _ _ fun j => hmul _ _ (hr j) (hw j), h0]
  · simp only [w573381, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]
omit [DecidableEq ι] in
/- 由参数域上的线性无关性逐项消去零和的系数。 -/
theorem independentCoefficients {ω : ι → K} (hω : LinearIndependent k⟮t⟯ ω) (g : ι → K) (hg : ∀ l, g l ∈ k⟮t⟯)
    (h : ∑ l, g l * ω l = 0) (l : ι) : g l = 0 := by
  have := Fintype.linearIndependent_iff.mp hω (fun l => ⟨g l, hg l⟩) (by simpa [smul_def] using h) l
  simpa using congrArg (fun x : k⟮t⟯ => (x : K)) this
/- 通过乘法矩阵的对角和证明迹也满足系数约束。 -/
theorem traceClosed (P : K → Prop) (h0 : P 0) (w081924 : ∀ x y, P x → P y → P (x + y))
    (hmem : ∀ r, P r → r ∈ k⟮t⟯) (b : Module.Basis ι k⟮t⟯ K) {e : ι → K} (he : ∀ i, e i ≠ 0)
    (hem : ∀ i, e i ∈ k⟮t⟯) {x : K}
    (hx : ∀ i, ∃ r : ι → K, (∀ j, P (r j)) ∧ x * (b i * e i) = ∑ j, r j * (b j * e j)) :
    P (Algebra.trace k⟮t⟯ K x) := by
  rw [Algebra.trace_eq_matrix_trace b x, Matrix.trace, coe_sum]
  refine sumClosure P h0 w081924 _ _ fun i => ?_
  obtain ⟨r, hr, hxr⟩ := hx i
  have w429416 := he i
  let g : ι → k⟮t⟯ := fun j => ⟨r j * e j / e i, div_mem (mul_mem (hmem _ (hr j)) (hem j)) (hem i)⟩
  have hsum : x * b i = b.equivFun.symm g := by
    rw [Module.Basis.equivFun_symm_apply]
    apply mul_right_cancel₀ w429416
    rw [mul_assoc, hxr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_def, smul_eq_mul]
    simp only [g]
    field_simp
  have w430188 : b.repr (x * b i) i = g i := by
    rw [← Module.Basis.equivFun_apply, hsum, LinearEquiv.apply_symm_apply]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, w430188, g]
  rw [mul_div_cancel_right₀ _ w429416]; exact hr i
variable {ω : ι → K} {d : ι → ℤ}
omit [DecidableEq ι] in
/- 用约化基的多项式坐标刻画有限处正则。 -/
theorem finiteExpansion (hω : ReducedBasis k K t ω d) (x : K) :
    x ∈ w848205 k K t ↔ ∃ r : ι → K, (∀ l, IsPolynomial k t (r l)) ∧ x = ∑ l, r l * ω l := by
  rw [hω.fin, finiteCoefficients]
omit [DecidableEq ι] in
/- 用缩放基的有界坐标刻画无穷处正则。 -/
theorem infinityExpansion (hω : ReducedBasis k K t ω d) (x : K) :
    x ∈ w780280 k K t ↔ ∃ r : ι → K, (∀ l, BoundedRatio k t (r l)) ∧ x = ∑ l, r l * (ω l * t ^ (-d l)) := by
  rw [hω.inf, infinityCoefficients]
/- 各约化基向量在有限处正则。 -/
theorem basisFinite (hω : ReducedBasis k K t ω d) (l : ι) : ω l ∈ w848205 k K t :=
  (finiteExpansion hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, by simp⟩, ⟨0, by simp⟩], by simp [ite_mul]⟩
/- 各基向量除以指定幂后在无穷处正则。 -/
theorem basisInfinity (hω : ReducedBasis k K t ω d) (l : ι) : ω l * t ^ (-d l) ∈ w780280 k K t :=
  (infinityExpansion hω _).2 ⟨fun j => if j = l then 1 else 0,
    fun j => by dsimp only; split_ifs; exacts [⟨1, 1, one_ne_zero, le_rfl, by simp⟩, BoundedRatio.aevalIff t], by simp [ite_mul]⟩
/- 次数受限的有理函数在无穷处正则。 -/
omit [DecidableEq ι] in
theorem regularOfBounded (hω : ReducedBasis k K t ω d) {r : K} (hr : BoundedRatio k t r) :
    r ∈ w780280 k K t := by
  obtain ⟨s, hs, h1⟩ := (infinityExpansion hω 1).1 oneInfinite
  refine (infinityExpansion hω r).2 ⟨fun l => r * s l, fun l => hr.mul (hs l), ?_⟩
  calc r = r * 1 := (mul_one r).symm
    _ = _ := by rw [h1, Finset.mul_sum]; simp only [mul_assoc]
/- 非正次数的基向量是非零常数且次数为零。 -/
theorem degreeZeroConstant (hC : GlobalConstants) (hK : w106222 k K) (ht : Transcendental k t)
    (hω : ReducedBasis k K t ω d) {l : ι} (hl : d l ≤ 0) :
    d l = 0 ∧ ∃ c : k, c ≠ 0 ∧ ω l = algebraMap k K c := by
  have w846707 := parameterNe ht
  have shift : ∀ e : ℤ, e ≤ 0 → t ^ e * (ω l * t ^ (-d l)) ∈ w780280 k K t := fun e he =>
    infinityMul (regularOfBounded hω (boundedPower t he)) (basisInfinity hω l)
  have hmem := shift (d l) hl
  rw [mul_left_comm, ← zpow_add₀ w846707, add_neg_cancel, zpow_zero, mul_one] at hmem
  obtain ⟨c, hc⟩ := globallyConstant hC hK (basisFinite hω l) hmem
  have w713276 := hω.indep.ne_zero l
  have hc0 : c ≠ 0 := by rintro rfl; exact w713276 (by rw [← hc, map_zero])
  refine ⟨?_, c, hc0, hc.symm⟩
  by_contra hd
  have w455385 := shift (d l + 1) (by omega)
  rw [mul_left_comm, ← zpow_add₀ w846707, show d l + 1 + -d l = 1 by ring, zpow_one] at w455385
  obtain ⟨e, he⟩ := globallyConstant hC hK (finiteMul (basisFinite hω l) parameterFinite) w455385
  have : t = algebraMap k K (e / c) := by
    rw [map_div₀, he, hc]; field_simp
  exact ht (by rw [this]; exact isAlgebraic_algebraMap _)
/- 两个非正次数基向量必有相同指标。 -/
theorem uniqueConstant (hC : GlobalConstants) (hK : w106222 k K) (ht : Transcendental k t)
    (hω : ReducedBasis k K t ω d) {l₁ l₂ : ι} (h₁ : d l₁ ≤ 0) (h₂ : d l₂ ≤ 0) : l₁ = l₂ := by
  by_contra w713276
  obtain ⟨-, c₁, hc₁, e₁⟩ := degreeZeroConstant hC hK ht hω h₁
  obtain ⟨-, c₂, hc₂, e₂⟩ := degreeZeroConstant hC hK ht hω h₂
  have := independentCoefficients hω.indep
    (fun l => (if l = l₁ then algebraMap k K c₂ else 0) + (if l = l₂ then -algebraMap k K c₁ else 0))
    (fun l => add_mem (by split_ifs; exacts [IntermediateField.algebraMap_mem _ _, zero_mem _])
      (by split_ifs; exacts [neg_mem (IntermediateField.algebraMap_mem _ _), zero_mem _]))
    (by simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, e₁, e₂]; ring) l₁
  simp [w713276] at this
  exact hc₂ this
/- 在常数一的展开中找出非正次数的基向量。 -/
omit [DecidableEq ι] in
theorem existsConstant (ht : Transcendental k t) (hω : ReducedBasis k K t ω d) : ∃ l, d l ≤ 0 := by
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  obtain ⟨r, hr, h1⟩ := (finiteExpansion hω 1).1 oneFinite
  obtain ⟨s, hs, w860464⟩ := (infinityExpansion hω 1).1 oneInfinite
  have hg := independentCoefficients hω.indep (fun l => r l - s l * t ^ (-d l))
    (fun l => sub_mem (hr l).memParameter (mul_mem (hs l).memParameter (powerMemParameter t _))) (by
      show ∑ l, (r l - s l * t ^ (-d l)) * ω l = 0
      have : ∑ l, (r l - s l * t ^ (-d l)) * ω l = (∑ l, r l * ω l) - ∑ l, s l * (ω l * t ^ (-d l)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, ← h1, ← w860464, sub_self])
  have hr0 : ∀ l, r l = 0 := by
    intro l
    obtain ⟨p, hp⟩ := hr l
    by_contra w713276
    have hp0 : p ≠ 0 := by rintro rfl; exact w713276 (by simp [hp])
    have hb : BoundedRatio k t (aeval t p * t ^ (-(-d l))) := by
      rw [neg_neg, ← hp, sub_eq_zero.mp (hg l), mul_assoc, ← zpow_add₀ (parameterNe ht),
        neg_add_cancel, zpow_zero, mul_one]
      exact hs l
    have := degreeOfBounded ht hp0 hb
    have := hneg l
    omega
  exact one_ne_zero (h1.trans (by simp [hr0]))
/- 调整约化基，选定常数向量并消去其余向量的迹。 -/
theorem normalizeBasis [CharZero k] (hC : GlobalConstants) (hK : w106222 k K) (ht : Transcendental k t)
    (hω : ReducedBasis k K t ω d) : ∃ (ω' : ι → K) (l₀ : ι), NormalizedBasis k K t ω' d l₀ := by
  have w846707 := parameterNe ht
  obtain ⟨l₀, hl₀⟩ := existsConstant ht hω
  obtain ⟨hd₀, c, hc, hωc⟩ := degreeZeroConstant hC hK ht hω hl₀
  have hpos : ∀ l, l ≠ l₀ → 0 < d l := fun l hl => by
    by_contra h; exact hl (uniqueConstant hC hK ht hω (by omega) hl₀)
  have w201631 : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = l₀
    · rw [hl, hd₀]
    · exact (hpos l hl).le
  let b := Module.Basis.mk hω.indep hω.span.ge
  have := Module.Free.of_basis b
  have w592256 : ∀ l, ∃ q : k[X], (Algebra.trace k⟮t⟯ K (ω l) : K) = aeval t q ∧ (q.natDegree : ℤ) ≤ d l := by
    intro l
    obtain ⟨q, hq⟩ : IsPolynomial k t (Algebra.trace k⟮t⟯ K (ω l)) := by
      refine traceClosed (IsPolynomial k t) (IsPolynomial.aevalIff t) (fun _ _ => IsPolynomial.add) (fun _ h => h.memParameter) b
        (e := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_mem _) fun i => ?_
      obtain ⟨r, hr, hx⟩ := (finiteExpansion hω _).1 (finiteMul (basisFinite hω l) (basisFinite hω i))
      exact ⟨r, hr, by simpa [b] using hx⟩
    refine ⟨q, hq, ?_⟩
    by_cases w190203 : q = 0
    · simp [w190203, w201631 l]
    refine degreeOfBounded ht w190203 ?_
    have hT : ω l * t ^ (-d l) = (⟨t ^ (-d l), powerMemParameter t _⟩ : k⟮t⟯) • ω l := by
      rw [smul_def, smul_eq_mul, mul_comm]
    have := traceClosed (BoundedRatio k t) (BoundedRatio.aevalIff t) (fun _ _ => BoundedRatio.add ht)
      (fun _ h => h.memParameter) b (e := fun j => t ^ (-d j)) (fun _ => zpow_ne_zero _ w846707)
      (fun _ => powerMemParameter t _) (x := ω l * t ^ (-d l)) fun i => by
        obtain ⟨r, hr, hx⟩ := (infinityExpansion hω _).1 (infinityMul (basisInfinity hω l) (basisInfinity hω i))
        exact ⟨r, hr, by simpa [b] using hx⟩
    rw [hT, map_smul, smul_eq_mul] at this
    have e : ((⟨t ^ (-d l), powerMemParameter t _⟩ * Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) =
        t ^ (-d l) * aeval t q := by rw [← hq]; rfl
    rw [e, mul_comm] at this; exact this
  choose q hq w146431 using w592256
  have : Nonempty ι := ⟨l₀⟩
  let u : ι → k[X] := fun l => if l = l₀ then C (c - 1) else C ((Fintype.card ι : k)⁻¹) * q l
  have hud : ∀ l, ((u l).natDegree : ℤ) ≤ d l := by
    intro l
    by_cases hl : l = l₀
    · simp only [u, hl, ↓reduceIte, natDegree_C, Nat.cast_zero, hd₀, le_refl]
    · simp only [u, hl, ↓reduceIte]; exact (Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (w146431 l)
  let ω' : ι → K := fun l => ω l - aeval t (u l)
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero (algebraMap k K)).mpr hc
  have w617097 : ω' l₀ = 1 := by simp [ω', u, hωc]
  have hrel : ∀ l, ω l = ω' l + aeval t (u l) * ω' l₀ := by
    intro l; rw [w617097, mul_one]; simp [ω']
  have w881007 : ∀ l, ω' l = ω l + aeval t (C (-c⁻¹) * u l) * ω l₀ := by
    intro l; simp only [ω', hωc, map_mul, aeval_C, map_neg, map_inv₀]; field_simp; ring
  have w477261 : ⊤ ≤ Submodule.span k⟮t⟯ (Set.range ω') := by
    rw [← hω.span, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    rw [hrel l]
    refine add_mem (Submodule.subset_span ⟨l, rfl⟩) ?_
    have : aeval t (u l) * ω' l₀ = (⟨aeval t (u l), polyMemParameter t _⟩ : k⟮t⟯) • ω' l₀ := by
      rw [smul_def, smul_eq_mul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l₀, rfl⟩)
  have hindep : LinearIndependent k⟮t⟯ ω' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank w477261 (Module.finrank_eq_card_basis b).symm
  have hfin : ∀ x, x ∈ w848205 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω' l := by
    intro x
    rw [finiteCoefficients, finiteExpansion hω]
    exact ⟨transfer (IsPolynomial k t) (IsPolynomial.aevalIff t) (fun _ _ => IsPolynomial.add) (fun _ _ => IsPolynomial.mul) l₀
        (fun l => ⟨u l, rfl⟩) hrel,
      transfer (IsPolynomial k t) (IsPolynomial.aevalIff t) (fun _ _ => IsPolynomial.add) (fun _ _ => IsPolynomial.mul) l₀
        (fun l => ⟨_, rfl⟩) w881007⟩
  have hinf : ∀ x, x ∈ w780280 k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧
      (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧ x = ∑ l, aeval t (a l) / aeval t (b l) * (ω' l * t ^ (-d l)) := by
    intro x
    rw [infinityCoefficients, infinityExpansion hω]
    constructor
    · refine transfer (BoundedRatio k t) (BoundedRatio.aevalIff t) (fun _ _ => BoundedRatio.add ht) (fun _ _ => BoundedRatio.mul)
        l₀ (w := fun l => aeval t (u l) * t ^ (-d l)) (fun l => boundedOfDegree t (hud l)) fun l => ?_
      rw [hrel l, hd₀, w617097, neg_zero, zpow_zero]; ring
    · refine transfer (BoundedRatio k t) (BoundedRatio.aevalIff t) (fun _ _ => BoundedRatio.add ht) (fun _ _ => BoundedRatio.mul)
        l₀ (w := fun l => aeval t (C (-c⁻¹) * u l) * t ^ (-d l))
        (fun l => boundedOfDegree t ((Int.ofNat_le.mpr (natDegree_C_mul_le _ _)).trans (hud l)))
        fun l => ?_
      rw [w881007 l, hd₀, neg_zero, zpow_zero]; ring
  refine ⟨ω', l₀, ⟨⟨hindep, top_le_iff.mp w477261, hfin, hinf⟩, w617097, hd₀, hpos, fun l hl => ?_⟩⟩
  have hn : ((Fintype.card ι : ℕ) : k⟮t⟯) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap k⟮t⟯ K) h
    rw [map_natCast, map_zero] at h'
    have : ((Fintype.card ι : ℕ) : k) = 0 := (algebraMap k K).injective (by rw [map_natCast, map_zero]; exact h')
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp this)
  have hu : aeval t (u l) = algebraMap k⟮t⟯ K (Algebra.trace k⟮t⟯ K (ω l) / (Fintype.card ι : k⟮t⟯)) := by
    rw [map_div₀, map_natCast, IntermediateField.algebraMap_apply, hq l]
    simp only [u, hl, ↓reduceIte, map_mul, aeval_C, map_inv₀, map_natCast]
    ring
  show Algebra.trace k⟮t⟯ K (ω l - aeval t (u l)) = 0
  rw [hu, map_sub, Algebra.trace_algebraMap, Module.finrank_eq_card_basis b, nsmul_eq_mul,
    mul_div_cancel₀ _ hn, sub_self]
end Basis
end NormalizeBasis
open NormalizeBasis in
/- 由约化基的存在性得到归一化基的存在性。 -/
theorem normalizedBasis : NormalizeBasis := by
  intro hC k K _ _ _ _ hK t ht m ω d hω
  obtain ⟨ω', l₀, h⟩ := normalizeBasis hC hK ht hω
  exact ⟨ω', d, l₀, h⟩
end Arithmetic.FunctionFields
end
end

/- P.M17648 · CurveFunctionFields.ClosedIsIntegral -/
section
noncomputable section
namespace Arithmetic.FunctionFields
namespace GlobalConstants
/- 用所有含常数的赋值环的交判定整性。 -/
theorem integralOfAllValuations {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : ∀ O : ValuationSubring K, w358831 k K O → x ∈ O) : IsIntegral k x := by
  by_contra hxR
  have hx' : x ∉ (integralClosure k K).toSubring := hxR
  obtain ⟨V, w410659, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (hx V fun c => w410659 (isIntegral_algebraMap (x := c)))
end GlobalConstants
/- 在常数域相对代数闭的假设下证明处处正则的函数为常数。 -/
theorem constantCriterion : GlobalConstants := by
  intro k K _ _ _ hK x hx
  exact hK.closed x (GlobalConstants.integralOfAllValuations hx).isAlgebraic
end Arithmetic.FunctionFields
end
end

/- P.M09985 · CurveFunctionFields.CorollariesCurves -/
section
noncomputable section
namespace Corollaries.Curves
open Polynomial hiding map_ne_zero
open IntermediateField Arithmetic.FunctionFields Arithmetic.FunctionFields.NormalizeBasis
namespace w861408
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 经指标等价重排归一化基。 -/
theorem reindexBasis {ι κ : Type} [Fintype ι] [Fintype κ] {t : K} {ω : ι → K} {d : ι → ℤ} {l₀ : ι}
    (h : NormalizedBasis k K t ω d l₀) (e : κ ≃ ι) : NormalizedBasis k K t (ω ∘ e) (d ∘ e) (e.symm l₀) where
  indep := h.indep.comp e e.injective
  span := by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, h.span]
  fin x := by
    rw [h.fin]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e, (e.sum_comp fun l => aeval t (p l) * ω l).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p ∘ e.symm, by rw [← e.sum_comp]; simp⟩
  inf x := by
    rw [h.inf]
    constructor
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e, b ∘ e, fun l => hb _, fun l => hab _,
        (e.sum_comp fun l => aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))).symm⟩
    · rintro ⟨a, b, hb, hab, rfl⟩
      exact ⟨a ∘ e.symm, b ∘ e.symm, fun l => hb _, fun l => hab _, by rw [← e.sum_comp]; simp⟩
  one := by simp [h.one]
  zero := by simp [h.zero]
  pos l hl := h.pos _ fun h' => hl (by rw [← h', e.symm_apply_apply])
  trace_zero l hl := h.trace_zero _ fun h' => hl (by rw [← h', e.symm_apply_apply])
/- 对逆参数的多项式统一消去负幂。 -/
theorem clearLaurentPowers {t : K} (ht : t ≠ 0) {a : K} (ha : a ∈ Algebra.adjoin k ({t⁻¹} : Set K)) :
    ∃ M : ℕ, ∀ n, M ≤ n → t ^ n * a ∈ Algebra.adjoin k ({t} : Set K) := by
  have htm : t ∈ Algebra.adjoin k ({t} : Set K) := Algebra.subset_adjoin rfl
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    exact pow_mem htm _
  | algebraMap c => exact ⟨0, fun n _ => mul_mem (pow_mem htm _) (Subalgebra.algebraMap_mem _ c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨max M N, fun n hn => by
      rw [mul_add]; exact add_mem (hM n (le_of_max_le_left hn)) (hN n (le_of_max_le_right hn))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    refine ⟨M + N, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : t ^ (M + N + j) * (x * y) = t ^ M * x * (t ^ (N + j) * y) := by ring
    rw [e]
    exact mul_mem (hM M le_rfl) (hN _ (by omega))
/- 通过放大整方程消去系数中的负幂。 -/
theorem clearIntegralElement {t : K} (ht : t ≠ 0) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ N : ℕ, IsIntegral (Algebra.adjoin k ({t} : Set K)) (t ^ N * f) := by
  obtain ⟨p, hp, hpf⟩ := hf
  choose M hM using fun i => clearLaurentPowers (k := k) ht (p.coeff i).2
  have hMN : ∀ i ≤ p.natDegree, M i ≤ ∑ j ∈ Finset.range (p.natDegree + 1), M j := fun i hi =>
    Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set N := ∑ j ∈ Finset.range (p.natDegree + 1), M j
  have w795580 : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).natDegree = p.natDegree :=
    hp.natDegree_map _
  have hlift : (p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K)).scaleRoots (t ^ N) ∈
      lifts (algebraMap (Algebra.adjoin k ({t} : Set K)) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, w795580, coeff_map]
    have hmem : algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K (p.coeff i) * (t ^ N) ^ (p.natDegree - i) ∈
        Algebra.adjoin k ({t} : Set K) := by
      rcases lt_trichotomy i p.natDegree with hi | rfl | hi
      · rw [mul_comm, ← pow_mul]
        exact hM i _ (le_trans (hMN i hi.le) (Nat.le_mul_of_pos_right _ (by omega)))
      · simp [hp.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q, w157193, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 (hp.map _))
  refine ⟨N, q, hqm, ?_⟩
  have key := scaleRoots_eval₂_mul (p := p.map (algebraMap (Algebra.adjoin k ({t⁻¹} : Set K)) K))
    (RingHom.id K) f (t ^ N)
  simp only [RingHom.id_apply, eval₂_id, eval_map, hpf, mul_zero] at key
  rw [eval₂_eq_eval_map, w157193]
  exact key
/- 逆参数在有限处整的元素在原参数的无穷处正则。 -/
theorem inverseChartRegular {t x : K} (hx : x ∈ w848205 k K t⁻¹) : x ∈ w780280 k K t :=
  fun O hO ht => hx O hO ((O.mem_or_inv_mem t).resolve_left ht)
/- 用无穷处正则性限制乘法表各系数的次数。 -/
theorem multiplicationDegree {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : ReducedBasis k K t ω d) {l l' a : ι} {p : ι → k[X]} (hp : ω l * ω l' = ∑ j, aeval t (p j) * ω j)
    (hpa : p a ≠ 0) : ((p a).natDegree : ℤ) ≤ d l + d l' - d a := by
  classical
  have w846707 : t ≠ 0 := parameterNe ht
  obtain ⟨r, hr, hrx⟩ := (infinityExpansion h _).1 (infinityMul (basisInfinity h l) (basisInfinity h l'))
  have hx : ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ∑ j, aeval t (p j) * t ^ (-(d l + d l')) * ω j := by
    rw [show ω l * t ^ (-d l) * (ω l' * t ^ (-d l')) = ω l * ω l' * t ^ (-(d l + d l')) by
      rw [neg_add, zpow_add₀ w846707]; ring, hp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc := independentCoefficients h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(d l + d l')))
    (fun j => sub_mem (mul_mem (hr j).memParameter (powerMemParameter (k := k) t _))
      (mul_mem (polyMemParameter t _) (powerMemParameter (k := k) t _))) (by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hx, sub_eq_zero, hrx]
      exact Finset.sum_congr rfl fun j _ => by ring) a
  rw [sub_eq_zero] at hc
  have key : aeval t (p a) * t ^ (-(d l + d l' - d a)) = r a := by
    rw [show -(d l + d l' - d a) = -(d l + d l') + d a by ring, zpow_add₀ w846707, ← mul_assoc, ← hc, mul_assoc,
      ← zpow_add₀ w846707, neg_add_cancel, zpow_zero, mul_one]
  exact degreeOfBounded ht hpa (by rw [key]; exact hr a)
/- 把逆参数仿射图上的整元用缩放后的基展开。 -/
theorem expandInverseChart {ι : Type} [Fintype ι] {t : K} (ht : Transcendental k t) {ω : ι → K} {d : ι → ℤ}
    (h : ReducedBasis k K t ω d) (hd : ∀ l, 0 ≤ d l) {f : K}
    (hf : IsIntegral (Algebra.adjoin k ({t⁻¹} : Set K)) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ (d l).toNat) := by
  classical
  have w846707 : t ≠ 0 := parameterNe ht
  obtain ⟨N, hN⟩ := clearIntegralElement w846707 hf
  obtain ⟨p, hp⟩ := (h.fin _).1 ((affineIntegrality k K t _).2 hN)
  obtain ⟨r, hr, hrf⟩ := (infinityExpansion h f).1 (inverseChartRegular ((affineIntegrality k K t⁻¹ f).2 hf))
  have hfp : f = ∑ l, aeval t (p l) * t ^ (-(N : ℤ)) * ω l := by
    apply mul_left_cancel₀ (pow_ne_zero N w846707)
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [zpow_neg, zpow_natCast]
    field_simp
  have w795580 : ∀ l, p l ≠ 0 → (p l).natDegree + (d l).toNat ≤ N := fun l hl => by
    have hc := independentCoefficients h.indep (fun j => r j * t ^ (-d j) - aeval t (p j) * t ^ (-(N : ℤ)))
      (fun j => sub_mem (mul_mem (hr j).memParameter (powerMemParameter (k := k) t _))
        (mul_mem (polyMemParameter t _) (powerMemParameter (k := k) t _))) (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hfp, sub_eq_zero]
        conv_rhs => rw [hrf]
        exact Finset.sum_congr rfl fun j _ => by ring) l
    rw [sub_eq_zero] at hc
    have key : aeval t (p l) * t ^ (-((N : ℤ) - d l)) = r l := by
      rw [show -((N : ℤ) - d l) = -(N : ℤ) + d l by ring, zpow_add₀ w846707, ← mul_assoc, ← hc, mul_assoc,
        ← zpow_add₀ w846707, neg_add_cancel, zpow_zero, mul_one]
    have := degreeOfBounded ht hl (by rw [key]; exact hr l)
    have := hd l
    omega
  refine ⟨fun l => reflect (N - (d l).toNat) (p l), ?_⟩
  rw [hfp]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : p l = 0
  · simp [hl]
  dsimp only
  have hle := w795580 l hl
  obtain ⟨M, hM⟩ : ∃ M, N = M + (d l).toNat := ⟨N - (d l).toNat, by omega⟩
  rw [show N - (d l).toNat = M by omega, zpow_neg, zpow_natCast, hM, pow_add,
    ← InfinityBasis.reflectEval w846707 (by omega : (p l).natDegree ≤ M)]
  have := pow_ne_zero M w846707
  have := pow_ne_zero (d l).toNat w846707
  field_simp
/- 由迹配对的非退化性构造迹对偶基。 -/
theorem traceDual [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι] {t : K}
    (B : Module.Basis ι k⟮t⟯ K) :
    ∃ δ : ι → K, ∀ l l', Algebra.trace k⟮t⟯ K (B l * δ l') = if l = l' then 1 else 0 := by
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : FiniteDimensional k⟮t⟯ K := Module.Finite.of_basis B
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  refine ⟨fun l => (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) B l, fun l l' => ?_⟩
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k⟮t⟯ K) B l' l
  rw [Algebra.traceForm_apply, mul_comm] at this
  exact this
/- 延拓参数域上的导子，使参数的导数为一。 -/
theorem normalizedDerivation [CharZero k] (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    ∃ D : Derivation k K K, D t = 1 := by
  have h0 := (differentialLine k K hK t ht).1
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K Ω[K⁄k], φ (KaehlerDifferential.D k K t) ≠ 0 := by
    by_contra hc
    exact h0 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => not_not.1 fun h => hc ⟨φ, h⟩)
  refine ⟨((φ (KaehlerDifferential.D k K t))⁻¹ • φ).compDer (KaehlerDifferential.D k K), ?_⟩
  simp [hφ]
/- 把逆参数处展开改写成归一化整基形式。 -/
theorem inverseIntegralBasis [CharZero k] (hK : w106222 k K) {t : K} (ht : Transcendental k t) {m : ℕ}
    {ω : Fin (m + 1) → K} {d : Fin (m + 1) → ℤ} (h : NormalizedBasis k K t ω d 0) :
    ∃ 𝓑 : Corollaries.Curves.v354052 k K, 𝓑.t = t ∧
      (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
        ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l) := by
  have hd : ∀ l, 0 ≤ d l := fun l => by
    by_cases hl : l = 0
    · rw [hl, h.zero]
    · exact (h.pos l hl).le
  let B : Module.Basis (Fin (m + 1)) k⟮t⟯ K := .mk h.indep h.span.ge
  have hB : ∀ l, B l = ω l := fun l => Module.Basis.mk_apply _ _ _
  choose table htable using fun l l' => (h.fin (ω l * ω l')).1
    (finiteMul (basisFinite h.toReducedBasis l) (basisFinite h.toReducedBasis l'))
  obtain ⟨δ, hδ⟩ := traceDual B
  obtain ⟨D, hD⟩ := normalizedDerivation hK ht
  refine ⟨{
      t := t
      transcendental := ht
      m := m
      ω := B
      d := fun l => (d l).toNat
      w692732 := by rw [hB, h.one]
      d_zero := by simp [h.zero]
      d_pos := fun l hl => by have := h.pos l hl; omega
      w412264 := fun l hl => by rw [hB]; exact h.trace_zero l hl
      table := table
      mul_eq := fun l l' => by simp only [hB]; exact htable l l'
      w495396 := fun l l' a ha => by
        have := multiplicationDegree ht h.toReducedBasis (htable l l') ha
        have := hd l
        have := hd l'
        have := hd a
        omega
      dual := δ
      w075722 := hδ
      D := D
      w308399 := hD }, rfl, ?_, ?_⟩
  · intro f hf
    simp only [hB]
    exact (h.fin f).1 ((affineIntegrality k K t f).2 hf)
  · intro f hf
    simp only [hB]
    exact expandInverseChart ht h.toReducedBasis hd hf
end w861408
/- 组合归一化整基、乘法表、导子与迹对偶基，证明两张图上所需的展开定理。 -/
theorem w165410 : Corollaries.Curves.w861408 := by
  intro k K _ _ _ _ hK t ht
  have w345919 : w106222 k K := curveFieldOfFinite k K hK
  obtain ⟨n, e, he, w162504, hef⟩ := finiteBasis k K w345919 t ht
  obtain ⟨n', f, hf, w596599, hfi⟩ := infinityBasis k K w345919 t ht
  obtain rfl : n' = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk he w162504.ge)
    have h2 := Module.finrank_eq_card_basis (Module.Basis.mk hf w596599.ge)
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨ω, d, hω⟩ := reducedBasis rationalMatrixSplit k K w345919 t ht n' e f he w162504 hef hf w596599 hfi
  obtain ⟨ω', d', l₀, hN⟩ := normalizedBasis constantCriterion k K w345919 t ht n' ω d hω
  obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := l₀.pos; omega⟩
  have h0 := w861408.reindexBasis hN (Equiv.swap 0 l₀)
  rw [Equiv.symm_swap, Equiv.swap_apply_right] at h0
  exact w861408.inverseIntegralBasis w345919 ht h0
end Corollaries.Curves
end
end

