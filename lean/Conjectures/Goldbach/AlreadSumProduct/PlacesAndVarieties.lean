import Conjectures.Goldbach.AlreadSumProduct.AbcStatementSettings

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 研究数域上的点及其各位的局部方程。用导子基写出微分及其行列式。 -/

/- P.M22139 -/
section
namespace Arithmetic.V.SchemeSetting
open AlgebraicGeometry NumberField Module MvPolynomial SchemeToBaseSpecToBaseData
/-- 要求存在 θ 使 θ ≠ 0。 -/ def NumFieldIntermediateField_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤
/-- 规定左端为 ⊤。 -/ def NumFieldIntermediateField_21 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.isHomogEqEval_2 θ)) = ⊤
/-- 规定 Module.rank V.K Ω[V.K⁄k] = V.dim。 -/ def RankDimCond_2 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k), Module.rank V.K Ω[V.K⁄k] = V.dim
/-- 规定非空性。 -/ def NumFieldCharZeroCond_9 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))
/-- 要求存在满足所列约束的 E。 -/ def NumFieldCharZeroCond : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ evalEqPoly : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, ExteriorPowerMultiCond evalEqPoly E ∧ Function.Injective E
/-- 规定含商的等式。 -/ def NumFieldIntermediateField_20 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.isHomogEqEval_2 θ i / V.isHomogEqEval_2 θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)
/-- 要求存在满足所列约束的 x。 -/ def PrimeSpectrumAdjoinCond : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.chartA b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      RegAt x y
/-- 要求存在满足所列约束的 x。 -/ def NumFieldIdealSheafDataCond_16 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (d : V.ModelMvPolyDualIsHomog D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.abcStatementPair.chartA j)),
    ∃ x ∈ (V.chartA ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.abcStatementPair.ChartAsIdealCond j q y ↔ RegAt x y
/-- 规定条件 NumFieldIdealSheafDataCond_16。 -/ def ArithSchemeSettingCond_21 : Prop := NumFieldIntermediateField_20 → PrimeSpectrumAdjoinCond → NumFieldIdealSheafDataCond_16
/-- 要求存在 x' 使 x ⤳ x'。 -/ def OpensIsClosedCond : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)
/-- 要求存在满足所列约束的 b。 -/ def DimPresheafCond_2 : Prop :=
  ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))
/-- 要求存在满足所列约束的 h。 -/ def NumFieldIsClosedCond_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    IsRegularParameterSystem (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))
/-- 要求存在满足所列约束的 s。 -/ def KaehlerDifferentialAlgebraMap : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))
/-- 要求存在满足所列约束的 h。 -/ def NumFieldIsClosedCond_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    IsRegularParameterSystem (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.PresheafStalkCond_2 x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))
/-- 规定条件 NumFieldIsClosedCond_3。 -/ def ArithSchemeSettingCond_20 : Prop :=
  DimPresheafCond_2 → NumFieldIsClosedCond_2 → KaehlerDifferentialAlgebraMap → NumFieldIsClosedCond_3
/-- 要求存在 T 等，使所列约束同时成立。 -/ def NumFieldIdealSheafDataCond_24 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.ChartAffineOpensCond D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.chartA b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, RegAt x (c τ)) ∧ (∀ τ i, V.RegAtSupportCond D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))
/-- 规定条件 NumFieldIdealSheafDataCond_24。 -/ def ArithSchemeSettingCond_26 : Prop := NumFieldIsClosedCond_3 → NumFieldIdealSheafDataCond_24
/-- 规定 AevalCondMatrixDetCond 的适用条件。 -/ def NumFieldIdealSheafDataCond_7 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (d : V.ModelMvPolyDualIsHomog D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), ExteriorPowerMultiCond d.evalEqPoly E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.ChartAffineOpensCond D a ω →
    d.abcStatementPair.AevalCondMatrixDetCond 1 a (E ω)
/-- 规定条件 NumFieldIdealSheafDataCond_7。 -/ def ArithSchemeSettingCond_16 : Prop :=
  NumFieldIdealSheafDataCond_16 → OpensIsClosedCond → NumFieldIdealSheafDataCond_24 → NumFieldIdealSheafDataCond_7
/-- 要求存在 G 等，使所列约束同时成立。 -/ def NumFieldIdealSheafDataCond_10 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.AevalEqMatrixDependent D G ∧
      ∀ b, x ∈ (V.chartA b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))
/-- 要求存在 N 等，使所列约束同时成立。 -/ def NumFieldIdealSheafDataCond_14 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.AevalEqMatrixDependent D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.SupportChartCond θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (isLtAlgebraMap V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))
/-- 要求存在 r 等，使所列约束同时成立。 -/ def NumFieldIdealSheafDataCond_17 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.SupportChartCond θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.SupportChartCond θ D G → G ∈ Ideal.span (Set.range g)
/-- 规定非空性。 -/ def NumFieldIdealSheafDataCond_12 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → Nonempty (V.ModelMvPolyDualIsHomog D)
/-- 规定条件 NumFieldIdealSheafDataCond_12。 -/ def ArithSchemeSettingCond_30 : Prop :=
  NumFieldIntermediateField_5 → NumFieldIntermediateField_21 → RankDimCond_2 → NumFieldCharZeroCond_9 →
    NumFieldIdealSheafDataCond_10 → NumFieldIdealSheafDataCond_14 → NumFieldIdealSheafDataCond_17 → NumFieldIdealSheafDataCond_12
/-- 要求存在满足条件的实数 C。 -/ def NumFieldIdealSheafDataCond_22 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (d : V.ModelMvPolyDualIsHomog D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.AevalEqMatrixDependent D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.abcStatementPair.heightOneSpectrumVal (isLtAlgebraMap V.M d.θ y) ≤
        V.heightOneSpectrumLog D y + C
/-- 规定条件 NumFieldIdealSheafDataCond_22。 -/ def ArithSchemeSettingCond_31 : Prop := NumFieldIdealSheafDataCond_14 → NumFieldIdealSheafDataCond_22
/-- 要求存在 G 等，使所列约束同时成立。 -/ def NumFieldIdealSheafDataCond_4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → PresheafStalkCond P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.AevalEqMatrixDependent D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0
/-- 规定条件 NumFieldIdealSheafDataCond_4。 -/ def ArithSchemeSettingCond_29 : Prop := NumFieldIdealSheafDataCond_10 → NumFieldIdealSheafDataCond_4
/-- 要求存在 V 使 V.dim = 1。 -/ def DimPointCond : Prop :=
  ∃ V : SchemeToBaseSpecToBaseData ℚ, V.dim = 1 ∧ Nonempty (V.PtA ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.ChartAffineOpensCond ⊤ 2 ω
/-- 要求存在满足条件的实数 C。 -/ def NumFieldHeightCond_9 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (isLtAlgebraMap M θ y) ≤ Height.logHeight y + C * finrank k F
/-- 要求存在 Z 使 Z ≠ ⊤。 -/ def NumFieldSubalgebraCond_21 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, RegAt x a
/-- 要求存在满足所列约束的 φ。 -/ def NumFieldSubalgebraCond_14 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F),
    (∀ a ∈ A, RegAt P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)
/-- 要求存在 Z 等，使所列约束同时成立。 -/ def NumFieldIdealSheafDataCond_19 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (d : V.ModelMvPolyDualIsHomog D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.ChartAffineOpensCond D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.PtA F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), PresheafStalkCond P V.coord y → PresheafStalkCond P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.abcStatementPair.heightOneSpectrumVal (isLtAlgebraMap V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (isLtAlgebraMap V.M d.θ y) / finrank k F) + C
/-- 规定条件 NumFieldIdealSheafDataCond_19。 -/ def AbcStatementCond_4 : Prop :=
  RankDimCond_2 → NumFieldCharZeroCond → NumFieldIdealSheafDataCond_7 → NumFieldSubalgebraCond_21 →
    NumFieldSubalgebraCond_14 → AbcStatement.PairCond_3 → NumFieldIdealSheafDataCond_19
end Arithmetic.V.SchemeSetting
end

/- P.M60355 -/
section
namespace Arithmetic.V.SchemeSetting
open Module Polynomial
variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]
/-- 证明 δ (algebraMap k K c) = 0。 -/ private theorem algebraMapEqZero_5 (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : (minpoly ℚ c).Separable := Algebra.IsSeparable.isSeparable ℚ c
  have h0 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h1 := congrArg δ h0
  rw [Derivation.map_aeval, map_zero] at h1
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [Polynomial.aeval_algebraMap_apply]
    exact (map_ne_zero (algebraMap k K)).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  exact (smul_eq_zero.1 h1).resolve_left h2
/-- 用结构映射定义 derivationAux_43。 -/ private noncomputable def derivationAux_43 (δ : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun c x => by
        simp [Algebra.smul_def, algebraMapEqZero_5] }
    fun a b => δ.leibniz a b
/-- 给出导子的计算规则。 -/ private noncomputable def derivationLiftKaehlerDifferential_2 (δ : Derivation ℚ K K) : Ω[K⁄k] →ₗ[K] K :=
  (derivationAux_43 δ).liftKaehlerDifferential
/-- 化简左端为 δ v。 -/ private theorem kaehlerDifferentialDerivation_2 (δ : Derivation ℚ K K) (v : K) :
    derivationLiftKaehlerDifferential_2 (k := k) δ (KaehlerDifferential.D k K v) = δ v := by
  simp [derivationLiftKaehlerDifferential_2, derivationAux_43]
/-- 给出 φ 的等价表达式。 -/ private theorem reprEq_29 {n : ℕ} (evalEqPoly : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Ω[K⁄k] →ₗ[K] K) :
    φ = ∑ j, evalEqPoly.repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ) j •
      derivationLiftKaehlerDifferential_2 (evalEqPoly j) := by
  apply Derivation.liftKaehlerDifferential_unique
  ext v
  have h := congrArg (fun d : Derivation ℚ K K => Derivation.coeFnAddMonoidHom d v)
    (evalEqPoly.sum_repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ))
  simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, Function.comp_apply, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, kaehlerDifferentialDerivation_2, smul_eq_mul]
  rw [h]
  rfl
/-- 证明单射性。 -/ private theorem injectiveGt_32 {n : ℕ}
    (evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (LinearMap.pi fun j => derivationLiftKaehlerDifferential_2 (k := k) (evalEqPoly j)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  rw [LinearMap.mem_ker] at hω
  refine (Module.forall_dual_apply_eq_zero_iff K ω).1 fun φ => ?_
  have hj : ∀ j, derivationLiftKaehlerDifferential_2 (evalEqPoly j) ω = 0 := fun j => by simpa using congrFun hω j
  rw [reprEq_29 evalEqPoly φ]
  simp [hj]
/-- 用导子定义 matrixDetRowAlternating_2。 -/ private noncomputable def matrixDetRowAlternating_2 {n : ℕ} (evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)) :
    Ω[K⁄k] [⋀^Fin n]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).compLinearMap
    (LinearMap.pi fun j => derivationLiftKaehlerDifferential_2 (evalEqPoly j))
/-- 给出 matrixDetRowAlternating_2 的计算公式。 -/ private theorem matrixEq_1263 {n : ℕ} (evalEqPoly : Basis (Fin n) K (Derivation ℚ K K))
    (ω : Fin n → Ω[K⁄k]) :
    matrixDetRowAlternating_2 evalEqPoly ω = (Matrix.of fun i j => derivationLiftKaehlerDifferential_2 (evalEqPoly j) (ω i)).det :=
  rfl
/-- 证明条件 NumFieldCharZeroCond。 -/ theorem exteriorPowerAlternatingMapLinear : NumFieldCharZeroCond := by
  intro k K _ _ _ _ _ n hn evalEqPoly
  refine ⟨exteriorPower.alternatingMapLinearEquiv (matrixDetRowAlternating_2 evalEqPoly), ?_, ?_⟩
  · intro v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, matrixEq_1263]
    congr 1
    ext i j
    simp [kaehlerDifferentialDerivation_2]
  · have hfin : FiniteDimensional K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
    have hrank : finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
    have hsurj : Function.Surjective
        (LinearMap.pi fun j => derivationLiftKaehlerDifferential_2 (k := k) (evalEqPoly j)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hrank, Module.finrank_fin_fun])).1 (injectiveGt_32 evalEqPoly)
    choose e he using fun i : Fin n => hsurj (Pi.single i 1)
    set E := exteriorPower.alternatingMapLinearEquiv (matrixDetRowAlternating_2 (k := k) evalEqPoly)
    have hE : E (exteriorPower.ιMulti K n e) = 1 := by
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, matrixEq_1263]
      have hm : (Matrix.of fun i j => derivationLiftKaehlerDifferential_2 (evalEqPoly j) (e i)) = 1 := by
        ext i j
        have := congrFun (he i) j
        simp only [LinearMap.pi_apply] at this
        simp [this, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hm, Matrix.det_one]
    have hw : exteriorPower.ιMulti K n e ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hE
      exact zero_ne_one hE
    have hLogBd36 : finrank K (⋀[K]^n Ω[K⁄k]) = 1 := by
      rw [exteriorPower.finrank_eq, hrank, Nat.choose_self]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hw).1 hLogBd36 x
    rw [map_smul, hE, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]
end Arithmetic.V.SchemeSetting
end

/- P.M63490 -/
section
namespace Arithmetic.V.SchemeSetting
/-- 化简左端为 A.det • exteriorPower.ιMulti R n w。 -/ private theorem exteriorPowerEqMatrix {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    exteriorPower.ιMulti R n (fun i => ∑ l, A i l • w l) =
      A.det • exteriorPower.ιMulti R n w := by
  let f : (Fin n → R) →ₗ[R] M := ∑ l, (LinearMap.proj l).smulRight (w l)
  have hf : ∀ v, f v = ∑ l, v l • w l := fun v => by simp [f]
  let g := (exteriorPower.ιMulti R n).compLinearMap f
  have key : g = (Pi.basisFun R (Fin n)).det.smulRight (g (Pi.basisFun R (Fin n))) := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n)) fun i h => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change g (⇑(Pi.basisFun R (Fin n)) ∘ σ) =
      (Pi.basisFun R (Fin n)).det.smulRight (g (Pi.basisFun R (Fin n)))
        (⇑(Pi.basisFun R (Fin n)) ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self, -Pi.basisFun_det]
  have hb : g (Pi.basisFun R (Fin n)) = exteriorPower.ιMulti R n w := by
    simp only [g, AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    simp [hf, Pi.single_apply]
  have hA : exteriorPower.ιMulti R n (fun i => ∑ l, A i l • w l) = g (fun i => A i) := by
    simp only [g, AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    exact (hf _).symm
  rw [hA, key, AlternatingMap.smulRight_apply, hb, Pi.basisFun_det_apply]
  rfl
/-- 证明条件 KaehlerDifferentialAlgebraMap。 -/ theorem matrixDet_11 : KaehlerDifferentialAlgebraMap := by
  intro k K O _ _ _ _ _ n y hy T c a
  choose C hC using hy
  refine ⟨∑ τ, c τ * (Matrix.of fun i l => C (a τ i) l).det, ?_⟩
  have h : ∀ τ, exteriorPower.ιMulti K n
      (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
      algebraMap O K (Matrix.of fun i l => C (a τ i) l).det • exteriorPower.ιMulti K n
        (fun i => KaehlerDifferential.D k K (algebraMap O K (y i))) := by
    intro τ
    have := exteriorPowerEqMatrix (Matrix.of fun i l => algebraMap O K (C (a τ i) l))
      (fun l => KaehlerDifferential.D k K (algebraMap O K (y l)))
    simp only [Matrix.of_apply] at this
    have e : (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) = fun i =>
        ∑ l, algebraMap O K (C (a τ i) l) • KaehlerDifferential.D k K (algebraMap O K (y l)) :=
      funext fun i => hC (a τ i)
    rw [e, this, RingHom.map_det]
    rfl
  simp_rw [h, smul_smul, ← Finset.sum_smul, map_sum, map_mul]
end Arithmetic.V.SchemeSetting
end

/- P.M84208 -/
section
namespace Arithmetic.V.SchemeSetting
open Polynomial
variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]
/-- 证明 δ (algebraMap k K c) = 0。 -/ private lemma baseDerivativeZero (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : IsSeparable ℚ c := Algebra.IsSeparable.isSeparable ℚ c
  have h1 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero (algebraMap k K)).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  have h3 := congrArg δ h1
  rw [Derivation.map_aeval, map_zero] at h3
  exact (smul_eq_zero.1 h3).resolve_left h2
/-- 用导数定义 extensionDerivation。 -/ private noncomputable def extensionDerivation (δ : Derivation ℚ K K) : Derivation k K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    rw [Algebra.smul_def, δ.leibniz, baseDerivativeZero, smul_zero, add_zero]
    simp [Algebra.smul_def]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz
/-- 用导子定义 derivationAux_71。 -/ private noncomputable def derivationAux_71 : Derivation k K K ≃ₗ[K] Derivation ℚ K K where
  toFun d := d.restrictScalars ℚ
  invFun := extensionDerivation
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
/-- 证明条件 NumFieldCharZeroCond_9。 -/ theorem finiteOfRankEqNatFinrank : NumFieldCharZeroCond_9 := by
  intro k K _ _ _ _ _ n hn
  have : Module.Finite K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
  have hfin : Module.finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
  exact ⟨(Module.finBasisOfFinrankEq K Ω[K⁄k] hfin).dualBasis.map
    ((KaehlerDifferential.linearMapEquivDerivation k K).trans derivationAux_71)⟩
end Arithmetic.V.SchemeSetting
end

/- P.M99271 -/
section
namespace Arithmetic.V.SchemeSetting
open NumberField IntermediateField
/-- 证明 ℚ⟮q • α⟯ = ⊤。 -/ private lemma topEq_72 {k : Type} [Field k] [NumberField k] {α : k}
    (hα : ℚ⟮α⟯ = ⊤) {q : ℚ} (hq : q ≠ 0) : ℚ⟮q • α⟯ = ⊤ := by
  refine top_le_iff.mp (hα ▸ adjoin_simple_le_iff.mpr ?_)
  have h : α = q⁻¹ • (q • α) := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
  have hm : q⁻¹ • (q • α) ∈ ℚ⟮q • α⟯ := smul_mem _ (mem_adjoin_simple_self ℚ (q • α))
  rwa [← h] at hm
/-- 证明条件 NumFieldIntermediateField_5。 -/ theorem existsPrimitiveElementOneNeZero : NumFieldIntermediateField_5 := by
  intro k _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ k
  by_cases h0 : α = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [h0, adjoin_zero] at hα
    change ℚ⟮(1 : k)⟯ = ⊤
    rw [adjoin_one, hα]
  · obtain ⟨y, hy, hMulHeightEq⟩ := IsAlgebraic.exists_integral_multiple
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (.of_finite ℚ α))
    refine ⟨⟨y • α, hMulHeightEq⟩, ?_, ?_⟩
    · intro h
      have h' : y • α = 0 := congrArg (fun x : 𝓞 k => (x : k)) h
      exact (smul_eq_zero.mp h').elim hy h0
    · have e : (y • α : k) = (y : ℚ) • α := by rw [Int.cast_smul_eq_zsmul]
      change ℚ⟮y • α⟯ = ⊤
      rw [e]
      exact topEq_72 hα (Int.cast_ne_zero.mpr    hy)
end Arithmetic.V.SchemeSetting
end

/- P.M72878 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter Arithmetic.V.SchemeSetting
/-- 取值为 InfinitePlace F ⊕ FinitePlace F。 -/ abbrev PlaceA (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F
namespace PlaceA
variable {F : Type} [Field F] [NumberField F]
/-- 按构造子分别给出 norm 的值。 -/ def norm : PlaceA F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x
/-- 按构造子分别给出 logNorm 的值。 -/ def logNorm : PlaceA F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
/-- 用最大值定义 bound。 -/ def bound (w : PlaceA F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹
/-- 规定两组条件等价。 -/ def LiesOver {k : Type} [Field k] [NumberField k] [Algebra k F] (w : PlaceA F) (v : PlaceA k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end PlaceA
/-- 用对数定义 logDiscr_9。 -/ def logDiscr_9 (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|
/-- 规定所列各项理想条件。 -/ def IsPartOfParameters {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R
/-- 要求存在 R 等，使所列约束同时成立。 -/ def HasNormalCrossings {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsPartOfParameters z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)
/-- 汇集 X、toBase 等数据。 -/ structure Variety (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType72878 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection72878Aux1Part0 : projectionType72878 @Variety.isIntegral := @Variety.isIntegral
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection72878Aux1Part1 : projectionType72878 @Variety.isProper := @Variety.isProper
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection72878Aux1Part2 : projectionType72878 @Variety.smooth := @Variety.smooth
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection72878Aux1Part3 : projectionType72878 @Variety.algebra := @Variety.algebra
namespace Variety
variable {k : Type} [Field k] (V : Variety k)
/-- 取值为 V.X.functionField。 -/ abbrev K : Type := V.X.functionField
/-- 汇集 pt、eval 等数据。 -/ structure PtA (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c
variable {V}
/-- 用结构映射定义 valueAux。 -/ def PtA.valueAux {F : Type} [Field F] [Algebra k F] (P : V.PtA F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0
/-- 规定 f ≠ 0 ∧ RegAt x f ∧ RegAt x f⁻¹。 -/ def IsUnitAt (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ RegAt x f ∧ RegAt x f⁻¹
/-- 规定两组条件等价。 -/ def IdealMvPolyAevalEqZeroLinear (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, RegAt x f) ↔ f ∈ Algebra.adjoin k (Set.range t)
/-- 用ιMulti 定义 dim4。 -/ def dim4 (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)
/-- 要求存在 T 等，使所列约束同时成立。 -/ def PresheafStalkCond_2 (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, RegAt x (c a)) ∧
    (∀ a i, RegAt x (z a i)) ∧ ω = ∑ a, c a • dim4 (z a)
variable (V) in
/-- 汇集 eqn、locally 等数据。 -/ structure Divisor where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt y (eqn x / eqn y)
namespace Divisor
variable (D : V.Divisor)
/-- 规定条件 IsUnitAt x (f / D.eqn x)。 -/ def EqnCond_3 (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt x (f / D.eqn x)
/-- 取值为 {x | ¬ IsUnitAt x (D.eqn x)}。 -/ def supportEq_2 : Set V.X := {x | ¬ IsUnitAt x (D.eqn x)}
/-- 规定函数在给定点的正则性。 -/ def WittVectorMvPolyCond (m : ℕ) (f : V.K) : Prop := ∀ x, RegAt x (f * D.eqn x ^ m)
/-- 要求存在满足所列约束的 c。 -/ def AtTopDimCond : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.WittVectorMvPolyCond m f})
/-- 规定两组条件等价。 -/ def RegAtEqnCond (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, PresheafStalkCond_2 x (f • ω) ↔ RegAt x (f * D.eqn x)
/-- 要求存在 ω 使 D.RegAtEqnCond ω。 -/ def IsHomogEvalCond : Prop := ∃ ω, D.RegAtEqnCond ω
/-- 要求存在 h 使 algebraMap _ V.K h = D.eqn x。 -/ def IsClosedPresheafCond : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings h
end Divisor
variable (V) in
/-- 由 F 构造 LocalHeight。 -/ def LocalHeight : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PtA F → PlaceA F → ℝ
/-- 要求存在 U 等，使所列约束同时成立。 -/ def Divisor.IsWeilFunction (D : V.Divisor) (l : V.LocalHeight) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.EqnCond_3 U f ∧
    IdealMvPolyAevalEqZeroLinear U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (w : PlaceA F),
      P.pt ∈ U.1 → P.pt ∉ D.supportEq_2 → (∀ j, w.norm (P.valueAux (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.valueAux f))| ≤ Real.log (w.bound N')
namespace LocalHeight
variable (l : V.LocalHeight) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.PtA F)
/-- 取值为 (∑ᶠ w, l F P w) / finrank k F。 -/ def height : ℝ := (∑ᶠ w, l F P w) / finrank k F
variable [NumberField k] (S : Finset (PlaceA k))
/-- 用维数定义 placeFinrank。 -/ def placeFinrank : ℝ := (∑ᶠ (w : PlaceA F) (_ : ∃ v ∈ S, w.LiesOver v), l F P w) / finrank k F
/-- 用范数对数定义 heightOneSpectrumLog。 -/ def heightOneSpectrumLog : ℝ := (∑ᶠ (w : PlaceA F) (_ : ∀ v ∈ S, ¬ w.LiesOver v), min (l F P w) w.logNorm) / finrank k F
end LocalHeight
end Variety
end Arithmetic.IsComplete
end
end

/- P.M69096 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry NumberField Module IsLocalRing Arithmetic.V.SchemeSetting Variety
/-- 由 foldr 构造 foldrAux_2。 -/ def foldrAux_2 {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h
/-- 用行列式定义 arithmeticEqMvPoly。 -/ def arithmeticEqMvPoly {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det
/-- 规定所列各项赋值条件。 -/ def Dominates {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1
/-- 规定所列各项条件。 -/ def ArithCond_2 {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O
/-- 要求存在满足所列约束的 L。 -/ def LinearOrderedCommGroupWithZeroAux_2 : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (arithmeticEqMvPoly δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (arithmeticEqMvPoly δ fun m => foldrAux_2 δ (L m) h) ≠ 0 ∧
      ∏ m, v (foldrAux_2 δ (L m) h) ≤ v h * v (arithmeticEqMvPoly δ fun m => foldrAux_2 δ (L m) h)
/-- 要求存在满足条件的导子 δ。 -/ def FormallySmoothDerivationCond : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)
/-- 要求存在满足所列约束的 δ。 -/ def IdealDerivationCond : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)
/-- 要求存在 L 等，使所列约束同时成立。 -/ def IsLocalRingFlatCond : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), Dominates O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ Dominates O' ρ' ∧ O'.comap ι = O
/-- 要求存在满足所列约束的 l。 -/ def IsLocalRingDerivationCond : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (arithmeticEqMvPoly δ p) →
    IsPartOfParameters z → ∃ l : Fin r ↪ Fin n, IsUnit (arithmeticEqMvPoly (δ ∘ l) z)
/-- 要求存在满足所列约束的 u。 -/ def IsLocalRingValSubringCond : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), Dominates O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (arithmeticEqMvPoly d p) →
  ρ h ≠ 0 → HasNormalCrossings h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = foldrAux_2 d L h) ∧ ρ (arithmeticEqMvPoly d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (arithmeticEqMvPoly d u))
/-- 规定条件 IsLocalRingValSubringCond。 -/ def ArithCond_119 : Prop := LinearOrderedCommGroupWithZeroAux_2 → FormallySmoothDerivationCond → IdealDerivationCond → IsLocalRingFlatCond → IsLocalRingDerivationCond →
  IsLocalRingValSubringCond
/-- 要求存在满足所列约束的 x。 -/ def ValSubringAlgebraMapCond_7 : Prop := ∀ (k : Type) [Field k] (V : Variety k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, RegAt x f → f ∈ O
/-- 要求存在 a 等，使所列约束同时成立。 -/ def IsDomainIsFractionRingCond : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → RegAt x f → ∃ a b : V.K, (∀ y ∈ U.1, RegAt y a ∧ RegAt y b) ∧ IsUnitAt x b ∧ b * f = a
/-- 要求存在 s 等，使所列约束同时成立。 -/ def AffineOpensCond : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), IdealMvPolyAevalEqZeroLinear U t
/-- 要求存在 x 使 IsClosed ({x} : Set V.X)。 -/ def AffineOpensValSubringCond_2 : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, RegAt x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, Dominates O' (algebraMap (V.X.presheaf.stalk x) V.K)
/-- 要求存在满足所列约束的 I。 -/ def AffineOpensDimCond : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), IdealMvPolyAevalEqZeroLinear U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, RegAt x f →
      ∃ c : Fin V.dim → V.K, (∀ l, RegAt x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))
/-- 要求存在满足所列约束的 p。 -/ def NumFieldIsClosedCond : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, RegAt x f → ∃ c : Fin V.dim → V.K, (∀ l, RegAt x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))
/-- 规定 Module.rank V.K Ω[V.K⁄k] = V.dim。 -/ def RankDimCond : Prop := ∀ (k : Type) [Field k] (V : Variety k), Module.rank V.K Ω[V.K⁄k] = V.dim
/-- 要求存在 I 等，使所列约束同时成立。 -/ def NumFieldAffineOpensCond_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.Divisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → IdealMvPolyAevalEqZeroLinear U t → K.RegAtEqnCond ω → K.EqnCond_3 U κ → D.IsClosedPresheafCond →
  D.EqnCond_3 U h → ArithCond_2 O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • dim4 (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = foldrAux_2 d L h) ∧
        1 ≤ O.valuation (h * arithmeticEqMvPoly d u / ∏ i, u i)
/-- 要求存在满足所列约束的 I。 -/ def NumFieldAffineOpensCond_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.Divisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → IdealMvPolyAevalEqZeroLinear U t → K.RegAtEqnCond ω → K.EqnCond_3 U κ → ArithCond_2 O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • dim4 (t ∘ I)
/-- 规定条件 NumFieldAffineOpensCond_3。 -/ def ArithCond_248 : Prop := IsLocalRingValSubringCond → AffineOpensValSubringCond_2 → AffineOpensDimCond → NumFieldIsClosedCond → RankDimCond →
  KaehlerDifferentialAlgebraMap → NumFieldAffineOpensCond_3
/-- 规定条件 NumFieldAffineOpensCond_2。 -/ def ArithCond_233 : Prop := AffineOpensValSubringCond_2 → AffineOpensDimCond → KaehlerDifferentialAlgebraMap → NumFieldAffineOpensCond_2
/-- 规定条件 AffineOpensDimCond。 -/ def ArithCond_202 : Prop := IsDomainIsFractionRingCond → AffineOpensDimCond
end Arithmetic.IsComplete
end
end

/- P.M47823 -/
section
namespace Arithmetic.IsComplete
open NumberField Module TopologicalSpace
/-- 要求存在 Z 使 Z ≠ ⊤。 -/ def NumFieldClosedsCond : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (D : Fin p → V.Divisor),
    K.IsHomogEvalCond → A.AtTopDimCond → (∀ i, (D i).IsClosedPresheafCond) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (hXEq_3 submoduleSubfield_3 : V.LocalHeight) (logDiscr : Fin p → V.LocalHeight),
    K.IsWeilFunction hXEq_3 → A.IsWeilFunction submoduleSubfield_3 → (∀ i, (D i).IsWeilFunction (logDiscr i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.PtA F, P.pt ∉ Z →
    ∀ (T : Finset (PlaceA F)) (j : T → Fin p),
      hXEq_3.height P + (∑ w : T, (logDiscr (j w) F P w - w.1.logNorm)) / finrank k F ≤ logDiscr_9 k F + ε * submoduleSubfield_3.height P + C
/-- 要求存在 Z 使 Z ≠ ⊤。 -/ def NumFieldClosedsCond_4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (D : Fin p → V.Divisor),
    K.IsHomogEvalCond → A.AtTopDimCond → (∀ i, (D i).IsClosedPresheafCond) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (hXEq_3 submoduleSubfield_3 : V.LocalHeight) (logDiscr : Fin p → V.LocalHeight),
    K.IsWeilFunction hXEq_3 → A.IsWeilFunction submoduleSubfield_3 → (∀ i, (D i).IsWeilFunction (logDiscr i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.PtA F, P.pt ∉ Z →
    ∀ (T : Finset (PlaceA F)) (j : T → Fin p),
      hXEq_3.height P + (∑ w : T, (logDiscr (j w) F P w - w.1.logNorm)) / finrank k F ≤
        ε * submoduleSubfield_3.height P + C * (1 + Real.log |(discr F : ℝ)|)
/-- 要求存在 Z 使 Z ≠ ⊤。 -/ def NumFieldClosedsCond_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogEvalCond → D.IsClosedPresheafCond → A.AtTopDimCond → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (PlaceA k)) (hXEq_3 logDiscr submoduleSubfield_3 : V.LocalHeight),
    K.IsWeilFunction hXEq_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.PtA F, P.pt ∉ Z →
    hXEq_3.height P + logDiscr.placeFinrank P S ≤ logDiscr_9 k F + ε * submoduleSubfield_3.height P + C
/-- 要求存在 Z 使 Z ≠ ⊤。 -/ def NumFieldClosedsCond_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogEvalCond → D.IsClosedPresheafCond → A.AtTopDimCond → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (PlaceA k)) (hXEq_3 logDiscr submoduleSubfield_3 : V.LocalHeight),
    K.IsWeilFunction hXEq_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.PtA F, P.pt ∉ Z →
    hXEq_3.height P + logDiscr.height P ≤ logDiscr.heightOneSpectrumLog P S + logDiscr_9 k F + ε * submoduleSubfield_3.height P + C
/-- 要求存在 Z 使 Z ≠ ⊤。 -/ def NumFieldClosedsCond_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogEvalCond → D.IsClosedPresheafCond → A.AtTopDimCond → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (PlaceA F))
    (hXEq_3 logDiscr submoduleSubfield_3 : V.LocalHeight), K.IsWeilFunction hXEq_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 →
  ∃ C : ℝ, ∀ P : V.PtA F, P.pt ∉ Z →
    hXEq_3.height P + (∑ w ∈ S, logDiscr F P w) / finrank k F ≤ ε * submoduleSubfield_3.height P + C
end Arithmetic.IsComplete
end

/- P.M49303 -/
section
namespace Arithmetic.IsComplete.LinearOrderedCommGroupWithZeroAux_2
open Finset
variable {R Γ : Type} [CommRing R] [LinearOrderedCommGroupWithZero Γ] {v : Valuation R Γ} {r : ℕ}
/-- 以 ∏ i ∈ s, γ i 作为左端的上界。 -/ theorem prodStrictBound {ι : Type} (s : Finset ι) {a b : ι → R} {γ : ι → Γ} (ha : ∀ i, v (a i) ≤ γ i)
    (hab : ∀ i, v (b i - a i) < γ i) : v (∏ i ∈ s, b i - ∏ i ∈ s, a i) < ∏ i ∈ s, γ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hγ : ∀ i, 0 < γ i := fun i => zero_le.trans_lt (hab i)
    have hb : v (b j) ≤ γ j := by simpa using v.map_add_le (hab j).le (ha j)
    have hp : v (∏ i ∈ s, a i) ≤ ∏ i ∈ s, γ i := by
      rw [map_prod]; exact prod_le_prod' fun i _ => ha i
    rw [prod_insert hj, prod_insert hj, prod_insert hj, show b j * ∏ i ∈ s, b i - a j * ∏ i ∈ s, a i =
      b j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b j - a j) * ∏ i ∈ s, a i by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_left hb _).trans_lt (mul_lt_mul_of_pos_left ih (hγ j))
    · exact (mul_le_mul_right hp _).trans_lt (mul_lt_mul_of_pos_right (hab j) (zero_le.trans_lt ih))
/-- 证明 v (B.det - A.det) < ∏ m, γ m。 -/ theorem detLtProd (hvAux : ∀ a, v a ≤ 1) {A B : Matrix (Fin r) (Fin r) R} {γ : Fin r → Γ} (hA : ∀ m i, v (A m i) ≤ γ m)
    (hAB : ∀ m i, v (B m i - A m i) < γ m) : v (B.det - A.det) < ∏ m, γ m := by
  rw [← Matrix.det_transpose A, ← Matrix.det_transpose B, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  have key := fun σ : Equiv.Perm (Fin r) => prodStrictBound univ (fun m => hA m (σ m)) fun m => hAB m (σ m)
  refine v.map_sum_lt (zero_le.trans_lt (key 1)).ne' fun σ _ => ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (hvAux _)).trans_lt (key σ)
/-- 选取满足所列约束的 g。 -/ theorem existsIsUnitEval (hvAux : ∀ a, v a ≤ 1) {S : Fin r → Set (Fin r → R)} {W : Matrix (Fin r) (Fin r) R}
    (hW : ∀ m, W m ∈ Submodule.span R (S m)) (h₀ : v W.det ≠ 0) :
    ∃ g : Matrix (Fin r) (Fin r) R, (∀ m, g m ∈ S m) ∧ v W.det ≤ v g.det := by
  choose n c g hg using fun m => Submodule.mem_span_set'.1 (hW m)
  by_contra! hlt
  have e : W.det = ∑ p : ∀ m, Fin (n m), (∏ m, c m (p m)) * Matrix.det (Matrix.of fun m => (g m (p m) : Fin r → R)) := by
    have f := (Matrix.detRowAlternating (n := Fin r) (R := R)).toMultilinearMap.map_sum fun m j => c m j • (g m j).1
    simp only [hg, MultilinearMap.map_smul_univ] at f
    exact f
  refine lt_irrefl (v W.det) (e ▸ v.map_sum_lt (e ▸ h₀) fun p _ => ?_)
  rw [map_mul, ← e]
  exact (mul_le_of_le_one_left' (hvAux _)).trans_lt (hlt _ fun m => (g m (p m)).2)
/-- 给出 d (∏ i ∈ A, z i) 的等价表达式。 -/ theorem prodEqErase_2 (d : Derivation ℤ R R) (z : Fin r → R) (A : Finset (Fin r)) :
    d (∏ i ∈ A, z i) = ∑ i ∈ A, (∏ a ∈ A.erase i, z a) * d (z i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [prod_insert hj, sum_insert hj, erase_insert hj, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, add_comm,
      mul_sum]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (by rintro rfl; exact hj hi), prod_insert fun h => hj (mem_of_mem_erase h), mul_assoc]
variable (z : Fin r → R)
/-- 用张成空间定义 idealAux_16。 -/ def idealAux_16 (m : ℕ) : Ideal R := Ideal.span {x | ∃ A : Finset (Fin r), m ≤ A.card ∧ x = ∏ i ∈ A, z i}
/-- 用有限积定义 univFilter_51。 -/ def univFilter_51 (m : ℕ) : R := ∏ i ∈ univ.filter fun i : Fin r => i.val < m, z i
variable {z}
/-- 给出 univFilter_51 z (m + 1) 的等价表达式。 -/ theorem univFilterEq_6 (m : Fin r) : univFilter_51 z (m + 1) = z m * univFilter_51 z m := by
  rw [univFilter_51, univFilter_51, ← prod_insert (by simp)]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega
/-- 归纳得 d a ∈ idealAux_16 z m。 -/ theorem idealMembership_26 (d : Derivation ℤ R R) {m : ℕ} {a : R} (ha : a ∈ idealAux_16 z (m + 1)) :
    d a ∈ idealAux_16 z m := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    rw [prodEqErase_2]
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨A.erase i, ?_, rfl⟩)
    rw [card_erase_of_mem hi]
    omega
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul c a ha ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _
      (Ideal.span_mono (by rintro _ ⟨A, hA, e⟩; exact ⟨A, by omega, e⟩) ha))
/-- 归纳得 v a ≤ v (univFilter_51 z m)。 -/ theorem univFilterBound_2 (hvAux : ∀ a, v a ≤ 1) (anti : Antitone fun i => v (z i)) {m : ℕ} {a : R} (ha : a ∈ idealAux_16 z m) :
    v a ≤ v (univFilter_51 z m) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    induction m generalizing A with
    | zero => simpa [univFilter_51, -map_prod] using hvAux _
    | succ m ih =>
      obtain ⟨i, hi, hm⟩ : ∃ i ∈ A, m ≤ i.val := by
        by_contra! hlt
        have := card_le_card_of_injOn (s := A) (t := range m) Fin.val (fun i hi => by simpa using hlt i hi)
          Fin.val_injective.injOn
        rw [card_range] at this
        omega
      rw [univFilterEq_6 ⟨m, hm.trans_lt i.2⟩, ← mul_prod_erase _ _ hi, map_mul, map_mul]
      exact mul_le_mul' (anti hm) (ih _ (by rw [card_erase_of_mem hi]; omega))
  | zero => simp
  | add _ _ _ _ ha hb => exact v.map_add_le ha hb
  | smul c a _ ih => rw [smul_eq_mul, map_mul]; exact (mul_le_of_le_one_left' (hvAux _)).trans ih
/-- 证明 z 所需的性质。 -/ theorem prodEq_183 {D : Derivation ℤ R R} {i : Fin r} (hD : ∀ a, D (z a) = if a = i then 1 else 0)
    (A : Finset (Fin r)) : z i * D (∏ a ∈ A, z a) = if i ∈ A then ∏ a ∈ A, z a else 0 := by
  rw [prodEqErase_2]
  simp only [hD, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with hi
  · exact mul_prod_erase _ _ hi
  · rfl
variable (δ : Fin r → Derivation ℤ R R) (h : R)
/-- 由 g 构造 foldrAux_3。 -/ def foldrAux_3 (e : ℕ) : Set R := {g | ∃ L : List (Fin r), L.length ≤ e ∧ g = foldrAux_2 δ L h}
variable {δ h}
/-- 归纳得 foldrAux_2 δ L h ∈ idealAux_16 z m。 -/ theorem idealMembership_20 (hh : Associated h (∏ i, z i)) (L : List (Fin r)) {m : ℕ} (hm : m + L.length ≤ r) :
    foldrAux_2 δ L h ∈ idealAux_16 z m := by
  induction L generalizing m with
  | nil =>
    obtain ⟨u, rfl⟩ := hh.symm
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨univ, by simpa using hm, rfl⟩)
  | cons l L ih => exact idealMembership_26 (δ l) (ih (by rw [List.length_cons] at hm; omega))
/-- 归纳得左端属于 Ideal.span (foldrAux_3 δ h (e + 1))。 -/ theorem derivMemSubmod (l : Fin r) {e : ℕ} {a : R} (ha : a ∈ Ideal.span (foldrAux_3 δ h e)) :
    δ l a ∈ Ideal.span (foldrAux_3 δ h (e + 1)) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    exact Ideal.subset_span ⟨l :: L, by simpa using hL, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul c a ha ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _
      (Ideal.span_mono (by rintro _ ⟨L, hL, e⟩; exact ⟨L, by omega, e⟩) ha))
/-- 选取满足所列约束的 L。 -/ theorem prodDistinct_5 (hvAux : ∀ a, v a ≤ 1) (hz : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) (anti : Antitone fun i => v (z i))
    (hM : IsUnit (arithmeticEqMvPoly δ z)) (hh : Associated h (∏ i, z i)) : ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (arithmeticEqMvPoly δ fun m => foldrAux_2 δ (L m) h) ≠ 0 ∧
      ∏ m, v (foldrAux_2 δ (L m) h) ≤ v h * v (arithmeticEqMvPoly δ fun m => foldrAux_2 δ (L m) h) := by
  obtain ⟨N, hN⟩ : ∃ N, (Matrix.of fun i l => δ l (z i)) * N = 1 := ⟨_, Matrix.mul_nonsing_inv _ hM⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin r → Derivation ℤ R R, ∀ i a, D i a = ∑ l, δ l a * N l i :=
    ⟨fun i => ∑ l, N l i • δ l, fun i a => by
      simpa [mul_comm] using congrFun (map_sum Derivation.coeFnAddMonoidHom (fun l => N l i • δ l) univ) a⟩
  have dual : ∀ i a, D i (z a) = if a = i then 1 else 0 := fun i a => by
    rw [hD]; exact (congrFun₂ hN a i).trans Matrix.one_apply
  have pos : ∀ m, 0 < v (univFilter_51 z m) := fun m => by
    rw [univFilter_51, map_prod]; exact zero_lt_iff.2 (prod_ne_zero_iff.2 fun i _ => (hz i).1)
  have gen : ∀ e m, m + e = r → univFilter_51 z m ∈ Ideal.span (foldrAux_3 δ h e) := fun e => by
    induction e with
    | zero =>
      rintro m rfl
      obtain ⟨u, hu⟩ := hh
      rw [univFilter_51, filter_true_of_mem fun i _ => i.2, ← hu]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨[], le_rfl, rfl⟩)
    | succ e ih =>
      intro m hm
      have hm' : m < r := by omega
      have : D ⟨m, hm'⟩ (univFilter_51 z (m + 1)) = univFilter_51 z m := by
        rw [univFilterEq_6 ⟨m, hm'⟩, Derivation.leibniz, dual, smul_eq_mul, univFilter_51, prodEq_183 (dual _)]
        simp
      rw [← this, hD]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (derivMemSubmod l (ih _ (by omega)))
  have mvPIffEval : ∀ e m, m + e = r → ∀ a ∈ Ideal.span (foldrAux_3 δ h e),
      ∃ w ∈ Submodule.span R ((fun g i => z i * D i g) '' foldrAux_3 δ h e), ∀ i, v (w i - z i * D i a) < v (univFilter_51 z m) := by
    intro e m hm a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, fun i => by simpa using pos m⟩
    | zero => exact ⟨0, zero_mem _, fun i => by simpa using pos m⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨w, hw, ha⟩, w', hw', hb⟩ := And.intro ha hb
      refine ⟨w + w', add_mem hw hw', fun i => ?_⟩
      rw [show (w + w') i - z i * D i (a + b) = (w i - z i * D i a) + (w' i - z i * D i b) by simp; ring]
      exact v.map_add_lt (ha i) (hb i)
    | smul c a ha ih =>
      obtain ⟨w, hw, ih⟩ := ih
      have small : v a ≤ v (univFilter_51 z m) := univFilterBound_2 hvAux anti
        (Ideal.span_le.2 (by rintro _ ⟨L, hL, rfl⟩; exact idealMembership_20 hh L (by omega)) ha)
      refine ⟨c • w, Submodule.smul_mem _ _ hw, fun i => ?_⟩
      rw [show (c • w) i - z i * D i (c • a) = c * (w i - z i * D i a) + -D i c * (a * z i) by simp; ring]
      refine v.map_add_lt ?_ ?_ <;> rw [map_mul] <;> refine (mul_le_of_le_one_left' (hvAux _)).trans_lt ?_
      · exact ih i
      · rw [map_mul]
        exact (mul_le_mul_left small _).trans_lt (mul_lt_of_lt_one_right (pos m) (hz i).2)
  choose W hW close using fun m : Fin r => mvPIffEval (r - (m + 1)) (m + 1) (by omega) _ (gen _ (m + 1) (by omega))
  let T : Matrix (Fin r) (Fin r) R := Matrix.of fun m i => z i * D i (univFilter_51 z (m + 1))
  have hT : ∀ m i, T m i = if i ≤ m then univFilter_51 z (m + 1) else 0 := fun m i => by
    simp [T, univFilter_51, prodEq_183 (dual i), Nat.lt_succ_iff]
  have hDetEqUnivFilter : v T.det = ∏ m : Fin r, v (univFilter_51 z (m + 1)) := by
    rw [Matrix.det_of_lowerTriangular T fun m i hi => by rw [hT, if_neg (by simpa using hi)], map_prod]
    simp [hT]
  have elimEqCard_5 : v (Matrix.of W).det = ∏ m : Fin r, v (univFilter_51 z (m + 1)) := by
    rw [← hDetEqUnivFilter]
    refine v.map_eq_of_sub_lt (hDetEqUnivFilter ▸ detLtProd hvAux (fun m i => ?_) close)
    rw [hT]
    split_ifs <;> simp
  have ne : v (Matrix.of W).det ≠ 0 := elimEqCard_5 ▸ prod_ne_zero_iff.2 fun m _ => (pos _).ne'
  obtain ⟨g, hg, le⟩ := existsIsUnitEval hvAux (W := Matrix.of W) hW ne
  choose a ha hg using hg
  choose L hL ha using ha
  have e : g = (Matrix.of fun m l => δ l (foldrAux_2 δ (L m) h)) * N * Matrix.diagonal z := by
    ext m i
    rw [Matrix.mul_diagonal, Matrix.mul_apply, ← hg m, ha m, mul_comm]
    simp only [hD, Matrix.of_apply]
  have top : v g.det ≤ v h * v (arithmeticEqMvPoly δ fun m => foldrAux_2 δ (L m) h) := by
    obtain ⟨u, hu⟩ := hh
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← hu, map_mul, map_mul, map_mul, mul_comm]
    exact mul_le_mul' (mul_le_of_le_one_right' (hvAux _)) (mul_le_of_le_one_right' (hvAux _))
  refine ⟨L, fun m => by have := hL m; omega, fun h₀ => ne (le_zero_iff.1 (by simpa [h₀] using le.trans top)), ?_⟩
  refine le_trans ?_ (le.trans top)
  rw [elimEqCard_5]
  exact prod_le_prod' fun m _ => univFilterBound_2 hvAux anti (idealMembership_20 hh _ (by have := hL m; omega))
end Arithmetic.IsComplete.LinearOrderedCommGroupWithZeroAux_2
namespace Arithmetic.IsComplete
/-- 证明条件 LinearOrderedCommGroupWithZeroAux_2。 -/ theorem tupleSort : LinearOrderedCommGroupWithZeroAux_2 := by
  intro R Γ _ _ v r δ z h hvAux hz hM hh
  let σ := Tuple.sort fun i => OrderDual.toDual (v (z i))
  refine LinearOrderedCommGroupWithZeroAux_2.prodDistinct_5 (z := z ∘ σ) hvAux (fun i => hz _)
    (fun i j hij => Tuple.monotone_sort (fun i => OrderDual.toDual (v (z i))) hij) ?_ ?_
  · rw [arithmeticEqMvPoly, show (Matrix.of fun i j => δ j ((z ∘ σ) i)) = (Matrix.of fun i j => δ j (z i)).submatrix σ id from rfl,
      Matrix.det_permute]
    exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R)).mul hM
  · rwa [show ∏ i, (z ∘ σ) i = ∏ i, z i from Equiv.prod_comp σ z]
end Arithmetic.IsComplete
end

/- P.M74449 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open IsLocalRing
namespace ArithCond_119
/-- 给出 φ (foldrAux_2 d (L.map c) h) 的等价表达式。 -/ theorem foldrEq_11 {A B ι κ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (d : ι → Derivation ℤ A A)
    (δ : ι → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (c : κ → ι) (L : List κ) (h : A) :
    φ (foldrAux_2 d (L.map c) h) = foldrAux_2 (δ ∘ c) L (φ h) := by
  induction L with
  | nil => simp [foldrAux_2]
  | cons i L ih =>
    simp only [foldrAux_2, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [← ih, hδ]
/-- 给出 φ (arithmeticEqMvPoly d p) 的等价表达式。 -/ theorem pderivEq_4 {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (d : Fin n → Derivation ℤ A A)
    (δ : Fin n → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (p : Fin n → A) :
    φ (arithmeticEqMvPoly d p) = arithmeticEqMvPoly δ fun i => φ (p i) := by
  simp only [arithmeticEqMvPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]
/-- 由 haveI 构造 zModElim。 -/ def zModElim {r n : ℕ} (l : Fin r ↪ Fin n) : Fin r ⊕ {i // i ∉ Set.range l} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range l)
  (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range l))
/-- 证明 zModElim l (Sum.inl m) = l m。 -/ @[simp] theorem inlEq_100 {r n : ℕ} (l : Fin r ↪ Fin n) (m : Fin r) : zModElim l (Sum.inl m) = l m := by
  simp [zModElim]
/-- 证明 zModElim l (Sum.inr c) = c.1。 -/ @[simp] theorem inrEq_65 {r n : ℕ} (l : Fin r ↪ Fin n) (c : {i // i ∉ Set.range l}) :
    zModElim l (Sum.inr c) = c.1 := by
  simp [zModElim]
/-- 给出 arithmeticEqMvPoly δ u 的等价表达式。 -/ theorem unfoldMatrixEq_6 {B : Type} [CommRing B] {r n : ℕ} (l : Fin r ↪ Fin n) (δ : Fin n → Derivation ℤ B B)
    (u : Fin n → B) (g : Fin r → B) (hu : ∀ m, u (l m) = g m)
    (hw : ∀ i, i ∉ Set.range l → ∀ j, δ j (u i) = if i = j then 1 else 0) : arithmeticEqMvPoly δ u = arithmeticEqMvPoly (δ ∘ l) g := by
  unfold arithmeticEqMvPoly
  rw [← Matrix.det_submatrix_equiv_self (zModElim l)]
  have hSumEqZero : (Matrix.of fun i j => δ j (u i)).submatrix (zModElim l) (zModElim l) =
      Matrix.fromBlocks (Matrix.of fun m m' => (δ ∘ l) m' (g m)) (Matrix.of fun m c => δ c.1 (g m)) 0 1 := by
    ext (s | s) (t | t)
    · simp [hu]
    · simp [hu]
    · have hNeA : s.1 ≠ l t := fun h => s.2 ⟨t, h.symm⟩
      simp [hw s.1 s.2, hNeA]
    · simp [hw s.1 s.2, Matrix.one_apply, Subtype.ext_iff]
  rw [hSumEqZero, Matrix.det_fromBlocks_zero₂₁]
  simp
end ArithCond_119
open ArithCond_119 in
/-- 证明条件 ArithCond_119。 -/ theorem hflatHassoc : ArithCond_119 := by
  intro hB hS hC hV hP A K _ _ _ ρ O n d y p h hdom hy hp hjacImpl relsAux hN
  obtain ⟨R, _, _, _, _, hflatA, hsmImpl, hmax, r, z, hz, hassoc⟩ := hN
  let B := AdicCompletion (maximalIdeal R) R
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let φ : A →+* B := algebraMap A B
  have hφ : ∀ a, φ a = algebraMap R B (algebraMap A R a) := fun a => IsScalarTower.algebraMap_apply A R B a
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Derivation ℤ B B, ∀ l a, δ l (φ a) = φ (d l a) := by
    choose derivationAddSubmonoid_2 algebraMapAux_163 using fun l => hS A R (d l)
    choose hEvalEq_12 hAlgebraMapEqAeval_3 using fun l => hC R (maximalIdeal R) (derivationAddSubmonoid_2 l)
    exact ⟨hEvalEq_12, fun l a => by rw [hφ, hφ, ← algebraMapAux_163]; exact hAlgebraMapEqAeval_3 l _⟩
  have : Module.Flat A B := Module.Flat.trans A R B
  have : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : algebraMap A R a ∈ maximalIdeal R :=
      hmax ▸ Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    rw [hφ] at ha
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 (isUnit_of_map_unit _ _ ha)
  obtain ⟨F, _, O', ι, ρ', hcomm, hArithActionEq_3, hcomap⟩ := hV A B K ρ O hdom
  have hLamBd4 : ∀ a, ρ' (φ a) = ι (ρ a) := fun a => RingHom.congr_fun hcomm a
  have hspanA : Ideal.span (Set.range fun i => φ (p i)) = maximalIdeal B := by
    have hmBImpl : Ideal.map φ (maximalIdeal A) = maximalIdeal B := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← congrArg (Ideal.map (algebraMap R B)) hmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    rw [← hmBImpl, ← hp, Ideal.map_span, ← Set.range_comp]
    rfl
  have hunit : IsUnit (arithmeticEqMvPoly δ fun i => φ (p i)) := by
    have := hjacImpl.map φ
    rwa [pderivEq_4 φ d δ hδ] at this
  obtain ⟨l, hl⟩ := hP B n r δ (fun i => φ (p i)) z hspanA hunit hz
  let v := O'.valuation.comap ρ'
  have hAssociatedEqHassoc : Associated (φ h) (∏ i, z i) := by rw [hφ]; exact hassoc
  have hv1 : ∀ a, v a ≤ 1 := fun a => (O'.valuation_le_one_iff _).2 (hArithActionEq_3.1 a)
  have hz' : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1 := by
    intro i
    refine ⟨?_, hArithActionEq_3.2 (z i) (hz.1 i)⟩
    obtain ⟨w, hw⟩ := hAssociatedEqHassoc
    have hprodA : ρ' (∏ i, z i) ≠ 0 := by
      rw [← hw, map_mul, hLamBd4]
      exact mul_ne_zero ((map_ne_zero ι).2 relsAux) ((w.isUnit.map ρ').ne_zero)
    rw [map_prod, Finset.prod_ne_zero_iff] at hprodA
    exact (Valuation.ne_zero_iff O'.valuation).2 (hprodA i (Finset.mem_univ i))
  obtain ⟨Ls, hlen, hNeA, hineq⟩ := hB B O'.ValueGroup v r (δ ∘ l) z (φ h) hv1 hz' hl hAssociatedEqHassoc
  let u : Fin n → A := fun i => Sum.elim (fun m => foldrAux_2 d ((Ls m).map l) h) (fun c => y c.1)
    ((zModElim l).symm i)
  have hul : ∀ m, u (l m) = foldrAux_2 d ((Ls m).map l) h := by
    intro m
    simp only [u, ← inlEq_100 l m, Equiv.symm_apply_apply, Sum.elim_inl]
  have huc : ∀ c : {i // i ∉ Set.range l}, u c.1 = y c.1 := by
    intro c
    simp only [u, ← inrEq_65 l c, Equiv.symm_apply_apply, Sum.elim_inr]
  have hJA : φ (arithmeticEqMvPoly d u) = arithmeticEqMvPoly (δ ∘ l) fun m => foldrAux_2 (δ ∘ l) (Ls m) (φ h) := by
    rw [pderivEq_4 φ d δ hδ]
    refine unfoldMatrixEq_6 l δ _ _ (fun m => by rw [hul, foldrEq_11 φ d δ hδ]) ?_
    intro i hi j
    rw [show i = (⟨i, hi⟩ : {i // i ∉ Set.range l}).1 from rfl, huc, hδ, hy]
    split_ifs <;> simp
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding l
  refine ⟨u, fun i => ?_, fun h0 => hNeA ?_, ?_⟩
  · rcases hs : (zModElim l).symm i with m | c
    · exact Or.inr ⟨(Ls m).map l, by simpa using (hlen m).trans_le hrn, by simp [u, hs]⟩
    · exact Or.inl ⟨c.1, by simp [u, hs]⟩
  · change O'.valuation (ρ' _) = 0
    rw [← hJA, hLamBd4, h0, map_zero, map_zero]
  · have hequiv : (O'.valuation.comap ι).IsEquiv O.valuation :=
      Valuation.isEquiv_of_val_le_one fun x => by
        rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
          ValuationSubring.valuation_le_one_iff, ← hcomap, ValuationSubring.mem_comap]
    rw [← map_prod O.valuation, ← map_prod ρ, ← map_mul O.valuation, ← map_mul ρ]
    refine (hequiv _ _).1 ?_
    simp only [Valuation.comap_apply, map_mul, ← hLamBd4, hJA]
    change v (φ (∏ i, u i)) ≤ v (φ h) * v (arithmeticEqMvPoly (δ ∘ l) fun m => foldrAux_2 (δ ∘ l) (Ls m) (φ h))
    rw [map_prod, map_prod, ← (zModElim l).prod_comp, Fintype.prod_sum_type]
    simp only [inlEq_100, inrEq_65, hul, huc, foldrEq_11 φ d δ hδ]
    calc _ ≤ ∏ m, v (foldrAux_2 (δ ∘ l) (Ls m) (φ h)) :=
          mul_le_of_le_one_right' (Finset.prod_le_one fun c _ => hv1 _)
      _ ≤ _ := hineq
end Arithmetic.IsComplete
end
end

/- P.M70594 -/
section
noncomputable section
namespace Arithmetic.IsComplete.NumFieldPlaceCond
open NumberField Module Arithmetic.IsComplete
variable {F : Type} [Field F] [NumberField F]
/-- 给出 ∑ᶠ w, f w 的等价表达式。 -/ theorem sumEqInfinitePlace_2 {M : Type} [AddCommMonoid M] (f : PlaceA F → M) (hf : (fun v : FinitePlace F => f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (PlaceA F)) := by
    rintro (v | v) hvAux
    · simp
    · simpa using hvAux
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]
/-- 证明集合的有限性。 -/ theorem placeDistinct_5 {x : F} (hx : x ≠ 0) : {w : PlaceA F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → PlaceA F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) hvAux
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, hvAux, rfl⟩
/-- 化简左端为 0。 -/ theorem placeEqZero_2 {x : F} (hx : x ≠ 0) : ∑ᶠ w : PlaceA F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (PlaceA.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hvAux => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hvAux ⊢
    intro h
    exact hvAux (by simp [PlaceA.norm, h])
  rw [sumEqInfinitePlace_2 _ hfin]
  simp only [PlaceA.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end Arithmetic.IsComplete.NumFieldPlaceCond
end
end

/- P.M42915 -/
section
noncomputable section
namespace Arithmetic.IsComplete
namespace IdealDerivationCond
variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)
/-- 证明两组条件等价。 -/ theorem submodIffPow_2 (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]
/-- 归纳得 d a ∈ I ^ n。 -/ theorem powMembership_61 (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ, mul_comm y]
      exact Ideal.mul_mem_mul (ih x hx) hy
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
/-- 化简左端为 Submodule.Quotient.mk (d b)。 -/ theorem submodEq_247 {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, submodIffPow_2] at h ⊢
  rw [← map_sub]
  exact powMembership_61 I d n _ h
/-- 用子模定义 hshiftAux。 -/ def hshiftAux {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose
/-- 证明 Submodule.Quotient.mk (hshiftAux I q) = q。 -/ theorem submodEqQ {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (hshiftAux I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec
/-- 用子模定义 exLogCard。 -/ def exLogCard (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (hshiftAux I (x.val (n + 1))))
/-- 给出 exLogCard I d x n 的等价表达式。 -/ theorem sm20 (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    exLogCard I d x n = Submodule.Quotient.mk (d a) :=
  submodEq_247 I d ((submodEqQ I _).trans ha.symm)
/-- 化简左端为 exLogCard I d x m。 -/ theorem adicCompletionEq_4 (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (exLogCard I d x n) = exLogCard I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [sm20 I d x n a ha, sm20 I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl
/-- 用基数定义 extendZero。 -/ def extendZero (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨exLogCard I d x, fun hmn => adicCompletionEq_4 I d x hmn⟩
/-- 证明 x.val n = Submodule.Quotient.mk a。 -/ theorem submodEq_264 (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl
/-- 给出 extendZero I d (x + y) 的等价表达式。 -/ theorem addEq_309 (x y : AdicCompletion I R) : extendZero I d (x + y) = extendZero I d x + extendZero I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show exLogCard I d (x + y) n = exLogCard I d x n + exLogCard I d y n
  rw [sm20 I d (x + y) n (a + b) ?_, sm20 I d x n a ha, sm20 I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl
/-- 给出 extendZero I d (x * y) 的等价表达式。 -/ theorem mulEqAdd_28 (x y : AdicCompletion I R) :
    extendZero I d (x * y) = x • extendZero I d y + y • extendZero I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show exLogCard I d (x * y) n = x.val n * exLogCard I d y n + y.val n * exLogCard I d x n
  rw [sm20 I d (x * y) n (a * b) ?_, sm20 I d x n a ha, sm20 I d y n b hb,
    submodEq_264 I x n a ha, submodEq_264 I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl
/-- 用导子定义 derivationAdicCompletion。 -/ def derivationAdicCompletion : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (extendZero I d) (addEq_309 I d)).toIntLinearMap (mulEqAdd_28 I d)
/-- 化简左端为 algebraMap R _ (d a)。 -/ theorem algebraMapEq_560 (a : R) :
    derivationAdicCompletion I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show exLogCard I d (algebraMap R _ a) n = _
  rw [sm20 I d _ n a rfl]
  rfl
end IdealDerivationCond
/-- 证明条件 IdealDerivationCond。 -/ theorem adicCompletionAux : IdealDerivationCond := by
  intro R _ I d
  exact ⟨IdealDerivationCond.derivationAdicCompletion I d, IdealDerivationCond.algebraMapEq_560 I d⟩
end Arithmetic.IsComplete
end
end

/- P.M90612 -/
section
namespace Arithmetic.IsComplete.ArithCond_175
open NumberField
/-- 证明 v (x : F) ≤ 1。 -/ private lemma oneBound_43 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact FinitePlace.norm_le_one F (v := v.maximalIdeal) x
/-- 选取满足所列约束的 N。 -/ theorem numberFieldLeBound (k : Type) [Field k] [NumberField k] (c : k) :
    ∃ N : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (w : PlaceA F),
      w.norm (algebraMap k F c) ≤ w.bound N := by
  have hc : IsAlgebraic ℤ c := IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ c)
  obtain ⟨m, r, hm, hMLeR_2⟩ := hc.exists_nsmul_eq (𝓞 k)
  obtain ⟨H, hH⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty fun u : InfinitePlace k => u c)
  refine ⟨⟨(H + 1) * m, Nat.mul_pos H.succ_pos (Nat.pos_of_ne_zero hm)⟩, ?_⟩
  intro F _ _ _ w
  rcases w with v | v
  · have h1 : v (algebraMap k F c) ≤ (((H + 1) * m : ℕ) : ℝ) := by
      calc v (algebraMap k F c) = (v.comap (algebraMap k F)) c := rfl
        _ ≤ Finset.univ.sup' Finset.univ_nonempty fun u : InfinitePlace k => u c :=
          Finset.le_sup' (fun u : InfinitePlace k => u c) (Finset.mem_univ _)
        _ ≤ H := hH.le
        _ ≤ (((H + 1) * m : ℕ) : ℝ) := by
          exact_mod_cast (Nat.le_succ H).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm))
    simp only [PlaceA.bound, PlaceA.norm, PNat.mk_coe]
    refine le_max_of_le_left ?_
    rw [InfinitePlace.map_natCast]
    exact pow_le_pow_left₀ (apply_nonneg _ _) h1 _
  · have hpos : 0 < v (m : F) := FinitePlace.pos_iff.mpr (by exact_mod_cast hm)
    have hNpos : 0 < v (((H + 1) * m : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (by exact_mod_cast Nat.mul_ne_zero H.succ_ne_zero hm)
    have hnatImpl : ∀ n : ℕ, v (n : F) ≤ 1 := fun n => by
      simpa using oneBound_43 v (n : 𝓞 F)
    have hx : v (m : F) * v (algebraMap k F c) ≤ 1 := by
      rw [← map_mul]
      have : (m : F) * algebraMap k F c = algebraMap k F (r : k) := by
        rw [RingOfIntegers.coe_eq_algebraMap, ← hMLeR_2, nsmul_eq_mul, map_mul, map_natCast]
      rw [this]
      exact oneBound_43 v ⟨_, (RingOfIntegers.isIntegral_coe r).algebraMap⟩
    have hN : v (((H + 1) * m : ℕ) : F) ≤ v (m : F) := by
      rw [Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg _ _) (hnatImpl _)
    simp only [PlaceA.bound, PlaceA.norm, PNat.mk_coe]
    refine le_max_of_le_right ?_
    calc v (algebraMap k F c) ≤ (v (m : F))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hpos, mul_comm]
          exact hx
      _ ≤ (v (((H + 1) * m : ℕ) : F))⁻¹ := inv_anti₀ hNpos hN
end Arithmetic.IsComplete.ArithCond_175
end

/- P.M55956 -/
section
namespace Arithmetic.IsComplete.ArithCond_147
open NumberField
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F] in
/-- 证明 (c : F) 在整数环上整。 -/ private lemma isIntegralAux_53 (c : ℤ) : IsIntegral ℤ (c : F) := by
  simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := c)
/-- 选取 D 使 0 < D。 -/ private lemma isIntegralEqFinitePlace (x : F) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * x) := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite ℚ x)
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  rw [zsmul_eq_mul] at hy
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy
    simpa using hy
  · rw [h] at hy
    simpa using hy.neg
/-- 选取 K 使 0 < K。 -/ private lemma isIntegralPos_8 (x : F) :
    ∃ K : ℕ, 0 < K ∧ IsIntegral ℤ ((K : F) * x) ∧ ∀ v : InfinitePlace F, v x ≤ K := by
  obtain ⟨D, hD, hDx⟩ := isIntegralEqFinitePlace x
  obtain ⟨M, hM⟩ := exists_nat_ge (∑ v : InfinitePlace F, v x)
  refine ⟨D * (M + 1), Nat.mul_pos hD M.succ_pos, ?_, fun v => ?_⟩
  · have h : ((D * (M + 1) : ℕ) : F) * x = (((M + 1 : ℕ) : ℤ) : F) * ((D : F) * x) := by
      push_cast; ring
    rw [h]
    exact (isIntegralAux_53 _).mul hDx
  · have h1 : v x ≤ M :=
      (Finset.single_le_sum (fun u _ => apply_nonneg u x) (Finset.mem_univ v)).trans hM
    have h2 : (M : ℝ) ≤ ((D * (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ hD)
    exact h1.trans h2
/-- 证明 w.norm x ≤ w.bound N。 -/ private lemma normLeBound_13 {x : F} {K : ℕ} (hK : IsIntegral ℤ ((K : F) * x))
    (hvAux : ∀ v : InfinitePlace F, v x ≤ K) {N : ℕ+} (hN : K ∣ (N : ℕ)) (w : PlaceA F) :
    w.norm x ≤ w.bound N := by
  obtain ⟨c, hc⟩ := hN
  have hKN : K ≤ (N : ℕ) := Nat.le_of_dvd N.pos ⟨c, hc⟩
  rcases w with v | w
  · refine le_trans ?_ (le_max_left _ _)
    have h : v x ≤ v ((N : ℕ) : F) := by
      rw [InfinitePlace.map_natCast]
      exact (hvAux v).trans (by exact_mod_cast hKN)
    exact pow_le_pow_left₀ (apply_nonneg v x) h _
  · refine le_trans ?_ (le_max_right _ _)
    show w x ≤ (w ((N : ℕ) : F))⁻¹
    have hNpos : 0 < w ((N : ℕ) : F) := FinitePlace.pos_iff.2 (by exact_mod_cast N.ne_zero)
    have hint : IsIntegral ℤ (((N : ℕ) : F) * x) := by
      have h : ((N : ℕ) : F) * x = (((c : ℕ) : ℤ) : F) * ((K : F) * x) := by
        rw [hc]; push_cast; ring
      rw [h]
      exact (isIntegralAux_53 _).mul hK
    have h1 : w (((N : ℕ) : F) * x) ≤ 1 := by
      have := FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) (⟨_, hint⟩ : 𝓞 F)
      rwa [FinitePlace.norm_embedding_eq] at this
    rw [map_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, mul_one] at h2
/-- 选取满足所列约束的 N。 -/ theorem placeLeBound {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) :
    ∃ N : ℕ+, ∀ (w : PlaceA F) (i : ι), w.norm (x i) ≤ w.bound N := by
  choose K hK0 hIsIntegralEqBy_14 hKEqPeriodPair using fun i => isIntegralPos_8 (x i)
  have := Fintype.ofFinite ι
  refine ⟨⟨∏ i, K i, Finset.prod_pos fun i _ => hK0 i⟩, fun w i => ?_⟩
  exact normLeBound_13 (N := ⟨∏ i, K i, Finset.prod_pos fun i _ => hK0 i⟩) (hIsIntegralEqBy_14 i) (hKEqPeriodPair i)
    (Finset.dvd_prod_of_mem K (Finset.mem_univ i)) w
end Arithmetic.IsComplete.ArithCond_147
end

/- P.M62853 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open IsLocalRing TensorProduct
namespace IsLocalRingFlatCond
variable {A R K : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [IsLocalHom (algebraMap A R)] [Field K] (O : ValuationSubring K) [Algebra A O]
  [IsLocalHom (algebraMap A O)]
/-- 选取 P 使 P.IsPrime。 -/ theorem isPrimeMemMaximalIdeal :
    ∃ P : Ideal (O ⊗[A] R), P.IsPrime ∧
      (∀ x ∈ maximalIdeal O, x ⊗ₜ[A] (1 : R) ∈ P) ∧ ∀ y ∈ maximalIdeal R, (1 : O) ⊗ₜ[A] y ∈ P := by
  have : Nontrivial (ResidueField O ⊗[ResidueField A] ResidueField R) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _
      (algebraMap (ResidueField A) (ResidueField O)).injective
      (algebraMap (ResidueField A) (ResidueField R)).injective
  let : CompatibleSMul (ResidueField A) A (ResidueField O) (ResidueField R) :=
    CompatibleSMul.isScalarTower
  let φ : O ⊗[A] R →+* ResidueField O ⊗[ResidueField A] ResidueField R :=
    ((Algebra.TensorProduct.mapOfCompatibleSMul (ResidueField A) A A (ResidueField O)
      (ResidueField R)).comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A O (ResidueField O))
        (IsScalarTower.toAlgHom A R (ResidueField R)))).toRingHom
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (ResidueField O ⊗[ResidueField A] ResidueField R)
  refine ⟨M.comap φ, Ideal.comap_isPrime φ M, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx0 : residue O x = 0 := (residue_eq_zero_iff x).2 hx
    simp [φ, Ideal.mem_comap, hx0]
  · have hy0 : residue R y = 0 := (residue_eq_zero_iff y).2 hy
    simp [φ, Ideal.mem_comap, hy0]
end IsLocalRingFlatCond
open IsLocalRingFlatCond in
/-- 证明条件 IsLocalRingFlatCond。 -/ theorem codRestrictToSubring : IsLocalRingFlatCond := by
  intro A R K _ _ _ _ _ _ _ _ ρ O hρ
  let codRestrictToSubring_2 : A →+* O := ρ.codRestrict O.toSubring hρ.1
  let : Algebra A O := codRestrictToSubring_2.toAlgebra
  have : IsLocalHom (algebraMap A O) := ⟨fun a ha ↦ by
    by_contra h
    exact ((O.valuation_lt_one_iff (algebraMap A O a)).2 (hρ.2 a h)) ha⟩
  obtain ⟨P, hP, hMulEq_11, hPR⟩ := isPrimeMemMaximalIdeal (A := A) (R := R) O
  have : (P.under O).IsPrime := Ideal.comap_isPrime _ P
  have : P.LiesOver (P.under O) := ⟨rfl⟩
  obtain ⟨Q, hQP, hQ, hQNeBot⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal O)) (q := P.under O) P bot_le
  let θ : O ⊗[A] R →+* FractionRing (O ⊗[A] R ⧸ Q) :=
    (algebraMap (O ⊗[A] R ⧸ Q) _).comp (Ideal.Quotient.mk Q)
  have hθ : ∀ c, θ c = 0 ↔ c ∈ Q := fun c ↦
    (map_eq_zero_iff _ (IsFractionRing.injective (O ⊗[A] R ⧸ Q) _)).trans Ideal.Quotient.eq_zero_iff_mem
  have hinj : Function.Injective (θ.comp (algebraMap O (O ⊗[A] R))) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have : x ∈ Q.under O := (hθ _).1 hx
    rwa [← hQNeBot.over, Ideal.mem_bot] at this
  let ι : K →+* FractionRing (O ⊗[A] R ⧸ Q) := IsFractionRing.lift hinj
  have hι : ∀ x : O, ι (x : K) = θ (x ⊗ₜ[A] (1 : R)) := fun x ↦
    IsFractionRing.lift_algebraMap hinj x
  have hkerAux : RingHom.ker θ.rangeRestrict ≤ P := fun c hc ↦
    hQP ((hθ c).1 (by simpa [RingHom.mem_ker] using hc))
  have := hP
  obtain ⟨B, hSB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.map θ.rangeRestrict P)
    (Ideal.map_isPrime_of_surjective θ.rangeRestrict_surjective hkerAux).ne_top
  have logHt8 : ∀ c ∈ P, θ c ∈ B.nonunits := fun c hc ↦
    hIB ⟨θ.rangeRestrict c, Ideal.mem_map_of_mem _ hc, rfl⟩
  have hCB : ∀ c, θ c ∈ B := fun c ↦ hSB (RingHom.mem_range_self θ c)
  refine ⟨_, inferInstance, B, ι, θ.comp Algebra.TensorProduct.includeRight.toRingHom, ?_,
    ⟨fun r ↦ hCB _, fun r hr ↦ B.mem_nonunits_iff.1 (logHt8 _ (hPR r hr))⟩, ?_⟩
  · ext a
    have h1 : (algebraMap A O a) ⊗ₜ[A] (1 : R) = (1 : O) ⊗ₜ[A] algebraMap A R a := by
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.algebraMap_eq_smul_one]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [show ρ a = ((algebraMap A O a : O) : K) from rfl, hι, h1]
  · ext x
    rw [ValuationSubring.mem_comap]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hxO
      have hx0 : x ≠ 0 := fun h ↦ hxO (h ▸ O.zero_mem)
      have hinv : x⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.2 (Or.inr hxO)
      have hy : (⟨x⁻¹, O.nonunits_subset hinv⟩ : O) ∈ maximalIdeal O :=
        ValuationSubring.coe_mem_nonunits_iff.1 hinv
      have h1 : ι x⁻¹ ∈ B.nonunits := by
        rw [show x⁻¹ = ((⟨x⁻¹, O.nonunits_subset hinv⟩ : O) : K) from rfl, hι]
        exact logHt8 _ (hMulEq_11 _ hy)
      rw [map_inv₀] at h1
      exact (B.inv_mem_nonunits_iff.1 h1).resolve_left ((map_ne_zero ι).2 hx0) hx
    · rw [show x = ((⟨x, hx⟩ : O) : K) from rfl, hι]
      exact hCB _
end Arithmetic.IsComplete
end
end

/- P.M07997 -/
section
noncomputable section
namespace Arithmetic.IsComplete.NumFieldPlaceCond
open NumberField Module Arithmetic.IsComplete
variable {F : Type} [Field F] [NumberField F]
/-- 证明 w.norm ((N : ℕ) : F) 为正。 -/ private lemma normPos_12 (w : PlaceA F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx
/-- 给出 Real.log (w.bound N) 的等价表达式。 -/ private lemma logEq_167 (w : PlaceA F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := normPos_12 w N
  rw [PlaceA.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]
/-- 化简左端为 v.mult * Real.log (N : ℕ)。 -/ private lemma logEqMult (v : InfinitePlace F) (N : ℕ+) :
    Real.log (PlaceA.norm (Sum.inl v : PlaceA F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [PlaceA.norm, InfinitePlace.map_natCast, Real.log_pow]
/-- 以 1 作为左端的上界。 -/ private lemma placeLeOne (v : FinitePlace F) (N : ℕ+) : PlaceA.norm (Sum.inr v : PlaceA F) ((N : ℕ) : F) ≤ 1 := by
  simp only [PlaceA.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one
/-- 化简左端为 finrank ℚ F * Real.log (N : ℕ)。 -/ private lemma infinitePlaceEqFinrank_15 (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (PlaceA.norm (Sum.inl v : PlaceA F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [logEqMult]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
/-- 化简左端为 2 * finrank ℚ F * Real.log (N : ℕ)。 -/ theorem placeEqFinrank (N : ℕ+) :
    ∑ᶠ w : PlaceA F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | PlaceA.norm (Sum.inr v : PlaceA F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (placeDistinct_5 hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (PlaceA.norm (Sum.inr v : PlaceA F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v hvAux h => hvAux (by beta_reduce; rw [h, Real.log_one])
  have hFinitePlaceEq_7 : (fun v : FinitePlace F => Real.log (PlaceA.bound (Sum.inr v : PlaceA F) N)).support.Finite :=
    hfin.subset fun v hvAux h => hvAux (by beta_reduce; rw [logEq_167, h, Real.log_one, abs_zero])
  have hprodA := placeEqZero_2 hx
  rw [sumEqInfinitePlace_2 _ hsupp, infinitePlaceEqFinrank_15] at hprodA
  have hinl : ∀ v : InfinitePlace F, Real.log (PlaceA.bound (Sum.inl v : PlaceA F) N) =
      Real.log (PlaceA.norm (Sum.inl v : PlaceA F) ((N : ℕ) : F)) := fun v => by
    rw [logEq_167, abs_of_nonneg]
    rw [logEqMult]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (PlaceA.bound (Sum.inr v : PlaceA F) N) =
      -Real.log (PlaceA.norm (Sum.inr v : PlaceA F) ((N : ℕ) : F)) := fun v => by
    rw [logEq_167, abs_of_nonpos (Real.log_nonpos (normPos_12 _ N).le (placeLeOne v N))]
  rw [sumEqInfinitePlace_2 _ hFinitePlaceEq_7]
  simp only [hinl, hinr, infinitePlaceEqFinrank_15, finsum_neg_distrib]
  linarith
end Arithmetic.IsComplete.NumFieldPlaceCond
end
end

/- P.M75334 -/
section
noncomputable section
namespace Arithmetic.IsComplete.NumFieldPlaceCond
open NumberField Module Arithmetic.IsComplete
variable {F : Type} [Field F] [NumberField F]
/-- 证明 1 ≤ max a a⁻¹。 -/ private theorem oneLeMax_8 {a : ℝ} (ha : 0 < a) : 1 ≤ max a a⁻¹ := by
  rcases le_total a 1 with h | h
  · exact le_max_of_le_right (one_le_inv₀ ha |>.mpr h)
  · exact le_max_of_le_left h
/-- 证明 w.norm (x * y) = w.norm x * w.norm y。 -/ theorem norm13 (w : PlaceA F) (x y : F) : w.norm (x * y) = w.norm x * w.norm y := by
  rcases w with v | v
  · simp only [PlaceA.norm, map_mul, mul_pow]
  · simp only [PlaceA.norm, map_mul]
/-- 证明 w.norm x⁻¹ = (w.norm x)⁻¹。 -/ theorem normEq_38 (w : PlaceA F) (x : F) : w.norm x⁻¹ = (w.norm x)⁻¹ := by
  rcases w with v | v
  · simp only [PlaceA.norm, map_inv₀, inv_pow]
  · simp only [PlaceA.norm, map_inv₀]
/-- 证明 w.norm x 非负。 -/ theorem normNonneg (w : PlaceA F) (x : F) : 0 ≤ w.norm x := by
  rcases w with v | v
  · exact pow_nonneg (apply_nonneg v x) _
  · exact apply_nonneg v x
/-- 证明两组条件等价。 -/ theorem normIff4 (w : PlaceA F) (x : F) : w.norm x = 0 ↔ x = 0 := by
  rcases w with v | v
  · simp only [PlaceA.norm, pow_eq_zero_iff InfinitePlace.mult_ne_zero, map_eq_zero]
  · simp only [PlaceA.norm, map_eq_zero]
/-- 估计 w.norm (x + y) 的上界。 -/ theorem normLeBound (w : PlaceA F) (x y : F) : w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y) := by
  rcases w with v | v
  · have h2 : PlaceA.norm (.inl v : PlaceA F) ((((2 : ℕ+) : ℕ) : F)) = 2 ^ v.mult := by
      have h := InfinitePlace.map_natCast v 2
      simp only [Nat.cast_ofNat] at h
      simp [PlaceA.norm, h]
    have hb : (2 : ℝ) ^ v.mult ≤ PlaceA.bound (.inl v : PlaceA F) 2 := by
      rw [PlaceA.bound, h2]; exact le_max_left _ _
    have hx := apply_nonneg v x
    have hy := apply_nonneg v y
    have hmax : max (v x) (v y) ^ v.mult ≤ max (v x ^ v.mult) (v y ^ v.mult) := by
      rcases max_choice (v x) (v y) with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    have htriAux : v (x + y) ≤ 2 * max (v x) (v y) := by
      calc v (x + y) ≤ v x + v y := v.1.add_le x y
        _ ≤ max (v x) (v y) + max (v x) (v y) := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (v x) (v y) := by ring
    calc PlaceA.norm (.inl v : PlaceA F) (x + y) = v (x + y) ^ v.mult := rfl
      _ ≤ (2 * max (v x) (v y)) ^ v.mult := pow_le_pow_left₀ (apply_nonneg v _) htriAux _
      _ = 2 ^ v.mult * max (v x) (v y) ^ v.mult := mul_pow _ _ _
      _ ≤ PlaceA.bound (.inl v : PlaceA F) 2 * max (v x ^ v.mult) (v y ^ v.mult) :=
        mul_le_mul hb hmax (pow_nonneg (le_max_of_le_left hx) _)
          ((pow_nonneg (by norm_num) _).trans hb)
  · have hpos : 0 < PlaceA.norm (.inr v : PlaceA F) ((((2 : ℕ+) : ℕ) : F)) := by
      exact FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (PNat.ne_zero 2))
    have hb : 1 ≤ PlaceA.bound (.inr v : PlaceA F) 2 := oneLeMax_8 hpos
    have hm : 0 ≤ max (v x) (v y) := le_max_of_le_left (apply_nonneg v x)
    calc PlaceA.norm (.inr v : PlaceA F) (x + y) = v (x + y) := rfl
      _ ≤ max (v x) (v y) := FinitePlace.add_le v x y
      _ = 1 * max (v x) (v y) := (one_mul _).symm
      _ ≤ PlaceA.bound (.inr v : PlaceA F) 2 * max (v x) (v y) := mul_le_mul_of_nonneg_right hb hm
end Arithmetic.IsComplete.NumFieldPlaceCond
end
end

/- P.M32194 -/
section
noncomputable section
namespace Arithmetic.IsComplete.NumFieldPlaceCond
open NumberField Module Arithmetic.IsComplete
variable {F : Type} [Field F] [NumberField F]
/-- 证明 v (n : F) ≤ 1。 -/ private lemma oneBound_13 (v : FinitePlace F) (n : ℕ) : v (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F v.maximalIdeal (n : 𝓞 F)
/-- 证明 v ((N : ℕ) : F) 为正。 -/ private lemma valuePos_157 (v : FinitePlace F) (N : ℕ+) : 0 < v ((N : ℕ) : F) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)
/-- 给出 PlaceA.bound (Sum.inl v : PlaceA F) N 的等价表达式。 -/ private lemma placeEqMult_2 (v : InfinitePlace F) (N : ℕ+) :
    PlaceA.bound (Sum.inl v : PlaceA F) N = ((N : ℕ) : ℝ) ^ v.mult := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  simp only [PlaceA.bound, PlaceA.norm, InfinitePlace.map_natCast]
  exact max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)
/-- 给出 PlaceA.bound (Sum.inr v : PlaceA F) N 的等价表达式。 -/ private lemma placeEq_11 (v : FinitePlace F) (N : ℕ+) :
    PlaceA.bound (Sum.inr v : PlaceA F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 := valuePos_157 v N
  have h1 := oneBound_13 v (N : ℕ)
  simp only [PlaceA.bound, PlaceA.norm]
  exact max_eq_right (h1.trans (one_le_inv₀ h0 |>.mpr h1))
/-- 证明 1 ≤ w.bound N。 -/ theorem oneLeBound (w : PlaceA F) (N : ℕ+) : 1 ≤ w.bound N := by
  rcases w with v | v
  · rw [placeEqMult_2]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  · rw [placeEq_11]
    exact (one_le_inv₀ (valuePos_157 v N)).mpr (oneBound_13 v _)
/-- 证明 w.bound (N * N') = w.bound N * w.bound N'。 -/ theorem boundEq_2 (w : PlaceA F) (N N' : ℕ+) : w.bound (N * N') = w.bound N * w.bound N' := by
  rcases w with v | v
  · simp only [placeEqMult_2, PNat.mul_coe, Nat.cast_mul, mul_pow]
  · simp only [placeEq_11, PNat.mul_coe, Nat.cast_mul, map_mul, mul_inv]
/-- 证明 w.logNorm 非负。 -/ theorem logNonneg_3 (w : PlaceA F) : 0 ≤ w.logNorm := by
  rcases w with v | v
  · exact le_rfl
  · exact Real.log_natCast_nonneg _
/-- 证明 w.logNorm ≤ Real.log (w.bound N)。 -/ theorem logBound_332 (w : PlaceA F) (N : ℕ+) (h : w.bound N ≠ 1) : w.logNorm ≤ Real.log (w.bound N) := by
  rcases w with v | v
  · exact Real.log_nonneg (oneLeBound _ N)
  · rw [placeEq_11] at h ⊢
    have hN : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have key := FinitePlace.apply_mul_absNorm_pow_eq_one v hN
    simp only [map_natCast] at key
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {((N : ℕ) : 𝓞 F)})
    have hm : m ≠ 0 := by
      rintro hm
      rw [hm, pow_zero, mul_one] at key
      exact h (by rw [key, inv_one])
    have hinv : (v ((N : ℕ) : F))⁻¹ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m :=
      inv_eq_of_mul_eq_one_right key
    have hA : (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    rw [hinv]
    exact Real.log_le_log (by linarith) (le_self_pow₀ hA hm)
end Arithmetic.IsComplete.NumFieldPlaceCond
end
end

/- P.M05264 -/
section
noncomputable section
namespace Arithmetic.IsComplete.IsLocalRingDerivationCond
open IsLocalRing Matrix
/-- 证明左端属于 I。 -/ theorem sumMemI {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (d : Derivation ℤ R R)
    (a q : ι → R) (hq : ∀ k, q k ∈ I) : d (∑ k, a k * q k) - ∑ k, a k * d (q k) ∈ I := by
  have h : d (∑ k, a k * q k) - ∑ k, a k * d (q k) = ∑ k, q k * d (a k) := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hq k)
/-- 证明 b k ∈ I。 -/ theorem iMembership_5 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (I : Ideal R) (D : Matrix ι ι R)
    (hD : IsUnit D.det) (b : ι → R) (hb : ∀ j, (b ᵥ* D) j ∈ I) (k : ι) : b k ∈ I := by
  have h : b = (b ᵥ* D) ᵥ* D⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv D hD, vecMul_one]
  rw [h]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hb j)
/-- 选取 l 使 (M.submatrix id l).det ≠ 0。 -/ theorem submatrixNeZero {K : Type} [Field K] {r n : ℕ} (M : Matrix (Fin r) (Fin n) K)
    (hM : LinearIndependent K M.row) : ∃ l : Fin r ↪ Fin n, (M.submatrix id l).det ≠ 0 := by
  have hrank : M.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hM, Fintype.card_fin]
  obtain ⟨κ, a, ha, hspanA, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, hspanA, ← rank_eq_finrank_span_cols, hrank]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hcols : LinearIndependent K (M.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero
end Arithmetic.IsComplete.IsLocalRingDerivationCond
namespace Arithmetic.IsComplete
open IsLocalRing Matrix IsLocalRingDerivationCond
/-- 证明条件 IsLocalRingDerivationCond。 -/ theorem maximalIdealIdeal : IsLocalRingDerivationCond := by
  intro R _ _ n r δ p z hp hdetAux hz
  have hpmAux : ∀ k, p k ∈ maximalIdeal R := fun k => hp ▸ Ideal.subset_span (Set.mem_range_self k)
  have hza : ∀ i, ∃ a : Fin n → R, ∑ k, a k * p k = z i := fun i =>
    Ideal.mem_span_range_iff_exists_fun.1 (hp ▸ hz.1 i)
  choose a ha using hza
  let Z : Matrix (Fin r) (Fin n) (ResidueField R) := (Matrix.of fun i j => δ j (z i)).map (residue R)
  have hrows : LinearIndependent (ResidueField R) Z.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    choose c hc using fun i => residue_surjective (g i)
    let b : Fin n → R := fun k => ∑ i, c i * a i k
    have hsum : ∑ i, c i * z i = ∑ k, b k * p k := by
      simp only [b, ← ha, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have mulLeAdd : ∀ j, ∑ i, c i * δ j (z i) ∈ maximalIdeal R := by
      intro j
      rw [← residue_eq_zero_iff]
      have := congrFun hg j
      simpa [Z, hc] using this
    have algebraMapAux_157 : ∀ j, (b ᵥ* Matrix.of fun k j => δ j (p k)) j ∈ maximalIdeal R := by
      intro j
      have h1 := sumMemI _ (δ j) c z hz.1
      have h2 := sumMemI _ (δ j) b p hpmAux
      have h3 : (b ᵥ* Matrix.of fun k j => δ j (p k)) j = ∑ i, c i * δ j (z i)
          + (δ j (∑ i, c i * z i) - ∑ i, c i * δ j (z i)) - (δ j (∑ k, b k * p k) - ∑ k, b k * δ j (p k)) := by
        rw [hsum]
        simp only [vecMul, dotProduct, of_apply]
        abel
      rw [h3]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (mulLeAdd j) h1) h2
    have hb : ∀ k, b k ∈ maximalIdeal R := iMembership_5 _ _ hdetAux b algebraMapAux_157
    have hm2Aux : ∑ i, c i * z i ∈ maximalIdeal R ^ 2 := by
      rw [hsum, pow_two]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hb k) (hpmAux k)
    intro i
    rw [← hc i]
    exact (residue_eq_zero_iff _).2 (hz.2 c hm2Aux i)
  obtain ⟨l, hl⟩ := submatrixNeZero Z hrows
  refine ⟨l, ?_⟩
  rw [← residue_ne_zero_iff_isUnit, arithmeticEqMvPoly, RingHom.map_det]
  convert hl using 2
  ext i m
  simp [Z]
end Arithmetic.IsComplete
end
end

/- P.M31142 -/
section
noncomputable section
namespace Arithmetic.IsComplete.NumFieldPlaceCond
open NumberField Module Arithmetic.IsComplete
variable {F : Type} [Field F] [NumberField F]
/-- 证明 ⨆ i, f i ^ n = (⨆ i, f i) ^ n。 -/ private lemma powEq_413 {ι : Type} [Finite ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun i ↦ pow_le_pow_left₀ (hf i) (Finite.le_ciSup_of_le i le_rfl) n) ?_
  rw [← hj]
  exact Finite.le_ciSup_of_le j le_rfl
/-- 证明关于支撑的条件。 -/ private lemma finitePlaceHasFiniteMulSupport {ι : Type} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : FinitePlace F ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty {j // x j ≠ 0} := ⟨⟨i₀, hi₀⟩⟩
  have H : (fun v : FinitePlace F ↦ ⨆ j : {j // x j ≠ 0}, v (x j)).HasFiniteMulSupport :=
    .iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  by_cases h : x j = 0
  · rw [h, map_zero]
    exact Real.iSup_nonneg_of_nonnegHomClass ..
  · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
/-- 给出 Height.logHeight x 的等价表达式。 -/ theorem heightEqPlace {ι : Type} [Fintype ι] {x : ι → F} (hx : x ≠ 0) :
    Height.logHeight x = ∑ᶠ w : PlaceA F, Real.log (⨆ i, w.norm (x i)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin (v : FinitePlace F) : 0 < ⨆ i, v (x i) :=
    (FinitePlace.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have H := Height.mulHeight_ne_zero x
  rw [NumberField.mulHeight_eq hx] at H
  rw [sumEqInfinitePlace_2]
  · simp only [PlaceA.norm]
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
      Real.log_mul (left_ne_zero_of_mul H) (right_ne_zero_of_mul H), Real.log_finprod hfin,
      Real.log_prod fun v _ ↦ (pow_pos ((v.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [powEq_413 (fun i ↦ apply_nonneg v (x i)) v.mult]
  · refine (finitePlaceHasFiniteMulSupport hx).subset fun v hvAux ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hvAux ⊢
    exact fun h ↦ hvAux (by simp [PlaceA.norm, h])
end Arithmetic.IsComplete.NumFieldPlaceCond
end
end

/- P.M13087 -/
section
noncomputable section
namespace Arithmetic.IsComplete
namespace FormallySmoothDerivationCond
/-- 用结构映射定义 residualPow。 -/ def residualPow {A R : Type} [CommRing A] [CommRing R] [Algebra A R] (d : Derivation ℤ A A) :
    A →+* TrivSqZeroExt R R where
  toFun a := TrivSqZeroExt.inl (algebraMap A R a) + TrivSqZeroExt.inr (algebraMap A R (d a))
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        Derivation.leibniz, smul_eq_mul, map_add, map_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_zero, zero_add]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp
      simp only [Algebra.smul_def, mul_one]
end FormallySmoothDerivationCond
open FormallySmoothDerivationCond in
/-- 证明条件 FormallySmoothDerivationCond。 -/ theorem trivSqZeroExtResidualByPow : FormallySmoothDerivationCond := by
  intro A R _ _ _ _ d
  let _ : Algebra A (TrivSqZeroExt R R) := (residualPow d).toAlgebra
  let g : TrivSqZeroExt R R →ₐ[A] R :=
    { toFun := TrivSqZeroExt.fst
      map_one' := rfl
      map_mul' := fun x y => by simp
      map_zero' := rfl
      map_add' := fun x y => rfl
      commutes' := fun a => by simp [RingHom.algebraMap_toAlgebra, residualPow] }
  have hsurj : Function.Surjective g := fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : TrivSqZeroExt R R →+* R)) := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    rw [pow_two (RingHom.ker (g : TrivSqZeroExt R R →+* R)), Ideal.mul_le]
    intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx', hy']
  let σ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A R) g hsurj hnil
  have hσ : ∀ x, (σ x).fst = x := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A R) g hsurj hnil x
  let D : R →+ R := AddMonoidHom.mk' (fun x => (σ x).snd) fun x y => by
    rw [map_add]
    rfl
  refine ⟨Derivation.mk' D.toIntLinearMap fun x y => ?_, fun a => ?_⟩
  · change (σ (x * y)).snd = x • (σ y).snd + y • (σ x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hσ, hσ]
    simp
    ring
  · change (σ (algebraMap A R a)).snd = _
    rw [σ.commutes]
    simp [RingHom.algebraMap_toAlgebra, residualPow]
    simp only [Algebra.smul_def, mul_one]
end Arithmetic.IsComplete
end
end

end
