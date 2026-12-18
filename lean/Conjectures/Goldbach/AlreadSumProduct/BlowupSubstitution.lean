import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination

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

/-! 控制局部坐标代换产生的次数变化。控制超椭圆型方程的高度。控制参数化方程中各项常数的依赖。 -/

/- P.M15260 -/
section
namespace Corollaries
open NumberField IsDedekindDomain Module Polynomial AbcStatement
/-- 用有限和定义 rangeCoeff。 -/ def rangeCoeff {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)
/-- 用次数定义 rootSetNcard。 -/ noncomputable def rootSetNcard {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0
/-- 要求存在满足条件的实数 c。 -/ def LogMaxCond_2 : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)
/-- 要求存在满足条件的实数 c。 -/ def NatDegreeCoeffCond_6 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ rootSetNcard ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → rangeCoeff n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)
/-- 要求存在满足条件的实数 c。 -/ def NatDegreePrimeCond_2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ rootSetNcard ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      rangeCoeff n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)
/-- 要求存在满足条件的自然数 c。 -/ def RootSetNcardCond : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c
/-- 规定条件 LogMaxCond_2。 -/ def UniformCond_11 : Prop := Uniform → LogMaxCond_2
/-- 规定条件 NatDegreeCoeffCond_6。 -/ def UniformCond_2 : Prop := Uniform → NatDegreeCoeffCond_6
/-- 规定条件 NatDegreePrimeCond_2。 -/ def UniformCond_9 : Prop := Uniform → NatDegreePrimeCond_2
/-- 规定条件 RootSetNcardCond。 -/ def UniformCond_10 : Prop := Uniform → RootSetNcardCond
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 用绝对范数定义 logIdeal_2。 -/ noncomputable def logIdeal_2 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
/-- 规定 v.valuation F x ≤ 1。 -/ def ValCond_5 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1
/-- 规定 x ≠ 0 等条件。 -/ def ValCond_11 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1
/-- 要求存在 w 使 w ≠ 0。 -/ def ValCond_10 (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1
/-- 规定所列情形至少成立一种。 -/ def ValCond_40 (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1
/-- 用有限和定义 rangeNatDegree_4。 -/ noncomputable def rangeNatDegree_4 (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)
end Field
/-- 限制 ht u 的上界。 -/ def NumFieldFinrankCond_279 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      ValCond_11 S u → ValCond_11 S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + logIdeal_2 S)
/-- 要求存在 c 使 NumFieldFinrankCond_279 d c。 -/ def CorollariesCond_557 : Prop := ∀ d, ∃ c, NumFieldFinrankCond_279 d c
/-- 规定条件 CorollariesCond_557。 -/ def RelativeInequalityAllDegreesAt_2 : Prop := RelativeInequalityAllDegreesAt 1 → CorollariesCond_557
/-- 限制 ht x 的上界。 -/ def NumFieldFinrankCond_109 (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      ValCond_5 S x → ValCond_5 S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)| + logIdeal_2 S)
/-- 规定符合约束的对象存在。 -/ def Superelliptic : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, NumFieldFinrankCond_109 d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, NumFieldFinrankCond_109 d k {2} c)
/-- 规定条件 Superelliptic。 -/ def UniformSuperellipticCond : Prop := Uniform → Superelliptic
/-- 限制 ht (x / z) 的上界。 -/ def NumFieldFinrankCond_92 (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ rootSetNcard (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → ValCond_11 S w → z ≠ 0 →
      ValCond_5 S x → ValCond_5 S z → rangeCoeff n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (logIdeal_2 S + ht μ) +
        c * (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)|)
/-- 要求存在 c 使 NumFieldFinrankCond_92 d n ε c。 -/ def CorollariesCond_548 : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, NumFieldFinrankCond_92 d n ε c
/-- 规定条件 CorollariesCond_548。 -/ def UniformCond_7 : Prop := Uniform → CorollariesCond_548
/-- 限制 ht (a * x ^ p / (c * z ^ r)) 的上界。 -/ def NumFieldFinrankCond_226 (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      ValCond_5 S x → ValCond_5 S y → ValCond_5 S z → ValCond_40 S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + logIdeal_2 S)
/-- 要求存在 K 使 NumFieldFinrankCond_226 d K。 -/ def CorollariesCond_600 : Prop := ∀ d, ∃ K, NumFieldFinrankCond_226 d K
/-- 规定条件 CorollariesCond_600。 -/ def RelativeInequalityAllDegreesAt_3 : Prop := RelativeInequalityAllDegreesAt (1 / 50) → CorollariesCond_600
/-- 要求存在 k 等，使所列约束同时成立。 -/ def NumFieldHeightOneSpectrum_99 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → ValCond_10 S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * logIdeal_2 S + 2 * r * (1 + Real.log |(discr F : ℝ)|)
/-- 限制 Real.log |(discr L : ℝ)| 的上界。 -/ def NumFieldIntermediateField_2 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)
/-- 规定条件 NumFieldFinrankCond_279 d (|A| + 5)。 -/ def RelativeInequalityAtCond_8 : Prop := ∀ (d : ℕ) (A : ℝ), RelativeAt d 1 A → NumFieldFinrankCond_279 d (|A| + 5)
/-- 限制 ht x 的上界。 -/ def NumFieldFinrankCond_240 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      ValCond_5 S x → ValCond_5 S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logIdeal_2 S)
/-- 限制 ht x 的上界。 -/ def NumFieldFinrankCond_188 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      ValCond_5 S α₁ → ValCond_5 S α₂ → ValCond_5 S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logIdeal_2 S)
/-- 要求存在 c 使 NumFieldFinrankCond_188 d c。 -/ def CorollariesCond_302 : Prop := CorollariesCond_557 → ∀ d, ∃ c, NumFieldFinrankCond_188 d c
/-- 要求存在 c 使 NumFieldFinrankCond_240 d c。 -/ def CorollariesCond_469 : Prop :=
  NumFieldHeightOneSpectrum_99 → NumFieldIntermediateField_2 → (∀ d, ∃ c, NumFieldFinrankCond_188 d c) → ∀ d, ∃ c, NumFieldFinrankCond_240 d c
/-- 要求存在满足所列约束的 c。 -/ def CorollariesCond_590 : Prop :=
  NumFieldHeightOneSpectrum_99 → NumFieldIntermediateField_2 → (∀ d, ∃ c, NumFieldFinrankCond_240 d c) →
    ∀ d k, 3 ≤ k → ∃ c, NumFieldFinrankCond_109 d k {2} c
/-- 限制 ht x 的上界。 -/ def NumFieldFinrankCond_106 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → ValCond_5 S x → x ≠ e₁ → x ≠ e₂ →
      ValCond_10 S m (x - e₁) → ValCond_10 S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + logIdeal_2 S)
/-- 规定 NumFieldFinrankCond_106 的适用条件。 -/ def RelativeInequalityAtCond_9 : Prop := ∀ (d : ℕ) (A : ℝ), RelativeAt d (1 / 4) A → NumFieldFinrankCond_106 d (20 * |A| + 100)
/-- 要求存在满足所列不等式的 c。 -/ def CorollariesCond_444 : Prop :=
  NumFieldIntermediateField_2 → (∀ d, ∃ c, NumFieldFinrankCond_106 d c) →
    ∀ d k, 2 ≤ k → ∃ c, NumFieldFinrankCond_109 d k {m | 3 ≤ m} c
/-- 规定条件 UniformCond_7。 -/ def UniformCondCond_5 : Prop := NumFieldIntermediateField_2 → UniformCond_7
/-- 规定 NumFieldFinrankCond_226 的适用条件。 -/ def RelativeInequalityAtCond_10 : Prop := ∀ (d : ℕ) (A : ℝ), RelativeAt d (1 / 50) A → NumFieldFinrankCond_226 d (1000 * |A| + 5000)
/-- 规定条件 LogMaxCond_2。 -/ def CorollariesCond_370 : Prop := (∃ c, NumFieldFinrankCond_109 1 3 {2} c) → LogMaxCond_2
/-- 规定条件 NatDegreeCoeffCond_6。 -/ def CorollariesCond_319 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, NumFieldFinrankCond_92 1 n 1 c) → NatDegreeCoeffCond_6
/-- 规定条件 NatDegreePrimeCond_2。 -/ def CorollariesCond_340 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, NumFieldFinrankCond_92 1 n 1 c) → NatDegreePrimeCond_2
/-- 规定条件 RootSetNcardCond。 -/ def CorollariesCond_424 : Prop := NumFieldIntermediateField_2 → (∀ d, ∃ c, NumFieldFinrankCond_106 d c) → RootSetNcardCond
/-- 证明条件 RelativeInequalityAllDegreesAt_2。 -/ theorem corollariesAux_458 (h : RelativeInequalityAtCond_8) : RelativeInequalityAllDegreesAt_2 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩
/-- 证明条件 UniformSuperellipticCond。 -/ theorem onePos_9 (h1 : NumFieldHeightOneSpectrum_99) (h2 : NumFieldIntermediateField_2) (h3 : RelativeInequalityAtCond_8)
    (h3a : CorollariesCond_302) (h4 : CorollariesCond_469) (h5 : CorollariesCond_590)
    (h6Aux : RelativeInequalityAtCond_9) (h7 : CorollariesCond_444) : UniformSuperellipticCond := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, h6Aux d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (corollariesAux_458 h3 (hU 1 one_pos))))⟩
/-- 证明条件 UniformCond_11。 -/ theorem uniformCond_15 (h1 : NumFieldHeightOneSpectrum_99) (h2 : NumFieldIntermediateField_2) (h3 : RelativeInequalityAtCond_8)
    (h3a : CorollariesCond_302) (h4 : CorollariesCond_469) (h5 : CorollariesCond_590)
    (h6Aux : RelativeInequalityAtCond_9) (h7 : CorollariesCond_444) (h8Aux : CorollariesCond_370) :
    UniformCond_11 := fun hU =>
  h8Aux ((onePos_9 h1 h2 h3 h3a h4 h5 h6Aux h7 hU).2 1 3 le_rfl)
/-- 证明条件 UniformCond_7。 -/ theorem uniformCond_13 (h2 : NumFieldIntermediateField_2) (h : UniformCondCond_5) :
    UniformCond_7 := h h2
/-- 证明条件 UniformCond_2。 -/ theorem uniformCond_10 (h2 : NumFieldIntermediateField_2) (h : UniformCondCond_5) (hd : CorollariesCond_319) :
    UniformCond_2 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)
/-- 证明条件 UniformCond_9。 -/ theorem uniformCond_11 (h2 : NumFieldIntermediateField_2) (h : UniformCondCond_5)
    (hd : CorollariesCond_340) : UniformCond_9 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)
/-- 证明条件 UniformCond_10。 -/ theorem uniformCond_21 (h2 : NumFieldIntermediateField_2) (h6Aux : RelativeInequalityAtCond_9)
    (hd : CorollariesCond_424) : UniformCond_10 := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, h6Aux d A hA⟩)
/-- 证明条件 RelativeInequalityAllDegreesAt_3。 -/ theorem corollariesAux_472 (h : RelativeInequalityAtCond_10) : RelativeInequalityAllDegreesAt_3 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩
end Corollaries
end

/- P.M99787 -/
section
namespace Corollaries
open NumberField IsDedekindDomain AbcStatement
variable {F : Type} [Field F] [NumberField F]
/-- 证明 (0 : ℝ) < Module.finrank ℚ F。 -/ private lemma finrankStrictBound_3 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos
/-- 证明 ht x 非负。 -/ theorem valNonneg2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 证明 ht (0 : F) = 0。 -/ @[simp] theorem valueEqZero_19 : ht (0 : F) = 0 := by
  simp [ht]
/-- 证明 ht (1 : F) = 0。 -/ @[simp] theorem singleEq_7 : ht (1 : F) = 0 := by
  simp [ht]
/-- 证明 ht x⁻¹ = ht x。 -/ @[simp] theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]
/-- 证明 ht (-x) = ht x。 -/ @[simp] theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]
/-- 证明 ht (x ^ n) = n * ht x。 -/ theorem powEqMul_3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]
/-- 证明 ht (x * y) ≤ ht x + ht y。 -/ theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)
/-- 证明 ht (x / y) ≤ ht x + ht y。 -/ theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← unfoldLogHeightEq y]
  exact mulLeAdd_2 x y⁻¹
/-- 证明 ht (x + y) ≤ ht x + ht y + Real.log 2。 -/ theorem addLeLog_2 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd := finrankStrictBound_3 (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith
/-- 证明 ht (x - y) ≤ ht x + ht y + Real.log 2。 -/ theorem subLeLog (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← unfoldLogHeightEq_2 y]
  exact addLeLog_2 x (-y)
/-- 证明 w (n : F) ≤ 1。 -/ private lemma oneBound_52 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F _ n
/-- 证明 ht (n : F) = Real.log (max |(n : ℝ)| 1)。 -/ theorem natAbsBound (n : ℤ) : ht (n : F) = Real.log (max |(n : ℝ)| 1) := by
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact oneBound_52 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero, InfinitePlace.map_intCast, Int.norm_eq_abs,
    Real.posLog_abs]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ finrankStrictBound_3.ne', ← Real.posLog_abs,
    Real.posLog_eq_log_max_one (abs_nonneg _), max_comm]
/-- 证明 logIdeal_2 S 非负。 -/ theorem logIdealNonneg (S : Finset (HeightOneSpectrum (𝓞 F))) : 0 ≤ logIdeal_2 S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
/-- 证明 logIdeal_2 S ≤ logIdeal_2 T。 -/ theorem logIdealBound_11 {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    logIdeal_2 S ≤ logIdeal_2 T :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)
open Classical in
/-- 估计 logIdeal_2 (S ∪ T) 的上界。 -/ theorem logIdealBound (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    logIdeal_2 (S ∪ T) ≤ logIdeal_2 S + logIdeal_2 T := by
  rw [logIdeal_2, logIdeal_2, logIdeal_2, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)
open Classical in
/-- 区分条件成立与否，分段定义 heightOneSpectrum。 -/ noncomputable def heightOneSpectrum (x : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if h : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite then h.toFinset else ∅
/-- 给出 FinitePlace.mk v x 的等价表达式。 -/ private lemma finitePlaceEqWithZeroMulInt (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = (WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
/-- 证明两组条件等价。 -/ private lemma finitePlaceIffVal_3 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = 1 ↔ v.valuation F x = 1 := by
  rw [finitePlaceEqWithZeroMulInt, NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']
/-- 证明单射性。 -/ private lemma injectiveFinitePlace_2 :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
  fun _ _ h ↦ FinitePlace.mk_eq_iff.mp h
/-- 证明集合的有限性。 -/ private lemma heightOneSpectrumDistinct_10 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | FinitePlace.mk v x ≠ 1}.Finite :=
  Set.Finite.preimage (f := FinitePlace.mk) injectiveFinitePlace_2.injOn (FinitePlace.hasFiniteMulSupport hx)
/-- 证明集合的有限性。 -/ private lemma heightOneSpectrumDistinct_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  simpa only [ne_eq, finitePlaceIffVal_3] using heightOneSpectrumDistinct_10 hx
/-- 证明两组条件等价。 -/ theorem valuationIff_6 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ heightOneSpectrum x ↔ v.valuation F x ≠ 1 := by
  simp only [heightOneSpectrum, heightOneSpectrumDistinct_3 hx, ↓reduceDIte,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
/-- 选取 w 使 w (p : F) < 1。 -/ private lemma oneStrictBound_118 (p : ℕ) (hp : 2 ≤ p) :
    ∃ w : FinitePlace F, w (p : F) < 1 := by
  by_contra! h
  have h1 (w : FinitePlace F) : w (p : F) = 1 :=
    le_antisymm (by simpa using oneBound_52 w p) (h w)
  have hprodA := prod_abs_eq_one (K := F) (x := (p : F)) (by exact_mod_cast (by omega : p ≠ 0))
  rw [finprod_eq_one_of_forall_eq_one h1, mul_one] at hprodA
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    at hprodA
  have : (1 : ℝ) < (p : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by exact_mod_cast hp) Module.finrank_pos.ne'
  linarith
/-- 证明条件 Infinite (HeightOneSpectrum (𝓞 F))。 -/ private lemma infiniteHeightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 F)) := by
  choose w hw using fun p : Nat.Primes ↦ oneStrictBound_118 (F := F) p p.2.two_le
  refine Infinite.of_injective (fun p ↦ (w p).maximalIdeal) fun p q hpq ↦ ?_
  have hw' : w p = w q := FinitePlace.maximalIdeal_injective hpq
  by_contra hNeA
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes p.2 q.2).mpr fun h ↦ hNeA (Subtype.ext h))
  have h1 : ((a * p + b * q : ℤ) : F) = 1 := by rw [hab, Int.cast_one]
  have key : w p ((a * p + b * q : ℤ) : F) < 1 := by
    push_cast
    refine lt_of_le_of_lt (FinitePlace.add_le _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (oneBound_52 _ a)).trans_lt
        (hw p)
    · rw [map_mul, hw']
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (oneBound_52 _ b)).trans_lt
        (hw q)
  rw [h1, map_one] at key
  exact lt_irrefl _ key
/-- 证明 heightOneSpectrum (0 : F) = ∅。 -/ private lemma emptyEq_9 : heightOneSpectrum (0 : F) = ∅ := by
  have := infiniteHeightOneSpectrum (F := F)
  have hinf : ¬ {v : HeightOneSpectrum (𝓞 F) | v.valuation F 0 ≠ 1}.Finite := by
    simpa using Set.infinite_univ (α := HeightOneSpectrum (𝓞 F))
  simp only [heightOneSpectrum, hinf, ↓reduceDIte]
/-- 证明 a ≤ WithZero.exp (-1)。 -/ private lemma aLeWithZero {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega
/-- 化简左端为 e ^ k。 -/ private lemma withZeroMulIntEqPow {e : NNReal} (he : e ≠ 0) (k : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp k) = e ^ k := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl
/-- 以 Real.posLog (FinitePlace.mk v x⁻¹) 作为左端的上界。 -/ private lemma logLePosLog_7 {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hvAux : v.valuation F x ≤ WithZero.exp (-(m : ℤ))) :
    m * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have ha : 0 < FinitePlace.mk v x := FinitePlace.pos_iff.mpr hx
  have hle : FinitePlace.mk v x ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ m)⁻¹ := by
    rw [finitePlaceEqWithZeroMulInt]
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hvAux
    rw [withZeroMulIntEqPow] at this
    have := NNReal.coe_le_coe.mpr this
    simpa [zpow_neg, zpow_natCast] using this
  have hMatrixBound_9 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ m := by positivity
  have hgeAux : (Ideal.absNorm v.asIdeal : ℝ) ^ m ≤ (FinitePlace.mk v x)⁻¹ :=
    (le_inv_comm₀ ha hMatrixBound_9).mp hle
  rw [map_inv₀, ← Real.log_pow]
  exact (Real.log_le_log hMatrixBound_9 hgeAux).trans (le_max_right _ _)
/-- 以 Height.logHeight₁ y 作为有限和的上界。 -/ private lemma posLogLeHeight (y : F) (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ T, Real.posLog (FinitePlace.mk v y) ≤ Height.logHeight₁ y := by
  classical
  have hfin := heightOneSpectrumDistinct_10 hy
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦ Real.posLog (FinitePlace.mk v y))
      ⊆ ↑(T ∪ hfin.toFinset) := by
    intro v hvAux
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro h1
    exact hvAux (by simp only [h1, Real.posLog_one])
  have hfsImpl : ∑ᶠ w : FinitePlace F, Real.posLog (w y) =
      ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset _ hsupp
  rw [NumberField.logHeight₁_eq]
  calc ∑ v ∈ T, Real.posLog (FinitePlace.mk v y)
      ≤ ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, Real.posLog (w y) := hfsImpl.symm
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
/-- 证明 m * logIdeal_2 T ≤ ht x。 -/ theorem logIdealBound_3 {x : F} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ)
    (hT : ∀ v ∈ T, v.valuation F x ≤ WithZero.exp (-(m : ℤ))) : m * logIdeal_2 T ≤ ht x := by
  rw [logIdeal_2, ht, ← Height.logHeight₁_inv, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun v hvAux ↦ logLePosLog_7 hx v m (hT v hvAux)).trans
    (posLogLeHeight x⁻¹ (inv_ne_zero hx) T)
/-- 估计 logIdeal_2 (heightOneSpectrum x) 的上界。 -/ theorem logIdealLeMul (x : F) : logIdeal_2 (heightOneSpectrum x) ≤ 2 * ht x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [emptyEq_9, logIdeal_2]
  set Z := (heightOneSpectrum x).filter (fun v ↦ v.valuation F x < 1)
  set P := (heightOneSpectrum x).filter (fun v ↦ ¬ v.valuation F x < 1)
  have hZImpl : (1 : ℕ) * logIdeal_2 Z ≤ ht x := by
    refine logIdealBound_3 hx Z 1 fun v hvAux ↦ ?_
    exact aLeWithZero (by simpa using hx) (Finset.mem_filter.mp hvAux).2
  have hP : (1 : ℕ) * logIdeal_2 P ≤ ht x⁻¹ := by
    refine logIdealBound_3 (inv_ne_zero hx) P 1 fun v hvAux ↦ ?_
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hvAux
    have hNeA := (valuationIff_6 hx).mp hs
    have hgt : 1 < v.valuation F x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hNeA)
    refine aLeWithZero (by simpa using hx) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  rw [unfoldLogHeightEq] at hP
  have hu := logIdealBound Z P
  rw [Finset.filter_union_filter_not_eq] at hu
  push_cast at hZImpl hP
  linarith
/-- 证明条件 ValCond_5 S y。 -/ theorem ValCond_5.placeSucc {S : Finset (HeightOneSpectrum (𝓞 F))} {y : F} {n : ℕ} (hn : 0 < n)
    (h : ValCond_5 S (y ^ n)) : ValCond_5 S y := by
  intro v hvAux
  have := h v hvAux
  rw [map_pow] at this
  exact (pow_le_one_iff hn.ne').mp this
end Corollaries
end

/- P.M65979 -/
section
namespace Corollaries
open NumberField Polynomial AbcStatement InfinitePlace
open scoped Classical in
/-- 给出 ∏ v : InfinitePlace K, f v ^ v.mult 的等价表达式。 -/ private lemma infinitePlaceEq_5 {K : Type} [Field K] [NumberField K] {M : Type}
    [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ v : InfinitePlace K, f v ^ v.mult = ∏ φ : K →+* ℂ, f (mk φ) := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ => mk φ) (fun φ => f (mk φ))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const,
    card_filter_mk_eq]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
open scoped Classical in
/-- 给出有限积的等价表达式。 -/ private lemma algebraMapEqFinrank_9 {M : Type} [CommMonoid M] (g : (F →+* ℂ) → M) :
    ∏ ψ : L →+* ℂ, g (ψ.comp (algebraMap F L)) = (∏ φ : F →+* ℂ, g φ) ^ Module.finrank F L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap F L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let : Algebra F ℂ := φ.toAlgebra
  rw [← AlgHom.card F L ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)).symm
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext c
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ
    exact ⟨⟨ψ, fun c => by simp [RingHom.algebraMap_toAlgebra, ← hψ]⟩, by simp, rfl⟩
/-- 给出有限积的等价表达式。 -/ private lemma infinitePlaceEq_13 {M : Type} [CommMonoid M] (f : InfinitePlace F → M) :
    ∏ w : InfinitePlace L, f (w.comap (algebraMap F L)) ^ w.mult =
      (∏ v : InfinitePlace F, f v ^ v.mult) ^ Module.finrank F L := by
  rw [infinitePlaceEq_5 (fun w : InfinitePlace L => f (w.comap (algebraMap F L))),
    infinitePlaceEq_5 f]
  simp_rw [comap_mk]
  exact algebraMapEqFinrank_9 (fun φ => f (mk φ))
/-- 给出 mulHeight 的计算公式。 -/ private lemma heightEqInfinitePlace_2 {K : Type} [Field K] [NumberField K] (z : Fin 2 → 𝓞 K)
    (hz : (fun i => (z i : K)) ≠ 0) :
    Height.mulHeight (fun i => (z i : K)) * (Ideal.span (Set.range z)).absNorm =
      ∏ v : InfinitePlace K, (⨆ i, v (z i)) ^ v.mult := by
  have hz' : z ≠ 0 := fun h => hz (by ext i; simp [h])
  rw [NumberField.mulHeight_eq hz, mul_assoc, mul_comm (∏ᶠ v : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hz', mul_one]
/-- 给出 Height.mulHeight₁ (algebraMap F L x) 的等价表达式。 -/ private lemma heightEq_9 (x : F) :
    Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight₁ x ^ Module.finrank F L := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set y : Fin 2 → 𝓞 F := ![a, (n : 𝓞 F)] with hy
  set y' : Fin 2 → 𝓞 L := fun i => algebraMap (𝓞 F) (𝓞 L) (y i) with hy'
  have hcoe : ∀ i, ((y' i : 𝓞 L) : L) = algebraMap F L (y i : F) := fun _ => rfl
  have hAddBound_16 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hltA : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hF : Height.mulHeight₁ x = Height.mulHeight (fun i => (y i : F)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hAddBound_16]
    congr 1
    ext i
    fin_cases i <;> simp [hy, ha]
  have hL : Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight (fun i => (y' i : L)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hltA]
    congr 1
    ext i
    fin_cases i <;> simp [hcoe, hy, ← ha]
  have nonnegGt : (fun i => (y i : F)) ≠ 0 := fun h => hAddBound_16 (by simpa [hy] using congrFun h 1)
  have hyL : (fun i => (y' i : L)) ≠ 0 := fun h => hltA (by simpa [hcoe, hy] using congrFun h 1)
  have hspanA : Ideal.span (Set.range y') =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hnorm : (Ideal.span (Set.range y')).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ Module.finrank F L := by
    rw [hspanA, Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hprodA : ∏ w : InfinitePlace L, (⨆ i, w (y' i)) ^ w.mult =
      (∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult) ^ Module.finrank F L := by
    rw [← infinitePlaceEq_13 (fun v : InfinitePlace F => ⨆ i, v (y i))]
    simp_rw [hcoe, comap_apply]
  have iooCarrier := heightEqInfinitePlace_2 y nonnegGt
  have eL := heightEqInfinitePlace_2 y' hyL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h
    have h1 := h (y 1) (Set.mem_range_self 1)
    simp only [hy, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact hAddBound_16 (by exact_mod_cast congrArg (fun c : 𝓞 F => (c : F)) h1)
  rw [hL, hF]
  rw [hprodA, ← iooCarrier, hnorm, Nat.cast_pow, mul_pow] at eL
  exact mul_right_cancel₀ (pow_ne_zero _ hN) eL
/-- 证明 ht (algebraMap F L x) = ht x。 -/ theorem algebraMapEq_10 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have hd : (Module.finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [ht, ht, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    heightEq_9, Real.log_pow, ← Module.finrank_mul_finrank ℚ F L, Nat.cast_mul]
  field_simp
/-- 估计 max (v ρ) 1 的上界。 -/ private lemma maxBound_11 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {n : ℕ} (c : ℕ → K)
    {ρ : K} (hρ : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i) :
    max (v ρ) 1 ≤ 2 * ∏ i ∈ Finset.range n, max (v (c i)) 1 := by
  set B := ∏ i ∈ Finset.range n, max (v (c i)) 1 with hB
  have hB1 : 1 ≤ B := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  have hCBd2 : ∀ i ∈ Finset.range n, v (c i) ≤ B := fun i hi =>
    Finset.le_prod_max_one hi fun i => v (c i)
  refine max_le ?_ (by linarith)
  by_contra hlt
  rw [not_le] at hlt
  set r := v ρ with hr
  have hr0 : 0 < r := by linarith
  have hpowA : r ^ n ≤ B * ∑ i ∈ Finset.range n, r ^ i := by
    rw [Finset.mul_sum]
    calc r ^ n = v (ρ ^ n) := (map_pow v ρ n).symm
      _ = v (∑ i ∈ Finset.range n, c i * ρ ^ i) := by rw [hρ, AbsoluteValue.map_neg]
      _ ≤ ∑ i ∈ Finset.range n, v (c i * ρ ^ i) := v.sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, B * r ^ i := Finset.sum_le_sum fun i hi => by
        rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_right (hCBd2 i hi) (by positivity)
  have hgeom : (∑ i ∈ Finset.range n, r ^ i) * (r - 1) = r ^ n - 1 := geom_sum_mul r n
  have hrn : 0 < r ^ n := by positivity
  have h1 : r ^ n * (r - 1) ≤ B * (r ^ n - 1) := by
    rw [← hgeom, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpowA (by linarith)
  have h2 : r ^ n * B ≤ r ^ n * (r - 1) := mul_le_mul_of_nonneg_left (by linarith) hrn.le
  linarith
/-- 估计 max (v ρ) 1 的上界。 -/ private lemma maxLeRange_5 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvAux : IsNonarchimedean v) {n : ℕ} (c : ℕ → K) {ρ : K}
    (hρ : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i) :
    max (v ρ) 1 ≤ ∏ i ∈ Finset.range n, max (v (c i)) 1 := by
  set B := ∏ i ∈ Finset.range n, max (v (c i)) 1 with hB
  have hB1 : 1 ≤ B := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  have hCBd2 : ∀ i ∈ Finset.range n, v (c i) ≤ B := fun i hi =>
    Finset.le_prod_max_one hi fun i => v (c i)
  refine max_le ?_ hB1
  by_contra hlt
  rw [not_le] at hlt
  set r := v ρ with hr
  have hr1 : 1 ≤ r := by linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at hρ
  have hs : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have hsum : v (∑ i ∈ Finset.range n, c i * ρ ^ i) ≤ B * r ^ (n - 1) := by
    refine (hvAux.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun i hi => ?_)
    rw [map_mul, map_pow]
    exact mul_le_mul (hCBd2 i hi)
      (pow_le_pow_right₀ hr1 (by have := Finset.mem_range.mp hi; omega)) (by positivity)
      (by linarith)
  have hrn : r ^ n = r * r ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have submodZMod_125 : v (ρ ^ n) = r ^ n := map_pow v ρ n
  rw [hρ, AbsoluteValue.map_neg] at submodZMod_125
  have hpos : 0 < r ^ (n - 1) := by positivity
  have : B * r ^ (n - 1) < r * r ^ (n - 1) := mul_lt_mul_of_pos_right hlt hpos
  linarith
open Height AdmissibleAbsValues in
/-- 证明关于支撑的条件。 -/ private lemma nonarchAbsValMax {K : Type} [Field K] [AdmissibleAbsValues K] (x : K) :
    (fun v : nonarchAbsVal ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  exact (hasFiniteMulSupport hx).max Function.hasFiniteMulSupport_one
open Height AdmissibleAbsValues in
/-- 估计 mulHeight₁ ρ 的上界。 -/ private lemma heightLeRange {K : Type} [Field K] [AdmissibleAbsValues K] {n : ℕ} (c : ℕ → K)
    {ρ : K} (hρ : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i) :
    mulHeight₁ ρ ≤ 2 ^ totalWeight K * ∏ i ∈ Finset.range n, mulHeight₁ (c i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ => nonarchAbsValMax (c i), ← Multiset.prod_map_prod,
    ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ => by positivity
  · exact Multiset.prod_map_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ =>
      maxBound_11 v c hρ
  · exact finprod_le_finprod₀ (nonarchAbsValMax ρ) (fun _ => by positivity)
      (Function.HasFiniteMulSupport.prod (fun i => nonarchAbsValMax (c i)) _) fun v =>
      maxLeRange_5 (isNonarchimedean _ v.prop) c hρ
/-- 证明 ht ρ ≤ rangeNatDegree_4 f + Real.log 2。 -/ theorem logBound_60 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {f : F[X]} (hf : f.Monic) {ρ : L} (hρ : aeval ρ f = 0) :
    ht ρ ≤ rangeNatDegree_4 f + Real.log 2 := by
  set n := f.natDegree with hn
  set c : ℕ → L := fun i => algebraMap F L (f.coeff i) with hc
  have hLamBd4 : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_smul] at hρ
    simp only [Algebra.smul_def] at hρ
    linear_combination hρ
  have diffExp : Height.logHeight₁ ρ ≤
      Module.finrank ℚ L * Real.log 2 + ∑ i ∈ Finset.range n, Height.logHeight₁ (c i) := by
    have hm := heightLeRange c hLamBd4
    rw [NumberField.totalWeight_eq_finrank L] at hm
    simp only [Height.logHeight₁_eq_log_mulHeight₁]
    calc Real.log (Height.mulHeight₁ ρ)
        ≤ Real.log (2 ^ Module.finrank ℚ L * ∏ i ∈ Finset.range n, Height.mulHeight₁ (c i)) :=
          Real.log_le_log (Height.mulHeight₁_pos _) hm
      _ = _ := by
          rw [Real.log_mul (by positivity)
            (Finset.prod_ne_zero_iff.mpr fun i _ => Height.mulHeight₁_ne_zero (c i)),
            Real.log_pow, Real.log_prod fun i _ => Height.mulHeight₁_ne_zero (c i)]
  have hd : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : rangeNatDegree_4 f = ∑ i ∈ Finset.range n, ht (c i) := by
    rw [rangeNatDegree_4, ← hn, Finset.sum_range_succ, hf.coeff_natDegree]
    simp only [hc, algebraMapEq_10]
    rw [ht, Height.logHeight₁_one, zero_div, add_zero]
  rw [hsum]
  simp only [ht, ← Finset.sum_div]
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith
end Corollaries
end

/- P.M97410 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.DetFromBlocksInvOfEqNonsingInvTheory
open Matrix
/-- 用矩阵定义 matrixAux_663。 -/ def matrixAux_663 {R : Type} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R) (a c : Fin s → R) (α : R) :
    Matrix (Fin s ⊕ Unit) (Fin s ⊕ Unit) R :=
  Matrix.fromBlocks M (Matrix.of fun j _ => c j) (Matrix.of fun _ j => a j) (Matrix.of fun _ _ => α)
/-- 给出 (matrixAux_663 M a c α).map f 的等价表达式。 -/ theorem matrixEq_1337 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {s : ℕ} (M : Matrix (Fin s) (Fin s) R)
    (a c : Fin s → R) (α : R) : (matrixAux_663 M a c α).map f = matrixAux_663 (M.map f) (f ∘ a) (f ∘ c) (f α) := by
  ext (i | i) (j | j) <;> simp [matrixAux_663]
/-- 给出 f (matrixAux_663 M a c α).det 的等价表达式。 -/ theorem matrixEq_585 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) (a c : Fin s → R) (α : R) :
    f (matrixAux_663 M a c α).det = (matrixAux_663 (M.map f) (f ∘ a) (f ∘ c) (f α)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, matrixEq_1337]
/-- 选取满足所列约束的 y。 -/ theorem evalE30 {K : Type} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0)
    (a : Fin s → K) : ∃ y : Fin s → K, ∀ j, a j + ∑ j', y j' * M j' j = 0 := by
  refine ⟨vecMul (-a) M⁻¹, fun j => ?_⟩
  have h : vecMul (vecMul (-a) M⁻¹) M = -a := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), vecMul_one]
  have hj := congrFun h j
  have e : ∑ j', (vecMul (-a) M⁻¹) j' * M j' j = (vecMul (vecMul (-a) M⁻¹) M) j := rfl
  rw [e, hj, Pi.neg_apply, add_neg_cancel]
/-- 给出 (α + ∑ j, y j * c j) * M.det 的等价表达式。 -/ theorem detEqMatrix_6 {K : Type} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0) (a c : Fin s → K)
    (α : K) (y : Fin s → K) (hy : ∀ j, a j + ∑ j', y j' * M j' j = 0) :
    (α + ∑ j, y j * c j) * M.det = (matrixAux_663 M a c α).det := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let _ : Invertible M := M.invertibleOfIsUnitDet hu
  have toExt19 : vecMul y M = -a := by
    funext j
    have := hy j
    simp only [vecMul, dotProduct, Pi.neg_apply]
    linear_combination this
  have hy' : y = vecMul (-a) M⁻¹ := by
    rw [← toExt19, vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
  rw [matrixAux_663, det_fromBlocks₁₁, invOf_eq_nonsing_inv, mul_comm]
  simp only [det_unique]
  congr 1
  rw [hy']
  simp only [Matrix.sub_apply, of_apply, Matrix.mul_apply, vecMul, dotProduct, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul, sub_eq_add_neg]
/-- 证明两组条件等价。 -/ theorem matrixIff_34 {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] (N : Matrix σ ι K) : (∀ v : σ → K, ∃ x, N *ᵥ x = v) ↔ ∃ R : Matrix ι σ K, N * R = 1 := by
  constructor
  · intro h
    choose x hx using fun i : σ => h (Pi.single i 1)
    refine ⟨Matrix.of fun k i => x i k, ?_⟩
    ext j i
    have := congrFun (hx i) j
    simp only [mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, of_apply, this, Matrix.one_apply, Pi.single_apply]
  · rintro ⟨R, hR⟩ v
    exact ⟨R *ᵥ v, by rw [mulVec_mulVec, hR, one_mulVec]⟩
/-- 证明两组条件等价。 -/ theorem vEq_65 {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] (N : Matrix σ ι K) (D : σ → K) (hD : ∀ i, D i ≠ 0) :
    (∃ R : Matrix ι σ K, N * R = Matrix.diagonal D) ↔ ∀ v : σ → K, ∃ x, N *ᵥ x = v := by
  rw [matrixIff_34]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R * Matrix.diagonal D⁻¹, ?_⟩
    rw [← Matrix.mul_assoc, hR, diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.one_apply, Pi.inv_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (hD i)
    · rfl
  · rintro ⟨R, hR⟩
    exact ⟨R * Matrix.diagonal D, by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]⟩
end Arithmetic.Variants.TowerComparisons.SubEqCases.DetFromBlocksInvOfEqNonsingInvTheory
end
end

/- P.M30053 -/
section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.NilpotentIffMemPrimePowerBasisAuxTheory
open Polynomial
variable {A : Type} [CommRing A] [IsDomain A]
/-- 证明 x ^ d = 0。 -/ theorem powEqZero_58 {B : Type} [CommRing B] [Algebra A B] {d : ℕ}
    (b : Module.Basis (Fin d) A B) {x : B} (hx : IsNilpotent x) : x ^ d = 0 := by
  classical
  set M := Algebra.leftMulMatrix b x
  have hM : IsNilpotent M := hx.map (Algebra.leftMulMatrix b)
  have hc : M.charpoly = X ^ d := by
    have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM
    rw [Fintype.card_fin] at h
    exact sub_eq_zero.mp (h.eq_zero)
  have hCLeH_2 := Matrix.aeval_self_charpoly M
  rw [hc, map_pow, aeval_X] at hCLeH_2
  apply Algebra.leftMulMatrix_injective b
  rw [map_pow, map_zero]
  exact hCLeH_2
/-- 化简左端为 0。 -/ theorem natDegreeEqZero {W f : A[X]} (hW : W.Monic)
    (hf : ∀ (K : Type) [Field K] [Algebra A K] (θ : K), aeval θ W = 0 → aeval θ f = 0) :
    Polynomial.modByMonic (f ^ W.natDegree) W = 0 := by
  classical
  rw [modByMonic_eq_zero_iff_dvd hW, ← AdjoinRoot.mk_eq_zero, map_pow]
  apply powEqZero_58 (AdjoinRoot.powerBasisAux' hW)
  rw [nilpotent_iff_mem_prime]
  intro P hP
  rw [← Ideal.algebraMap_residueField_eq_zero]
  have key := hf P.ResidueField (algebraMap (AdjoinRoot W) P.ResidueField (AdjoinRoot.root W)) (by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])
  rwa [aeval_algebraMap_apply, AdjoinRoot.aeval_eq] at key
end Arithmetic.Variants.TowerComparisons.SubEqCases.NilpotentIffMemPrimePowerBasisAuxTheory
end

/- P.M41403 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
/-- 汇集 gen、fr 等数据。 -/ structure GenFrRootJacData (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ) (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  genEqOne : jac root = 1
  genEq_5 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  hOneEq_2 : ω 0 = 1
  hIsUnitLeG : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b, aeval (fun i => gen (fr root i)) (μ b) * ω b
namespace GenFrRootJacData
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
/-- 取值为 M.jac β * ∏ i, M.gen (M.fr β i)。 -/ def exMatTr (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (β : B) : 𝒜 := M.jac β * ∏ i, M.gen (M.fr β i)
end GenFrRootJacData
/-- 取值为 (Option (Fin s) × Fin (m + 1)) ⊕ Fin s。 -/ abbrev jacAux (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s
variable (p : ℕ) [Fact p.Prime]
/-- 用幂定义 smoothTransitionLog。 -/ def smoothTransitionLog {s m : ℕ} : jacAux s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1
/-- 用系数定义 elimCoeff。 -/ def elimCoeff {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) :
    jacAux s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t
variable (K : Type) [Field K] [CharP K p]
/-- 要求存在 R 使 PolyH (Sum.elim 1 0) D R。 -/ def GenFrRootJacData.MvPolyElimCond {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
    (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (l m D κ : ℕ) (Q : psIdl K fun _ : Fin s => m + 1)
    (β : B) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ R : MvPolynomial (G ⊕ jacAux s m) K, PolyH (Sum.elim 1 0) D R ∧ PolyH (Sum.elim 0 (smoothTransitionLog p)) κ R ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
      (u : WittVector p S) (u' : Fin s → WittVector p S) (t : Fin s → S),
      (∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, χ (M.gen (M.fr β i)) * WittVector.truncate (m + 1) u ^ (-e i).toNat =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i)) →
      u.coeff 0 ^ N * ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
        (χ (M.exMatTr β)).coeff 0 ^ (l * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (elimCoeff p u u' t)) R
/-- 要求存在 Q 使 Q ≠ 0。 -/ def WittVectorCardCond : Prop := ∀ (Λ 𝒜 G B : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Fintype B] [DecidableEq B]
  (s g ρ l c' : ℕ) (M : GenFrRootJacData Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K), 0 < s → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  ∃ Q : psIdl K (fun _ : Fin s => 2 ^ l + 1), Q ≠ 0 ∧ Q ∈ smDep p _ K 1 (s * (l + 4 * c' + 1) : ℕ) ∧ ∀ β,
    M.MvPolyElimCond p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β 0 0 0 ∧
    (∀ e : Fin s → ℤ, (∃ i, ¬ (p : ℤ) ∣ e i) →
      M.MvPolyElimCond p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
        (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 0
        (min (l + 4 * c' + ∑ i, (e i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)) ∧
    ∀ e : Fin s → ℤ, M.MvPolyElimCond p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 1 ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

/- P.M90796 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 要求存在满足所列约束的 subalgebraEnd_3。 -/ def SubalgebraEndMvPolyCond {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : mvPolyWittVector_2 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ subalgebraEnd_3 : MvPolynomial (jacAux s m) R, (∀ a, subalgebraEnd_3.coeff a ∈ V) ∧ PolyH (smoothTransitionLog p) κ subalgebraEnd_3 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (elimCoeff p u u' t) subalgebraEnd_3
/-- 规定 SubalgebraEndMvPolyCond 的适用条件。 -/ def SubmodCoeffCond_3 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → SubalgebraEndMvPolyCond p K V (2 * W) q 0 0 0
/-- 规定 SubalgebraEndMvPolyCond 的适用条件。 -/ def SubmodCoeffCond_2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    PolyH (mvPolynomialWittVector_3 p i₀) N (aevalInlEq p R m e i₀ q) → SubalgebraEndMvPolyCond p K V (4 * W) q e 0 (min N W)
/-- 规定 SubalgebraEndMvPolyCond 的适用条件。 -/ def SubmodCoeffCond_4 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → ∀ e : Fin s → ℤ, SubalgebraEndMvPolyCond p K V (2 * W) q e 1 W
/-- 给出系数的等价表达式。 -/ def CharPWittVectorCond_2 : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j
/-- 给出 z i₀ ^ N * eval₂ f y q 的等价表达式。 -/ def MvPolyPolyCond_9 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), PolyH d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)
/-- 要求存在满足所列约束的 Φ。 -/ def GenMvPolyCond : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : TotalTop K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap
/-- 规定条件 WittVectorCardCond p K。 -/ def CardCondCond_11 : Prop := ChartVanishingPolynomial p K → SubmodCoeffCond_3 p K → SubmodCoeffCond_2 p K → SubmodCoeffCond_4 p K →
  GenMvPolyCond K → WittVectorCardCond p K
/-- 规定条件 SubmodCoeffCond_3 p K。 -/ def ArithSubmodMatrixCond_14 : Prop := MvPolyPolyCond_9 → SubmodCoeffCond_3 p K
/-- 规定条件 SubmodCoeffCond_2 p K。 -/ def ArithSubmodMatrixCond_9 : Prop := CharPWittVectorCond_2 p → MvPolyPolyCond_9 → SubmodCoeffCond_2 p K
/-- 规定条件 SubmodCoeffCond_4 p K。 -/ def ArithSubmodMatrixCond_7 : Prop := CharPWittVectorCond_2 p → MvPolyPolyCond_9 → SubmodCoeffCond_4 p K
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

/- P.M33854 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
variable (p : ℕ)
/-- 用幂定义 mvPolyAux_641。 -/ def mvPolyAux_641 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (jacAux s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)
/-- 用幂定义 finsuppSingle_33。 -/ def finsuppSingle_33 {s m : ℕ} (v : Fin s × Fin m) : jacAux s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))
/-- 化简左端为 monomial (finsuppSingle_33 p v) 1。 -/ theorem mvPolyEqMonom_11 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (mvPolyAux_641 p v : MvPolynomial (jacAux s m) R) = monomial (finsuppSingle_33 p v) 1 := by
  simp only [mvPolyAux_641, finsuppSingle_33, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
    mul_one]
/-- 化简左端为 2 * p ^ (v.2 + 1 : ℕ)。 -/ theorem finsuppEqPow_10 {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (smoothTransitionLog p) (finsuppSingle_33 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [finsuppSingle_33, map_add, Finsupp.weight_apply, smoothTransitionLog, Fin.val_succ]
  ring
/-- 给出 bind₁ (mvPolyAux_641 p) q 的等价表达式。 -/ theorem bindEqSupport {R : Type} [CommRing R] {s m : ℕ} (q : mvPolyWittVector_2 R s m) :
    bind₁ (mvPolyAux_641 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • finsuppSingle_33 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, mvPolyEqMonom_11, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]
/-- 证明 (bind₁ (mvPolyAux_641 p) q).coeff a ∈ V。 -/ theorem bindMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : mvPolyWittVector_2 R s m) (hq : ∀ b, q.coeff b ∈ V) (a : jacAux s m →₀ ℕ) :
    (bind₁ (mvPolyAux_641 p) q).coeff a ∈ V := by
  rw [bindEqSupport, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem
/-- 证明条件 PolyH。 -/ theorem bindMvPoly_3 {R : Type} [CommRing R] {s m W : ℕ} (q : mvPolyWittVector_2 R s m) (hW : PolyH (analyticAtMatrix p) W q) :
    PolyH (smoothTransitionLog p) (2 * W) (bind₁ (mvPolyAux_641 p) q) := by
  intro a ha
  rw [bindEqSupport] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, finsuppEqPow_10, smul_eq_mul, smul_eq_mul, analyticAtMatrix]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
/-- 证明条件 ArithSubmodMatrixCond_14。 -/ theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_5 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_14 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.mvPolyAux_641 p) q,
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.bindMemV p V q hq,
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.bindMvPoly_3 p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.mvPolyAux_641, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.elimCoeff, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
end
end

/- P.M89633 -/
section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
/-- 证明两组条件等价。 -/ theorem coeffIffWittVector {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ) (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔ WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y := by
  constructor
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 给出 toNat 的计算公式。 -/ theorem toNatEq_6 (e : ℤ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    e.toNat % p ^ m = ((e % (p : ℤ) ^ m).toNat + (-e).toNat) % p ^ m := by
  have hn : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h1 : ((e % (p : ℤ) ^ m).toNat : ℤ) = e % (p : ℤ) ^ m := Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  have h2 := Int.toNat_sub_toNat_neg e
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h1, Nat.cast_pow, Int.emod_add_emod]
  congr 1
  linarith
/-- 证明 y * X = v ^ r * (y * c ^ P * a ^ N * u')。 -/ theorem mulEqPow_20 {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (hvAux : v ^ P = v ^ (r + N)) (hc : c * a = 1) (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N * (y * h + y * c ^ P * u' * hvAux - y * c ^ P * u' * v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2
/-- 证明条件 CharPWittVectorCond_2 p。 -/ theorem primeAux_4 : ∀ (p : ℕ) [Fact p.Prime], CharPWittVectorCond_2 p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have hv0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key hv0Aux ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [coeffIffWittVector] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine mulEqPow_20 (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, WVD.ToIZero.wittVec9 hv0Aux e.toNat, WVD.ToIZero.wittVec9 hv0Aux (_ + _),
      toNatEq_6 e hp m]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp m), ← map_pow, WVD.wittEqOne hv0Aux]
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end

/- P.M49865 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial
/-- 给出 Finsupp.weight d b 的等价表达式。 -/ theorem finsuppEqSupport {ι : Type} (d : ι → ℕ) (b : ι →₀ ℕ) :
    Finsupp.weight d b = ∑ v ∈ b.support, d v * b v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm]
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial in
/-- 证明条件 MvPolyPolyCond_9。 -/ theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree : Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.MvPolyPolyCond_9 := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    rw [Finset.prod_congr rfl (fun v _ => (pow_mul (z i₀) (d v) (b v)).symm), Finset.prod_pow_eq_pow_sum,
      ← Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.finsuppEqSupport, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← hG v, mul_pow]
  rw [hG', hz]
  ring
end
end

/- P.M00631 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
open MvPolynomial WVD
section Weight
variable {σ R : Type} [CommRing R] (w : σ → ℕ)
/-- 用支撑定义 addSubgroupMvPolynomial。 -/ def addSubgroupMvPolynomial (x : ℤ) : AddSubgroup (MvPolynomial σ R) :=
  { carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  , add_mem' := by
      classical
      intro P Q hP hQ b hb
      rcases Finset.mem_union.mp (support_add hb) with h | h
      exacts [hP b h, hQ b h]
    zero_mem' := by
      intro b hb
      simp at hb
    neg_mem' := by
      intro P hP b hb
      exact hP b (by rwa [support_neg] at hb) }
/-- 证明两组条件等价。 -/ theorem supportIff_4 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl
/-- 证明 C a 属于右端集合。 -/ theorem supportIffCApplyMem (a : R) : C a ∈ addSubgroupMvPolynomial (σ := σ) w 0 := (supportIff_4 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp
/-- 证明左端属于 addSubgroupMvPolynomial w (w v)。 -/ theorem mvPolyMembership_12 (v : σ) : (X v : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (w v) :=
  (supportIff_4 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 用支撑定义 mvPolyAux_97。 -/ def mvPolyAux_97 : MulSubgroups (MvPolynomial σ R) where
  F := addSubgroupMvPolynomial w
  one := C_1 (R := R) ▸ supportIffCApplyMem w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)
/-- 证明单调性。 -/ theorem monotoneMvPoly_3 : Monotone (mvPolyAux_97 (R := R) w).F := fun _ _ hxy _ hP =>
  (supportIff_4 w).2 fun b hb => ((supportIff_4 w).1 hP b hb).trans hxy
/-- 证明两组条件等价。 -/ theorem iffSupportIffCastLe {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial w (N : ℤ) ↔ PolyH w N P := by
  simp only [supportIff_4, PolyH, Nat.cast_le]
/-- 归纳得 a ^ k ∈ Φ.F (k * x)。 -/ theorem powMemMul_2 {S : Type} [CommRing S] (Φ : MulSubgroups S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring
/-- 证明给定的归属条件。 -/ theorem prodMemFinsupp {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ addSubgroupMvPolynomial w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ addSubgroupMvPolynomial w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (mvPolyAux_97 w').one
    | insert v t hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux, Nat.cast_add]
      have h1 := powMemMul_2 (mvPolyAux_97 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (mvPolyAux_97 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support
/-- 证明 aeval φ Q ∈ addSubgroupMvPolynomial w' x。 -/ theorem aevalMembership_5 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ addSubgroupMvPolynomial w x) :
    aeval φ Q ∈ addSubgroupMvPolynomial w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (mvPolyAux_97 w').mul (supportIffCApplyMem w' (Q.coeff b)) (prodMemFinsupp w w' φ hφ b)
  rw [zero_add] at h
  exact monotoneMvPoly_3 w' ((supportIff_4 w).1 hQ b hb) h
end Weight
variable (p : ℕ) [Fact p.Prime]
/-- 给出 WittVector.map g (inlE p x₀ y) 的等价表达式。 -/ theorem wittVectorEq_13 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (inlE p x₀ y) = inlE p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [inlE]
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs <;> simp
/-- 用幂定义 wittVector_70。 -/ def wittVector_70 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  inlE p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else inlE p 1 fun j => y (i, j))
/-- 给出维特向量映射的等价表达式。 -/ theorem wittVectorEq_53 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittVector_70 p y n i₀ i) = wittVector_70 p (fun v => g (y v)) n i₀ i := by
  unfold wittVector_70
  split_ifs <;> simp [wittVectorEq_13]
/-- 用维特向量定义 wittVectorToNat。 -/ def wittVectorToNat (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) (v : Fin s × Fin m) :
    mvPolyWittVector_2 R s m :=
  (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)
/-- 给出 aevalInlEq p R m e i₀ 的等价表达式。 -/ theorem aevalEq_161 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    aevalInlEq p R m e i₀ = aeval (wittVectorToNat p R m e i₀) :=
  rfl
/-- 证明条件 Coeff3。 -/ theorem mvPolyAux_358 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m (inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [inlE] using (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))).one
  · simp only [inlE, WittVector.coeff_mk]
    split_ifs with h
    · refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 (R := R) (analyticAtMatrix p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [analyticAtMatrix]
      push_cast
      ring
    · exact zero_mem _
/-- 证明给定的归属条件。 -/ theorem coeffMembership_8 {R : Type} [CommRing R] {s m : ℕ} [CharP (mvPolyWittVector_2 R s m) p] (n : ℕ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      addSubgroupMvPolynomial (analyticAtMatrix p) (analyticAtMatrix p v : ℤ) := by
  have hm := monotoneMvPoly_3 (R := R) (analyticAtMatrix p (s := s) (m := m))
  have h1 : Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact AnalyticAtH.toR hm AnalyticAtH.ackMem
    · exact mvPolyAux_358 p v.1
  have h : Coeff3 (mvPolyAux_97 (R := R) (analyticAtMatrix p (s := s) (m := m))) 0 m
      (wittVector_70 p (X : Fin s × Fin m → mvPolyWittVector_2 R s m) n i₀ v.1) := by
    unfold wittVector_70
    simpa only [add_zero] using Coeff3.mul hm (Coeff3.pow hm (mvPolyAux_358 p i₀) n) h1
  have hvAux := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [analyticAtMatrix]
  push_cast
  ring
variable (K : Type) [Field K] [CharP K p]
/-- 证明条件 PolyH。 -/ theorem subsingletonOrNontrivialAbsurd_3 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : mvPolyWittVector_2 R s m) (N : ℕ) (hQ : PolyH (analyticAtMatrix p) N Q) : PolyH (analyticAtMatrix p) N (aevalInlEq p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (mvPolyWittVector_2 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (mvPolyWittVector_2 R s m)).injective p
    rw [← iffSupportIffCastLe] at hQ ⊢
    rw [aevalEq_161]
    exact aevalMembership_5 _ _ _ (fun v => coeffMembership_8 p _ i₀ v) hQ
/-- 证明 (aevalInlEq p R m e i₀ Q).coeff b ∈ V。 -/ theorem coeffMemV {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : mvPolyWittVector_2 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (aevalInlEq p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      wittVectorToNat p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨wittVectorToNat p K m e i₀ v, by
      unfold wittVectorToNat
      rw [← WittVector.map_coeff, wittVectorEq_53]
      simp [map_X]⟩
  rw [aevalEq_161, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hprodA : (c.prod fun v k => wittVectorToNat p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, wittVectorToNat p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hprodA
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)
/-- 证明两侧 eval₂ 的值相同。 -/ theorem evalEq_264 {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : mvPolyWittVector_2 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (aevalInlEq p R m e i₀ Q) =
      eval₂ f (fun v => (wittVector_70 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (mvPolyWittVector_2 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (aevalInlEq p R m e i₀ Q) = _
  rw [aevalEq_161, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, wittVectorToNat]
  rw [← WittVector.map_coeff, wittVectorEq_53]
  simp
end Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
open Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory in
/-- 证明条件 SubmodCoeffCond。 -/ theorem Arithmetic.submoduleMatrix.elim2.coordBlowupSubst : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.elim2.SubmodCoeffCond p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => subsingletonOrNontrivialAbsurd_3 p K e i₀ Q N hN, fun V hV b => coeffMemV p K e i₀ Q V hV b,
    fun A _ f v' => evalEq_264 p e i₀ Q f v'⟩
end
end

/- P.M19478 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory
section Universal
variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}
/-- 用幂定义 wittVectorMvPoly_13。 -/ def wittVectorMvPoly_13 (i : Fin s) : WittVector p (MvPolynomial (jacAux s m) L) :=
  inlE p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))
/-- 用维特向量定义 wittVectorMvPoly_12。 -/ def wittVectorMvPoly_12 : WittVector p (MvPolynomial (jacAux s m) L) :=
  inlE p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))
/-- 区分条件成立与否，分段定义 mvPolyWittVector_6。 -/ def mvPolyWittVector_6 (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ) (v : Fin s × Fin m) : MvPolynomial (jacAux s m) L :=
  if v.1 = i₀ then (wittVectorMvPoly_12 p L * wittVectorMvPoly_13 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (wittVectorMvPoly_13 p L v.1 * (wittVectorMvPoly_13 p L i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1)
end Universal
section Weights
variable {σ R : Type} [CommRing R]
/-- 用多元多项式定义 mvPolyAux_502。 -/ def mvPolyAux_502 (w : σ → ℕ) : MulSubgroups (MvPolynomial σ R) where
  F r := addSubgroupMvPolynomial w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ addSubgroupMvPolynomial w (2 * 0)
    rw [mul_zero]
    exact (mvPolyAux_97 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ addSubgroupMvPolynomial w (2 * (x + y))
    rw [mul_add]
    exact (mvPolyAux_97 (R := R) w).mul ha hb
/-- 证明两组条件等价。 -/ theorem pMemMvPoly_2 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvPolyAux_502 (R := R) w).F r ↔ P ∈ addSubgroupMvPolynomial w (2 * r) := Iff.rfl
/-- 证明单调性。 -/ theorem monotoneMvPoly_7 (w : σ → ℕ) : Monotone (mvPolyAux_502 (R := R) w).F := fun _ _ h =>
  monotoneMvPoly_3 (R := R) w (by omega)
variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}
/-- 证明条件 Coeff3。 -/ theorem mvPolyAux_656 (i : Fin s) :
    Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPoly_13 p L i) := by
  intro j hj
  rw [pMemMvPoly_2]
  rcases j with _ | j
  · simp only [wittVectorMvPoly_13, inlE, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one, mul_zero]
    exact (mvPolyAux_97 (R := L) _).one
  · simp only [wittVectorMvPoly_13, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPoly_3 _ ?_ ((mvPolyAux_97 _).mul
      (powMemMul_2 (mvPolyAux_97 _) (mvPolyMembership_12 _ (Sum.inr i)) _) (mvPolyMembership_12 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [smoothTransitionLog, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]
/-- 证明条件 AnalyticAtH。 -/ theorem mvPolyAux_629 : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 m (wittVectorMvPoly_12 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [wittVectorMvPoly_12, inlE, WittVector.coeff_mk]
    refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 _ _)
    simp [smoothTransitionLog]
  · simp only [wittVectorMvPoly_12, inlE, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine monotoneMvPoly_3 _ (le_of_eq ?_) (mvPolyMembership_12 _ _)
    simp [smoothTransitionLog]
/-- 证明给定的归属条件。 -/ theorem etaleLamMembership [CharP (MvPolynomial (jacAux s m) L) p] (i₀ : Fin s) (e' : ℕ) (etaleLam : Fin s → ℕ)
    (v : Fin s × Fin m) :
    mvPolyWittVector_6 p L i₀ e' etaleLam v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) := by
  have hm2Aux := monotoneMvPoly_7 (R := L) (smoothTransitionLog p (s := s) (m := m))
  have hε : Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 m (wittVectorMvPoly_13 p L i₀ ^ e') :=
    Coeff3.pow hm2Aux (mvPolyAux_656 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hvAux : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold mvPolyWittVector_6
  split_ifs with h
  · have hIccEqNNReal : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (wittVectorMvPoly_13 p L i₀ ^ e') := by
      intro j hj
      have h1 := Coeff3.toI hm2Aux (fun j' hj' => hε j' (hj'.trans hk) :
        Coeff3 (mvPolyAux_502 (R := L) (smoothTransitionLog p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [pMemMvPoly_2] at h1
      refine monotoneMvPoly_3 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : AnalyticAtH (mvPolyAux_97 (R := L) (smoothTransitionLog p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1) (wittVectorMvPoly_12 p L) :=
      fun j hj => mvPolyAux_629 p L j (hj.trans hk)
    refine monotoneMvPoly_3 _ ?_ (AnalyticAtH.mul hu hIccEqNNReal ((v.2 : ℕ) + 1) le_rfl)
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvAux hq]
  · have h1 := Coeff3.mul hm2Aux (mvPolyAux_656 p L v.1) (Coeff3.pow hm2Aux hε (p ^ m - etaleLam v.1)) ((v.2 : ℕ) + 1) hk
    rw [pMemMvPoly_2] at h1
    refine monotoneMvPoly_3 _ ?_ h1
    simp only [analyticAtMatrix]
    push_cast
    nlinarith [mul_nonneg hvAux hq]
end Weights
section Lemmas
variable (p : ℕ) [Fact p.Prime]
/-- 选取满足条件的自然数 e'。 -/ theorem toNatEqPow (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpmAux.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]
/-- 以 Finsupp.weight (analyticAtMatrix p) b 作为单项式权重的上界。 -/ theorem finsuppBound_14 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold mvPolynomialWittVector_3 analyticAtMatrix
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _
/-- 给出单项式权重的等价表达式。 -/ theorem finsuppEq_65 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * analyticAtMatrix p v) b = 3 * Finsupp.weight (analyticAtMatrix p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 证明 map g P ∈ addSubgroupMvPolynomial w x。 -/ theorem supportIffSupportMapSubsetMem {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ addSubgroupMvPolynomial w x) : map g P ∈ addSubgroupMvPolynomial w x :=
  (supportIff_4 w).2 fun b hb => (supportIff_4 w).1 h b (support_map_subset g P hb)
/-- 证明 a.coeff k = b.coeff k。 -/ theorem coeffEq_178 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this
/-- 化简左端为 WittVector.truncate (m + 1) w。 -/ theorem wittVectorEq_99 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (inlE p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [inlE, h0]
  · simp only [inlE, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]
end Lemmas
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2
open MvPolynomial WVD Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.WeightSubsingletonOrNontrivialTheory Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2 in
/-- 证明条件 ArithSubmodMatrixCond_9。 -/ theorem Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_6 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_9 p K := by
  intro p _ K _ _
  unfold Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.ArithSubmodMatrixCond_9 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubmodCoeffCond_2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.SubalgebraEndMvPolyCond
  intro wittVector_115 hconstAux R _ _ s m W V q hqV hqW e i₀ N he hNatBd
  obtain ⟨hc1, hc2Aux, hc3⟩ := Arithmetic.submoduleMatrix.elim2.coordBlowupSubst p K s m R e i₀ q
  have hPolyCondEq : PolyH (analyticAtMatrix p) W (aevalInlEq p R m e i₀ q) := hc1 W hqW
  have hMinEq_7 : PolyH (mvPolynomialWittVector_3 p i₀) (min N W) (aevalInlEq p R m e i₀ q) := fun b hb =>
    le_min (hNatBd b hb) ((finsuppBound_14 p i₀ b).trans (hPolyCondEq b hb))
  obtain ⟨etaleLam, het⟩ : ∃ etaleLam : Fin s → ℕ, ∀ i, etaleLam i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', heAux⟩ := toNatEqPow p m (e i₀) he
  rw [← het] at heAux
  haveI : CharP (MvPolynomial (jacAux s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (jacAux s m) R,
      ∀ v, G v = map (algebraMap K R) (mvPolyWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (aevalInlEq p R m e i₀ q).support, C ((aevalInlEq p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have htermA : C ((aevalInlEq p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((aevalInlEq p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : jacAux s m) ^ (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
            ∏ v ∈ b.support, mvPolyWittVector_6 p K i₀ e' etaleLam v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [htermA, coeff_C_mul, coeff_map, mul_comm ((aevalInlEq p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (hc2Aux V hqV b)
  · rw [← iffSupportIffCastLe]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have monicAux_33 : ∀ v, G v ∈ addSubgroupMvPolynomial (smoothTransitionLog p (s := s) (m := m)) ((3 * analyticAtMatrix p v : ℕ) : ℤ) := fun v => by
      rw [hG]
      exact supportIffSupportMapSubsetMem (algebraMap K R) _ (etaleLamMembership p K i₀ e' etaleLam v)
    have hprodA := prodMemFinsupp (fun v => 3 * analyticAtMatrix p v) (smoothTransitionLog p (s := s) (m := m)) G monicAux_33 b
    have hX := powMemMul_2 (mvPolyAux_97 (R := R) (smoothTransitionLog p (s := s) (m := m)))
      (mvPolyMembership_12 (R := R) (smoothTransitionLog p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b)
    have h := (mvPolyAux_97 (R := R) _).mul ((mvPolyAux_97 (R := R) _).mul
      (supportIffCApplyMem (smoothTransitionLog p (s := s) (m := m)) ((aevalInlEq p R m e i₀ q).coeff b)) hX) hprodA
    refine monotoneMvPoly_3 _ ?_ h
    have h2 := hPolyCondEq b hb
    have h3 : min N W - Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : smoothTransitionLog p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [smoothTransitionLog]
    rw [finsuppEq_65 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have ht1Aux : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hpmAux : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, etaleLam i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hpmAux
      have h2 := Int.emod_nonneg (e i) hpmAux.ne'
      have h3 : ((etaleLam i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (jacAux s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (elimCoeff p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have hn0Aux : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, wittEqCoeff, pow_zero, pow_one, ht1Aux]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [ToIZero.coeff24, hn0Aux, one_pow]
    have hU0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [wittEqCoeff, pow_zero, pow_one, mul_comm, ha]
    have hz0Aux : elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [elimCoeff]
    have hTuImpl : WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPoly_12 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [wittVectorMvPoly_12, wittVectorEq_13]
      refine wittVectorEq_99 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [elimCoeff]
      · rw [hφ]; simp [elimCoeff]
    have hTn : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (wittVectorMvPoly_13 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [wittVectorMvPoly_13, wittVectorEq_13]
      refine wittVectorEq_99 p _ _ (n i) ?_ fun j => ?_
      · rw [hn0Aux, map_one]
      · rw [hn, wittEqCoeff, hφ]; simp [elimCoeff]
    have hEtaleLamEq : ∀ v : Fin s × Fin m, φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - etaleLam v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold mvPolyWittVector_6
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeffEq_178 p ?_ hk
        simp only [map_mul, map_pow, hTuImpl, hTn]
      · rw [← WittVector.map_coeff]
        refine coeffEq_178 p ?_ hk
        simp only [map_mul, map_pow, hTn]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (mvPolyWittVector_6 p K i₀ e' etaleLam v)
        else φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) := ⟨_, fun _ => rfl⟩
    have hEq36 : ∀ v, eval₂ f.toRingHom (elimCoeff p u u' t) (G v) = φ (mvPolyWittVector_6 p K i₀ e' etaleLam v) := fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have polynomialEval_19 : ∀ v, elimCoeff p (m := m) u u' t (Sum.inl (none, 0)) ^ mvPolynomialWittVector_3 p i₀ v * y v =
        eval₂ f.toRingHom (elimCoeff p u u' t) (G v) := fun v => by
      rw [hEq36, hz0Aux, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, mvPolynomialWittVector_3, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, mvPolynomialWittVector_3, if_neg h, pow_zero, one_mul]
    have hH := hconstAux R A (Fin s × Fin m) (jacAux s m) f.toRingHom (mvPolynomialWittVector_3 p i₀) (min N W)
      (aevalInlEq p R m e i₀ q) y G (elimCoeff p u u' t) (Sum.inl (none, 0)) hMinEq_7 polynomialEval_19
    rw [hz0Aux] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c) (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine wittVectorEq_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hU0Aux, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, hEtaleLamEq, if_pos rfl, mul_assoc, wittEqCoeff]
    have hFilterEq : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (inlE p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - etaleLam i')) := fun i' hi' => by
      refine wittVectorEq_99 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hn0Aux, ToIZero.coeff24, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', hEtaleLamEq, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i *
          (if i = i₀ then 1 else inlE p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * etaleLam i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul, map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [ToIZero.wittVec9 (hn0Aux i₀) (e' * etaleLam i₀), heAux, ← ToIZero.wittVec9 (hn0Aux i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = etaleLam i + (p ^ m - etaleLam i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1) ((inlE p 1 fun j' => y (i₀, j')) ^ etaleLam i * inlE p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ etaleLam i *
                (n i * (n i₀ ^ e') ^ (p ^ m - etaleLam i))) := by
              simp only [map_mul, map_pow, hV0, hFilterEq i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i *
                (n i₀ ^ e') ^ (etaleLam i + (p ^ m - etaleLam i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1)) ((WittVector.teichmuller p a * u) ^ etaleLam i * n i),
                wittEqOne hε0, mul_one]
    have hN := wittVector_115 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [wittEqCoeff, WittVector.mul_coeff_zero, wittEqCoeff, ToIZero.coeff24, hU0Aux] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * ht1Aux i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by rw [wittEqCoeff, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ etaleLam i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeffEq_178 p hT hk).symm
end
end

end
