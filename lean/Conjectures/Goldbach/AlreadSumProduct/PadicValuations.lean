import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution3
import Conjectures.Goldbach.AlreadSumProduct.PlacesAndVarieties2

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

/-! 计算素理想的重数及其在扩域中的变化。 -/

/- P.M02563 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
/-- 要求存在 γ 使 SubgroupZpowersCond w γ。 -/ def NumFieldIsGaloisCond_17 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : PrA L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, SubgroupZpowersCond w γ
/-- 给出 (γ ^ (valIdL P (q : F)).toNat) (σ y) 的等价表达式。 -/ def NumFieldIsGaloisCond_7 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : PrA L)
    (P : PrA F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → SubgroupZpowersCond w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (valIdL P (q : F)).toNat) (σ y) = σ y
/-- 要求存在满足所列约束的 H。 -/ def NumFieldIsGaloisCond_21 : Prop :=
  SubgroupCoreConditionCondition.NumFieldIsGaloisCond_11 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : PrA L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), FilterH ζ x g → Over w q → d < q → SubgroupZpowersCond w γ → SubmodCond_5 ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → PermEquivPermData d, (∀ a, (H a).perm = π ∧ (H a).ShiftCond) ∧ matrixDependent ζ x g H ≠ 0 ∧
      ∑ a, (maxAux_10 (pMemIdeal w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ pMemIdeal w q (Matrix.of fun a => g (A a)).det - pMemIdeal w q (matrixDependent ζ x g H) - valuationAux_6 ζ x w H
/-- 要求存在满足所列约束的 H。 -/ def NumFieldAbsValCond_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (differentiableOnE : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → PermEquivPermData d, (∀ a, (H a).perm = 1 ∧ (H a).ShiftCond) ∧ matrixDependent ζ x g H ≠ 0 ∧
      ∑ a, maxAux_10 (fun y => -Real.log (differentiableOnE y)) (x (A a)) - s * (Real.log 2 - Real.log (differentiableOnE ((d.factorial : ℕ) : L)))
        ≤ -Real.log (differentiableOnE (Matrix.of fun a => g (A a)).det) + Real.log (differentiableOnE (matrixDependent ζ x g H))
/-- 用理想定义 primesLog_2。 -/ def primesLog_2 {L : Type} [Field L] [NumberField L] (w : Nat.Primes → PrA L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (pMemIdeal (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)
/-- 规定 primesLog_2 w τ id y = 0。 -/ def NumFieldIsGaloisCond_13 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → PrA L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → primesLog_2 w τ id y = 0
/-- 规定含赋值的等式。 -/ def NumFieldIsGaloisCond_8 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : PrA L)
    (q : ℕ) (P : PrA F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (valIdL P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)
/-- 限制 AbcStatement.ht x 的上界。 -/ def NumFieldIsGaloisCond_16 : Prop :=
  NumFieldIsGaloisCond_8 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → PrA L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → AbcStatement.ht x ≤ primesLog_2 w τ (fun v => max v 0) (σ x)
/-- 估计有限和的上界。 -/ def NumFieldIsGaloisCond_15 : Prop :=
  NumFieldIsGaloisCond_8 → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → PrA L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → PrA F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (valIdL (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
/-- 规定条件 NumFieldIsGaloisCond_2。 -/ def ArithSubmodMatrixCond_15 : Prop :=
  NumFieldIsGaloisCond_17 → SubgroupCoreConditionCondition.NumFieldIsGaloisCond_11 → NumFieldIsGaloisCond_7 → NumFieldIsGaloisCond_21 → NumFieldAbsValCond_4 → NumFieldIsGaloisCond_13 → NumFieldIsGaloisCond_8 → NumFieldIsGaloisCond_16 →
    NumFieldIsGaloisCond_15 → NumFieldIsGaloisCond_2
/-- 规定 w.valuation L (γ y) = w.valuation L y。 -/ def NumFieldValCond_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (γ : L ≃ₐ[ℚ] L), ValCond_2 w γ → ∀ y, w.valuation L (γ y) = w.valuation L y
/-- 取值为 ⟨π, u, i, k, false⟩。 -/ def arithmeticSubmodMatrix_18 {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : PermEquivPermData d :=
  ⟨π, u, i, k, false⟩
/-- 规定所列各项阶乘条件。 -/ def EquivPermCond_8 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (arithmeticSubmodMatrix_18 π u i k).algMap ζ x = (d.factorial : L) * arithmeticSubmodMatrix_2 u (x i) ∧
    ∑ k, (arithmeticSubmodMatrix_18 π u i k).evalLeUniv ζ x g = (d.factorial : L) • (arithmeticSubmodMatrix_5 u (x i) • g i)
/-- 规定所列各项赋值条件。 -/ def NumFieldIsGaloisCond_20 : Prop :=
  SubgroupCoreConditionCondition.NumFieldIsGaloisCond_11 → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : PrA L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → SubmodCond_5 ζ x γ π →
    ζ ^ (k : ℕ) * γ ((arithmeticSubmodMatrix_18 π u i k).algMap ζ x) = (arithmeticSubmodMatrix_18 π u i k).algMap ζ x ∧
    (Over w q → d < q → SubgroupZpowersCond w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (arithmeticSubmodMatrix_2 u (x ((π ^ j) i))) ≤ 1) → (arithmeticSubmodMatrix_18 π u i k).algMap ζ x ≠ 0 →
      1 / (e : ℝ) ≤ pMemIdeal w q ((arithmeticSubmodMatrix_18 π u i k).algMap ζ x))
/-- 要求存在满足所列不等式的 κ。 -/ def NumFieldMatrixCond_40 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det
/-- 要求存在满足所列不等式的 u。 -/ def NumFieldOverCond_8 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (arithmeticSubmodMatrix_2 u y) ≤ 1 ∧
      maxAux_10 (pMemIdeal w q) y = pMemIdeal w q (arithmeticSubmodMatrix_2 u y) - pMemIdeal w q (arithmeticSubmodMatrix_5 u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → pMemIdeal w q (arithmeticSubmodMatrix_2 u y) = 0)
/-- 规定条件 NumFieldIsGaloisCond_21。 -/ def ArithSubmodMatrixCond_32 : Prop := NumFieldValCond_5 → EquivPermCond_8 → NumFieldIsGaloisCond_20 → NumFieldMatrixCond_40 → NumFieldOverCond_8 → NumFieldIsGaloisCond_21
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M26582 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
namespace MapRingEquivApplyMapRingHomApplyTheory
section primeAlgNumbers
variable {L : Type} [Field L] [NumberField L]
/-- 证明 w.valuation L (n : L) ≤ 1。 -/ theorem valuationLeOne_3 (w : PrA L) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)
/-- 证明两组条件等价。 -/ theorem valuationIffAsIdeal (w : PrA L) (n : ℕ) : w.valuation L (n : L) < 1 ↔ (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)
/-- 证明 (m : 𝓞 L) ∉ w.asIdeal。 -/ theorem asIdealNotMem_2 {w : PrA L} {q m : ℕ} (hw : Over w q) (hm : Nat.Coprime q m) : (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) * ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))
/-- 选取 w 使 Over w q。 -/ theorem existsHeightOneSpectrumAsIdeal {q : ℕ} (hq : q.Prime) : ∃ w : PrA L, Over w q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L)) (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)
/-- 证明 valIdL w (q : L) 为正。 -/ theorem valuationEqPos {w : PrA L} {q : ℕ} (hw : Over w q) : 0 < valIdL w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (valuationIffAsIdeal w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [valIdL]
  linarith
/-- 证明 valIdL w y = 0。 -/ theorem valuationEqEqZero_12 {w : PrA L} {y : L} (h : w.valuation L y = 1) : valIdL w y = 0 := by
  simp [valIdL, h]
/-- 分类得 valIdL w y 非负。 -/ theorem vAddIffVal {w : PrA L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤ valIdL w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [valIdL, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [valIdL]
  linarith
/-- 反证得 1 < w.valuation L y。 -/ theorem oneLtVal_3 {w : PrA L} {y : L} (h : valIdL w y < 0) : 1 < w.valuation L y := by
  by_contra h'
  exact absurd (vAddIffVal (not_lt.1 h')) (not_le.2 h)
/-- 证明 pMemIdeal w q y 非负。 -/ theorem valueNonneg_144 {w : PrA L} {q : ℕ} {y : L} (hw : Over w q) (h : w.valuation L y ≤ 1) : 0 ≤ pMemIdeal w q y :=
  div_nonneg (by exact_mod_cast vAddIffVal h) (by exact_mod_cast (valuationEqPos hw).le)
/-- 证明 w.valuation L y ≠ 1。 -/ theorem valuationNeOne {w : PrA L} {q : ℕ} {y : L} (h : pMemIdeal w q y ≠ 0) : w.valuation L y ≠ 1 := by
  intro h1
  simp [pMemIdeal, valuationEqEqZero_12 h1] at h
/-- 排除所列条件同时成立。 -/ theorem neBotOfGtLog {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) : False := by
  have hb0Aux : b ≠ 0 := ne_bot_of_gt hab
  have diffExp : b.log ≤ 0 := by
    rw [← WithZero.exp_log hb0Aux, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log hb0Aux, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log hb0Aux, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega
variable (g : L ≃ₐ[ℚ] L)
/-- 用素位定义 heightOneSpectrumComap。 -/ def heightOneSpectrumComap (w : PrA L) : PrA L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w
/-- 证明含整赋值的等式。 -/ theorem intValEq (w : PrA L) (r : 𝓞 L) :
    (heightOneSpectrumComap g w).intValuation r = w.intValuation (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (heightOneSpectrumComap g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (heightOneSpectrumComap g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (heightOneSpectrumComap g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((heightOneSpectrumComap g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (neBotOfGtLog (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (neBotOfGtLog ((heightOneSpectrumComap g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim
/-- 化简左端为 w.valuation L (g y)。 -/ theorem valuationEq_34 (w : PrA L) (y : L) : (heightOneSpectrumComap g w).valuation L y = w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValEq, intValEq]
/-- 给出 valIdL (heightOneSpectrumComap g w) y 的等价表达式。 -/ theorem valuationEqEq_60 (w : PrA L) (y : L) : valIdL (heightOneSpectrumComap g w) y = valIdL w (g y) := by
  simp [valIdL, valuationEq_34]
/-- 化简左端为 pMemIdeal w q (g y)。 -/ theorem adicAbvEq (w : PrA L) (q : ℕ) (y : L) : pMemIdeal (heightOneSpectrumComap g w) q y = pMemIdeal w q (g y) := by
  simp [pMemIdeal, valuationEqEq_60]
/-- 证明条件 Over (heightOneSpectrumComap g w) q。 -/ theorem overAux_5 {w : PrA L} {q : ℕ} (hw : Over w q) : Over (heightOneSpectrumComap g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← valuationIffAsIdeal, valuationEq_34, map_natCast]
  exact (valuationIffAsIdeal w q).2 hw.2
section BelowA
variable {F : Type} [Field F] [NumberField F]
/-- 选取满足所列约束的 P。 -/ theorem asIdealE (τ : F →ₐ[ℚ] L) {w : PrA L} {q : ℕ} (hw : Over w q) :
    ∃ P : PrA F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have hNeA : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : PrA F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, hNeA⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)
/-- 证明两组条件等价。 -/ theorem redIff_2 {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)
/-- 证明两组条件等价。 -/ theorem valuationIff_13 {P : PrA F} {w : PrA L} {τ : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [redIff_2 _ hy, redIff_2 _ ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP,
    map_inv₀]
/-- 估计 Module.finrank ℚ F 的上界。 -/ theorem finrankLeCard_4 [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤ Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective
/-- 由 i 构造 equivPerm_14。 -/ def equivPerm_14 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp
/-- 证明 γ (σ i y) = σ (equivPerm_14 σ γ i) y。 -/ theorem equivPermEq_4 {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (equivPerm_14 σ γ i) y := by
  simp [equivPerm_14]
end BelowA
/-- 证明 w.valuation L u = 1。 -/ theorem valuationEqOne_89 {w : PrA L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) : w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h
/-- 证明 γ ζ = ζ。 -/ theorem inlInrDivPowEq {w : PrA L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw : Over w q) (hγ : ValCond_2 w γ)
    (hN : Nat.Coprime q N) (inlInr : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have hValueNonneg_2 : ζ ≠ 0 := by
    rintro rfl
    simp [inlInr] at hζ
  by_contra hNeA
  set δ := γ ζ / ζ with hδ
  have hPowBound_86 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => hNeA ((div_eq_one_iff_eq hValueNonneg_2).1 h)
  have hValEqBy_23 : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, valuationEqOne_89 inlInr hζ, div_one]
    exact hγ ζ (valuationEqOne_89 inlInr hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, hPowBound_86]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) hValEqBy_23
    rw [valuationEqOne_89 inlInr (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, hPowBound_86, one_pow])]
  exact asIdealNotMem_2 hw hN ((valuationIffAsIdeal w N).1 hlt)
/-- 用整数阶数定义 nNReal。 -/ def nNReal (w : PrA L) (q : ℕ) : NNReal := ⟨Real.exp (1 / valIdL w (q : L)), (Real.exp_pos _).le⟩
/-- 证明 1 < nNReal w q。 -/ theorem oneLtNNReal_2 {w : PrA L} {q : ℕ} (hw : Over w q) : 1 < nNReal w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / valIdL w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast valuationEqPos hw)))
/-- 化简左端为 pMemIdeal w q y。 -/ theorem logEq_72 {w : PrA L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    -Real.log (w.adicAbv (oneLtNNReal_2 hw) y) = pMemIdeal w q y := by
  have hvAux : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (oneLtNNReal_2 hw)) (w.valuation L y) : NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ hvAux, NNReal.coe_zpow]
  rw [Real.log_zpow, show ((nNReal w q : NNReal) : ℝ) = Real.exp (1 / valIdL w (q : L)) from rfl, Real.log_exp]
  simp only [pMemIdeal, valIdL]
  push_cast
  ring
/-- 以 maxAux_10 (pMemIdeal w q) z 作为左端的上界。 -/ theorem maxBound_17 {w : PrA L} {q : ℕ} (hw : Over w q) (z : L) :
    max (pMemIdeal w q z) 0 + pMemIdeal w q (1 - z) ≤ maxAux_10 (pMemIdeal w q) z := by
  unfold maxAux_10
  rcases le_or_gt 0 (pMemIdeal w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -pMemIdeal w q z ≤ 0)]
    linarith [le_max_left (pMemIdeal w q (1 - z)) 0]
  have hordAux : valIdL w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc) (by exact_mod_cast (valuationEqPos hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact oneLtVal_3 hordAux)
  have h2 : pMemIdeal w q (1 - z) = pMemIdeal w q z := by simp [pMemIdeal, valIdL, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -pMemIdeal w q z)]
  linarith
/-- 证明给定的对数界。 -/ theorem maxBound_13 (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤ maxAux_10 (fun y => -Real.log ‖φ y‖) z := by
  unfold maxAux_10
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have hl2Aux : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 = max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith
/-- 用赋值定义 primesAux_7。 -/ def primesAux_7 (y : L) : Set Nat.Primes := {q | ∃ w : PrA L, Over w q ∧ w.valuation L y ≠ 1}
/-- 证明集合的有限性。 -/ theorem primesAux_9 {y : L} (hy : y ≠ 0) : (primesAux_7 y).Finite := by
  have hsub : primesAux_7 y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support (𝓞 L) y⁻¹,
      {q : Nat.Primes | Over w q} := by
    rintro q ⟨w, hw, hvAux⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne hvAux with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra hNeA
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => hNeA (Subtype.ext h)
  exact asIdealNotMem_2 hq hc hq'.2
/-- 反证得 pMemIdeal w q y = 0。 -/ theorem valueEqZero_161 {y : L} {w : PrA L} {q : Nat.Primes} (hw : Over w q) (hq : q ∉ primesAux_7 y) :
    pMemIdeal w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, valuationNeOne h⟩
/-- 区分条件成立与否，分段定义 valuationAux_14。 -/ def valuationAux_14 (w : PrA L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1
/-- 证明 valuationAux_14 w y e 非负。 -/ theorem valuationNonneg (w : PrA L) (y : L) (e : ℕ) : 0 ≤ valuationAux_14 w y e := by
  unfold valuationAux_14
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num
/-- 证明 valuationAux_6 ζ x w H ≤ 1。 -/ theorem valuationLeOne_21 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : PrA L) (H : Fin s → PermEquivPermData d) :
    valuationAux_6 ζ x w H ≤ 1 := by
  unfold valuationAux_6
  split_ifs <;> norm_num
omit [NumberField L] in
/-- 证明 (H a).algMap ζ x 非零。 -/ theorem valueNeZero_81 {d s : ℕ} {ζ : L} {x : Fin d → L} {grA : Fin d → Fin s → L} {H : Fin s → PermEquivPermData d}
    (hJA : matrixDependent ζ x grA H ≠ 0) (a : Fin s) : (H a).algMap ζ x ≠ 0 := by
  intro h
  apply hJA
  unfold matrixDependent
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]
end primeAlgNumbers
/-- 选取满足所列约束的 H。 -/ theorem finitePlaceLeLog (adicAbvAux : NumFieldIsGaloisCond_17) (hFI : SubgroupCoreConditionCondition.NumFieldIsGaloisCond_11) (hIP : NumFieldIsGaloisCond_7) (hLogBd47 : NumFieldIsGaloisCond_21)
    (loc62 : NumFieldAbsValCond_4) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (grA : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : FilterH ζ (fun i => σ i x₀) grA) (hdetAux : (Matrix.of fun a => grA (A a)).det ≠ 0)
    (hDLeCard : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : PrA L} {q : ℕ} (hW : Over W q) (P : Fin d → PrA F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → PermEquivPermData d, (matrixDependent ζ (fun i => σ i x₀) grA H ≠ 0 ∧ (∀ a, (H a).ShiftCond) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, SubgroupZpowersCond W γ ∧ SubmodCond_5 ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H a).perm = π)) ∧
      ∑ a, (maxAux_10 (pMemIdeal W q) (σ (A a) x₀) - valuationAux_14 W (σ (A a) x₀) (valIdL (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + pMemIdeal W q (d.factorial : L)) + 1 else 0) -
        pMemIdeal W q (Matrix.of fun a => grA (A a)).det ≤
      -pMemIdeal W q (matrixDependent ζ (fun i => σ i x₀) grA H) - valuationAux_6 ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, hJA, hineq⟩ := loc62 L ζ (fun i => σ i x₀) grA A (W.adicAbv (oneLtNNReal_2 hW)) hgen.ne hdetAux
    refine ⟨H, ⟨hJA, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have algebraMapAux_149 : ∑ a, maxAux_10 (fun y => -Real.log (W.adicAbv (oneLtNNReal_2 hW) y)) (σ (A a) x₀) =
        ∑ a, maxAux_10 (pMemIdeal W q) (σ (A a) x₀) := Finset.sum_congr rfl fun a _ => by
      unfold maxAux_10
      dsimp only
      rw [logEq_72 hW (hgen.ne _).1, logEq_72 hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (oneLtNNReal_2 hW) ((d.factorial : ℕ) : L)) = -pMemIdeal W q (d.factorial : L) := by
      rw [← logEq_72 hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (oneLtNNReal_2 hW) (Matrix.of fun a => grA (A a)).det) =
        pMemIdeal W q (Matrix.of fun a => grA (A a)).det := logEq_72 hW hdetAux
    have hJ' : Real.log (W.adicAbv (oneLtNNReal_2 hW) (matrixDependent ζ (fun i => σ i x₀) grA H)) =
        -pMemIdeal W q (matrixDependent ζ (fun i => σ i x₀) grA H) := by
      rw [← logEq_72 hW hJA]
      ring
    rw [algebraMapAux_149, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (maxAux_10 (pMemIdeal W q) (σ (A a) x₀) - valuationAux_14 W (σ (A a) x₀) (valIdL (P (A a)) (q : F)).toNat) ≤
        ∑ a, maxAux_10 (pMemIdeal W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [valuationNonneg W (σ (A a) x₀) (valIdL (P (A a)) (q : F)).toNat]
    linarith [valuationLeOne_21 ζ (fun i => σ i x₀) W H]
  · have hGLeMul_2 : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := adicAbvAux L W q hW hGLeMul_2
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have hEquivPermEq_6 : SubmodCond_5 ζ (fun i => σ i x₀) γ (equivPerm_14 σ γ) :=
      ⟨inlInrDivPowEq hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i => equivPermEq_4 σ γ i x₀⟩
    have realAux_31 : ∀ i, Over (P i) q := fun i => ⟨hW.1, (valuationIffAsIdeal (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (valuationIffAsIdeal W q).2 hW.2))⟩
    have he : ∀ i, 0 < (valIdL (P i) (q : F)).toNat ∧ (γ ^ (valIdL (P i) (q : F)).toNat) (σ i x₀) = σ i x₀ := fun i =>
      ⟨by have := valuationEqPos (realAux_31 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, hJA, hineq⟩ := hLogBd47 hFI L ζ (fun i => σ i x₀) grA A W q γ (equivPerm_14 σ γ)
      (fun i => (valIdL (P i) (q : F)).toNat) hgen hW (lt_of_le_of_lt hDLeCard hGLeMul_2) hγ hEquivPermEq_6 he hdetAux
    refine ⟨H, ⟨hJA, fun a => (hH a).2, fun h => absurd h hq, fun _ => ⟨γ, equivPerm_14 σ γ, hγ, hEquivPermEq_6, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, valuationAux_14]
    linarith
/-- 选取满足所列约束的 H。 -/ theorem matrixDependentLeLog (loc62 : NumFieldAbsValCond_4) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (grA : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (hdetAux : (Matrix.of fun a => grA (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → PermEquivPermData d, (matrixDependent ζ x grA H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H a).ShiftCond) ∧
      ∑ a, maxAux_10 (fun y => -Real.log ‖φ y‖) (x (A a)) - s * (Real.log 2 - Real.log (d.factorial : ℝ)) +
        Real.log ‖φ (Matrix.of fun a => grA (A a)).det‖ ≤ Real.log ‖φ (matrixDependent ζ x grA H)‖ := by
  obtain ⟨H, hH, hJA, hineq⟩ := loc62 L ζ x grA A (NumberField.place φ) hx hdetAux
  refine ⟨H, ⟨hJA, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith
end MapRingEquivApplyMapRingHomApplyTheory
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M18376 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
namespace OrderOfDvdCardNpowMemZpowersTheory
variable {L : Type} [Field L] [NumberField L]
/-- 给出 γ (arithmeticSubmodMatrix_2 u y) 的等价表达式。 -/ theorem finCasesEq_3 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : γ (arithmeticSubmodMatrix_2 u y) = arithmeticSubmodMatrix_2 u (γ y) := by
  fin_cases u <;> simp [arithmeticSubmodMatrix_2]
omit [NumberField L] in
/-- 证明含矩阵的等式。 -/ theorem rangeEq_154 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) :
    (arithmeticSubmodMatrix_18 π u i k).algMap ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * arithmeticSubmodMatrix_2 u (x ((π ^ j) i)) := by
  simp [PermEquivPermData.algMap, arithmeticSubmodMatrix_18]
/-- 证明 π ^ d.factorial = 1。 -/ theorem factorialEqOne_6 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h : orderOf π ∣ d.factorial := by
    simpa [Fintype.card_perm, Fintype.card_fin] using orderOf_dvd_card (G := Equiv.Perm (Fin d)) (x := π)
  exact orderOf_dvd_iff_pow_eq_one.1 h
/-- 给出 ζ 的计算公式。 -/ theorem powEq_48 {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : SubmodCond_5 ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((arithmeticSubmodMatrix_18 π u i k).algMap ζ x) = (arithmeticSubmodMatrix_18 π u i k).algMap ζ x := by
  have key : ∀ j ∈ Finset.range d.factorial,
      ζ ^ (k : ℕ) * γ (ζ ^ (j * (k : ℕ)) * arithmeticSubmodMatrix_2 u (x ((π ^ j) i))) =
        ζ ^ ((j + 1) * (k : ℕ)) * arithmeticSubmodMatrix_2 u (x ((π ^ (j + 1)) i)) := by
    intro j _
    rw [map_mul, map_pow, hγ.1, finCasesEq_3, hγ.2, pow_succ', Equiv.Perm.mul_apply]
    ring
  have h1 := Finset.sum_range_succ' (fun j => ζ ^ (j * (k : ℕ)) * arithmeticSubmodMatrix_2 u (x ((π ^ j) i))) d.factorial
  have h2 := Finset.sum_range_succ (fun j => ζ ^ (j * (k : ℕ)) * arithmeticSubmodMatrix_2 u (x ((π ^ j) i))) d.factorial
  have hN : ζ ^ (d.factorial * (k : ℕ)) * arithmeticSubmodMatrix_2 u (x ((π ^ d.factorial) i)) =
      ζ ^ (0 * (k : ℕ)) * arithmeticSubmodMatrix_2 u (x ((π ^ 0) i)) := by
    rw [factorialEqOne_6, pow_mul, hζ.pow_eq_one]
    simp
  beta_reduce at h1 h2
  rw [hN] at h2
  rw [rangeEq_154, map_sum, Finset.mul_sum, Finset.sum_congr rfl key]
  exact add_right_cancel (h1.symm.trans h2)
/-- 反证得 w.valuation L ξ ≤ 1。 -/ theorem valuationLeOne_33 (w : PrA L) {ξ : L} {n : ℕ} (hn : 0 < n) (h : ξ ^ n = 1) :
    w.valuation L ξ ≤ 1 := by
  by_contra hc
  have hlt : 1 < w.valuation L ξ ^ n := one_lt_pow₀ (not_le.1 hc) hn.ne'
  rw [← map_pow, h, map_one] at hlt
  exact lt_irrefl _ hlt
/-- 证明 w.valuation L (n : L) = 1。 -/ theorem valuationEq_21 {w : PrA L} {q n : ℕ} (hw : Over w q) (hn : ¬ q ∣ n) :
    w.valuation L (n : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hw.1).2 hn)
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (Int.castRingHom (𝓞 L)), ← hab]
  simpa using add_mem (Ideal.mul_mem_left _ (a : 𝓞 L) hw.2) (Ideal.mul_mem_left _ (b : 𝓞 L) hmem)
/-- 证明 w.valuation L (1 - ξ) = 1。 -/ theorem valuationEqOne_56 {w : PrA L} {q n : ℕ} (hw : Over w q) (hn : ¬ q ∣ n) {ξ : L}
    (hPowEqOne_5 : ξ ^ n = 1) (hξ : ξ ≠ 1) : w.valuation L (1 - ξ) = 1 := by
  have hn0Aux : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero q)
  have hValueEqZero_25 := valuationLeOne_33 w hn0Aux hPowEqOne_5
  have hle : w.valuation L (1 - ξ) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (by simp) hValueEqZero_25)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hpowA : ∀ j : ℕ, w.valuation L (1 - ξ ^ j) < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have he : 1 - ξ ^ (j + 1) = (1 - ξ ^ j) + ξ ^ j * (1 - ξ) := by ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ih ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hValueEqZero_25 j)) hlt
  have hgeom : ∑ j ∈ Finset.range n, ξ ^ j = 0 := by
    rw [geom_sum_eq hξ, hPowEqOne_5, sub_self, zero_div]
  have hsum : (n : L) = ∑ j ∈ Finset.range n, (1 - ξ ^ j) := by
    rw [Finset.sum_sub_distrib, hgeom]
    simp
  have hlt' : w.valuation L (n : L) < 1 := by
    rw [hsum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => hpowA j
  rw [valuationEq_21 hw hn] at hlt'
  exact lt_irrefl _ hlt'
/-- 证明 h y = y。 -/ theorem yEq_48 {γ h : L ≃ₐ[ℚ] L} {y : L} (hy : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hmem : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := by
    rw [MulAction.mem_stabilizer_iff]
    exact hy
  exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hmem hh)
/-- 证明 valIdL w y 为正。 -/ theorem valuationEqPos_3 (w : PrA L) {y : L} (hy : y ≠ 0) (h : w.valuation L y < 1) : 0 < valIdL w y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold valIdL
  rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega
/-- 估计 1 / (e : ℝ) 的上界。 -/ theorem powEqFactorialLe (memStabilizerIff : SubgroupCoreConditionCondition.NumFieldIsGaloisCond_11) [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L) (w : PrA L)
    (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : SubmodCond_5 ζ x γ π) (hw : Over w q) (hDLtQ : d < q)
    (hgen : SubgroupZpowersCond w γ) (hk : (k : ℕ) ≠ 0) (he : 0 < e)
    (hfix : ∀ j : ℕ, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i))
    (hcoord : ∀ j : ℕ, w.valuation L (arithmeticSubmodMatrix_2 u (x ((π ^ j) i))) ≤ 1)
    (hB0 : (arithmeticSubmodMatrix_18 π u i k).algMap ζ x ≠ 0) :
    1 / (e : ℝ) ≤ pMemIdeal w q ((arithmeticSubmodMatrix_18 π u i k).algMap ζ x) := by
  set B := (arithmeticSubmodMatrix_18 π u i k).algMap ζ x with hB
  have hE : ζ ^ (k : ℕ) * γ B = B := powEq_48 ζ x γ π u i k hζ hγ
  have hLogBd45 : ¬ q ∣ d.factorial := fun h => absurd ((Nat.Prime.dvd_factorial hw.1).1 h) (not_le.2 hDLtQ)
  have hζ1 : w.valuation L ζ ≤ 1 := valuationLeOne_33 w d.factorial_pos hζ.pow_eq_one
  have hB1 : w.valuation L B ≤ 1 := by
    rw [hB, rangeEq_154]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hζ1 _) (hcoord j)
  have hξ : ζ ^ (k : ℕ) ≠ 1 := fun h =>
    hk (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h) k.isLt)
  have hPowEqOne_5 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuationEqOne_56 hw hLogBd45 hPowEqOne_5 hξ
  have hlt : w.valuation L B < 1 := by
    have hidAux : (1 - ζ ^ (k : ℕ)) * B = ζ ^ (k : ℕ) * (γ B - B) := by linear_combination -hE
    have h := congrArg (w.valuation L) hidAux
    rw [map_mul, map_mul, hunit, one_mul] at h
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hζ1 _))
      (hgen.1 B hB1)
  have hPowEqYEq : (γ ^ e) ζ = ζ := yEq_48 hγ.1 (Subgroup.npow_mem_zpowers γ e)
  have hBe : (γ ^ e) B = B := by
    rw [hB, rangeEq_154, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hPowEqYEq, finCasesEq_3, hfix j]
  have hpowA : ∀ n : ℕ, (ζ ^ (k : ℕ)) ^ n * (γ ^ n) B = B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg γ ih
      rw [map_mul, map_pow, map_pow, hγ.1] at h
      rw [show γ ^ (n + 1) = γ * γ ^ n from pow_succ' γ n, AlgEquiv.mul_apply]
      calc (ζ ^ (k : ℕ)) ^ (n + 1) * γ ((γ ^ n) B) = ζ ^ (k : ℕ) * ((ζ ^ (k : ℕ)) ^ n * γ ((γ ^ n) B)) := by
            ring
        _ = B := by rw [h, hE]
  have hce : (ζ ^ (k : ℕ)) ^ e = 1 := by
    have h0 : ((ζ ^ (k : ℕ)) ^ e - 1) * B = 0 := by
      have := hpowA e
      rw [hBe] at this
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hB0)
  have hPowEq_230 : γ (B ^ e) = B ^ e := by
    calc γ (B ^ e) = (ζ ^ (k : ℕ)) ^ e * (γ B) ^ e := by rw [hce, one_mul, map_pow]
      _ = B ^ e := by rw [← mul_pow, hE]
  obtain ⟨n, hn⟩ := memStabilizerIff L w q (B ^ e) hw fun h hh => yEq_48 hPowEq_230 (hgen.2 h hh)
  have hov : pMemIdeal w q (B ^ e) = e * pMemIdeal w q B := by
    unfold pMemIdeal valIdL
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    ring
  have hByEq_165 : 0 < pMemIdeal w q B := by
    have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    have hq1Aux : w.valuation L (q : L) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 L) L) q]
      exact (w.valuation_lt_one_iff_mem _).2 hw.2
    exact div_pos (Int.cast_pos.2 (valuationEqPos_3 w hB0 hlt))
      (Int.cast_pos.2 (valuationEqPos_3 w hq0Aux hq1Aux))
  have heAux : (0 : ℝ) < e := Nat.cast_pos.2 he
  have hnpos : (0 : ℝ) < n := by rw [← hn, hov]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 hnpos : 0 < n)
  rw [div_le_iff₀ heAux]
  linarith [hn, hov]
end OrderOfDvdCardNpowMemZpowersTheory
open OrderOfDvdCardNpowMemZpowersTheory
/-- 证明条件 NumFieldIsGaloisCond_20。 -/ theorem powEqHcoord : NumFieldIsGaloisCond_20 := by
  intro memStabilizerIff L _ _ _ d ζ x w q γ π u i k e hζ hγ
  exact ⟨powEq_48 ζ x γ π u i k hζ hγ, fun hw hDLtQ hgen hk he hfix hcoord hB0 =>
    powEqFactorialLe memStabilizerIff ζ x w q γ π u i k e hζ hγ hw hDLtQ hgen hk he hfix hcoord hB0⟩
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M93574 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open NumberField IsDedekindDomain Arithmetic.submoduleMatrix.Core
section FiniteDimensionalSubalgebraCond
variable {K : Type} [Field K] [NumberField K]
/-- 证明 valIdL v (y * z) = valIdL v y + valIdL v z。 -/ theorem valuationEqEq_58 (v : PrA K) {y z : K} (hy : y ≠ 0) (hz : z ≠ 0) :
    valIdL v (y * z) = valIdL v y + valIdL v z := by
  unfold valIdL
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring
/-- 证明 valIdL v (y ^ m) = m * valIdL v y。 -/ theorem valuationEqEq_46 (v : PrA K) (y : K) (m : ℤ) : valIdL v (y ^ m) = m * valIdL v y := by
  unfold valIdL
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring
/-- 证明 valIdL v y⁻¹ = -valIdL v y。 -/ theorem valuationEqEq_45 (v : PrA K) (y : K) : valIdL v y⁻¹ = -valIdL v y := by
  have h := valuationEqEq_46 v y (-1)
  rw [zpow_neg_one] at h
  rw [h]
  ring
/-- 证明两组条件等价。 -/ theorem valuationIffValEq_3 (v : PrA K) {y : K} (hy : y ≠ 0) :
    v.valuation K y < 1 ↔ 0 < valIdL v y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (v.valuation K)).2 hy)
  unfold valIdL
  conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  constructor <;> intro h <;> omega
/-- 给出 FinitePlace.mk P y 的等价表达式。 -/ theorem finitePlaceEqIdeal_4 (P : PrA K) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk P y = (Ideal.absNorm P.asIdeal : ℝ) ^ (-valIdL P y) := by
  have h0 := (Valuation.ne_zero_iff (P.valuation K)).2 hy
  have hl : WithZero.log (P.valuation K y) = -valIdL P y := by
    unfold valIdL
    ring
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ h0, hl]
  push_cast
  rfl
/-- 给出 Real.posLog (FinitePlace.mk P x⁻¹) 的等价表达式。 -/ theorem posLogEqMax (P : PrA K) {x : K} (hx : x ≠ 0) :
    Real.posLog (FinitePlace.mk P x⁻¹) = max (valIdL P x : ℝ) 0 * Real.log (Ideal.absNorm P.asIdeal) := by
  have hN : (1 : ℝ) < Ideal.absNorm P.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm P
  rw [finitePlaceEqIdeal_4 P (inv_ne_zero hx), valuationEqEq_45, neg_neg, Real.posLog_apply,
    Real.log_zpow, max_mul_of_nonneg _ _ (Real.log_nonneg hN.le), zero_mul, max_comm]
end FiniteDimensionalSubalgebraCond
/-- 选取 e 使 0 < e。 -/ theorem valuationEqEq_65 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (P : PrA F) (w : PrA L) (ι : F →+* L)
    (hS : ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (ι y) < 1) :
    ∃ e : ℤ, 0 < e ∧ ∀ y : F, y ≠ 0 → valIdL w (ι y) = e * valIdL P y := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F P
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hValEqEq_22 : valIdL P π = 1 := by
    unfold valIdL
    rw [hπ, WithZero.log_exp]
    norm_num
  have hunit : ∀ u : F, u ≠ 0 → valIdL P u = 0 → valIdL w (ι u) = 0 := by
    intro u hu h0
    have h1 : ¬ 0 < valIdL w (ι u) := by
      rw [← valuationIffValEq_3 w ((map_ne_zero ι).2 hu), ← hS, valuationIffValEq_3 P hu]
      omega
    have h2 : ¬ 0 < valIdL w (ι u⁻¹) := by
      rw [← valuationIffValEq_3 w ((map_ne_zero ι).2 (inv_ne_zero hu)), ← hS,
        valuationIffValEq_3 P (inv_ne_zero hu), valuationEqEq_45]
      omega
    rw [map_inv₀, valuationEqEq_45] at h2
    omega
  refine ⟨valIdL w (ι π), ?_, fun y hy => ?_⟩
  · rw [← valuationIffValEq_3 w ((map_ne_zero ι).2 hValueNeZero), ← hS, valuationIffValEq_3 P hValueNeZero,
      hValEqEq_22]
    exact one_pos
  · obtain ⟨k, hk⟩ : ∃ k, k = valIdL P y := ⟨_, rfl⟩
    have hValLtOne_4 : π ^ (-k) ≠ 0 := zpow_ne_zero _ hValueNeZero
    have hz0Aux : y * π ^ (-k) ≠ 0 := mul_ne_zero hy hValLtOne_4
    have hzPAux : valIdL P (y * π ^ (-k)) = 0 := by
      rw [valuationEqEq_58 P hy hValLtOne_4, valuationEqEq_46, hValEqEq_22, mul_one]
      omega
    have hzw := hunit _ hz0Aux hzPAux
    have hy' : y * π ^ (-k) * π ^ k = y := by
      rw [mul_assoc, ← zpow_add₀ hValueNeZero, neg_add_cancel, zpow_zero, mul_one]
    rw [← hk]
    conv_lhs => rw [← hy']
    rw [map_mul, valuationEqEq_58 w ((map_ne_zero ι).2 hz0Aux) ((map_ne_zero ι).2 (zpow_ne_zero _ hValueNeZero)), hzw,
      map_zpow₀, valuationEqEq_46]
    ring
/-- 选取 q 使 q.Prime。 -/ theorem primeMemI {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime] :
    ∀ m : ℕ, 0 < m → (m : R) ∈ I → ∃ q : ℕ, q.Prime ∧ (q : R) ∈ I := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmem
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hI.ne_top ((Ideal.eq_top_iff_one I).2 (by simpa using hmem))
    have hq := Nat.minFac_prime hm1
    obtain ⟨r, hr⟩ := Nat.minFac_dvd m
    have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hr; omega)
    rw [hr, Nat.cast_mul] at hmem
    rcases hI.mem_or_mem hmem with h | h
    · exact ⟨_, hq, h⟩
    · have hrm : r < m := by
        have h2 := hq.two_le
        have h3 : r < m.minFac * r := by nlinarith
        omega
      exact ih r hrm hr0 h
/-- 反证得 q = q'。 -/ theorem qEq_23 {R : Type} [CommRing R] (I : Ideal R) [hI : I.IsPrime] {q q' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (h : (q : R) ∈ I) (h' : (q' : R) ∈ I) : q = q' := by
  by_contra hNeA
  obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (q' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq hq').2 hNeA)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u * q + v * q' : ℤ) : R) = 1 := by rw [huv]; simp
  rw [← h1]
  push_cast
  exact I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h')
section primeAlgNumbers
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]
/-- 给出有限和的等价表达式。 -/ theorem infinitePlaceEq_2 (f : InfinitePlace F → ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * f v = ∑ φ : F →+* ℂ, f (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun φ => f (InfinitePlace.mk φ))]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v),
      f (InfinitePlace.mk φ) = f v := fun φ hφ => by rw [(Finset.mem_filter.1 hφ).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
/-- 以 Module.finrank ℚ L 作为维数的上界。 -/ theorem finrankBound_83 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ)
    (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card ≤ Module.finrank ℚ L := by
  letI : Algebra F L := (σ : F →+* L).toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  letI : Algebra F ℂ := φ.toAlgebra
  haveI : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have hcard := AlgHom.card F L ℂ
  have htower := Module.finrank_mul_finrank ℚ F L
  let E := Finset.univ.filter fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ
  let ι : E → (L →ₐ[F] ℂ) := fun g =>
    { toRingHom := τ.comp (g.1 : L →+* L)
      commutes' := fun r => RingHom.congr_fun (Finset.mem_filter.1 g.2).2 r }
  have hinj : Function.Injective ι := by
    intro g g' h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro y
    apply τ.injective
    exact DFunLike.congr_fun h y
  have hle := Fintype.card_le_of_injective ι hinj
  rw [Fintype.card_coe, hcard] at hle
  rw [← htower]
  exact Nat.mul_le_mul_left _ hle
/-- 化简左端为 Module.finrank ℚ L。 -/ theorem finrankEq_52 [DecidableEq (F →+* ℂ)] (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ)
    (φ : F →+* ℂ) :
    Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ).card = Module.finrank ℚ L := by
  refine le_antisymm (finrankBound_83 σ τ φ) (not_lt.1 fun hlt => ?_)
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    (t := (Finset.univ : Finset (F →+* ℂ)))
    (f := fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)) (fun _ _ => Finset.mem_univ _)
  have hG : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have hE : Fintype.card (F →+* ℂ) = Module.finrank ℚ F := Embeddings.card F ℂ
  have h2 : ∑ ψ : F →+* ℂ, Module.finrank ℚ F * (Finset.univ.filter fun g : L ≃ₐ[ℚ] L =>
      (τ.comp (g : L →+* L)).comp (σ : F →+* L) = ψ).card < ∑ finiteIndexAux_42 : F →+* ℂ, Module.finrank ℚ L :=
    Finset.sum_lt_sum (fun ψ _ => finrankBound_83 σ τ ψ) ⟨φ, Finset.mem_univ _, hlt⟩
  rw [← Finset.mul_sum, ← hsum, Finset.card_univ, hG, Finset.sum_const, Finset.card_univ, hE,
    smul_eq_mul] at h2
  exact lt_irrefl _ h2
/-- 给出维数的等价表达式。 -/ theorem finrankEq_34 (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (f : (F →+* ℂ) → ℝ) :
    (Module.finrank ℚ F : ℝ) * ∑ g : L ≃ₐ[ℚ] L, f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) =
      Module.finrank ℚ L * ∑ φ : F →+* ℂ, f φ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have h1 : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L => (τ.comp (g : L →+* L)).comp (σ : F →+* L) = φ),
      f ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) = f φ := fun g hg => by rw [(Finset.mem_filter.1 hg).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  exact_mod_cast finrankEq_52 σ τ φ
/-- 证明含维数的等式。 -/ theorem finrankEqCard_6 (σ : F →ₐ[ℚ] L) (τ : L →+* ℂ) (x : F) :
    (Module.finrank ℚ F : ℝ) * ∑ᶠ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) := by
  have htermA : ∀ g : L ≃ₐ[ℚ] L, max (-Real.log ‖τ (g (σ x))‖) 0 =
      Real.posLog ‖((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹‖ := by
    intro g
    have h : ((τ.comp (g : L →+* L)).comp (σ : F →+* L)) x⁻¹ = (τ (g (σ x)))⁻¹ := by
      show τ (g (σ x⁻¹)) = _
      rw [map_inv₀, map_inv₀, map_inv₀]
    rw [h, norm_inv, Real.posLog_apply, Real.log_inv, max_comm]
  have h := finrankEq_34 σ τ (fun φ => Real.posLog ‖φ x⁻¹‖)
  rw [finsum_eq_sum_of_fintype]
  simp only [htermA]
  rw [h, infinitePlaceEq_2 (fun v => Real.posLog (v x⁻¹)), IsGalois.card_aut_eq_finrank]
  simp only [InfinitePlace.apply]
end primeAlgNumbers
section Finite
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsGalois ℚ L]
/-- 证明 valIdL v (q : K) 为正。 -/ theorem valuationEqPos_5 {K : Type} [Field K] [NumberField K] (v : PrA K) {q : ℕ} (hq : q ≠ 0)
    (h : (q : 𝓞 K) ∈ v.asIdeal) : 0 < valIdL v (q : K) := by
  have h1 : v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v _).2 h
  rw [map_natCast] at h1
  exact (valuationIffValEq_3 v (Nat.cast_ne_zero.2 hq)).1 h1
/-- 证明 P = P'。 -/ private theorem primeEqOfValuationLtOne {P P' : PrA F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  apply HeightOneSpectrum.ext
  ext a
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P a,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P' a]
  exact h _
/-- 选取 q 使 q.Prime。 -/ theorem primeMemAsIdeal_2 (P : PrA F) : ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P.asIdeal := by
  haveI := P.isPrime
  exact primeMemI P.asIdeal (Ideal.absNorm P.asIdeal)
    (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P)) (Ideal.absNorm_mem P.asIdeal)
open scoped Classical in
/-- 证明含基数的等式。 -/ theorem cardEqFinrank_11 (hPCImpl : NumFieldIsGaloisCond_8) (σ : F →ₐ[ℚ] L) (w : PrA L) (q : ℕ) (hw : Over w q)
    (P : PrA F) (hq : (q : 𝓞 F) ∈ P.asIdeal) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (FinitePlace.mk P x⁻¹) =
      Module.finrank ℚ F * ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
        ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
        max (pMemIdeal w q (g (σ x))) 0 * Real.log q := by
  have hq0Aux : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have ho := valuationEqPos_5 P hw.1.ne_zero hq
  have hValEqEq_18 : (0 : ℝ) < valIdL P (q : F) := by exact_mod_cast ho
  have hov : ∀ g ∈ Finset.univ.filter (fun g : L ≃ₐ[ℚ] L =>
      ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1),
      pMemIdeal w q (g (σ x)) = (valIdL P x : ℝ) / valIdL P (q : F) := by
    intro g hg
    obtain ⟨e, he, hordAux⟩ :=
      valuationEqEq_65 P w ((g : L →+* L).comp (σ : F →+* L)) (Finset.mem_filter.1 hg).2
    have h1 := hordAux x hx
    have h2 := hordAux (q : F) hq0Aux
    have hx' : ((g : L →+* L).comp (σ : F →+* L)) x = g (σ x) := rfl
    have hq' : ((g : L →+* L).comp (σ : F →+* L)) (q : F) = (q : L) := map_natCast _ q
    rw [hx'] at h1
    rw [hq'] at h2
    have heAux : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    unfold pMemIdeal
    rw [h1, h2]
    push_cast
    rw [mul_div_mul_left _ _ heAux]
  have hPosLog_4 := hPCImpl L F σ w q P hw hq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hPosLog_4
  have hm : max ((valIdL P x : ℝ) / valIdL P (q : F)) 0 * valIdL P (q : F) = max (valIdL P x : ℝ) 0 := by
    rw [max_mul_of_nonneg _ _ hValEqEq_18.le, div_mul_cancel₀ _ hValEqEq_18.ne', zero_mul]
  rw [posLogEqMax P hx, Finset.sum_congr rfl fun g hg => by rw [hov g hg], Finset.sum_const,
    nsmul_eq_mul]
  linear_combination (-(max ((valIdL P x : ℝ) / valIdL P (q : F)) 0)) * hPosLog_4 -
    ((Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)) * hm
/-- 以 ∑ q ∈ Q, ∑ g : β, H q g 作为有限和的上界。 -/ theorem sumBound_118 {α β γ : Type} [DecidableEq γ] [Fintype β] [DecidableEq β] (T : Finset α)
    (S : α → Finset β) (submodMatrixProjectiveVarieties : α → γ) (H : γ → β → ℝ) (Q : Finset γ) (hH : ∀ q g, 0 ≤ H q g)
    (hQ : ∀ v ∈ T, submodMatrixProjectiveVarieties v ∈ Q)
    (hinj : ∀ v₁ ∈ T, ∀ v₂ ∈ T, ∀ g, g ∈ S v₁ → g ∈ S v₂ → submodMatrixProjectiveVarieties v₁ = submodMatrixProjectiveVarieties v₂ → v₁ = v₂) :
    ∑ v ∈ T, ∑ g ∈ S v, H (submodMatrixProjectiveVarieties v) g ≤ ∑ q ∈ Q, ∑ g : β, H q g := by
  have hInjOnEqBy_5 : Set.InjOn (fun p : (Σ _ : α, β) => (submodMatrixProjectiveVarieties p.1, p.2)) ↑(T.sigma S) := by
    rintro ⟨v₁, g₁⟩ h₁ ⟨v₂, g₂⟩ h₂ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hq, hg⟩ := h
    subst hg
    have m₁ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₁)
    have m₂ := Finset.mem_sigma.1 (Finset.mem_coe.1 h₂)
    have := hinj v₁ m₁.1 v₂ m₂.1 g₁ m₁.2 m₂.2 hq
    subst this
    rfl
  have hsub : (T.sigma S).image (fun p => (submodMatrixProjectiveVarieties p.1, p.2)) ⊆ Q ×ˢ (Finset.univ : Finset β) := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_product.2 ⟨hQ _ (Finset.mem_sigma.1 hp).1, Finset.mem_univ _⟩
  calc ∑ v ∈ T, ∑ g ∈ S v, H (submodMatrixProjectiveVarieties v) g = ∑ p ∈ T.sigma S, H (submodMatrixProjectiveVarieties p.1) p.2 :=
        (Finset.sum_sigma T S (fun p => H (submodMatrixProjectiveVarieties p.1) p.2)).symm
    _ = ∑ r ∈ (T.sigma S).image (fun p => (submodMatrixProjectiveVarieties p.1, p.2)), H r.1 r.2 :=
        (Finset.sum_image (f := fun r => H r.1 r.2) hInjOnEqBy_5).symm
    _ ≤ ∑ r ∈ Q ×ˢ (Finset.univ : Finset β), H r.1 r.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hH r.1 r.2
    _ = ∑ q ∈ Q, ∑ g : β, H q g := Finset.sum_product _ _ _
/-- 证明集合的有限性。 -/ theorem supportGtMax (σ : F →ₐ[ℚ] L) (w : Nat.Primes → PrA L)
    (hw : ∀ q : Nat.Primes, Over (w q) q) {x : F} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => ∑ᶠ g : L ≃ₐ[ℚ] L,
      max (pMemIdeal (w q) q (g (σ x))) 0 * Real.log q).Finite := by
  have hInjectiveEqBy_7 : Function.Injective fun q : Nat.Primes => FinitePlace.mk (w q) := by
    intro q₁ q₂ h
    have h' : w q₁ = w q₂ := by
      have := congrArg FinitePlace.maximalIdeal h
      simpa only [FinitePlace.maximalIdeal_mk] using this
    haveI : (w q₁).asIdeal.IsPrime := (w q₁).isPrime
    have h2 : ((q₂ : ℕ) : 𝓞 L) ∈ (w q₁).asIdeal := by rw [h']; exact (hw q₂).2
    exact Subtype.ext (qEq_23 (w q₁).asIdeal q₁.prop q₂.prop (hw q₁).2 h2)
  have hgx : ∀ g : L ≃ₐ[ℚ] L, g (σ x) ≠ 0 := fun g => by simpa using hx
  have hMulSupportEq : ∀ g : L ≃ₐ[ℚ] L, (Function.mulSupport fun v : FinitePlace L => v (g (σ x))).Finite :=
    fun g => FinitePlace.hasFiniteMulSupport (hgx g)
  refine (Set.finite_iUnion fun g => Set.Finite.preimage hInjectiveEqBy_7.injOn (hMulSupportEq g)).subset ?_
  intro q hq
  rw [Function.mem_support, finsum_eq_sum_of_fintype] at hq
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Set.mem_iUnion.2 ⟨g, ?_⟩
  show FinitePlace.mk (w q) (g (σ x)) ≠ 1
  have hov : 0 < pMemIdeal (w q) q (g (σ x)) := by
    by_contra hle
    push Not at hle
    apply hg
    rw [max_eq_right hle, zero_mul]
  have hLogEqMulNonneg_5 : (0 : ℝ) < valIdL (w q) ((q : ℕ) : L) := by
    exact_mod_cast valuationEqPos_5 (w q) q.prop.ne_zero (hw q).2
  have hk : (0 : ℝ) < valIdL (w q) (g (σ x)) := by
    unfold pMemIdeal at hov
    exact (div_pos_iff_of_pos_right hLogEqMulNonneg_5).1 hov
  have hN : (1 : ℝ) < Ideal.absNorm (w q).asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (w q)
  rw [finitePlaceEqIdeal_4 _ (hgx g)]
  intro h1
  have h2 := congrArg Real.log h1
  rw [Real.log_zpow, Real.log_one] at h2
  push_cast at h2
  nlinarith [Real.log_pos hN]
/-- 证明给定的基数界。 -/ theorem cardLeFinrank_10 (hPCImpl : NumFieldIsGaloisCond_8) (σ : F →ₐ[ℚ] L) (w : Nat.Primes → PrA L)
    (hw : ∀ q : Nat.Primes, Over (w q) q) {x : F} (hx : x ≠ 0) :
    (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) ≤
      Module.finrank ℚ F * ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L,
        max (pMemIdeal (w q) q (g (σ x))) 0 * Real.log q := by
  classical
  have hTfin : (Function.mulSupport fun v : FinitePlace F => v x⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)
  have hFinitePlaceEqHTfin : ∑ᶠ v : FinitePlace F, Real.posLog (v x⁻¹) = ∑ v ∈ hTfin.toFinset, Real.posLog (v x⁻¹) := by
    apply finsum_eq_sum_of_support_subset
    intro v hvAux
    rw [Set.Finite.coe_toFinset]
    intro h1
    apply hvAux
    show Real.posLog (v x⁻¹) = 0
    rw [show v x⁻¹ = 1 from h1, Real.posLog_one]
  generalize hTfin.toFinset = T at hFinitePlaceEqHTfin
  have hex : ∀ v : FinitePlace F, ∃ q : Nat.Primes, ((q : ℕ) : 𝓞 F) ∈ (FinitePlace.maximalIdeal v).asIdeal :=
    fun v => (primeMemAsIdeal_2 _).elim fun q h => ⟨⟨q, h.1⟩, h.2⟩
  choose quantitativeAux_4 hqm using hex
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ, ∀ q g, max (pMemIdeal (w q) q (g (σ x))) 0 * Real.log q = c q g :=
    ⟨_, fun _ _ => rfl⟩
  have c0 : ∀ q g, 0 ≤ c q g := fun q g => hc q g ▸ mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg _)
  have hA : ∀ v : FinitePlace F, ∃ A : Finset (L ≃ₐ[ℚ] L), (∀ g ∈ A, ∀ y : F,
      (FinitePlace.maximalIdeal v).valuation F y < 1 ↔ (w (quantitativeAux_4 v)).valuation L (g (σ y)) < 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * Real.posLog (v x⁻¹) = Module.finrank ℚ F * ∑ g ∈ A, c (quantitativeAux_4 v) g := fun v => by
    have h := cardEqFinrank_11 hPCImpl σ (w (quantitativeAux_4 v)) (quantitativeAux_4 v) (hw (quantitativeAux_4 v)) (FinitePlace.maximalIdeal v) (hqm v) hx
    rw [FinitePlace.mk_maximalIdeal] at h
    simp only [hc] at h
    exact ⟨_, fun g hg => (Finset.mem_filter.1 hg).2, h⟩
  choose A hA₁ hA₂ using hA
  have hAevalEqBy_4 := supportGtMax σ w hw hx
  simp only [hc] at hAevalEqBy_4 ⊢
  rw [hFinitePlaceEqHTfin, Finset.mul_sum, Finset.sum_congr rfl fun v _ => hA₂ v, ← Finset.mul_sum,
    finsum_eq_sum_of_support_subset _ (s := hAevalEqBy_4.toFinset ∪ T.image quantitativeAux_4)
      fun q hq => Finset.mem_coe.2 (Finset.mem_union_left _ (hAevalEqBy_4.mem_toFinset.2 hq))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun q _ => finsum_eq_sum_of_fintype (c q)]
  refine sumBound_118 T A quantitativeAux_4 c _ c0 (fun v hvAux => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvAux)) ?_
  intro v₁ _ v₂ _ g hg₁ hg₂ hq
  have h2 := hA₁ v₂ g hg₂
  rw [← hq] at h2
  have hP : FinitePlace.maximalIdeal v₁ = FinitePlace.maximalIdeal v₂ :=
    primeEqOfValuationLtOne fun y => (hA₁ v₁ g hg₁ y).trans (h2 y).symm
  rw [← FinitePlace.mk_maximalIdeal v₁, hP, FinitePlace.mk_maximalIdeal]
end Finite
/-- 证明条件 NumFieldIsGaloisCond_16。 -/ theorem finrankFinrankPos_19 : NumFieldIsGaloisCond_16 := by
  intro hPCImpl L F _ _ _ _ _ σ w τ x hw hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hfin := cardLeFinrank_10 hPCImpl σ w hw hx
  have hinf := finrankEqCard_6 σ τ x
  unfold AbcStatement.ht primesLog_2
  beta_reduce
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, div_le_div_iff₀ hd hn]
  nlinarith [hfin, hinf]
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M13789 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
section Lemmas
variable {F : Type} [Field F] [NumberField F]
/-- 证明两组条件等价。 -/ theorem valuationIffComap_2 (P : PrA F) (r : 𝓞 F) :
    P.valuation F (algebraMap (𝓞 F) F r) < 1 ↔ r ∈ P.asIdeal := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
/-- 证明 P = P'。 -/ theorem pEq_16 {P P' : PrA F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  apply HeightOneSpectrum.ext
  ext r
  rw [← valuationIffComap_2, ← valuationIffComap_2, h]
/-- 证明 (q : 𝓞 F) ∈ P.asIdeal。 -/ theorem asIdealMembership_7 (P : PrA F) (q : ℕ) (h : P.valuation F (q : F) < 1) :
    (q : 𝓞 F) ∈ P.asIdeal := by
  rw [← valuationIffComap_2, map_natCast]
  exact h
/-- 给出 P.valuation F (q : F) 的等价表达式。 -/ theorem valuationEqWithZero_5 (P : PrA F) (q : ℕ) (hq : q ≠ 0) :
    P.valuation F (q : F) = WithZero.exp (-valIdL P (q : F)) := by
  unfold valIdL
  rw [neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq)
/-- 证明 valIdL P (q : F) 非负。 -/ theorem valuationEqNonneg_2 (P : PrA F) (q : ℕ) (hq : q ≠ 0) : 0 ≤ valIdL P (q : F) := by
  have h1 : P.valuation F (q : F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one P _
  rw [valuationEqWithZero_5 P q hq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  omega
/-- 证明 1 ≤ valIdL P (q : F)。 -/ theorem oneLeValEq (P : PrA F) (q : ℕ) (hq : q ≠ 0) (hmem : (q : 𝓞 F) ∈ P.asIdeal) :
    1 ≤ valIdL P (q : F) := by
  have h1 : P.valuation F (q : F) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, valuationIffComap_2]
    exact hmem
  rw [valuationEqWithZero_5 P q hq, ← WithZero.exp_zero] at h1
  have h2 : ¬ (0 : ℤ) ≤ -valIdL P (q : F) := fun h => (not_le.mpr h1) (WithZero.exp_le_exp.mpr h)
  omega
/-- 证明左端整除 Ideal.span {(q : 𝓞 F)}。 -/ theorem asIdealDvdIdeal (P : PrA F) (q : ℕ) (hq : q ≠ 0) :
    P.asIdeal ^ (valIdL P (q : F)).toNat ∣ Ideal.span {(q : 𝓞 F)} := by
  have hvAux : P.valuation F (q : F) = P.intValuation (q : 𝓞 F) := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← hvAux, valuationEqWithZero_5 P q hq,
    Int.toNat_of_nonneg (valuationEqNonneg_2 P q hq)]
/-- 证明左端整除 differentIdeal ℤ (𝓞 F)。 -/ theorem asIdealDvdDifferentIdeal (P : PrA F) (q : ℕ) (hq : q.Prime) :
    P.asIdeal ^ ((valIdL P (q : F)).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  haveI : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(q : ℤ)}) P.asIdeal _
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact asIdealDvdIdeal P q hq.ne_zero
/-- 证明互素性。 -/ theorem isCoprimeAsIdeal {P P' : PrA F} (h : P ≠ P') (a b : ℕ) :
    IsCoprime (P.asIdeal ^ a) (P'.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.IsMaximal.coprime_of_ne P.isMaximal P'.isMaximal fun h' => h (HeightOneSpectrum.ext h'))).pow
/-- 反证得 q = r。 -/ theorem qEqR {P : PrA F} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqPImpl : (q : 𝓞 F) ∈ P.asIdeal) (asIdealAux_4 : (r : 𝓞 F) ∈ P.asIdeal) : q = r := by
  by_contra hNeA
  obtain ⟨u, v, huv⟩ :=
    (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hr).mpr hNeA)).map (Int.castRingHom (𝓞 F))
  apply P.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left u hqPImpl) (P.asIdeal.mul_mem_left v asIdealAux_4)
/-- 证明集合的有限性。 -/ theorem heightOneSpectrumDistinct {y : F} (hy : y ≠ 0) : {v : PrA F | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have hb0Aux : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hunit : ∀ (v : PrA F) (r : 𝓞 F), r ∉ v.asIdeal → v.valuation F (algebraMap (𝓞 F) F r) = 1 := by
    intro v r hr
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one v r)
      (not_lt.mp fun h => hr ((HeightOneSpectrum.intValuation_lt_one_iff_mem v r).mp h))
  refine ((Ideal.finite_factors (I := Ideal.span {a}) ?_).union
    (Ideal.finite_factors (I := Ideal.span {b}) ?_)).subset ?_
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · intro v hvAux
    simp only [Set.mem_ofPred_eq, Set.mem_union, Ideal.dvd_span_singleton] at hvAux ⊢
    by_contra hc
    push Not at hc
    exact hvAux (by rw [map_div₀, hunit v a hc.1, hunit v b hc.2, div_one])
/-- 比较有限和与有限支撑和。 -/ theorem valuationBound_72 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (U : Finset (PrA F)) :
    ∑ v ∈ U, (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ∑ᶠ (v : PrA F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hfin : {v : PrA F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    rw [Set.ofPred_or]
    exact (heightOneSpectrumDistinct hx0).union (heightOneSpectrumDistinct (sub_ne_zero.mpr hx1))
  rw [show (∑ᶠ (v : PrA F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ v ∈ {v : PrA F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal) from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => Real.log_natCast_nonneg _
  intro v hvAux
  rw [Set.Finite.mem_toFinset]
  exact (Finset.mem_filter.mp hvAux).2
/-- 以 Real.log |(discr F : ℝ)| 作为有限和的上界。 -/ theorem logBound_83 {ι : Type} (T : Finset ι) (Q : ι → PrA F) (k : ι → ℕ)
    (hdvd : (∏ a ∈ T, (Q a).asIdeal ^ k a) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal) ≤ Real.log |(discr F : ℝ)| := by
  have hpos : ∀ a, 0 < Ideal.absNorm (Q a).asIdeal := fun a =>
    Nat.pos_of_ne_zero fun h => (Q a).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  have hprodA : (0 : ℝ) < ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun a _ => pow_pos (hpos a) _)
  calc ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal)
      = Real.log ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Nat.cast_pow, Real.log_pow]
        · intro a _
          exact_mod_cast (pow_pos (hpos a) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) := Real.log_le_log hprodA (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
/-- 区分条件成立与否，分段定义 valuationValEq_2。 -/ def valuationValEq_2 (x : F) (q : ℕ) (P : PrA F) : ℝ :=
  if P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1 then 1 - 1 / (valIdL P (q : F) : ℝ) else 1
/-- 证明所列情形至少成立一种。 -/ theorem valuationEqEq_59 (x : F) (q : ℕ) (P : PrA F) (he : 1 ≤ valIdL P (q : F)) :
    valuationValEq_2 x q P * (valIdL P (q : F) : ℝ) =
      (((valIdL P (q : F)).toNat - 1 : ℕ) : ℝ) +
        if P.valuation F x ≠ 1 ∨ P.valuation F (x - 1) ≠ 1 then 1 else 0 := by
  have hnatImpl := Int.toNat_of_nonneg (show 0 ≤ valIdL P (q : F) by omega)
  have hcast : (((valIdL P (q : F)).toNat - 1 : ℕ) : ℝ) = (valIdL P (q : F) : ℝ) - 1 := by
    have h1 : 1 ≤ (valIdL P (q : F)).toNat := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    congr 1
    exact_mod_cast hnatImpl
  have hNeA : (valIdL P (q : F) : ℝ) ≠ 0 := by exact_mod_cast (show valIdL P (q : F) ≠ 0 by omega)
  rw [hcast, valuationValEq_2]
  by_cases h : P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1
  · rw [ite_eq_left h, ite_eq_right (by tauto), sub_mul, one_div, inv_mul_cancel₀ hNeA]
    ring
  · rw [ite_eq_right h, ite_eq_left (by tauto)]
    ring
end Lemmas
/-- 证明条件 NumFieldIsGaloisCond_15。 -/ theorem finrankCastPos_4 : NumFieldIsGaloisCond_15 := by
  intro hPCImpl L F _ _ _ _ _ σ w x P S hw hx0 hx1 hP
  classical
  have hn : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hN : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := Nat.cast_pos.mpr Nat.card_pos
  have hmemP : ∀ (q : Nat.Primes) (g : L ≃ₐ[ℚ] L), ((q : ℕ) : 𝓞 F) ∈ (P q g).asIdeal := by
    intro q g
    apply asIdealMembership_7
    rw [hP q g, map_natCast σ, map_natCast g, ← map_natCast (algebraMap (𝓞 L) L),
      valuationIffComap_2]
    exact (hw q).2
  have step : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, valuationValEq_2 x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
          Module.finrank ℚ F =
        Nat.card (L ≃ₐ[ℚ] L) * ∑ b ∈ Finset.univ.image (P q),
          valuationValEq_2 x (q : ℕ) b * (valIdL b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    intro q
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_comp (fun b => valuationValEq_2 x (q : ℕ) b * Real.log ((q : ℕ) : ℝ)) (P q),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hcard : (Nat.card {g : L ≃ₐ[ℚ] L //
        ∀ y : F, (P q g₀).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1} : ℝ) =
        ((Finset.univ.filter fun g => P q g = P q g₀).card : ℝ) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => P q g = P q g₀) fun g =>
          ⟨fun h => pEq_16 fun y => (hP q g y).trans (h y).symm,
            fun h => by rw [← h]; exact hP q g⟩),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    have key := hPCImpl L F σ (w q) q (P q g₀) (hw q) (hmemP q g₀)
    rw [nsmul_eq_mul, ← hcard]
    linear_combination valuationValEq_2 x (q : ℕ) (P q g₀) * key
  set T := S.sigma fun q => Finset.univ.image (P q) with hT
  have hmemT : ∀ a ∈ T, ((a.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by
    intro a ha
    obtain ⟨-, hb⟩ := Finset.mem_sigma.mp ha
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp hb
    rw [← hg]
    exact hmemP a.1 g
  have hinj : ∀ a ∈ T, ∀ b ∈ T, a.2 = b.2 → a = b := by
    intro a ha b hb h
    have hb' : ((b.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by rw [h]; exact hmemT b hb
    exact Sigma.ext (Subtype.ext (qEqR a.1.2 b.1.2 (hmemT a ha) hb')) (heq_of_eq h)
  have hA := logBound_83 T (fun a => a.2) (fun a => (valIdL a.2 ((a.1 : ℕ) : F)).toNat - 1)
    (Finset.prod_dvd_of_coprime
      (fun a ha b hb hab => isCoprimeAsIdeal (fun h => hab (hinj a ha b hb h)) _ _)
      fun a _ => asIdealDvdDifferentIdeal a.2 a.1 a.1.2)
  have hB : ∑ a ∈ T, (if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm a.2.asIdeal) else 0) ≤
      ∑ᶠ (v : PrA F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ v ∈ T.image (fun a => a.2), (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
            Real.log (Ideal.absNorm v.asIdeal) else 0) :=
          (Finset.sum_image (s := T) (g := fun a => a.2) fun a ha b hb h => hinj a ha b hb h).symm
      _ ≤ _ := valuationBound_72 hx0 hx1 _
  have hsum : ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
      valuationValEq_2 x (q : ℕ) b * (valIdL b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) ≤
      Real.log |(discr F : ℝ)| + ∑ᶠ (v : PrA F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    calc _ = ∑ a ∈ T, valuationValEq_2 x (a.1 : ℕ) a.2 * (valIdL a.2 ((a.1 : ℕ) : F) : ℝ) *
            Real.log (Ideal.absNorm a.2.asIdeal) :=
          (Finset.sum_sigma S (fun q => Finset.univ.image (P q)) fun a =>
            valuationValEq_2 x (a.1 : ℕ) a.2 * (valIdL a.2 ((a.1 : ℕ) : F) : ℝ) *
              Real.log (Ideal.absNorm a.2.asIdeal)).symm
      _ = ∑ a ∈ T, ((((valIdL a.2 ((a.1 : ℕ) : F)).toNat - 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm a.2.asIdeal) +
            if a.2.valuation F x ≠ 1 ∨ a.2.valuation F (x - 1) ≠ 1 then
              Real.log (Ideal.absNorm a.2.asIdeal) else 0) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [valuationEqEq_59 x _ _ (oneLeValEq _ _ a.1.2.ne_zero (hmemT a ha))]
          split_ifs <;> ring
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add hA hB
  have hallAux : (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, valuationValEq_2 x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
        Module.finrank ℚ F =
      Nat.card (L ≃ₐ[ℚ] L) * ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q),
        valuationValEq_2 x (q : ℕ) b * (valIdL b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm b.asIdeal) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => step q
  show (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, valuationValEq_2 x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) /
      (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≤ AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
  rw [AbcStatement.logarithmicRadical, ← add_div, div_le_div_iff₀ hN hn, hallAux, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M59724 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
open scoped Pointwise
/-- 给出 Nat.card {g : G // g • x ∈ Y} 的等价表达式。 -/ theorem cardEqNcard_2 {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X)
    (Y : Set X) (hY : Y.Finite) (hYAct : Y ⊆ MulAction.orbit G x) :
    Nat.card {g : G // g • x ∈ Y} = Y.ncard * Nat.card {h : G // h • x = x} := by
  classical
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    Set.ncard_eq_toFinset_card Y hY,
    Finset.card_eq_sum_card_fiberwise (f := fun g => g • x) (t := hY.toFinset) (by
      intro g hg
      simpa using hg)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨g₀, rfl⟩ := hYAct hy
  refine Finset.card_nbij' (fun g => g₀⁻¹ * g) (fun h => g₀ * h) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg.2, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
    exact ⟨hy, rfl⟩
  · intro g _
    simp
  · intro h _
    simp
/-- 证明两组条件等价。 -/ theorem valuationIffAsIdeal_6 {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (τ : F →+* L) (w : PrA L) (P : PrA F) :
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) ↔
      w.asIdeal.comap (RingOfIntegers.mapRingHom τ) = P.asIdeal := by
  constructor
  · intro h
    ext a
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    exact (h (a : F)).symm
  · intro h y
    let : Algebra F L := τ.toAlgebra
    have : w.asIdeal.LiesOver P.asIdeal := ⟨h.symm⟩
    have he : P.valuation F y ^ P.asIdeal.ramificationIdx' w.asIdeal = w.valuation L (τ y) := by
      rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot]
      exact HeightOneSpectrum.valuation_liesOver L P w y
    have hNeA : P.asIdeal.ramificationIdx' w.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
    rw [← he]
    constructor
    · intro hy
      exact pow_lt_one₀ zero_le hy hNeA
    · intro hy
      by_contra hc
      exact not_le.mpr hy (one_le_pow₀ (not_lt.mp hc))
/-- 给出 comap 的计算公式。 -/ theorem comapEq_23 {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    (σ : F →+* L) (g : L ≃ₐ[ℚ] L) (I : Ideal (𝓞 L)) :
    I.comap (RingOfIntegers.mapRingHom ((g : L →+* L).comp σ)) = (g⁻¹ • I).comap (RingOfIntegers.mapRingHom σ) := by
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl
/-- 用张成空间定义 heightOneSpectrum_22。 -/ def heightOneSpectrum_22 (q : ℕ) (hq : q.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(q : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
  ne_bot := by simpa using hq.ne_zero
/-- 证明条件 LiesOver。 -/ theorem asIdealLiesOver_2 {K : Type} [Field K] [NumberField K] (q : ℕ) (hq : q.Prime) (v : PrA K)
    (hvAux : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal.LiesOver (heightOneSpectrum_22 q hq).asIdeal := by
  refine ⟨((heightOneSpectrum_22 q hq).isPrime.isMaximal (heightOneSpectrum_22 q hq).ne_bot).eq_of_le
    (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_⟩
  rw [heightOneSpectrum_22, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact hvAux
/-- 证明条件 NumFieldIsGaloisCond_8。 -/ theorem toRingHomToAlgebra : NumFieldIsGaloisCond_8 := by
  intro L F _ _ _ _ _ σ w q P hw hqPImpl
  obtain ⟨hq, hqw⟩ := hw
  classical
  let : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  set v := heightOneSpectrum_22 q hq with hvAux
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hwv : w.asIdeal.LiesOver v.asIdeal := asIdealLiesOver_2 q hq w hqw
  have hPv : P.asIdeal.LiesOver v.asIdeal := asIdealLiesOver_2 q hq P hqPImpl
  set G := L ≃ₐ[ℚ] L
  set X := v.asIdeal.primesOver (𝓞 L)
  set Y := P.asIdeal.primesOver (𝓞 L)
  have hVal7 : w.asIdeal ∈ X := ⟨inferInstance, hwv⟩
  have hAsIdealEq_3 : ∀ g : G, g • w.asIdeal ∈ X := fun g => ⟨inferInstance, inferInstance⟩
  have hcountA : Nat.card {g : G // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} =
      Nat.card {g : G // g • w.asIdeal ∈ Y} := by
    refine Nat.card_congr ((Equiv.inv G).subtypeEquiv fun g => ?_)
    refine (valuationIffAsIdeal_6 ((g : L →+* L).comp σ.toRingHom) w P).trans ?_
    rw [comapEq_23, Equiv.inv_apply]
    have := (hAsIdealEq_3 g⁻¹).1
    constructor
    · intro h
      exact ⟨inferInstance, ⟨h.symm⟩⟩
    · rintro ⟨_, h⟩
      exact h.over.symm
  have hPrimrecSuccEqZero_3 : X ⊆ MulAction.orbit G w.asIdeal := by
    rintro Q ⟨_, _⟩
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal Q G
    exact ⟨g, hg⟩
  have hYX : Y ⊆ X := by
    rintro Q ⟨_, _⟩
    exact ⟨inferInstance, Ideal.LiesOver.trans Q P.asIdeal v.asIdeal⟩
  have hIdealEq_47 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) G
  have hIdealEq_45 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.asIdeal (𝓞 L) (L ≃ₐ[F] L)
  have hG0Aux : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hH0 : Nat.card (L ≃ₐ[F] L) ≠ 0 := Nat.card_pos.ne'
  have hValuePos_32 : X.ncard ≠ 0 := fun h => hG0Aux (by rw [← hIdealEq_47, h, zero_mul])
  have hSqrtBound_2 : Y.ncard ≠ 0 := fun h => hH0 (by rw [← hIdealEq_45, h, zero_mul])
  have hFDvd : X.Finite := Set.finite_of_ncard_ne_zero hValuePos_32
  have matroidIsBaseIff : Y.Finite := Set.finite_of_ncard_ne_zero hSqrtBound_2
  have hGX : Nat.card G = X.ncard * Nat.card {h : G // h • w.asIdeal = w.asIdeal} := by
    rw [← cardEqNcard_2 w.asIdeal X hFDvd hPrimrecSuccEqZero_3]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hAsIdealEq_3)).symm
  have hNLePow_3 := cardEqNcard_2 w.asIdeal Y matroidIsBaseIff (hYX.trans hPrimrecSuccEqZero_3)
  obtain ⟨Q, hQ⟩ := Set.nonempty_of_ncard_ne_zero hSqrtBound_2
  obtain ⟨_, _⟩ := hQ
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P.asIdeal v.asIdeal
  have heX := Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q G
  have hfX := Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q G
  have hIdealEq_6 := Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal Q (L ≃ₐ[F] L)
  have hIdealEq_17 := Ideal.inertiaDegIn_eq_inertiaDeg P.asIdeal Q (L ≃ₐ[F] L)
  have hEBound := Ideal.ramificationIdx_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hAlgEqEval2 := Ideal.inertiaDeg_tower (R := ℤ) (q := P.asIdeal) (r := Q)
  have hGH : Nat.card (L ≃ₐ[F] L) * Module.finrank ℚ F = Nat.card G := by
    rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, mul_comm,
      Module.finrank_mul_finrank ℚ F L]
  have hmainA : Nat.card {g : G // g • w.asIdeal ∈ Y} * Module.finrank ℚ F =
      Nat.card G * (P.asIdeal.ramificationIdx ℤ * P.asIdeal.inertiaDeg ℤ) := by
    have hS : Nat.card {h : G // h • w.asIdeal = w.asIdeal} =
        v.asIdeal.ramificationIdxIn (𝓞 L) * v.asIdeal.inertiaDegIn (𝓞 L) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hValuePos_32)
      rw [← hGX, hIdealEq_47]
    rw [hNLePow_3, hS, heX, hfX, hEBound, hAlgEqEval2, ← hGH, ← hIdealEq_45, hIdealEq_6, hIdealEq_17]
    ring
  have hordAux : valIdL P (q : F) = P.asIdeal.ramificationIdx ℤ := by
    have h1 := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
    rw [HeightOneSpectrum.intValuation_singleton v (by exact_mod_cast hq.ne_zero) rfl] at h1
    have h2 : P.valuation F (q : F) = P.intValuation (algebraMap ℤ (𝓞 F) (q : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
      simp
    rw [valIdL, h2, ← h1, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp
  have hnorm : (Ideal.absNorm P.asIdeal : ℝ) = (q : ℝ) ^ P.asIdeal.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := P.asIdeal)]
    simp [hvAux, heightOneSpectrum_22]
  rw [hcountA, hordAux, hnorm, Real.log_pow]
  have hCardEq_64 : (Nat.card {g : G // g • w.asIdeal ∈ Y} : ℝ) * Module.finrank ℚ F =
      Nat.card G * ((P.asIdeal.ramificationIdx ℤ : ℝ) * P.asIdeal.inertiaDeg ℤ) := by
    exact_mod_cast hmainA
  push_cast
  linear_combination Real.log q * hCardEq_64
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M89840 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open NumberField IsDedekindDomain Arithmetic.submoduleMatrix.Core
variable {L : Type} [Field L] [NumberField L]
/-- 给出 valIdL w (y * y') 的等价表达式。 -/ theorem valuationEqEq_20 (w : PrA L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    valIdL w (y * y') = valIdL w y + valIdL w y' := by
  unfold valIdL
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring
/-- 给出 valIdL w (y / y') 的等价表达式。 -/ theorem valuationEqEq_21 (w : PrA L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    valIdL w (y / y') = valIdL w y - valIdL w y' := by
  have h := valuationEqEq_20 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega
/-- 证明 valIdL w (y ^ n) = n * valIdL w y。 -/ theorem valuationEqEq_19 (w : PrA L) (y : L) (n : ℕ) : valIdL w (y ^ n) = n * valIdL w y := by
  unfold valIdL
  rw [map_pow, WithZero.log_pow]
  ring
/-- 证明 valIdL w (-y) = valIdL w y。 -/ theorem valuationEqEq_26 (w : PrA L) (y : L) : valIdL w (-y) = valIdL w y := by
  unfold valIdL
  rw [Valuation.map_neg]
/-- 证明关于赋值的条件。 -/ theorem valuationIffValEq_2 (w : PrA L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ valIdL w y) ∧ (w.valuation L y = 1 ↔ valIdL w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold valIdL
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]
/-- 证明 valIdL w (q : L) 为正。 -/ theorem valuationEqPos_2 {w : PrA L} {q : ℕ} (hw : Over w q) : 0 < valIdL w (q : L) := by
  have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 := (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuationIffValEq_2 w hq0Aux
  have h1 := h.1.1 hlt.le
  have h2 : valIdL w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega
/-- 证明 valIdL w (m : L) = 0。 -/ theorem valuationEqEqZero {w : PrA L} {q : ℕ} (hw : Over w q) {m : ℕ} (hm : ¬ q ∣ m) :
    valIdL w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuationIffValEq_2 w (Nat.cast_ne_zero.2 hm0)).2.1 h1
/-- 给出 valIdL w (n : L) 的等价表达式。 -/ theorem valuationEqEqAsIdeal {w : PrA L} {q : ℕ} (hw : Over w q) {n : ℕ} (hn : n ≠ 0) :
    valIdL w (n : L) = padicValNat q n * valIdL w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have hPrimeNatAbs : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at hPrimeNatAbs
    exact hPrimeNatAbs (dvd_zero q)
  have hq0Aux : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, valuationEqEq_20 w (pow_ne_zero _ hq0Aux) hm0, valuationEqEq_19,
    valuationEqEqZero hw hPrimeNatAbs, Nat.factorization_def n hw.1, Nat.padicValNat_def, add_zero]
/-- 给出 valIdL w (m : L) 的等价表达式。 -/ theorem valuationEqEqPadicValInt {w : PrA L} {q : ℕ} (hw : Over w q) {m : ℤ} (hm : m ≠ 0) :
    valIdL w (m : L) = padicValInt q m * valIdL w (q : L) := by
  have key : valIdL w (m : L) = valIdL w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, valuationEqEq_26]
  rw [key, valuationEqEqAsIdeal hw (Int.natAbs_ne_zero.2 hm), Nat.padicValNat_def, padicValInt]
/-- 给出 valIdL w (a : L) 的等价表达式。 -/ theorem valuationEqEqPadicValRat {w : PrA L} {q : ℕ} (hw : Over w q) {a : ℚ} (ha : a ≠ 0) :
    valIdL w (a : L) = padicValRat q a * valIdL w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuationEqEq_21 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuationEqEqPadicValInt hw hnum, valuationEqEqAsIdeal hw a.den_nz, padicValRat, Nat.padicValNat_def]
  ring
/-- 证明条件 NumFieldOverCond_2。 -/ theorem valuationEqCastPos : NumFieldOverCond_2 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < valIdL w (q : L) := Int.cast_pos.2 (valuationEqPos_2 hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold pMemIdeal
    rw [valuationEqEqPadicValRat hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold pMemIdeal
    rw [valuationEqEq_20 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuationIffValEq_2 w hy
    unfold pMemIdeal
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

/- P.M75727 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L]
/-- 给出 pMemIdeal w q (∏ i ∈ s, f i) 的等价表达式。 -/ theorem prodEqSum_7 {w : PrA L} {q : ℕ} (hw : Over w q) {ι : Type} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) : pMemIdeal w q (∏ i ∈ s, f i) = ∑ i ∈ s, pMemIdeal w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (SubgroupCoreConditionCondition.valuationEqCastPos L w q hw).1 1 one_ne_zero
    simpa using h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (SubgroupCoreConditionCondition.valuationEqCastPos L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
variable [IsGalois ℚ L]
/-- 化简左端为 padicValRat q (Algebra.norm ℚ y)。 -/ theorem sumEqPadicValRat {w : PrA L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, pMemIdeal w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  rw [← prodEqSum_7 hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (SubgroupCoreConditionCondition.valuationEqCastPos L w q hw).1 _ hN]
  simp
/-- 将左端的有限和写成右端的对数。 -/ theorem logEq_112 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp
/-- 证明条件 NumFieldIsGaloisCond_13。 -/ theorem normNormNeZeroIff_2 : NumFieldIsGaloisCond_13 := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  have hfin : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, id (pMemIdeal (w q) q (g y)) * Real.log q) =
        (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
    simp only [id]
    rw [sumEqPadicValRat (hw q) hy]
  have hinf : (∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖)) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype]
    simp only [id]
    rw [Finset.sum_neg_distrib, logEq_112 τ hy]
  have hsum := (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.hasSumGtPadicValRat hN).tsum_eq
  rw [tsum_eq_finsum (IntegerPointTransfer.TsumEqFinsumMemDivisorsTheory.primesDistinct hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  unfold primesLog_2
  rw [finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

end
