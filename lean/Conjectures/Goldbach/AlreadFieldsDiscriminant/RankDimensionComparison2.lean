import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators11
import Conjectures.Goldbach.AlreadFieldsDiscriminant.GeneralPosition

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M85888 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 取对数定义normFinrank。 -/
def normFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|
/-- 以求和定义该量。 -/
def uniqueFactorizationMonoidAux {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)
/-- 要求乘积的上界。 -/
def MaxDerivationCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  localHeight (x * y) ≤ localHeight x + localHeight y ∧ localHeight (x + y) ≤ max (localHeight x) (localHeight y) + 1 ∧ localHeight (-x) = localHeight x ∧ 0 ≤ localHeight x ∧
  (y ≠ 0 → localHeight x ≤ localHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * localHeight y) ∧
  (x ≠ 0 → 0 ≤ normFinrank x ∧ normFinrank x ≤ finrank ℚ F * localHeight x) ∧
      (x ≠ 0 → y ≠ 0 → normFinrank (x * y) = normFinrank x + normFinrank y) ∧
  ∀ n : ℤ, localHeight (n : 𝓞 F) = intHt n ∧ normFinrank (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|
/-- 要求对数恒等式。 -/
def NumberFieldFinrankCond_62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    normFinrank c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))
/-- 要求所需的U存在。 -/
def PairwiseCoprimeCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorizationMonoidAux I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)
/-- 要求和式的上界。 -/
def NumMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y
end Arithmetic.F
end
end

/- P.M01568 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
namespace NormEqProdEmbeddingsHxy
variable {F : Type} [Field F] [NumberField F]
/-- 由norm_le_pi_norm推出范数的上界。 -/
theorem normLeHouse (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ
/-- 由hB推出共轭绝对值的上界。 -/
theorem heightLeFinrank_4 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ
/-- 由AlgHom.card推出基数恒等式。 -/
theorem comapEqMul : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ
/-- 由Algebra.norm推出Algebra.norm的上界。 -/
theorem absNormBound (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h
/-- 改写后证明范数恒等式。 -/
theorem prodEqNorm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_4 (x y : 𝓞 F) : localHeight (x * y) ≤ localHeight x + localHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine heightLeFinrank_4 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (normLeHouse _ φ) (normLeHouse _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold localHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
/-- 由线性关系推出和式的上界。 -/
theorem addLeMax_9 (x y : 𝓞 F) : localHeight (x + y) ≤ max (localHeight x) (localHeight y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine heightLeFinrank_4 _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (normLeHouse _ φ) (normLeHouse _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (localHeight x) (localHeight y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc localHeight (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (localHeight x) (localHeight y) + 1 := by linarith
/-- 改写后证明localHeight恒等式。 -/
theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : localHeight (-x) = localHeight x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold localHeight
  rw [this]
/-- 借助单调性证明localHeight的上界。 -/
theorem finrankBound_47 (x y : 𝓞 F) (hy : y ≠ 0) :
    localHeight x ≤ localHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * localHeight y := by
  classical
  have hMaxEqLeMaxLeft_4 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := prodEqNorm y
  have hN1 := absNormBound y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have hrestA : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (normLeHouse (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              comapEqMul]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (normLeHouse _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' hrestA (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hMaxEqLeMaxLeft_4)) (heightLeFinrank_4 _ hB key)
  have hd1Core : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc localHeight x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = localHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * localHeight y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hd1Core,
            Nat.cast_one]
        rfl
/-- 由h1推出维数非负。 -/
theorem finrankNonneg_2 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ normFinrank x ∧ normFinrank x ≤ finrank ℚ F * localHeight x := by
  have h1 := absNormBound x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (normLeFinrank x)⟩
  unfold normFinrank intHt
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)
/-- 改写后证明秩恒等式。 -/
theorem mulEqAdd_61 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : normFinrank (x * y) =
    normFinrank x + normFinrank y := by
  have h1 := absNormBound x hx
  have h2 := absNormBound y hy
  unfold normFinrank
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]
/-- 改写后证明localHeight恒等式。 -/
theorem arithEqLog (n : ℤ) : localHeight (n : 𝓞 F) = intHt n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    heightLeFinrank_4 _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have hNeA : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, comapEqMul]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := hNeA
  have hgeAux : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := normLeHouse (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold localHeight intHt
  rw [le_antisymm hle' hgeAux]
/-- 改写后证明秩恒等式。 -/
theorem finrankEq_54 (n : ℤ) : normFinrank (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold normFinrank
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]
end NormEqProdEmbeddingsHxy
/-- 由mulLeAdd_4推出MaxDerivationCond。 -/
theorem finrankBoundFinrankNonneg : MaxDerivationCond := by
  intro F _ _ x y
  exact ⟨NormEqProdEmbeddingsHxy.mulLeAdd_4 x y, NormEqProdEmbeddingsHxy.addLeMax_9 x y, NormEqProdEmbeddingsHxy.houseCanonicalEmbeddingEq x,
      valueNonneg_7 x,
    fun hy => NormEqProdEmbeddingsHxy.finrankBound_47 x y hy, fun hx => NormEqProdEmbeddingsHxy.finrankNonneg_2 x hx,
    fun hx hy => NormEqProdEmbeddingsHxy.mulEqAdd_61 x y hx hy,
    fun n => ⟨NormEqProdEmbeddingsHxy.arithEqLog n, NormEqProdEmbeddingsHxy.finrankEq_54 n⟩⟩
end Arithmetic.F
end
end

/- P.M79669 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
section DvdNotDvdNotUnit
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明秩恒等式。 -/
theorem normFinrankEqLog (x : 𝓞 F) : normFinrank x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold normFinrank
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
/-- 改写后证明乘积恒等式。 -/
theorem idealEq_60 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]
/-- 改写后证明乘积恒等式。 -/
theorem normFinrankEq {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    normFinrank (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * normFinrank (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [normFinrankEqLog, idealEq_60]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, normFinrankEqLog]
/-- 用归纳法证明和式恒等式。 -/
theorem rangeEqAdd_9 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
/-- 由多项式不等式推出和式的上界。 -/
theorem sumLePow_8 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := rangeEqAdd_9 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have h6Aux : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith
/-- 改写后证明localHeight非正。 -/
theorem valueNonpos_20 (hL : MaxDerivationCond) : localHeight (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [intHt]
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul_21 (hL : MaxDerivationCond) (x : 𝓞 F) (k : ℕ) : localHeight (x ^ k) ≤ k * localHeight x := by
  induction k with
  | zero => simpa using valueNonpos_20 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]
/-- 用归纳法证明乘积的上界。 -/
theorem prodLeSum_4 (hL : MaxDerivationCond) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    localHeight (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * localHeight (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueNonpos_20 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, powLeMul_21 hL (u a) (k a)]
end DvdNotDvdNotUnit
end Arithmetic.F
end
end

/- P.M91635 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module
section aux
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明该量非负。 -/
private lemma valueNonneg_222 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _
/-- 改写后证明至多为一。 -/
private lemma oneBound_180 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r
/-- 用归纳法证明幂的上界。 -/
private lemma maxBound_41 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using oneBound_180 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1))
        hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (valueNonneg_222 w _)
          (pow_nonneg (le_max_of_le_left (valueNonneg_222 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)
end aux
section aux2
variable {K : Type} [Field K] [NumberField K]
/-- 用外延性验证所需的n存在。 -/
private lemma powEqIdeal_2 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩
/-- 改写后证明幂恒等式。 -/
private lemma maxEq_40 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) :
    max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact maxBound_41 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)
end aux2
section aux3
variable {K : Type} [Field K] [NumberField K]
/-- 清分母后证明乘积恒等式。 -/
private lemma finitePlaceEq_2 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hIdef
  have hCEq_3 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  obtain ⟨n, hn, g, hg⟩ := powEqIdeal_2 I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hCEq_3 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcKCore : (c : K) ≠ 0 := by exact_mod_cast hc
  have hToNatEq : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hToNatEq (pow_ne_zero _ hcKCore)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (valueNonneg_222 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcKCore, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, maxEq_40 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.hasFiniteMulSupport hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNBound_5 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hUnivGtGood_2 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hcqCore : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hNormNeNormNeZeroIff_3 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormNeNormNeZeroIff_3), ← hgq, ← hcqCore, ← map_pow (Algebra.norm ℚ) (c : K) n,
        ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcKCore)]
  rw [hq] at hP
  push_cast at hP
  have hSumMemRange : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hSumMemRange (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  field_simp
end aux3
/-- 清分母后证明该结论。 -/
theorem finrankCastPos_2 : NumberFieldFinrankCond_62 := by
  intro F _ _ a c hc
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : (finrank ℚ F : ℝ) * AbcStatement.ht ((a : F) / c) = Height.logHeight₁ ((a : F) / c) := by
    unfold AbcStatement.ht; field_simp
  have h2 : Height.logHeight₁ ((a : F) / c) = Real.log (Height.mulHeight₁ ((a : F) / c)) := rfl
  rw [h1, h2, NumberField.mulHeight₁_eq]
  have hinf : 0 < ∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
  have hLogEq_63 : Real.log (∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
    rw [Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hCEq_3 : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  have hIdealEqPosOfNeZero_2 : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, c}) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have hNBound_5 : 0 < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have hFinitePlaceEq_5 : (∏ᶠ w : FinitePlace F, max (w ((a : F) / c)) 1) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
    rw [eq_div_iff hIdealEqPosOfNeZero_2.ne']; exact finitePlaceEq_2 a c hc
  rw [Real.log_mul hinf.ne' (by rw [hFinitePlaceEq_5]; exact (div_pos hNBound_5 hIdealEqPosOfNeZero_2).ne'), hFinitePlaceEq_5,
    Real.log_div hNBound_5.ne' hIdealEqPosOfNeZero_2.ne', hLogEq_63]
  unfold normFinrank
  ring
end Arithmetic.F
end
end

/- P.M82907 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField UniqueFactorizationMonoid
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex idlInc pNeDeg)
namespace ProdMultisetCountCountPos
/-- 化简后证明ex恒等式。 -/
theorem idealInclusionEq_17 {r v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧
    pNeDeg r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, pNeDeg, h, ↓reduceDIte, ↓reduceIte, this, and_self]
/-- 化简后证明ex恒等式。 -/
theorem idealInclusionEq_14 {r v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ pNeDeg r v = v / r := by
  simp only [ex, idlInc, pNeDeg, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
/-- 改写后证明乘积的上界。 -/
theorem idealInclusionLeV {r v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * pNeDeg r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeIdealInclusion {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * pNeDeg r v := by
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
/-- 以乘积定义idealAux_22。 -/
def idealAux_22 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
    P ^ pNeDeg r ((normalizedFactors I).count P)
/-- 由2推出normalizedFactors为正。 -/
theorem normalizedFactorsPos {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
/-- 由h0推出绝对范数非零。 -/
theorem idealNeZero_2 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)
/-- 改写后证明对数恒等式。 -/
theorem logEq_74 (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)
/-- 改写后证明属于normalizedFactors。 -/
theorem normalizedFactorsEqI {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)
/-- 改写后证明乘积恒等式。 -/
theorem idealEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, idealAux_22 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (idlInc r ((normalizedFactors I).count P)) * pNeDeg r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => idlInc r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [idealAux_22, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
/-- 改写后证明对数恒等式。 -/
theorem logEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
        (pNeDeg r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [idealAux_22]
  exact logEq_74 _ _ fun P hP => idealNeZero_2 (Finset.mem_filter.1 hP).1
end ProdMultisetCountCountPos
open ProdMultisetCountCountPos in
/-- 整理多项式得PairwiseCoprimeCond。 -/
theorem primeFactorsFactorization : PairwiseCoprimeCond := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨idealAux_22 r I, ?_, ?_⟩
  · rw [idealEqNormalizedFactors]
    conv_rhs => rw [← normalizedFactorsEqI hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (idealInclusionLeV (normalizedFactorsPos hP))
  · have hLogEqArith : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← normalizedFactorsEqI hI]
      exact logEq_74 _ _ fun P hP => idealNeZero_2 hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (idlInc r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((pNeDeg r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [logEqNormalizedFactors, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => idlInc r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, hLogEqArith, uniqueFactorizationMonoidAux, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := mulLeIdealInclusion hr1 (normalizedFactorsPos hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
end Arithmetic.F
end
end

/- P.M44652 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 以求和定义evalNe2。 -/
def evalNe2 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))
end Arithmetic
end
end
end

/- P.M43051 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLe
open APF MvPolynomial NumberField
section House
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 由house推出共轭绝对值非负。 -/
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 改写后证明共轭绝对值的上界。 -/
theorem scaleRootsIffEval {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明共轭绝对值的上界。 -/
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后证明共轭绝对值至多为一。 -/
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明共轭绝对值的上界。 -/
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end House
end HouseNormMulLe
end Arithmetic
end
end
end

/- P.M37527 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLe
open NumberField Polynomial
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 由house推出共轭绝对值非负。 -/
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 改写后证明共轭绝对值的上界。 -/
theorem scaleRootsIffEval {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s,
    house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明共轭绝对值的上界。 -/
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后证明共轭绝对值至多为一。 -/
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明共轭绝对值的上界。 -/
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end NormMulLeNormSumLe
end Arithmetic
end
end
end

/- P.M93498 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 以求和定义wittVectorAevalEq_2。 -/
def wittVectorAevalEq_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    psIdl K (fun _ : ι × Fin d => n) →ₐ[K] psIdl K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p
        (fun _ : ι × Fin d => n) K (q.1, a))
end Arithmetic
end
end
end

/- P.M34589 -/
/- 用正特征中的展开和消元传递加权条件。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial
/-- 以求和定义wittVector_15。 -/
def wittVector_15 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M48956 -/
/- 用正特征中的展开和消元传递加权条件。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial
section Inverse
variable {p : ℕ} [Fact p.Prime]
/-- 整理多项式得属于Finset.range。 -/
theorem rangeEqPow_4 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEq_45 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := rangeEqPow_4 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h
/-- 用归纳法证明系数为零。 -/
theorem wittVectorEqZero_8 {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WVD.ToSum.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowA : ∀ m : ℕ, WVD.ToSum.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WVD.ToSum.Z.mul ih h1
  exact hpowA n j hj
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEq_33 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittVector_15 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepVec.wittIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact wittVectorEqZero_8 n D hj
  rw [wittVectorEq_45, map_sub, hz, map_zero, sub_zero]
/-- 由整数约束推出WVD.AnalyticAtH。 -/
theorem wittVector_55 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)
end Inverse
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M21260 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open WittGeo
/-- 由accCard推出x.map。 -/
private theorem mulVecLinAux_3 {α β : Type} {q : β → Prop} {f : α → β} {x : sm6 α} (h : x.ForAllA fun a => q (f a)) :
    (x.map f).ForAllA q := sm6.ForAllA.accCard (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h
/-- 验证a.map。 -/
private theorem mulPosIffOfPosLeft {V V' : Type} (f : V → V') {a : IhCases V} (h : a.SrLam) : (a.map f).SrLam := by
  cases a <;> exact h
/-- 由多项式不等式推出所需的σ₁存在。 -/
private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {σ : ℝ}
  {E : mat2 n → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubm E)) {P : BindD}
/-- 由线性关系推出所需的D存在。 -/
private theorem equivFinE (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (PrimeDepDepData p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := PPM.WCP.depAux_17 n) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : PrimeDepDepData p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N)
/-- 组合各分量定义mulPosIffOfPosLeft_2。 -/
abbrev WittGeo.mulPosIffOfPosLeft_2 : ResidueParameter (PPM.WCP.depAux_17 n) := ⟨p, W.M, σ ^ 2, d.midMem, P, ok, D, m, hCutEqMin, h⟩
/-- 由定义得mulPosIffOfPosLeft_2。 -/
private theorem evalEqZero (hn : 0 < n) {s : UFRep} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : IhCases (Pt (ZMod (p ^ n)))) (ha : a.SrLam) :
    (mulPosIffOfPosLeft_2 d ok hCutEqMin h).Pair ((s.S n a).eval (prodGt2 ζ E σ)) (submSubfield_11 p (ResGeo.PFC p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, memFilterMemUniv hn ha.1, depE7 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := subLeRexp hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, valMap d hA hN hΔ ω γ, rfl⟩
end Prime
/-- 由多项式不等式推出SubmForAllDataCond_2。 -/
theorem sumMemMap : SubmForAllDataCond_2 matrixAux_219 primeSubm_2 := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair (WCP.depAux_17 n)
  set k : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WCP.inrE (WCP.depAux_17 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff (WCP.depAux_17 n)) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp val primesAux_25
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨fromBlocksE⟩ := ValMvP.blocks ex (fIff (PPM.WCP.depAux_17 n)) (elimInrSubm E) (fIffLtN hn) (elimInrFIffGt valE2)
  let d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubm E) := ⟨ex, fIffLtN hn, elimInrFIffGt valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := mulPosIffOfPosLeft_2 d ok hCutEqMin h
  have analyticAtA : primesAux_25 = S.X.analyticAtA S.P := congrArg₂ RLat.rel (dep25 d InrGtCond) (dep24 d InrGtCond EmptyCarrier hMulEq_53)
  have pair := evalEqZero d ok hCutEqMin h hn (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) _ (fun a => (UFRep.S ⟨A, ε, hA, εpos⟩ n a).eval (prodGt2 ζ E σ))
      (submSubfield_11 p (ResGeo.PFC p) n P.N) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))
      (mulVecLinAux_3 ((hok q hq).1.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
      (mulVecLinAux_3 ((hok q hq).2.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [val, sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    rw [atomSupEq, atomSupEq]
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88
end APF.PPM
end
end

/- P.M62012 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 取sgEval为Fintype.card (WCP.inrE dep)。 -/
abbrev sgEval {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WCP.inrE dep)
/-- 要求该结论。 -/
def DepCond_16 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : ResidueParameter dep → ℝ → Prop) : Prop :=
  ∀ S : ResidueParameter dep, S.P.ε ≤ ε₀ → Q S C
/-- 要求系数的上界。 -/
def VolumeRealCond : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + cVCore (Fintype.card B) * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalCond τ (c + s) (N + s)) ≤ volume.real (CoeffEvalCond τ c N) + cVCore (Fintype.card B) * (s / N) * volume.real (coeffCond B N)
/-- 要求所需的t存在。 -/
def DepDepCondCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (coeffEqF (sgEval dep)) 1 fun S C => ∃ t, S.GeneralPositionA t C
/-- 要求系数的上界。 -/
def DepVolumeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ResidueParameter dep),
  S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.elimInrDep_6 * ((1 + isAdicCompleteIdeal_2 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N))
/-- 要求所需的V'存在。 -/
def DepPtsCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ResidueParameter dep), ∃ V' : ℝ,
  S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧
  (1 - maxAux_40 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V'
/-- 要求基数的上界。 -/
def DepElimInrCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ResidueParameter dep)
  (τ : WCP.inrE dep → ℝ) (c : ℝ), ProbabilityMono.sm3 τ →
  ProbabilityMono.zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
    ProbabilityMono.zMod7 S τ c S.P.N + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P
/-- 要求秩的上界。 -/
def DepGeneralPositionCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : ResidueParameter dep) t,
  S.GeneralPositionA t C₀ → ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), ProbabilityMono.sm3 τ →
  c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
  ProbabilityMono.logLeRk S τ c * rank (S.oneLeVal t) ≤ ProbabilityMono.zMod7 S τ c' S.P.N + maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
/-- 要求基数的上界。 -/
def DepDepCondCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_30 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求秩的上界。 -/
def DepDepCondCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_45 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P
/-- 要求秩的上界。 -/
def DepCondDepCond_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求DepCondDepCond_2。 -/
def DepMaxCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondDepCond_2 dep C₀ (maxAux_28 (sgEval dep) C₀) 1
/-- 要求RLat.rkDist的上界。 -/
def DepDepCondCond_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求RLat.rkDist的上界。 -/
def DepDepCondCond_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_37 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求维数的上界。 -/
def DepCondDepCond {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (finrankAux (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
/-- 要求DepCondDepCond。 -/
def DepMaxCond : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), DepCondDepCond dep (maxAux_15 (sgEval dep)) 1
/-- 要求基数为正。 -/
def CardMaxSqrtCond : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < maxSqrt (Fintype.card B) n ε ∧ 0 < maxMaxSqrt (Fintype.card B) n ε ∧
  ∀ σ, maxMaxSqrt_2 (Fintype.card B) n ε ≤ σ → ∃ P : BindD, P.A = maxSqrt (Fintype.card B) n ε * σ ∧
    P.N = ε / maxSqrt (Fintype.card B) n ε * σ ∧ P.R = maxSqrt_2 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.SrLam j (σ ^ 2) ∧ maxMaxSqrt (Fintype.card B) n ε ≤ P.r * volume.real (coeffCond B P.N)
/-- 要求VolumeRealCond。 -/
def ArithConstantFamilyCond_5 : Prop := VolumeRealCond
/-- 要求DepDepCondCond_6。 -/
def ArithConstantFamilyCond_11 : Prop := DepDepCondCond_6
/-- 要求DepVolumeCond。 -/
def ArithConstantFamilyCond_4 : Prop := VolumeRealCond → DepVolumeCond
/-- 要求DepPtsCond。 -/
def ArithConstantFamilyCond_9 : Prop := VolumeRealCond → DepPtsCond
/-- 要求DepElimInrCond。 -/
def ArithConstantFamilyCond_10 : Prop := VolumeRealCond → DepElimInrCond
/-- 要求该结论。 -/
def ArithConstantFamilyCond_6 : Prop := DepElimInrCond → DepGeneralPositionCond
/-- 要求DepDepCondCond_4。 -/
def ArithConstantFamilyCond_13 : Prop := DepVolumeCond → DepDepCondCond_4
/-- 要求DepDepCondCond_7。 -/
def ArithConstantFamilyCond_8 : Prop := DepPtsCond → DepDepCondCond_7
/-- 要求DepMaxCond_2。 -/
def ArithConstantFamilyCond : Prop := DepDepCondCond_4 → DepDepCondCond_7 → DepMaxCond_2
/-- 要求DepDepCondCond_2。 -/
def ArithConstantFamilyCond_2 : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_2
/-- 要求DepDepCondCond_3。 -/
def ArithConstantFamilyCond_3 : Prop := DepMaxCond_2 → DepDepCondCond_4 → DepGeneralPositionCond → DepDepCondCond_3
/-- 要求DepMaxCond。 -/
def ArithConstantFamilyCond_7 : Prop := DepDepCondCond_6 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepMaxCond
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M95917 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
namespace ManyCoeEquivFunOnFiniteSymm
open APF.PPM.WittGeo.RPosPiUnivIcc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : ResidueParameter dep)
/-- 由线性关系推出基数的上界。 -/
theorem subBound_75 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift
/-- 化简后证明属于framePre。 -/
theorem framePreEq_14 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm
/-- 由线性关系推出属于framePre。 -/
theorem framePreLeCard_2 : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _]
/-- 由线性关系推出基数的上界。 -/
theorem framePreLeCard_3 {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le
/-- 由线性关系推出基数的上界。 -/
theorem cardLeFramePre_3 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le
/-- 清分母后证明所需的t存在。 -/
theorem subLeMul_11 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_3 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_75 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [framePreLeCard_3 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_14, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_14, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard_2 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ManyCoeEquivFunOnFiniteSymm
/-- 由线性关系推出该结论。 -/
theorem depGeneralPosition : ArithConstantFamilyCond_11 := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPositionA t (5 * (13 * (Fintype.card (WCP.inrE dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := ManyCoeEquivFunOnFiniteSymm.subLeMul_11 S rfl
  rw [RPosPiUnivIcc.frameIffMul (RPosPiUnivIcc.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound
section matrixPowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 由abs_nonneg推出C₀非负。 -/
theorem valueNonneg_361 {S : ResidueParameter dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
/-- 由多项式不等式推出秩的上界。 -/
theorem submMatrixLeLift (S : ResidueParameter dep) {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
/-- 改写后证明S.X.analyticAtA恒等式。 -/
theorem analyticAtEqSub_2 (S : ResidueParameter dep) : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end matrixPowerSeries
/-- 由多项式不等式推出该结论。 -/
theorem depCount_2 : ArithConstantFamilyCond_13 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep)) := by unfold isAdicCompleteIdeal_2 cVCore; positivity
  show |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤
    2 * (isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep)) + (1 + isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep))) * |C₀| +
      10 * Fintype.card (WCP.inrE dep)) * S.P.ε * S.X.analyticAtA S.P
  generalize isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := valueNonneg_361 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValuationBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
/-- 由线性关系推出该结论。 -/
theorem depCount : ArithConstantFamilyCond_8 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ maxAux_40 (Fintype.card (WCP.inrE dep)) := by unfold maxAux_40 cVCore; positivity
  show rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
    (2 * (maxAux_40 (Fintype.card (WCP.inrE dep)) + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2) *
      S.P.ε * S.X.analyticAtA S.P
  generalize maxAux_40 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := valueNonneg_361 ht
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (submMatrixLeLift S (le_top (a := S.X.psIdl S.P))).2
  have bottomCore := (submMatrixLeLift S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomCore
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkCore : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkCore
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [analyticAtEqSub_2 S]
/-- 由线性关系推出该结论。 -/
theorem totDep : ArithConstantFamilyCond := by
  intro tot basAux ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ maxAux_45 (sgEval dep) C₀ := by unfold maxAux_45 maxAux_40 cVCore; positivity
  show |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ (maxAux_30 (sgEval dep) C₀ + maxAux_45 (sgEval dep) C₀ + 2) * S.P.ε * S.X.analyticAtA S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have completionE := basAux dep C₀ S hS t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := submMatrixLeLift S (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := submMatrixLeLift S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ maxAux_45 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [ResidueParameter.existsAlgebraicIndepOnInjective, abs_le]
  constructor <;> linarith [analyticAtEqSub_2 S]
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M39891 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 改写后证明乘积的上界。 -/
theorem realVolume (P : BindD) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h
/-- 清分母后证明基数恒等式。 -/
theorem charpolyEqEq_2 {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring
/-- 清分母后证明指数至少为一。 -/
theorem oneLeMaxSqrt (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ maxSqrt b n ε ∧ 20 * (n : ℝ) ≤ maxSqrt b n ε ∧
      Real.exp (-(maxSqrt b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have hn0Aux : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have realAux_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hClosedBallMembership : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : maxSqrt b n ε = 4 * n * M := rfl
  have hq : maxSqrt b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have varsX_3 : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have extAux_17 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt hClosedBallMembership
      nlinarith [Real.sqrt_nonneg X]
    have hexpAux : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have hvalAux : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := hvalAux
/-- 由线性关系推出指数的上界。 -/
theorem expLeCharpolyEq {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ IntgGeLe.charpolyE j 1 fun _ => (A, 0) := by
  unfold IntgGeLe.charpolyE
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [IntgGeLe.expEq_67 _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have hJBound_2 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)
/-- 清分母后证明所需的P存在。 -/
theorem charpolyEqEq_3 {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (finsuppSingle_53 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (htailAux_3 : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  intro σ hValuationGt
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValuationGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValuationGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq_2 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @realVolume P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le
/-- 清分母后证明CardMaxSqrtCond。 -/
theorem cardMulNonneg : CardMaxSqrtCond := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hn0Aux : (0 : ℝ) < n := by exact_mod_cast hn
  have hJBound_2 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, finsuppSingle_53⟩ := oneLeMaxSqrt b n hn hε hε₁
  have helimAux := expLeCharpolyEq j n (maxSqrt b n ε) hjn
  have hA : 0 < maxSqrt b n ε := by linarith
  have hDivPos3 : 0 < maxSqrtExp b n ε := div_pos hε hA
  have hMaxSqrtEq : maxSqrtExp b n ε = ε / maxSqrt b n ε := rfl
  set A := maxSqrt b n ε with hAEqAdd
  set ν := maxSqrtExp b n ε with hν
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hclAux : expMaxSqrt b n ε ≤ c := mul_le_mul_of_nonneg_right helimAux (by positivity)
  have hcl0 : 0 < expMaxSqrt b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε hDivPos3) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => hJBound_2 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (expMaxSqrt b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos hcl0 (pow_pos (mul_pos hε hDivPos3) _))
  set Y := (b * n : ℝ) / D with hY
  have hY0Aux : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have hMaxSqrtEqMax : maxSqrt_2 b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have kAux : 0 < maxSqrt_2 b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm)
  have hMaxSqrtEqBy : Y ≤ maxSqrt_2 b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ maxSqrt_2 b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
    have h2 := Real.sq_sqrt hY0Aux
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ (b * n : ℝ) / maxSqrt_2 b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have hPowEqLtTwoPowSelf_2 : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← hMaxSqrtEq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclAux (by positivity)) (by positivity)
  have htailAux_3 : 5 * (ε / A) ≤ maxSqrt_2 b n ε := by rw [← hMaxSqrtEq]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
  have hvAux : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos hcl0 hvAux, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6Aux⟩ := charpolyEqEq_3 j hε hε' hn0Aux hJBound_2 hA₁ hAn finsuppSingle_53 kAux htailAux_3 htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ h6Aux⟩
  show expMaxSqrt b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← hMaxSqrtEq]
  exact mul_le_mul_of_nonneg_right hclAux hvAux.le
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M51700 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 由线性关系推出该结论。 -/
theorem depWide : ArithConstantFamilyCond_2 := by
  intro depAux_140 encardBoundDep encardBd2
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := ProbabilityMono.submGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmLe S t (ProbabilityMono.distSubmLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ')) (S.subDep t (S.submDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith
/-- 由线性关系推出该结论。 -/
theorem depSubm_3 : ArithConstantFamilyCond_3 := by
  intro depAux_140 encardBound_21 encardBd2
  intro ι _ _ dep C₀ S hε t h ω γ hω mulReal
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  show _ ≤ maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (encardBound_21 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := encardBd2 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  have split : maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_30 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := by
    simp only [maxAux_37, sgEval]; ring
  rw [split]
  linarith
section depAux_167
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 由S.h.bas推出维数恒等式。 -/
theorem finrankEqCard_14 (S : ResidueParameter dep) :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
/-- 化简后证明基数为正。 -/
theorem cardPos_13 (S : ResidueParameter dep) : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
/-- 由线性关系推出基数非负。 -/
theorem cardNonneg_11 (S : ResidueParameter dep) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    0 ≤ finrankAux b b' ∧ finrankAux b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrankEqCard_14 S))
  rw [finrankAux]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
/-- 清分母后证明维数的上界。 -/
theorem analyticAtFinrank_2 (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ)
    (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |finrankAux b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (finrankAux b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 (cardPos_13 S)
  obtain ⟨low, high⟩ := cardNonneg_11 S b b'
  have factor : finrankAux b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (finrankAux b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      finrankAux b b' / Fintype.card (toLexA S.p dep S.P.N) *
        (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [finrankEqCard_14 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
/-- 借助单调性证明乘积的上界。 -/
theorem analyticAtBound_2 (S : ResidueParameter dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]
/-- 由定义得S.X.psIdl等条件同时成立。 -/
theorem subDepLeMax_2 (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (dep : ι → ℕ) (C₀ : ℝ) (S : ResidueParameter dep) (hS : S.P.ε ≤ 1)
    (t : WCP.inrE dep → ℕ) (ht : S.GeneralPositionA t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (depAux_144 dep C₀ S hS t ht z T θ hT).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (depAux_143 dep C₀ S hS t ht ω γ h₁ h₂).trans (analyticAtBound_2 S (le_max_right _ _))⟩
end depAux_167
/-- 整理多项式得该结论。 -/
theorem depMax : ArithConstantFamilyCond_7 := by
  intro depAux_141 depAux_144 depAux_143 depAux_140 encardBound_21
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) with hC
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, S.Pair (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgebraicIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have hp := subDepLeMax_2 depAux_144 depAux_143 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgebraicIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' h₁ h₂ =>
    (depAux_140 dep _ S hS t ht Z' h₁ h₂).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgebraicIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (finrankAux (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end Arithmetic.E.ConstantFamilyCore
end
end
