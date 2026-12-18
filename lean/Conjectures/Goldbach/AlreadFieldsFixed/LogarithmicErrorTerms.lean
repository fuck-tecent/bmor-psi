import Conjectures.Goldbach.AlreadFieldsFixed.FractionalIdealCovers
import Conjectures.Goldbach.AlreadFieldsFixed.MixedEmbeddingLattices

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 逐项比较对数误差，利用次数的正性验证不等式。 -/

/- P.M63704 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module Arithmetic.modularCard
open scoped nonZeroDivisors
namespace SideCond
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeB_3 (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _
/-- 由div_nonneg推出logRootDiscr非负。 -/
theorem valueNonneg_11 : 0 ≤ logRootDiscr F :=
  div_nonneg Arithmetic.LeadInlCarrier.ArithCond_105.logNonneg (Nat.cast_nonneg _)
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_131 : Real.log (finrankExp F) ≤ 2 * cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := valueNonneg_11 (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [finrankExp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, cfAux_2]
  push_cast
  nlinarith
/-- 由多项式不等式推出维数的上界。 -/
theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp valueNonneg_11
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [finrankExp]
  nlinarith
end SideCond
open Arithmetic.LeadInlCarrier.ArithCond_105 SideCond in
/-- 用反证法证明SideCond。 -/
theorem elimLogPos : SideCond := by
  intro hHcardEq F _ _ n A hA hfin hn
  classical
  have hn0Aux : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge)
      (fun h => (logPos_4 w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have hRangeEqSumNonneg : 0 ≤ ∑ᶠ w, n w := finsum_nonneg hn0Aux
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ cfAux_2 F :=
    (add_nonneg) (by linarith [Real.log_nonneg hd1Aux]) (valueNonneg_11 (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases hTe : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : varLocalHeight (1 : 𝓞 F) = 0 := by
        rw [varLocalHeight, max_eq_left (houseLeB_3 _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [hTe] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => aMemMaximalIdeal w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
      (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with hJA
  have hJ0Aux : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ =>
        pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have hIdealEqBy_2 : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have hOneLeRpowEq : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have hprodA : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have hFractionalIdealDistinct_3 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr hJ0Aux
  obtain ⟨u', hu', hclAux⟩ := hHcardEq F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) hFractionalIdealDistinct_3
      (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, hprodA, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧
      z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := bMemPow _ _ (ha w) (ha' w) (hy w hw)
    apply bMemPow _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (hIdealEqBy_2 w hw hj)
  have lastAux_7 : ∀ w : InfinitePlace F, w (z : F) ≤ finrankExp F * N₀ := by
    intro w
    have h := hclAux w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
  have hz0Aux : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have hvalAux : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => idealEq_20 w z _ (hzw w hw).1 (hzw w hw).2
  have diffExp : ∀ w ∈ T, -Real.log (w (z : F)) =
      k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [hvalAux w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (hn0Aux w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have hbig : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => oneLeLog_7 hA (hpos w hw) (logPos_4 w)
  have hk1Aux : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := logPos_4 w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, hz0Aux, ?_, ?_, ?_, ?_⟩
  · have hLog9 : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [hJA, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := idealBound_3 w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum,
            Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (hbig w hw)
    have hμ := unfoldFinrankLe (F := F)
    have hlh : varLocalHeight z ≤ Real.log (finrankExp F) + Real.log N₀ := by
      rw [varLocalHeight, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity)
          (max_le (by nlinarith) (houseLeB_3 _ _ lastAux_7))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hLog9 hd.le
    linarith [logBound_131 (F := F)]
  · intro w hw
    obtain ⟨hwTImpl, hk2Aux⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [hvalAux w hwTImpl]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := idealBound_3 w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [diffExp w hwTImpl]
      exact (hb w hwTImpl).1
  · intro w hw
    by_cases hwTImpl : w ∈ T
    · right
      have hk2Aux : k w = 1 := by
        have := hk1Aux w hwTImpl
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨hwTImpl, by omega⟩)
      refine ⟨by rw [hvalAux w hwTImpl, hk2Aux, pow_one], ?_⟩
      have := (hb w hwTImpl).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from hk2Aux] at this
      simpa using this
    · left
      by_contra h
      exact hwTImpl (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨hwTImpl, hk2Aux⟩ := Finset.mem_filter.mp hw
          rw [diffExp w hwTImpl]
          exact (hb w hwTImpl).2.2 hk2Aux
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [hn0Aux w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
end
