import Conjectures.Goldbach.Ogp12SieveShift.SsAInterface
import Conjectures.Goldbach.Ogp12SieveShift.SsAPsi

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped Classical Topology
open GaussianChen Finset Filter
noncomputable section

def ssTwist {d : GaussianInt} (X : ℕ) (χ : GaussianChar d) : ℂ :=
   ∑ p ∈ gPrimeBall X, (Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p

def ssPrimary {d : GaussianInt} (X : ℕ) (χ : GaussianChar d) : ℂ :=
   ∑ p ∈ gPrimaryPrimes X, (gLambda p : ℂ) * gCharEval χ p

lemma ssTwist_even {d : GaussianInt} (X : ℕ) {χ : GaussianChar d} (he : IsEvenChar χ) :
    ssTwist X χ = 4 * ssPrimary X χ := by
  rw [ssTwist, sum_gPrimeBall_eq_sum_units_primary]
  have h : (∑ _ ∈ gUnits, ssPrimary X χ) = 4 * ssPrimary X χ := by
    rw [sum_const,card_gUnits,nsmul_eq_mul]; norm_num
  rw [← h]
  refine sum_congr rfl fun u hu => sum_congr rfl fun p hp => ?_
  have hu' := (mem_gUnits_iff u).mp hu
  rw [gnorm_mul,gnorm_unit hu',one_mul,gCharEval_mul,isEvenChar_unit he hu',one_mul,
    gLambda_prime (mem_gPrimaryPrimes.mp hp).1]

lemma ssTwist_odd {d : GaussianInt} (X : ℕ) {χ : GaussianChar d} (he : ¬ IsEvenChar χ) :
    ssTwist X χ = 0 :=
  sum_gPrimeBall_eq_zero_of_not_even he X (fun p => (Real.log (gnorm p : ℝ) : ℂ))
    (fun z => by rw [gnorm_mul, gnorm_gi, one_mul])

lemma ssPrimary_principal {X : ℕ} (hx : 2 ≤ X) {d : GaussianInt} (hd : d ≠ 0)
    (hdX : (gnorm d:ℝ) ≤ (X:ℝ)^2) :
    ‖ssPrimary X (1 : GaussianChar d) - (gTheta X : ℂ)‖ ≤
      12 * (Real.log X)^3 := by
  have he : (gTheta X : ℂ) - ssPrimary X (1 : GaussianChar d) =
      ((∑ p ∈ (gPrimaryPrimes X).filter (fun p => ¬ IsCoprime p d), gLambda p : ℝ) : ℂ) := by
    rw [ssPrimary,gTheta, Complex.ofReal_sum, ← Finset.sum_sub_distrib,
      Complex.ofReal_sum, Finset.sum_filter]
    refine sum_congr rfl fun p hp => ?_
    rw [gLambda_prime (mem_gPrimaryPrimes.mp hp).1]
    by_cases h : IsCoprime p d
    · have hh : gCharEval (1 : GaussianChar d) p = 1 :=
        MulChar.one_apply (isUnit_gModMk_iff.mpr h)
      simp [hh,h]
    · simp [gCharEval_eq_zero_of_not_isCoprime _ h,h]
  rw [norm_sub_rev, he, Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg fun p _ => gLambda_nonneg p)]
  have hsub : gPrimaryPrimes X ⊆ gPrimaryBall X := Finset.filter_subset _ _
  have hsub' := Finset.monotone_filter_left (fun p => ¬ IsCoprime p d) hsub
  refine (sum_le_sum_of_subset_of_nonneg hsub' (fun p _ _ => gLambda_nonneg p)).trans
    ((sum_gPrimaryBall_gLambda_not_coprime_le hd hx).trans ?_)
  have hx' : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have hu : (gnorm d:ℝ)+1 ≤ (X:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hx' (sq_nonneg (X:ℝ))]
  have hl := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hl
  push_cast at hl
  calc
    _ ≤ 4 * (3 * Real.log X) * (Real.log X)^2 := by gcongr
    _ = _ := by ring

lemma ssPrimary_nonprincipal {X : ℕ} (hx : 2 ≤ X) {d : GaussianInt} (hd : d ≠ 0)
    (χ : GaussianChar d) :
    ‖ssPrimary X χ - ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z‖ ≤
      40 * Real.sqrt (X:ℝ) * (Real.log X)^2 := by
  have hsub : gPrimaryPrimes X ⊆ gPrimaryBall X := Finset.filter_subset _ _
  rw [ssPrimary,norm_sub_rev, ← sum_sdiff_eq_sub hsub]
  refine (norm_sum_le _ _).trans ?_
  have hdiff : ∑ z ∈ gPrimaryBall X \ gPrimaryPrimes X, gLambda z = gPsi X - gTheta X := by
    rw [sum_sdiff_eq_sub hsub, gPsi, gTheta]
    congr 1
    exact sum_congr rfl fun p hp => gLambda_prime (mem_gPrimaryPrimes.mp hp).1
  refine (sum_le_sum (g:=gLambda) ?_).trans (hdiff.le.trans (gPsi_sub_gTheta_le X hx).2)
  intro z _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (gLambda_nonneg z)]
  exact mul_le_of_le_one_right (gLambda_nonneg z) (norm_gCharEval_le_one hd χ z)

theorem ss_twist (hz : SsZeroFree) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : GaussianInt, d ≠ 0 → (gnorm d : ℝ) ≤ (X:ℝ)^2 →
      ∀ χ : GaussianChar d, ‖ssTwist X χ - (if χ = 1 then 4 * (gTheta X : ℂ) else 0)‖ ≤
        (X:ℝ)^(1/2+ε) := by
  have hε2 : 0 < ε/2 := by linarith
  filter_upwards [eventually_ge_atTop 2, ss_psi hz hε2,
    ss_absorb (a:=0) (b:=1/2+ε) 48 3 (by linarith),
    ss_absorb (a:=1/2) (b:=1/2+ε/2) 40 2 (by linarith),
    ss_absorb (a:=1/2+ε/2) (b:=1/2+ε) 8 0 (by linarith)] with X hx hpsi hpr hnon hsmall
  intro d hd hdX χ
  rw [Real.rpow_zero, mul_one] at hpr
  rw [pow_zero,mul_one] at hsmall
  rw [← Real.sqrt_eq_rpow] at hnon
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl, ssTwist_even X isEvenChar_one, ← mul_sub, norm_mul]
    norm_num
    linarith only [ssPrimary_principal hx hd hdX, hpr]
  rw [ite_eq_right hχ,sub_zero]
  by_cases he : IsEvenChar χ
  · rw [ssTwist_even X he,norm_mul]
    norm_num
    have h1 := ssPrimary_nonprincipal hx hd χ
    have h2 := hpsi d hd hdX χ he hχ
    have h3 := norm_le_norm_sub_add (ssPrimary X χ)
      (∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z)
    linarith only [h1,h2,h3,hnon,hsmall]
  rw [ssTwist_odd X he,norm_zero]
  positivity

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
