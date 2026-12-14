import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.SmoothPoisson
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompDispHelpers
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompDispBase
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompDispOffDiag

open Finset BigOperators
open FouvryRadziwill (tau dyadic2 psiBump psiHat)

namespace FouvryRadziwillComp

/-! ### Error Bounds for `compDispU - compDispUVMT` and `compDispV - compDispUVMT` -/

private lemma norm_compDispU_sub_UVMT_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      1 ≤ M → 1 ≤ Q → (∀ q : ℕ, ‖c q‖ ≤ 1) →
      ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ ≤
        C * (Real.log (4 * Q)) ^ κ * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨Cp, hCp, hpois⟩ := poisson_coprime_comp r hr
  obtain ⟨Ct, κt, hCt, htot⟩ := sum_tau_pow_div_totient_Icc_le 1
  refine ⟨Cp * Ct ^ 2, 2 * κt, by positivity, fun M N Q a c β hM hQ hc => ?_⟩
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlog_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  have hdiff : compDispU r M N Q a c β - compDispUVMT M N Q a c β =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) *
        ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂)),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) * (M : ℂ) * ((Nat.totient (q₁ * q₂) : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) := by
    rw [compDispU_eq_expanded]
    unfold compDispUVMT
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hq₁1 := (compSet_mem_props hQ hq₁).1
    have hq₂1 := (compSet_mem_props hQ hq₂).1
    have hcoeffR := u_coeff_eq_inv_totient_lcm hq₁1 hq₂1
    have hcoeffC :
        ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
          (((3 : ℂ) / 2) * (M : ℂ) * ((Nat.totient (q₁ * q₂) : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) =
        ((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℂ)) := by
      have h1 : (((((1 / (Nat.totient q₁ : ℝ)) * (1 / (Nat.totient q₂ : ℝ))) *
            ((Nat.totient (q₁ * q₂) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) : ℝ) : ℂ)) =
          (((1 / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℝ) : ℝ) : ℂ)) :=
        congrArg Complex.ofReal hcoeffR
      push_cast at h1
      calc
        ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
            (((3 : ℂ) / 2) * (M : ℂ) * ((Nat.totient (q₁ * q₂) : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)))
          = (((3 : ℂ) / 2) * (M : ℂ)) *
              ((1 / (Nat.totient q₁ : ℂ)) * (1 / (Nat.totient q₂ : ℂ)) *
                ((Nat.totient (q₁ * q₂) : ℂ) / ((q₁ : ℂ) * (q₂ : ℂ)))) := by
            push_cast; ring
        _ = (((3 : ℂ) / 2) * (M : ℂ)) *
              (1 / ((Nat.totient (qGcd q₁ q₂) : ℂ) * (Nat.lcm q₁ q₂ : ℂ))) := by rw [h1]
        _ = ((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℂ)) := by
            push_cast; ring
    rw [← hcoeffC]
    have hpull : ∀ (A B C : ℂ),
        A * (B * C) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂) =
        A * B *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂) * C := fun A B C => by
      have hre : A * (B * C) *
          (∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂)) =
          (A * B) * (C *
            ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
                β n₁ * starRingEnd ℂ (β n₂)) := by ring
      rw [hre]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => by ring
    rw [hpull, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₂ _ => by ring
  have hsum_tot : ∑ q ∈ compSet Q a, tau q / (Nat.totient q : ℝ) ≤ Ct * (Real.log (4 * Q)) ^ κt := by
    have h1 := htot Q hQ
    have hsub : compSet Q a ⊆ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q) :=
      compSet_subset_Icc_pos Q a
    have hle : ∑ q ∈ compSet Q a, tau q / (Nat.totient q : ℝ) ≤
        ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q),
          ((q.divisors.card : ℝ) ^ 1 / (Nat.totient q : ℝ)) := by
      refine (Finset.sum_le_sum fun q _ => le_of_eq (by unfold tau; rw [pow_one])).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    exact hle.trans h1
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, _‖
      ≤ ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          (Cp * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) *
            ((tau q₁ / (Nat.totient q₁ : ℝ)) * (tau q₂ / (Nat.totient q₂ : ℝ))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hq₁1 := (compSet_mem_props hQ hq₁).1
        have hq₂1 := (compSet_mem_props hQ hq₂).1
        have hinner : ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂)),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * (M : ℂ) * ((Nat.totient (q₁ * q₂) : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)))‖ ≤
            (Cp * (tau q₁ * tau q₂)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          refine comp_norm_sum_beta_mul_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (mul_nonneg hCp.le (mul_nonneg (FouvryRadziwill.tau_nonneg _) (FouvryRadziwill.tau_nonneg _)))
            β _ fun _ _ _ _ => ?_
          exact (hpois (q₁ * q₂) M (Nat.mul_pos hq₁1 hq₂1) hM).trans
            (mul_le_mul_of_nonneg_left (FouvryRadziwill.tau_mul_le q₁ q₂ hq₁1 hq₂1) hCp.le)
        have hnorm_wt :
            ‖(((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)‖ =
            (1 / (Nat.totient q₁ : ℝ)) * (1 / (Nat.totient q₂ : ℝ)) := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient q₁ : ℝ)),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient q₂ : ℝ))]
        rw [norm_mul, norm_mul, hnorm_wt]
        have h1 : ‖c q₁ * starRingEnd ℂ (c q₂)‖ *
            ((1 / (Nat.totient q₁ : ℝ)) * (1 / (Nat.totient q₂ : ℝ))) ≤
            (1 / (Nat.totient q₁ : ℝ)) * (1 / (Nat.totient q₂ : ℝ)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (comp_norm_c_mul_conj_le_one hc q₁ q₂) (by positivity)
        exact (mul_le_mul h1 hinner (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    _ = (Cp * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) *
          (∑ q ∈ compSet Q a, tau q / (Nat.totient q : ℝ)) ^ 2 := by
        have hrhs : ∀ A : ℝ, A * (∑ q ∈ compSet Q a, tau q / (Nat.totient q : ℝ)) ^ 2 =
            ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
              A * ((tau q₁ / (Nat.totient q₁ : ℝ)) * (tau q₂ / (Nat.totient q₂ : ℝ))) := by
          intro A
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        exact (hrhs _).symm
    _ ≤ (Cp * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) * (Ct * (Real.log (4 * Q)) ^ κt) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
            div_nonneg (FouvryRadziwill.tau_nonneg _) (Nat.cast_nonneg _)) hsum_tot 2)
          (by positivity)
    _ = (Cp * Ct ^ 2) * (Real.log (4 * Q)) ^ (2 * κt) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm κt 2]; ring

private lemma norm_compDispV_sub_UVMT_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ ∀ (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      1 ≤ M → 1 ≤ Q → (∀ q : ℕ, ‖c q‖ ≤ 1) →
      ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖ ≤
        C * Q * (Real.log (4 * Q)) ^ κ * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨Cp, hCp, hpois⟩ := poisson_ap_coprime_comp r hr
  obtain ⟨Ct, κt, hCt, htot⟩ := sum_tau_pow_div_totient_Icc_le 1
  refine ⟨2 * Cp * Ct, κt, by positivity, fun M N Q a c β hM hQ hc => ?_⟩
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlog_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  have hdiff : compDispV r M N Q a c β - compDispUVMT M N Q a c β =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) *
                ((∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
                  ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
    rw [compDispV_eq_expanded r hQ]
    unfold compDispUVMT
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hq₁1 := (compSet_mem_props hQ hq₁).1
    have hq₂1 := (compSet_mem_props hQ hq₂).1
    have hcoeffR := v_coeff_eq_inv_totient_lcm hq₁1 hq₂1
    have hcoeffC :
        (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
          (((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) *
            ((∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) : ℝ) : ℂ)) =
        ((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℂ)) := by
      set S : ℝ := ∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)
      have h1 : (((1 / (Nat.totient q₂ : ℝ)) * ((1 / (q₁ : ℝ)) * S) : ℝ) : ℂ) =
          (((1 / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℝ) : ℝ) : ℂ)) :=
        congrArg Complex.ofReal hcoeffR
      push_cast at h1
      calc
        (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) * (((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (S : ℂ))
          = (((3 : ℂ) / 2) * (M : ℂ)) * ((1 / (Nat.totient q₂ : ℂ)) * ((1 / (q₁ : ℂ)) * (S : ℂ))) := by
            push_cast; ring
        _ = (((3 : ℂ) / 2) * (M : ℂ)) *
              (1 / ((Nat.totient (qGcd q₁ q₂) : ℂ) * (Nat.lcm q₁ q₂ : ℂ))) := by rw [h1]
        _ = ((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℂ)) := by
            push_cast; ring
    rw [← hcoeffC]
    have hpull : ∀ (A B C : ℂ),
        A * (B * C) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂) =
        A * B *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂) * C := fun A B C => by
      have hre : A * (B * C) *
          (∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂)) =
          (A * B) * (C *
            ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
                β n₁ * starRingEnd ℂ (β n₂)) := by ring
      rw [hre]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => by ring
    rw [hpull, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₂ _ => by ring
  have hsum_tot : ∑ q ∈ compSet Q a, tau q / (Nat.totient q : ℝ) ≤ Ct * (Real.log (4 * Q)) ^ κt := by
    have h1 := htot Q hQ
    have hle : ∑ q ∈ compSet Q a, tau q / (Nat.totient q : ℝ) ≤
        ∑ q ∈ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q),
          ((q.divisors.card : ℝ) ^ 1 / (Nat.totient q : ℝ)) := by
      refine (Finset.sum_le_sum fun q _ => le_of_eq (by unfold tau; rw [pow_one])).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (compSet_subset_Icc_pos Q a)
          fun _ _ _ => by positivity)
    exact hle.trans h1
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, _‖
      ≤ ∑ _q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a,
          (Cp * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) * (tau q₂ / (Nat.totient q₂ : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hp1 := compSet_mem_props hQ hq₁
        have hp2 := compSet_mem_props hQ hq₂
        have hinner : ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              β n₁ * starRingEnd ℂ (β n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) *
                  ((∑ d ∈ q₂.divisors.filter (fun d : ℕ => Nat.Coprime d q₁),
                    ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) : ℝ) : ℂ))‖ ≤
            (Cp * tau q₂) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          refine comp_norm_sum_beta_mul_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (mul_nonneg hCp.le (FouvryRadziwill.tau_nonneg _)) β _ fun n₁ hn₁ _ _ => ?_
          exact hpois q₁ q₂ n₁ M a hp1.1 hp2.1 hM hp1.2.1 (Finset.mem_filter.mp hn₁).2
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient q₂ : ℝ))]
        have h1 : ‖c q₁ * starRingEnd ℂ (c q₂)‖ * (1 / (Nat.totient q₂ : ℝ)) ≤
            1 / (Nat.totient q₂ : ℝ) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (comp_norm_c_mul_conj_le_one hc q₁ q₂) (by positivity)
        exact (mul_le_mul h1 hinner (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    _ = ((compSet Q a).card : ℝ) *
          ((Cp * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) *
            ∑ q₂ ∈ compSet Q a, tau q₂ / (Nat.totient q₂ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (2 * Q) * ((Cp * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) * (Ct * (Real.log (4 * Q)) ^ κt)) :=
        mul_le_mul (compSet_card_le (by linarith) a)
          (mul_le_mul_of_nonneg_left hsum_tot (by positivity))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
            div_nonneg (FouvryRadziwill.tau_nonneg _) (Nat.cast_nonneg _)))
          (by linarith)
    _ = (2 * Cp * Ct) * Q * (Real.log (4 * Q)) ^ κt * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring

/-! ### Main Term Cancellation: `compDispWMT - compDispUVMT` Bounded by `calEStar` -/

private lemma finite_variance_identity {ι : Type*} (R : Finset ι) (hR : R.card ≠ 0)
    (A B : ι → ℂ) :
    (∑ x ∈ R, A x * starRingEnd ℂ (B x)) -
      (((1 / (R.card : ℝ)) : ℝ) : ℂ) * (∑ x ∈ R, A x) * starRingEnd ℂ (∑ x ∈ R, B x) =
    ∑ x ∈ R, (A x - (((1 / (R.card : ℝ)) : ℝ) : ℂ) * ∑ y ∈ R, A y) *
      starRingEnd ℂ (B x - (((1 / (R.card : ℝ)) : ℝ) : ℂ) * ∑ y ∈ R, B y) := by
  set invR : ℂ := (((1 / (R.card : ℝ)) : ℝ) : ℂ)
  have hinv_conj : starRingEnd ℂ invR = invR := Complex.conj_ofReal _
  have hR_ne : (R.card : ℂ) ≠ 0 := by exact_mod_cast hR
  have hR_mul : (R.card : ℂ) * invR = 1 := by
    dsimp [invR]; push_cast; field_simp [hR_ne]
  set SA : ℂ := ∑ y ∈ R, A y
  set SB : ℂ := ∑ y ∈ R, B y
  have hexp : ∀ x : ι,
      (A x - invR * SA) * starRingEnd ℂ (B x - invR * SB) =
      A x * starRingEnd ℂ (B x) - invR * (A x * starRingEnd ℂ SB) -
        invR * (SA * starRingEnd ℂ (B x)) + invR * invR * (SA * starRingEnd ℂ SB) := fun x => by
    rw [map_sub, map_mul, hinv_conj]; ring
  rw [Finset.sum_congr rfl fun x _ => hexp x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, ← map_sum, Finset.sum_const, nsmul_eq_mul]
  change (∑ x ∈ R, A x * starRingEnd ℂ (B x)) - invR * SA * starRingEnd ℂ SB =
    (∑ x ∈ R, A x * starRingEnd ℂ (B x)) - invR * (SA * starRingEnd ℂ SB) -
      invR * (SA * starRingEnd ℂ SB) + (R.card : ℂ) * (invR * invR * (SA * starRingEnd ℂ SB))
  have hlast : (R.card : ℂ) * (invR * invR * (SA * starRingEnd ℂ SB)) =
      invR * (SA * starRingEnd ℂ SB) := by
    calc (R.card : ℂ) * (invR * invR * (SA * starRingEnd ℂ SB))
        = ((R.card : ℂ) * invR) * (invR * (SA * starRingEnd ℂ SB)) := by ring
      _ = 1 * (invR * (SA * starRingEnd ℂ SB)) := by rw [hR_mul]
      _ = invR * (SA * starRingEnd ℂ SB) := one_mul _
  rw [hlast]; ring

private lemma coprime_of_mod_eq_coprime {δ δ' n : ℕ} (hcop : Nat.Coprime δ' δ)
    (hmod : n % δ = δ' % δ) : Nat.Coprime n δ := by
  have h1 : Nat.gcd δ n = Nat.gcd (n % δ) δ := Nat.gcd_rec δ n
  have h2 : Nat.gcd δ δ' = Nat.gcd (δ' % δ) δ := Nat.gcd_rec δ δ'
  change Nat.gcd n δ = 1
  rw [Nat.gcd_comm n δ, h1, hmod, ← h2, Nat.gcd_comm δ δ']
  exact hcop

private lemma coprime_partition_sum (S : Finset ℕ) (f : ℕ → ℂ) {δ v : ℕ} (hδ : 1 ≤ δ) :
    ∑ n ∈ S.filter (fun n : ℕ => Nat.Coprime n (δ * v)), f n =
    ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
      ∑ n ∈ S.filter (fun n : ℕ => n % δ = δ' % δ ∧ Nat.Coprime n v), f n := by
  let R : Finset ℕ := (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)
  have hpart : ∀ n ∈ S,
      (if Nat.Coprime n (δ * v) then f n else 0) =
      ∑ δ' ∈ R, if n % δ = δ' % δ ∧ Nat.Coprime n v then f n else 0 := by
    intro n _
    by_cases hcv : Nat.Coprime n v
    · by_cases hcd : Nat.Coprime n δ
      · have hcdv : Nat.Coprime n (δ * v) := hcd.mul_right hcv
        have hmem : n % δ ∈ R := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
          exact coprime_of_mod_eq_coprime hcd (Nat.mod_mod n δ)
        rw [ite_eq_left_iff.mpr (fun h => absurd hcdv h), Finset.sum_eq_single (n % δ)]
        · exact (ite_eq_left_iff.mpr (fun h => absurd ⟨(Nat.mod_mod n δ).symm, hcv⟩ h)).symm
        · intro δ' hδ' hne
          have hlt : δ' < δ := Finset.mem_range.mp (Finset.mem_filter.mp hδ').1
          refine ite_eq_right_iff.mpr fun h => False.elim (hne ?_)
          rw [← Nat.mod_eq_of_lt hlt, h.1]
        · intro hnm; exact absurd hmem hnm
      · have hndv : ¬ Nat.Coprime n (δ * v) := fun h => hcd (Nat.coprime_mul_iff_right.mp h).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hndv)]
        symm
        refine Finset.sum_eq_zero fun δ' hδ' => ite_eq_right_iff.mpr fun h => False.elim ?_
        exact hcd (coprime_of_mod_eq_coprime (Finset.mem_filter.mp hδ').2 h.1)
    · have hndv : ¬ Nat.Coprime n (δ * v) := fun h => hcv (Nat.coprime_mul_iff_right.mp h).2
      rw [ite_eq_right_iff.mpr (fun h => absurd h hndv)]
      symm
      exact Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.mpr fun h => False.elim (hcv h.2)
  rw [Finset.sum_filter, Finset.sum_congr rfl hpart, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ' _ => (Finset.sum_filter _ _).symm

private lemma coprime_pair_partition_sum (S : Finset ℕ) (β : ℕ → ℂ) {δ k₁ k₂ : ℕ} (hδ : 1 ≤ δ) :
    ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ (δ * k₁)),
      ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ (δ * k₂) ∧ n₁ % δ = n₂ % δ),
        β n₁ * starRingEnd ℂ (β n₂) =
    ∑ δ' ∈ (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ),
      (∑ n₁ ∈ S.filter (fun n₁ : ℕ => n₁ % δ = δ' % δ ∧ Nat.Coprime n₁ k₁), β n₁) *
      starRingEnd ℂ (∑ n₂ ∈ S.filter (fun n₂ : ℕ => n₂ % δ = δ' % δ ∧ Nat.Coprime n₂ k₂), β n₂) := by
  let R : Finset ℕ := (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)
  have hstep1 := coprime_partition_sum S
    (fun n₁ => ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ (δ * k₂) ∧ n₁ % δ = n₂ % δ),
      β n₁ * starRingEnd ℂ (β n₂)) (v := k₁) hδ
  rw [hstep1]
  refine Finset.sum_congr rfl fun δ' hδ' => ?_
  have hcopδ' : Nat.Coprime δ' δ := (Finset.mem_filter.mp hδ').2
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
  have hmod1 : n₁ % δ = δ' % δ := (Finset.mem_filter.mp hn₁).2.1
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n₂
  simp only [Finset.mem_filter, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨hS, ⟨_, hck2⟩, hm⟩
    exact ⟨hS, hm.symm.trans hmod1, hck2⟩
  · rintro ⟨hS, hm, hck2⟩
    exact ⟨hS, ⟨coprime_of_mod_eq_coprime hcopδ' hm, hck2⟩, hmod1.trans hm.symm⟩

private lemma norm_compDispWMT_sub_UVMT_le {M N Q : ℝ} (hM : 0 ≤ M) (hQ : 1 ≤ Q) (a : ℤ)
    {c β : ℕ → ℂ} (hc : ∀ q : ℕ, ‖c q‖ ≤ 1) :
    ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ ≤ 12 * (M / Q) * calEStar β N Q := by
  let K : ℕ → Finset ℕ := fun δ =>
    (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun v : ℕ => ⌊Q⌋₊ ≤ δ * v ∧ δ * v ≤ ⌊2 * Q⌋₊)
  let R : ℕ → Finset ℕ := fun δ => (Finset.range δ).filter (fun δ' : ℕ => Nat.Coprime δ' δ)
  let F : ℕ × ℕ × ℕ → ℝ := fun t =>
    ((1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) *
      ∑ δ' ∈ R t.1, (‖eStar β N t.1 δ' t.2.1‖ ^ 2 + ‖eStar β N t.1 δ' t.2.2‖ ^ 2) / 2
  have hF_nn : ∀ t, 0 ≤ F t := fun t =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hterm_eq : ∀ q₁ ∈ compSet Q a, ∀ q₂ ∈ compSet Q a,
      (c q₁ * starRingEnd ℂ (c q₂)) *
        (((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.lcm q₁ q₂ : ℕ) : ℂ))) *
        (∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter
              (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂),
            β n₁ * starRingEnd ℂ (β n₂)) -
      (c q₁ * starRingEnd ℂ (c q₂)) *
        (((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.totient (qGcd q₁ q₂) * Nat.lcm q₁ q₂ : ℕ) : ℂ))) *
        (∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂)) =
      (c q₁ * starRingEnd ℂ (c q₂)) *
        (((3 : ℂ) / 2) * ((M : ℂ) / ((qGcd q₁ q₂ * (q₁ / qGcd q₁ q₂) * (q₂ / qGcd q₁ q₂) : ℕ) : ℂ))) *
        ∑ δ' ∈ R (qGcd q₁ q₂),
          eStar β N (qGcd q₁ q₂) δ' (q₁ / qGcd q₁ q₂) *
            starRingEnd ℂ (eStar β N (qGcd q₁ q₂) δ' (q₂ / qGcd q₁ q₂)) := by
    intro q₁ hq₁ q₂ hq₂
    have hq₁1 := (compSet_mem_props hQ hq₁).1
    have hq₂1 := (compSet_mem_props hQ hq₂).1
    set δ := qGcd q₁ q₂
    set k₁ := q₁ / δ
    set k₂ := q₂ / δ
    have hδ1 : 1 ≤ δ := Nat.gcd_pos_of_pos_left q₂ hq₁1
    have hq1_eq : q₁ = δ * k₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)).symm
    have hq2_eq : q₂ = δ * k₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)).symm
    have hlcm_eq : Nat.lcm q₁ q₂ = δ * k₁ * k₂ := by
      apply Nat.eq_of_mul_eq_mul_left hδ1
      calc δ * Nat.lcm q₁ q₂ = q₁ * q₂ := Nat.gcd_mul_lcm q₁ q₂
        _ = (δ * k₁) * (δ * k₂) := by rw [← hq1_eq, ← hq2_eq]
        _ = δ * (δ * k₁ * k₂) := by ring
    have hR_card : (R δ).card = Nat.totient δ := by
      unfold Nat.totient; dsimp [R]; congr 1; ext x; simp [Nat.coprime_comm]
    have hR_ne : (R δ).card ≠ 0 := by rw [hR_card]; exact (Nat.totient_pos.mpr hδ1).ne'
    let A : ℕ → ℂ := fun δ' =>
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => n₁ % δ = δ' % δ ∧ Nat.Coprime n₁ k₁), β n₁
    let B : ℕ → ℂ := fun δ' =>
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => n₂ % δ = δ' % δ ∧ Nat.Coprime n₂ k₂), β n₂
    have hSA : ∑ δ' ∈ R δ, A δ' = ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁), β n₁ := by
      rw [hq1_eq]; exact (coprime_partition_sum (dyadic2 N) β hδ1).symm
    have hSB : ∑ δ' ∈ R δ, B δ' = ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂), β n₂ := by
      rw [hq2_eq]; exact (coprime_partition_sum (dyadic2 N) β hδ1).symm
    have hpair :
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂ ∧ n₁ % δ = n₂ % δ),
            β n₁ * starRingEnd ℂ (β n₂) =
        ∑ δ' ∈ R δ, A δ' * starRingEnd ℂ (B δ') := by
      rw [hq1_eq, hq2_eq]; exact coprime_pair_partition_sum (dyadic2 N) β hδ1
    have hprod :
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) =
        (∑ δ' ∈ R δ, A δ') * starRingEnd ℂ (∑ δ' ∈ R δ, B δ') := by
      rw [hSA, hSB, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm
    have hvar := finite_variance_identity (R δ) hR_ne A B
    have heA : ∀ δ' : ℕ, A δ' - (((1 / ((R δ).card : ℝ)) : ℝ) : ℂ) * ∑ y ∈ R δ, A y =
        eStar β N δ δ' k₁ := fun δ' => by
      rw [hR_card, hSA, hq1_eq]; rfl
    have heB : ∀ δ' : ℕ, B δ' - (((1 / ((R δ).card : ℝ)) : ℝ) : ℂ) * ∑ y ∈ R δ, B y =
        eStar β N δ δ' k₂ := fun δ' => by
      rw [hR_card, hSB, hq2_eq]; rfl
    have hsum_e : ∑ δ' ∈ R δ, eStar β N δ δ' k₁ * starRingEnd ℂ (eStar β N δ δ' k₂) =
        (∑ δ' ∈ R δ, A δ' * starRingEnd ℂ (B δ')) -
          (((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) * (∑ δ' ∈ R δ, A δ') *
            starRingEnd ℂ (∑ δ' ∈ R δ, B δ') := by
      rw [← hR_card, hvar]
      exact Finset.sum_congr rfl fun δ' _ => by rw [heA δ', heB δ']
    have hdiv_id :
        ((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.totient δ * Nat.lcm q₁ q₂ : ℕ) : ℂ)) =
        (((3 : ℂ) / 2) * ((M : ℂ) / ((Nat.lcm q₁ q₂ : ℕ) : ℂ))) *
          (((1 / (Nat.totient δ : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpair, hprod, hdiv_id, hsum_e, hlcm_eq]
    ring
  have hnorm_sum : ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ ≤
      (3 / 2) * M * ∑ p ∈ compSet Q a ×ˢ compSet Q a,
        F (qGcd p.1 p.2, p.1 / qGcd p.1 p.2, p.2 / qGcd p.1 p.2) := by
    unfold compDispWMT compDispUVMT
    rw [← Finset.sum_sub_distrib, Finset.sum_product, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
    rw [hterm_eq q₁ hq₁ q₂ hq₂, norm_mul, norm_mul]
    have hpref : ‖c q₁ * starRingEnd ℂ (c q₂)‖ *
        ‖((3 : ℂ) / 2) * ((M : ℂ) / ((qGcd q₁ q₂ * (q₁ / qGcd q₁ q₂) * (q₂ / qGcd q₁ q₂) : ℕ) : ℂ))‖ ≤
        (3 / 2) * M * ((1 : ℝ) / ((qGcd q₁ q₂ * (q₁ / qGcd q₁ q₂) * (q₂ / qGcd q₁ q₂) : ℕ) : ℝ)) := by
      have h2 : ‖((3 : ℂ) / 2) * ((M : ℂ) /
            ((qGcd q₁ q₂ * (q₁ / qGcd q₁ q₂) * (q₂ / qGcd q₁ q₂) : ℕ) : ℂ))‖ =
          (3 / 2) * M * ((1 : ℝ) / ((qGcd q₁ q₂ * (q₁ / qGcd q₁ q₂) * (q₂ / qGcd q₁ q₂) : ℕ) : ℝ)) := by
        rw [norm_mul, norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hM]
        ring
      rw [h2]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (comp_norm_c_mul_conj_le_one hc q₁ q₂) (by positivity)
    have hinner : ‖∑ δ' ∈ R (qGcd q₁ q₂),
          eStar β N (qGcd q₁ q₂) δ' (q₁ / qGcd q₁ q₂) *
            starRingEnd ℂ (eStar β N (qGcd q₁ q₂) δ' (q₂ / qGcd q₁ q₂))‖ ≤
        ∑ δ' ∈ R (qGcd q₁ q₂),
          (‖eStar β N (qGcd q₁ q₂) δ' (q₁ / qGcd q₁ q₂)‖ ^ 2 +
            ‖eStar β N (qGcd q₁ q₂) δ' (q₂ / qGcd q₁ q₂)‖ ^ 2) / 2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ' _ => ?_)
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖eStar β N (qGcd q₁ q₂) δ' (q₁ / qGcd q₁ q₂)‖ -
        ‖eStar β N (qGcd q₁ q₂) δ' (q₂ / qGcd q₁ q₂)‖)]
    exact (mul_le_mul hpref hinner (norm_nonneg _) (by positivity)).trans (le_of_eq (by dsimp [F]; ring))
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (qGcd p.1 p.2, p.1 / qGcd p.1 p.2, p.2 / qGcd p.1 p.2)
  have hinj : Set.InjOn f ((compSet Q a ×ˢ compSet Q a : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p₁ _ p₂ _ hf
    have h1 : qGcd p₁.1 p₁.2 = qGcd p₂.1 p₂.2 := congrArg Prod.fst hf
    have h2 : p₁.1 / qGcd p₁.1 p₁.2 = p₂.1 / qGcd p₂.1 p₂.2 := congrArg (fun x => x.2.1) hf
    have h3 : p₁.2 / qGcd p₁.1 p₁.2 = p₂.2 / qGcd p₂.1 p₂.2 := congrArg (fun x => x.2.2) hf
    ext
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2),
        ← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)]; exact congrArg₂ (· * ·) h1 h2
    · rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2),
        ← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)]; exact congrArg₂ (· * ·) h1 h3
  let T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 ⌊2 * Q⌋₊).biUnion (fun δ => (K δ ×ˢ K δ).image (fun v => (δ, v.1, v.2)))
  have hsub : (compSet Q a ×ˢ compSet Q a).image f ⊆ T := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h1 := compSet_mem_props hQ hp1
    have h2 := compSet_mem_props hQ hp2
    set δ := qGcd p.1 p.2
    have hδ1 : 1 ≤ δ := Nat.gcd_pos_of_pos_left p.2 h1.1
    have hδ_le : δ ≤ ⌊2 * Q⌋₊ := (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)).trans h1.2.2.2.1
    have hk1_eq : δ * (p.1 / δ) = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hk2_eq : δ * (p.2 / δ) = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hk1_mem : p.1 / δ ∈ K δ := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1.1 (Nat.gcd_dvd_left p.1 p.2)) hδ1,
        (Nat.div_le_self p.1 δ).trans h1.2.2.2.1⟩, by rw [hk1_eq]; exact ⟨h1.2.2.1, h1.2.2.2.1⟩⟩
    have hk2_mem : p.2 / δ ∈ K δ := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h2.1 (Nat.gcd_dvd_right p.1 p.2)) hδ1,
        (Nat.div_le_self p.2 δ).trans h2.2.2.2.1⟩, by rw [hk2_eq]; exact ⟨h2.2.2.1, h2.2.2.2.1⟩⟩
    exact Finset.mem_biUnion.mpr ⟨δ, Finset.mem_Icc.mpr ⟨hδ1, hδ_le⟩,
      Finset.mem_image.mpr ⟨(p.1 / δ, p.2 / δ), Finset.mem_product.mpr ⟨hk1_mem, hk2_mem⟩, rfl⟩⟩
  have hQ_half : ∀ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ∀ k ∈ K δ, Q / 2 ≤ ((δ * k : ℕ) : ℝ) := by
    intro δ _ k hk
    have hfl : ⌊Q⌋₊ ≤ δ * k := (Finset.mem_filter.mp hk).2.1
    have hfl1 : 1 ≤ ⌊Q⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hQ)
    have h1 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
    have h2 : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hfl1
    have h3 : (⌊Q⌋₊ : ℝ) ≤ ((δ * k : ℕ) : ℝ) := by exact_mod_cast hfl
    linarith
  have hT_bd : ∑ t ∈ T, F t ≤ (8 / Q) * calEStar β N Q := by
    calc
      ∑ t ∈ T, F t
        ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ∑ t ∈ (K δ ×ˢ K δ).image (fun v => (δ, v.1, v.2)), F t :=
          comp_sum_biUnion_le_nonneg _ _ _ fun _ _ t _ => hF_nn t
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ∑ v ∈ K δ ×ˢ K δ, F (δ, v.1, v.2) :=
          Finset.sum_le_sum fun δ _ => Finset.sum_image_le_of_nonneg fun t _ => hF_nn t
      _ = ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ∑ k₁ ∈ K δ,
            ((1 : ℝ) / ((δ * k₁ : ℕ) : ℝ)) * (∑ k₂ ∈ K δ, (1 : ℝ) / (k₂ : ℝ)) *
            ∑ δ' ∈ R δ, ‖eStar β N δ δ' k₁‖ ^ 2 := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.sum_product]
          have hsym : ∀ k₁ k₂ : ℕ, F (δ, k₁, k₂) =
              ((1 : ℝ) / ((δ * k₁ : ℕ) : ℝ)) * ((1 : ℝ) / (k₂ : ℝ)) *
                (∑ δ' ∈ R δ, ‖eStar β N δ δ' k₁‖ ^ 2) / 2 +
              ((1 : ℝ) / ((δ * k₂ : ℕ) : ℝ)) * ((1 : ℝ) / (k₁ : ℝ)) *
                (∑ δ' ∈ R δ, ‖eStar β N δ δ' k₂‖ ^ 2) / 2 := fun k₁ k₂ => by
            dsimp [F]
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            push_cast; ring
          simp_rw [hsym, Finset.sum_add_distrib]
          have hsw : ∑ k₁ ∈ K δ, ∑ k₂ ∈ K δ,
                ((1 : ℝ) / ((δ * k₂ : ℕ) : ℝ)) * ((1 : ℝ) / (k₁ : ℝ)) *
                  (∑ δ' ∈ R δ, ‖eStar β N δ δ' k₂‖ ^ 2) / 2 =
              ∑ k₁ ∈ K δ, ∑ k₂ ∈ K δ,
                ((1 : ℝ) / ((δ * k₁ : ℕ) : ℝ)) * ((1 : ℝ) / (k₂ : ℝ)) *
                  (∑ δ' ∈ R δ, ‖eStar β N δ δ' k₁‖ ^ 2) / 2 := Finset.sum_comm
          rw [hsw, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          have h2 : ∑ k₂ ∈ K δ, (((1 : ℝ) / ((δ * k₁ : ℕ) : ℝ)) * ((1 : ℝ) / (k₂ : ℝ)) *
                (∑ δ' ∈ R δ, ‖eStar β N δ δ' k₁‖ ^ 2) / 2 +
              ((1 : ℝ) / ((δ * k₁ : ℕ) : ℝ)) * ((1 : ℝ) / (k₂ : ℝ)) *
                (∑ δ' ∈ R δ, ‖eStar β N δ δ' k₁‖ ^ 2) / 2) =
              ∑ k₂ ∈ K δ, ((1 : ℝ) / ((δ * k₁ : ℕ) : ℝ)) *
                (∑ δ' ∈ R δ, ‖eStar β N δ δ' k₁‖ ^ 2) * ((1 : ℝ) / (k₂ : ℝ)) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [h2, ← Finset.mul_sum]; ring
      _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ∑ k₁ ∈ K δ,
            (8 / Q) * ∑ δ' ∈ R δ, ‖eStar β N δ δ' k₁‖ ^ 2 := by
          refine Finset.sum_le_sum fun δ hδ => Finset.sum_le_sum fun k₁ hk₁ => ?_
          have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp hδ).1
          have hinv_le : (1 : ℝ) / ((δ * k₁ : ℕ) : ℝ) ≤ 2 / Q := by
            calc (1 : ℝ) / ((δ * k₁ : ℕ) : ℝ) ≤ 1 / (Q / 2) :=
                  one_div_le_one_div_of_le (by linarith) (hQ_half δ hδ k₁ hk₁)
              _ = 2 / Q := by ring
          have hk2_le : ∑ k₂ ∈ K δ, (1 : ℝ) / (k₂ : ℝ) ≤ 4 := sum_inv_k_filter_le_four hQ hδ1
          have hprod_le : ((1 : ℝ) / ((δ * k₁ : ℕ) : ℝ)) * (∑ k₂ ∈ K δ, (1 : ℝ) / (k₂ : ℝ)) ≤ 8 / Q := by
            calc _ ≤ (2 / Q) * 4 :=
                  mul_le_mul hinv_le hk2_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
              _ = 8 / Q := by ring
          exact mul_le_mul_of_nonneg_right hprod_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (8 / Q) * calEStar β N Q := by
          unfold calEStar
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [Finset.mul_sum]
  calc
    ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖
      ≤ (3 / 2) * M * ∑ p ∈ compSet Q a ×ˢ compSet Q a, F (f p) := hnorm_sum
    _ = (3 / 2) * M * ∑ t ∈ (compSet Q a ×ˢ compSet Q a).image f, F t := by
        rw [Finset.sum_image hinj]
    _ ≤ (3 / 2) * M * ∑ t ∈ T, F t :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hF_nn t)
          (by positivity)
    _ ≤ (3 / 2) * M * ((8 / Q) * calEStar β N Q) :=
        mul_le_mul_of_nonneg_left hT_bd (by positivity)
    _ = 12 * (M / Q) * calEStar β N Q := by ring

/-! ### Truncated Poisson Analysis of `compDispWGood`: `compDispWErr1` and Tail -/

private lemma comp_eC_mul_psiHat_eq_integral
    {r q₁ q₂ n₁ n₂ m₀ : ℕ} {M : ℝ} {a h : ℤ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hcn1 : Nat.Coprime n₁ q₁) (hcn2 : Nat.Coprime n₂ q₂)
    (hmod : n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂)
    (hm₀_g : (m₀ : ℤ) ≡ a * crtGammaSol (qGcd q₁ q₂) (qSmooth1 q₁ q₂) (qSmooth2 q₁ q₂) n₁ n₂
        [ZMOD ((qGamma q₁ q₂ : ℕ) : ℤ)])
    (hm₀_1 : ((m₀ : ℤ) * (n₁ : ℤ)) ≡ a [ZMOD ((qPrime1 q₁ q₂ : ℕ) : ℤ)])
    (hm₀_2 : ((m₀ : ℤ) * (n₂ : ℤ)) ≡ a [ZMOD ((qPrime2 q₁ q₂ : ℕ) : ℤ)]) :
    BettinChandee.eC ((((m₀ : ℤ) * h : ℤ) : ℝ) /
        ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ)) *
      psiHat r ((h : ℝ) * M / ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ)) =
    ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ := by
  set L : ℕ := qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂
  rw [FouvryRadziwill.psiHat_eq_integral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hrec := comp_eC_crt_reciprocity (M := M) (t := t) (h := h) hq₁ hq₂ hn₁ hn₂ hcn1 hcn2 hmod
    hm₀_g hm₀_1 hm₀_2
  have hcomm : (((m₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ) = (((h * (m₀ : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
    push_cast; ring
  have harg : -((h : ℝ) * M / (L : ℝ)) * t = -(t * (h : ℝ) * M / (L : ℝ)) := by ring
  rw [hcomm, harg]
  calc
    BettinChandee.eC (((h * (m₀ : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
        ((psiBump r t : ℂ) * BettinChandee.eC (-(t * (h : ℝ) * M / (L : ℝ))))
      = (psiBump r t : ℂ) *
          (BettinChandee.eC (((h * (m₀ : ℤ) : ℤ) : ℝ) / (L : ℝ)) *
            BettinChandee.eC (-(t * (h : ℝ) * M / (L : ℝ)))) := by ring
    _ = (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ := by rw [hrec]

private noncomputable def compDispWErr1 (r : ℕ) (M N Q D : ℝ) (H : ℕ) (a : ℤ)
    (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ compSet Q a,
    ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
        (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
      (c q₁ * starRingEnd ℂ (c q₂)) *
        ((M : ℂ) / ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℂ)) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂

private lemma continuous_psiBump_compWErr1Phase {r : ℕ} (hr : 1 ≤ r) (M : ℝ) (a h : ℤ)
    (q₁ q₂ n₁ n₂ : ℕ) :
    Continuous (fun t : ℝ => (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂) := by
  have h1 : Continuous (fun t : ℝ => (psiBump r t : ℂ)) :=
    Complex.continuous_ofReal.comp (FouvryRadziwill.psiBump_continuous hr)
  have h2 : Continuous (fun t : ℝ => BettinChandee.eC
      (-(t * (h : ℝ) * M / ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ)))) := by
    unfold BettinChandee.eC
    fun_prop
  unfold compWErr1Phase
  exact h1.mul ((((continuous_const.mul h2).mul continuous_const).mul continuous_const).mul continuous_const)

private lemma comp_sum_mul_intervalIntegral {ι : Type*} (s : Finset ι)
    (g : ι → ℂ) (F : ι → ℝ → ℂ) (u v : ℝ)
    (hcont : ∀ i ∈ s, Continuous (F i)) :
    ∑ i ∈ s, g i * ∫ t in u..v, F i t =
      ∫ t in u..v, ∑ i ∈ s, g i * F i t := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro i hi
    exact (continuous_const.mul (hcont i hi)).intervalIntegrable u v

private lemma compDispWErr1_eq_integral {r : ℕ} (hr : 1 ≤ r) (M N Q D : ℝ) (H : ℕ) (a : ℤ)
    (c β : ℕ → ℂ) :
    compDispWErr1 r M N Q D H a c β =
      (M : ℂ) * ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        (psiBump r t : ℂ) * compWErr1Core M N Q D H a t c β := by
  have h1 : ∀ q₁ q₂ n₁ n₂ : ℕ,
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ := fun q₁ q₂ n₁ n₂ => by
    rw [intervalIntegral.integral_finsetSum]
    intro h _
    exact (continuous_psiBump_compWErr1Phase hr M a h q₁ q₂ n₁ n₂).intervalIntegrable _ _
  have hc1 : ∀ q₁ q₂ n₁ n₂ : ℕ, Continuous (fun t : ℝ =>
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ q₂ n₁ n₂ =>
    continuous_finsetSum _ fun h _ => continuous_psiBump_compWErr1Phase hr M a h q₁ q₂ n₁ n₂
  have h2 : ∀ q₁ q₂ n₁ : ℕ,
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ := fun q₁ q₂ n₁ => by
    simp_rw [h1]
    exact comp_sum_mul_intervalIntegral _ _ _ _ _ fun n₂ _ => hc1 q₁ q₂ n₁ n₂
  have hc2 : ∀ q₁ q₂ n₁ : ℕ, Continuous (fun t : ℝ =>
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
        Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
        (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
        (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ q₂ n₁ =>
    continuous_finsetSum _ fun n₂ _ => continuous_const.mul (hc1 q₁ q₂ n₁ n₂)
  have h3 : ∀ q₁ q₂ : ℕ,
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ := fun q₁ q₂ => by
    simp_rw [h2]
    rw [intervalIntegral.integral_finsetSum]
    intro n₁ _
    exact (hc2 q₁ q₂ n₁).intervalIntegrable _ _
  have hc3 : ∀ q₁ q₂ : ℕ, Continuous (fun t : ℝ =>
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
          (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
          (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ q₂ =>
    continuous_finsetSum _ fun n₁ _ => hc2 q₁ q₂ n₁
  have h4 : ∀ q₁ : ℕ,
      ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        ((c q₁ * starRingEnd ℂ (c q₂)) /
          (((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) : ℂ)) *
        ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
            (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
          ((c q₁ * starRingEnd ℂ (c q₂)) /
            (((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) : ℂ)) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ :=
    fun q₁ => comp_sum_mul_intervalIntegral _ _ _ _ _ fun q₂ _ => hc3 q₁ q₂
  have hc4 : ∀ q₁ : ℕ, Continuous (fun t : ℝ =>
      ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        ((c q₁ * starRingEnd ℂ (c q₂)) /
          (((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) : ℂ)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
            (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
            (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ =>
    continuous_finsetSum _ fun q₂ _ => continuous_const.mul (hc3 q₁ q₂)
  unfold compDispWErr1
  have hfactorM :
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        (c q₁ * starRingEnd ℂ (c q₂)) *
          ((M : ℂ) / ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ =
      (M : ℂ) * ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        ((c q₁ * starRingEnd ℂ (c q₂)) /
          (((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) : ℂ)) *
        ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [h3 q₁ q₂, Complex.ofReal_natCast]
    ring
  rw [hfactorM]
  congr 1
  simp_rw [h4]
  rw [← intervalIntegral.integral_finsetSum (fun q₁ _ => (hc4 q₁).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold compWErr1Core dyadic2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]

private lemma norm_compDispWErr1_le {r : ℕ} (hr : 1 ≤ r) {M N Q D B_err1 : ℝ}
    (hM : 0 ≤ M) (_hB : 0 ≤ B_err1) (H : ℕ) (a : ℤ) {c β : ℕ → ℂ}
    (hErr1 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 5 / 2 → ‖compWErr1Core M N Q D H a t c β‖ ≤ B_err1) :
    ‖compDispWErr1 r M N Q D H a c β‖ ≤ 2 * M * B_err1 := by
  rw [compDispWErr1_eq_integral hr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
  have hint : ‖∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (psiBump r t : ℂ) * compWErr1Core M N Q D H a t c β‖ ≤ B_err1 * |(5 / 2 : ℝ) - 1 / 2| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (FouvryRadziwill.psiBump_nonneg r t)]
    calc
      psiBump r t * ‖compWErr1Core M N Q D H a t c β‖
        ≤ 1 * B_err1 := mul_le_mul (FouvryRadziwill.psiBump_le_one r t) (hErr1 t ht.1.le ht.2)
          (norm_nonneg _) zero_le_one
      _ = B_err1 := one_mul B_err1
  have habs : |(5 / 2 : ℝ) - 1 / 2| = 2 := by norm_num
  rw [habs] at hint
  calc
    M * ‖∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ), (psiBump r t : ℂ) * compWErr1Core M N Q D H a t c β‖
      ≤ M * (B_err1 * 2) := mul_le_mul_of_nonneg_left hint hM
    _ = 2 * M * B_err1 := by ring

private lemma lcm_le_four_Q_sq {Q : ℝ} {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hq₁_le : (q₁ : ℝ) ≤ 2 * Q) (hq₂_le : (q₂ : ℝ) ≤ 2 * Q) :
    ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) ≤ 4 * Q ^ 2 := by
  have hlcm_eq := lcm_q1_q2_eq hq₁ hq₂
  have hlcm_le : Nat.lcm q₁ q₂ ≤ q₁ * q₂ := by
    have hg : 1 ≤ Nat.gcd q₁ q₂ := Nat.gcd_pos_of_pos_left q₂ hq₁
    calc Nat.lcm q₁ q₂ = 1 * Nat.lcm q₁ q₂ := (one_mul _).symm
      _ ≤ Nat.gcd q₁ q₂ * Nat.lcm q₁ q₂ := Nat.mul_le_mul_right _ hg
      _ = q₁ * q₂ := Nat.gcd_mul_lcm q₁ q₂
  have h1 : ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℝ) ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
    rw [← hlcm_eq]; exact_mod_cast hlcm_le
  have h2 : ((q₁ * q₂ : ℕ) : ℝ) ≤ 4 * Q ^ 2 := by
    rw [Nat.cast_mul]; nlinarith [Nat.cast_nonneg (α := ℝ) q₁, Nat.cast_nonneg (α := ℝ) q₂]
  exact h1.trans h2

private lemma norm_compDispWGood_err2_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Q D : ℝ) (H : ℕ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → 1 ≤ M → 1 ≤ Q → 1 ≤ H → (∀ q : ℕ, ‖c q‖ ≤ 1) →
      ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
          compDispWErr1 r M N Q D H a c β‖ ≤
        C * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨Ctr, hCtr, htrunc⟩ := FouvryRadziwill.poisson_ap_truncated r hr
  refine ⟨4 * Ctr, by positivity, fun M N Q D H a c β hN hM hQ hH hc => ?_⟩
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) := by positivity
  have hdiff : compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
      compDispWErr1 r M N Q D H a c β =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) *
                ((M : ℂ) / ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℂ)) -
              ((M : ℂ) / ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℂ)) *
                ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                  ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                    (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂) := by
    unfold compDispWGood compDispWMTGood compDispWErr1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hq1 := (compSet_mem_props hQ hq₁).1
    have hq2 := (compSet_mem_props hQ (Finset.mem_filter.mp hq₂).1).1
    rw [lcm_q1_q2_eq hq1 hq2, mul_assoc (c q₁ * starRingEnd ℂ (c q₂)),
      mul_assoc (c q₁ * starRingEnd ℂ (c q₂)), ← mul_sub, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₂ _ => by ring
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
        (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D), _‖
      ≤ ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
          Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hp1 := compSet_mem_props hQ hq₁
        have hp2 := compSet_mem_props hQ (Finset.mem_filter.mp hq₂).1
        set L := qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂
        have hL_pos : 1 ≤ L := by
          obtain ⟨_, _, _, hk1, hk2, hγ⟩ := q_decomp_pos hp1.1 hp2.1
          exact Nat.mul_pos (Nat.mul_pos hγ hk1) hk2
        have hL_le : (L : ℝ) ≤ 4 * Q ^ 2 :=
          lcm_le_four_Q_sq hp1.1 hp2.1 hp1.2.2.2.2.2 hp2.2.2.2.2.2
        have hterm : ∀ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∀ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * ((M : ℂ) / (L : ℂ)) -
                ((M : ℂ) / (L : ℂ)) *
                  ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                    ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                      (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂‖ ≤
              Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) := by
          intro n₁ hn₁ n₂ hn₂
          obtain ⟨hn1D, hcn1⟩ := Finset.mem_filter.mp hn₁
          obtain ⟨hn2D, hcn2, hmod, _, _⟩ := Finset.mem_filter.mp hn₂
          have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith) hn1D
          have hn2_pos : 1 ≤ n₂ := FouvryRadziwill.dyadic2_pos (by linarith) hn2D
          obtain ⟨m₀, hm₀_lt, hm₀_iff, hm₀_g, hm₀_1, hm₀_2⟩ :=
            comp_exists_crt_sol (a := a) hp1.1 hp2.1 hn1_pos hn2_pos hcn1 hcn2 hmod
          have hfilt : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) =
              (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                ((m : ℤ) ≡ (m₀ : ℤ) [ZMOD (L : ℤ)])) := by
            ext m; simp only [Finset.mem_filter]
            refine and_congr_right fun _ => ?_
            rw [hm₀_iff m, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, Int.ofNat_inj,
              Nat.mod_eq_of_lt hm₀_lt]
          have hh_eq : ∀ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂ =
              BettinChandee.eC ((((m₀ : ℤ) * h : ℤ) : ℝ) / (L : ℝ)) *
                psiHat r ((h : ℝ) * M / (L : ℝ)) := fun h _ =>
            (comp_eC_mul_psiHat_eq_integral hp1.1 hp2.1 hn1_pos hn2_pos hcn1 hcn2 hmod
              hm₀_g hm₀_1 hm₀_2).symm
          rw [hfilt, Finset.sum_congr rfl hh_eq]
          have htr := htrunc L (m₀ : ℤ) M H hL_pos hM hH
          have hpow : ((L : ℝ) / (M * (H : ℝ))) ^ (r - 1) ≤ (4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1) :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hL_le (by positivity)) _
          exact htr.trans (mul_le_mul_of_nonneg_left hpow hCtr.le)
        have hinner : ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * ((M : ℂ) / (L : ℂ)) -
                ((M : ℂ) / (L : ℂ)) *
                  ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                    ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                      (psiBump r t : ℂ) * compWErr1Phase M a h t q₁ q₂ n₁ n₂)‖ ≤
            Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          calc
            _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                  ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
                    Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
                    (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                    (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
                    ‖β n₁‖ * ‖β n₂‖ * (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
                rw [norm_mul, norm_mul, Complex.norm_conj]
                exact mul_le_mul_of_nonneg_left (hterm n₁ hn₁ n₂ hn₂) (by positivity)
            _ ≤ ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
                  ‖β n₁‖ * ‖β n₂‖ * (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) :=
                (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            _ = Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
                rw [sq (∑ n ∈ dyadic2 N, ‖β n‖), Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
        rw [norm_mul]
        exact (mul_le_mul (comp_norm_c_mul_conj_le_one hc q₁ q₂) hinner (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    _ ≤ ∑ _q₁ ∈ compSet Q a, ∑ _q₂ ∈ compSet Q a,
          Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = ((compSet Q a).card : ℝ) * (((compSet Q a).card : ℝ) *
          (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((2 * Q) *
          (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) :=
        mul_le_mul (compSet_card_le (by linarith) a)
          (mul_le_mul_of_nonneg_right (compSet_card_le (by linarith) a) (by positivity))
          (by positivity) (by positivity)
    _ = (4 * Ctr) * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) *
          (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring

private lemma comp_poisson_ap_noErr1_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (r0 : ℤ) (M : ℝ),
      1 ≤ q → 1 ≤ M →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ))‖ ≤ C * (((q : ℝ) / M) ^ (r - 1)) := by
  obtain ⟨Ctr, hCtr, htrunc⟩ := FouvryRadziwill.poisson_ap_truncated r hr
  refine ⟨Ctr + 3 * (2 * (r : ℝ) / Real.pi) ^ r, by positivity, fun q r0 M hq hM => ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hMpos : (0 : ℝ) < M := by linarith
  have htr := htrunc q r0 M 1 hq hM le_rfl
  simp only [Nat.cast_one, mul_one] at htr
  have hfilt : (Finset.Icc (-1 : ℤ) 1).filter (fun h : ℤ => h ≠ 0) = ({-1, 1} : Finset ℤ) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hmid_term : ∀ h : ℤ, h = -1 ∨ h = 1 →
      ‖((M : ℂ) / (q : ℂ)) * (BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
        psiHat r ((h : ℝ) * M / (q : ℝ)))‖ ≤
        (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * (((q : ℝ) / M) ^ (r - 1)) := by
    intro h hh
    have habsh : |(h : ℝ)| = 1 := by rcases hh with rfl | rfl <;> norm_num
    have hξ0 : (h : ℝ) * M / (q : ℝ) ≠ 0 := by
      have hh0 : (h : ℝ) ≠ 0 := by rcases hh with rfl | rfl <;> norm_num
      exact div_ne_zero (mul_ne_zero hh0 hMpos.ne') hqpos.ne'
    have hdec := FouvryRadziwill.norm_psiHat_decay (by omega : 1 ≤ r) hξ0
    have habs_ξ : |(h : ℝ) * M / (q : ℝ)| = M / (q : ℝ) := by
      rw [abs_div, abs_mul, habsh, one_mul, abs_of_pos hMpos, abs_of_pos hqpos]
    rw [habs_ξ] at hdec
    rw [norm_mul, norm_mul, BettinChandee.norm_eC, one_mul, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hMpos]
    have hrat : (2 * (r : ℝ)) / (Real.pi * (M / (q : ℝ))) =
        (2 * (r : ℝ) / Real.pi) * ((q : ℝ) / M) := by
      field_simp [Real.pi_ne_zero, hMpos.ne', hqpos.ne']
    rw [hrat, mul_pow] at hdec
    have hqm_pow : M / (q : ℝ) * ((q : ℝ) / M) ^ r = ((q : ℝ) / M) ^ (r - 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1, pow_succ]
      field_simp [hqpos.ne', hMpos.ne']
    calc
      M / (q : ℝ) * ‖psiHat r ((h : ℝ) * M / (q : ℝ))‖
        ≤ M / (q : ℝ) * ((3 / 2) * ((2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ r)) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * (M / (q : ℝ) * ((q : ℝ) / M) ^ r) := by ring
      _ = (3 / 2) * (2 * (r : ℝ) / Real.pi) ^ r * ((q : ℝ) / M) ^ (r - 1) := by rw [hqm_pow]
  have hmid : ‖((M : ℂ) / (q : ℂ)) *
      ∑ h ∈ (Finset.Icc (-1 : ℤ) 1).filter (fun h : ℤ => h ≠ 0),
        BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
          psiHat r ((h : ℝ) * M / (q : ℝ))‖ ≤
      3 * (2 * (r : ℝ) / Real.pi) ^ r * (((q : ℝ) / M) ^ (r - 1)) := by
    rw [hfilt, Finset.mul_sum, Finset.sum_pair (by omega : (-1 : ℤ) ≠ 1)]
    have h1 := hmid_term (-1) (Or.inl rfl)
    have h2 := hmid_term 1 (Or.inr rfl)
    exact (norm_add_le _ _).trans (by linarith)
  have hdecomp : (∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
        (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
        (psiBump r ((m : ℝ) / M) : ℂ)) - ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) =
      ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
          (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ)) -
        ((M : ℂ) / (q : ℂ)) *
          ∑ h ∈ (Finset.Icc (-1 : ℤ) 1).filter (fun h : ℤ => h ≠ 0),
            BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
              psiHat r ((h : ℝ) * M / (q : ℝ))) +
      ((M : ℂ) / (q : ℂ)) *
        ∑ h ∈ (Finset.Icc (-1 : ℤ) 1).filter (fun h : ℤ => h ≠ 0),
          BettinChandee.eC (((r0 * h : ℤ) : ℝ) / (q : ℝ)) *
            psiHat r ((h : ℝ) * M / (q : ℝ)) := by ring
  rw [hdecomp]
  exact (norm_add_le _ _).trans (by nlinarith)

private lemma norm_compDispWGood_noErr1_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → 1 ≤ M → 1 ≤ Q → (∀ q : ℕ, ‖c q‖ ≤ 1) →
      ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β‖ ≤
        C * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨C0, hC0, hpois⟩ := comp_poisson_ap_noErr1_bound r hr
  refine ⟨4 * C0, by positivity, fun M N Q D a c β hN hM hQ hc => ?_⟩
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) := by positivity
  have hdiff : compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β =
      ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
        (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) *
                ((M : ℂ) / ((qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂ : ℕ) : ℂ))) := by
    unfold compDispWGood compDispWMTGood
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hq1 := (compSet_mem_props hQ hq₁).1
    have hq2 := (compSet_mem_props hQ (Finset.mem_filter.mp hq₂).1).1
    rw [lcm_q1_q2_eq hq1 hq2, mul_assoc (c q₁ * starRingEnd ℂ (c q₂)), ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₂ _ => by ring
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
        (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D), _‖
      ≤ ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ (compSet Q a).filter (fun q₂ : ℕ =>
          (qGcd q₁ q₂ : ℝ) ≤ D ∧ (qSmooth1 q₁ q₂ : ℝ) ≤ D ∧ (qSmooth2 q₁ q₂ : ℝ) ≤ D),
          C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hp1 := compSet_mem_props hQ hq₁
        have hp2 := compSet_mem_props hQ (Finset.mem_filter.mp hq₂).1
        set L := qGamma q₁ q₂ * qPrime1 q₁ q₂ * qPrime2 q₁ q₂
        have hL_pos : 1 ≤ L := by
          obtain ⟨_, _, _, hk1, hk2, hγ⟩ := q_decomp_pos hp1.1 hp2.1
          exact Nat.mul_pos (Nat.mul_pos hγ hk1) hk2
        have hL_le : (L : ℝ) ≤ 4 * Q ^ 2 :=
          lcm_le_four_Q_sq hp1.1 hp2.1 hp1.2.2.2.2.2 hp2.2.2.2.2.2
        have hterm : ∀ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∀ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * ((M : ℂ) / (L : ℂ))‖ ≤
              C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) := by
          intro n₁ hn₁ n₂ hn₂
          obtain ⟨hn1D, hcn1⟩ := Finset.mem_filter.mp hn₁
          obtain ⟨hn2D, hcn2, hmod, _, _⟩ := Finset.mem_filter.mp hn₂
          have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith) hn1D
          have hn2_pos : 1 ≤ n₂ := FouvryRadziwill.dyadic2_pos (by linarith) hn2D
          obtain ⟨m₀, hm₀_lt, hm₀_iff, _, _, _⟩ :=
            comp_exists_crt_sol (a := a) hp1.1 hp2.1 hn1_pos hn2_pos hcn1 hcn2 hmod
          have hfilt : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) =
              (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                ((m : ℤ) ≡ (m₀ : ℤ) [ZMOD (L : ℤ)])) := by
            ext m; simp only [Finset.mem_filter]
            refine and_congr_right fun _ => ?_
            rw [hm₀_iff m, Int.ModEq, ← Int.natCast_emod, ← Int.natCast_emod, Int.ofNat_inj,
              Nat.mod_eq_of_lt hm₀_lt]
          rw [hfilt]
          have hbd := hpois L (m₀ : ℤ) M hL_pos hM
          have hpow : ((L : ℝ) / M) ^ (r - 1) ≤ (4 * Q ^ 2 / M) ^ (r - 1) :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hL_le (by linarith)) _
          exact hbd.trans (mul_le_mul_of_nonneg_left hpow hC0.le)
        have hinner : ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
              (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
              (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * ((M : ℂ) / (L : ℂ)))‖ ≤
            C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          calc
            _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
                  ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
                    Nat.Coprime n₂ q₂ ∧ n₁ % qGcd q₁ q₂ = n₂ % qGcd q₁ q₂ ∧
                    (Nat.gcd n₁ n₂ : ℝ) ≤ D ∧
                    (BettinChandee.gcdInfty (Nat.gcd n₁ n₂) (n₁ / Nat.gcd n₁ n₂) : ℝ) ≤ D),
                    ‖β n₁‖ * ‖β n₂‖ * (C0 * ((4 * Q ^ 2 / M) ^ (r - 1))) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
                rw [norm_mul, norm_mul, Complex.norm_conj]
                exact mul_le_mul_of_nonneg_left (hterm n₁ hn₁ n₂ hn₂) (by positivity)
            _ ≤ ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
                  ‖β n₁‖ * ‖β n₂‖ * (C0 * ((4 * Q ^ 2 / M) ^ (r - 1))) :=
                (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            _ = C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
                rw [sq (∑ n ∈ dyadic2 N, ‖β n‖), Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
        rw [norm_mul]
        exact (mul_le_mul (comp_norm_c_mul_conj_le_one hc q₁ q₂) hinner (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    _ ≤ ∑ _q₁ ∈ compSet Q a, ∑ _q₂ ∈ compSet Q a,
          C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = ((compSet Q a).card : ℝ) * (((compSet Q a).card : ℝ) *
          (C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((2 * Q) * (C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) :=
        mul_le_mul (compSet_card_le (by linarith) a)
          (mul_le_mul_of_nonneg_right (compSet_card_le (by linarith) a) (by positivity))
          (by positivity) (by positivity)
    _ = (4 * C0) * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring

/-! ### Common Dispersion Bound & Exported Composite Dispersion Theorems -/

private lemma comp_dispersion_common_bound (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      (a.natAbs : ℝ) ≤ x / 12 →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ +
          ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ +
          2 * ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖ +
          ‖compDispWBad r M N Q D a c β‖ + ‖compDispWMTBad M N Q D a c β‖ ≤
        C * ((M / Q) * calEStar β N Q +
             Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
             M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) := by
  obtain ⟨C1, hC1, hβ1⟩ := comp_sum_beta_norm_le k
  obtain ⟨Cu, κu, hCu, hU⟩ := norm_compDispU_sub_UVMT_le r hr
  obtain ⟨Cv, κv, hCv, hV⟩ := norm_compDispV_sub_UVMT_le r hr
  obtain ⟨Cwb, κwb, hCwb, hWB⟩ := norm_compDispWBad_le k r hk (by omega)
  obtain ⟨Cmb, κmb, hCmb, hMB⟩ := norm_compDispWMTBad_le k hk
  let κ : ℕ := max (max (κu + 2 * 2 ^ k) (κv + 2 * 2 ^ k)) (max κwb κmb)
  let K1 : ℝ := 12
  let K2 : ℝ := Cu * (2 : ℝ) ^ κu * C1 ^ 2 + 2 * Cv * (2 : ℝ) ^ κv * C1 ^ 2
  let K3 : ℝ := Cwb + Cmb
  let C : ℝ := max K1 (max K2 K3)
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < K1) (le_max_left _ _)
  refine ⟨C, κ, hCpos,
    fun M N x Q D a c β hN hNM hx_lo hx_hi hQ hQMx hD1 hDN10 hDQ3 ha_le hc hβ => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hQM : Q ≤ M := comp_Q_le_M hN hNM hx_lo hQ hQMx
  set L : ℝ := Real.log (2 * x)
  have hL1 : 1 ≤ L := comp_one_le_log_two_x hN hNM hx_lo
  have hL_nn : 0 ≤ L := by linarith
  have hlog4Q : Real.log (4 * Q) ≤ 2 * L := comp_log_four_Q_le hN hNM hx_lo hQ hQM
  have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
  have hS1_sq : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k) := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hβ1 M N x β hN hNM hx_lo hβ) 2
    have h2 : (C1 * N * L ^ (2 ^ k)) ^ 2 = C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
    linarith only [h1, h2]
  have hE_nn : 0 ≤ calEStar β N Q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_mt : ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ ≤ 12 * (M / Q) * calEStar β N Q :=
    norm_compDispWMT_sub_UVMT_le hM0 hQ a hc
  have hb_u : ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ ≤
      Cu * (2 : ℝ) ^ κu * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) := by
    have h1 := hU M N Q a c β hM1 hQ hc
    have hlp : (Real.log (4 * Q)) ^ κu ≤ (2 : ℝ) ^ κu * L ^ κu := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlog4Q_nn hlog4Q κu
    have hpow : L ^ (κu + 2 * 2 ^ k) ≤ L ^ κ :=
      pow_le_pow_right₀ hL1 ((le_max_left _ _).trans (le_max_left _ _))
    calc
      ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖
        ≤ Cu * ((2 : ℝ) ^ κu * L ^ κu) * (C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlp hCu.le) hS1_sq (sq_nonneg _)
            (by positivity))
      _ = Cu * (2 : ℝ) ^ κu * C1 ^ 2 * (N ^ 2 * L ^ (κu + 2 * 2 ^ k)) := by rw [pow_add]; ring
      _ ≤ Cu * (2 : ℝ) ^ κu * C1 ^ 2 * (N ^ 2 * L ^ κ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (by positivity)
      _ ≤ (Cu * (2 : ℝ) ^ κu * C1 ^ 2 * (N ^ 2 * L ^ κ)) * Q :=
          le_mul_of_one_le_right (by positivity) hQ
      _ = Cu * (2 : ℝ) ^ κu * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) := by ring
  have hb_v : ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖ ≤
      Cv * (2 : ℝ) ^ κv * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) := by
    have h1 := hV M N Q a c β hM1 hQ hc
    have hlp : (Real.log (4 * Q)) ^ κv ≤ (2 : ℝ) ^ κv * L ^ κv := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlog4Q_nn hlog4Q κv
    have hpow : L ^ (κv + 2 * 2 ^ k) ≤ L ^ κ :=
      pow_le_pow_right₀ hL1 ((le_max_right _ _).trans (le_max_left _ _))
    calc
      ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖
        ≤ Cv * Q * ((2 : ℝ) ^ κv * L ^ κv) * (C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlp (by positivity)) hS1_sq (sq_nonneg _)
            (by positivity))
      _ = Cv * (2 : ℝ) ^ κv * C1 ^ 2 * (Q * N ^ 2 * L ^ (κv + 2 * 2 ^ k)) := by rw [pow_add]; ring
      _ ≤ Cv * (2 : ℝ) ^ κv * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
  have hb_wb : ‖compDispWBad r M N Q D a c β‖ ≤ Cwb * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
    have h1 := hWB M N x Q D a c β hN hNM hx_lo hx_hi hQ hQMx hD1 hDN10 hDQ3 ha_le hc hβ
    have hpow : L ^ κwb ≤ L ^ κ :=
      pow_le_pow_right₀ hL1 ((le_max_left _ _).trans (le_max_right _ _))
    calc
      _ ≤ Cwb * M * N ^ 2 * L ^ κ / Real.sqrt D :=
          h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
            (Real.sqrt_nonneg _))
      _ = Cwb * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
  have hb_mb : ‖compDispWMTBad M N Q D a c β‖ ≤ Cmb * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
    have h1 := hMB M N x Q D a c β hN hNM hx_lo hQ hQM hD1 hDN10 hDQ3 hc hβ
    have hpow : L ^ κmb ≤ L ^ κ :=
      pow_le_pow_right₀ hL1 ((le_max_right _ _).trans (le_max_right _ _))
    calc
      _ ≤ Cmb * M * N ^ 2 * L ^ κ / Real.sqrt D :=
          h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
            (Real.sqrt_nonneg _))
      _ = Cmb * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
  have h1 : K1 * ((M / Q) * calEStar β N Q) ≤ C * ((M / Q) * calEStar β N Q) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : K2 * (Q * N ^ 2 * L ^ κ) ≤ C * (Q * N ^ 2 * L ^ κ) :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have h3 : K3 * (M * N ^ 2 * L ^ κ / Real.sqrt D) ≤ C * (M * N ^ 2 * L ^ κ / Real.sqrt D) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have hsum_id :
      12 * (M / Q) * calEStar β N Q +
      Cu * (2 : ℝ) ^ κu * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) +
      2 * (Cv * (2 : ℝ) ^ κv * C1 ^ 2 * (Q * N ^ 2 * L ^ κ)) +
      Cwb * (M * N ^ 2 * L ^ κ / Real.sqrt D) +
      Cmb * (M * N ^ 2 * L ^ κ / Real.sqrt D) =
      K1 * ((M / Q) * calEStar β N Q) + K2 * (Q * N ^ 2 * L ^ κ) +
      K3 * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by dsimp [K1, K2, K3]; ring
  linarith [hb_mt, hb_u, hb_v, hb_wb, hb_mb, h1, h2, h3, hsum_id]

theorem deltaComp_sq_le_dispersion (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D B_err1 : ℝ) (H : ℕ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      1 ≤ H → 0 ≤ B_err1 →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (∀ (c : ℕ → ℂ) (t : ℝ), (∀ q : ℕ, ‖c q‖ ≤ 1) → 1 / 2 ≤ t → t ≤ 5 / 2 →
        ‖compWErr1Core M N Q D H a t c β‖ ≤ B_err1) →
      (deltaComp α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * ((M / Q) * calEStar β N Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) +
         2 * M * B_err1) := by
  obtain ⟨Ccom, κcom, hCcom, hcom⟩ := comp_dispersion_common_bound k r hk hr
  obtain ⟨Cerr2, hCerr2, herr2⟩ := norm_compDispWGood_err2_le r hr
  obtain ⟨C1, hC1, hβ1⟩ := comp_sum_beta_norm_le k
  let κ : ℕ := max κcom (2 * 2 ^ k)
  let C : ℝ := max Ccom (Cerr2 * C1 ^ 2)
  have hCpos : 0 < C := lt_of_lt_of_le hCcom (le_max_left _ _)
  refine ⟨C, κ, hCpos,
    fun M N x Q D B_err1 H a α β hN hNM hx_lo hx_hi hQ hQMx hD1 hDN10 hDQ3 hH hB ha1 ha_le hα hβ hErr1 => ?_⟩
  have _ := ha1
  have _ := hα
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨c, hc, hcs⟩ := deltaComp_sq_le_re_disp (by omega : 1 ≤ r) hM1 a α β
  have hβ_tau : ∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k := fun n hn => hβ n hn
  have hre_le :
      (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β).re ≤
      ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ +
        2 * ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispWBad r M N Q D a c β‖ + ‖compDispWMTBad M N Q D a c β‖ +
        ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
          compDispWErr1 r M N Q D H a c β‖ +
        ‖compDispWErr1 r M N Q D H a c β‖ := by
    have halg : compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β =
        (compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
        (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
        (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
        compDispWBad r M N Q D a c β + (-(compDispWMTBad M N Q D a c β)) +
        (compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
          compDispWErr1 r M N Q D H a c β) +
        compDispWErr1 r M N Q D H a c β := by
      rw [compDispW_eq_good_add_bad r hQ, compDispWMT_eq_good_add_bad M N Q D]
      ring
    calc
      (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β).re
        ≤ ‖compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β‖ :=
          Complex.re_le_norm _
      _ = ‖(compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
            (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
            (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
            compDispWBad r M N Q D a c β + (-(compDispWMTBad M N Q D a c β)) +
            (compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
              compDispWErr1 r M N Q D H a c β) +
            compDispWErr1 r M N Q D H a c β‖ := by rw [halg]
      _ ≤ ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ +
            ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ +
            ‖-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))‖ +
            ‖compDispWBad r M N Q D a c β‖ + ‖-(compDispWMTBad M N Q D a c β)‖ +
            ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
              compDispWErr1 r M N Q D H a c β‖ +
            ‖compDispWErr1 r M N Q D H a c β‖ := by
          have t1 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
              (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
              compDispWBad r M N Q D a c β + (-(compDispWMTBad M N Q D a c β)) +
              (compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
                compDispWErr1 r M N Q D H a c β))
            (compDispWErr1 r M N Q D H a c β)
          have t2 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
              (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
              compDispWBad r M N Q D a c β + (-(compDispWMTBad M N Q D a c β)))
            (compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
              compDispWErr1 r M N Q D H a c β)
          have t3 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
              (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
              compDispWBad r M N Q D a c β)
            (-(compDispWMTBad M N Q D a c β))
          have t4 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
              (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))))
            (compDispWBad r M N Q D a c β)
          have t5 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β))
            (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β)))
          have t6 := norm_add_le
            (compDispWMT M N Q a c β - compDispUVMT M N Q a c β)
            (compDispU r M N Q a c β - compDispUVMT M N Q a c β)
          linarith
      _ = _ := by simp only [norm_neg, norm_mul, Complex.norm_ofNat]
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx_lo
  have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
  have hE_nn : 0 ≤ calEStar β N Q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow_com : (Real.log (2 * x)) ^ κcom ≤ (Real.log (2 * x)) ^ κ :=
    pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hcb : ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ +
        2 * ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispWBad r M N Q D a c β‖ + ‖compDispWMTBad M N Q D a c β‖ ≤
      Ccom * ((M / Q) * calEStar β N Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) := by
    have h0 := hcom M N x Q D a c β hN hNM hx_lo hx_hi hQ hQMx hD1 hDN10 hDQ3 ha_le hc hβ_tau
    refine h0.trans (mul_le_mul_of_nonneg_left ?_ hCcom.le)
    have h2 : Q * N ^ 2 * (Real.log (2 * x)) ^ κcom ≤ Q * N ^ 2 * (Real.log (2 * x)) ^ κ :=
      mul_le_mul_of_nonneg_left hpow_com (by positivity)
    have h3 : M * N ^ 2 * (Real.log (2 * x)) ^ κcom / Real.sqrt D ≤
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_com (by positivity))
        (Real.sqrt_nonneg _)
    linarith
  have hS1_sq_K : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hβ1 M N x β hN hNM hx_lo hβ_tau) 2
    have h2 : (C1 * N * (Real.log (2 * x)) ^ (2 ^ k)) ^ 2 =
        C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
    have h3 : (Real.log (2 * x)) ^ (2 * 2 ^ k) ≤ (Real.log (2 * x)) ^ κ :=
      pow_le_pow_right₀ hL1 (le_max_right _ _)
    exact h1.trans ((le_of_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have he2 : ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β -
      compDispWErr1 r M N Q D H a c β‖ ≤
      (Cerr2 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
        ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by
    calc _ ≤ Cerr2 * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) *
            (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := herr2 M N Q D H a c β hN hM1 hQ hH hc
      _ ≤ Cerr2 * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) *
            (C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ) :=
          mul_le_mul_of_nonneg_left hS1_sq_K (by positivity)
      _ = (Cerr2 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
            ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by ring
  have he1 : ‖compDispWErr1 r M N Q D H a c β‖ ≤ 2 * M * B_err1 :=
    norm_compDispWErr1_le (by omega : 1 ≤ r) hM0 hB H a (fun t ht1 ht2 => hErr1 c t hc ht1 ht2)
  have hT13_nn : 0 ≤ (M / Q) * calEStar β N Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by positivity
  have hT4_nn : 0 ≤ N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
      ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) := by positivity
  have hC1_le := mul_le_mul_of_nonneg_right (le_max_left Ccom (Cerr2 * C1 ^ 2)) hT13_nn
  have hC2_le := mul_le_mul_of_nonneg_right (le_max_right Ccom (Cerr2 * C1 ^ 2)) hT4_nn
  have hbound : (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β +
      compDispU r M N Q a c β).re ≤
      C * ((M / Q) * calEStar β N Q +
           Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
           M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
           N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
             ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) +
      2 * M * B_err1 := by
    have hmul_add :
        C * ((M / Q) * calEStar β N Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) +
        C * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
          ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) =
        C * ((M / Q) * calEStar β N Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
            ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by ring
    linarith [hre_le, hcb, he2, he1, hC1_le, hC2_le, hmul_add]
  exact hcs.trans (mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem deltaComp_sq_le_dispersion_noErr1 (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q * x ^ ((1 : ℝ) / 10) ≤ M →
      1 ≤ D → D ^ (10 : ℕ) < N → D ^ (3 : ℕ) < Q →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (deltaComp α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * ((M / Q) * calEStar β N Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / M) ^ (r - 1)))) := by
  obtain ⟨Ccom, κcom, hCcom, hcom⟩ := comp_dispersion_common_bound k r hk hr
  obtain ⟨Cerr0, hCerr0, herr0⟩ := norm_compDispWGood_noErr1_le r hr
  obtain ⟨C1, hC1, hβ1⟩ := comp_sum_beta_norm_le k
  let κ : ℕ := max κcom (2 * 2 ^ k)
  let C : ℝ := max Ccom (Cerr0 * C1 ^ 2)
  have hCpos : 0 < C := lt_of_lt_of_le hCcom (le_max_left _ _)
  refine ⟨C, κ, hCpos,
    fun M N x Q D a α β hN hNM hx_lo hx_hi hQ hQMx hD1 hDN10 hDQ3 ha1 ha_le hα hβ => ?_⟩
  have _ := ha1
  have _ := hα
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by linarith
  obtain ⟨c, hc, hcs⟩ := deltaComp_sq_le_re_disp (by omega : 1 ≤ r) hM1 a α β
  have hβ_tau : ∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k := fun n hn => hβ n hn
  have hre_le :
      (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β).re ≤
      ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ +
        2 * ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispWBad r M N Q D a c β‖ + ‖compDispWMTBad M N Q D a c β‖ +
        ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β‖ := by
    have halg : compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β =
        (compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
        (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
        (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
        compDispWBad r M N Q D a c β + (-(compDispWMTBad M N Q D a c β)) +
        (compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β) := by
      rw [compDispW_eq_good_add_bad r hQ, compDispWMT_eq_good_add_bad M N Q D]
      ring
    calc
      (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β).re
        ≤ ‖compDispW r M N Q a c β - 2 * compDispV r M N Q a c β + compDispU r M N Q a c β‖ :=
          Complex.re_le_norm _
      _ = ‖(compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
            (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
            (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
            compDispWBad r M N Q D a c β + (-(compDispWMTBad M N Q D a c β)) +
            (compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β)‖ := by rw [halg]
      _ ≤ ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ +
            ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ +
            ‖-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))‖ +
            ‖compDispWBad r M N Q D a c β‖ + ‖-(compDispWMTBad M N Q D a c β)‖ +
            ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β‖ := by
          have t2 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
              (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
              compDispWBad r M N Q D a c β + (-(compDispWMTBad M N Q D a c β)))
            (compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β)
          have t3 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
              (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))) +
              compDispWBad r M N Q D a c β)
            (-(compDispWMTBad M N Q D a c β))
          have t4 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β) +
              (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β))))
            (compDispWBad r M N Q D a c β)
          have t5 := norm_add_le
            ((compDispWMT M N Q a c β - compDispUVMT M N Q a c β) +
              (compDispU r M N Q a c β - compDispUVMT M N Q a c β))
            (-(2 * (compDispV r M N Q a c β - compDispUVMT M N Q a c β)))
          have t6 := norm_add_le
            (compDispWMT M N Q a c β - compDispUVMT M N Q a c β)
            (compDispU r M N Q a c β - compDispUVMT M N Q a c β)
          linarith
      _ = _ := by simp only [norm_neg, norm_mul, Complex.norm_ofNat]
  have hL1 : 1 ≤ Real.log (2 * x) := comp_one_le_log_two_x hN hNM hx_lo
  have hL_nn : 0 ≤ Real.log (2 * x) := by linarith
  have hE_nn : 0 ≤ calEStar β N Q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow_com : (Real.log (2 * x)) ^ κcom ≤ (Real.log (2 * x)) ^ κ :=
    pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hcb : ‖compDispWMT M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispU r M N Q a c β - compDispUVMT M N Q a c β‖ +
        2 * ‖compDispV r M N Q a c β - compDispUVMT M N Q a c β‖ +
        ‖compDispWBad r M N Q D a c β‖ + ‖compDispWMTBad M N Q D a c β‖ ≤
      Ccom * ((M / Q) * calEStar β N Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) := by
    have h0 := hcom M N x Q D a c β hN hNM hx_lo hx_hi hQ hQMx hD1 hDN10 hDQ3 ha_le hc hβ_tau
    refine h0.trans (mul_le_mul_of_nonneg_left ?_ hCcom.le)
    have h2 : Q * N ^ 2 * (Real.log (2 * x)) ^ κcom ≤ Q * N ^ 2 * (Real.log (2 * x)) ^ κ :=
      mul_le_mul_of_nonneg_left hpow_com (by positivity)
    have h3 : M * N ^ 2 * (Real.log (2 * x)) ^ κcom / Real.sqrt D ≤
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_com (by positivity))
        (Real.sqrt_nonneg _)
    linarith
  have hS1_sq_K : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hβ1 M N x β hN hNM hx_lo hβ_tau) 2
    have h2 : (C1 * N * (Real.log (2 * x)) ^ (2 ^ k)) ^ 2 =
        C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
    have h3 : (Real.log (2 * x)) ^ (2 * 2 ^ k) ≤ (Real.log (2 * x)) ^ κ :=
      pow_le_pow_right₀ hL1 (le_max_right _ _)
    exact h1.trans ((le_of_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have he0 : ‖compDispWGood r M N Q D a c β - compDispWMTGood M N Q D a c β‖ ≤
      (Cerr0 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
        ((4 * Q ^ 2 / M) ^ (r - 1))) := by
    calc _ ≤ Cerr0 * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 :=
            herr0 M N Q D a c β hN hM1 hQ hc
      _ ≤ Cerr0 * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) *
            (C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ) :=
          mul_le_mul_of_nonneg_left hS1_sq_K (by positivity)
      _ = (Cerr0 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
            ((4 * Q ^ 2 / M) ^ (r - 1))) := by ring
  have hT13_nn : 0 ≤ (M / Q) * calEStar β N Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by positivity
  have hT4_nn : 0 ≤ N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1)) := by
    positivity
  have hC1_le := mul_le_mul_of_nonneg_right (le_max_left Ccom (Cerr0 * C1 ^ 2)) hT13_nn
  have hC2_le := mul_le_mul_of_nonneg_right (le_max_right Ccom (Cerr0 * C1 ^ 2)) hT4_nn
  have hbound : (compDispW r M N Q a c β - 2 * compDispV r M N Q a c β +
      compDispU r M N Q a c β).re ≤
      C * ((M / Q) * calEStar β N Q +
           Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
           M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
           N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1))) := by
    have hmul_add :
        C * ((M / Q) * calEStar β N Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) +
        C * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1))) =
        C * ((M / Q) * calEStar β N Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1))) := by ring
    linarith [hre_le, hcb, he0, hC1_le, hC2_le, hmul_add]
  exact hcs.trans (mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end FouvryRadziwillComp
