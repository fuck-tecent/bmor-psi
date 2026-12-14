import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.SmoothPoisson
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DispersionHelpers

open Finset BigOperators

namespace FouvryRadziwill

lemma norm_dispUOff_sub_MT_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      1 ≤ M → 2 ≤ Q → (∀ p, ‖c p‖ ≤ 1) →
      ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖ ≤
        C * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨Cu, hCu, hpois⟩ := poisson_coprime_two_primes r hr
  refine ⟨36 * Cu, by positivity, fun M N Q a c β hM hQ hc => ?_⟩
  have hQpos : (0 : ℝ) < Q := by linarith
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdiff : dispUOff r M N Q a c β - dispMT M N Q a c β =
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        (c q₁ * starRingEnd ℂ (c q₂)) *
          ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂)),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) * (M : ℂ) * (((q₁ - 1 : ℕ) : ℂ) / (q₁ : ℂ)) *
                (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))) := by
    unfold dispUOff dispMT
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hq1_pr : q₁.Prime := (primeSet_mem_props hQ hq₁).1
    have hq2_pr : q₂.Prime := (primeSet_mem_props hQ (Finset.mem_filter.mp hq₂).1).1
    have h1ne : ((q₁ - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq1_pr.two_le; omega)
    have h2ne : ((q₂ - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2_pr.two_le; omega)
    have hq1ne : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq1_pr.ne_zero
    have hq2ne : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq2_pr.ne_zero
    have halg : ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
        (((3 : ℂ) / 2) * (M : ℂ) * (((q₁ - 1 : ℕ) : ℂ) / (q₁ : ℂ)) *
          (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))) =
        ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) := by
      rw [Nat.totient_prime hq1_pr, Nat.totient_prime hq2_pr]
      push_cast
      field_simp [h1ne, h2ne, hq1ne, hq2ne]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [mul_sub]
    congr 1
    rw [← halg]; ring
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂), _‖
      ≤ ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
          (9 / Q ^ 2) * (Cu * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hq2Q : q₂ ∈ primeSet Q a := (Finset.mem_filter.mp hq₂).1
        have hne : q₁ ≠ q₂ := (Finset.mem_filter.mp hq₂).2
        have hp1 := primeSet_mem_props hQ hq₁
        have hp2 := primeSet_mem_props hQ hq2Q
        have hinv1 : 1 / (Nat.totient q₁ : ℝ) ≤ 3 / Q := by
          rw [div_le_div_iff₀ (by linarith [hp1.2.2.2.2.2.2]) hQpos]; linarith [hp1.2.2.2.2.2.2]
        have hinv2 : 1 / (Nat.totient q₂ : ℝ) ≤ 3 / Q := by
          rw [div_le_div_iff₀ (by linarith [hp2.2.2.2.2.2.2]) hQpos]; linarith [hp2.2.2.2.2.2.2]
        have hphi : ‖(((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) *
            (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)‖ ≤ 9 / Q ^ 2 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          calc (1 / (Nat.totient q₁ : ℝ)) * (1 / (Nat.totient q₂ : ℝ))
              ≤ (3 / Q) * (3 / Q) := mul_le_mul hinv1 hinv2 (by positivity) (by positivity)
            _ = 9 / Q ^ 2 := by ring
        have hinner := norm_sum_beta_mul_bound
          (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁) (dyadic2 N))
          (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ q₂) (dyadic2 N))
          hCu.le β (fun _ _ =>
            (∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂)),
              (psiBump r ((m : ℝ) / M) : ℂ)) -
            ((3 : ℂ) / 2) * (M : ℂ) * (((q₁ - 1 : ℕ) : ℂ) / (q₁ : ℂ)) *
              (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ)))
          (fun _ _ _ _ => hpois q₁ q₂ M hp1.1 hp2.1 hne hM)
        rw [norm_mul, norm_mul]
        calc
          _ ≤ 1 * (9 / Q ^ 2) * (Cu * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
            mul_le_mul (mul_le_mul (norm_c_mul_conj_le_one hc q₁ q₂) hphi (norm_nonneg _)
              zero_le_one) hinner (norm_nonneg _) (by positivity)
          _ = (9 / Q ^ 2) * (Cu * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by ring
    _ ≤ ∑ _q₁ ∈ primeSet Q a, ∑ _q₂ ∈ primeSet Q a,
          (9 / Q ^ 2) * (Cu * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
        Finset.sum_le_sum fun q₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
            fun _ _ _ => by positivity
    _ = ((primeSet Q a).card : ℝ) * (((primeSet Q a).card : ℝ) *
          ((9 / Q ^ 2) * (Cu * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((2 * Q) * ((9 / Q ^ 2) * (Cu * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2))) :=
        mul_le_mul (primeSet_card_le hQ a)
          (mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity))
          (by positivity) (by positivity)
    _ = (36 * Cu) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by field_simp [hQpos.ne']; ring

lemma norm_dispVOff_sub_MT_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      1 ≤ M → 2 ≤ Q → (∀ p, ‖c p‖ ≤ 1) →
      ‖dispVOff r M N Q a c β - dispMT M N Q a c β‖ ≤
        C * Q * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨Cv, hCv, hpois⟩ := poisson_ap_coprime_prime r hr
  refine ⟨12 * Cv, by positivity, fun M N Q a c β hM hQ hc => ?_⟩
  have hQpos : (0 : ℝ) < Q := by linarith
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdiff : dispVOff r M N Q a c β - dispMT M N Q a c β =
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))) := by
    unfold dispVOff dispMT
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hq1_pr : q₁.Prime := (primeSet_mem_props hQ hq₁).1
    have hq2_pr : q₂.Prime := (primeSet_mem_props hQ (Finset.mem_filter.mp hq₂).1).1
    have h2ne : ((q₂ - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2_pr.two_le; omega)
    have hq1ne : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq1_pr.ne_zero
    have hq2ne : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq2_pr.ne_zero
    have halg : (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
        (((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ))) =
        ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) := by
      rw [Nat.totient_prime hq2_pr]
      push_cast
      field_simp [h2ne, hq1ne, hq2ne]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [mul_sub]
    congr 1
    rw [← halg]; ring
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂), _‖
      ≤ ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
          (3 / Q) * (Cv * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hq2Q : q₂ ∈ primeSet Q a := (Finset.mem_filter.mp hq₂).1
        have hne : q₁ ≠ q₂ := (Finset.mem_filter.mp hq₂).2
        have hp1 := primeSet_mem_props hQ hq₁
        have hp2 := primeSet_mem_props hQ hq2Q
        have hinv2 : 1 / (Nat.totient q₂ : ℝ) ≤ 3 / Q := by
          rw [div_le_div_iff₀ (by linarith [hp2.2.2.2.2.2.2]) hQpos]; linarith [hp2.2.2.2.2.2.2]
        have hphi : ‖(((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)‖ ≤ 3 / Q := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact hinv2
        have hinner := norm_sum_beta_mul_bound
          (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁) (dyadic2 N))
          (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ q₂) (dyadic2 N))
          hCv.le β (fun n₁ _ =>
            (∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂),
              (psiBump r ((m : ℝ) / M) : ℂ)) -
            ((3 : ℂ) / 2) * ((M : ℂ) / (q₁ : ℂ)) * (((q₂ - 1 : ℕ) : ℂ) / (q₂ : ℂ)))
          (fun n₁ hn₁ _ _ => by
            have hc1 : Nat.Coprime n₁ q₁ := (Finset.mem_filter.mp hn₁).2
            let r0 : ℤ := a * (BettinChandee.invVal n₁ q₁ : ℤ)
            have hfilt : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂) =
                (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  ((m : ℤ) ≡ r0 [ZMOD (q₁ : ℤ)]) ∧ Nat.Coprime m q₂) := by
              ext m; simp only [Finset.mem_filter, r0, dvd_mul_sub_iff_modEq hp1.1 hc1]
            rw [hfilt]
            exact hpois q₁ q₂ r0 M hp1.1 hp2.1 hne hM)
        rw [norm_mul, norm_mul]
        calc
          _ ≤ 1 * (3 / Q) * (Cv * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
            mul_le_mul (mul_le_mul (norm_c_mul_conj_le_one hc q₁ q₂) hphi (norm_nonneg _)
              zero_le_one) hinner (norm_nonneg _) (by positivity)
          _ = (3 / Q) * (Cv * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by ring
    _ ≤ ∑ _q₁ ∈ primeSet Q a, ∑ _q₂ ∈ primeSet Q a,
          (3 / Q) * (Cv * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
        Finset.sum_le_sum fun q₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
            fun _ _ _ => by positivity
    _ = ((primeSet Q a).card : ℝ) * (((primeSet Q a).card : ℝ) *
          ((3 / Q) * (Cv * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((2 * Q) * ((3 / Q) * (Cv * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2))) :=
        mul_le_mul (primeSet_card_le hQ a)
          (mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity))
          (by positivity) (by positivity)
    _ = (12 * Cv) * Q * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by field_simp [hQpos.ne']; ring

abbrev isGoodQuad (D : ℝ) (q₁ q₂ n₁ n₂ : ℕ) : Prop :=
  Nat.Coprime n₁ q₂ ∧ Nat.Coprime n₂ q₁ ∧ (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D

noncomputable def dispWOffGood (r : ℕ) (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂), (c q₁ * starRingEnd ℂ (c q₂)) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
            (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
            (psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def dispWOffBad (r : ℕ) (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂), (c q₁ * starRingEnd ℂ (c q₂)) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
              (psiBump r ((m : ℝ) / M) : ℂ)
          else 0

noncomputable def dispMTGood (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      (c q₁ * starRingEnd ℂ (c q₂)) * (((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
            (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂)

noncomputable def dispMTBad (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      (c q₁ * starRingEnd ℂ (c q₂)) * (((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then β n₁ * starRingEnd ℂ (β n₂) else 0

private lemma split_good_bad_inner (D : ℝ) (q₁ q₂ : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
      ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂), F n₁ n₂ =
    (∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
      ∑ n₂ ∈ S.filter (fun n₂ : ℕ =>
        Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
        (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D), F n₁ n₂) +
    (∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
      ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
        if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then F n₁ n₂ else 0) := by
  have hgood_eq :
      ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
        ∑ n₂ ∈ S.filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D), F n₁ n₂ =
      ∑ n₁ ∈ S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          if isGoodQuad D q₁ q₂ n₁ n₂ then F n₁ n₂ else 0 := by
    have hf1 : S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂) =
        (S.filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁)).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₂) := by
      ext n₁; simp only [Finset.mem_filter]; tauto
    rw [hf1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    by_cases h12 : Nat.Coprime n₁ q₂
    · rw [ite_eq_left_iff.mpr (fun h => absurd h12 h)]
      have hf2 : S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D) =
          (S.filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂)).filter
            (fun n₂ : ℕ => isGoodQuad D q₁ q₂ n₁ n₂) := by
        ext n₂; simp only [Finset.mem_filter]; tauto
      rw [hf2, Finset.sum_filter]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h12)]
      symm
      refine Finset.sum_eq_zero fun n₂ _ => ?_
      exact ite_eq_right_iff.mpr (fun hg => absurd hg.1 h12)
  rw [hgood_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  by_cases hg : isGoodQuad D q₁ q₂ n₁ n₂
  · simp [hg]
  · simp [hg]

lemma dispWOff_eq_good_add_bad (r : ℕ) (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) :
    dispWOff r M N Q a c β = dispWOffGood r M N Q D a c β + dispWOffBad r M N Q D a c β := by
  unfold dispWOff dispWOffGood dispWOffBad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [← mul_add]
  congr 1
  exact split_good_bad_inner D q₁ q₂ (dyadic2 N) _

lemma dispMT_eq_good_add_bad (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ) :
    dispMT M N Q a c β = dispMTGood M N Q D a c β + dispMTBad M N Q D a c β := by
  unfold dispMT dispMTGood dispMTBad
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [← mul_add]
  congr 1
  exact split_good_bad_inner D q₁ q₂ (dyadic2 N) _

private lemma ite_not_good_le {D : ℝ} {q₁ q₂ n₁ n₂ : ℕ} {g : ℝ} (hg : 0 ≤ g) :
    (if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then g else 0) ≤
      (if ¬ Nat.Coprime n₁ q₂ then g else 0) +
      (if ¬ Nat.Coprime n₂ q₁ then g else 0) +
      (if D < (nGcd n₁ n₂ : ℝ) then g else 0) +
      (if (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ) then g else 0) := by
  have h1 : 0 ≤ if ¬ Nat.Coprime n₁ q₂ then g else 0 := by split_ifs <;> linarith
  have h2 : 0 ≤ if ¬ Nat.Coprime n₂ q₁ then g else 0 := by split_ifs <;> linarith
  have h3 : 0 ≤ if D < (nGcd n₁ n₂ : ℝ) then g else 0 := by split_ifs <;> linarith
  have h4 : 0 ≤ if (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ) then g else 0 := by
    split_ifs <;> linarith
  by_cases hgood : isGoodQuad D q₁ q₂ n₁ n₂
  · rw [ite_eq_right_iff.mpr (fun h => absurd hgood h)]; linarith
  · rw [ite_eq_left_iff.mpr (fun h => absurd hgood h)]
    have hor : ¬ Nat.Coprime n₁ q₂ ∨ ¬ Nat.Coprime n₂ q₁ ∨ D < (nGcd n₁ n₂ : ℝ) ∨
        ((nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ)) := by
      by_cases hc1 : Nat.Coprime n₁ q₂
      · by_cases hc2 : Nat.Coprime n₂ q₁
        · by_cases hd : (nGcd n₁ n₂ : ℝ) ≤ D
          · exact Or.inr (Or.inr (Or.inr ⟨hd, lt_of_not_ge fun hs => hgood ⟨hc1, hc2, hd, hs⟩⟩))
          · exact Or.inr (Or.inr (Or.inl (lt_of_not_ge hd)))
        · exact Or.inr (Or.inl hc2)
      · exact Or.inl hc1
    rcases hor with h | h | h | h
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; linarith
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; linarith
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; linarith
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]; linarith

private lemma sum_psiBump_crt_le {r : ℕ} (hr : 2 ≤ r) {M Q : ℝ} (hM : 1 ≤ M) (hQ : 2 ≤ Q)
    {a : ℤ} {q₁ q₂ n₁ n₂ : ℕ}
    (hq₁ : q₁ ∈ primeSet Q a) (hq₂ : q₂ ∈ primeSet Q a) (hne : q₁ ≠ q₂)
    (hc1 : Nat.Coprime n₁ q₁) (hc2 : Nat.Coprime n₂ q₂) :
    ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
        (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
      psiBump r ((m : ℝ) / M) ≤ 12 * M / Q ^ 2 + 1 := by
  have hp1 := primeSet_mem_props hQ hq₁
  have hp2 := primeSet_mem_props hQ hq₂
  obtain ⟨m0, hm0⟩ := exists_crt_sol hp1.1 hp2.1 hne hc1 hc2 a
  have hfilt : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
      (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) =
      (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
        (m : ℤ) ≡ m0 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]) := by
    ext m
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    have hiff1 : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ↔ (m : ℤ) * (n₁ : ℤ) ≡ a [ZMOD (q₁ : ℤ)] := by
      rw [Nat.cast_mul]; exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm, fun h => Int.modEq_iff_dvd.mp h.symm⟩
    have hiff2 : (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) ↔ (m : ℤ) * (n₂ : ℤ) ≡ a [ZMOD (q₂ : ℤ)] := by
      rw [Nat.cast_mul]; exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm, fun h => Int.modEq_iff_dvd.mp h.symm⟩
    rw [hiff1, hiff2, hm0 (m : ℤ)]
  rw [hfilt]
  have hbd := poisson_ap_real_sum_bound r hr (q₁ * q₂) m0 M (Nat.mul_pos hp1.1.pos hp2.1.pos) hM
  have hq12_pos : (0 : ℝ) < ((q₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp1.1.pos hp2.1.pos
  have hq12_ge : Q ^ 2 / 4 ≤ ((q₁ * q₂ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith [hp1.2.2.2.2.1, hp2.2.2.2.2.1]
  have hdiv : 3 * M / ((q₁ * q₂ : ℕ) : ℝ) ≤ 12 * M / Q ^ 2 := by
    rw [div_le_div_iff₀ hq12_pos (by positivity)]
    nlinarith
  linarith

private lemma sum_W_bad_cop_left {r : ℕ} (hr : 2 ≤ r) {M N x Q : ℝ} {a : ℤ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx : M * N / 2 ≤ x) (hQ : 2 ≤ Q) :
    ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
              psiBump r ((m : ℝ) / M) else 0) ≤
      (4 / Real.log 2) * (12 * M / Q + Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  have hM : 1 ≤ M := by linarith
  have hQpos : (0 : ℝ) < Q := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := by linarith [one_le_log_two_x hN hNM hx]
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hstep1 :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                psiBump r ((m : ℝ) / M) else 0) ≤
      ∑ _q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
        ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ * (12 * M / Q ^ 2 + 1) else 0) := by
    refine Finset.sum_le_sum fun q₁ hq₁ => ?_
    refine (Finset.sum_le_sum fun q₂ hq₂ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
        fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> positivity)
    have hq2Q : q₂ ∈ primeSet Q a := (Finset.mem_filter.mp hq₂).1
    have hne : q₁ ≠ q₂ := (Finset.mem_filter.mp hq₂).2
    refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁) (dyadic2 N))
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    refine (Finset.sum_le_sum fun n₂ hn₂ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ q₂) (dyadic2 N))
        fun _ _ _ => by split_ifs <;> positivity)
    by_cases h12 : Nat.Coprime n₁ q₂
    · simp [h12]
    · simp only [h12, not_false_eq_true, ite_true]
      exact mul_le_mul_of_nonneg_left
        (sum_psiBump_crt_le hr hM hQ hq₁ hq2Q hne (Finset.mem_filter.mp hn₁).2
          (Finset.mem_filter.mp hn₂).2) (by positivity)
  have hinner :
      ∑ q₂ ∈ primeSet Q a, ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
        (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ * (12 * M / Q ^ 2 + 1) else 0) ≤
      ((2 / Real.log 2) * Real.log (2 * x)) * (12 * M / Q ^ 2 + 1) *
        (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
    rw [Finset.sum_comm]
    have hrew : ∀ n₁ ∈ dyadic2 N,
        ∑ q₂ ∈ primeSet Q a, ∑ n₂ ∈ dyadic2 N,
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ * (12 * M / Q ^ 2 + 1) else 0) ≤
        ((2 / Real.log 2) * Real.log (2 * x)) * (12 * M / Q ^ 2 + 1) *
          (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖) := by
      intro n₁ hn₁
      have hcard_le : (((primeSet Q a).filter (fun q₂ : ℕ => ¬ Nat.Coprime n₁ q₂)).card : ℝ) ≤
          (2 / Real.log 2) * Real.log (2 * x) := by
        have hfeq : (primeSet Q a).filter (fun q₂ : ℕ => ¬ Nat.Coprime n₁ q₂) =
            (primeSet Q a).filter (fun q₂ : ℕ => q₂ ∣ n₁) := by
          ext q₂; simp only [Finset.mem_filter]
          refine and_congr_right fun hq2 => ?_
          rw [Nat.coprime_comm, (primeSet_mem_props hQ hq2).1.coprime_iff_not_dvd, not_not]
        rw [hfeq]
        calc
          _ ≤ Real.log (2 * (2 * N)) / Real.log 2 :=
            card_primeSet_dvd_le hQ a (dyadic2_pos (by linarith) hn₁) (dyadic2_le (by linarith) hn₁)
          _ = Real.log (4 * N) / Real.log 2 := by ring_nf
          _ ≤ (2 * Real.log (2 * x)) / Real.log 2 :=
            div_le_div_of_nonneg_right (log_four_N_le hN hNM hx) hlog2.le
          _ = (2 / Real.log 2) * Real.log (2 * x) := by ring
      have heq : ∑ q₂ ∈ primeSet Q a, ∑ n₂ ∈ dyadic2 N,
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ * (12 * M / Q ^ 2 + 1) else 0) =
          (((primeSet Q a).filter (fun q₂ : ℕ => ¬ Nat.Coprime n₁ q₂)).card : ℝ) *
            ((12 * M / Q ^ 2 + 1) * (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖)) := by
        have h1 : ∀ q₂ ∈ primeSet Q a,
            ∑ n₂ ∈ dyadic2 N, (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ * (12 * M / Q ^ 2 + 1) else 0) =
            if ¬ Nat.Coprime n₁ q₂ then (12 * M / Q ^ 2 + 1) * (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖) else 0 := by
          intro q₂ _
          by_cases h12 : Nat.Coprime n₁ q₂
          · simp [h12]
          · simp only [h12, not_false_eq_true, ite_true]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₂ _ => by ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right hcard_le (by positivity :
        0 ≤ (12 * M / Q ^ 2 + 1) * (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖))
      linarith only [hmul]
    calc
      _ ≤ ∑ n₁ ∈ dyadic2 N, ((2 / Real.log 2) * Real.log (2 * x)) * (12 * M / Q ^ 2 + 1) *
            (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖) := Finset.sum_le_sum hrew
      _ = ((2 / Real.log 2) * Real.log (2 * x)) * (12 * M / Q ^ 2 + 1) *
            (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  calc
    _ ≤ _ := hstep1
    _ = ((primeSet Q a).card : ℝ) *
          (∑ q₂ ∈ primeSet Q a, ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
            (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ * (12 * M / Q ^ 2 + 1) else 0)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * (((2 / Real.log 2) * Real.log (2 * x)) * (12 * M / Q ^ 2 + 1) *
          (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
        mul_le_mul (primeSet_card_le hQ a) hinner
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> positivity) (by positivity)
    _ = (4 / Real.log 2) * (12 * M / Q + Q) * Real.log (2 * x) *
          (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by field_simp [hQpos.ne', hlog2.ne']; ring

private lemma sum_W_bad_cop_right {r : ℕ} (hr : 2 ≤ r) {M N x Q : ℝ} {a : ℤ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx : M * N / 2 ≤ x) (hQ : 2 ≤ Q) :
    ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
              psiBump r ((m : ℝ) / M) else 0) ≤
      (4 / Real.log 2) * (12 * M / Q + Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  have heq :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                psiBump r ((m : ℝ) / M) else 0) =
      ∑ q₂ ∈ primeSet Q a, ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ : ℕ => q₂ ≠ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            (if ¬ Nat.Coprime n₂ q₁ then ‖β n₂‖ * ‖β n₁‖ *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                psiBump r ((m : ℝ) / M) else 0) := by
    have hL : ∀ q₁ ∈ primeSet Q a,
        ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ *
                ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  psiBump r ((m : ℝ) / M) else 0) =
        ∑ q₂ ∈ primeSet Q a, if q₁ ≠ q₂ then
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ *
                ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  psiBump r ((m : ℝ) / M) else 0) else 0 := fun _ _ => Finset.sum_filter _ _
    have hR : ∀ q₂ ∈ primeSet Q a,
        ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ : ℕ => q₂ ≠ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₂‖ * ‖β n₁‖ *
                ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                  psiBump r ((m : ℝ) / M) else 0) =
        ∑ q₁ ∈ primeSet Q a, if q₂ ≠ q₁ then
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₂‖ * ‖β n₁‖ *
                ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) ∧ (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a)),
                  psiBump r ((m : ℝ) / M) else 0) else 0 := fun _ _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₁ _ => ?_
    by_cases hne : q₁ ≠ q₂
    · rw [ite_eq_left_iff.mpr (fun h => absurd hne h),
        ite_eq_left_iff.mpr (fun h => absurd hne.symm h), Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases hc : Nat.Coprime n₂ q₁
      · simp [hc]
      · simp only [hc, not_false_eq_true, ite_true]
        rw [mul_comm ‖β n₁‖ ‖β n₂‖]
        congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext m; simp only [Finset.mem_filter]; tauto
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
        ite_eq_right_iff.mpr (fun h => absurd h.symm hne)]
  rw [heq]
  exact sum_W_bad_cop_left hr hN hNM hx hQ

private lemma card_primeSet_dvd_mn_sub_le {r : ℕ} (hr : 1 ≤ r) {M N x Q : ℝ} {a : ℤ}
    {m n : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) (hx_hi : x ≤ 4 * M * N)
    (hQ : 2 ≤ Q) (ha_le : (a.natAbs : ℝ) ≤ x / 12)
    (hmI : m ∈ Finset.Icc 1 ⌊3 * M⌋₊) (hpsi : psiBump r ((m : ℝ) / M) ≠ 0)
    (hn : n ∈ dyadic2 N) :
    (((primeSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).card : ℝ) ≤
      (4 / Real.log 2) * Real.log (2 * x) := by
  have hMpos : (0 : ℝ) < M := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_ge : (1 / 2 : ℝ) ≤ (m : ℝ) / M := by
    by_contra hlt
    exact hpsi (psiBump_eq_zero hr (Or.inl (lt_of_not_ge hlt)))
  have hm_lo : M / 2 ≤ (m : ℝ) := by
    have := (le_div_iff₀ hMpos).mp hm_ge; linarith
  have hm_hi : (m : ℝ) ≤ 3 * M :=
    (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hmI).2
  have hn_lo : N < (n : ℝ) := dyadic2_gt (by linarith) hn
  have hn_hi : (n : ℝ) ≤ 2 * N := dyadic2_le (by linarith) hn
  have hmn_gt : M * N / 2 < (m : ℝ) * (n : ℝ) := by nlinarith
  have ha_abs_lt : (a.natAbs : ℝ) < (m : ℝ) * (n : ℝ) := by nlinarith
  have ha_le_abs : (a : ℝ) ≤ (a.natAbs : ℝ) := by
    have h : a ≤ (a.natAbs : ℤ) := by omega
    have h' : (a : ℝ) ≤ ((a.natAbs : ℤ) : ℝ) := Int.cast_le.mpr h
    simpa using h'
  have hdiff_posR : (0 : ℝ) < ((((m * n : ℕ) : ℤ) - a : ℤ) : ℝ) := by
    push_cast; linarith
  have hdiff_posZ : (0 : ℤ) < ((m * n : ℕ) : ℤ) - a := by exact_mod_cast hdiff_posR
  set k := (((m * n : ℕ) : ℤ) - a).natAbs
  have hk1 : 1 ≤ k := by omega
  have hk_eqR : (k : ℝ) = ((((m * n : ℕ) : ℤ) - a : ℤ) : ℝ) := by
    have hz : (k : ℤ) = ((m * n : ℕ) : ℤ) - a := Int.natAbs_of_nonneg (by omega)
    exact_mod_cast hz
  have hneg_a : -(a : ℝ) ≤ (a.natAbs : ℝ) := by
    have h : -a ≤ (a.natAbs : ℤ) := by omega
    have h' : ((-a : ℤ) : ℝ) ≤ ((a.natAbs : ℤ) : ℝ) := Int.cast_le.mpr h
    simpa using h'
  have hk_le : (k : ℝ) ≤ 20 * x := by
    rw [hk_eqR]; push_cast; nlinarith
  have hsub : (primeSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) ⊆
      (primeSet Q a).filter (fun q : ℕ => q ∣ k) := by
    intro q hq
    obtain ⟨hqQ, hdvd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqQ, Int.ofNat_dvd_left.mp hdvd⟩
  calc
    (((primeSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).card : ℝ)
      ≤ (((primeSet Q a).filter (fun q : ℕ => q ∣ k)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ Real.log (2 * (20 * x)) / Real.log 2 := card_primeSet_dvd_le hQ a hk1 hk_le
    _ = Real.log (40 * x) / Real.log 2 := by ring_nf
    _ ≤ (4 * Real.log (2 * x)) / Real.log 2 :=
        div_le_div_of_nonneg_right (log_forty_x_le hN hNM hx_lo) hlog2.le
    _ = (4 / Real.log 2) * Real.log (2 * x) := by ring

private lemma sum_W_bad_pred {r : ℕ} (hr : 1 ≤ r) {M N x Q : ℝ} {a : ℤ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) (hx_hi : x ≤ 4 * M * N)
    (hQ : 2 ≤ Q) (ha_le : (a.natAbs : ℝ) ≤ x / 12)
    (P : ℕ → ℕ → Prop) [∀ n₁ n₂, Decidable (P n₁ n₂)] :
    ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
              psiBump r ((m : ℝ) / M) else 0) ≤
      (48 / (Real.log 2) ^ 2) * M * (Real.log (2 * x)) ^ 2 *
        ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
          ‖β n₁‖ * ‖β n₂‖ := by
  have hM : 1 ≤ M := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := by linarith [one_le_log_two_x hN hNM hx_lo]
  have hdrop :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                psiBump r ((m : ℝ) / M) else 0) ≤
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
        ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
          ‖β n₁‖ * ‖β n₂‖ *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
              psiBump r ((m : ℝ) / M) := by
    refine Finset.sum_le_sum fun q₁ _ => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
      fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => psiBump_nonneg r _)
        · exact le_rfl).trans (Finset.sum_le_sum fun q₂ _ => ?_)
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁) (dyadic2 N))
      fun _ _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => psiBump_nonneg r _)
        · exact le_rfl).trans (Finset.sum_le_sum fun n₁ _ => ?_)
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ q₂) (dyadic2 N))
      fun _ _ _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => psiBump_nonneg r _)
        · exact le_rfl).trans (le_of_eq (Finset.sum_filter _ _).symm)
  have hswap_m :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
        ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
          ‖β n₁‖ * ‖β n₂‖ *
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
              psiBump r ((m : ℝ) / M) =
      ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, psiBump r ((m : ℝ) / M) *
        ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
          ‖β n₁‖ * ‖β n₂‖ *
            ((((primeSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a))).card : ℝ) *
             (((primeSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))).card : ℝ)) := by
    have hrhs : ∀ m : ℕ,
        psiBump r ((m : ℝ) / M) *
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            ‖β n₁‖ * ‖β n₂‖ *
              ((((primeSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a))).card : ℝ) *
               (((primeSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))).card : ℝ)) =
        ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            ‖β n₁‖ * ‖β n₂‖ *
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
               then psiBump r ((m : ℝ) / M) else 0) := by
      intro m
      rw [Finset.mul_sum]
      have h1 : ∀ n₁ ∈ dyadic2 N,
          psiBump r ((m : ℝ) / M) *
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              ‖β n₁‖ * ‖β n₂‖ *
                ((((primeSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a))).card : ℝ) *
                 (((primeSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))).card : ℝ)) =
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
              ‖β n₁‖ * ‖β n₂‖ *
                (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
                 then psiBump r ((m : ℝ) / M) else 0) := by
        intro n₁ _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        have hc1 : (((primeSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a))).card : ℝ) =
            ∑ q₁ ∈ primeSet Q a, if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc2 : (((primeSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))).card : ℝ) =
            ∑ q₂ ∈ primeSet Q a, if (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) then (1 : ℝ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hc1, hc2, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        by_cases hd1 : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) <;>
          by_cases hd2 : (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
        · simp only [hd1, hd2, and_self, ite_true, mul_one]; ring
        · simp only [hd1, hd2, and_false, ite_true, ite_false, mul_zero]
        · simp only [hd1, hd2, false_and, ite_true, ite_false, mul_zero, zero_mul]
        · simp only [hd1, hd2, and_self, ite_false, mul_zero]
      rw [Finset.sum_congr rfl h1]
      trans (∑ n₁ ∈ dyadic2 N, ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            ‖β n₁‖ * ‖β n₂‖ *
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
               then psiBump r ((m : ℝ) / M) else 0))
      · refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun m _ => hrhs m]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [← Finset.mul_sum, Finset.sum_filter]
  have hm_bd : ∀ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
      psiBump r ((m : ℝ) / M) *
        ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
          ‖β n₁‖ * ‖β n₂‖ *
            ((((primeSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a))).card : ℝ) *
             (((primeSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))).card : ℝ)) ≤
      psiBump r ((m : ℝ) / M) *
        (((4 / Real.log 2) * Real.log (2 * x)) ^ 2 *
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            ‖β n₁‖ * ‖β n₂‖) := by
    intro m hm
    by_cases hpsi0 : psiBump r ((m : ℝ) / M) = 0
    · rw [hpsi0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (psiBump_nonneg r _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n₁ hn₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n₂ hn₂ => ?_
      have hc1 := card_primeSet_dvd_mn_sub_le hr hN hNM hx_lo hx_hi hQ ha_le hm hpsi0 hn₁
      have hc2 := card_primeSet_dvd_mn_sub_le hr hN hNM hx_lo hx_hi hQ ha_le hm hpsi0
        (Finset.mem_filter.mp hn₂).1
      have hprod : (((primeSet Q a).filter (fun q₁ : ℕ => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a))).card : ℝ) *
          (((primeSet Q a).filter (fun q₂ : ℕ => (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))).card : ℝ) ≤
          ((4 / Real.log 2) * Real.log (2 * x)) ^ 2 := by
        rw [sq]; exact mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ ‖β n₁‖ * ‖β n₂‖)
      linarith only [hmul]
  calc
    _ ≤ _ := hdrop
    _ = _ := hswap_m
    _ ≤ ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, psiBump r ((m : ℝ) / M) *
          (((4 / Real.log 2) * Real.log (2 * x)) ^ 2 *
            ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              ‖β n₁‖ * ‖β n₂‖) := Finset.sum_le_sum hm_bd
    _ = (∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, psiBump r ((m : ℝ) / M)) *
          (((4 / Real.log 2) * Real.log (2 * x)) ^ 2 *
            ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
              ‖β n₁‖ * ‖β n₂‖) := by rw [← Finset.sum_mul]
    _ ≤ (3 * M) * (((4 / Real.log 2) * Real.log (2 * x)) ^ 2 *
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            ‖β n₁‖ * ‖β n₂‖) :=
        mul_le_mul_of_nonneg_right (psiBump_sum_Icc_le r hM)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
    _ = (48 / (Real.log 2) ^ 2) * M * (Real.log (2 * x)) ^ 2 *
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
            ‖β n₁‖ * ‖β n₂‖ := by ring

lemma norm_dispWOffBad_le {r : ℕ} (hr : 2 ≤ r) {M N x Q D : ℝ} {a : ℤ} {c β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) (hx_hi : x ≤ 4 * M * N)
    (hQ : 2 ≤ Q) (ha_le : (a.natAbs : ℝ) ≤ x / 12) (hc : ∀ p, ‖c p‖ ≤ 1) :
    ‖dispWOffBad r M N Q D a c β‖ ≤
      (8 / Real.log 2) * (12 * M / Q + Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 +
      (48 / (Real.log 2) ^ 2) * M * (Real.log (2 * x)) ^ 2 *
        (∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => D < (nGcd n₁ n₂ : ℝ)),
          ‖β n₁‖ * ‖β n₂‖) +
      (48 / (Real.log 2) ^ 2) * M * (Real.log (2 * x)) ^ 2 *
        (∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ)), ‖β n₁‖ * ‖β n₂‖) := by
  let gW : ℕ → ℕ → ℕ → ℕ → ℝ := fun q₁ q₂ n₁ n₂ =>
    ‖β n₁‖ * ‖β n₂‖ * ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
      (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
      psiBump r ((m : ℝ) / M)
  have hgW_nn : ∀ q₁ q₂ n₁ n₂, 0 ≤ gW q₁ q₂ n₁ n₂ := fun _ _ _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => psiBump_nonneg r _)
  have hnorm : ‖dispWOffBad r M N Q D a c β‖ ≤
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then gW q₁ q₂ n₁ n₂ else 0 := by
    unfold dispWOffBad
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
    rw [norm_mul]
    refine (mul_le_mul (norm_c_mul_conj_le_one hc q₁ q₂) (norm_sum_le _ _) (norm_nonneg _)
      zero_le_one).trans ?_
    rw [one_mul]
    refine Finset.sum_le_sum fun n₁ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
    by_cases hg : isGoodQuad D q₁ q₂ n₁ n₂
    · simp [hg]
    · simp only [hg, not_false_eq_true, ite_true, gW]
      rw [norm_mul, norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiBump_nonneg r _)]
  have hsplit :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then gW q₁ q₂ n₁ n₂ else 0) ≤
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if ¬ Nat.Coprime n₁ q₂ then gW q₁ q₂ n₁ n₂ else 0) +
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if ¬ Nat.Coprime n₂ q₁ then gW q₁ q₂ n₁ n₂ else 0) +
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if D < (nGcd n₁ n₂ : ℝ) then gW q₁ q₂ n₁ n₂ else 0) +
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ) then gW q₁ q₂ n₁ n₂ else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
      Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ =>
        ite_not_good_le (hgW_nn q₁ q₂ n₁ n₂)
  have hb1 := sum_W_bad_cop_left hr hN hNM hx_lo hQ (a := a) (β := β)
  have hb2 := sum_W_bad_cop_right hr hN hNM hx_lo hQ (a := a) (β := β)
  have hb3 := sum_W_bad_pred (by omega : 1 ≤ r) hN hNM hx_lo hx_hi hQ ha_le (β := β)
    (fun n₁ n₂ => D < (nGcd n₁ n₂ : ℝ))
  have hb4 := sum_W_bad_pred (by omega : 1 ≤ r) hN hNM hx_lo hx_hi hQ ha_le (β := β)
    (fun n₁ n₂ => (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ))
  have h12 : (4 / Real.log 2) * (12 * M / Q + Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 +
      (4 / Real.log 2) * (12 * M / Q + Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 =
      (8 / Real.log 2) * (12 * M / Q + Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
    ring
  linarith [hnorm, hsplit, hb1, hb2, hb3, hb4, h12]

private lemma sum_MT_bad_cop_left {M N x Q : ℝ} {a : ℤ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx : M * N / 2 ≤ x) (hQ : 2 ≤ Q) :
    ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (24 / Real.log 2) * (M / Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  have hM : 0 ≤ M := by linarith
  have hQpos : (0 : ℝ) < Q := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := by linarith [one_le_log_two_x hN hNM hx]
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hstep1 :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      ((3 / 2) * M * (∑ q₁ ∈ primeSet Q a, (1 : ℝ) / (q₁ : ℝ))) *
        ∑ q₂ ∈ primeSet Q a, (2 / Q) *
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
            (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) := by
    have hfac : ((3 / 2) * M * (∑ q₁ ∈ primeSet Q a, (1 : ℝ) / (q₁ : ℝ))) *
        ∑ q₂ ∈ primeSet Q a, (2 / Q) *
          ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
            (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) =
        ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
          ((3 / 2) * M * (1 / (q₁ : ℝ)) * (2 / Q)) *
            ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
              (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) := by
      rw [Finset.mul_sum (primeSet Q a) (fun q₁ => (1 : ℝ) / (q₁ : ℝ)) ((3 / 2) * M),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => by ring
    rw [hfac]
    refine Finset.sum_le_sum fun q₁ hq₁ => ?_
    refine (Finset.sum_le_sum fun q₂ hq₂ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
        fun _ _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
    have hq2Q : q₂ ∈ primeSet Q a := (Finset.mem_filter.mp hq₂).1
    have hq2_lo := (primeSet_mem_props hQ hq2Q).2.2.2.2.1
    have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by linarith
    have hinv2 : (1 : ℝ) / (q₂ : ℝ) ≤ 2 / Q := by rw [div_le_div_iff₀ hq2_pos hQpos]; linarith
    have hcoeff : (3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ)) ≤ (3 / 2) * M * (1 / (q₁ : ℝ)) * (2 / Q) := by
      rw [Nat.cast_mul, show (3 / 2) * (M / ((q₁ : ℝ) * (q₂ : ℝ))) =
          (3 / 2) * M * (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    have hsub : ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
        ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) := by
      refine (Finset.sum_le_sum fun n₁ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ q₂) (dyadic2 N))
          fun _ _ _ => by split_ifs <;> positivity).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁) (dyadic2 N))
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    exact mul_le_mul hcoeff hsub
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (by positivity)
  have hinner : ∑ q₂ ∈ primeSet Q a, (2 / Q) *
      ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
        (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (2 / Q) * ((2 / Real.log 2) * Real.log (2 * x)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hrew : ∀ n₁ ∈ dyadic2 N,
        ∑ q₂ ∈ primeSet Q a, ∑ n₂ ∈ dyadic2 N,
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
        ((2 / Real.log 2) * Real.log (2 * x)) * (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖) := by
      intro n₁ hn₁
      have hcard_le : (((primeSet Q a).filter (fun q₂ : ℕ => ¬ Nat.Coprime n₁ q₂)).card : ℝ) ≤
          (2 / Real.log 2) * Real.log (2 * x) := by
        have hfeq : (primeSet Q a).filter (fun q₂ : ℕ => ¬ Nat.Coprime n₁ q₂) =
            (primeSet Q a).filter (fun q₂ : ℕ => q₂ ∣ n₁) := by
          ext q₂; simp only [Finset.mem_filter]
          refine and_congr_right fun hq2 => ?_
          rw [Nat.coprime_comm, (primeSet_mem_props hQ hq2).1.coprime_iff_not_dvd, not_not]
        rw [hfeq]
        calc
          _ ≤ Real.log (2 * (2 * N)) / Real.log 2 :=
            card_primeSet_dvd_le hQ a (dyadic2_pos (by linarith) hn₁) (dyadic2_le (by linarith) hn₁)
          _ = Real.log (4 * N) / Real.log 2 := by ring_nf
          _ ≤ (2 * Real.log (2 * x)) / Real.log 2 :=
            div_le_div_of_nonneg_right (log_four_N_le hN hNM hx) hlog2.le
          _ = (2 / Real.log 2) * Real.log (2 * x) := by ring
      have heq : ∑ q₂ ∈ primeSet Q a, ∑ n₂ ∈ dyadic2 N,
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) =
          (((primeSet Q a).filter (fun q₂ : ℕ => ¬ Nat.Coprime n₁ q₂)).card : ℝ) *
            (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖) := by
        have h1 : ∀ q₂ ∈ primeSet Q a,
            ∑ n₂ ∈ dyadic2 N, (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) =
            if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖ else 0 := by
          intro q₂ _
          by_cases h12 : Nat.Coprime n₁ q₂
          · simp [h12]
          · simp only [h12, not_false_eq_true, ite_true]
            rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    calc
      (2 / Q) * ∑ n₁ ∈ dyadic2 N, ∑ q₂ ∈ primeSet Q a, ∑ n₂ ∈ dyadic2 N,
          (if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0)
        ≤ (2 / Q) * ∑ n₁ ∈ dyadic2 N,
            ((2 / Real.log 2) * Real.log (2 * x)) * (‖β n₁‖ * ∑ n₂ ∈ dyadic2 N, ‖β n₂‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrew) (by positivity)
      _ = (2 / Q) * ((2 / Real.log 2) * Real.log (2 * x)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]; ring
  calc
    _ ≤ _ := hstep1
    _ ≤ ((3 / 2) * M * 4) * ((2 / Q) * ((2 / Real.log 2) * Real.log (2 * x)) *
          (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (sum_inv_primeSet_le hQ a) (by positivity)) hinner
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          (by positivity)
    _ = (24 / Real.log 2) * (M / Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring

private lemma sum_MT_bad_cop_right {M N x Q : ℝ} {a : ℤ} {β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx : M * N / 2 ≤ x) (hQ : 2 ≤ Q) :
    ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (24 / Real.log 2) * (M / Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  have heq :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ else 0) =
      ∑ q₂ ∈ primeSet Q a, ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ : ℕ => q₂ ≠ q₁),
        ((3 / 2) * (M / ((q₂ * q₁ : ℕ) : ℝ))) *
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            (if ¬ Nat.Coprime n₂ q₁ then ‖β n₂‖ * ‖β n₁‖ else 0) := by
    have hL : ∀ q₁ ∈ primeSet Q a,
        ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
          ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ else 0) =
        ∑ q₂ ∈ primeSet Q a, if q₁ ≠ q₂ then
          ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ else 0) else 0 :=
      fun _ _ => Finset.sum_filter _ _
    have hR : ∀ q₂ ∈ primeSet Q a,
        ∑ q₁ ∈ (primeSet Q a).filter (fun q₁ : ℕ => q₂ ≠ q₁),
          ((3 / 2) * (M / ((q₂ * q₁ : ℕ) : ℝ))) *
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₂‖ * ‖β n₁‖ else 0) =
        ∑ q₁ ∈ primeSet Q a, if q₂ ≠ q₁ then
          ((3 / 2) * (M / ((q₂ * q₁ : ℕ) : ℝ))) *
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
              (if ¬ Nat.Coprime n₂ q₁ then ‖β n₂‖ * ‖β n₁‖ else 0) else 0 :=
      fun _ _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun q₁ _ => ?_
    by_cases hne : q₁ ≠ q₂
    · rw [ite_eq_left_iff.mpr (fun h => absurd hne h),
        ite_eq_left_iff.mpr (fun h => absurd hne.symm h), mul_comm q₁ q₂]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => ?_
      by_cases hc : Nat.Coprime n₂ q₁
      · simp [hc]
      · simp only [hc, not_false_eq_true, ite_true]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
        ite_eq_right_iff.mpr (fun h => absurd h.symm hne)]
  rw [heq]
  exact sum_MT_bad_cop_left hN hNM hx hQ

private lemma sum_MT_bad_pred {M N Q : ℝ} {a : ℤ} {β : ℕ → ℂ}
    (hM : 0 ≤ M) (hQ : 2 ≤ Q) (P : ℕ → ℕ → Prop) [∀ n₁ n₂, Decidable (P n₁ n₂)] :
    ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          (if P n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      24 * M * ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
        ‖β n₁‖ * ‖β n₂‖ := by
  set S : ℝ := ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => P n₁ n₂),
      ‖β n₁‖ * ‖β n₂‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
          ((3 / 2) * M * ((1 : ℝ) / (q₁ : ℝ)) * ((1 : ℝ) / (q₂ : ℝ))) * S := by
        refine Finset.sum_le_sum fun q₁ _ => ?_
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
          fun _ _ _ => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)).trans
          (Finset.sum_le_sum fun q₂ _ => ?_)
        rw [Nat.cast_mul, show (3 / 2) * (M / ((q₁ : ℝ) * (q₂ : ℝ))) =
            (3 / 2) * M * (1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁) (dyadic2 N))
          fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity).trans
          (Finset.sum_le_sum fun n₁ _ => ?_)
        refine (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ q₂) (dyadic2 N))
          fun _ _ _ => by split_ifs <;> positivity).trans (le_of_eq (Finset.sum_filter _ _).symm)
    _ = ((3 / 2) * M * (∑ q₁ ∈ primeSet Q a, (1 : ℝ) / (q₁ : ℝ))) *
          (∑ q₂ ∈ primeSet Q a, (1 : ℝ) / (q₂ : ℝ)) * S := by
        symm
        rw [Finset.mul_sum (primeSet Q a) (fun q₁ => (1 : ℝ) / (q₁ : ℝ)) ((3 / 2) * M),
          Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum (primeSet Q a) (fun q₂ => (1 : ℝ) / (q₂ : ℝ)) ((3 / 2) * M * (1 / (q₁ : ℝ))),
          Finset.sum_mul]
    _ ≤ ((3 / 2) * M * 4) * 4 * S := by
        have hinv := sum_inv_primeSet_le hQ a
        have hinv_nn : 0 ≤ ∑ q ∈ primeSet Q a, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h1 : ((3 / 2) * M * (∑ q₁ ∈ primeSet Q a, (1 : ℝ) / (q₁ : ℝ))) *
            (∑ q₂ ∈ primeSet Q a, (1 : ℝ) / (q₂ : ℝ)) ≤ ((3 / 2) * M * 4) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) hinv hinv_nn (by positivity)
        exact mul_le_mul_of_nonneg_right h1 hS
    _ = 24 * M * S := by ring

lemma norm_dispMTBad_le {M N x Q D : ℝ} {a : ℤ} {c β : ℕ → ℂ}
    (hN : 2 ≤ N) (hNM : N ≤ M) (hx : M * N / 2 ≤ x) (hQ : 2 ≤ Q) (hc : ∀ p, ‖c p‖ ≤ 1) :
    ‖dispMTBad M N Q D a c β‖ ≤
      (48 / Real.log 2) * (M / Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 +
      24 * M * (∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => D < (nGcd n₁ n₂ : ℝ)),
        ‖β n₁‖ * ‖β n₂‖) +
      24 * M * (∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
        (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ)), ‖β n₁‖ * ‖β n₂‖) := by
  have hM : 0 ≤ M := by linarith
  have hnorm : ‖dispMTBad M N Q D a c β‖ ≤
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0 := by
    unfold dispMTBad
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ _ => ?_)
    rw [norm_mul, norm_mul]
    have hcoeff : ‖((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))‖ =
        (3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ)) := by
      rw [norm_mul, norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hM]
    rw [hcoeff]
    have h1 : ‖c q₁ * starRingEnd ℂ (c q₂)‖ * ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) ≤
        (3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ)) := by
      calc _ ≤ 1 * ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (norm_c_mul_conj_le_one hc q₁ q₂) (by positivity)
        _ = _ := one_mul _
    refine mul_le_mul h1 ?_ (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ _ => ?_)
    by_cases hg : isGoodQuad D q₁ q₂ n₁ n₂
    · simp [hg]
    · simp only [hg, not_false_eq_true, ite_true, norm_mul, Complex.norm_conj]; exact le_rfl
  have hsplit :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            (if ¬ isGoodQuad D q₁ q₂ n₁ n₂ then ‖β n₁‖ * ‖β n₂‖ else 0) ≤
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if ¬ Nat.Coprime n₁ q₂ then ‖β n₁‖ * ‖β n₂‖ else 0) +
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if ¬ Nat.Coprime n₂ q₁ then ‖β n₁‖ * ‖β n₂‖ else 0) +
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if D < (nGcd n₁ n₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) +
      (∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((3 / 2) * (M / ((q₁ * q₂ : ℕ) : ℝ))) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            if (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ) then ‖β n₁‖ * ‖β n₂‖ else 0) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ =>
      ite_not_good_le (by positivity)
  have hb1 := sum_MT_bad_cop_left hN hNM hx hQ (a := a) (β := β)
  have hb2 := sum_MT_bad_cop_right hN hNM hx hQ (a := a) (β := β)
  have hb3 := sum_MT_bad_pred hM hQ (N := N) (a := a) (β := β) (fun n₁ n₂ => D < (nGcd n₁ n₂ : ℝ))
  have hb4 := sum_MT_bad_pred hM hQ (N := N) (a := a) (β := β)
    (fun n₁ n₂ => (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ))
  have h12 : (24 / Real.log 2) * (M / Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 +
      (24 / Real.log 2) * (M / Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 =
      (48 / Real.log 2) * (M / Q) * Real.log (2 * x) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring
  linarith [hnorm, hsplit, hb1, hb2, hb3, hb4, h12]

end FouvryRadziwill
