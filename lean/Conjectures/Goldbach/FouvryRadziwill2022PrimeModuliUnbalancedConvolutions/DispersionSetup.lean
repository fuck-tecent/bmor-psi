import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.SmoothPoisson
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DispersionHelpers
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DispersionOffDiag

open Finset BigOperators

namespace FouvryRadziwill

private lemma eC_mul_psiHat_eq_integral
    {r q₁ q₂ n₁ n₂ : ℕ} {M : ℝ} {a m0 h : ℤ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq12 : q₁ ≠ q₂)
    (hn1 : 1 ≤ n₁) (hn2 : 1 ≤ n₂)
    (hc11 : Nat.Coprime n₁ q₁) (hc12 : Nat.Coprime n₁ q₂)
    (hc21 : Nat.Coprime n₂ q₁) (hc22 : Nat.Coprime n₂ q₂)
    (hm1 : m0 * (n₁ : ℤ) ≡ a [ZMOD (q₁ : ℤ)])
    (hm2 : m0 * (n₂ : ℤ) ≡ a [ZMOD (q₂ : ℤ)]) :
    BettinChandee.eC (((m0 * h : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) *
      psiHat r ((h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ)) =
    ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ := by
  set d := nGcd n₁ n₂
  set d₁ := nSmooth n₁ n₂
  set ν₁' := nPrime1 n₁ n₂
  set ν₂ := nRed2 n₁ n₂
  have hd : 1 ≤ d := nGcd_pos hn1
  have hd₁ : 1 ≤ d₁ := nSmooth_pos hn1
  have hν₁' : 1 ≤ ν₁' := nPrime1_pos hn1
  have hν₂ : 1 ≤ ν₂ := nRed2_pos hn2
  have hcop_nu1_dd1 : Nat.Coprime ν₁' (d * d₁) :=
    (nPrime1_coprime_nGcd hn1).mul_right (nPrime1_coprime_nSmooth hn1)
  have hcop_nu1_nu2 : Nat.Coprime ν₁' ν₂ := nPrime1_coprime_nRed2 hn1
  have hn1_eq : n₁ = d * d₁ * ν₁' := n1_eq_decomp hn1
  have hn2_eq : n₂ = d * ν₂ := n2_eq_decomp
  have hcop_q1 : Nat.Coprime q₁ (d * d₁ * ν₁' * ν₂) := by
    have h1 : Nat.Coprime q₁ (d * d₁ * ν₁') := by rw [← hn1_eq]; exact hc11.symm
    have h2 : Nat.Coprime q₁ ν₂ :=
      (by rw [← hn2_eq]; exact hc21.symm : Nat.Coprime q₁ (d * ν₂)).coprime_mul_left_right
    exact h1.mul_right h2
  have hcop_q2 : Nat.Coprime q₂ (d * d₁ * ν₁' * ν₂) := by
    have h1 : Nat.Coprime q₂ (d * d₁ * ν₁') := by rw [← hn1_eq]; exact hc12.symm
    have h2 : Nat.Coprime q₂ ν₂ :=
      (by rw [← hn2_eq]; exact hc22.symm : Nat.Coprime q₂ (d * ν₂)).coprime_mul_left_right
    exact h1.mul_right h2
  have hm1' : m0 * ((d * d₁ * ν₁' : ℕ) : ℤ) ≡ a [ZMOD (q₁ : ℤ)] := by rwa [← hn1_eq]
  have hm2' : m0 * ((d * ν₂ : ℕ) : ℤ) ≡ a [ZMOD (q₂ : ℤ)] := by rwa [← hn2_eq]
  have hrec := eC_crt_reciprocity h hq1 hq2 hq12 hd hd₁ hν₁' hν₂
    hcop_nu1_dd1 hcop_nu1_nu2 hcop_q1 hcop_q2 hm1' hm2'
  have hcomm : (((m0 * h : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
      (((h : ℤ) * m0 : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) := by push_cast; ring
  rw [hcomm, hrec, psiHat_eq_integral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold wErr1Phase
  have harg : -((h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ)) * t =
      -(t * (h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ)) := by ring
  rw [harg]
  change _ = (psiBump r t : ℂ) *
    (BettinChandee.eC (((a * h : ℤ) : ℝ) / ((d * d₁ * ν₁' * q₁ * q₂ : ℕ) : ℝ)) *
     BettinChandee.eC (-(t * (h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ))) *
     BettinChandee.eC (-(((a * h : ℤ) * (BettinChandee.invVal (ν₁' * q₁ * q₂) (d * d₁) : ℤ) : ℤ) : ℝ) /
       ((d * d₁ : ℕ) : ℝ)) *
     BettinChandee.eC ((((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * h *
       (BettinChandee.invVal (d * d₁ * ν₂ * q₁) (ν₁' * q₂) : ℤ) : ℤ) : ℝ)) /
       ((ν₁' * q₂ : ℕ) : ℝ)))
  ring

private noncomputable def dispWErr1 (r : ℕ) (M N Q D : ℝ) (H : ℕ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      (c q₁ * starRingEnd ℂ (c q₂)) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
            (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂

private lemma continuous_psiBump_wErr1Phase {r : ℕ} (hr : 1 ≤ r) (M : ℝ) (a h : ℤ)
    (q₁ q₂ n₁ n₂ : ℕ) :
    Continuous (fun t : ℝ => (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂) := by
  have h1 : Continuous (fun t : ℝ => (psiBump r t : ℂ)) :=
    Complex.continuous_ofReal.comp (psiBump_continuous hr)
  have h2 : Continuous (fun t : ℝ => BettinChandee.eC (-(t * (h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ)))) := by
    unfold BettinChandee.eC
    fun_prop
  unfold wErr1Phase
  exact h1.mul (((continuous_const.mul h2).mul continuous_const).mul continuous_const)

private lemma sum_mul_intervalIntegral {ι : Type*} (s : Finset ι)
    (g : ι → ℂ) (F : ι → ℝ → ℂ) (u v : ℝ)
    (hcont : ∀ i ∈ s, Continuous (F i)) :
    ∑ i ∈ s, g i * ∫ t in u..v, F i t =
      ∫ t in u..v, ∑ i ∈ s, g i * F i t := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro i hi
    exact (continuous_const.mul (hcont i hi)).intervalIntegrable u v

private lemma dispWErr1_eq_integral {r : ℕ} (hr : 1 ≤ r) (M N Q D : ℝ) (H : ℕ) (a : ℤ)
    (c β : ℕ → ℂ) :
    dispWErr1 r M N Q D H a c β =
      (M : ℂ) * ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        (psiBump r t : ℂ) * wErr1Core M N Q D H a t c β := by
  have h1 : ∀ q₁ q₂ n₁ n₂ : ℕ,
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ := by
    intro q₁ q₂ n₁ n₂
    rw [intervalIntegral.integral_finsetSum]
    intro h _
    exact (continuous_psiBump_wErr1Phase hr M a h q₁ q₂ n₁ n₂).intervalIntegrable _ _
  have hc1 : ∀ q₁ q₂ n₁ n₂ : ℕ, Continuous (fun t : ℝ =>
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ q₂ n₁ n₂ =>
    continuous_finsetSum _ fun h _ => continuous_psiBump_wErr1Phase hr M a h q₁ q₂ n₁ n₂
  have h2 : ∀ q₁ q₂ n₁ : ℕ,
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ := by
    intro q₁ q₂ n₁
    simp_rw [h1]
    exact sum_mul_intervalIntegral _ _ _ _ _ fun n₂ _ => hc1 q₁ q₂ n₁ n₂
  have hc2 : ∀ q₁ q₂ n₁ : ℕ, Continuous (fun t : ℝ =>
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
        Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
        (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ q₂ n₁ =>
    continuous_finsetSum _ fun n₂ _ => continuous_const.mul (hc1 q₁ q₂ n₁ n₂)
  have h3 : ∀ q₁ q₂ : ℕ,
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
            (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ := by
    intro q₁ q₂
    simp_rw [h2]
    rw [intervalIntegral.integral_finsetSum]
    intro n₁ _
    exact (hc2 q₁ q₂ n₁).intervalIntegrable _ _
  have hc3 : ∀ q₁ q₂ : ℕ, Continuous (fun t : ℝ =>
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
          Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
          (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ q₂ =>
    continuous_finsetSum _ fun n₁ _ => hc2 q₁ q₂ n₁
  have h4 : ∀ q₁ : ℕ,
      ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ)) *
        ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ =
      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
          ((c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ)) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ :=
    fun q₁ => sum_mul_intervalIntegral _ _ _ _ _ fun q₂ _ => hc3 q₁ q₂
  have hc4 : ∀ q₁ : ℕ, Continuous (fun t : ℝ =>
      ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
            Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
            (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂) := fun q₁ =>
    continuous_finsetSum _ fun q₂ _ => continuous_const.mul (hc3 q₁ q₂)
  unfold dispWErr1
  have hfactorM :
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        (c q₁ * starRingEnd ℂ (c q₂)) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ =
      (M : ℂ) * ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        ((c q₁ * starRingEnd ℂ (c q₂)) / (((q₁ * q₂ : ℕ) : ℝ) : ℂ)) *
        ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ := by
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
  unfold wErr1Core dyadic2 nGcd nSmooth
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

private lemma norm_dispWErr1_le {r : ℕ} (hr : 1 ≤ r) {M N Q D B_err1 : ℝ}
    (hM : 0 ≤ M) (_hB : 0 ≤ B_err1) (H : ℕ) (a : ℤ) {c β : ℕ → ℂ}
    (hErr1 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 5 / 2 → ‖wErr1Core M N Q D H a t c β‖ ≤ B_err1) :
    ‖dispWErr1 r M N Q D H a c β‖ ≤ 2 * M * B_err1 := by
  rw [dispWErr1_eq_integral hr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
  have hint : ‖∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (psiBump r t : ℂ) * wErr1Core M N Q D H a t c β‖ ≤ B_err1 * |(5 / 2 : ℝ) - 1 / 2| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiBump_nonneg r t)]
    calc
      psiBump r t * ‖wErr1Core M N Q D H a t c β‖
        ≤ 1 * B_err1 := mul_le_mul (psiBump_le_one r t) (hErr1 t ht.1.le ht.2) (norm_nonneg _)
          zero_le_one
      _ = B_err1 := one_mul B_err1
  have habs : |(5 / 2 : ℝ) - 1 / 2| = 2 := by norm_num
  rw [habs] at hint
  calc
    M * ‖∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ), (psiBump r t : ℂ) * wErr1Core M N Q D H a t c β‖
      ≤ M * (B_err1 * 2) := mul_le_mul_of_nonneg_left hint hM
    _ = 2 * M * B_err1 := by ring

private lemma norm_dispWOffGood_err2_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Q D : ℝ) (H : ℕ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → 1 ≤ M → 2 ≤ Q → 1 ≤ H → (∀ p, ‖c p‖ ≤ 1) →
      ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
          dispWErr1 r M N Q D H a c β‖ ≤
        C * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨Ctr, hCtr, htrunc⟩ := poisson_ap_truncated r hr
  refine ⟨4 * Ctr, by positivity, fun M N Q D H a c β hN hM hQ hH hc => ?_⟩
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) := by positivity
  have hdiff : dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
      dispWErr1 r M N Q D H a c β =
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) -
              ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) *
                ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                  ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                    (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂) := by
    unfold dispWOffGood dispMTGood dispWErr1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [mul_assoc (c q₁ * starRingEnd ℂ (c q₂)), mul_assoc (c q₁ * starRingEnd ℂ (c q₂)),
      ← mul_sub, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₂ _ => by ring
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂), _‖
      ≤ ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
          Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hq2Q : q₂ ∈ primeSet Q a := (Finset.mem_filter.mp hq₂).1
        have hne : q₁ ≠ q₂ := (Finset.mem_filter.mp hq₂).2
        have hp1 := primeSet_mem_props hQ hq₁
        have hp2 := primeSet_mem_props hQ hq2Q
        have hinner : ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) -
                ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) *
                  ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                    ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                      (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂)‖ ≤
            Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          have hterm : ∀ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
              ∀ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
                ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                    (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                    (psiBump r ((m : ℝ) / M) : ℂ)) -
                  ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) -
                  ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)) *
                    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                      ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                        (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂‖ ≤
                Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) := by
            intro n₁ hn₁ n₂ hn₂
            obtain ⟨hn1D, hc11, hc12⟩ := Finset.mem_filter.mp hn₁
            obtain ⟨hn2D, hc21, hc22, _, _⟩ := Finset.mem_filter.mp hn₂
            obtain ⟨m0, hm0⟩ := exists_crt_sol hp1.1 hp2.1 hne hc11 hc22 a
            have hm0_sol := (hm0 m0).mpr Int.ModEq.rfl
            have hfilt : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) =
                (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (m : ℤ) ≡ m0 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]) := by
              ext m; simp only [Finset.mem_filter]
              refine and_congr_right fun _ => ?_
              have hiff1 : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ↔
                  (m : ℤ) * (n₁ : ℤ) ≡ a [ZMOD (q₁ : ℤ)] := by
                rw [Nat.cast_mul]; exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm,
                  fun h => Int.modEq_iff_dvd.mp h.symm⟩
              have hiff2 : (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) ↔
                  (m : ℤ) * (n₂ : ℤ) ≡ a [ZMOD (q₂ : ℤ)] := by
                rw [Nat.cast_mul]; exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm,
                  fun h => Int.modEq_iff_dvd.mp h.symm⟩
              rw [hiff1, hiff2, hm0 (m : ℤ)]
            have hh_eq : ∀ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ),
                  (psiBump r t : ℂ) * wErr1Phase M a h t q₁ q₂ n₁ n₂ =
                BettinChandee.eC (((m0 * h : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) *
                  psiHat r ((h : ℝ) * M / ((q₁ * q₂ : ℕ) : ℝ)) := fun h _ =>
              (eC_mul_psiHat_eq_integral hp1.1 hp2.1 hne (dyadic2_pos (by linarith) hn1D)
                (dyadic2_pos (by linarith) hn2D) hc11 hc12 hc21 hc22 hm0_sol.1 hm0_sol.2).symm
            rw [hfilt, Finset.sum_congr rfl hh_eq]
            have htr := htrunc (q₁ * q₂) m0 M H (Nat.mul_pos hp1.1.pos hp2.1.pos) hM hH
            have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ 4 * Q ^ 2 := by
              rw [Nat.cast_mul]; nlinarith [hp1.2.2.2.2.2.1, hp2.2.2.2.2.2.1]
            have hpow : (((q₁ * q₂ : ℕ) : ℝ) / (M * (H : ℝ))) ^ (r - 1) ≤
                (4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1) :=
              pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right hq12_le (by positivity)) _
            exact htr.trans (mul_le_mul_of_nonneg_left hpow hCtr.le)
          calc
            _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
                  Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                  (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
                  ‖β n₁‖ * ‖β n₂‖ * (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
                rw [norm_mul, norm_mul, Complex.norm_conj]
                exact mul_le_mul_of_nonneg_left (hterm n₁ hn₁ n₂ hn₂) (by positivity)
            _ ≤ ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
                  ‖β n₁‖ * ‖β n₂‖ * (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by
                refine (Finset.sum_le_sum fun n₁ _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset (fun n₂ : ℕ =>
                      Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                      (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D) (dyadic2 N))
                    fun _ _ _ => by positivity).trans ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂)
                    (dyadic2 N))
                  fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
            _ = Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
                rw [sq (∑ n ∈ dyadic2 N, ‖β n‖), Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₂ _ => by ring
        rw [norm_mul]
        exact (mul_le_mul (norm_c_mul_conj_le_one hc q₁ q₂) hinner (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    _ ≤ ∑ _q₁ ∈ primeSet Q a, ∑ _q₂ ∈ primeSet Q a,
          Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 :=
        Finset.sum_le_sum fun q₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
            fun _ _ _ => by positivity
    _ = ((primeSet Q a).card : ℝ) * (((primeSet Q a).card : ℝ) *
          (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((2 * Q) *
          (Ctr * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) :=
        mul_le_mul (primeSet_card_le hQ a)
          (mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity))
          (by positivity) (by positivity)
    _ = (4 * Ctr) * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) *
          (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring

private lemma poisson_ap_noErr1_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (r0 : ℤ) (M : ℝ),
      1 ≤ q → 1 ≤ M →
      ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => ((m : ℤ) ≡ r0 [ZMOD (q : ℤ)])),
          (psiBump r ((m : ℝ) / M) : ℂ)) -
        ((3 : ℂ) / 2) * ((M : ℂ) / (q : ℂ))‖ ≤ C * (((q : ℝ) / M) ^ (r - 1)) := by
  obtain ⟨Ctr, hCtr, htrunc⟩ := poisson_ap_truncated r hr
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
    have hdec := norm_psiHat_decay (by omega : 1 ≤ r) hξ0
    have habs_ξ : |(h : ℝ) * M / (q : ℝ)| = M / (q : ℝ) := by
      rw [abs_div, abs_mul, habsh, one_mul, abs_of_pos hMpos, abs_of_pos hqpos]
    rw [habs_ξ] at hdec
    rw [norm_mul, norm_mul, BettinChandee.norm_eC, one_mul, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hMpos]
    have hrat : (2 * (r : ℝ)) / (Real.pi * (M / (q : ℝ))) =
        (2 * (r : ℝ) / Real.pi) * ((q : ℝ) / M) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hMpos.ne', hqpos.ne']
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

private lemma norm_dispWOffGood_noErr1_le (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      1 ≤ M → 2 ≤ Q → (∀ p, ‖c p‖ ≤ 1) →
      ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β‖ ≤
        C * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  obtain ⟨C0, hC0, hpois⟩ := poisson_ap_noErr1_bound r hr
  refine ⟨4 * C0, by positivity, fun M N Q D a c β hM hQ hc => ?_⟩
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) := by positivity
  have hdiff : dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β =
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
        (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
            β n₁ * starRingEnd ℂ (β n₂) *
            ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                (psiBump r ((m : ℝ) / M) : ℂ)) -
              ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) := by
    unfold dispWOffGood dispMTGood
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [mul_assoc (c q₁ * starRingEnd ℂ (c q₂)), ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n₂ _ => by ring
  rw [hdiff]
  calc
    ‖∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂), _‖
      ≤ ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
          C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_)
        have hq2Q : q₂ ∈ primeSet Q a := (Finset.mem_filter.mp hq₂).1
        have hne : q₁ ≠ q₂ := (Finset.mem_filter.mp hq₂).2
        have hp1 := primeSet_mem_props hQ hq₁
        have hp2 := primeSet_mem_props hQ hq2Q
        have hinner : ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
              Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
              (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
              β n₁ * starRingEnd ℂ (β n₂) *
              ((∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  (psiBump r ((m : ℝ) / M) : ℂ)) -
                ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ)))‖ ≤
            C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
          have hterm : ∀ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
              ∀ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
                Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
                ‖(∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                    (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                    (psiBump r ((m : ℝ) / M) : ℂ)) -
                  ((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))‖ ≤
                C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) := by
            intro n₁ hn₁ n₂ hn₂
            obtain ⟨_, hc11, _⟩ := Finset.mem_filter.mp hn₁
            obtain ⟨_, _, hc22, _, _⟩ := Finset.mem_filter.mp hn₂
            obtain ⟨m0, hm0⟩ := exists_crt_sol hp1.1 hp2.1 hne hc11 hc22 a
            have hfilt : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) =
                (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (m : ℤ) ≡ m0 [ZMOD ((q₁ * q₂ : ℕ) : ℤ)]) := by
              ext m; simp only [Finset.mem_filter]
              refine and_congr_right fun _ => ?_
              have hiff1 : (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ↔
                  (m : ℤ) * (n₁ : ℤ) ≡ a [ZMOD (q₁ : ℤ)] := by
                rw [Nat.cast_mul]; exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm,
                  fun h => Int.modEq_iff_dvd.mp h.symm⟩
              have hiff2 : (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a) ↔
                  (m : ℤ) * (n₂ : ℤ) ≡ a [ZMOD (q₂ : ℤ)] := by
                rw [Nat.cast_mul]; exact ⟨fun h => (Int.modEq_iff_dvd.mpr h).symm,
                  fun h => Int.modEq_iff_dvd.mp h.symm⟩
              rw [hiff1, hiff2, hm0 (m : ℤ)]
            rw [hfilt]
            have hbd := hpois (q₁ * q₂) m0 M (Nat.mul_pos hp1.1.pos hp2.1.pos) hM
            have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ 4 * Q ^ 2 := by
              rw [Nat.cast_mul]; nlinarith [hp1.2.2.2.2.2.1, hp2.2.2.2.2.2.1]
            have hpow : (((q₁ * q₂ : ℕ) : ℝ) / M) ^ (r - 1) ≤ (4 * Q ^ 2 / M) ^ (r - 1) :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hq12_le (by linarith)) _
            exact hbd.trans (mul_le_mul_of_nonneg_left hpow hC0.le)
          calc
            _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂),
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ =>
                  Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                  (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D),
                  ‖β n₁‖ * ‖β n₂‖ * (C0 * ((4 * Q ^ 2 / M) ^ (r - 1))) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
                rw [norm_mul, norm_mul, Complex.norm_conj]
                exact mul_le_mul_of_nonneg_left (hterm n₁ hn₁ n₂ hn₂) (by positivity)
            _ ≤ ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
                  ‖β n₁‖ * ‖β n₂‖ * (C0 * ((4 * Q ^ 2 / M) ^ (r - 1))) := by
                refine (Finset.sum_le_sum fun n₁ _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset (fun n₂ : ℕ =>
                      Nat.Coprime n₂ q₁ ∧ Nat.Coprime n₂ q₂ ∧
                      (nGcd n₁ n₂ : ℝ) ≤ D ∧ (nSmooth n₁ n₂ : ℝ) ≤ D) (dyadic2 N))
                    fun _ _ _ => by positivity).trans ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ q₁ ∧ Nat.Coprime n₁ q₂)
                    (dyadic2 N))
                  fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
            _ = C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
                rw [sq (∑ n ∈ dyadic2 N, ‖β n‖), Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₂ _ => by ring
        rw [norm_mul]
        exact (mul_le_mul (norm_c_mul_conj_le_one hc q₁ q₂) hinner (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    _ ≤ ∑ _q₁ ∈ primeSet Q a, ∑ _q₂ ∈ primeSet Q a,
          C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 :=
        Finset.sum_le_sum fun q₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun q₂ : ℕ => q₁ ≠ q₂) (primeSet Q a))
            fun _ _ _ => by positivity
    _ = ((primeSet Q a).card : ℝ) * (((primeSet Q a).card : ℝ) *
          (C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((2 * Q) * (C0 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2)) :=
        mul_le_mul (primeSet_card_le hQ a)
          (mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity))
          (by positivity) (by positivity)
    _ = (4 * C0) * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring

private lemma dispersion_common_bound (k r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M N x Q D : ℝ) (a : ℤ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → Q ≤ M → 1 ≤ D → D < N →
      (a.natAbs : ℝ) ≤ x / 12 →
      (∀ p : ℕ, ‖c p‖ ≤ 1) →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ‖dispWDiag r M N Q a c β‖ + 2 * ‖dispVDiag r M N Q a c β‖ +
          ‖dispUDiag r M N Q a c β‖ + ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖ +
          2 * ‖dispVOff r M N Q a c β - dispMT M N Q a c β‖ +
          ‖dispWOffBad r M N Q D a c β‖ + ‖dispMTBad M N Q D a c β‖ ≤
        C * (M * N * (Real.log (2 * x)) ^ (2 * 2 ^ k + 2 ^ (2 * k) + 3) +
             M * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k + 2 ^ (2 * k) + 3) / Q +
             Q * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k + 2 ^ (2 * k) + 3) +
             M * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k + 2 ^ (2 * k) + 3) / Real.sqrt D) := by
  obtain ⟨C1, hC1, hβ1⟩ := sum_beta_norm_le k
  obtain ⟨C2, hC2, hβ2⟩ := sum_beta_norm_sq_le k
  obtain ⟨Cg, hCg, hgcd⟩ := sum_beta_bad_gcd k
  obtain ⟨Cs, hCs, hsm⟩ := sum_beta_bad_smooth k
  obtain ⟨Cu, hCu, hUoff⟩ := norm_dispUOff_sub_MT_le r hr
  obtain ⟨Cv, hCv, hVoff⟩ := norm_dispVOff_sub_MT_le r hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K1 : ℝ := 42 * C2
  let K2 : ℝ := (138 + 144 / Real.log 2) * C1 ^ 2
  let K3 : ℝ := (Cu + 2 * Cv + 8 / Real.log 2) * C1 ^ 2
  let K4 : ℝ := (48 / (Real.log 2) ^ 2 + 24) * (Cg + Cs)
  let C : ℝ := max (max K1 K2) (max K3 K4)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < K1)
    ((le_max_left K1 K2).trans (le_max_left _ _))
  refine ⟨C, hCpos, fun M N x Q D a c β hN hNM hx_lo hx_hi hNQ hQM hD1 hDN ha_le hc hβ => ?_⟩
  set L : ℝ := Real.log (2 * x)
  let κ : ℕ := 2 * 2 ^ k + 2 ^ (2 * k) + 3
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have h22k_pos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by norm_num)
  have hL1 : 1 ≤ L := one_le_log_two_x hN hNM hx_lo
  have hLpow : ∀ j : ℕ, j ≤ κ → L ^ j ≤ L ^ κ := fun j hj => pow_le_pow_right₀ hL1 hj
  have hM1 : 1 ≤ M := by linarith
  have hQ2 : 2 ≤ Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hS1 : ∑ n ∈ dyadic2 N, ‖β n‖ ≤ C1 * N * L ^ (2 ^ k) := hβ1 M N x β hN hNM hx_lo hβ
  have hS1_sq : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k) := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hS1 2
    have h2 : (C1 * N * L ^ (2 ^ k)) ^ 2 = C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
    linarith only [h1, h2]
  have hS1_sq_K : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * L ^ κ :=
    hS1_sq.trans (mul_le_mul_of_nonneg_left (hLpow (2 * 2 ^ k) (by dsimp [κ]; omega)) (by positivity))
  have hS1_sq_L : L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * L ^ κ := by
    have h1 : L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k + 1) := by
      calc L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2
          ≤ L * (C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k)) :=
            mul_le_mul_of_nonneg_left hS1_sq (by linarith)
        _ = C1 ^ 2 * N ^ 2 * (L ^ (2 * 2 ^ k) * L) := by ring
        _ = C1 ^ 2 * N ^ 2 * L ^ (2 * 2 ^ k + 1) := by rw [← pow_succ]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hLpow (2 * 2 ^ k + 1) (by dsimp [κ]; omega)) (by positivity))
  have hS2_K : ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2 ≤ C2 * N * L ^ κ :=
    (hβ2 M N x β hN hNM hx_lo hβ).trans
      (mul_le_mul_of_nonneg_left (hLpow (2 ^ (2 * k)) (by dsimp [κ]; omega)) (by positivity))
  set Bg : ℝ := ∑ n₁ ∈ dyadic2 N,
    ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => D < (nGcd n₁ n₂ : ℝ)), ‖β n₁‖ * ‖β n₂‖
  set Bs : ℝ := ∑ n₁ ∈ dyadic2 N,
    ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ)),
      ‖β n₁‖ * ‖β n₂‖
  have hBg_bd : Bg ≤ Cg * N ^ 2 * L ^ (2 * 2 ^ k + 2 ^ (2 * k) + 1) / Real.sqrt D :=
    hgcd M N x D β hN hNM hx_lo hD1 hDN hβ
  have hBs_bd : Bs ≤ Cs * N ^ 2 * L ^ (2 * 2 ^ k) / Real.sqrt D :=
    hsm M N x D β hN hNM hx_lo hD1 hDN hβ
  have hBg_L2 : L ^ 2 * Bg ≤ Cg * N ^ 2 * L ^ κ / Real.sqrt D := by
    calc
      L ^ 2 * Bg ≤ L ^ 2 * (Cg * N ^ 2 * L ^ (2 * 2 ^ k + 2 ^ (2 * k) + 1) / Real.sqrt D) :=
        mul_le_mul_of_nonneg_left hBg_bd (sq_nonneg _)
      _ = Cg * N ^ 2 * (L ^ (2 * 2 ^ k + 2 ^ (2 * k) + 1) * L ^ 2) / Real.sqrt D := by ring
      _ = Cg * N ^ 2 * L ^ κ / Real.sqrt D := by rw [← pow_add]
  have hBs_L2 : L ^ 2 * Bs ≤ Cs * N ^ 2 * L ^ κ / Real.sqrt D := by
    calc
      L ^ 2 * Bs ≤ L ^ 2 * (Cs * N ^ 2 * L ^ (2 * 2 ^ k) / Real.sqrt D) :=
        mul_le_mul_of_nonneg_left hBs_bd (sq_nonneg _)
      _ = Cs * N ^ 2 * (L ^ (2 * 2 ^ k) * L ^ 2) / Real.sqrt D := by ring
      _ = Cs * N ^ 2 * L ^ (2 * 2 ^ k + 2) / Real.sqrt D := by rw [← pow_add]
      _ ≤ Cs * N ^ 2 * L ^ κ / Real.sqrt D :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hLpow (2 * 2 ^ k + 2) (by dsimp [κ]; omega)) (by positivity))
          (Real.sqrt_nonneg D)
  have hBg_K : Bg ≤ Cg * N ^ 2 * L ^ κ / Real.sqrt D :=
    hBg_bd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hLpow (2 * 2 ^ k + 2 ^ (2 * k) + 1) (by dsimp [κ]; omega))
        (by positivity)) (Real.sqrt_nonneg D))
  have hBs_K : Bs ≤ Cs * N ^ 2 * L ^ κ / Real.sqrt D :=
    hBs_bd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hLpow (2 * 2 ^ k) (by dsimp [κ]; omega)) (by positivity))
      (Real.sqrt_nonneg D))
  have hWD := (norm_dispWDiag_le hr hN hNQ hQM a hc).trans
    (mul_le_mul_of_nonneg_left hS2_K (by positivity))
  have hVD := (norm_dispVDiag_le hr hQ2 hQM a hc).trans
    (mul_le_mul_of_nonneg_left hS1_sq_K (by positivity))
  have hUD := (norm_dispUDiag_le r hM1 hQ2 a hc).trans
    (mul_le_mul_of_nonneg_left hS1_sq_K (by positivity))
  have hUO : ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖ ≤ Cu * C1 ^ 2 * Q * N ^ 2 * L ^ κ := by
    calc ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖
        ≤ Cu * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := hUoff M N Q a c β hM1 hQ2 hc
      _ ≤ Cu * (C1 ^ 2 * N ^ 2 * L ^ κ) := mul_le_mul_of_nonneg_left hS1_sq_K hCu.le
      _ ≤ (Cu * (C1 ^ 2 * N ^ 2 * L ^ κ)) * Q := le_mul_of_one_le_right (by positivity) hQ1
      _ = Cu * C1 ^ 2 * Q * N ^ 2 * L ^ κ := by ring
  have hVO : ‖dispVOff r M N Q a c β - dispMT M N Q a c β‖ ≤ Cv * C1 ^ 2 * Q * N ^ 2 * L ^ κ := by
    calc ‖dispVOff r M N Q a c β - dispMT M N Q a c β‖
        ≤ Cv * Q * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := hVoff M N Q a c β hM1 hQ2 hc
      _ ≤ Cv * Q * (C1 ^ 2 * N ^ 2 * L ^ κ) := mul_le_mul_of_nonneg_left hS1_sq_K (by positivity)
      _ = Cv * C1 ^ 2 * Q * N ^ 2 * L ^ κ := by ring
  have hWB : ‖dispWOffBad r M N Q D a c β‖ ≤
      (96 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) +
      (8 / Real.log 2) * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) +
      (48 / (Real.log 2) ^ 2) * (Cg + Cs) * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
    have h0 := norm_dispWOffBad_le hr hN hNM hx_lo hx_hi hQ2 ha_le hc (D := D) (β := β)
    have h1 : (8 / Real.log 2) * (12 * M / Q + Q) * L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤
        (96 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) +
        (8 / Real.log 2) * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) := by
      have ha : (8 / Real.log 2) * (12 * M / Q + Q) * L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 =
          ((8 / Real.log 2) * (12 * M / Q + Q)) * (L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by ring
      rw [ha]
      calc _ ≤ ((8 / Real.log 2) * (12 * M / Q + Q)) * (C1 ^ 2 * N ^ 2 * L ^ κ) :=
            mul_le_mul_of_nonneg_left hS1_sq_L (by positivity)
        _ = (96 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) +
            (8 / Real.log 2) * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) := by ring
    have h2 : (48 / (Real.log 2) ^ 2) * M * L ^ 2 * Bg ≤
        (48 / (Real.log 2) ^ 2) * Cg * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
      have ha : (48 / (Real.log 2) ^ 2) * M * L ^ 2 * Bg =
          ((48 / (Real.log 2) ^ 2) * M) * (L ^ 2 * Bg) := by ring
      rw [ha]
      calc _ ≤ ((48 / (Real.log 2) ^ 2) * M) * (Cg * N ^ 2 * L ^ κ / Real.sqrt D) :=
            mul_le_mul_of_nonneg_left hBg_L2 (by positivity)
        _ = (48 / (Real.log 2) ^ 2) * Cg * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
    have h3 : (48 / (Real.log 2) ^ 2) * M * L ^ 2 * Bs ≤
        (48 / (Real.log 2) ^ 2) * Cs * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
      have ha : (48 / (Real.log 2) ^ 2) * M * L ^ 2 * Bs =
          ((48 / (Real.log 2) ^ 2) * M) * (L ^ 2 * Bs) := by ring
      rw [ha]
      calc _ ≤ ((48 / (Real.log 2) ^ 2) * M) * (Cs * N ^ 2 * L ^ κ / Real.sqrt D) :=
            mul_le_mul_of_nonneg_left hBs_L2 (by positivity)
        _ = (48 / (Real.log 2) ^ 2) * Cs * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
    have hsum23 : (48 / (Real.log 2) ^ 2) * Cg * (M * N ^ 2 * L ^ κ / Real.sqrt D) +
        (48 / (Real.log 2) ^ 2) * Cs * (M * N ^ 2 * L ^ κ / Real.sqrt D) =
        (48 / (Real.log 2) ^ 2) * (Cg + Cs) * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
    linarith [h0, h1, h2, h3, hsum23]
  have hMB : ‖dispMTBad M N Q D a c β‖ ≤
      (48 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) +
      24 * (Cg + Cs) * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
    have h0 := norm_dispMTBad_le hN hNM hx_lo hQ2 hc (D := D) (a := a) (β := β)
    have h1 : (48 / Real.log 2) * (M / Q) * L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤
        (48 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) := by
      have ha : (48 / Real.log 2) * (M / Q) * L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 =
          ((48 / Real.log 2) * (M / Q)) * (L * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by ring
      rw [ha]
      calc _ ≤ ((48 / Real.log 2) * (M / Q)) * (C1 ^ 2 * N ^ 2 * L ^ κ) :=
            mul_le_mul_of_nonneg_left hS1_sq_L (by positivity)
        _ = (48 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) := by ring
    have h2 : 24 * M * Bg ≤ 24 * Cg * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
      calc 24 * M * Bg ≤ (24 * M) * (Cg * N ^ 2 * L ^ κ / Real.sqrt D) :=
            mul_le_mul_of_nonneg_left hBg_K (by positivity)
        _ = 24 * Cg * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
    have h3 : 24 * M * Bs ≤ 24 * Cs * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
      calc 24 * M * Bs ≤ (24 * M) * (Cs * N ^ 2 * L ^ κ / Real.sqrt D) :=
            mul_le_mul_of_nonneg_left hBs_K (by positivity)
        _ = 24 * Cs * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
    have hsum23 : 24 * Cg * (M * N ^ 2 * L ^ κ / Real.sqrt D) +
        24 * Cs * (M * N ^ 2 * L ^ κ / Real.sqrt D) =
        24 * (Cg + Cs) * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by ring
    linarith [h0, h1, h2, h3, hsum23]
  have hT1_nn : 0 ≤ M * N * L ^ κ := by positivity
  have hT2_nn : 0 ≤ M * N ^ 2 * L ^ κ / Q := by positivity
  have hT3_nn : 0 ≤ Q * N ^ 2 * L ^ κ := by positivity
  have hT4_nn : 0 ≤ M * N ^ 2 * L ^ κ / Real.sqrt D := by positivity
  have hK1_le : K1 ≤ C := (le_max_left K1 K2).trans (le_max_left _ _)
  have hK2_le : K2 ≤ C := (le_max_right K1 K2).trans (le_max_left _ _)
  have hK3_le : K3 ≤ C := (le_max_left K3 K4).trans (le_max_right _ _)
  have hK4_le : K4 ≤ C := (le_max_right K3 K4).trans (le_max_right _ _)
  have h1 : K1 * (M * N * L ^ κ) ≤ C * (M * N * L ^ κ) :=
    mul_le_mul_of_nonneg_right hK1_le hT1_nn
  have h2 : K2 * (M * N ^ 2 * L ^ κ / Q) ≤ C * (M * N ^ 2 * L ^ κ / Q) :=
    mul_le_mul_of_nonneg_right hK2_le hT2_nn
  have h3 : K3 * (Q * N ^ 2 * L ^ κ) ≤ C * (Q * N ^ 2 * L ^ κ) :=
    mul_le_mul_of_nonneg_right hK3_le hT3_nn
  have h4 : K4 * (M * N ^ 2 * L ^ κ / Real.sqrt D) ≤ C * (M * N ^ 2 * L ^ κ / Real.sqrt D) :=
    mul_le_mul_of_nonneg_right hK4_le hT4_nn
  have hsum_id :
      42 * M * (C2 * N * L ^ κ) +
      2 * (42 * (M / Q) * (C1 ^ 2 * N ^ 2 * L ^ κ)) +
      54 * (M / Q) * (C1 ^ 2 * N ^ 2 * L ^ κ) +
      Cu * C1 ^ 2 * Q * N ^ 2 * L ^ κ +
      2 * (Cv * C1 ^ 2 * Q * N ^ 2 * L ^ κ) +
      ((96 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) +
       (8 / Real.log 2) * C1 ^ 2 * (Q * N ^ 2 * L ^ κ) +
       (48 / (Real.log 2) ^ 2) * (Cg + Cs) * (M * N ^ 2 * L ^ κ / Real.sqrt D)) +
      ((48 / Real.log 2) * C1 ^ 2 * (M * N ^ 2 * L ^ κ / Q) +
       24 * (Cg + Cs) * (M * N ^ 2 * L ^ κ / Real.sqrt D)) =
      K1 * (M * N * L ^ κ) + K2 * (M * N ^ 2 * L ^ κ / Q) +
      K3 * (Q * N ^ 2 * L ^ κ) + K4 * (M * N ^ 2 * L ^ κ / Real.sqrt D) := by
    dsimp [K1, K2, K3, K4]; ring
  linarith [hWD, hVD, hUD, hUO, hVO, hWB, hMB, h1, h2, h3, h4, hsum_id]

theorem deltaPrime_sq_le_dispersion (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D B_err1 : ℝ) (H : ℕ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → Q ≤ M →
      1 ≤ D → D < N →
      1 ≤ H → 0 ≤ B_err1 →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (∀ (c : ℕ → ℂ) (t : ℝ), (∀ p : ℕ, ‖c p‖ ≤ 1) → 1 / 2 ≤ t → t ≤ 5 / 2 →
        ‖wErr1Core M N Q D H a t c β‖ ≤ B_err1) →
      (deltaPrime α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * (M * N * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) +
         2 * M * B_err1) := by
  have _ := hk
  obtain ⟨Ccom, hCcom, hcom⟩ := dispersion_common_bound k r hr
  obtain ⟨Cerr2, hCerr2, herr2⟩ := norm_dispWOffGood_err2_le r hr
  obtain ⟨C1, hC1, hβ1⟩ := sum_beta_norm_le k
  let κ : ℕ := 2 * 2 ^ k + 2 ^ (2 * k) + 3
  let C : ℝ := max Ccom (Cerr2 * C1 ^ 2)
  have hCpos : 0 < C := lt_of_lt_of_le hCcom (le_max_left _ _)
  refine ⟨C, κ, hCpos,
    fun M N x Q D B_err1 H a α β hN hNM hx_lo hx_hi hNQ hQM hD1 hDN hH hB ha1 ha_le hα hβ hErr1 => ?_⟩
  have _ := ha1
  have _ := hα
  have hM1 : 1 ≤ M := by linarith
  have hQ2 : 2 ≤ Q := by linarith
  have h22k_pos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by norm_num)
  obtain ⟨c, hc, hcs⟩ := deltaPrime_sq_le_re_disp (by omega : 1 ≤ r) hM1 a α β
  have hβ_tau : ∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k := fun n hn => hβ n hn
  have hre_le :
      (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re ≤
      ‖dispWDiag r M N Q a c β‖ + 2 * ‖dispVDiag r M N Q a c β‖ +
        ‖dispUDiag r M N Q a c β‖ + ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖ +
        2 * ‖dispVOff r M N Q a c β - dispMT M N Q a c β‖ +
        ‖dispWOffBad r M N Q D a c β‖ + ‖dispMTBad M N Q D a c β‖ +
        ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
          dispWErr1 r M N Q D H a c β‖ +
        ‖dispWErr1 r M N Q D H a c β‖ := by
    have halg : dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β =
        dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
        dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
        (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
        dispWOffBad r M N Q D a c β + (-(dispMTBad M N Q D a c β)) +
        (dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
          dispWErr1 r M N Q D H a c β) +
        dispWErr1 r M N Q D H a c β := by
      rw [dispW_eq_diag_add_off r hQ2, dispV_eq_diag_add_off r hQ2, dispU_eq_diag_add_off r,
        dispWOff_eq_good_add_bad r M N Q D, dispMT_eq_good_add_bad M N Q D]
      ring
    calc
      (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re
        ≤ ‖dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β‖ :=
          Complex.re_le_norm _
      _ = ‖dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
            dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
            (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
            dispWOffBad r M N Q D a c β + (-(dispMTBad M N Q D a c β)) +
            (dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
              dispWErr1 r M N Q D H a c β) +
            dispWErr1 r M N Q D H a c β‖ := by rw [halg]
      _ ≤ ‖dispWDiag r M N Q a c β‖ + ‖-(2 * dispVDiag r M N Q a c β)‖ +
            ‖dispUDiag r M N Q a c β‖ + ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖ +
            ‖-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))‖ +
            ‖dispWOffBad r M N Q D a c β‖ + ‖-(dispMTBad M N Q D a c β)‖ +
            ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
              dispWErr1 r M N Q D H a c β‖ +
            ‖dispWErr1 r M N Q D H a c β‖ := by
          have t1 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
              (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
              dispWOffBad r M N Q D a c β + (-(dispMTBad M N Q D a c β)) +
              (dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
                dispWErr1 r M N Q D H a c β))
            (dispWErr1 r M N Q D H a c β)
          have t2 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
              (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
              dispWOffBad r M N Q D a c β + (-(dispMTBad M N Q D a c β)))
            (dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
              dispWErr1 r M N Q D H a c β)
          have t3 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
              (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
              dispWOffBad r M N Q D a c β)
            (-(dispMTBad M N Q D a c β))
          have t4 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
              (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))))
            (dispWOffBad r M N Q D a c β)
          have t5 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β))
            (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β)))
          have t6 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β)
            (dispUOff r M N Q a c β - dispMT M N Q a c β)
          have t7 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)))
            (dispUDiag r M N Q a c β)
          have t8 := norm_add_le (dispWDiag r M N Q a c β) (-(2 * dispVDiag r M N Q a c β))
          linarith
      _ = _ := by
          simp only [norm_neg, norm_mul, Complex.norm_ofNat]
  have hcb := hcom M N x Q D a c β hN hNM hx_lo hx_hi hNQ hQM hD1 hDN ha_le hc hβ_tau
  have hL1 : 1 ≤ Real.log (2 * x) := one_le_log_two_x hN hNM hx_lo
  have hS1_sq_K : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hβ1 M N x β hN hNM hx_lo hβ_tau) 2
    have h2 : (C1 * N * (Real.log (2 * x)) ^ (2 ^ k)) ^ 2 =
        C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
    have h3 : (Real.log (2 * x)) ^ (2 * 2 ^ k) ≤ (Real.log (2 * x)) ^ κ :=
      pow_le_pow_right₀ hL1 (by dsimp [κ]; omega)
    exact h1.trans ((le_of_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have he2 : ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β -
      dispWErr1 r M N Q D H a c β‖ ≤
      (Cerr2 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
        ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by
    calc _ ≤ Cerr2 * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) *
            (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := herr2 M N Q D H a c β hN hM1 hQ2 hH hc
      _ ≤ Cerr2 * Q ^ 2 * ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) *
            (C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ) :=
          mul_le_mul_of_nonneg_left hS1_sq_K (by positivity)
      _ = (Cerr2 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
            ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by ring
  have he1 : ‖dispWErr1 r M N Q D H a c β‖ ≤ 2 * M * B_err1 :=
    norm_dispWErr1_le (by omega : 1 ≤ r) (by linarith) hB H a (fun t ht1 ht2 => hErr1 c t hc ht1 ht2)
  have hlog_nn : 0 ≤ Real.log (2 * x) := by linarith
  have hT14_nn : 0 ≤ M * N * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by positivity
  have hT5_nn : 0 ≤ N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
      ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1)) := by positivity
  have hC1_le : Ccom * (M * N * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) ≤
      C * (M * N * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hT14_nn
  have hC2_le : (Cerr2 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
      ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) ≤
      C * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
      ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hT5_nn
  have hbound : (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re ≤
      C * (M * N * (Real.log (2 * x)) ^ κ +
           M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
           Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
           M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
           N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
             ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) +
      2 * M * B_err1 := by
    have hmul_add : C * (M * N * (Real.log (2 * x)) ^ κ +
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
        Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) +
        C * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
          ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) =
        C * (M * N * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
            ((4 * Q ^ 2 / (M * (H : ℝ))) ^ (r - 1))) := by ring
    linarith [hre_le, hcb, he2, he1, hC1_le, hC2_le, hmul_add]
  exact hcs.trans (mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem deltaPrime_sq_le_dispersion_noErr1 (k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      N ≤ Q → Q ≤ M →
      1 ≤ D → D < N →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      (deltaPrime α β M N Q a) ^ 2 ≤
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ^ 2) *
        (C * (M * N * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
              Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
              M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
              N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
                ((4 * Q ^ 2 / M) ^ (r - 1)))) := by
  have _ := hk
  obtain ⟨Ccom, hCcom, hcom⟩ := dispersion_common_bound k r hr
  obtain ⟨Cerr0, hCerr0, herr0⟩ := norm_dispWOffGood_noErr1_le r hr
  obtain ⟨C1, hC1, hβ1⟩ := sum_beta_norm_le k
  let κ : ℕ := 2 * 2 ^ k + 2 ^ (2 * k) + 3
  let C : ℝ := max Ccom (Cerr0 * C1 ^ 2)
  have hCpos : 0 < C := lt_of_lt_of_le hCcom (le_max_left _ _)
  refine ⟨C, κ, hCpos,
    fun M N x Q D a α β hN hNM hx_lo hx_hi hNQ hQM hD1 hDN ha1 ha_le hα hβ => ?_⟩
  have _ := ha1
  have _ := hα
  have hM1 : 1 ≤ M := by linarith
  have hQ2 : 2 ≤ Q := by linarith
  have h22k_pos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow (2 * k) 2 (by norm_num)
  obtain ⟨c, hc, hcs⟩ := deltaPrime_sq_le_re_disp (by omega : 1 ≤ r) hM1 a α β
  have hβ_tau : ∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k := fun n hn => hβ n hn
  have hre_le :
      (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re ≤
      ‖dispWDiag r M N Q a c β‖ + 2 * ‖dispVDiag r M N Q a c β‖ +
        ‖dispUDiag r M N Q a c β‖ + ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖ +
        2 * ‖dispVOff r M N Q a c β - dispMT M N Q a c β‖ +
        ‖dispWOffBad r M N Q D a c β‖ + ‖dispMTBad M N Q D a c β‖ +
        ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β‖ := by
    have halg : dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β =
        dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
        dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
        (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
        dispWOffBad r M N Q D a c β + (-(dispMTBad M N Q D a c β)) +
        (dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β) := by
      rw [dispW_eq_diag_add_off r hQ2, dispV_eq_diag_add_off r hQ2, dispU_eq_diag_add_off r,
        dispWOff_eq_good_add_bad r M N Q D, dispMT_eq_good_add_bad M N Q D]
      ring
    calc
      (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re
        ≤ ‖dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β‖ :=
          Complex.re_le_norm _
      _ = ‖dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
            dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
            (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
            dispWOffBad r M N Q D a c β + (-(dispMTBad M N Q D a c β)) +
            (dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β)‖ := by rw [halg]
      _ ≤ ‖dispWDiag r M N Q a c β‖ + ‖-(2 * dispVDiag r M N Q a c β)‖ +
            ‖dispUDiag r M N Q a c β‖ + ‖dispUOff r M N Q a c β - dispMT M N Q a c β‖ +
            ‖-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))‖ +
            ‖dispWOffBad r M N Q D a c β‖ + ‖-(dispMTBad M N Q D a c β)‖ +
            ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β‖ := by
          have t2 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
              (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
              dispWOffBad r M N Q D a c β + (-(dispMTBad M N Q D a c β)))
            (dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β)
          have t3 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
              (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))) +
              dispWOffBad r M N Q D a c β)
            (-(dispMTBad M N Q D a c β))
          have t4 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β) +
              (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β))))
            (dispWOffBad r M N Q D a c β)
          have t5 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β + (dispUOff r M N Q a c β - dispMT M N Q a c β))
            (-(2 * (dispVOff r M N Q a c β - dispMT M N Q a c β)))
          have t6 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)) +
              dispUDiag r M N Q a c β)
            (dispUOff r M N Q a c β - dispMT M N Q a c β)
          have t7 := norm_add_le
            (dispWDiag r M N Q a c β + (-(2 * dispVDiag r M N Q a c β)))
            (dispUDiag r M N Q a c β)
          have t8 := norm_add_le (dispWDiag r M N Q a c β) (-(2 * dispVDiag r M N Q a c β))
          linarith
      _ = _ := by
          simp only [norm_neg, norm_mul, Complex.norm_ofNat]
  have hcb := hcom M N x Q D a c β hN hNM hx_lo hx_hi hNQ hQM hD1 hDN ha_le hc hβ_tau
  have hL1 : 1 ≤ Real.log (2 * x) := one_le_log_two_x hN hNM hx_lo
  have hS1_sq_K : (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 ≤ C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (hβ1 M N x β hN hNM hx_lo hβ_tau) 2
    have h2 : (C1 * N * (Real.log (2 * x)) ^ (2 ^ k)) ^ 2 =
        C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k) 2]
    have h3 : (Real.log (2 * x)) ^ (2 * 2 ^ k) ≤ (Real.log (2 * x)) ^ κ :=
      pow_le_pow_right₀ hL1 (by dsimp [κ]; omega)
    exact h1.trans ((le_of_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have he0 : ‖dispWOffGood r M N Q D a c β - dispMTGood M N Q D a c β‖ ≤
      (Cerr0 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
        ((4 * Q ^ 2 / M) ^ (r - 1))) := by
    calc _ ≤ Cerr0 * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 :=
            herr0 M N Q D a c β hM1 hQ2 hc
      _ ≤ Cerr0 * Q ^ 2 * ((4 * Q ^ 2 / M) ^ (r - 1)) *
            (C1 ^ 2 * N ^ 2 * (Real.log (2 * x)) ^ κ) :=
          mul_le_mul_of_nonneg_left hS1_sq_K (by positivity)
      _ = (Cerr0 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
            ((4 * Q ^ 2 / M) ^ (r - 1))) := by ring
  have hlog_nn : 0 ≤ Real.log (2 * x) := by linarith
  have hT14_nn : 0 ≤ M * N * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D := by positivity
  have hT5_nn : 0 ≤ N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1)) := by
    positivity
  have hC1_le : Ccom * (M * N * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) ≤
      C * (M * N * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
      Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
      M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hT14_nn
  have hC2_le : (Cerr0 * C1 ^ 2) * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
      ((4 * Q ^ 2 / M) ^ (r - 1))) ≤
      C * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1))) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hT5_nn
  have hbound : (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re ≤
      C * (M * N * (Real.log (2 * x)) ^ κ +
           M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
           Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
           M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
           N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ *
             ((4 * Q ^ 2 / M) ^ (r - 1))) := by
    have hmul_add : C * (M * N * (Real.log (2 * x)) ^ κ +
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
        Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
        M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D) +
        C * (N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1))) =
        C * (M * N * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Q +
          Q * N ^ 2 * (Real.log (2 * x)) ^ κ +
          M * N ^ 2 * (Real.log (2 * x)) ^ κ / Real.sqrt D +
          N ^ 2 * Q ^ 2 * (Real.log (2 * x)) ^ κ * ((4 * Q ^ 2 / M) ^ (r - 1))) := by ring
    linarith [hre_le, hcb, he0, hC1_le, hC2_le, hmul_add]
  exact hcs.trans (mul_le_mul_of_nonneg_left hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end FouvryRadziwill
