import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof2

/-! Prime counting in arithmetic progressions under GRH, via Abel summation
from `Conjectures.Goldbach.GrhProgressionError` and `ExplicitPsiSubTheta`. -/

namespace Conjectures.Goldbach.ExploreCentralWindowType2

open Finset Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- The Dirichlet GRH hypothesis matching `GrhProgressionError` and `Main.LFunction_eq_zero_re`. -/
def GrhHyp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h2
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma psi_sub_theta_ap_le (q a m : ℕ) (hm : 2 ≤ m) :
    0 ≤ (∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) -
        (∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
          Real.log (p : ℝ)) ∧
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) -
        (∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
          Real.log (p : ℝ)) ≤
        Real.log 4 * Real.sqrt (m : ℝ) + 2 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.log (m : ℝ) := by
  have hPrimeSum :
      (∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
        Real.log (p : ℝ)) =
      ∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
        ArithmeticFunction.vonMangoldt p := by
    apply Finset.sum_congr rfl
    intro p hp
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
  have hSub :
      (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q) ⊆
      (Finset.range (m + 1)).filter (fun k => k % q = a % q) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk'.1, hk'.2.2⟩
  have hSdiffEq :
      ((Finset.range (m + 1)).filter (fun k => k % q = a % q)) \
        ((Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q)) =
      (Finset.range (m + 1)).filter (fun k => ¬ k.Prime ∧ k % q = a % q) := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
    tauto
  have hDiff :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) -
      (∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
        Real.log (p : ℝ)) =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ k.Prime ∧ k % q = a % q),
        ArithmeticFunction.vonMangoldt k := by
    rw [hPrimeSum, ← Finset.sum_sdiff hSub, hSdiffEq]
    ring
  rw [hDiff]
  constructor
  · exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · have hAllSub :
        (Finset.range (m + 1)).filter (fun k => ¬ k.Prime ∧ k % q = a % q) ⊆
        (Finset.range (m + 1)).filter (fun k => ¬ k.Prime) := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk'.1, hk'.2.1⟩
    have hleAll := Finset.sum_le_sum_of_subset_of_nonneg (f := ArithmeticFunction.vonMangoldt)
      hAllSub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hPsiEq :
        (∑ k ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt k) =
        Chebyshev.psi (m : ℝ) := by
      rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev (m : ℝ),
        Nat.floor_natCast]
      have h0 : Finset.Icc 1 m ⊆ Finset.range (m + 1) := by
        intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      symm
      apply Finset.sum_subset h0
      intro k hk hnot
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hnot
      have hk0 : k = 0 := by omega
      simp [hk0]
    have hThetaEq :
        (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) =
        Chebyshev.theta (m : ℝ) := by
      rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev (m : ℝ),
        Nat.floor_natCast]
      have hSet : (Finset.range (m + 1)).filter Nat.Prime = (Finset.Icc 1 m).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hp1, hp2⟩
          exact ⟨⟨hp2.one_le, by omega⟩, hp2⟩
        · rintro ⟨⟨_, hp1⟩, hp2⟩
          exact ⟨by omega, hp2⟩
      rw [hSet]
      apply Finset.sum_congr rfl
      intro p hp
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    have hNonPrimeEq :
        (∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k) =
        Chebyshev.psi (m : ℝ) - Chebyshev.theta (m : ℝ) := by
      rw [← hPsiEq, ← hThetaEq]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Nat.Prime
        (fun k => ArithmeticFunction.vonMangoldt k)
      linarith
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact hleAll.trans (hNonPrimeEq.le.trans
      (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hmR).2)

private lemma psi_sub_theta_crude {q m : ℕ} (hq : 0 < q) (hm : 2 ≤ m) :
    Real.log 4 * Real.sqrt (m : ℝ) + 2 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.log (m : ℝ) ≤
      4 * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h2qm : (4 : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by nlinarith
  have hL : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) h2qm)
  have hLsq : Real.log (2 * (q : ℝ) * (m : ℝ)) ≤ (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
    nlinarith
  have h1Lsq : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := hL.trans hLsq
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hpow : (m : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have h1 : Real.log 4 * Real.sqrt (m : ℝ) ≤
      2 * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have h2 : 2 * (m : ℝ) ^ ((1 : ℝ) / 3) * Real.log (m : ℝ) ≤
      2 * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
    have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have hA : (m : ℝ) ^ ((1 : ℝ) / 3) * Real.log (m : ℝ) ≤
        Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 :=
      mul_le_mul hpow (hlogm_le.trans hLsq) hlm0 (Real.sqrt_nonneg _)
    linarith
  linarith

private lemma theta_ap_discrepancy (hGRH : GrhHyp) :
    ∃ K : ℝ, 0 < K ∧ ∀ q a m : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ m →
      |(∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
          Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          (q.totient : ℝ)| ≤
        K * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨2 * C + 8, by positivity, ?_⟩
  intro q a m hq hcop hm
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.totient_pos.mpr hq)
  have hinvφ : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hφge1
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogmono : Real.log (2 * (1 : ℝ) * (m : ℝ)) ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog0 : 0 ≤ Real.log (2 * (1 : ℝ) * (m : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hPsiAP := hGrh q a m hq hcop hm
  have hPsiAll0 := hGrh 1 1 m (by decide) (by decide) hm
  simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one] at hPsiAll0
  have hPsiAll :
      |(∑ k ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt k) - (m : ℝ)| ≤
        C * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
    refine hPsiAll0.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog0 hlogmono 2) (by positivity)
  have hDiffAP := psi_sub_theta_ap_le q a m hm
  have hDiffAll0 := psi_sub_theta_ap_le 1 1 m hm
  simp only [Nat.mod_one, and_true, Finset.filter_true] at hDiffAll0
  have hCrude := psi_sub_theta_crude hq hm
  let ψA := ∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k
  let θA := ∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
    Real.log (p : ℝ)
  let ψ1 := ∑ k ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt k
  let θ1 := ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ)
  have hEq :
      θA - θ1 / (q.totient : ℝ) =
        (ψA - (m : ℝ) / (q.totient : ℝ)) -
        (ψ1 - (m : ℝ)) / (q.totient : ℝ) -
        (ψA - θA) + (ψ1 - θ1) / (q.totient : ℝ) := by
    field_simp [hφpos.ne']
    ring
  have hB1 : |(ψ1 - (m : ℝ)) / (q.totient : ℝ)| ≤
      C * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
    rw [abs_div, abs_of_pos hφpos, div_eq_mul_inv]
    calc
      |ψ1 - (m : ℝ)| * (q.totient : ℝ)⁻¹ ≤ |ψ1 - (m : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left hinvφ (abs_nonneg _)
      _ = |ψ1 - (m : ℝ)| := mul_one _
      _ ≤ _ := hPsiAll
  have hB2 : |ψA - θA| ≤ 4 * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
    rw [abs_of_nonneg hDiffAP.1]
    exact hDiffAP.2.trans hCrude
  have hB3 : |(ψ1 - θ1) / (q.totient : ℝ)| ≤
      4 * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ))) ^ 2 := by
    rw [abs_div, abs_of_pos hφpos, abs_of_nonneg hDiffAll0.1, div_eq_mul_inv]
    calc
      (ψ1 - θ1) * (q.totient : ℝ)⁻¹ ≤ (ψ1 - θ1) * 1 :=
        mul_le_mul_of_nonneg_left hinvφ hDiffAll0.1
      _ = ψ1 - θ1 := mul_one _
      _ ≤ _ := hDiffAll0.2.trans hCrude
  change |θA - θ1 / (q.totient : ℝ)| ≤ _
  rw [hEq]
  have htri1 := abs_add_le
    ((ψA - (m : ℝ) / (q.totient : ℝ)) - (ψ1 - (m : ℝ)) / (q.totient : ℝ) - (ψA - θA))
    ((ψ1 - θ1) / (q.totient : ℝ))
  have htri2 := abs_sub
    ((ψA - (m : ℝ) / (q.totient : ℝ)) - (ψ1 - (m : ℝ)) / (q.totient : ℝ))
    (ψA - θA)
  have htri3 := abs_sub
    (ψA - (m : ℝ) / (q.totient : ℝ))
    ((ψ1 - (m : ℝ)) / (q.totient : ℝ))
  change |ψA - (m : ℝ) / (q.totient : ℝ)| ≤ _ at hPsiAP
  linarith

/-- Uniform GRH bound for primes in a reduced residue class on any interval `(L, U]` with `2 ≤ L ≤ U`. -/
theorem grh_primeInterval_ap_error (hGRH : GrhHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a L U : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ L → L ≤ U →
      |(((Dyadic2k.P3star.primeInterval L U).filter (fun p => p % q = a % q)).card : ℝ) -
        ((Dyadic2k.P3star.primeInterval L U).card : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
  obtain ⟨K, hK, hTheta⟩ := theta_ap_discrepancy hGRH
  let C : ℝ := K * (2 / Real.log 2 + 2 / (Real.log 2) ^ 2)
  have hC : 0 < C := mul_pos hK (by
    have h := log_two_pos
    positivity)
  refine ⟨C, hC, ?_⟩
  intro q a L U hq hcop hL hLU
  have hLR : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLUR : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hLU
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let c : ℕ → ℝ := fun n =>
    if n.Prime then
      ((if n % q = a % q then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)) * Real.log (n : ℝ)
    else 0
  let F : ℝ → ℝ := fun t => (Real.log t)⁻¹
  let D : ℝ → ℝ := fun t => (t * (Real.log t) ^ 2)⁻¹
  have xpos {t : ℝ} (ht : t ∈ Set.Icc (L : ℝ) (U : ℝ)) : 0 < t := by linarith [ht.1]
  have logpos {t : ℝ} (ht : t ∈ Set.Icc (L : ℝ) (U : ℝ)) : 0 < Real.log t :=
    Real.log_pos (by linarith [ht.1])
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (L : ℝ) (U : ℝ)) : HasDerivAt F (-(D t)) t := by
    have h1 := (Real.hasDerivAt_log (xpos ht).ne').inv (logpos ht).ne'
    convert h1 using 1
    dsimp [D]
    field_simp [(xpos ht).ne', (logpos ht).ne']
  have hDcont : ContinuousOn D (Set.Icc (L : ℝ) (U : ℝ)) := by
    have hlog : ContinuousOn Real.log (Set.Icc (L : ℝ) (U : ℝ)) := fun t ht =>
      (Real.continuousAt_log (xpos ht).ne').continuousWithinAt
    exact (continuousOn_id.mul (hlog.pow 2)).inv₀ fun t ht =>
      (mul_pos (xpos ht) (sq_pos_of_pos (logpos ht))).ne'
  have hint : IntegrableOn (deriv F) (Set.Icc (L : ℝ) (U : ℝ)) := by
    refine (hDcont.neg.integrableOn_compact isCompact_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact (hderiv t ht).deriv.symm
  have hAbel := sum_mul_eq_sub_sub_integral_mul (f := F) c (by linarith : 0 ≤ (L : ℝ)) hLUR
    (fun t ht => (hderiv t ht).differentiableAt) hint
  rw [Nat.floor_natCast, Nat.floor_natCast] at hAbel
  have hLHS :
      (∑ k ∈ Finset.Ioc L U, F k * c k) =
      (((Dyadic2k.P3star.primeInterval L U).filter (fun p => p % q = a % q)).card : ℝ) -
        ((Dyadic2k.P3star.primeInterval L U).card : ℝ) / (q.totient : ℝ) := by
    have hEq1 :
        (∑ k ∈ Finset.Ioc L U, F k * c k) =
        ∑ p ∈ Dyadic2k.P3star.primeInterval L U,
          ((if p % q = a % q then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)) := by
      rw [Dyadic2k.P3star.primeInterval, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkp : k.Prime
      · have hklog : Real.log (k : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hkp.one_lt)).ne'
        simp only [F, c, ite_eq_left hkp]
        field_simp [hklog]
      · simp [c, hkp]
    rw [hEq1, Finset.sum_sub_distrib, ← Finset.sum_filter]
    simp [div_eq_mul_inv]
  have hSbound (t : ℝ) (ht : t ∈ Set.Icc (L : ℝ) (U : ℝ)) :
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤
        K * Real.sqrt t * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
    let m := ⌊t⌋₊
    have hm2 : 2 ≤ m := Nat.le_floor (by push_cast; linarith [ht.1])
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (by linarith [ht.1])
    have hm_le_U : (m : ℝ) ≤ (U : ℝ) := hm_le_t.trans ht.2
    have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_range, Nat.zero_le, true_and]
      omega
    have hSumEq :
        (∑ k ∈ Finset.Icc 0 m, c k) =
        (∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
          Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ)) /
          (q.totient : ℝ) := by
      rw [hIcc]
      have h1 : (∑ k ∈ Finset.range (m + 1), c k) =
          ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
            ((if p % q = a % q then (1 : ℝ) else 0) * Real.log (p : ℝ) -
              (1 / (q.totient : ℝ)) * Real.log (p : ℝ)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hkp : k.Prime
        · simp only [c, ite_eq_left hkp]; ring
        · simp [c, hkp]
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, one_div_mul_eq_div]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1p : p.Prime <;> by_cases h2p : p % q = a % q <;> simp [h1p, h2p]
    rw [hSumEq]
    have hTh := hTheta q a m hq hcop hm2
    have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt t := Real.sqrt_le_sqrt hm_le_t
    have h2qm : (4 : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by nlinarith
    have hlm0 : 0 ≤ Real.log (2 * (q : ℝ) * (m : ℝ)) := Real.log_nonneg (by linarith)
    have hlm_le : Real.log (2 * (q : ℝ) * (m : ℝ)) ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    refine hTh.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hK.le)
      (pow_le_pow_left₀ hlm0 hlm_le 2) (sq_nonneg _) (by positivity)
  let M : ℝ := K * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2
  have hM0 : 0 ≤ M := by positivity
  have hFU : |F U * ∑ k ∈ Finset.Icc 0 U, c k| ≤ (Real.log 2)⁻¹ * (M * Real.sqrt (U : ℝ)) := by
    have hS := hSbound (U : ℝ) ⟨hLUR, le_rfl⟩
    rw [Nat.floor_natCast] at hS
    have hFU0 : 0 ≤ F (U : ℝ) := inv_nonneg.mpr (logpos ⟨hLUR, le_rfl⟩).le
    have hFUle : F (U : ℝ) ≤ (Real.log 2)⁻¹ :=
      inv_anti₀ log_two_pos (Real.log_le_log (by norm_num) (by linarith))
    rw [abs_mul, abs_of_nonneg hFU0]
    calc
      F (U : ℝ) * |∑ k ∈ Finset.Icc 0 U, c k|
          ≤ (Real.log 2)⁻¹ * (K * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2) :=
        mul_le_mul hFUle hS (abs_nonneg _) (inv_nonneg.mpr log_two_pos.le)
      _ = _ := by dsimp [M]; ring
  have hFL : |F L * ∑ k ∈ Finset.Icc 0 L, c k| ≤ (Real.log 2)⁻¹ * (M * Real.sqrt (U : ℝ)) := by
    have hS := hSbound (L : ℝ) ⟨le_rfl, hLUR⟩
    rw [Nat.floor_natCast] at hS
    have hFL0 : 0 ≤ F (L : ℝ) := inv_nonneg.mpr (logpos ⟨le_rfl, hLUR⟩).le
    have hFLle : F (L : ℝ) ≤ (Real.log 2)⁻¹ :=
      inv_anti₀ log_two_pos (Real.log_le_log (by norm_num) hLR)
    have hS' : |∑ k ∈ Finset.Icc 0 L, c k| ≤ M * Real.sqrt (U : ℝ) := by
      calc
        |∑ k ∈ Finset.Icc 0 L, c k|
            ≤ K * Real.sqrt (L : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := hS
        _ ≤ K * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLUR) hK.le) (sq_nonneg _)
        _ = M * Real.sqrt (U : ℝ) := by dsimp [M]; ring
    rw [abs_mul, abs_of_nonneg hFL0]
    exact mul_le_mul hFLle hS' (abs_nonneg _) (inv_nonneg.mpr log_two_pos.le)
  have hIntBound :
      |∫ t in Set.Ioc (L : ℝ) (U : ℝ), deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤
        (2 / (Real.log 2) ^ 2) * (M * Real.sqrt (U : ℝ)) := by
    let g : ℝ → ℝ := fun t => (M / (Real.log 2) ^ 2) * t ^ (-(1 : ℝ) / 2)
    have hgCont : ContinuousOn g (Set.Icc (L : ℝ) (U : ℝ)) := by
      refine continuousOn_const.mul ?_
      intro t ht
      exact (Real.continuousAt_rpow_const t (-(1 : ℝ) / 2) (Or.inl (xpos ht).ne')).continuousWithinAt
    have hgInt : IntegrableOn g (Set.Ioc (L : ℝ) (U : ℝ)) :=
      (hgCont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hDerivSInt : IntegrableOn (fun t => deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        (Set.Ioc (L : ℝ) (U : ℝ)) := by
      have h1 := integrableOn_mul_sum_Icc (m := 0) c (by linarith : 0 ≤ (L : ℝ)) hint
      exact h1.mono_set Set.Ioc_subset_Icc_self
    have hNorm :
        ‖∫ t in Set.Ioc (L : ℝ) (U : ℝ), deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖ ≤
          ∫ t in Set.Ioc (L : ℝ) (U : ℝ), g t := by
      apply MeasureTheory.norm_integral_le_of_norm_le hgInt
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htIcc : t ∈ Set.Icc (L : ℝ) (U : ℝ) := Set.Ioc_subset_Icc_self ht
      have htpos : 0 < t := xpos htIcc
      have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith [htIcc.1])
      have hD0 : 0 ≤ D t := by
        dsimp [D]
        have := logpos htIcc
        positivity
      have hDle : D t ≤ (t * (Real.log 2) ^ 2)⁻¹ := by
        dsimp [D]
        apply inv_anti₀ (mul_pos htpos (sq_pos_of_pos log_two_pos))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ log_two_pos.le hlt 2) htpos.le
      rw [Real.norm_eq_abs, abs_mul, (hderiv t htIcc).deriv, abs_neg, abs_of_nonneg hD0]
      calc
        D t * |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k|
            ≤ (t * (Real.log 2) ^ 2)⁻¹ * (M * Real.sqrt t) := by
          have hSt := hSbound t htIcc
          have hSt' : |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤ M * Real.sqrt t := by
            dsimp [M]; linarith
          exact mul_le_mul hDle hSt' (abs_nonneg _) (by positivity)
        _ = g t := by
          dsimp [g]
          rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = (1 : ℝ) / 2 - 1 by norm_num,
            Real.rpow_sub htpos, Real.rpow_one, mul_inv_rev]
          ring
    have hEval : (∫ t in Set.Ioc (L : ℝ) (U : ℝ), g t) =
        (M / (Real.log 2) ^ 2) * (2 * Real.sqrt (U : ℝ) - 2 * Real.sqrt (L : ℝ)) := by
      rw [← intervalIntegral.integral_of_le hLUR]
      dsimp [g]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hInt : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) volume (L : ℝ) (U : ℝ) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hLUR]
        intro t ht
        exact (Real.continuousAt_rpow_const t (-(1 : ℝ) / 2)
          (Or.inl (xpos ht).ne')).continuousWithinAt
      have hFderiv : ∀ t ∈ Set.uIcc (L : ℝ) (U : ℝ),
          HasDerivAt (fun x : ℝ => 2 * x ^ ((1 : ℝ) / 2)) (t ^ (-(1 : ℝ) / 2)) t := by
        intro t ht
        rw [Set.uIcc_of_le hLUR] at ht
        have h1 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2)
          (Or.inl (xpos ht).ne')).const_mul 2
        convert h1 using 1
        ring_nf
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hInt]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [← Real.norm_eq_abs]
    refine hNorm.trans (hEval.le.trans ?_)
    have hLsqrt : 0 ≤ 2 * Real.sqrt (L : ℝ) := by positivity
    have hfac : 0 ≤ M / (Real.log 2) ^ 2 := by positivity
    have hrhs : (2 / (Real.log 2) ^ 2) * (M * Real.sqrt (U : ℝ)) =
        (M / (Real.log 2) ^ 2) * (2 * Real.sqrt (U : ℝ)) := by ring
    rw [hrhs]
    nlinarith
  rw [← hLHS, hAbel]
  have htri1 := abs_sub (F U * ∑ k ∈ Finset.Icc 0 U, c k - F L * ∑ k ∈ Finset.Icc 0 L, c k)
    (∫ t in Set.Ioc (L : ℝ) (U : ℝ), deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
  have htri2 := abs_sub (F U * ∑ k ∈ Finset.Icc 0 U, c k) (F L * ∑ k ∈ Finset.Icc 0 L, c k)
  have hSum : |F U * ∑ k ∈ Finset.Icc 0 U, c k - F L * ∑ k ∈ Finset.Icc 0 L, c k -
      ∫ t in Set.Ioc (L : ℝ) (U : ℝ), deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k| ≤
      (2 / Real.log 2 + 2 / (Real.log 2) ^ 2) * (M * Real.sqrt (U : ℝ)) := by
    have hcomb : (Real.log 2)⁻¹ * (M * Real.sqrt (U : ℝ)) +
        (Real.log 2)⁻¹ * (M * Real.sqrt (U : ℝ)) +
        (2 / (Real.log 2) ^ 2) * (M * Real.sqrt (U : ℝ)) =
        (2 / Real.log 2 + 2 / (Real.log 2) ^ 2) * (M * Real.sqrt (U : ℝ)) := by
      ring
    linarith
  refine hSum.trans_eq ?_
  dsimp [C, M]
  ring

/-- Direct bridge to `Dyadic2k.P3star.grh_primeInterval_card_mul_log_le`. -/
theorem grh_primeInterval_card_mul_log_le' (hGRH : GrhHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ L X : ℕ, 2 ≤ L → L ≤ X →
      ((Dyadic2k.P3star.primeInterval L X).card : ℝ) * Real.log (L : ℝ) ≤
        (X : ℝ) - (L : ℝ) + C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 :=
  Dyadic2k.P3star.grh_primeInterval_card_mul_log_le hGRH

/-- Lower side of the prime number theorem for natural arguments. -/
theorem primeCounting_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 - ε) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (Nat.primeCounting N : ℝ) := by
  have hden : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  have hnear := h.eventually (eventually_gt_nhds (show 1 - ε < (1 : ℝ) by linarith))
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hnear.and (eventually_gt_atTop (1 : ℝ)))
  filter_upwards [hnat] with N ⟨hlow, hN1⟩
  have hpos : 0 < (N : ℝ) / Real.log (N : ℝ) :=
    div_pos (by linarith) (Real.log_pos hN1)
  have hle := ((lt_div_iff₀ hpos).mp hlow).le
  simpa only [Nat.floor_natCast] using hle

end
end Conjectures.Goldbach.ExploreCentralWindowType2
