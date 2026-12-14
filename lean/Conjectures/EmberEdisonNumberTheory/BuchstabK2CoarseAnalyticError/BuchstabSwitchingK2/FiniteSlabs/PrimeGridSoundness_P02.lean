import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseIntervalBridge.BuchstabSwitchingK2.FiniteSlabs.GridInterval
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SharedData_P04
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness_P01

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open BuchstabSwitchingK2.SmoothExplicitFormula

theorem sum_Ioc_pow_div_log_bounds {k A B : ℕ} (hk : 1 ≤ k)
    (hA : Real.exp 8 ≤ (A : ℝ)) (hAB : A ≤ B) :
    (primePowerAsymp k 6 (B : ℝ) - primePowerAsymp k 6 (A : ℝ)) -
        ((B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ)) ≤
        ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ k / Real.log (n : ℝ) ∧
      ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ k / Real.log (n : ℝ) ≤
        (primePowerAsymp k 8 (B : ℝ) - primePowerAsymp k 8 (A : ℝ)) +
          ((B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ)) := by
  have he8 : (2000 : ℝ) ≤ Real.exp 8 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (2000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (8 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (8 : ℕ) = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 8).trans_eq h2)
  have hA3 : (3 : ℝ) ≤ (A : ℝ) := by linarith
  have hstep_lo : ∀ n : ℕ, A ≤ n →
      primePowerAsymp k 6 ((n + 1 : ℕ) : ℝ) - primePowerAsymp k 6 (n : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ k / Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hnR : (3 : ℝ) ≤ (n : ℝ) := hA3.trans (by exact_mod_cast hn)
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (primePowerAsymp k 6) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun t ht => (hasDerivAt_primePowerAsymp 6 (by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hcn, hcn1⟩, hc⟩ := exists_hasDerivAt_eq_slope (primePowerAsymp k 6) _ hlt hcont
      (fun t ht => hasDerivAt_primePowerAsymp 6 (by linarith [ht.1]))
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc
    rw [← hc]
    have hc3 : 3 ≤ c := by linarith
    have hlc_pos : 0 < Real.log c := Real.log_pos (by linarith)
    have hfac_le1 : 1 + (6 - 6) / (((k : ℝ) + 1) * Real.log c) ^ 3 -
        (4 * 6) / (((k : ℝ) + 1) * Real.log c) ^ 4 ≤ 1 := by
      have : 0 ≤ (4 * 6 : ℝ) / (((k : ℝ) + 1) * Real.log c) ^ 4 := by positivity
      rw [sub_self, zero_div, add_zero]
      linarith
    have h1 : (c ^ k / Real.log c) * (1 + (6 - 6) / (((k : ℝ) + 1) * Real.log c) ^ 3 -
        (4 * 6) / (((k : ℝ) + 1) * Real.log c) ^ 4) ≤ c ^ k / Real.log c := by
      simpa using mul_le_mul_of_nonneg_left hfac_le1
        (div_nonneg (pow_nonneg (by linarith) k) hlc_pos.le)
    exact h1.trans (pow_div_log_mono hk hc3 hcn1.le)
  have hstep_hi : ∀ n : ℕ, A ≤ n →
      (n : ℝ) ^ k / Real.log (n : ℝ) ≤
        primePowerAsymp k 8 ((n + 1 : ℕ) : ℝ) - primePowerAsymp k 8 (n : ℝ) := by
    intro n hn
    have hnA : Real.exp 8 ≤ (n : ℝ) := hA.trans (by exact_mod_cast hn)
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by linarith
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (primePowerAsymp k 8) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun t ht => (hasDerivAt_primePowerAsymp 8 (by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hcn, hcn1⟩, hc⟩ := exists_hasDerivAt_eq_slope (primePowerAsymp k 8) _ hlt hcont
      (fun t ht => hasDerivAt_primePowerAsymp 8 (by linarith [ht.1]))
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hc
    rw [← hc]
    have hc_ge : Real.exp 8 ≤ c := hnA.trans hcn.le
    have hlc_ge8 : 8 ≤ Real.log c := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 8) hc_ge
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 2 ≤ k + 1 by lia)
    set d : ℝ := ((k : ℝ) + 1) * Real.log c
    have hd16 : 16 ≤ d := by dsimp [d]; nlinarith
    have hfac_ge1 : 1 ≤ 1 + (8 - 6) / d ^ 3 - (4 * 8) / d ^ 4 := by
      have hdiff : (8 - 6 : ℝ) / d ^ 3 - (4 * 8 : ℝ) / d ^ 4 = (2 * d - 32) / d ^ 4 := by
        field_simp [(show d ≠ 0 by linarith)]; ring
      have hnn : 0 ≤ (2 * d - 32) / d ^ 4 := div_nonneg (by linarith) (by positivity)
      linarith
    have h1 : (n : ℝ) ^ k / Real.log (n : ℝ) ≤ c ^ k / Real.log c :=
      pow_div_log_mono hk hnR hcn.le
    have h2 : c ^ k / Real.log c ≤ (c ^ k / Real.log c) * (1 + (8 - 6) / d ^ 3 - (4 * 8) / d ^ 4) := by
      simpa using mul_le_mul_of_nonneg_left hfac_ge1
        (div_nonneg (pow_nonneg (by linarith) k) (by linarith))
    exact h1.trans h2
  have hshift_sum : ∑ n ∈ Finset.Ioc A B, (n : ℝ) ^ k / Real.log (n : ℝ) =
      ∑ j ∈ Finset.Ico A B, ((j + 1 : ℕ) : ℝ) ^ k / Real.log ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
    · intro n₁ hn₁ n₂ hn₂ heq; have h1 := (Finset.mem_Ioc.mp hn₁).1; have h2 := (Finset.mem_Ioc.mp hn₂).1; lia
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; exact ⟨j + 1, Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro n hn; have h1 := (Finset.mem_Ioc.mp hn).1; rw [Nat.sub_add_cancel (by lia)]
  have htele_c : ∀ c3 : ℝ, ∑ j ∈ Finset.Ico A B,
      (primePowerAsymp k c3 ((j + 1 : ℕ) : ℝ) - primePowerAsymp k c3 (j : ℝ)) =
      primePowerAsymp k c3 (B : ℝ) - primePowerAsymp k c3 (A : ℝ) := by
    intro c3
    rw [Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub (fun i : ℕ => primePowerAsymp k c3 ((A + i : ℕ) : ℝ)) (B - A)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
    exact h1
  have hdiff_f : (∑ j ∈ Finset.Ico A B, ((j + 1 : ℕ) : ℝ) ^ k / Real.log ((j + 1 : ℕ) : ℝ)) -
      (∑ j ∈ Finset.Ico A B, (j : ℝ) ^ k / Real.log (j : ℝ)) =
      (B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_Ico_eq_sum_range]
    have h1 := Finset.sum_range_sub
      (fun i : ℕ => ((A + i : ℕ) : ℝ) ^ k / Real.log ((A + i : ℕ) : ℝ)) (B - A)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at h1 ⊢
    exact h1
  constructor
  · rw [hshift_sum]
    have hle := Finset.sum_le_sum (s := Finset.Ico A B) fun j hj => hstep_lo j (Finset.mem_Ico.mp hj).1
    rw [htele_c 6] at hle
    have hsub_nn : 0 ≤ (B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ) :=
      sub_nonneg.mpr (pow_div_log_mono hk hA3 (by exact_mod_cast hAB))
    linarith
  · rw [hshift_sum]
    have hle := Finset.sum_le_sum (s := Finset.Ico A B) fun j hj => hstep_hi j (Finset.mem_Ico.mp hj).1
    rw [htele_c 8] at hle
    linarith

theorem oddPrimeBinPowerMoment_bounds_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {k : ℕ} (hk : 1 ≤ k)
    {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v) :
    let A := Nat.floor (Real.exp u)
    let B := Nat.floor (Real.exp v)
    let err := 80 * (B : ℝ) ^ (3 / 4 : ℝ) * ((B : ℝ) ^ k / Real.log (B : ℝ)) +
      40 * (A : ℝ) ^ (3 / 4 : ℝ) * ((A : ℝ) ^ k / Real.log (A : ℝ)) +
      ((B : ℝ) ^ k / Real.log (B : ℝ) - (A : ℝ) ^ k / Real.log (A : ℝ))
    (primePowerAsymp k 6 (B : ℝ) - primePowerAsymp k 6 (A : ℝ)) - err ≤
        oddPrimeBinPowerMoment k u v ∧
      oddPrimeBinPowerMoment k u v ≤
        (primePowerAsymp k 8 (B : ℝ) - primePowerAsymp k 8 (A : ℝ)) + err := by
  intro A B err
  have h47 : (10 : ℝ) ^ (20 : ℕ) + 1 ≤ Real.exp 47 := by
    have he : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (10 : ℝ) ^ (20 : ℕ) + 1 ≤ (2718281 / 1000000 : ℝ) ^ (47 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (47 : ℕ) = Real.exp 47 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((pow_le_pow_left₀ (by norm_num) he 47).trans_eq h2)
  have hA_ge20 : (10 : ℝ) ^ (20 : ℕ) ≤ (A : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp u)
    have hexp := Real.exp_le_exp.mpr hu
    linarith
  have hA3 : 3 ≤ A := by
    have : (3 : ℝ) ≤ (A : ℝ) := by linarith
    exact_mod_cast this
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hAe8 : Real.exp 8 ≤ (A : ℝ) := by
    have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 8 ≤ (27183 / 10000 : ℝ) ^ (8 : ℕ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he 8
    linarith [show ((27183 / 10000 : ℝ) ^ (8 : ℕ)) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num]
  have heq : oddPrimeBinPowerMoment k u v = ∑ p ∈ primesIoc A B, (p : ℝ) ^ k := by
    unfold oddPrimeBinPowerMoment
    rw [oddPrimesInBin_eq_primesInBin_of_ge_one (by linarith)]
    rfl
  rw [heq]
  have habel := abs_le.mp (abs_sum_primesIoc_pow_sub_le hk hA3 hAB (by norm_num : (0 : ℝ) ≤ 40)
    fun n hnA _ => abs_chebyshev_theta_sub_le_of_grh hGRH (hA_ge20.trans (by exact_mod_cast hnA)))
  have hasymp := sum_Ioc_pow_div_log_bounds hk hAe8 hAB
  dsimp [err]
  constructor <;> linarith [habel.1, habel.2, hasymp.1, hasymp.2]

theorem oddPrimeBinSurvival_bounds_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v) :
    let err := 522 / (Real.exp (u / 4) * u)
    let m := 1 / (Real.exp u - 1)
    Real.exp (-((Real.log (v / u) + err) / (1 - m))) ≤ oddPrimeBinSurvival u v ∧
      oddPrimeBinSurvival u v ≤ Real.exp (-(Real.log (v / u) - err)) := by
  intro err m
  have hmass := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hu huv).2
  have hexp_u : (2 : ℝ) < Real.exp u :=
    lt_of_lt_of_le (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_le_exp.mpr (by linarith))
  have h1m_pos : 0 < 1 - m := by
    dsimp [m]
    have : 1 / (Real.exp u - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  constructor
  · have hlo := oddPrimeBinSurvival_ge_of_exp_lo (hi := v) (by linarith : 1 ≤ u)
    have hdiv : oddPrimeBinMass u v / (1 - m) ≤ (Real.log (v / u) + err) / (1 - m) :=
      div_le_div_of_nonneg_right (by linarith [hmass.2]) h1m_pos.le
    exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans hlo
  · have hhi := oddPrimeBinSurvival_le_exp_neg_mass u v
    exact hhi.trans (Real.exp_le_exp.mpr (by linarith [hmass.1]))

theorem survivalVN_ratio_lower_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {N : ℕ} (heven : Even N)
    {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v) :
    let err := 522 / (Real.exp (u / 4) * u)
    let m := 1 / (Real.exp u - 1)
    Real.exp (-((Real.log (v / u) + err) / (1 - m))) ≤
      survivalVN N (Real.exp v) / survivalVN N (Real.exp u) := by
  intro err m
  have hpos_u : 0 < survivalVN N (Real.exp u) := survivalVN_pos heven (Real.exp u)
  rw [le_div_iff₀ hpos_u]
  set Su := (Finset.Icc 1 (Nat.floor (Real.exp u))).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  set Sv := (Finset.Icc 1 (Nat.floor (Real.exp v))).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  set Sdiff := (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter
    (fun p => p.Prime ∧ ¬ p ∣ N)
  have hdisj : Disjoint Su Sdiff := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    lia
  have hunion : Su ∪ Sdiff = Sv := by
    have hfl : Nat.floor (Real.exp u) ≤ Nat.floor (Real.exp v) :=
      Nat.floor_mono (Real.exp_le_exp.mpr huv)
    ext p
    simp only [Su, Sv, Sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hfl⟩, hp⟩
      · exact ⟨⟨by lia, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ Nat.floor (Real.exp u)
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
  have hprod_eq : survivalVN N (Real.exp v) =
      survivalVN N (Real.exp u) * ∏ p ∈ Sdiff, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    unfold survivalVN
    change ∏ p ∈ Sv, _ = (∏ p ∈ Su, _) * ∏ p ∈ Sdiff, _
    rw [← hunion, Finset.prod_union hdisj]
  have hsub : Sdiff ⊆ oddPrimesInBin u v := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hnd⟩
    have hp_ne2 : p ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
    have hp2 : 2 < p := by have := hpr.two_le; lia
    exact Finset.mem_filter.mpr ⟨hI, hpr, hp2⟩
  have hbin_le : oddPrimeBinSurvival u v ≤ ∏ p ∈ Sdiff, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    unfold oddPrimeBinSurvival
    refine real_prod_le_prod_of_subset_le_one hsub (fun p hp => ?_) (fun p hp _ => ?_)
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
      have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesInBin_iff.mp hp).2.2.2
      have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
  have hsurv_lo := (oddPrimeBinSurvival_bounds_of_grh_large hGRH hu huv).1
  rw [hprod_eq, mul_comm (survivalVN N (Real.exp u))]
  exact mul_le_mul_of_nonneg_right (hsurv_lo.trans hbin_le) hpos_u.le

theorem gridI_mem_of_bounds {x L U : ℝ} {I : GridI}
    (hlo : (I.lo : ℝ) / (SCALE : ℝ) ≤ L) (hhi : U ≤ (I.hi : ℝ) / (SCALE : ℝ))
    (hxL : L ≤ x) (hxU : x ≤ U) : GridI.Mem x I :=
  ⟨hlo.trans hxL, hxU.trans hhi⟩

theorem oddPrimeBinMass_gridI_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v)
    {Ilog Ierr : GridI}
    (hlog : GridI.Mem (Real.log (v / u)) Ilog)
    (herr : 522 / (Real.exp (u / 4) * u) ≤ (Ierr.hi : ℝ) / (SCALE : ℝ)) :
    GridI.Mem (oddPrimeBinMass u v) ⟨Ilog.lo - Ierr.hi, Ilog.hi + Ierr.hi⟩ := by
  have hb := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hu huv).2
  unfold GridI.Mem
  push_cast
  rw [sub_div, add_div]
  exact ⟨by linarith [hlog.1, hb.1], by linarith [hlog.2, hb.2]⟩

theorem oddPrimeBinInvMass_gridI_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v)
    {Ilog Ierr : GridI}
    (hlog : GridI.Mem (Real.log (v / u)) Ilog)
    (herr : 521 / (Real.exp (u / 4) * u) ≤ (Ierr.hi : ℝ) / (SCALE : ℝ)) :
    GridI.Mem (oddPrimeBinInvMass u v) ⟨Ilog.lo - Ierr.hi, Ilog.hi + Ierr.hi⟩ := by
  have hb := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hu huv).1
  unfold GridI.Mem
  push_cast
  rw [sub_div, add_div]
  exact ⟨by linarith [hlog.1, hb.1], by linarith [hlog.2, hb.2]⟩

theorem oddPrimeBinSquareMass_gridI_of_mass
    {u v : ℝ} {Imass IexpNeg : GridI}
    (hm : GridI.Mem (oddPrimeBinMass u v) Imass)
    (he : GridI.Mem (Real.exp (-u)) IexpNeg) :
    oddPrimeBinSquareMass u v ≤ ((Imass.mul IexpNeg).hi : ℝ) / (SCALE : ℝ) :=
  (oddPrimeBinSquareMass_le_mass_mul_exp_neg u v).trans (GridI.mul_mem hm he).2

theorem oddPrimeBinCount_sciHi_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 47 ≤ u) (huv : u ≤ v)
    {s : SciHi} (hs0 : 0 ≤ s.mant)
    (hbd : (Real.exp v - Real.exp u + 40 * Real.exp ((3 / 4 : ℝ) * v) +
        40 * Real.exp ((3 / 4 : ℝ) * u)) / u ≤ s.val) :
    SciHi.MemUpper (oddPrimeBinCount u v : ℝ) s :=
  ⟨hs0, (oddPrimeBinCount_bounds_of_grh_large hGRH hu huv).2.trans hbd⟩

theorem oddPrimeBinSurvival_gridI_of_bounds
    {u v : ℝ} (hu : 1 ≤ u) {I : GridI}
    (hlo : (I.lo : ℝ) / (SCALE : ℝ) ≤
      Real.exp (-(oddPrimeBinMass u v / (1 - 1 / (Real.exp u - 1)))))
    (hhi : Real.exp (-oddPrimeBinMass u v) ≤ (I.hi : ℝ) / (SCALE : ℝ)) :
    GridI.Mem (oddPrimeBinSurvival u v) I :=
  ⟨hlo.trans (oddPrimeBinSurvival_ge_of_exp_lo hu),
    (oddPrimeBinSurvival_le_exp_neg_mass u v).trans hhi⟩

structure PrimeBinValid (stepInv j : ℕ) (box : PrimeBinData) : Prop where
  count_valid       : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci
  mass_valid        : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ)
  squareMass_valid  : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤ (box.squareMassHi : ℝ) / (SCALE : ℝ)
  survivalLo_nonneg : 0 ≤ box.survivalLo
  survival_valid    : GridI.Mem (oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j)) ⟨box.survivalLo, box.survivalHi⟩

structure PrimeBinQuadValid (stepInv j : ℕ) (box : PrimeBinData) : Prop where
  qMom1_valid  : betaZeroBoundReal (binHi stepInv j) (binLo stepInv j) ≤ (box.qMom1NoExtraHi : ℝ) / (SCALE : ℝ)
  qMom2_valid  : betaZeroBoundReal (2 * binHi stepInv j) (2 * binLo stepInv j) ≤ (box.qMom2NoExtraHi : ℝ) / (SCALE : ℝ)
  qPrim1_valid : 2 ≤ j → qPrimBaseReal 1 (binLo stepInv j) (binHi stepInv j) ≤ (box.qPrim1NoExtraHi : ℝ) / (SCALE : ℝ)
  qPrim2_valid : 2 ≤ j → qPrimBaseReal 2 (binLo stepInv j) (binHi stepInv j) ≤ (box.qPrim2NoExtraHi : ℝ) / (SCALE : ℝ)

def PrimeGridValidOn (grid : SharedPrimeGrid) (loBin hiBin : ℕ) : Prop :=
  0 < grid.stepInv ∧
  ∀ j, loBin ≤ j → j ≤ hiBin →
    ∃ box : PrimeBinData, grid.bins.get j = some box ∧ PrimeBinValid grid.stepInv j box

def PrimeGridValid (grid : SharedPrimeGrid) (maxBin : ℕ) : Prop :=
  PrimeGridValidOn grid 1 maxBin

namespace PrimeGridValid

theorem get_valid {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    PrimeBinValid grid.stepInv j box := by
  obtain ⟨b', hb', hbv⟩ := hv.2 j hj1 hj2
  rw [hget] at hb'
  cases hb'
  exact hbv

theorem count_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    SciHi.MemUpper (oddPrimeBinCount (binLo grid.stepInv j) (binHi grid.stepInv j) : ℝ) box.countSci :=
  (hv.get_valid hj1 hj2 hget).count_valid

theorem mass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) :=
  (hv.get_valid hj1 hj2 hget).mass_valid

theorem invMass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinInvMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) :=
  (oddPrimeBinInvMass_le_mass _ _).trans (hv.mass_le hj1 hj2 hget)

theorem squareMass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinSquareMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
  (hv.get_valid hj1 hj2 hget).squareMass_valid

theorem invSqMass_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinInvSqMass (binLo grid.stepInv j) (binHi grid.stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
  (oddPrimeBinInvSqMass_le_squareMass _ _).trans (hv.squareMass_le hj1 hj2 hget)

theorem survival_lo_le {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
      oddPrimeBinSurvival (binLo grid.stepInv j) (binHi grid.stepInv j) :=
  (hv.get_valid hj1 hj2 hget).survival_valid.1

theorem survival_le_hi {grid : SharedPrimeGrid} {maxBin j : ℕ} {box : PrimeBinData}
    (hv : PrimeGridValid grid maxBin) (hj1 : 1 ≤ j) (hj2 : j ≤ maxBin)
    (hget : grid.bins.get j = some box) :
    oddPrimeBinSurvival (binLo grid.stepInv j) (binHi grid.stepInv j) ≤
      (box.survivalHi : ℝ) / (SCALE : ℝ) :=
  (hv.get_valid hj1 hj2 hget).survival_valid.2

theorem survivalVN_ge_prod {grid : SharedPrimeGrid} {maxBin zBin N : ℕ}
    (hv : PrimeGridValid grid maxBin) (hz : zBin ≤ maxBin) (heven : Even N) :
    (∏ j ∈ Finset.Icc 1 zBin,
      match grid.bins.get j with
      | some box => (box.survivalLo : ℝ) / (SCALE : ℝ)
      | none => 0) ≤
      survivalVN N (Real.exp ((zBin : ℝ) / (grid.stepInv : ℝ))) := by
  have hprod : (∏ j ∈ Finset.Icc 1 zBin,
      match grid.bins.get j with
      | some box => (box.survivalLo : ℝ) / (SCALE : ℝ)
      | none => 0) ≤
      ∏ j ∈ Finset.Icc 1 zBin, oddPrimeBinSurvival (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    refine real_prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
    · rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      obtain ⟨box, hget, hbv⟩ := hv.2 j hj1 (hj2.trans hz)
      rw [hget]
      exact div_nonneg (by exact_mod_cast hbv.survivalLo_nonneg) SCALE_real_pos.le
    · rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      obtain ⟨box, hget, hbv⟩ := hv.2 j hj1 (hj2.trans hz)
      rw [hget]
      exact hbv.survival_valid.1
  rw [prod_oddPrimeBinSurvival_eq_survivalVN_two hv.1 zBin] at hprod
  exact hprod.trans (survivalVN_two_le_of_even heven _)

theorem mass_range_le {grid : SharedPrimeGrid} {maxBin j₁ j₂ : ℕ}
    (hv : PrimeGridValid grid maxBin) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ maxBin) :
    oddPrimeBinMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) ≤
      ∑ j ∈ Finset.Icc j₁ j₂,
        match grid.bins.get j with
        | some box => (box.massHi : ℝ) / (SCALE : ℝ)
        | none => 0 := by
  have hsplit : oddPrimeBinMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) =
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    induction j₂, h12 using Nat.le_induction with
    | base => simp
    | succ k h1k ih =>
      rw [Finset.sum_Icc_succ_top (by lia : j₁ ≤ k + 1), ← ih (by lia), binLo_succ]
      exact (oddPrimeBinMass_add
        (div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _))).symm
  rw [hsplit]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
  obtain ⟨box, hget, hbv⟩ := hv.2 j (h1.trans hja) (hjb.trans h2)
  rw [hget]
  exact hbv.mass_valid

theorem squareMass_range_le {grid : SharedPrimeGrid} {maxBin j₁ j₂ : ℕ}
    (hv : PrimeGridValid grid maxBin) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ maxBin) :
    oddPrimeBinSquareMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) ≤
      ∑ j ∈ Finset.Icc j₁ j₂,
        match grid.bins.get j with
        | some box => (box.squareMassHi : ℝ) / (SCALE : ℝ)
        | none => 0 := by
  have hsplit : oddPrimeBinSquareMass (binLo grid.stepInv j₁) (binHi grid.stepInv j₂) =
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinSquareMass (binLo grid.stepInv j) (binHi grid.stepInv j) := by
    induction j₂, h12 using Nat.le_induction with
    | base => simp
    | succ k h1k ih =>
      rw [Finset.sum_Icc_succ_top (by lia : j₁ ≤ k + 1), ← ih (by lia), binLo_succ]
      exact (oddPrimeBinSquareMass_add
        (div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _))).symm
  rw [hsplit]
  refine Finset.sum_le_sum fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
  obtain ⟨box, hget, hbv⟩ := hv.2 j (h1.trans hja) (hjb.trans h2)
  rw [hget]
  exact hbv.squareMass_valid

theorem of_split {grid : SharedPrimeGrid} {cut maxBin : ℕ}
    (hhead : PrimeGridValidOn grid 1 cut)
    (htail : PrimeGridValidOn grid (cut + 1) maxBin) :
    PrimeGridValid grid maxBin := by
  refine ⟨hhead.1, fun j hj1 hj2 => ?_⟩
  by_cases hle : j ≤ cut
  · exact hhead.2 j hj1 hle
  · exact htail.2 j (by lia) hj2

end PrimeGridValid

theorem primeBinValid_of_checkSmallBinBox {stepInv j A B : ℕ} {box : PrimeBinData}
    (hA : Nat.floor (Real.exp (binLo stepInv j)) = A)
    (hB : Nat.floor (Real.exp (binHi stepInv j)) = B)
    (hAB : A ≤ B) (hB_lt : B < 128 * 128)
    (hchk : checkSmallBinBox A B box = true) :
    PrimeBinValid stepInv j box := by
  unfold checkSmallBinBox at hchk
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hcntWF, hboxWF⟩, hcntLe⟩, hmassLe⟩, hsqLe⟩, hs0⟩, hsLoLe⟩, hsHiLe⟩
  have hacc := computeSmallBin_valid hAB hB_lt
  rcases hacc with ⟨hcnt, _, hmH, _, _, hsqH, _, hsL, hsH⟩
  have hbin_eq : oddPrimesInBin (binLo stepInv j) (binHi stepInv j) = oddPrimesIoc A B := by
    unfold oddPrimesInBin; rw [hA, hB]
  have hP_eq : (PREC18 : ℝ) = (SCALE : ℝ) * (EXTRA8 : ℝ) := by exact_mod_cast PREC18_eq
  have hE_pos : (0 : ℝ) < (EXTRA8 : ℝ) := by exact_mod_cast EXTRA8_pos
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  have hbox_nn : 0 ≤ box.countSci.mant := by
    unfold SciHi.isWF at hboxWF
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bleInt_eq, bltInt_eq,
      decide_eq_true_eq] at hboxWF
    rcases hboxWF with ⟨h0, _⟩ | ⟨hge, _⟩
    · omega
    · exact SCALE_nonneg.trans hge
  refine ⟨?_, ?_, ?_, hs0, ?_⟩
  ·
    have hc1 := SciHi.ofNat_mem_pg (computeSmallBin A B).cnt
    have hc2 := SciHi.leBool_val_le hcntWF hboxWF hcntLe
    refine ⟨hbox_nn, ?_⟩
    unfold oddPrimeBinCount
    rw [hbin_eq, ← hcnt]
    exact hc1.2.trans hc2
  ·
    unfold oddPrimeBinMass
    rw [hbin_eq]
    have hcd := le_ceilDiv_real (computeSmallBin A B).massHi18 EXTRA8_pos
    have h1 : ((computeSmallBin A B).massHi18 : ℝ) / (PREC18 : ℝ) ≤
        ((ceilDiv (computeSmallBin A B).massHi18 EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hmH.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hmassLe) hS_pos.le)
  ·
    unfold oddPrimeBinSquareMass
    rw [hbin_eq]
    have hcd := le_ceilDiv_real (computeSmallBin A B).sqMassHi18 EXTRA8_pos
    have h1 : ((computeSmallBin A B).sqMassHi18 : ℝ) / (PREC18 : ℝ) ≤
        ((ceilDiv (computeSmallBin A B).sqMassHi18 EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [hP_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right hcd hS_pos.le
    exact (hsqH.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hsqLe) hS_pos.le)
  ·
    unfold GridI.Mem oddPrimeBinSurvival
    rw [hbin_eq]
    constructor
    · have hed := ediv_real_le (computeSmallBin A B).survLo18 EXTRA8_pos
      have h1 : (((computeSmallBin A B).survLo18 / EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) ≤
          ((computeSmallBin A B).survLo18 : ℝ) / (PREC18 : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hed hS_pos.le
      exact ((div_le_div_of_nonneg_right (by exact_mod_cast hsLoLe) hS_pos.le).trans h1).trans hsL
    · have hcd := le_ceilDiv_real (computeSmallBin A B).survHi18 EXTRA8_pos
      have h1 : ((computeSmallBin A B).survHi18 : ℝ) / (PREC18 : ℝ) ≤
          ((ceilDiv (computeSmallBin A B).survHi18 EXTRA8 : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [hP_eq, div_mul_eq_div_div, div_right_comm]
        exact div_le_div_of_nonneg_right hcd hS_pos.le
      exact (hsH.trans h1).trans (div_le_div_of_nonneg_right (by exact_mod_cast hsHiLe) hS_pos.le)

private lemma floor_exp_nat_eq {n k : ℕ}
    (hlo : (k : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ n)
    (hhi : (27182818286 / 10000000000 : ℝ) ^ n < ((k + 1 : ℕ) : ℝ)) :
    Nat.floor (Real.exp (n : ℝ)) = k := by
  have h1 : (k : ℝ) ≤ Real.exp (n : ℝ) := by
    have he : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hn : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    exact hlo.trans ((pow_le_pow_left₀ (by norm_num) he n).trans_eq hn)
  have h2 : Real.exp (n : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have he : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hn : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
    exact lt_of_le_of_lt (hn ▸ pow_le_pow_left₀ (Real.exp_pos 1).le he n) hhi
  exact Nat.floor_eq_iff (Real.exp_pos _).le |>.mpr ⟨h1, by simpa using h2⟩

private lemma floor_exp_1 : Nat.floor (Real.exp (1 : ℝ)) = 2 := by
  simpa using floor_exp_nat_eq (n := 1) (k := 2) (by norm_num) (by norm_num)

private lemma floor_exp_2 : Nat.floor (Real.exp (2 : ℝ)) = 7 := by
  simpa using floor_exp_nat_eq (n := 2) (k := 7) (by norm_num) (by norm_num)

private lemma floor_exp_3 : Nat.floor (Real.exp (3 : ℝ)) = 20 := by
  simpa using floor_exp_nat_eq (n := 3) (k := 20) (by norm_num) (by norm_num)

private lemma floor_exp_4 : Nat.floor (Real.exp (4 : ℝ)) = 54 := by
  simpa using floor_exp_nat_eq (n := 4) (k := 54) (by norm_num) (by norm_num)

private lemma floor_exp_5 : Nat.floor (Real.exp (5 : ℝ)) = 148 := by
  simpa using floor_exp_nat_eq (n := 5) (k := 148) (by norm_num) (by norm_num)

private lemma floor_exp_6 : Nat.floor (Real.exp (6 : ℝ)) = 403 := by
  simpa using floor_exp_nat_eq (n := 6) (k := 403) (by norm_num) (by norm_num)

private lemma floor_exp_7 : Nat.floor (Real.exp (7 : ℝ)) = 1096 := by
  simpa using floor_exp_nat_eq (n := 7) (k := 1096) (by norm_num) (by norm_num)

private lemma floor_exp_8 : Nat.floor (Real.exp (8 : ℝ)) = 2980 := by
  simpa using floor_exp_nat_eq (n := 8) (k := 2980) (by norm_num) (by norm_num)

private lemma floor_exp_9 : Nat.floor (Real.exp (9 : ℝ)) = 8103 := by
  simpa using floor_exp_nat_eq (n := 9) (k := 8103) (by norm_num) (by norm_num)

private theorem sharedGrid1_small_check :
    (match SharedDataInternal.sharedGrid1.bins.get 1 with | some b => checkSmallBinBox 1 2 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 2 with | some b => checkSmallBinBox 2 7 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 3 with | some b => checkSmallBinBox 7 20 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 4 with | some b => checkSmallBinBox 20 54 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 5 with | some b => checkSmallBinBox 54 148 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 6 with | some b => checkSmallBinBox 148 403 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 7 with | some b => checkSmallBinBox 403 1096 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 8 with | some b => checkSmallBinBox 1096 2980 b | none => false) = true ∧
    (match SharedDataInternal.sharedGrid1.bins.get 9 with | some b => checkSmallBinBox 2980 8103 b | none => false) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem sharedGrid1_small_valid :
    PrimeGridValid SharedDataInternal.sharedGrid1 9 := by
  rcases sharedGrid1_small_check with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨by decide, fun j hj1 hj9 => ?_⟩
  have hstep : SharedDataInternal.sharedGrid1.stepInv = 1 := rfl
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by lia
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 1 with
    | none => simp [hget] at h1
    | some b =>
      simp only [hget] at h1
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep])
        (by simp [binHi, hstep, floor_exp_1]) (by decide) (by decide) h1⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 2 with
    | none => simp [hget] at h2
    | some b =>
      simp only [hget] at h2
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_1])
        (by simp [binHi, hstep, floor_exp_2]) (by decide) (by decide) h2⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 3 with
    | none => simp [hget] at h3
    | some b =>
      simp only [hget] at h3
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_2])
        (by simp [binHi, hstep, floor_exp_3]) (by decide) (by decide) h3⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 4 with
    | none => simp [hget] at h4
    | some b =>
      simp only [hget] at h4
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_3])
        (by simp [binHi, hstep, floor_exp_4]) (by decide) (by decide) h4⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 5 with
    | none => simp [hget] at h5
    | some b =>
      simp only [hget] at h5
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_4])
        (by simp [binHi, hstep, floor_exp_5]) (by decide) (by decide) h5⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 6 with
    | none => simp [hget] at h6
    | some b =>
      simp only [hget] at h6
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_5])
        (by simp [binHi, hstep, floor_exp_6]) (by decide) (by decide) h6⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 7 with
    | none => simp [hget] at h7
    | some b =>
      simp only [hget] at h7
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_6])
        (by simp [binHi, hstep, floor_exp_7]) (by decide) (by decide) h7⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 8 with
    | none => simp [hget] at h8
    | some b =>
      simp only [hget] at h8
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_7])
        (by simp [binHi, hstep, floor_exp_8]) (by decide) (by decide) h8⟩
  · cases hget : SharedDataInternal.sharedGrid1.bins.get 9 with
    | none => simp [hget] at h9
    | some b =>
      simp only [hget] at h9
      exact ⟨b, rfl, primeBinValid_of_checkSmallBinBox (by simp [binLo, hstep, floor_exp_8])
        (by simp [binHi, hstep, floor_exp_9]) (by decide) (by decide) h9⟩

theorem primeBinValid_of_grh_large
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j : ℕ} {box : PrimeBinData}
    (hlo : 47 ≤ binLo stepInv j)
    (hcnt0 : 0 ≤ box.countSci.mant)
    (hcnt : (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        40 * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        40 * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j ≤ box.countSci.val)
    (hmass : Real.log (binHi stepInv j / binLo stepInv j) +
        522 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ))
    (hsq : ((box.massHi : ℝ) / (SCALE : ℝ)) * Real.exp (-binLo stepInv j) ≤
        (box.squareMassHi : ℝ) / (SCALE : ℝ))
    (hs0 : 0 ≤ box.survivalLo)
    (hsLo : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          522 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))))
    (hsHi : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          522 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j))) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ)) :
    PrimeBinValid stepInv j box := by
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hcnt_ok := oddPrimeBinCount_sciHi_of_grh_large hGRH hlo hle hcnt0 hcnt
  have hm_abs := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_large hGRH hlo hle).2
  have hm_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.massHi : ℝ) / (SCALE : ℝ) := by linarith
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinSquareMass_le_mass_mul_exp_neg _ _).trans
      ((mul_le_mul_of_nonneg_right hm_ok (Real.exp_pos _).le).trans hsq)
  have hsurv_bds := oddPrimeBinSurvival_bounds_of_grh_large hGRH hlo hle
  refine ⟨hcnt_ok, hm_ok, hsq_ok, hs0, ⟨hsLo.trans hsurv_bds.1, hsurv_bds.2.trans hsHi⟩⟩

theorem primeBinValid_of_grh_mid
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j : ℕ} {box : PrimeBinData}
    (hlo : 28 ≤ binLo stepInv j)
    (hcnt0 : 0 ≤ box.countSci.mant)
    (hcnt : (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        45 * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        45 * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j ≤ box.countSci.val)
    (hmass : Real.log (binHi stepInv j / binLo stepInv j) +
        587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ))
    (hsq : ((box.massHi : ℝ) / (SCALE : ℝ)) * Real.exp (-binLo stepInv j) ≤
        (box.squareMassHi : ℝ) / (SCALE : ℝ))
    (hs0 : 0 ≤ box.survivalLo)
    (hsLo : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))))
    (hsHi : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j))) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ)) :
    PrimeBinValid stepInv j box := by
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hcnt_ok : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci :=
    ⟨hcnt0, (oddPrimeBinCount_bounds_of_grh_mid hGRH hlo hle).2.trans hcnt⟩
  have hm_abs := abs_le.mp (abs_oddPrimeBinMass_sub_log_div_of_grh_mid hGRH hlo hle).2
  have hm_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.massHi : ℝ) / (SCALE : ℝ) := by linarith
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinSquareMass_le_mass_mul_exp_neg _ _).trans
      ((mul_le_mul_of_nonneg_right hm_ok (Real.exp_pos _).le).trans hsq)
  have hexp_u : (2 : ℝ) < Real.exp (binLo stepInv j) :=
    lt_of_lt_of_le (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      (Real.exp_le_exp.mpr (by linarith))
  have h1m_pos : 0 < 1 - 1 / (Real.exp (binLo stepInv j) - 1) := by
    have : 1 / (Real.exp (binLo stepInv j) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hsurv_lo : Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
      587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
      (1 - 1 / (Real.exp (binLo stepInv j) - 1)))) ≤
      oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    have hdiv : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) /
        (1 - 1 / (Real.exp (binLo stepInv j) - 1)) ≤
        (Real.log (binHi stepInv j / binLo stepInv j) +
          587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j)) /
        (1 - 1 / (Real.exp (binLo stepInv j) - 1)) :=
      div_le_div_of_nonneg_right (by linarith [hm_abs.2]) h1m_pos.le
    exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans
      (oddPrimeBinSurvival_ge_of_exp_lo (by linarith))
  have hsurv_hi : oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) ≤
      Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
        587 / (Real.exp (binLo stepInv j / 4) * binLo stepInv j))) :=
    (oddPrimeBinSurvival_le_exp_neg_mass _ _).trans (Real.exp_le_exp.mpr (by linarith [hm_abs.1]))
  refine ⟨hcnt_ok, hm_ok, hsq_ok, hs0, ⟨hsLo.trans hsurv_lo, hsurv_hi.trans hsHi⟩⟩

end BuchstabSwitchingK2.FiniteSlabs
