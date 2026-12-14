import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMHeckeAnalytic
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYHeckePrimeIdeal
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealDesmooth

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardContinuation

open NumberField CMGold Filter Topology MeasureTheory Complex
open scoped Classical

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def remainder (t : ℝ) : ℂ :=
  (Set.Ioi (1:ℝ)).indicator
    (fun x => qDirSum (idealOne K) ⌊x⌋₊ - (x:ℂ) * dedekindZeta_residue K) t

def regularPart (s : ℂ) : ℂ :=
  (dedekindZeta_residue K : ℂ) + s * mellin (remainder K) (-s)

private theorem principal_sum (N : ℕ) :
    qDirSum (idealOne K) N = ((idealBall K N).card : ℂ) := by
  rw [qDirSum_eq_sum_qDirCoeff, qDirCoeff_idealOne, card_idealBall_eq_sum_qRepCount, Nat.cast_sum]

variable {δ C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
  (hcount : ∀ N : ℕ, 1 ≤ N →
    |((idealBall K N).card : ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤ C * (N:ℝ)^(1-δ))

include hδ' hC hcount in
theorem remainder_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖remainder K t‖ ≤ (C + dedekindZeta_residue K) * t^(1-δ) := by
  have hC0 := zero_le_one.trans hC
  have hr := dedekindZeta_residue_pos K
  by_cases h : t ∈ Set.Ioi (1:ℝ)
  · have ht1 : 1 ≤ t := le_of_lt h
    have hN : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa)
    have hδ0 : 0 ≤ 1-δ := by linarith
    have hf := Nat.floor_le ht
    have hf' := Nat.lt_floor_add_one t
    rw [remainder, Set.indicator_of_mem h, principal_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    let R := dedekindZeta_residue K
    calc
      _ ≤ |((idealBall K ⌊t⌋₊).card : ℝ) - (⌊t⌋₊:ℝ) * R| + |(⌊t⌋₊:ℝ) * R - t * R| :=
        abs_sub_le _ _ _
      _ ≤ C * t^(1-δ) + R * t^(1-δ) := by
        apply add_le_add
        · exact (hcount _ hN).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hf hδ0) hC0)
        · rw [← sub_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hf), abs_of_pos hr, mul_comm]
          exact mul_le_mul_of_nonneg_left ((by linarith : -((⌊t⌋₊:ℝ) - t) ≤ 1).trans
            (Real.one_le_rpow ht1 hδ0)) hr.le
      _ = _ := (add_mul _ _ _).symm
  · rw [remainder, Set.indicator_of_notMem h, norm_zero]
    exact mul_nonneg (add_nonneg hC0 hr.le) (Real.rpow_nonneg ht _)

include hδ' hC hcount in
private theorem mellin_remainder {s : ℂ} (hs : 1-δ < s.re) :
    MellinConvergent (remainder K) (-s) ∧ DifferentiableAt ℂ (mellin (remainder K)) (-s) := by
  let M := C + dedekindZeta_residue K
  have hM : 0 ≤ M := add_nonneg (zero_le_one.trans hC) (dedekindZeta_residue_pos K).le
  have hm : Measurable (remainder K) :=
    ((measurable_qDirSum_floor (idealOne K)).sub
      (Complex.measurable_ofReal.mul_const _)).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn (remainder K) (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0:ℝ) (x+1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith))
    refine ⟨Set.Ioo (0:ℝ) (x+1), hmem, ?_⟩
    have hi : IntegrableOn (fun _ : ℝ => M*(x+1)^(1-δ)) (Set.Ioo (0:ℝ) (x+1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hi.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (remainder_bound K hδ' hC hcount ht.1.le).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le (by linarith)) hM)
  have htop : remainder K =O[atTop] (fun t : ℝ => t ^ (-(-(1-δ)))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact remainder_bound K hδ' hC hcount ht
  have hbot : remainder K =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re-1))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht
    simp [remainder,not_lt.mpr ht.le]
  have h₁ : (-s).re < -(1-δ) := by rw [neg_re]; linarith
  have h₂ : -s.re-1 < (-s).re := by rw [neg_re]; linarith
  exact ⟨mellinConvergent_of_isBigO_rpow hloc htop h₁ hbot h₂,
    mellin_differentiableAt_of_isBigO_rpow hloc htop h₁ hbot h₂⟩

include hδ' hC hcount in
theorem analytic_regularPart :
    AnalyticOnNhd ℂ (regularPart K) {s : ℂ | 1-δ < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hd := (mellin_remainder K hδ' hC hcount hs).2.comp s differentiableAt_id.neg
  exact (differentiableAt_const _).add (differentiableAt_id.mul hd) |>.differentiableWithinAt

private theorem main_mellin (r : ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin ((Set.Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ) * r)) (-s) (r/(s-1)) := by
  have hpow : (-s).re < -1 := by rw [neg_re]; linarith
  have hsub : Set.Ioi (1:ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi zero_le_one
  have he : (fun t : ℝ => (t:ℂ)^(-s-1) •
      (Set.Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ)*r) t) =
      (Set.Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ)^(-s)*r) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1:ℝ)
    · have ht0 := (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne')
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, ← mul_assoc]
      have ht' := Complex.cpow_add (-s-1) 1 ht0
      rw [sub_add_cancel, Complex.cpow_one] at ht'
      rw [ht']
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  unfold HasMellin MellinConvergent mellin
  rw [he, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict_of_subset hsub, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset hsub]
  refine ⟨(integrableOn_Ioi_cpow_of_lt hpow zero_lt_one).mul_const _, ?_⟩
  rw [integral_mul_const,integral_Ioi_cpow_of_lt hpow zero_lt_one, Complex.ofReal_one,
    Complex.one_cpow, show -s+1 = -(s-1) by ring, neg_div_neg_eq, one_div]
  ring

include hδ hδ' hC hcount in
theorem dedekindZeta_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = regularPart K s + (dedekindZeta_residue K:ℂ)/(s-1) := by
  let r := (dedekindZeta_residue K : ℂ)
  have h := main_mellin r hs
  have hrem := (mellin_remainder K hδ' hC hcount (s:=s) (by linarith)).1
  have hadd := (hasMellin_add hrem h.1).2
  have heq : (fun t => remainder K t + (Set.Ioi (1:ℝ)).indicator (fun t : ℝ => (t:ℂ)*r) t)
      = (Set.Ioi (1:ℝ)).indicator (fun t => qDirSum (idealOne K) ⌊t⌋₊) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1:ℝ) <;> simp [remainder,r,ht]
  rw [heq, h.2, ← qTail_eq_mellin _ zero_le_one] at hadd
  have hdir := qLFunction_eq_LSeries (norm_idealOne_le_one (K:=K)) hs
  rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_dedekindZeta] at hdir
  have hs1 : s-1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  rw [← hdir, qLFunction, hadd, regularPart]
  dsimp only [r]
  field_simp
  ring

end
end MaynardContinuation

namespace MaynardContinuation

open NumberField CMGold Filter Topology MeasureTheory Complex Finset
open scoped Classical

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def countKernel (s : ℂ) (t : ℝ) : ℂ :=
  (qDirSum (idealOne K) ⌊t⌋₊ - (t : ℂ) * dedekindZeta_residue K) * (t : ℂ)^(-(s+1))

def countTail (N : ℝ) (s : ℂ) : ℂ := ∫ t in Set.Ioi N, countKernel K s t

theorem countTail_mellin (s : ℂ) : countTail K 1 s = mellin (remainder K) (-s) := by
  unfold mellin remainder
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset
    (Set.Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul, countKernel, show -s-1 = -(s+1) by ring]
  exact mul_comm _ _

variable {δ C : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
  (hcount : ∀ N : ℕ, 1 ≤ N →
    |((idealBall K N).card : ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤ C * (N:ℝ)^(1-δ))

include hδ' hC hcount

private theorem countKernel_major {s : ℂ} {t : ℝ} (ht : 1 < t) :
    ‖countKernel K s t‖ ≤ (C + dedekindZeta_residue K) * t ^ ((1-δ)-s.re-1) := by
  have ht0 := zero_lt_one.trans ht
  have h := remainder_bound K hδ' hC hcount ht0.le
  rw [remainder, Set.indicator_of_mem (show t ∈ Set.Ioi (1:ℝ) from ht)] at h
  rw [countKernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re,add_re,one_re]
  exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht0.le _)).trans_eq (by
    rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring)

private theorem countKernel_integrable {s : ℂ} (hs : 1-δ < s.re) :
    IntegrableOn (countKernel K s) (Set.Ioi 1) := by
  have hi := (integrableOn_Ioi_rpow_of_lt
    (show (1-δ)-s.re-1 < -1 from by linarith) zero_lt_one).const_mul (C + dedekindZeta_residue K)
  have hm : Measurable (countKernel K s) := by
    unfold countKernel
    exact ((measurable_qDirSum_floor (idealOne K)).sub
      (Complex.measurable_ofReal.mul_const _)).mul (Complex.measurable_ofReal.pow_const _)
  refine hi.mono' hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact countKernel_major K hδ' hC hcount ht

theorem countTail_bound {s : ℂ} (hs : 1-δ < s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖countTail K u s‖ ≤
      (C + dedekindZeta_residue K) * u ^ ((1-δ)-s.re) / (s.re-(1-δ)) := by
  have hp : (1-δ)-s.re-1 < -1 := by linarith
  have hu0 := zero_lt_one.trans_le hu
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu0).const_mul (C + dedekindZeta_residue K)
  apply le_trans (norm_integral_le_of_norm_le (f:=countKernel K s) hi ?_)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu0, sub_add_cancel,
      show (1-δ)-s.re = -(s.re-(1-δ)) from by ring, neg_div_neg_eq, mul_div_assoc]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact countKernel_major K hδ' hC hcount (hu.trans_lt ht)

theorem regularPart_cutoff {s : ℂ} (hs : 1-δ < s.re) {N : ℕ} (hN : 1 ≤ N) :
    regularPart K s = (dedekindZeta_residue K : ℂ) +
      ((∑ n ∈ Icc 1 N, (qRepCount K n : ℂ)*(n:ℂ)^(-s)) -
        ((idealBall K N).card:ℂ) * (N:ℂ)^(-s)) -
      (dedekindZeta_residue K:ℂ) * s * (∫ t in (1:ℝ)..N, (t:ℂ)^(-s)) +
      s * countTail K N s := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsum (n : ℕ) : (∑ i ∈ Icc 1 n, (qRepCount K i:ℂ)) =
      qDirSum (idealOne K) n := by rw [qDirSum_eq_sum_qDirCoeff, qDirCoeff_idealOne]
  have h0 : (qRepCount K 0:ℂ) = 0 := by simp [qRepCount,idealLayer_zero]
  have hab := OAI.LargePrimeGaps.weighted_sum_abel (f:=fun n => (qRepCount K n:ℂ))
    h0 hN (s:=s) (by linarith)
  have hi := countKernel_integrable K hδ' hC hcount hs
  have hI : IntervalIntegrable (countKernel K s) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hJ : IntervalIntegrable (fun t : ℝ => (dedekindZeta_residue K:ℂ)*(t:ℂ)^(-s)) volume 1 N := by
    apply IntervalIntegrable.const_mul
    apply intervalIntegral.intervalIntegrable_cpow
    right
    rw [Set.uIcc_of_le hNR]
    simp
  have hcomb : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, (qRepCount K n:ℂ)) *
      (t:ℂ)^(-(s+1))) = (countTail K 1 s - countTail K N s) +
      (dedekindZeta_residue K:ℂ) * (∫ t in (1:ℝ)..N, (t:ℂ)^(-s)) := by
    rw [countTail, countTail, intervalIntegral.integral_Ioi_sub_Ioi hi hNR,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI hJ]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    have ht0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht.1).ne'
    simp only [hsum, countKernel]
    have hp : (t:ℂ)^(-s) = (t:ℂ)^(-(s+1))*(t:ℂ) := by
      have h := Complex.cpow_add (-(s+1)) 1 ht0
      rwa [show -(s+1)+1 = -s by ring, cpow_one] at h
    rw [hp]
    ring
  rw [hcomb, ← Nat.cast_sum, ← card_idealBall_eq_sum_qRepCount] at hab
  rw [regularPart, ← countTail_mellin, hab]
  ring

theorem regularPart_bound {s : ℂ} (hs : 1-δ < s.re) :
    ‖regularPart K s‖ ≤ dedekindZeta_residue K +
      ‖s‖*((C + dedekindZeta_residue K)/(s.re-(1-δ))) := by
  rw [regularPart, ← countTail_mellin]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_of_nonneg (dedekindZeta_residue_pos K).le, norm_mul]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Real.one_rpow,mul_one] using countTail_bound K hδ' hC hcount hs le_rfl

omit hδ' hC hcount in
private theorem dirichlet_sum_bound {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : ℂ), 1-η ≤ s.re → ∀ N : ℕ,
      ‖∑ n ∈ Icc 1 N, (qRepCount K n:ℂ)*(n:ℂ)^(-s)‖ ≤ A*(N:ℝ)^(2*η) := by
  let w := fun n : ℕ => (qRepCount K n:ℝ)*(n:ℝ)^(-1-η)
  have hw (n) : 0 ≤ w n := by unfold w; positivity
  have hsum : Summable w := by
    refine (LSeriesSummable_qRepCount K (s := ((1+η:ℝ):ℂ))
      (by simpa using hη)).norm.congr ?_
    intro n
    by_cases hn : n = 0
    · simp [hn,w,qRepCount,idealLayer_zero]
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [w,LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn', ofReal_re,
      div_eq_mul_inv, ← Real.rpow_neg hn'.le]
    congr 2
    ring
  refine ⟨∑' n, w n, tsum_nonneg hw, fun s hs N => ?_⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖(qRepCount K n:ℂ)*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, w n * (N:ℝ)^(2*η) := by
      refine sum_le_sum fun n hn => ?_
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hn0 := zero_lt_one.trans_le hn1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      rw [norm_mul,Complex.norm_natCast,← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
      calc
        _ ≤ (qRepCount K n:ℝ)*(n:ℝ)^(-1-η+2*η) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Nat.cast_nonneg _)
        _ ≤ _ := by
          rw [Real.rpow_add hn0,← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity)) (hw n)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ fun n _ => hw n) (by positivity)

omit hδ' hC hcount in
private theorem main_integral_bound {η : ℝ} (hη : 0 < η)
    {s : ℂ} (hs : 1-η ≤ s.re) (hs1 : 1 ≤ ‖s-1‖) {N : ℕ} (hN : 1 ≤ N) :
    ‖s * (∫ t in (1:ℝ)..N, (t:ℂ)^(-s))‖ ≤ 4*(N:ℝ)^(2*η) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hN'
  have hs0 : s ≠ 1 := by rintro rfl; norm_num at hs1
  have hn : (0:ℝ) ∉ Set.uIcc 1 (N:ℝ) := by rw [Set.uIcc_of_le hN']; simp
  have h₁ : 1 ≤ ‖-s+1‖ := by rw [show -s+1 = -(s-1) by ring,norm_neg]; exact hs1
  have h₂ : ‖s‖ / ‖-s+1‖ ≤ 2 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le h₁)).mpr
    have hh := norm_sub_le (-s+1) 1
    rw [add_sub_cancel_right, norm_neg,norm_one] at hh
    linarith
  have h₃ : ‖(N:ℂ)^(-s+1) - 1‖ ≤ 2*(N:ℝ)^(2*η) := by
    apply (norm_sub_le _ _).trans
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP,
      Complex.add_re, neg_re, one_re, norm_one, two_mul]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le hN' (by linarith))
      (Real.one_le_rpow hN' (by positivity))
  rw [integral_cpow (.inr ⟨fun h => hs0 (neg_injective h),hn⟩),Complex.ofReal_one,Complex.one_cpow,
    Complex.ofReal_natCast,norm_mul,norm_div,← mul_div_assoc,mul_div_right_comm]
  exact (mul_le_mul h₂ h₃ (norm_nonneg _) (by norm_num)).trans_eq (by ring)

include hδ in
omit hδ' in
private theorem boundary_term {η : ℝ} (hη : 0 < η) {s : ℂ}
    (hs : 1-η ≤ s.re) {N : ℕ} (hN : 1 ≤ N) :
    ‖((idealBall K N).card:ℂ) * (N:ℂ)^(-s)‖ ≤
      (C + dedekindZeta_residue K) * (N:ℝ)^(2*η) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hN'
  have hr := dedekindZeta_residue_pos K
  have hC0 := zero_le_one.trans hC
  have hball : ((idealBall K N).card:ℝ) ≤ (C + dedekindZeta_residue K) * N := by
    have hc := (abs_le.mp (hcount N hN)).2
    have hpow : (N:ℝ)^(1-δ) ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN' (show 1-δ ≤ 1 from by linarith)
    linarith only [hc,mul_le_mul_of_nonneg_left hpow hC0]
  rw [norm_mul,Complex.norm_natCast,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
  refine (mul_le_mul_of_nonneg_right hball (by positivity : 0 ≤ (N:ℝ)^(-s.re))).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hC0 hr.le)
  calc
    _ = (N:ℝ)^(1+ -s.re) := by rw [Real.rpow_add hNP, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN' (by linarith)

include hδ

private theorem bound_with_cutoff {η : ℝ} (hη : 0 < η) (hu : η ≤ δ/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : ℂ) (N : ℕ), 1 - η ≤ s.re → 1 ≤ N → ‖s‖ ≤ (N:ℝ)^δ →
      ‖regularPart K s‖ ≤ B * (N:ℝ)^(2*η) := by
  let R := dedekindZeta_residue K
  let M := C+R
  have hr : 0 < R := dedekindZeta_residue_pos K
  have hM : 0 < M := add_pos (zero_lt_one.trans_le hC) hr
  obtain ⟨A,hA,hdir⟩ := dirichlet_sum_bound K hη
  let B := A + 5*R + M + 2*(2*M/δ)
  refine ⟨B,by unfold B; positivity,?_⟩
  intro s N hs hN hNs
  have hsδ : 1-δ < s.re := by linarith
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hpow := Real.one_le_rpow hNR (by positivity : 0 ≤ 2*η)
  have hgap := sub_pos.mpr hsδ
  have hfrac : M/(s.re-(1-δ)) ≤ 2*M/δ := by
    rw [div_le_div_iff₀ hgap hδ]
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : δ ≤ 2*(s.re-(1-δ))) hM.le]
  by_cases hs1 : 1 ≤ ‖s-1‖
  · have htail : ‖s * countTail K N s‖ ≤ (2*M/δ) * (N:ℝ)^(2*η) := by
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (countTail_bound K hδ' hC hcount hsδ hNR) (norm_nonneg _)).trans ?_
      change ‖s‖ * (M * (N:ℝ)^((1-δ)-s.re) / (s.re-(1-δ))) ≤ _
      rw [show ‖s‖ * (M * (N:ℝ)^((1-δ)-s.re) / (s.re-(1-δ))) =
          M/(s.re-(1-δ)) * (‖s‖ * (N:ℝ)^((1-δ)-s.re)) by ring]
      apply mul_le_mul hfrac _ (by positivity) (by positivity)
      refine (mul_le_mul_of_nonneg_right hNs (by positivity : 0 ≤ (N:ℝ)^((1-δ)-s.re))).trans ?_
      rw [← Real.rpow_add hNP]
      exact Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
    have hint : ‖(R:ℂ) * s * (∫ t in (1:ℝ)..N, (t:ℂ)^(-s))‖ ≤ R*(4*(N:ℝ)^(2*η)) := by
      rw [mul_assoc,norm_mul,Complex.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (main_integral_bound hη hs hs1 hN) hr.le
    rw [regularPart_cutoff K hδ' hC hcount hsδ hN]
    refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_sub_le _ _) htail) ?_)
    refine (add_le_add (add_le_add (norm_add_le _ _) hint) le_rfl).trans ?_
    rw [Complex.norm_of_nonneg hr.le]
    refine (add_le_add (add_le_add (add_le_add le_rfl ((norm_sub_le _ _).trans
      (add_le_add (hdir s hs N) (boundary_term K hδ hC hcount hη hs hN)))) le_rfl) le_rfl).trans ?_
    change R + (A*(N:ℝ)^(2*η) + M*(N:ℝ)^(2*η)) +
      R*(4*(N:ℝ)^(2*η)) + (2*M/δ)*(N:ℝ)^(2*η) ≤ B*(N:ℝ)^(2*η)
    have hR := le_mul_of_one_le_right hr.le hpow
    have hmore : 0 ≤ 2*M/δ*(N:ℝ)^(2*η) := by positivity
    unfold B
    linarith only [hR,hmore]
  · have hs2 : ‖s‖ ≤ 2 := by
      have hh := norm_add_le (s-1) 1
      rw [sub_add_cancel, norm_one] at hh
      linarith
    refine (regularPart_bound K hδ' hC hcount hsδ).trans ?_
    calc
      _ ≤ R + 2 * (2*M/δ) := by
        exact add_le_add le_rfl (mul_le_mul hs2 hfrac (div_nonneg hM.le hgap.le) (by norm_num))
      _ ≤ B := by unfold B; linarith
      _ ≤ _ := le_mul_of_one_le_right (by unfold B; positivity) hpow

theorem regularPart_small_power {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1 - δ*ε/2 ≤ s.re →
      ‖regularPart K s‖ ≤ B * (‖s‖+2)^ε := by
  let η := δ*ε/2
  have hη : 0 < η := by unfold η; positivity
  have hu : η ≤ δ/2 := div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hδ.le hε') (by norm_num)
  obtain ⟨B,hB,hb⟩ := bound_with_cutoff K hδ hδ' hC hcount hη hu
  refine ⟨B*2^(2*η),by positivity,?_⟩
  intro s hs
  let x := ‖s‖+2
  have hx : 1 ≤ x := by unfold x; linarith [norm_nonneg s]
  have hx0 := zero_lt_one.trans_le hx
  let y := x^(1/δ)
  have hy : 1 ≤ y := Real.one_le_rpow hx (by positivity)
  have hy0 := zero_lt_one.trans_le hy
  let N := ⌈y⌉₊
  have hNy : y ≤ (N:ℝ) := Nat.le_ceil _
  have hN : (1:ℝ) ≤ N := hy.trans hNy
  have hNu : (N:ℝ) ≤ 2*y := by unfold N; linarith [Nat.ceil_lt_add_one hy0.le]
  have hNs : ‖s‖ ≤ (N:ℝ)^δ := by
    calc
      _ ≤ x := by unfold x; linarith
      _ = y^δ := by unfold y; rw [← Real.rpow_mul hx0.le,one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow hy0.le hNy hδ.le
  refine (hb s N hs (by exact_mod_cast hN) hNs).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hNu (by positivity : 0 ≤ 2*η)) hB.le).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy0.le, ← mul_assoc]
  unfold y
  rw [← Real.rpow_mul hx0.le,show 1/δ*(2*η)=ε by unfold η; field_simp]

theorem deriv_regularPart_small_power {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1 - δ*ε/4 ≤ s.re →
      ‖regularPart K s‖ ≤ B * (‖s‖+2)^ε ∧
      ‖deriv (regularPart K) s‖ ≤ B * (‖s‖+2)^ε := by
  obtain ⟨B,hB,hb⟩ := regularPart_small_power K hδ hδ' hC hcount hε hε'
  let r := δ*ε/4
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ δ/4 := div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hδ.le hε') (by norm_num)
  refine ⟨B+B*2^ε/r, by positivity, ?_⟩
  intro s hs
  change 1-r ≤ s.re at hs
  have hre (z : ℂ) (hz : dist z s ≤ r) : 1-δ*ε/2 ≤ z.re ∧ 1-δ < z.re := by
    have h := Complex.re_le_norm (s-z)
    rw [sub_re, ← dist_eq_norm,dist_comm] at h
    have he : δ*ε/2 = 2*r := by unfold r; ring
    constructor <;> linarith
  constructor
  · exact (hb s (hre s (by simpa using hr.le)).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hdiff : DiffContOnCl ℂ (regularPart K) (Metric.ball s r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact fun z hz => ((analytic_regularPart K hδ' hC hcount z (hre z hz).2).differentiableAt).differentiableWithinAt
  have hcircle (z) (hz : z ∈ Metric.sphere s r) :
      ‖regularPart K z‖ ≤ B*2^ε*(‖s‖+2)^ε := by
    have he := Metric.mem_sphere.mp hz
    have hn : ‖z‖ + 2 ≤ 2*(‖s‖+2) := by
      have h : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      linarith only [he,h,hr',hδ',norm_nonneg s]
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
    exact (hb z (hre z he.le).1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hB.le)
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hcircle).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity)

end
end MaynardContinuation

namespace MaynardIdealAnalytic

open NumberField Filter
open scoped Topology

private theorem term_exponential {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    LSeries.term f s n = f n * Complex.exp (-(Real.log (n:ℝ) : ℂ) * s) := by
  have hlog : Complex.log (n:ℂ) = (Real.log (n:ℝ) : ℂ) := (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    hlog, div_eq_mul_inv, neg_mul, Complex.exp_neg]

private theorem real_term {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) {b : ℝ} (hf : f n = (b:ℂ)) (σ t : ℝ) :
    (LSeries.term f ((σ:ℂ) + t * Complex.I) n).re =
      b * Real.exp (-Real.log (n:ℝ) * σ) * Real.cos (Real.log (n:ℝ) * t) := by
  rw [term_exponential hn, hf, Complex.mul_re, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one, neg_mul, Real.cos_neg, mul_assoc]

variable (K : Type*) [Field K] [NumberField K]

theorem log_derivative_three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (dedekindZeta K) σ / dedekindZeta K σ).re +
      4 * (-deriv (dedekindZeta K) (σ + t * Complex.I) / dedekindZeta K (σ + t * Complex.I)).re +
      (-deriv (dedekindZeta K) (σ + 2*t * Complex.I) / dedekindZeta K (σ + 2*t * Complex.I)).re := by
  let S := fun u : ℝ => (σ:ℂ) + u*Complex.I
  have hS (u : ℝ) : 1 < (S u).re := by simpa [S] using hσ
  have H (u : ℝ) : HasSum (fun n => (LSeries.term (lambdaCoeff K) (S u) n).re)
      (-deriv (dedekindZeta K) (S u) / dedekindZeta K (S u)).re := by
    rw [minus_log_derivative_eq K (hS u)]
    exact Complex.hasSum_re (lambda_summable K (hS u)).LSeriesHasSum
  have h0 : S 0 = σ := by simp [S]
  have h2 : S (2*t) = σ + 2*t*Complex.I := by simp [S]
  have h := (((H 0).mul_left 3).add ((H t).mul_left 4)).add (H (2*t))
  suffices hpos : 0 ≤ 3 * (-deriv (dedekindZeta K) (S 0) / dedekindZeta K (S 0)).re +
      4 * (-deriv (dedekindZeta K) (S t) / dedekindZeta K (S t)).re +
      (-deriv (dedekindZeta K) (S (2*t)) / dedekindZeta K (S (2*t))).re by
    rw [h0,h2] at hpos
    exact hpos
  apply hasSum_le _ (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero) h
  intro n
  by_cases hn : n = 0
  · subst n; simp
  simp only [S, real_term hn (lambdaCoeff_eq_ofReal K n), mul_zero, Real.cos_zero, mul_one]
  rw [show Real.log (n:ℝ) * (2*t) = 2*(Real.log (n:ℝ)*t) by ring,Real.cos_two_mul]
  have hsq := mul_nonneg (mul_nonneg (lambdaReal_nonneg K n) (Real.exp_pos (-Real.log (n:ℝ)*σ)).le)
    (sq_nonneg (Real.cos (Real.log (n:ℝ)*t) + 1))
  linarith only [hsq]

private theorem real_series {f : ℕ → ℂ} {g : ℕ → ℝ} {σ : ℝ}
    (hs : LSeriesSummable f σ) (h0 : g 0 = 0) (hfg : ∀ n ≠ 0, f n = (g n : ℂ)) :
    HasSum (fun n => g n * Real.exp (-Real.log (n:ℝ) * σ)) (LSeries f σ).re ∧
      ((LSeries f σ).re : ℂ) = LSeries f σ := by
  have h : HasSum (fun n => ((g n * Real.exp (-Real.log (n:ℝ) * σ) : ℝ) : ℂ)) (LSeries f σ) := by
    apply (show HasSum (LSeries.term f σ) _ from hs.LSeriesHasSum).congr_fun
    intro n
    by_cases hn : n=0
    · subst n; simp [h0]
    rw [term_exponential hn, hfg n hn, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg]
  have hr : HasSum (fun n => g n * Real.exp (-Real.log (n:ℝ) * σ)) (LSeries f σ).re := by
    simpa only [Complex.ofReal_re] using Complex.hasSum_re h
  exact ⟨hr,(Complex.hasSum_ofReal.mpr hr).unique h⟩

private noncomputable def countIdeal (n : ℕ) : ℝ :=
  if n=0 then 0 else Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

private theorem countIdeal_cast (n : ℕ) (hn : n ≠ 0) : a K n = (countIdeal K n : ℂ) := by
  simp [countIdeal,a,hn]

private theorem zeta_real_series {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n => countIdeal K n * Real.exp (-Real.log (n:ℝ) * σ)) (dedekindZeta K σ).re ∧
      ((dedekindZeta K σ).re : ℂ) = dedekindZeta K σ :=
  real_series (idealLSeriesSummable K hσ) (by simp [countIdeal]) (countIdeal_cast K)

private theorem deriv_real_series {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ => Real.log (n:ℝ) * countIdeal K n * Real.exp (-Real.log (n:ℝ) * σ))
      (-deriv (dedekindZeta K) σ).re ∧
      ((-deriv (dedekindZeta K) σ).re : ℂ) = -deriv (dedekindZeta K) σ := by
  rw [dedekindZeta_deriv K (s := σ) hσ, neg_neg]
  refine real_series (g := fun n : ℕ => Real.log (n:ℝ) * countIdeal K n) (idealLogSummable K hσ) (by simp) ?_
  intro n hn
  rw [countIdeal_cast K n hn, Complex.ofReal_mul, Complex.ofReal_log (Nat.cast_nonneg _)]
  rfl

theorem zeta_real_tangent {σ τ : ℝ} (hσ : 1 < σ) (hτ : 1 < τ) :
    (dedekindZeta K σ).re - (τ-σ) * (-deriv (dedekindZeta K) σ).re ≤
      (dedekindZeta K τ).re := by
  apply hasSum_le _ ((zeta_real_series K hσ).1.sub ((deriv_real_series K hσ).1.mul_left (τ-σ)))
    (zeta_real_series K hτ).1
  intro n
  let a := countIdeal K n
  let L := Real.log (n:ℝ)
  have ha : 0 ≤ a := by unfold a countIdeal; split <;> positivity
  calc
    _ = a * Real.exp (-L*σ) * (-(τ-σ)*L + 1) := by dsimp only [a,L]; ring
    _ ≤ a * Real.exp (-L*σ) * Real.exp (-(τ-σ)*L) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg ha (Real.exp_pos _).le)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show -L*σ + -(τ-σ)*L = -L*τ by ring]

private theorem scaled_tangent_limit (F D : ℝ → ℝ) (R : ℝ)
    (hF : Tendsto (fun s => (s-1)*F s) (𝓝[>] 1) (𝓝 R))
    (ht : ∀ σ τ, 1 < σ → 1 < τ → F σ - (τ-σ)*D σ ≤ F τ) :
    Tendsto (fun s => (s-1)^2 * D s) (𝓝[>] 1) (𝓝 R) := by
  let V := fun s => (s-1)*F s
  let W := fun s => (s-1)^2 * D s
  let shift := fun (u s : ℝ) => 1+u*(s-1)
  let Q := fun u s => (V s - V (shift u s)/u)/(u-1)
  have hshift {u s : ℝ} (hu : 0 < u) (hs : 1 < s) : 1 < shift u s :=
    lt_add_of_pos_right _ (mul_pos hu (sub_pos.mpr hs))
  have hQ {u : ℝ} (hu : 0 < u) (hu1 : u ≠ 1) :
      Tendsto (Q u) (𝓝[>] 1) (𝓝 (R/u)) := by
    have hs : Tendsto (shift u) (𝓝[>] 1) (𝓝[>] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · have h : Continuous (shift u) := by unfold shift; fun_prop
        simpa [shift] using h.continuousWithinAt (x:=1) (s:=Set.Ioi 1) |>.tendsto
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact hshift hu hs
    have he : (R - R/u)/(u-1) = R/u := by
      have hx := sub_ne_zero.mpr hu1
      field_simp
    have h := (hF.sub ((hF.comp hs).div_const u)).div_const (u-1)
    rw [he] at h
    exact h
  have hbound {u s : ℝ} (hu : 0 < u) (hs : 1 < s) :
      V s - V (shift u s)/u ≤ W s * (u-1) := by
    have h := mul_le_mul_of_nonneg_left (ht s (shift u s) hs (hshift hu hs)) (sub_pos.mpr hs).le
    have he : V (shift u s)/u = (s-1)*F (shift u s) := by
      rw [div_eq_iff hu.ne']
      change (1+u*(s-1)-1)*F (shift u s) = _
      ring
    rw [he]
    dsimp only [V,W,shift] at h ⊢
    linarith only [h]
  have hnear : Tendsto (fun u : ℝ => R/u) (𝓝 1) (𝓝 R) := by
    simpa using! (tendsto_const_nhds (x:=R) (f:=𝓝 (1:ℝ))).div tendsto_id one_ne_zero
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : ∀ᶠ u : ℝ in 𝓝[>] 1, 1 < u ∧ a < R/u := by
      filter_upwards [self_mem_nhdsWithin,
        (hnear.mono_left nhdsWithin_le_nhds).eventually_const_lt ha] with u hu hb
      exact ⟨hu,hb⟩
    obtain ⟨u,hu,hau⟩ := he.exists
    have hu0 := zero_lt_one.trans hu
    filter_upwards [self_mem_nhdsWithin,(hQ hu0 hu.ne').eventually_const_lt hau] with s hs hq
    exact hq.trans_le ((div_le_iff₀ (sub_pos.mpr hu)).mpr (hbound hu0 hs))
  · intro b hb
    have he : ∀ᶠ u : ℝ in 𝓝[<] 1, 0 < u ∧ u < 1 ∧ R/u < b := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
        (hnear.mono_left nhdsWithin_le_nhds).eventually_lt_const hb] with u hu hu0 hb'
      exact ⟨hu0,hu,hb'⟩
    obtain ⟨u,hu0,hu,hub⟩ := he.exists
    filter_upwards [self_mem_nhdsWithin,(hQ hu0 hu.ne).eventually_lt_const hub] with s hs hq
    exact ((le_div_iff_of_neg (sub_neg.mpr hu)).mpr (hbound hu0 hs)).trans_lt hq

theorem tendsto_negative_deriv_scaled :
    Tendsto (fun σ : ℝ => ((σ:ℂ)-1)^2 * (-deriv (dedekindZeta K) σ))
      (𝓝[>] 1) (𝓝 (dedekindZeta_residue K : ℂ)) := by
  have hreal : Tendsto (fun σ : ℝ => (σ-1) * (dedekindZeta K σ).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    simpa [Function.comp_def,Complex.mul_re] using h
  have hd := scaled_tangent_limit (fun σ => (dedekindZeta K σ).re)
    (fun σ => (-deriv (dedekindZeta K) σ).re) _ hreal (fun _ _ => zeta_real_tangent K)
  refine ((Complex.continuous_ofReal.tendsto _).comp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
    (deriv_real_series K hσ).2]

theorem tendsto_sub_one_mul_minus_log_derivative :
    Tendsto (fun σ : ℝ => ((σ:ℂ)-1) * (-deriv (dedekindZeta K) σ / dedekindZeta K σ))
      (𝓝[>] 1) (𝓝 1) := by
  have hc : (dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  have h := (tendsto_negative_deriv_scaled K).div (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) hc
  rw [div_self hc] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : 1 < σ := hσ
  have h1 : (σ:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ'.ne')
  have h2 := dedekindZeta_ne_zero_right K (s:=σ) hσ'
  dsimp only [Pi.div_apply]
  field_simp

end MaynardIdealAnalytic

namespace MaynardIdealAnalytic

open NumberField Finset Filter MaynardIdealMertens
open scoped Topology nonZeroDivisors

private noncomputable def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((-t * Real.log (n:ℝ) : ℝ) : ℂ))

private theorem phase_norm (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem phase_diff (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖phase t (n+1) - phase t n‖ ≤ |t| / (n:ℝ) := by
  let d := Real.log ((n:ℝ)+1) - Real.log (n:ℝ)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd : 0 ≤ d := sub_nonneg.mpr (Real.log_le_log hn' (by linarith))
  have hd' : d ≤ 1/(n:ℝ) := by
    unfold d
    rw [← Real.log_div (by positivity) hn'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have he : phase t (n+1) = phase t n * Complex.exp (Complex.I * ((-t*d : ℝ) : ℂ)) := by
    unfold phase d
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hd, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hd' (abs_nonneg t)

private theorem partial_summation (f z : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n * z n) = (∑ n ∈ Icc 1 N, f n) * z N -
      ∑ n ∈ range N, (∑ j ∈ Icc 1 n, f j) * (z (n+1) - z n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_range_succ,ih]
    ring

private theorem twist_mean_zero (t : ℝ) {f : ℕ → ℂ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N:ℂ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n * phase t n) / (N:ℂ)) atTop (𝓝 0) := by
  let S := fun N => ∑ n ∈ Icc 1 N, f n
  let u := fun n => S n * (phase t (n+1) - phase t n)
  have hmain : Tendsto (fun n : ℕ => S n * phase t n / (n:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h' := tendsto_zero_iff_norm_tendsto_zero.mp h
    simpa only [S,norm_div,norm_mul,phase_norm,mul_one] using h'
  have hdiff : Tendsto u atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp h).mul_const |t|
    rw [zero_mul] at ht
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    change ‖S n * (phase t (n+1)-phase t n)‖ ≤ ‖S n / (n:ℂ)‖ * |t|
    rw [norm_mul,norm_div,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (phase_diff t hn) (norm_nonneg _)).trans_eq (by ring)
  have hsum : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / (n:ℂ)) atTop (𝓝 0) := by
    refine hdiff.cesaro_smul.congr (fun n => ?_)
    rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul]
  have hb := hmain.sub hsum
  rw [sub_zero] at hb
  refine hb.congr (fun n => ?_)
  rw [partial_summation,sub_div]

private theorem twist_hasSum {f : ℕ → ℂ} {σ t : ℝ} {b : ℂ}
    (h : LSeriesHasSum f (σ + t * Complex.I) b) :
    LSeriesHasSum (fun n => f n * phase t n) σ b := by
  apply (show HasSum (LSeries.term f (σ + t * Complex.I)) b from h).congr_fun
  intro n
  by_cases hn : n = 0
  · subst n; simp
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlog : Complex.log (n:ℂ) = (Real.log (n:ℝ) : ℂ) := (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hn',
    Complex.cpow_def_of_ne_zero hn', hlog, div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg,
    ← Complex.exp_neg, mul_assoc, phase, ← Complex.exp_add]
  congr 2
  push_cast
  ring

variable (K : Type*) [Field K] [NumberField K]

theorem ideal_coeff_mean :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, a K n) / (N:ℂ)) atTop (𝓝 (dedekindZeta_residue K : ℂ)) := by
  have h : Tendsto (fun N : ℕ => ((boundedIdeals K N).card : ℝ) / N) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    have h' := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h'.congr (fun N => ?_)
    dsimp only [Function.comp_apply]
    congr 2
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    apply Equiv.subtypeEquivProp
    funext I
    apply propext
    simpa only [Nat.cast_le] using (mem_boundedIdeals (K := K) (I := I) (N := N)).symm
  refine h.ofReal.congr (fun N => ?_)
  rw [←sum_coeff_norm, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp only [a, Complex.norm_natCast, Complex.ofReal_natCast]

theorem tendsto_sub_one_mul_zeta_vertical {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun σ : ℝ => ((σ:ℂ)-1) * dedekindZeta K (σ+t*Complex.I)) (𝓝[>] 1) (𝓝 0) := by
  let c := (dedekindZeta_residue K : ℂ)
  let f := a K - c • (1 : ℕ → ℂ)
  have hf : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N:ℂ)) atTop (𝓝 0) := by
    have h := (ideal_coeff_mean K).sub_const c
    rw [show (dedekindZeta_residue K : ℂ) - c = 0 from sub_self _] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [f, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sum_sub_distrib,
      sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, sub_div, mul_div_cancel_left₀ _ hN']
  have hs (σ : ℝ) (hσ : 1 < σ) :
      LSeriesHasSum (fun n => f n * phase t n) σ
        (dedekindZeta K (σ+t*Complex.I) - c*riemannZeta (σ+t*Complex.I)) := by
    have hst : 1 < ((σ:ℂ) + t * Complex.I).re := by simpa using hσ
    exact twist_hasSum ((idealLSeriesSummable K hst).LSeriesHasSum.sub ((LSeriesHasSum_one hst).smul c))
  have hL := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div (twist_mean_zero t hf)
    (fun σ hσ => (hs σ hσ).LSeriesSummable)
  have hne : (1:ℂ) + t*Complex.I ≠ 1 := by simpa using ht
  have hz : Tendsto (fun σ : ℝ => ((σ:ℂ)-1) * (c*riemannZeta (σ+t*Complex.I))) (𝓝[>] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun σ : ℝ => riemannZeta (σ+t*Complex.I)) 1 := by
      exact (differentiableAt_riemannZeta hne).continuousAt.comp (f := fun σ : ℝ => (σ:ℂ)+t*Complex.I)
        (by fun_prop)
    have hh := (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).sub_const (1:ℂ)
    have hb := hh.mul (hcont.const_mul c)
    simpa using! tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 1) hb
  have he := hL.add hz
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [(hs σ hσ).LSeries_eq]
  ring

end MaynardIdealAnalytic

namespace MaynardIdealAnalytic

open NumberField Filter
open scoped Topology

variable (K : Type*) [Field K] [NumberField K]

private noncomputable def Z (t σ : ℝ) : ℂ := dedekindZeta K (σ+t*Complex.I)

private noncomputable def D (t σ : ℝ) : ℂ :=
  -deriv (dedekindZeta K) (σ+t*Complex.I) / Z K t σ

private theorem hasDerivAt_vertical (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    HasDerivAt (Z K t) (-D K t σ * Z K t σ) σ := by
  have hst : 1 < ((σ:ℂ)+t*Complex.I).re := by simpa using hσ
  have hh : HasDerivAt (dedekindZeta K) (deriv (dedekindZeta K) (σ+t*Complex.I)) (σ+t*Complex.I) :=
    (LSeries_hasDerivAt (ideal_abscissa_lt K hst)).differentiableAt.hasDerivAt
  have hf := (hh.comp (σ:ℂ) ((hasDerivAt_id' (σ:ℂ)).add_const (t*Complex.I))).comp_ofReal
  apply hf.congr_deriv
  have hn : Z K t σ ≠ 0 := dedekindZeta_ne_zero_right K hst
  rw [mul_one,D,neg_mul,div_mul_cancel₀ _ hn,neg_neg]

private noncomputable def tri (t σ : ℝ) : ℂ := Z K 0 σ ^ 3 * Z K t σ ^ 4 * Z K (2*t) σ

private noncomputable def triD (t σ : ℝ) : ℂ := 3 * D K 0 σ + 4 * D K t σ + D K (2*t) σ

private theorem tri_deriv (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    HasDerivAt (tri K t) (-triD K t σ * tri K t σ) σ := by
  have h := (((hasDerivAt_vertical K 0 hσ).pow 3).mul ((hasDerivAt_vertical K t hσ).pow 4)).mul
    (hasDerivAt_vertical K (2*t) hσ)
  apply h.congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply,tri,triD]
  norm_num
  ring

private theorem triD_nonneg (t : ℝ) {σ : ℝ} (hσ : 1 < σ) : 0 ≤ (triD K t σ).re := by
  have h := log_derivative_three_four_one K hσ t
  rw [triD, Complex.add_re,Complex.add_re]
  norm_num [D,Z,Complex.mul_re] at h ⊢
  exact h

private theorem tri_norm_antitone (t : ℝ) :
    AntitoneOn (fun σ => ‖tri K t σ‖^2) (Set.Ioi 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
  · exact fun s hs => (tri_deriv K t hs).norm_sq.continuousAt.continuousWithinAt
  · exact fun s hs => (tri_deriv K t (interior_subset hs)).norm_sq.differentiableAt.differentiableWithinAt
  · intro s hs
    have h := triD_nonneg K t (interior_subset hs)
    rw [(tri_deriv K t (interior_subset hs)).norm_sq.deriv, Complex.inner,
      mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h) (sq_nonneg _))

theorem zeta_product_lower (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      c ≤ ‖dedekindZeta K σ‖^3 * ‖dedekindZeta K (σ+t*Complex.I)‖^4 *
        ‖dedekindZeta K (σ+2*t*Complex.I)‖ := by
  have hne (u : ℝ) : Z K u 2 ≠ 0 := dedekindZeta_ne_zero_right K (by norm_num)
  have hn : tri K t 2 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hne _))
    (pow_ne_zero _ (hne _))) (hne _)
  refine ⟨‖tri K t 2‖,norm_pos_iff.mpr hn,fun σ hσ hσ' => ?_⟩
  have hle : ‖tri K t 2‖ ≤ ‖tri K t σ‖ := by
    have h := tri_norm_antitone K t hσ (show (2:ℝ) ∈ Set.Ioi 1 by norm_num) hσ'
    exact le_of_sq_le_sq h (norm_nonneg _)
  refine hle.trans_eq ?_
  simp [tri,Z,norm_pow]

theorem zeta_vertical_norm_ratio {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun σ : ℝ => ‖dedekindZeta K (σ+t*Complex.I)‖ / (σ-1)) (𝓝[>] 1) atTop := by
  obtain ⟨c,hc,hlower⟩ := zeta_product_lower K t
  have h0 := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have h2 := (tendsto_sub_one_mul_zeta_vertical K (t:=2*t) (mul_ne_zero two_ne_zero ht)).norm
  apply tendsto_atTop.mpr
  intro b
  let M := max 1 b
  have hsmall := (((h0.pow 3).mul_const (M^4)).mul h2)
  rw [norm_zero,mul_zero] at hsmall
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_lt_two),
    hsmall.eventually_lt_const hc] with σ hσ hσ' hlt
  have hs : 0 < σ-1 := sub_pos.mpr hσ
  have hN : ‖(σ:ℂ)-1‖ = σ-1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_of_nonneg hs.le]
  by_contra! hbad
  have hM : ‖dedekindZeta K (σ+t*Complex.I)‖ / (σ-1) ≤ M := hbad.le.trans (le_max_right ..)
  apply hlt.not_ge
  calc
    _ ≤ _ := hlower σ hσ (le_of_lt hσ')
    _ = ‖((σ:ℂ)-1) * dedekindZeta K σ‖^3 * (‖dedekindZeta K (σ+t*Complex.I)‖/(σ-1))^4 *
        ‖((σ:ℂ)-1) * dedekindZeta K (σ+(↑(2*t : ℝ))*Complex.I)‖ := by
      rw [norm_mul,norm_mul,hN]
      push_cast
      field_simp
    _ ≤ _ := by gcongr

theorem vertical_nonzero_of_differentiable_extension {t : ℝ} (ht : t ≠ 0) {F : ℂ → ℂ}
    (hF : DifferentiableAt ℂ F (1+t*Complex.I))
    (he : ∀ᶠ σ : ℝ in 𝓝[>] 1, F (σ+t*Complex.I) = dedekindZeta K (σ+t*Complex.I)) :
    F (1+t*Complex.I) ≠ 0 := by
  intro hz
  let d := fun σ : ℝ => (σ:ℂ)-1
  have hd : Tendsto d (𝓝[>] 1) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous d := by unfold d; fun_prop
      simpa [d] using (hc.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hs : 1 < σ := hσ
      exact sub_ne_zero.mpr (by exact_mod_cast hs.ne')
  have hl := (hF.hasDerivAt.tendsto_slope_zero.comp hd).norm
  let B := ‖deriv F (1+t*Complex.I)‖ + 1
  obtain ⟨σ,hσ,hagree,hlo,hhi⟩ := (show ∀ᶠ σ : ℝ in 𝓝[>] 1, 1 < σ ∧
      F (σ+t*Complex.I) = dedekindZeta K (σ+t*Complex.I) ∧
      B ≤ ‖dedekindZeta K (σ+t*Complex.I)‖ / (σ-1) ∧
      ‖(d σ)⁻¹ • (F (1+t*Complex.I + d σ) - F (1+t*Complex.I))‖ < B from by
    filter_upwards [self_mem_nhdsWithin,he,(zeta_vertical_norm_ratio K ht).eventually
      (eventually_ge_atTop B),hl.eventually_lt_const (show ‖deriv F (1+t*Complex.I)‖ < B by
        unfold B; linarith)] with σ hs ha hlo hhi
    exact ⟨hs,ha,hlo,hhi⟩).exists
  have hN : ‖d σ‖ = σ-1 := by
    unfold d
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hσ.le)]
  rw [hz,sub_zero,show 1+t*Complex.I + d σ = σ+t*Complex.I by unfold d; ring,
    hagree,smul_eq_mul,norm_mul,norm_inv,hN,←div_eq_inv_mul] at hhi
  exact hhi.not_ge hlo

end MaynardIdealAnalytic

namespace MaynardIdealAnalytic

open NumberField Filter Finset CMGold MaynardContinuation MaynardIdealNormConv
open scoped Topology

variable (K : Type) [Field K] [NumberField K]

noncomputable def poleRemoved (s : ℂ) : ℂ :=
  (s-1) * regularPart K s + dedekindZeta_residue K

noncomputable def regularLogDerivative (s : ℂ) : ℂ := -deriv (poleRemoved K) s / poleRemoved K s

theorem poleRemoved_analytic {s : ℂ} (hs : 1 ≤ s.re) : AnalyticAt ℂ (poleRemoved K) s := by
  obtain ⟨δ,_,hδ,hδ',hC,hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving K
  have ha := analytic_regularPart K hδ' hC hcount s (show 1 - δ < s.re by linarith)
  exact ((analyticAt_id.sub analyticAt_const).mul ha).add analyticAt_const

theorem poleRemoved_eq {s : ℂ} (hs : 1 < s.re) :
    poleRemoved K s = (s-1) * dedekindZeta K s := by
  obtain ⟨_,_,hδ,hδ',hC,hcount⟩ := MaynardIdealDesmooth.ideal_count_power_saving K
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  rw [poleRemoved, dedekindZeta_eq K hδ hδ' hC hcount hs,mul_add,mul_div_cancel₀ _ hn]

theorem poleRemoved_nonzero {s : ℂ} (hs : 1 ≤ s.re) : poleRemoved K s ≠ 0 := by
  have ha := poleRemoved_analytic K hs
  by_cases h1 : s = 1
  · subst s
    simpa only [poleRemoved,sub_self,zero_mul,zero_add] using
      Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  have hn := sub_ne_zero.mpr h1
  rcases hs.eq_or_lt with he | hl
  · have hrep : 1 + s.im * Complex.I = s := by apply Complex.ext <;> simp [← he]
    have ht : s.im ≠ 0 := fun h => h1 (by simpa [h] using hrep.symm)
    let F := fun z : ℂ => poleRemoved K z / (z-1)
    have hF : DifferentiableAt ℂ F (1+s.im*Complex.I) := by
      rw [hrep]
      exact ha.differentiableAt.div (differentiableAt_id.sub_const _) hn
    have hne := vertical_nonzero_of_differentiable_extension K ht hF (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hz : 1 < ((σ:ℂ)+s.im*Complex.I).re := by simpa using (show 1 < σ from hσ)
      have hz1 : (σ:ℂ)+s.im*Complex.I-1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hz)
      dsimp only [F]
      rw [poleRemoved_eq K hz, mul_div_cancel_left₀ _ hz1])
    rw [hrep] at hne
    exact fun hz => hne (by simp [F,hz])
  · rw [poleRemoved_eq K hl]
    exact mul_ne_zero hn (dedekindZeta_ne_zero_right K hl)

theorem regularLogDerivative_analytic :
    AnalyticOnNhd ℂ (regularLogDerivative K) {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  have ha := poleRemoved_analytic K hs
  exact ha.deriv.neg.div ha (poleRemoved_nonzero K hs)

theorem regularLogDerivative_eq {s : ℂ} (hs : 1 < s.re) :
    regularLogDerivative K s = LSeries (lambdaCoeff K) s - 1/(s-1) := by
  have hn : s-1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  have hζ := dedekindZeta_ne_zero_right K hs
  have he : poleRemoved K =ᶠ[𝓝 s] fun z => (z-1) * dedekindZeta K z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | 1 < z.re} from hs)] with z hz
    exact poleRemoved_eq K hz
  have hd : HasDerivAt (dedekindZeta K) (deriv (dedekindZeta K) s) s :=
    (LSeries_hasDerivAt (ideal_abscissa_lt K hs)).differentiableAt.hasDerivAt
  have hmul := (((hasDerivAt_id' s).sub_const (1:ℂ)).mul hd).congr_of_eventuallyEq he
  rw [regularLogDerivative, hmul.deriv, poleRemoved_eq K hs,
    ← minus_log_derivative_eq K hs]
  field_simp
  ring

theorem lambdaReal_mean :
    Tendsto (fun x : ℝ => (∑ n ∈ Icc 0 ⌊x⌋₊, lambdaReal K n) / x) atTop (𝓝 1) := by
  let d := (Module.finrank ℚ K : ℝ)
  have hb : ∀ N : ℕ, ∑ i ∈ range N, lambdaReal K i ≤ (d*(Real.log 4+4)) * N := by
    intro N
    calc
      _ ≤ ∑ i ∈ range N, d * ArithmeticFunction.vonMangoldt i := sum_le_sum fun i _ => lambdaReal_le K i
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc d]
        exact mul_le_mul_of_nonneg_left (Chebyshev.sum_range_vonMangoldt_le N) (Nat.cast_nonneg _)
  have ha := regularLogDerivative_analytic K
  refine WienerIkehara.tendsto_sum_div hb (fun s hs => (ha s hs).continuousAt.continuousWithinAt)
    ?_ (fun n => lambdaReal_nonneg K n)
  intro s hs
  have hl : (fun n => (lambdaReal K n : ℂ)) = lambdaCoeff K := funext fun n => (lambdaCoeff_eq_ofReal K n).symm
  rw [hl,Complex.ofReal_one]
  exact regularLogDerivative_eq K hs

theorem lambdaReal_sum_eq_vm (N : ℕ) :
    (∑ n ∈ Icc 0 N, lambdaReal K n) = ∑ J ∈ idealBall K N, vm J := by
  rw [sum_idealBall_eq_sum_norm, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N),
    lambdaReal_of_not_prime_pow K not_isPrimePow_zero, zero_add,
    show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc _ _]
  apply sum_congr rfl
  intro n hn
  have hn0 := (mem_Ioc.mp hn).1.ne'
  have hset : idealLayer K n = normFiber K n := by
    ext J
    rw [mem_idealLayer,mem_normFiber]
    exact ⟨And.right,fun h => ⟨fun he => hn0 (h.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he)),h⟩⟩
  rw [hset]
  exact sum_congr rfl fun J _ => (MaynardHeckeBoundary.vm_eq J).symm

theorem prime_ideal_theorem :
    Tendsto (fun x : ℝ => (∑ J ∈ idealBall K ⌊x⌋₊, vm J) / x) atTop (𝓝 1) := by
  exact (lambdaReal_mean K).congr (fun x => by rw [lambdaReal_sum_eq_vm])

theorem degree_one_prime_ideal_theorem :
    Tendsto (fun x : ℝ => (((idealBall K ⌊x⌋₊).filter (fun J => J.absNorm.Prime)).card : ℝ) *
      Real.log x / x) atTop (𝓝 1) :=
  MaynardHeckeBoundary.unweighted_prime_count K (prime_ideal_theorem K)

end MaynardIdealAnalytic
