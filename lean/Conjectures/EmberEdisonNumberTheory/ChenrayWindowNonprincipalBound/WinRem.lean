import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedRem

/-
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2/k2/ChenRay/Switched/WinRem.lean
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical
open Complex MeasureTheory Set

private lemma continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun t => ∑ i ∈ s, f i t) volume :=
      integrable_finset_sum_c s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hpt, integral_add hfa hfs, Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

set_option maxHeartbeats 800000 in
theorem win_np_bound {N : ℕ} (hN_pos : 0 < N) {S_sw : FinDivSieve N} (hS_sqf : S_sw.sqfreeSupp)
    {w : CoarseWindowU}
    (hS_cop : ∀ d ∈ S_sw.supp, ∀ s ∈ coarseWinS N w, Nat.Coprime s d)
    {q0 qh r0 rh : ℝ} (hq0_nn : 0 ≤ q0) (hqh_nn : 0 ≤ qh) (hr0_nn : 0 ≤ r0) (hrh_nn : 0 ≤ rh)
    (hQ : ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ t : ℝ,
      Real.sqrt ((1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) ≤
        q0 + qh / Real.sqrt (d : ℝ))
    (hR : ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ t : ℝ,
      Real.sqrt ((1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) ≤
        r0 + rh / Real.sqrt (d : ℝ))
    {cE sE fE : ℝ} (hc : 0 ≤ cE) (hs : 0 ≤ sE) (hf : 0 ≤ fE)
    (hEnv : ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 → ∀ t : ℝ,
      ‖trapezoidPrimeSum ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) N ψ t‖ ≤
        cE + sE * Real.log (f : ℝ) + fE * Real.log (4 + |t|))
    {m0 m1 : ℝ}
    (hm0 : ∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      m0 * Real.exp (3 * (1 / 1000) / 2))
    (hm1 : ∫ t in Ioi (0 : ℝ), Real.log (4 + t) *
        ‖mellinLogSmoothLinear (1 / 1000) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      m1 * Real.exp (3 * (1 / 1000) / 2))
    {mass logM : ℝ}
    (hmass : (q0 * r0) * (∑ d ∈ S_sw.supp, |S_sw.wt d|) +
        (qh * r0 + q0 * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)) +
        (qh * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)) ≤ mass)
    (hlogM : (q0 * r0) * (∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)) +
        (qh * r0 + q0 * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) +
        (qh * rh) * (∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) ≤ logM) :
    ‖coarseWinNonPrincipalSum N w S_sw‖ ≤
      Real.sqrt (N : ℝ) * singleEnvReal m0 m1 (Real.exp (3 * (1 / 1000) / 2)) cE sE fE mass logM := by
  set Δ : ℝ := 1 / 1000
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hQ_sub : ∀ q ∈ coarseWinQ N w, q.Prime ∧ Real.exp ((w.qLoU : ℝ) / 100000) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp ((w.qHiU : ℝ) / 100000) := fun q hq => by
    simp only [coarseWinQ, Finset.mem_filter, Finset.mem_Ioc] at hq
    exact ⟨hq.2.1, (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hq.1.1),
      (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  have hR_sub : ∀ r ∈ coarseWinR N w, r.Prime ∧ Real.exp ((w.rLoU : ℝ) / 100000) < (r : ℝ) ∧
      (r : ℝ) ≤ Real.exp ((w.rHiU : ℝ) / 100000) := fun r hr => by
    simp only [coarseWinR, Finset.mem_filter, Finset.mem_Ioc] at hr
    exact ⟨hr.2.1, (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hr.1.1),
      (Nat.cast_le.mpr hr.1.2).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  -- Step 1: Rewrite `coarseWinNonPrincipalSum` as `(1 / (2 * π)) * ∫ t : ℝ, F t`!
  let F : ℝ → ℂ := fun t =>
    (∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ (N : ZMod d)⁻¹ *
          (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))) *
      mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  -- Helper: integrability of any single `(d, χ)` Mellin integrand!
  have hterm_int : ∀ (d : ℕ) (χ : DirichletCharacter ℂ d),
      Integrable (fun t : ℝ =>
        (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := fun d χ => by
    have hcont_pow : ∀ p : ℕ, 0 < p → Continuous (fun t : ℝ => (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) := fun p hp =>
      Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
        (Or.inl (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne')))
    have hcont_Q : Continuous (fun t : ℝ => ∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) :=
      continuous_finset_sum_c _ _ fun q hq => continuous_const.mul (hcont_pow q (hQ_sub q hq).1.pos)
    have hcont_R : Continuous (fun t : ℝ => ∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) :=
      continuous_finset_sum_c _ _ fun r hr => continuous_const.mul (hcont_pow r (hR_sub r hr).1.pos)
    have hcont_S : Continuous (fun t : ℝ => ∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) :=
      continuous_finset_sum_c _ _ fun s hs =>
        (continuous_const.mul continuous_const).mul (hcont_pow s (Finset.mem_filter.mp hs).2.1.pos)
    have hcont_N : Continuous (fun t : ℝ => (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
      Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        (Or.inl (Complex.ofReal_ne_zero.mpr hNR.ne'))
    have hcont_m : Continuous (fun t : ℝ => mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      unfold mellinLogSmoothLinear
      have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
      exact ((Complex.continuous_exp.comp (hlin.mul continuous_const)).sub continuous_const).div
        (continuous_const.mul (hlin.pow 2)) fun t => mul_ne_zero (Complex.ofReal_ne_zero.mpr hΔ_pos.ne')
          (pow_ne_zero 2 fun h0 => by have hre := congrArg Complex.re h0; simp at hre; norm_num at hre)
    have hmeas : AEStronglyMeasurable (fun t : ℝ =>
        (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
        mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) volume :=
      ((((hcont_Q.mul hcont_R).mul hcont_S).mul hcont_m).mul hcont_N).aestronglyMeasurable
    set B : ℝ := ((coarseWinQ N w).card : ℝ) * ((coarseWinR N w).card : ℝ) * ((coarseWinS N w).card : ℝ) * Real.sqrt (N : ℝ)
    refine ((verticalIntegrable_mellinLogSmoothLinear_half hΔ_pos).norm.const_mul B).mono' hmeas ?_
    refine Filter.Eventually.of_forall fun t => ?_
    have hnorm_p : ∀ p : ℕ, 0 < p → ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ 1 := fun p hp => by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by norm_num)
    have hQ_bd : ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ((coarseWinQ N w).card : ℝ) := by
      calc _ ≤ ∑ q ∈ coarseWinQ N w, ‖χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := norm_sum_le _ _
        _ ≤ ∑ _q ∈ coarseWinQ N w, (1 : ℝ) := Finset.sum_le_sum fun q hq => by
            rw [norm_mul]
            exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (hnorm_p q (hQ_sub q hq).1.pos) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = _ := by simp
    have hR_bd : ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ((coarseWinR N w).card : ℝ) := by
      calc _ ≤ ∑ r ∈ coarseWinR N w, ‖χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ coarseWinR N w, (1 : ℝ) := Finset.sum_le_sum fun r hr => by
            rw [norm_mul]
            exact (mul_le_mul (DirichletCharacter.norm_le_one χ _) (hnorm_p r (hR_sub r hr).1.pos) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = _ := by simp
    have hS_bd : ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ((coarseWinS N w).card : ℝ) := by
      calc _ ≤ ∑ s ∈ coarseWinS N w, ‖((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := norm_sum_le _ _
        _ ≤ ∑ _s ∈ coarseWinS N w, (1 : ℝ) := Finset.sum_le_sum fun s hs => by
            rw [norm_mul, norm_mul, Complex.norm_real]
            have hw1 : |coarseWinWS w s| ≤ 1 := by
              dsimp [coarseWinWS]; rw [abs_of_nonneg (trapezoidWindow_nonneg _ _ _ _ _)]; exact trapezoidWindow_le_one _ _ _ _ _
            have h12 : |coarseWinWS w s| * ‖χ (s : ZMod d)‖ ≤ 1 :=
              (mul_le_mul hw1 (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact (mul_le_mul h12 (hnorm_p s (Finset.mem_filter.mp hs).2.1.pos) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = _ := by simp
    have hN_bd : ‖(N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (N : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR, Real.sqrt_eq_rpow]
      congr 1; simp
    simp only [norm_mul, hN_bd]
    have h1 : ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
        ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
        ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        ((coarseWinQ N w).card : ℝ) * ((coarseWinR N w).card : ℝ) * ((coarseWinS N w).card : ℝ) :=
      mul_le_mul (mul_le_mul hQ_bd hR_bd (norm_nonneg _) (Nat.cast_nonneg _)) hS_bd (norm_nonneg _) (by positivity)
    calc _ = (‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
              ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
              ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) *
              Real.sqrt (N : ℝ) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by ring
      _ ≤ (((coarseWinQ N w).card : ℝ) * ((coarseWinR N w).card : ℝ) * ((coarseWinS N w).card : ℝ)) *
            Real.sqrt (N : ℝ) * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := by gcongr
      _ = B * ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ := rfl
  have hF_int : Integrable F := by
    have hF_eq : F = fun t : ℝ =>
        ∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ *
              ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
               (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      ext t; dsimp [F]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hF_eq]
    exact integrable_finset_sum_c _ _ fun d _ => (integrable_finset_sum_c _ _ fun χ _ => (hterm_int d χ).const_mul _).const_mul _
  have hrem_eq : coarseWinNonPrincipalSum N w S_sw = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F t := by
    unfold coarseWinNonPrincipalSum
    have hfac : ∀ (d : ℕ) (χ : DirichletCharacter ℂ d),
        (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ((coarseWinWS w s : ℝ) : ℂ) * χ ((q * r * s : ℕ) : ZMod d) *
              logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
            (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := fun d χ => by
      have h := trilinear_mellin_factorization_linear hΔ_pos χ
        (coarseWinQ N w) (coarseWinR N w) (coarseWinS N w)
        (fun q hq => (hQ_sub q hq).1.pos) (fun r hr => (hR_sub r hr).1.pos)
        (fun s hs => (Finset.mem_filter.mp hs).2.1.pos)
        (fun _ => 1) (fun _ => 1) (fun s => ((coarseWinWS w s : ℝ) : ℂ)) hNR
      have hlhs :
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ((coarseWinWS w s : ℝ) : ℂ) * χ ((q * r * s : ℕ) : ZMod d) *
              logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))) =
          ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            1 * 1 * ((coarseWinWS w s : ℝ) : ℂ) * χ ((q : ZMod d) * (r : ZMod d) * (s : ZMod d)) *
              logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ)) := by
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [one_mul, Nat.cast_mul]
      rw [hlhs, h]
      simp only [one_mul, Complex.ofReal_natCast]
    have hΔ_eq : (1 / 1000 : ℝ) = Δ := rfl
    simp_rw [hΔ_eq, hfac]
    have hpull :
        (∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ * ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F t := by
      have hint_d : ∀ d ∈ S_sw.supp,
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ * ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) =
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t : ℝ,
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                χ (N : ZMod d)⁻¹ *
                  ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                   (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                   (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                   mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                   (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := fun d _ => by
        let g : DirichletCharacter ℂ d → ℝ → ℂ := fun χ t =>
          χ (N : ZMod d)⁻¹ *
            ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
             (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
             (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
             mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
             (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
        have hgs := integral_finset_sum_c (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)) g
          (fun χ _ => (hterm_int d χ).const_mul _)
        rw [hgs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        dsimp [g]; rw [integral_const_mul]; ring
      rw [Finset.sum_congr rfl fun d hd => by rw [hint_d d hd]]
      let gd : ℕ → ℝ → ℂ := fun d t =>
        (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (N : ZMod d)⁻¹ *
              ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
               mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
               (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
      have hpull2 :
          (∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  χ (N : ZMod d)⁻¹ *
                    ((∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                     (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                     (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
                     mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I) *
                     (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)))) =
          (1 / (2 * (Real.pi : ℂ))) * ∑ d ∈ S_sw.supp, ∫ t : ℝ, gd d t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp [gd]; rw [integral_const_mul]; ring
      rw [hpull2, ← integral_finset_sum_c S_sw.supp gd
        (fun d _ => (integrable_finset_sum_c _ _ fun χ _ => (hterm_int d χ).const_mul _).const_mul _)]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp [F, gd]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => by ring
    exact hpull
  -- Step 2: Pointwise bound on `‖F t‖ / √N` via `computeEnvAlpha1U_sound` + Cauchy-Schwarz + `window_char_l2_bound`!
  let wD : ℕ → ℝ := fun d =>
    |S_sw.wt d| * ((q0 * r0) +
      (qh * r0 + q0 * rh) / Real.sqrt (d : ℝ) +
      (qh * rh) / (d : ℝ))
  have hwD_nn : ∀ d ∈ S_sw.supp, 0 ≤ wD d := fun d _ => by dsimp [wD]; positivity
  have hlogD_nn : ∀ d ∈ S_sw.supp, 0 ≤ Real.log (d : ℝ) := fun d hd =>
    Real.log_nonneg (by exact_mod_cast S_sw.hpos d hd)
  have hF_pt : ∀ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ) ≤
      ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ *
        ∑ d ∈ S_sw.supp, wD d * (cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) := by
    intro t
    have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
    have hN_norm : ‖(N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (N : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR, Real.sqrt_eq_rpow]; congr 1; simp
    dsimp [F]
    rw [norm_mul, norm_mul, hN_norm, mul_div_cancel_right₀ _ hsqN_pos.ne', mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    have hd_pos : 0 < d := S_sw.hpos d hd
    have : NeZero d := ⟨hd_pos.ne'⟩
    have hd_odd : Odd d := S_sw.hodd d hd
    have hd_sqf : Squarefree d := hS_sqf d hd
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
    rw [norm_mul, norm_mul, Complex.norm_real, norm_div, norm_one, Complex.norm_natCast]
    have hsum_chi :
        ‖∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (N : ZMod d)⁻¹ *
            (∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
            (∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)))‖ ≤
        (cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
      have hχ_ne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      have hcond_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hd_pos
      have : NeZero χ.conductor := ⟨hcond_pos.ne'⟩
      have hprim_ne1 : χ.primitiveCharacter ≠ 1 := by
        intro h1
        have hcond1 : χ.conductor = 1 := by
          have := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
          rwa [χ.primitiveCharacter_isPrimitive] at this
        exact hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hcond1)
      have hS_eq := coarseWinS_sum_eq_trapezoidPrimeSum (hS_cop d hd) χ t
      have henv := hEnv χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hprim_ne1 t
      have hlog_cond : Real.log (χ.conductor : ℝ) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hcond_pos) (Nat.cast_le.mpr (Nat.le_of_dvd hd_pos χ.conductor_dvd_level))
      have hS_env : ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) *
            (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
          cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|) := by
        rw [hS_eq]
        have hsm := mul_le_mul_of_nonneg_left hlog_cond hs
        linarith only [henv, hsm]
      simp only [norm_mul]
      have h1 : ‖χ (N : ZMod d)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hqr_nn : 0 ≤ ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
          ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by positivity
      calc ‖χ (N : ZMod d)⁻¹‖ *
            ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ s ∈ coarseWinS N w, ((coarseWinWS w s : ℝ) : ℂ) * χ (s : ZMod d) * (s : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖
          ≤ 1 * ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            (cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) := by
              have hleft : ‖χ (N : ZMod d)⁻¹‖ *
                  ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
                  1 * ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ := by gcongr
              exact mul_le_mul hleft hS_env (norm_nonneg _) (by positivity)
        _ = (cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) *
            (‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
             ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) := by ring
    -- Cauchy-Schwarz over `χ ≠ 1 mod d` + `window_char_l2_bound`!
    have hcs :
        (1 / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
            ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        (q0 + qh / Real.sqrt (d : ℝ)) * (r0 + rh / Real.sqrt (d : ℝ)) := by
      have hcs0 := Real.sum_mul_le_sqrt_mul_sqrt
        (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1))
        (fun χ => ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖)
        (fun χ => ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖)
      have hQ_l2 := hQ d hd_odd hd_sqf t
      have hR_l2 := hR d hd_odd hd_sqf t
      have hphi_sq : (1 / (Nat.totient d : ℝ)) = Real.sqrt (1 / (Nat.totient d : ℝ)) * Real.sqrt (1 / (Nat.totient d : ℝ)) :=
        (Real.mul_self_sqrt (by positivity)).symm
      calc (1 / (Nat.totient d : ℝ)) * _
          ≤ (1 / (Nat.totient d : ℝ)) *
              (Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) *
               Real.sqrt (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs0 (by positivity)
        _ = Real.sqrt ((1 / (Nat.totient d : ℝ)) *
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) *
            Real.sqrt ((1 / (Nat.totient d : ℝ)) *
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
            conv_lhs => rw [hphi_sq]
            ring
        _ ≤ (q0 + qh / Real.sqrt (d : ℝ)) * (r0 + rh / Real.sqrt (d : ℝ)) :=
            mul_le_mul hQ_l2 hR_l2 (Real.sqrt_nonneg _) (by positivity)
    have hprod_eq : |S_sw.wt d| * ((q0 + qh / Real.sqrt (d : ℝ)) * (r0 + rh / Real.sqrt (d : ℝ))) = wD d := by
      dsimp [wD]
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
      have h1 : (q0 + qh / Real.sqrt (d : ℝ)) * (r0 + rh / Real.sqrt (d : ℝ)) =
          q0 * r0 + (qh * r0 + q0 * rh) / Real.sqrt (d : ℝ) +
          (qh * rh) / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
        field_simp [hsq_pos.ne']; ring
      rw [h1, hsq]
    have henv_nn : 0 ≤ cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|) := by
      have := hlogD_nn d hd
      have : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have := hc; have := hs; have := hf
      positivity
    calc |S_sw.wt d| * (1 / (Nat.totient d : ℝ)) * _
        ≤ |S_sw.wt d| * (1 / (Nat.totient d : ℝ)) *
            ((cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
                ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) :=
          mul_le_mul_of_nonneg_left hsum_chi (by positivity)
      _ = |S_sw.wt d| * ((1 / (Nat.totient d : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              ‖∑ q ∈ coarseWinQ N w, χ (q : ZMod d) * (q : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ *
              ‖∑ r ∈ coarseWinR N w, χ (r : ZMod d) * (r : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖) *
            (cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) := by ring
      _ ≤ |S_sw.wt d| * ((q0 + qh / Real.sqrt (d : ℝ)) * (r0 + rh / Real.sqrt (d : ℝ))) *
            (cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)) henv_nn
      _ = wD d * (cE + sE * Real.log (d : ℝ) + fE * Real.log (4 + |t|)) := by rw [hprod_eq]
  -- Step 3: Apply `single_spectral_integral_le` + `evalCoarseSingleEnv_sound`!
  set m0R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d|
  set l0R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| * Real.log (d : ℝ)
  set mHR : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ)
  set lHR : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)
  set m1R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ)
  set l1R : ℝ := ∑ d ∈ S_sw.supp, |S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)
  have hm0_nn : 0 ≤ m0R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl0_nn : 0 ≤ l0R := Finset.sum_nonneg fun d hd => mul_nonneg (abs_nonneg _) (hlogD_nn d hd)
  have hmH_nn : 0 ≤ mHR := Finset.sum_nonneg fun _ _ => by positivity
  have hlH_nn : 0 ≤ lHR := Finset.sum_nonneg fun d hd => mul_nonneg (by positivity) (hlogD_nn d hd)
  have hm1_nn : 0 ≤ m1R := Finset.sum_nonneg fun _ _ => by positivity
  have hl1_nn : 0 ≤ l1R := Finset.sum_nonneg fun d hd => mul_nonneg (by positivity) (hlogD_nn d hd)
  set massR : ℝ := (q0 * r0) * m0R + (qh * r0 + q0 * rh) * mHR + (qh * rh) * m1R
  set logMR : ℝ := (q0 * r0) * l0R + (qh * r0 + q0 * rh) * lHR + (qh * rh) * l1R
  have hmass_eq : ∑ d ∈ S_sw.supp, wD d = massR := by
    dsimp [wD, massR, m0R, mHR, m1R]
    have hrew : ∀ d ∈ S_sw.supp,
        |S_sw.wt d| * (q0 * r0 + (qh * r0 + q0 * rh) / Real.sqrt (d : ℝ) +
          qh * rh / (d : ℝ)) =
        (q0 * r0) * |S_sw.wt d| +
        (qh * r0 + q0 * rh) * (|S_sw.wt d| / Real.sqrt (d : ℝ)) +
        (qh * rh) * (|S_sw.wt d| / (d : ℝ)) := fun d _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hlogM_eq : ∑ d ∈ S_sw.supp, wD d * Real.log (d : ℝ) = logMR := by
    dsimp [wD, logMR, l0R, lHR, l1R]
    have hrew : ∀ d ∈ S_sw.supp,
        |S_sw.wt d| * (q0 * r0 + (qh * r0 + q0 * rh) / Real.sqrt (d : ℝ) +
          qh * rh / (d : ℝ)) * Real.log (d : ℝ) =
        (q0 * r0) * (|S_sw.wt d| * Real.log (d : ℝ)) +
        (qh * r0 + q0 * rh) * (|S_sw.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) +
        (qh * rh) * (|S_sw.wt d| / (d : ℝ) * Real.log (d : ℝ)) := fun d _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  set ksc : ℝ := Real.exp (3 * Δ / 2)
  have hspec := single_spectral_integral_le S_sw.supp wD (fun d => Real.log (d : ℝ)) hwD_nn hlogD_nn
    (K := fun t => ‖mellinLogSmoothLinear Δ ((1 / 2 : ℂ) + (t : ℂ) * I)‖)
    (fun _ => norm_nonneg _) norm_mellinLogSmoothLinear_even
    (integrableOn_mellinLogSmoothLinear_Ioi hΔ_pos)
    (integrableOn_log_mul_mellinLogSmoothLinear_Ioi hΔ_pos)
    (m0 := m0) (m1 := m1) (scale := ksc) hm0 hm1
    hc hs hf (hmass_eq.le.trans hmass) (hlogM_eq.le.trans hlogM)
    (G := fun t => ‖F t‖ / Real.sqrt (N : ℝ)) (hF_int.norm.div_const _) hF_pt
  rw [hrem_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
  have hnorm_int : ‖∫ t : ℝ, F t‖ ≤ Real.sqrt (N : ℝ) * ∫ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ) := by
    rw [integral_div, mul_div_cancel₀ _ hsqN_pos.ne']
    exact norm_integral_le_integral_norm F
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, F t‖
      ≤ (1 / (2 * Real.pi)) * (Real.sqrt (N : ℝ) * ∫ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = Real.sqrt (N : ℝ) * ((1 / (2 * Real.pi)) * ∫ t : ℝ, ‖F t‖ / Real.sqrt (N : ℝ)) := by ring
    _ ≤ Real.sqrt (N : ℝ) * singleEnvReal m0 m1 ksc cE sE fE mass logM :=
        mul_le_mul_of_nonneg_left hspec hsqN_pos.le

end ChenRay.Switched
