import Mathlib

/-!
Riemann zeta vertical bound via Euler-Maclaurin and local holomorphy of `Zfun` near `1`.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouQuadPrimes

noncomputable section

lemma summable_nat_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
  have h1 := (Real.summable_nat_rpow_inv (p := σ)).mpr hσ
  refine h1.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, Nat.cast_zero, Real.zero_rpow (by linarith : σ ≠ 0), inv_zero]
  · rw [ite_eq_right hn, Real.rpow_neg (Nat.cast_nonneg n)]

lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hsum := summable_nat_rpow_neg hσ
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
  have hsplit : ∑ n ∈ Finset.range N, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
      1 + ∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) ^ (-σ) := by
    have hr : Finset.range N = insert 0 (insert 1 (Finset.Icc 2 (N - 1))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [↓reduceIte, one_ne_zero, Nat.cast_one, Real.one_rpow, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [hn0]
  rw [hsplit]
  have hint_step : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-σ) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-σ) := by
    intro n hn
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n - 1 : ℕ) + 1 = n := by omega
      have h' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    calc
      (n : ℝ) ^ (-σ) = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
      _ ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-σ) := by
        refine intervalIntegral.integral_mono_on h1 intervalIntegrable_const ?_ fun x hx => ?_
        · exact (ContinuousOn.rpow_const continuousOn_id fun x hx => by
            rw [Set.uIcc_of_le h1] at hx
            exact Or.inl (ne_of_gt (lt_of_lt_of_le hpos hx.1))).intervalIntegrable
        · exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hpos hx.1) hx.2 (by linarith)
  have hsum_le : ∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) ^ (-σ) ≤
      ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-σ) := by
    refine (Finset.sum_le_sum fun n hn => hint_step n (Finset.mem_Icc.mp hn).1).trans (le_of_eq ?_)
    have hM : 1 ≤ N - 1 := by omega
    generalize N - 1 = M at hM ⊢
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm, ih]
      simp only [Nat.add_sub_cancel]
      have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hi1 : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume 1 (k : ℝ) :=
        (ContinuousOn.rpow_const continuousOn_id fun x hx => by
          rw [Set.uIcc_of_le h1k] at hx; exact Or.inl (show x ≠ 0 by linarith [hx.1])).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (ContinuousOn.rpow_const continuousOn_id fun x hx => by
          rw [Set.uIcc_of_le hkk] at hx; exact Or.inl (show x ≠ 0 by linarith [hx.1])).intervalIntegrable
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hint_le : ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-σ) ≤ 1 / (σ - 1) := by
    have h1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
    rw [integral_rpow (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le h1]; intro h; linarith [h.1]⟩)]
    have hpow_nn : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ (-σ + 1) := Real.rpow_nonneg (by positivity) _
    calc
      (((N - 1 : ℕ) : ℝ) ^ (-σ + 1) - 1 ^ (-σ + 1)) / (-σ + 1)
        = (1 - ((N - 1 : ℕ) : ℝ) ^ (-σ + 1)) / (σ - 1) := by
          rw [Real.one_rpow]
          field_simp [show σ - 1 ≠ 0 by linarith, show -σ + 1 ≠ 0 by linarith]
          ring
      _ ≤ 1 / (σ - 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
  linarith

def fractR (x : ℝ) : ℝ := x - (⌊x⌋ : ℝ)

lemma fractR_nonneg (x : ℝ) : 0 ≤ fractR x := sub_nonneg.mpr (Int.floor_le x)

lemma fractR_le_one (x : ℝ) : fractR x ≤ 1 := by
  exact (Int.fract_lt_one x).le

lemma measurable_fractR : Measurable fractR :=
  measurable_id.sub ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp Int.measurable_floor)

lemma norm_fractR_cpow_le {s : ℂ} {x : ℝ} (hx : 1 < x) :
    ‖(fractR x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ x ^ (-s.re - 1) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fractR_nonneg x),
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
  simpa using mul_le_mul_of_nonneg_right (fractR_le_one x) (Real.rpow_nonneg hx0.le (-s.re - 1))

lemma integrableOn_fractR_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => (fractR x : ℂ) * (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
  have hr : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hm : Measurable (fun x : ℝ => (fractR x : ℂ) * (x : ℂ) ^ (-s - 1)) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fractR).mul
      (Complex.continuous_ofReal.measurable.pow_const (-s - 1))
  refine hr.mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
      norm_fractR_cpow_le hx))

private lemma hasDerivAt_fract_integral_Ioi {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt
      (fun z : ℂ => ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-z - 1))
      (∫ x in Set.Ioi (1 : ℝ),
        (fractR x : ℂ) * (-((Real.log x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) s := by
  let δ : ℝ := s.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let bound : ℝ → ℝ := fun x => Real.log x * x ^ (-δ - 1)
  have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) := by
    have hr : IntegrableOn (fun x : ℝ => x ^ (-(δ / 2) - 1)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hlog_le : ∀ x : ℝ, 1 < x → Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
      intro x hx
      have h1 : Real.log (x ^ (δ / 2)) ≤ x ^ (δ / 2) := Real.log_le_self (by positivity)
      rw [Real.log_rpow (by linarith)] at h1
      calc Real.log x = (2 / δ) * ((δ / 2) * Real.log x) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * x ^ (δ / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (hr.const_mul (2 / δ)).mono' ?_ ?_
    · exact ((Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_trans zero_lt_one hx))).mul
        (ContinuousOn.rpow_const continuousOn_id fun x hx =>
          Or.inl (ne_of_gt (lt_trans zero_lt_one hx)))).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg hx.le) (Real.rpow_nonneg hx0.le _))]
      calc
        Real.log x * x ^ (-δ - 1) ≤ ((2 / δ) * x ^ (δ / 2)) * x ^ (-δ - 1) :=
          mul_le_mul_of_nonneg_right (hlog_le x hx) (Real.rpow_nonneg hx0.le _)
        _ = (2 / δ) * (x ^ (δ / 2) * x ^ (-δ - 1)) := by ring
        _ = (2 / δ) * x ^ (-(δ / 2) - 1) := by rw [← Real.rpow_add hx0]; congr 2; ring
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun x : ℝ => (fractR x : ℂ) * (x : ℂ) ^ (-z - 1)) (volume.restrict (Set.Ioi (1 : ℝ))) := fun z =>
    ((Complex.continuous_ofReal.measurable.comp measurable_fractR).mul
      (Complex.continuous_ofReal.measurable.pow_const (-z - 1))).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun x : ℝ => (fractR x : ℂ) * (-((Real.log x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((Complex.continuous_ofReal.measurable.comp measurable_fractR).mul
      (((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg).mul
        (Complex.continuous_ofReal.measurable.pow_const (-s - 1)))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (F := fun z x => (fractR x : ℂ) * (x : ℂ) ^ (-z - 1))
    (F' := fun z x => (fractR x : ℂ) * (-((Real.log x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ) (Filter.Eventually.of_forall hmeas_F)
    (integrableOn_fractR_cpow hs) hmeas_F' ?_ hbound_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx z hz => ?_)
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hzre : δ ≤ z.re := by
      have h1 : ‖z - s‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 := Complex.abs_re_le_norm (z - s)
      rw [Complex.sub_re] at h2
      have h3 := (abs_le.mp (h2.trans h1.le)).1
      change s.re / 2 ≤ z.re
      change -(s.re / 2) ≤ z.re - s.re at h3
      linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (fractR_nonneg x),
      abs_of_nonneg (Real.log_nonneg hx.le), Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hrp : x ^ ((-z - 1).re) ≤ x ^ (-δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by simp; linarith)
    calc
      fractR x * (Real.log x * x ^ (-z - 1).re)
        ≤ 1 * (Real.log x * x ^ (-δ - 1)) :=
          mul_le_mul (fractR_le_one x) (mul_le_mul_of_nonneg_left hrp (Real.log_nonneg hx.le))
            (mul_nonneg (Real.log_nonneg hx.le) (Real.rpow_nonneg hx0.le _)) zero_le_one
      _ = bound x := by simp [bound]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx z _ => ?_)
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1) z := (hasDerivAt_id z).neg.sub_const 1
    have h2 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 1))
        ((x : ℂ) ^ (-z - 1) * Complex.log (x : ℂ) * (-1)) z :=
      HasDerivAt.const_cpow h1 (Or.inl hxc)
    have hlog : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := (Complex.ofReal_log hx0.le).symm
    have h3 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w - 1))
        (-((Real.log x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 1)) z := by
      convert h2 using 1; rw [hlog]; ring
    exact h3.const_mul _

private lemma riemannZeta_eq_eulerMaclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have h1s_ne : (1 : ℂ) - s ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
  have hint_all := integrableOn_fractR_cpow (by linarith : 0 < s.re)
  have hstep : ∀ n : ℕ, 1 ≤ n →
      s * ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) =
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hcongr : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) =
        ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
      rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1]
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
      have hne_pt : ∀ᵐ x ∂volume, x ≠ ((n + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne_pt] with x hxne hx
      have hfl : ⌊x⌋ = (n : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by exact_mod_cast hx.1.le, by
          have : x < ((n + 1 : ℕ) : ℝ) := lt_of_le_of_ne hx.2 hxne
          push_cast at this ⊢; exact this⟩
      simp [fractR, hfl]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => -(((t - (n : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s)) +
            (t : ℂ) ^ (1 - s) / (1 - s))
          (s * (((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
      intro x hx
      rw [Set.uIcc_of_le h1] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hx_pos])
      have hd1 : HasDerivAt (fun t : ℝ => ((t - (n : ℝ) : ℝ) : ℂ)) 1 x := by
        have : (fun t : ℝ => ((t - (n : ℝ) : ℝ) : ℂ)) = fun t : ℝ => (t : ℂ) - (n : ℂ) := by
          ext t; simp
        rw [this]
        exact Complex.ofRealCLM.hasDerivAt.sub_const _
      have hd2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
        simpa using ((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := -s)).comp_ofReal
      have hd3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ ((1 - s) - 1)) x := by
        simpa using ((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := 1 - s)).comp_ofReal
      have hcomb := ((hd1.mul hd2).neg).add (hd3.div_const (1 - s))
      convert hcomb using 1
      have hexp : (1 - s) - 1 = -s := by ring
      rw [hexp, mul_div_cancel_left₀ _ h1s_ne]
      ring
    have hcont : ContinuousOn (fun x : ℝ => s * (((x - (n : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)))
        (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le h1]
      have hlin : ContinuousOn (fun x : ℝ => ((x - (n : ℝ) : ℝ) : ℂ)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
      refine continuousOn_const.mul (hlin.mul fun x hx => ?_)
      have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hx_pos])
      exact (((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := -s - 1)).comp_ofReal).continuousAt.continuousWithinAt
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    push_cast
    ring
  have hpart : ∀ N : ℕ, 1 ≤ N →
      s * ∫ x in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) =
        s / (s - 1) - ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
          ∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-s) := by
    intro N hN
    clear hN
    have hsplit : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) =
        ∑ n ∈ Finset.Icc 1 N, ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) := by
      induction N with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ← ih]
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ k + 2 by omega)
        have hint1 : IntervalIntegrable (fun x : ℝ => (fractR x : ℂ) * (x : ℂ) ^ (-s - 1))
            volume 1 ((k + 1 : ℕ) : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
          exact hint_all.mono_set (fun x hx => hx.1)
        have hint2 : IntervalIntegrable (fun x : ℝ => (fractR x : ℂ) * (x : ℂ) ^ (-s - 1))
            volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2]
          exact hint_all.mono_set (fun x hx => Set.mem_Ioi.mpr (lt_of_le_of_lt h1 hx.1))
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast, hcast1] at hadd
        rw [hcast2, hcast1, add_comm (∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), _)]
        exact hadd.symm
    have hle1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    rw [← intervalIntegral.integral_of_le hle1, hsplit, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun n hn => hstep n (Finset.mem_Icc.mp hn).1,
      Finset.sum_sub_distrib, ← Finset.sum_div]
    have htel : ∑ n ∈ Finset.Icc 1 N, (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) =
        ((N + 1 : ℕ) : ℂ) ^ (1 - s) - (1 : ℂ) := by
      have hconv : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hconv, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
      simpa using Finset.sum_range_sub (fun j : ℕ => ((j + 1 : ℕ) : ℂ) ^ (1 - s)) N
    have hshift_sum : ∑ n ∈ Finset.Icc 1 N, ((n + 1 : ℕ) : ℂ) ^ (-s) =
        (∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-s)) - 1 := by
      have h1 : Finset.Icc 1 (N + 1) = insert 1 ((Finset.Icc 1 N).image (· + 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨hm1, hm2⟩
          by_cases hm : m = 1
          · exact Or.inl hm
          · exact Or.inr ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
      simp
    rw [htel, hshift_sum]
    have h1s_eq : (1 : ℂ) - s = -(s - 1) := by ring
    rw [h1s_eq]
    field_simp [hs1]
    ring
  have hlim_lhs : Tendsto (fun N : ℕ =>
      s * ∫ x in Set.Ioc (1 : ℝ) ((N + 1 : ℕ) : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1))
      atTop (𝓝 (s * ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1))) := by
    have h0 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
      (b := fun N : ℕ => ((N + 1 : ℕ) : ℝ)) hint_all
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine (h0.const_mul s).congr' (Filter.Eventually.of_forall fun N => ?_)
    have hle1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 1 by omega)
    rw [intervalIntegral.integral_of_le hle1]
  have hlim_pow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ) ^ (1 - s.re)) / ‖s - 1‖) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h2 := h1.div_const ‖s - 1‖
      rw [zero_div] at h2
      refine h2.congr fun N => ?_
      dsimp only [Function.comp_apply]
      congr 2; ring
    refine squeeze_zero_norm (fun N => ?_) h0
    have hre : (1 - s).re = 1 - s.re := by simp
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre]
  have hlim_zeta : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
    have hsum : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) := by
      refine Summable.of_norm_bounded (summable_nat_rpow_neg hs) fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [Complex.zero_cpow hsne]
      · simp only [hn, ↓reduceIte, norm_div, norm_one]
        have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_neg hpos.le, one_div]
    have ht := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    refine ht.congr fun N => ?_
    dsimp only [Function.comp_apply]
    have hrange : Finset.range (N + 2) = insert 0 (Finset.Icc 1 (N + 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ s = 0 := by simp [Complex.zero_cpow hsne]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_div, Complex.cpow_neg]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      s / (s - 1) - ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
        ∑ n ∈ Finset.Icc 1 (N + 1), (n : ℂ) ^ (-s))
      atTop (𝓝 (s / (s - 1) - 0 - riemannZeta s)) :=
    (tendsto_const_nhds.sub hlim_pow).sub hlim_zeta
  have heq : s * ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) =
      s / (s - 1) - 0 - riemannZeta s :=
    tendsto_nhds_unique hlim_lhs
      (hlim_rhs.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => (hpart N hN).symm⟩))
  linear_combination heq

/-- Euler-Maclaurin representation of `riemannZeta` on `Re s > 0, s ≠ 1`. -/
theorem riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let f1 : ℂ → ℂ := fun z => if z = 1 then 1 else (z - 1) * riemannZeta z
  let f2 : ℂ → ℂ := fun z => z - z * (z - 1) * ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-z - 1)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf1_an : AnalyticOnNhd ℂ f1 U := by
    have hdiff_compl : DifferentiableOn ℂ f1 (U \ {1}) := by
      intro z hz
      have hz1 : z ≠ 1 := hz.2
      have hd : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1)
      have hev : f1 =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
        simp [f1, hw]
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    have hlim1 : Tendsto f1 (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
      refine riemannZeta_residue_one.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw
      simp [f1, hw']
    have hcont1 : ContinuousAt f1 1 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have h1 := Metric.tendsto_nhdsWithin_nhds.mp hlim1 ε hε
      obtain ⟨δ, hδ, hball⟩ := h1
      refine ⟨δ, hδ, fun w hw => ?_⟩
      by_cases hw1 : w = 1
      · subst hw1; simp [hε]
      · simpa [f1] using hball hw1 hw
    have hdiff : DifferentiableOn ℂ f1 U := by
      have hball_sub : Metric.ball (1 : ℂ) (1 / 2) ⊆ U := fun w hw => by
        have h1 : ‖w - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have h2 := Complex.abs_re_le_norm (w - 1)
        rw [Complex.sub_re, Complex.one_re] at h2
        change 0 < w.re
        linarith [(abs_le.mp (h2.trans h1.le)).1]
      have hd1 : DifferentiableOn ℂ f1 (Metric.ball (1 : ℂ) (1 / 2)) :=
        (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))).mp
          ⟨hdiff_compl.mono (fun w hw => ⟨hball_sub hw.1, hw.2⟩), hcont1⟩
      intro z hz
      by_cases hz1 : z = 1
      · subst hz1
        exact (hd1.differentiableAt (Metric.ball_mem_nhds 1 (by norm_num))).differentiableWithinAt
      · exact (hdiff_compl.differentiableAt ((hU_open.sdiff isClosed_singleton).mem_nhds ⟨hz, hz1⟩)).differentiableWithinAt
    exact hdiff.analyticOnNhd hU_open
  have hf2_an : AnalyticOnNhd ℂ f2 U := by
    have hdiff : DifferentiableOn ℂ f2 U := fun z hz => by
      have hd := hasDerivAt_fract_integral_Ioi hz
      exact (differentiableAt_id.sub ((differentiableAt_id.mul
        (differentiableAt_id.sub_const 1)).mul hd.differentiableAt)).differentiableWithinAt
    exact hdiff.analyticOnNhd hU_open
  have hev : f1 =ᶠ[𝓝 (2 : ℂ)] f2 := by
    have hopen2 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen2.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [f1, f2, hz1, ↓reduceIte]
    rw [riemannZeta_eq_eulerMaclaurin_of_one_lt_re hz]
    field_simp [hz1']
  have heq_on := hf1_an.eqOn_of_preconnected_of_eventuallyEq hf2_an hU_conn
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev
  have hval := heq_on hs
  simp only [f1, f2, hs1, ↓reduceIte] at hval
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hs1'
  rw [hval]
  field_simp [hs1']

/-- Linear vertical bound for `riemannZeta` on `Re s ≥ δ, ‖s - 1‖ ≥ δ`. -/
theorem norm_riemannZeta_le_of_re_pos {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hre : δ ≤ s.re) (h1 : δ ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ (2 / δ) * ‖s‖ := by
  have hs0 : 0 < s.re := lt_of_lt_of_le hδ hre
  have hs1 : s ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at h1; linarith
  rw [riemannZeta_eq_eulerMaclaurin hs0 hs1]
  have hint_bd : ‖∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤ 1 / δ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hr : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hmono : ∫ x in Set.Ioi (1 : ℝ), ‖(fractR x : ℂ) * (x : ℂ) ^ (-s - 1)‖ ≤
        ∫ x in Set.Ioi (1 : ℝ), x ^ (-s.re - 1) :=
      MeasureTheory.setIntegral_mono_on (integrableOn_fractR_cpow hs0).norm hr measurableSet_Ioi
        fun x hx => norm_fractR_cpow_le hx
    have hval : ∫ x in Set.Ioi (1 : ℝ), x ^ (-s.re - 1) = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      have : -s.re - 1 + 1 = -s.re := by ring
      rw [this, Real.one_rpow]
      field_simp [hs0.ne']
    exact hmono.trans (hval.le.trans (one_div_le_one_div_of_le hδ hre))
  calc
    ‖s / (s - 1) - s * ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s / (s - 1)‖ + ‖s * ∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
        norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖∫ x in Set.Ioi (1 : ℝ), (fractR x : ℂ) * (x : ℂ) ^ (-s - 1)‖ := by
        rw [norm_div, norm_mul]
    _ ≤ ‖s‖ / δ + ‖s‖ * (1 / δ) := by gcongr
    _ = (2 / δ) * ‖s‖ := by ring

/-- Reciprocal zeta function with removable value `0` at `s = 1`. -/
def Zfun (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma hasDerivAt_Zfun_one : HasDerivAt Zfun 1 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun z : ℂ => ((z - 1) * riemannZeta z)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    simpa using riemannZeta_residue_one.inv₀ one_ne_zero
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz
  simp only [slope, vsub_eq_sub, smul_eq_mul, Zfun, hz', ↓reduceIte, sub_zero]
  rw [mul_inv]

lemma exists_ball_differentiableOn_Zfun_one :
    ∃ ρ : ℝ, 0 < ρ ∧ DifferentiableOn ℂ Zfun (Metric.ball (1 : ℂ) ρ) := by
  have hev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta z ≠ 0 := by
    filter_upwards [riemannZeta_residue_one.eventually (isOpen_ne.mem_nhds one_ne_zero)] with z hz
    exact right_ne_zero_of_mul hz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ρ, hρ, hne⟩ := hev
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  by_cases hz1 : z = 1
  · subst hz1
    exact hasDerivAt_Zfun_one.differentiableAt.differentiableWithinAt
  · have hne' : riemannZeta z ≠ 0 := hne hz hz1
    have hd : DifferentiableAt ℂ (fun w : ℂ => (riemannZeta w)⁻¹) z :=
      (differentiableAt_riemannZeta hz1).inv hne'
    have heq : Zfun =ᶠ[𝓝 z] fun w : ℂ => (riemannZeta w)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      simp [Zfun, hw]
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

end

end GouQuadPrimes
