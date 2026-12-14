import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationPoisson
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.ExponentialSumsVanDerCorput
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace HeathBrown1979

open Complex Real MeasureTheory Finset Set Filter Asymptotics
open scoped BigOperators Topology FourierTransform ContDiff

noncomputable section

/-! ### Section 1: Smooth partition of unity w0 and smooth hyperbola identity -/

private def bumpUnit : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bumpKern (x : ℝ) : ℝ := (bumpUnit x + bumpUnit (-x)) / 2

private lemma bumpKern_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpKern :=
  (bumpUnit.contDiff.add (bumpUnit.contDiff.comp contDiff_neg)).div_const 2

private lemma bumpKern_nonneg (x : ℝ) : 0 ≤ bumpKern x := by
  unfold bumpKern
  have h1 := bumpUnit.nonneg (x := x)
  have h2 := bumpUnit.nonneg (x := -x)
  linarith

private lemma bumpKern_le_one (x : ℝ) : bumpKern x ≤ 1 := by
  unfold bumpKern
  have h1 := bumpUnit.le_one (x := x)
  have h2 := bumpUnit.le_one (x := -x)
  linarith

private lemma bumpKern_even (x : ℝ) : bumpKern (-x) = bumpKern x := by
  unfold bumpKern
  rw [neg_neg, add_comm]

private lemma bumpKern_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) : bumpKern x = 0 := by
  unfold bumpKern
  have h1 : bumpUnit x = 0 := by
    apply bumpUnit.zero_of_le_dist
    change (1 / 2 : ℝ) ≤ dist x 0
    simpa [Real.dist_eq] using hx
  have h2 : bumpUnit (-x) = 0 := by
    apply bumpUnit.zero_of_le_dist
    change (1 / 2 : ℝ) ≤ dist (-x) 0
    simpa [Real.dist_eq] using hx
  rw [h1, h2]
  norm_num

private lemma bumpKern_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 4) : bumpKern x = 1 := by
  unfold bumpKern
  have h1 : bumpUnit x = 1 := by
    apply bumpUnit.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |x - 0| ≤ 1 / 4
    simpa using hx
  have h2 : bumpUnit (-x) = 1 := by
    apply bumpUnit.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |-x - 0| ≤ 1 / 4
    simpa using hx
  rw [h1, h2]
  norm_num

private def bumpMass : ℝ := ∫ u in (-1 / 2 : ℝ)..(1 / 2 : ℝ), bumpKern u

private lemma bumpMass_pos : 0 < bumpMass := by
  unfold bumpMass
  have hc : Continuous bumpKern := bumpKern_contDiff.continuous
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-1 / 2) (-1 / 4))
    (hc.intervalIntegrable (-1 / 4) (1 / 2))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-1 / 4) (1 / 4))
    (hc.intervalIntegrable (1 / 4) (1 / 2))).symm
  rw [hsplit1, hsplit2]
  have h1 : 0 ≤ ∫ u in (-1 / 2 : ℝ)..(-1 / 4 : ℝ), bumpKern u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => bumpKern_nonneg u)
  have h3 : 0 ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), bumpKern u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => bumpKern_nonneg u)
  have h2 : ∫ u in (-1 / 4 : ℝ)..(1 / 4 : ℝ), bumpKern u = 1 / 2 := by
    have hcongr : ∫ u in (-1 / 4 : ℝ)..(1 / 4 : ℝ), bumpKern u =
        ∫ _u in (-1 / 4 : ℝ)..(1 / 4 : ℝ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact bumpKern_eq_one_of_abs_le (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [hcongr]
    norm_num
  linarith

def w0 (x : ℝ) : ℝ :=
  (∫ u in x..(1 / 2 : ℝ), bumpKern u) / bumpMass

lemma w0_hasDerivAt (x : ℝ) : HasDerivAt w0 (-bumpKern x / bumpMass) x := by
  unfold w0
  have h1 : HasDerivAt (fun t : ℝ => ∫ u in t..(1 / 2 : ℝ), bumpKern u) (-bumpKern x) x :=
    intervalIntegral.integral_hasDerivAt_left
      (bumpKern_contDiff.continuous.intervalIntegrable x (1 / 2))
      (bumpKern_contDiff.continuous.stronglyMeasurableAtFilter _ _)
      bumpKern_contDiff.continuous.continuousAt
  exact h1.div_const bumpMass

lemma deriv_w0_eq : deriv w0 = fun x => -bumpKern x / bumpMass := by
  ext x
  exact (w0_hasDerivAt x).deriv

lemma w0_contDiff : ContDiff ℝ (⊤ : ℕ∞) w0 := by
  rw [show (⊤ : ℕ∞) = ∞ from rfl, contDiff_infty_iff_deriv]
  refine ⟨fun x => (w0_hasDerivAt x).differentiableAt, ?_⟩
  rw [deriv_w0_eq]
  exact bumpKern_contDiff.neg.div_const bumpMass

lemma w0_eq_zero_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : w0 x = 0 := by
  unfold w0
  have hzero : ∫ u in x..(1 / 2 : ℝ), bumpKern u = 0 := by
    rw [intervalIntegral.integral_symm]
    have h0 : ∫ u in (1 / 2 : ℝ)..x, bumpKern u = ∫ _u in (1 / 2 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hx] at hu
      exact bumpKern_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.1)
    rw [h0]
    simp
  rw [hzero, zero_div]

lemma w0_eq_one_of_le {x : ℝ} (hx : x ≤ -1 / 2) : w0 x = 1 := by
  unfold w0
  have hc := bumpKern_contDiff.continuous
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable x (-1 / 2))
    (hc.intervalIntegrable (-1 / 2) (1 / 2))).symm
  rw [hsplit]
  have h0 : ∫ u in x..(-1 / 2 : ℝ), bumpKern u = 0 := by
    have hcongr : ∫ u in x..(-1 / 2 : ℝ), bumpKern u = ∫ _u in x..(-1 / 2 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hx] at hu
      exact bumpKern_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])
    rw [hcongr]
    simp
  rw [h0, zero_add]
  exact div_self bumpMass_pos.ne'

lemma w0_add_neg (x : ℝ) : w0 x + w0 (-x) = 1 := by
  unfold w0
  rw [← add_div]
  have hc := bumpKern_contDiff.continuous
  have hneg : ∫ u in (-x)..(1 / 2 : ℝ), bumpKern u = ∫ u in (-1 / 2 : ℝ)..x, bumpKern u := by
    have h1 := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := x) bumpKern
    have h2 : ∫ u in (-x)..(-(-1 / 2 : ℝ)), bumpKern u = ∫ u in (-1 / 2 : ℝ)..x, bumpKern (-u) := h1.symm
    rw [show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) by ring] at h2
    rw [h2]
    exact intervalIntegral.integral_congr fun u _ => bumpKern_even u
  rw [hneg, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1 / 2) x) (hc.intervalIntegrable x (1 / 2))]
  exact div_self bumpMass_pos.ne'

lemma w0_nonneg (x : ℝ) : 0 ≤ w0 x := by
  by_cases hx : 1 / 2 ≤ x
  · rw [w0_eq_zero_of_ge hx]
  · unfold w0
    refine div_nonneg ?_ bumpMass_pos.le
    exact intervalIntegral.integral_nonneg (le_of_not_ge hx) (fun u _ => bumpKern_nonneg u)

lemma w0_le_one (x : ℝ) : w0 x ≤ 1 := by
  have h := w0_add_neg x
  have hn := w0_nonneg (-x)
  linarith

lemma w0_iteratedDeriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |iteratedDeriv k w0 x| ≤ C := by
  cases k with
  | zero =>
    refine ⟨1, by norm_num, fun x => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (w0_nonneg x)]
    exact w0_le_one x
  | succ m =>
    have hcont : Continuous (iteratedDeriv (m + 1) w0) :=
      w0_contDiff.continuous_iteratedDeriv (m + 1) (by simp)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · have hb := hM x hx
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      have hzero : iteratedDeriv (m + 1) w0 x = 0 := by
        rw [iteratedDeriv_succ']
        have hloc : deriv w0 =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          rcases hx with hlt | hgt
          · filter_upwards [gt_mem_nhds hlt] with y hy
            rw [deriv_w0_eq]
            dsimp only
            rw [bumpKern_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith)]
            simp
          · filter_upwards [lt_mem_nhds hgt] with y hy
            rw [deriv_w0_eq]
            dsimp only
            rw [bumpKern_eq_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith)]
            simp
        rw [hloc.iteratedDeriv_eq m]
        simp
      rw [hzero, abs_zero]
      exact le_trans (by norm_num) (le_max_right _ _)

/-- Smooth hyperbola identity: d(m) = 2 * sum_{r | m} w0(log(r / (m / r))). -/
theorem smooth_hyperbola_identity {m : ℕ} (hm : 1 ≤ m) :
    (m.divisors.card : ℝ) =
      2 * ∑ r ∈ m.divisors, w0 (Real.log ((r : ℝ) / ((m / r : ℕ) : ℝ))) := by
  have hm0 : m ≠ 0 := by omega
  have hpair : ∑ r ∈ m.divisors, w0 (Real.log ((r : ℝ) / ((m / r : ℕ) : ℝ))) =
      ∑ r ∈ m.divisors, w0 (Real.log (((m / r : ℕ) : ℝ) / (r : ℝ))) := by
    refine Finset.sum_bij (fun r _ => m / r) ?_ ?_ ?_ ?_
    · intro r hr
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr), hm0⟩
    · intro r1 hr1 r2 hr2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr2)
      have hr1_pos : 0 < m / r1 := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hr1))
        (Nat.pos_of_mem_divisors hr1)
      have hmul : r1 * (m / r1) = r2 * (m / r1) := by rw [h1, heq, h2]
      exact Nat.eq_of_mul_eq_mul_right hr1_pos hmul
    · intro b hb
      refine ⟨m / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hm0⟩, ?_⟩
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hm0
    · intro r hr
      have hdvd := Nat.dvd_of_mem_divisors hr
      rw [Nat.div_div_self hdvd hm0]
  have hadd : (∑ r ∈ m.divisors, w0 (Real.log ((r : ℝ) / ((m / r : ℕ) : ℝ)))) +
      (∑ r ∈ m.divisors, w0 (Real.log (((m / r : ℕ) : ℝ) / (r : ℝ)))) =
      (m.divisors.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ r ∈ m.divisors,
        w0 (Real.log ((r : ℝ) / ((m / r : ℕ) : ℝ))) +
          w0 (Real.log (((m / r : ℕ) : ℝ) / (r : ℝ))) = 1 := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hr)
      have hq_pos : (0 : ℝ) < ((m / r : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hr))
          (Nat.pos_of_mem_divisors hr))
      have hneg : Real.log (((m / r : ℕ) : ℝ) / (r : ℝ)) =
          -Real.log ((r : ℝ) / ((m / r : ℕ) : ℝ)) := by
        rw [Real.log_div hq_pos.ne' hr_pos.ne', Real.log_div hr_pos.ne' hq_pos.ne']
        ring
      rw [hneg]
      exact w0_add_neg _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-! ### Section 2: Dyadic partition of unity -/

def dyadPhi (j : ℤ) (y : ℝ) : ℝ :=
  w0 (y - (j : ℝ)) - w0 (y - ((j - 1 : ℤ) : ℝ))

lemma dyadPhi_contDiff (j : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (dyadPhi j) := by
  unfold dyadPhi
  exact (w0_contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (w0_contDiff.comp (contDiff_id.sub contDiff_const))

lemma dyadPhi_eq_zero_of_ge (j : ℤ) {y : ℝ} (hy : (j : ℝ) + 1 / 2 ≤ y) :
    dyadPhi j y = 0 := by
  unfold dyadPhi
  have h1 : 1 / 2 ≤ y - (j : ℝ) := by linarith
  have h2 : 1 / 2 ≤ y - ((j - 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [w0_eq_zero_of_ge h1, w0_eq_zero_of_ge h2, sub_self]

lemma dyadPhi_eq_zero_of_le (j : ℤ) {y : ℝ} (hy : y ≤ (j : ℝ) - 3 / 2) :
    dyadPhi j y = 0 := by
  unfold dyadPhi
  have h1 : y - (j : ℝ) ≤ -1 / 2 := by linarith
  have h2 : y - ((j - 1 : ℤ) : ℝ) ≤ -1 / 2 := by push_cast; linarith
  rw [w0_eq_one_of_le h1, w0_eq_one_of_le h2, sub_self]

lemma dyadPhi_sum_eq_one {J0 J1 : ℤ} (hJ : J0 ≤ J1) {y : ℝ}
    (hlo : (J0 : ℝ) - 1 / 2 ≤ y) (hhi : y ≤ (J1 : ℝ) - 1 / 2) :
    ∑ j ∈ Finset.Icc J0 J1, dyadPhi j y = 1 := by
  have htel : ∀ n : ℕ, ∀ a : ℤ,
      ∑ j ∈ Finset.Icc a (a + (n : ℤ)), dyadPhi j y =
        w0 (y - ((a + (n : ℤ) : ℤ) : ℝ)) - w0 (y - ((a - 1 : ℤ) : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro a
      simp [dyadPhi]
    | succ n ih =>
      intro a
      have hsub : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
          insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (n : ℤ))) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : a + ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc a (a + (n : ℤ)) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_insert hnot, ih a]
      unfold dyadPhi
      have hpred : a + ((n + 1 : ℕ) : ℤ) - 1 = a + (n : ℤ) := by push_cast; ring
      rw [hpred]
      ring
  let n : ℕ := (J1 - J0).toNat
  have hJ1 : J1 = J0 + (n : ℤ) := by
    dsimp only [n]
    omega
  rw [hJ1, htel n J0, ← hJ1]
  have h1 : y - (J1 : ℝ) ≤ -1 / 2 := by linarith
  have h2 : 1 / 2 ≤ y - ((J0 - 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [w0_eq_one_of_le h1, w0_eq_zero_of_ge h2, sub_zero]

lemma dyadPhi_iteratedDeriv_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℤ, ∀ y : ℝ, |iteratedDeriv k (dyadPhi j) y| ≤ C := by
  obtain ⟨C0, hC0, hbd⟩ := w0_iteratedDeriv_bound k
  refine ⟨2 * C0, by positivity, fun j y => ?_⟩
  have h1 : iteratedDeriv k (fun t : ℝ => w0 (t - (j : ℝ))) y = iteratedDeriv k w0 (y - (j : ℝ)) := by
    simpa [sub_eq_add_neg] using congrFun (iteratedDeriv_comp_add_const k w0 (-(j : ℝ))) y
  have h2 : iteratedDeriv k (fun t : ℝ => w0 (t - ((j - 1 : ℤ) : ℝ))) y =
      iteratedDeriv k w0 (y - ((j - 1 : ℤ) : ℝ)) := by
    simpa [sub_eq_add_neg] using congrFun (iteratedDeriv_comp_add_const k w0 (-((j - 1 : ℤ) : ℝ))) y
  have hsub : iteratedDeriv k (dyadPhi j) y =
      iteratedDeriv k (fun t : ℝ => w0 (t - (j : ℝ))) y -
      iteratedDeriv k (fun t : ℝ => w0 (t - ((j - 1 : ℤ) : ℝ))) y := by
    unfold dyadPhi
    exact iteratedDeriv_sub
      ((w0_contDiff.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt
      ((w0_contDiff.of_le (by simp)).comp (contDiff_id.sub contDiff_const)).contDiffAt
  rw [hsub, h1, h2]
  calc |iteratedDeriv k w0 (y - (j : ℝ)) - iteratedDeriv k w0 (y - ((j - 1 : ℤ) : ℝ))|
      ≤ |iteratedDeriv k w0 (y - (j : ℝ))| + |iteratedDeriv k w0 (y - ((j - 1 : ℤ) : ℝ))| :=
        abs_sub _ _
    _ ≤ C0 + C0 := add_le_add (hbd _) (hbd _)
    _ = 2 * C0 := by ring

/-! ### Section 3: Complex additive character and 1D AP Poisson summation -/

def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I)

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * (x : ℂ) * Complex.I = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_zero : eC 0 = 1 := by
  simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eC_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) : eC x = eC y := by
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, eC_add, eC_int, mul_one]

lemma fourier_eq_integral_eC (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, f x * eC (-(ξ * x)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  unfold eC
  congr 2
  push_cast
  ring

lemma fourier_decay_of_contDiff_two {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0) :
    (𝓕 f) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  have hda : f a = 0 ∧ deriv f a = 0 := by
    have h0 : f =ᶠ[nhdsWithin a (Set.Iio a)] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hsupp x (fun h => not_lt_of_ge h.1 hx)
    have hfa : f a = 0 := by
      have hlim := (hf.continuous.continuousAt (x := a)).continuousWithinAt (s := Set.Iio a) |>.tendsto
      have hlim0 : Tendsto (fun _ : ℝ => (0 : ℂ)) (nhdsWithin a (Set.Iio a)) (nhds 0) := tendsto_const_nhds
      have hne : (nhdsWithin a (Set.Iio a)).NeBot := nhdsWithin_Iio_neBot (le_refl a)
      exact tendsto_nhds_unique (hlim.congr' h0) hlim0
    have hdfa : deriv f a = 0 := by
      have hd1 : HasDerivAt f (deriv f a) a := (hf.differentiable (by norm_num) a).hasDerivAt
      have hd2 : HasDerivWithinAt f (deriv f a) (Set.Iio a) a := hd1.hasDerivWithinAt
      have hd0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℂ)) 0 (Set.Iio a) a := hasDerivWithinAt_const a _ 0
      have hd0' : HasDerivWithinAt f 0 (Set.Iio a) a := hd0.congr_of_eventuallyEq (h0.mono fun x hx => hx) hfa
      exact (hd2.derivWithin (uniqueDiffWithinAt_Iio a)).symm.trans (hd0'.derivWithin (uniqueDiffWithinAt_Iio a))
    exact ⟨hfa, hdfa⟩
  have hdb : f b = 0 ∧ deriv f b = 0 := by
    have h0 : f =ᶠ[nhdsWithin b (Set.Ioi b)] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hsupp x (fun h => not_lt_of_ge h.2 hx)
    have hfb : f b = 0 := by
      have hlim := (hf.continuous.continuousAt (x := b)).continuousWithinAt (s := Set.Ioi b) |>.tendsto
      have hlim0 : Tendsto (fun _ : ℝ => (0 : ℂ)) (nhdsWithin b (Set.Ioi b)) (nhds 0) := tendsto_const_nhds
      have hne : (nhdsWithin b (Set.Ioi b)).NeBot := nhdsWithin_Ioi_neBot (le_refl b)
      exact tendsto_nhds_unique (hlim.congr' h0) hlim0
    have hdfb : deriv f b = 0 := by
      have hd1 : HasDerivAt f (deriv f b) b := (hf.differentiable (by norm_num) b).hasDerivAt
      have hd2 : HasDerivWithinAt f (deriv f b) (Set.Ioi b) b := hd1.hasDerivWithinAt
      have hd0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℂ)) 0 (Set.Ioi b) b := hasDerivWithinAt_const b _ 0
      have hd0' : HasDerivWithinAt f 0 (Set.Ioi b) b := hd0.congr_of_eventuallyEq (h0.mono fun x hx => hx) hfb
      exact (hd2.derivWithin (uniqueDiffWithinAt_Ioi b)).symm.trans (hd0'.derivWithin (uniqueDiffWithinAt_Ioi b))
    exact ⟨hfb, hdfb⟩
  have hf2_cont : Continuous (deriv (deriv f)) := by
    have hcd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    exact (contDiff_one_iff_deriv.mp hcd1).2
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hf2_cont.continuousOn
  let C : ℝ := (max M2 0 * (b - a)) / (2 * Real.pi) ^ 2
  refine IsBigO.of_bound C ?_
  have hev : ∀ᶠ ξ : ℝ in cocompact ℝ, 1 ≤ |ξ| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with ξ hξ
      rw [abs_of_nonpos (by linarith)]; linarith
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ξ hξ
      rw [abs_of_nonneg (by linarith)]; exact hξ
  filter_upwards [hev] with ξ hξ
  have hξ_ne : ξ ≠ 0 := by intro h; rw [h, abs_zero] at hξ; linarith
  have hc_ne : (-2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hxc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hxc) Complex.I_ne_zero
  let c : ℂ := -2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I
  have hF_int : 𝓕 f ξ = ∫ x in a..b, f x * Complex.exp (c * (x : ℂ)) := by
    rw [fourier_eq_integral_eC]
    have hcomp : ∫ x : ℝ, f x * eC (-(ξ * x)) = ∫ x in Set.Ioc a b, f x * eC (-(ξ * x)) := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hnot : x ∉ Set.Icc a b ∨ x = a := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt
        · rcases lt_or_eq_of_le hle with hlt | rfl
          · exact Or.inl fun hc => not_lt_of_ge hc.1 hlt
          · exact Or.inr rfl
        · exact Or.inl fun hc => not_lt_of_ge hc.2 hgt
      rcases hnot with hnot | rfl
      · simp [hsupp x hnot]
      · simp [hda.1]
    rw [hcomp, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold eC c
    congr 2
    push_cast
    ring
  have hibp1 : ∫ x in a..b, f x * Complex.exp (c * (x : ℂ)) =
      -(c⁻¹) * ∫ x in a..b, deriv f x * Complex.exp (c * (x : ℂ)) := by
    have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt f (deriv f x) x := fun x _ =>
      (hf.differentiable (by norm_num) x).hasDerivAt
    have hv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.const_mul c⁻¹
      refine h2.congr_deriv ?_
      rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hcd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
    have hu' : IntervalIntegrable (deriv f) volume a b := hcd1.continuous.intervalIntegrable a b
    have hv' : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume a b :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    rw [hda.1, hdb.1] at h
    simp only [zero_mul, sub_self, zero_sub] at h
    rw [h]
    have heq : (∫ x in a..b, deriv f x * (c⁻¹ * Complex.exp (c * (x : ℂ)))) =
        c⁻¹ * ∫ x in a..b, deriv f x * Complex.exp (c * (x : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [heq]; ring
  have hibp2 : ∫ x in a..b, deriv f x * Complex.exp (c * (x : ℂ)) =
      -(c⁻¹) * ∫ x in a..b, deriv (deriv f) x * Complex.exp (c * (x : ℂ)) := by
    have hcd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
    have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x _ =>
      (hcd1.differentiable (by norm_num) x).hasDerivAt
    have hv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.const_mul c⁻¹
      refine h2.congr_deriv ?_
      rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hu' : IntervalIntegrable (deriv (deriv f)) volume a b := hf2_cont.intervalIntegrable a b
    have hv' : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume a b :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    rw [hda.2, hdb.2] at h
    simp only [zero_mul, sub_self, zero_sub] at h
    rw [h]
    have heq : (∫ x in a..b, deriv (deriv f) x * (c⁻¹ * Complex.exp (c * (x : ℂ)))) =
        c⁻¹ * ∫ x in a..b, deriv (deriv f) x * Complex.exp (c * (x : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [heq]; ring
  rw [hF_int, hibp1, hibp2]
  have hnorm_c : ‖c‖ = 2 * Real.pi * |ξ| := by
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  have hnorm_int : ‖∫ x in a..b, deriv (deriv f) x * Complex.exp (c * (x : ℂ))‖ ≤
      max M2 0 * (b - a) := by
    calc ‖∫ x in a..b, deriv (deriv f) x * Complex.exp (c * (x : ℂ))‖
        ≤ ∫ x in a..b, ‖deriv (deriv f) x * Complex.exp (c * (x : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _x in a..b, max M2 0 := by
          refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun x hx => ?_
          · exact ((hf2_cont.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).norm).intervalIntegrable a b
          · rw [norm_mul]
            have hexp : ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
              have harg : c * (x : ℂ) = ((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by
                dsimp only [c]; push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hexp, mul_one]
            exact (hM2 x hx).trans (le_max_left _ _)
      _ = max M2 0 * (b - a) := by simp [mul_comm]
  have hpow : ‖|ξ| ^ (-2 : ℝ)‖ = (|ξ| ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg ξ), Real.rpow_natCast]
  rw [hpow]
  have hsimp : -c⁻¹ * (-c⁻¹ * ∫ x in a..b, deriv (deriv f) x * Complex.exp (c * (x : ℂ))) =
      (c⁻¹) ^ 2 * ∫ x in a..b, deriv (deriv f) x * Complex.exp (c * (x : ℂ)) := by ring
  rw [hsimp, norm_mul, norm_pow, norm_inv, hnorm_c]
  calc ((2 * Real.pi * |ξ|)⁻¹) ^ 2 * ‖∫ x in a..b, deriv (deriv f) x * Complex.exp (c * (x : ℂ))‖
      ≤ ((2 * Real.pi * |ξ|)⁻¹) ^ 2 * (max M2 0 * (b - a)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = C * (|ξ| ^ 2)⁻¹ := by
        dsimp only [C]
        rw [mul_inv, mul_pow, inv_pow, inv_pow]
        ring

/-- 1D Poisson summation on an arithmetic progression u + q*n for compactly supported C^2 functions. -/
theorem poisson_ap_of_contDiff_two {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 f) (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0)
    {q : ℝ} (hq : 0 < q) (u : ℝ) :
    ∑' n : ℤ, f (u + q * (n : ℝ)) =
      ((q⁻¹ : ℝ) : ℂ) * ∑' k : ℤ,
        eC ((k : ℝ) * u / q) * ∫ x in a..b, f x * eC (-((k : ℝ) * x / q)) := by
  have hf_dec : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine IsBigO.of_bound 0 ?_
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [Filter.eventually_lt_atBot a] with x hx
      rw [hsupp x (fun hc => not_lt_of_ge hc.1 hx), norm_zero, zero_mul]
    · filter_upwards [Filter.eventually_gt_atTop b] with x hx
      rw [hsupp x (fun hc => not_lt_of_ge hc.2 hx), norm_zero, zero_mul]
  have hFf_dec := fourier_decay_of_contDiff_two hab hf hsupp
  have hps := AnalyticNumberTheory.AnalyticTools.Summation.poisson_summation_scale_rpow_decay
    hf.continuous (show (1 : ℝ) < 2 by norm_num) hf_dec hFf_dec hq u
  rw [hps]
  congr 1
  refine tsum_congr fun k => ?_
  rw [mul_comm, fourier_eq_integral_eC]
  have hfour : fourier k ((u / q : ℝ) : UnitAddCircle) = eC ((k : ℝ) * u / q) := by
    rw [fourier_coe_apply]
    unfold eC
    congr 1
    push_cast
    simp only [div_one]
    ring
  rw [hfour]
  congr 1
  have hfa : f a = 0 := by
    have h0 : f =ᶠ[nhdsWithin a (Set.Iio a)] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hsupp x (fun h => not_lt_of_ge h.1 hx)
    have hlim := (hf.continuous.continuousAt (x := a)).continuousWithinAt (s := Set.Iio a) |>.tendsto
    have hne : (nhdsWithin a (Set.Iio a)).NeBot := nhdsWithin_Iio_neBot (le_refl a)
    exact tendsto_nhds_unique (hlim.congr' h0) tendsto_const_nhds
  have hcomp : ∫ x : ℝ, f x * eC (-((k : ℝ) / q * x)) =
      ∫ x in Set.Ioc a b, f x * eC (-((k : ℝ) / q * x)) := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hle | hgt
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · simp [hsupp x (fun hc => not_lt_of_ge hc.1 hlt)]
      · simp [hfa]
    · simp [hsupp x (fun hc => not_lt_of_ge hc.2 hgt)]
  rw [hcomp, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 2
  ring

/-! ### Section 4: Complete Kloosterman Weil bound, Ramanujan sum, gcd & divisor bounds -/

def kloostermanSum (q : ℕ) [NeZero q] (A B : ℤ) : ℂ :=
  ∑ x : (ZMod q)ˣ,
    eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
      ((B : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ))

theorem norm_kloostermanSum_le (q : ℕ) [NeZero q] (A B : ℤ) :
    ‖kloostermanSum q A B‖ ≤
      ((Nat.divisors q).card : ℝ) *
        Real.sqrt ((Nat.gcd (Nat.gcd A.natAbs B.natAbs) q : ℝ) * (q : ℝ)) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  let m : ℕ := (A % (q : ℤ)).toNat
  let n : ℕ := (B % (q : ℤ)).toNat
  have hm_eq : (m : ℤ) = A % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg A (by exact_mod_cast hq0))
  have hn_eq : (n : ℤ) = B % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg B (by exact_mod_cast hq0))
  have hgcd_m : Nat.gcd m q = Nat.gcd A.natAbs q := by
    have h1 : Nat.gcd m q = Int.gcd (A % (q : ℤ)) (q : ℤ) := by rw [← hm_eq]; rfl
    rw [h1, Int.gcd_emod]; rfl
  have hgcd_n : Nat.gcd n q = Nat.gcd B.natAbs q := by
    have h1 : Nat.gcd n q = Int.gcd (B % (q : ℤ)) (q : ℤ) := by rw [← hn_eq]; rfl
    rw [h1, Int.gcd_emod]; rfl
  have hgcd_eq : Nat.gcd (Nat.gcd m n) q = Nat.gcd (Nat.gcd A.natAbs B.natAbs) q := by
    have hl : Nat.gcd (Nat.gcd m n) q = Nat.gcd (Nat.gcd m q) (Nat.gcd n q) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_left m n)) (Nat.gcd_dvd_right _ q))
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_right m n)) (Nat.gcd_dvd_right _ q))
      · exact Nat.dvd_gcd
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
            ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hr : Nat.gcd (Nat.gcd A.natAbs B.natAbs) q = Nat.gcd (Nat.gcd A.natAbs q) (Nat.gcd B.natAbs q) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ q))
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ q).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ q))
      · exact Nat.dvd_gcd
          (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
            ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    rw [hl, hgcd_m, hgcd_n, ← hr]
  have hweil := Conjectures.SieveParity.KloostermanGeneralWeilBound q m n hq
  dsimp only at hweil
  simp only [hq0, ↓reduceDIte] at hweil
  rw [hgcd_eq] at hweil
  have hsum_eq : kloostermanSum q A B =
      ∑ x : (ZMod q)ˣ,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((m * (x : ZMod q).val + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))) := by
    unfold kloostermanSum
    apply Finset.sum_congr rfl
    intro x _
    obtain ⟨ka, hka⟩ : (q : ℤ) ∣ (A - (m : ℤ)) := by
      rw [hm_eq]; exact ⟨A / (q : ℤ), by have := Int.mul_ediv_add_emod A (q : ℤ); omega⟩
    obtain ⟨kb, hkb⟩ : (q : ℤ) ∣ (B - (n : ℤ)) := by
      rw [hn_eq]; exact ⟨B / (q : ℤ), by have := Int.mul_ediv_add_emod B (q : ℤ); omega⟩
    have harg_eq :
        eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((B : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) =
        eC ((((m : ℝ) * ((x : ZMod q).val : ℝ)) +
          ((n : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ)) := by
      apply eC_eq_of_int_sub (k := ka * ((x : ZMod q).val : ℤ) + kb * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ))
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      have hkaR : (A : ℝ) - (m : ℝ) = (q : ℝ) * (ka : ℝ) := by exact_mod_cast hka
      have hkbR : (B : ℝ) - (n : ℝ) = (q : ℝ) * (kb : ℝ) := by exact_mod_cast hkb
      push_cast
      field_simp [hqR]
      nlinarith only [hkaR, hkbR]
    rw [harg_eq]
    unfold eC
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  exact hweil

lemma norm_kloostermanSum_zero_left_le (q : ℕ) [NeZero q] (B : ℤ) :
    ‖kloostermanSum q 0 B‖ ≤
      ((Nat.divisors q).card : ℝ) * (Nat.gcd B.natAbs q : ℝ) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : q ≠ 0 := NeZero.ne q
  have hinv_sum : kloostermanSum q 0 B =
      ∑ x : (ZMod q)ˣ, eC (((B : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) := by
    unfold kloostermanSum
    refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ fun x => ?_
    simp
  rw [hinv_sum]
  have hfilt : (∑ x : (ZMod q)ˣ, eC (((B : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ))) =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) := by
    refine Finset.sum_bij (fun x _ => (x : ZMod q).val) ?_ ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt _, ?_⟩
      have hu : IsUnit (((x : ZMod q).val : ℕ) : ZMod q) := by
        rw [ZMod.natCast_zmod_val]
        exact x.isUnit
      exact (ZMod.isUnit_iff_coprime _ _).mp hu
    · intro x1 _ x2 _ heq
      exact Units.ext ((ZMod.val_injective q) heq)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hr.2
      refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
      simpa using ZMod.val_natCast_of_lt hr.1
    · intro x _; rfl
  rw [hfilt]
  have hmob : ∀ r ∈ Finset.range q,
      (if Nat.Coprime r q then (1 : ℂ) else 0) =
        ∑ d ∈ (Nat.gcd r q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    intro r _
    have hsum : (∑ d ∈ (Nat.gcd r q).divisors, (ArithmeticFunction.moebius d : ℤ)) =
        if Nat.gcd r q = 1 then 1 else 0 := by
      have hm := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd r q)
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hm
      rw [← hm, ← Nat.sum_divisorsAntidiagonal (f := fun a _ => ArithmeticFunction.moebius a)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := by
        have hmem := Nat.mem_divisorsAntidiagonal.mp hx
        intro hz
        rw [hz, mul_zero] at hmem
        exact hmem.2 hmem.1.symm
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
    have hcast := congrArg (fun z : ℤ => (z : ℂ)) hsum
    simpa [Nat.Coprime] using hcast.symm
  have hexpand : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / d), eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ)) := by
    have h1 : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) =
        ∑ r ∈ Finset.range q,
          (∑ d ∈ (Nat.gcd r q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← hmob r hr]
      split_ifs <;> simp
    rw [h1]
    have h2 : ∑ r ∈ Finset.range q,
          (∑ d ∈ (Nat.gcd r q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) =
        ∑ r ∈ Finset.range q,
          ∑ d ∈ q.divisors,
            if d ∣ r then ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              eC (((B : ℝ) * (r : ℝ)) / (q : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdr, hdq⟩, _⟩; exact ⟨⟨hdq, hq0⟩, hdr⟩
      · rintro ⟨⟨hdq, _⟩, hdr⟩; exact ⟨⟨hdr, hdq⟩, Nat.gcd_ne_zero_right hq0⟩
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [Nat.div_mul_cancel hd_dvd]; exact hr.1)
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_filter] at hr1 hr2
      have h1 := Nat.div_mul_cancel hr1.2
      have h2 := Nat.div_mul_cancel hr2.2
      rw [← h1, heq, h2]
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨m * d, ?_, Nat.mul_div_cancel m hd_pos⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_left d m⟩
      calc m * d < (q / d) * d := Nat.mul_lt_mul_of_pos_right hm hd_pos
        _ = q := Nat.div_mul_cancel hd_dvd
    · intro r hr
      rw [Finset.mem_filter] at hr
      congr 2
      have hqeq : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd_dvd
      have hreq : ((r / d : ℕ) : ℝ) * (d : ℝ) = (r : ℝ) := by exact_mod_cast Nat.div_mul_cancel hr.2
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      have hqdR : ((q / d : ℕ) : ℝ) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at hqeq; exact hqR hqeq.symm
      field_simp [hqR, hqdR]
      rw [← hqeq, ← hreq]
      ring
  rw [hexpand]
  have hinner : ∀ d ∈ q.divisors,
      ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Finset.range (q / d), eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖ ≤
        (Nat.gcd B.natAbs q : ℝ) := by
    intro d hd
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_mem_divisors hd)
    have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul]
    by_cases hdiv : (q / d : ℕ) ∣ B.natAbs
    · have hle_gcd : q / d ≤ Nat.gcd B.natAbs q :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hdiv (Nat.div_dvd_of_dvd hd_dvd))
      have htriv : ‖∑ m ∈ Finset.range (q / d), eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖ ≤
          ((q / d : ℕ) : ℝ) := by
        calc ‖∑ m ∈ Finset.range (q / d), eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖
            ≤ ∑ m ∈ Finset.range (q / d), ‖eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖ :=
              norm_sum_le _ _
          _ = ((q / d : ℕ) : ℝ) := by simp [norm_eC]
      calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ *
              ‖∑ m ∈ Finset.range (q / d), eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖
          ≤ 1 * ((q / d : ℕ) : ℝ) := mul_le_mul hmu htriv (norm_nonneg _) (by norm_num)
        _ ≤ (Nat.gcd B.natAbs q : ℝ) := by rw [one_mul]; exact_mod_cast hle_gcd
    · let N : ℕ := q / d
      let w : ℂ := eC ((B : ℝ) / (N : ℝ))
      have hw_ne : w ≠ 1 := by
        intro hw1
        unfold w eC at hw1
        rw [Complex.exp_eq_one_iff] at hw1
        obtain ⟨k, hk⟩ := hw1
        have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have hkeq : ((B : ℝ) / (N : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ hpi
          calc ((B : ℝ) / (N : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = 2 * (Real.pi : ℂ) * (((B : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        have hkeqR : (B : ℝ) / (N : ℝ) = (k : ℝ) := by exact_mod_cast hkeq
        have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hqd_pos.ne'
        have hBint : B = k * (N : ℤ) := by
          have : (B : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff hNR).mp hkeqR
          exact_mod_cast this
        apply hdiv
        exact ⟨k.natAbs, by
          have := congrArg Int.natAbs hBint
          simpa [Int.natAbs_mul, mul_comm] using this⟩
      have hgeom : ∑ m ∈ Finset.range N, eC (((B : ℝ) * (m : ℝ)) / (N : ℝ)) = 0 := by
        have hpow : ∀ m ∈ Finset.range N, eC (((B : ℝ) * (m : ℝ)) / (N : ℝ)) = w ^ m := by
          intro m _
          unfold w eC
          rw [← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rw [Finset.sum_congr rfl hpow]
        have hmul := geom_sum_mul w N
        have hwN : w ^ N = 1 := by
          unfold w eC
          rw [← Complex.exp_nat_mul]
          have hNR : (N : ℂ) ≠ 0 := by exact_mod_cast hqd_pos.ne'
          have harg : (N : ℂ) * (2 * (Real.pi : ℂ) * (((B : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
              (B : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hNR]
          rw [harg]
          exact Complex.exp_int_mul_two_pi_mul_I B
        rw [hwN, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw_ne)
      rw [hgeom, norm_zero, mul_zero]
      exact Nat.cast_nonneg _
  calc ‖∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ m ∈ Finset.range (q / d), eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖
      ≤ ∑ d ∈ q.divisors, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ m ∈ Finset.range (q / d), eC (((B : ℝ) * (m : ℝ)) / ((q / d : ℕ) : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ q.divisors, (Nat.gcd B.natAbs q : ℝ) := Finset.sum_le_sum hinner
    _ = ((Nat.divisors q).card : ℝ) * (Nat.gcd B.natAbs q : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Average of sqrt(gcd(l, q)) over 1 <= l <= L is at most L * d(q). -/
lemma sum_sqrt_gcd_le (q L : ℕ) (hq : 1 ≤ q) :
    ∑ l ∈ Finset.Icc 1 L, Real.sqrt (Nat.gcd l q : ℝ) ≤
      (L : ℝ) * ((Nat.divisors q).card : ℝ) := by
  have hpt : ∀ l ∈ Finset.Icc 1 L,
      Real.sqrt (Nat.gcd l q : ℝ) ≤ ∑ d ∈ q.divisors, if d ∣ l then Real.sqrt (d : ℝ) else 0 := by
    intro l _
    have hmem : Nat.gcd l q ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right l q, by omega⟩
    have hdvd : Nat.gcd l q ∣ l := Nat.gcd_dvd_left l q
    have hle := Finset.single_le_sum (f := fun d => if d ∣ l then Real.sqrt (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem
    simpa [hdvd] using hle
  calc ∑ l ∈ Finset.Icc 1 L, Real.sqrt (Nat.gcd l q : ℝ)
      ≤ ∑ l ∈ Finset.Icc 1 L, ∑ d ∈ q.divisors, if d ∣ l then Real.sqrt (d : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ q.divisors, ∑ l ∈ Finset.Icc 1 L, if d ∣ l then Real.sqrt (d : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (L : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 L).filter (fun l => d ∣ l)).card ≤ L / d := by
          have hsub : ((Finset.Icc 1 L).filter (fun l => d ∣ l)) ⊆
              (Finset.Icc 1 (L / d)).image (fun k => k * d) := by
            intro l hl
            rw [Finset.mem_filter, Finset.mem_Icc] at hl
            rw [Finset.mem_image]
            refine ⟨l / d, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hl.1.2⟩, Nat.div_mul_cancel hl.2⟩
            exact Nat.div_pos (Nat.le_of_dvd (by omega) hl.2) hd_pos
          calc ((Finset.Icc 1 L).filter (fun l => d ∣ l)).card
              ≤ ((Finset.Icc 1 (L / d)).image (fun k => k * d)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (L / d)).card := Finset.card_image_le
            _ = L / d := by simp
        have hcardR : (((Finset.Icc 1 L).filter (fun l => d ∣ l)).card : ℝ) ≤ (L : ℝ) / (d : ℝ) := by
          calc (((Finset.Icc 1 L).filter (fun l => d ∣ l)).card : ℝ)
              ≤ ((L / d : ℕ) : ℝ) := by exact_mod_cast hcard
            _ ≤ (L : ℝ) / (d : ℝ) := Nat.cast_div_le
        have hsq : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith only [hd1]
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        calc (((Finset.Icc 1 L).filter (fun l => d ∣ l)).card : ℝ) * Real.sqrt (d : ℝ)
            ≤ ((L : ℝ) / (d : ℝ)) * (d : ℝ) :=
              mul_le_mul hcardR hsq (Real.sqrt_nonneg _) (by positivity)
          _ = (L : ℝ) := div_mul_cancel₀ _ hdR_pos.ne'
    _ = (L : ℝ) * ((Nat.divisors q).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Standard elementary divisor bound d(n) <= C_eps * n^eps for all n >= 1. -/
theorem divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  -- Use the classic multiplicative product bound: d(n) / n^eps = prod_{p^a || n} (a + 1) / p^{a*eps}
  -- Wait: even simpler! Product over primes p <= 2^{1/eps} of sup_a (a+1) / p^{a*eps} <= C!
  -- Actually for p >= 2^{1/eps}, p^eps >= 2, so (a + 1) <= 2^a <= p^{a*eps} => (a+1)/p^{a*eps} <= 1!
  let P0 : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 1
  have hprime_ge : ∀ p a : ℕ, p.Prime → P0 ≤ p → ((a + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ ε) ^ a := by
    intro p a _ hp
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have h1 : (2 : ℝ) ^ (1 / ε) ≤ (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p)
        linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_ge hε.le
    have ha2 : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
      induction a with
      | zero => norm_num
      | succ k ih =>
        push_cast [pow_succ] at ih ⊢
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    exact ha2.trans (pow_le_pow_left₀ (by norm_num) h2le a)
  have hsmall : ∀ p : ℕ, p.Prime → ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℕ, ((a + 1 : ℕ) : ℝ) ≤ M * ((p : ℝ) ^ ε) ^ a := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpe : 1 < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
    let r : ℝ := (p : ℝ) ^ ε - 1
    have hr : 0 < r := by linarith
    refine ⟨max 1 (1 / r + 1), le_max_left _ _, fun a => ?_⟩
    have hber : 1 + (a : ℝ) * r ≤ ((p : ℝ) ^ ε) ^ a := by
      have h := one_add_mul_le_pow (show -2 ≤ r by linarith) a
      simpa [r] using h
    have h1 : ((a + 1 : ℕ) : ℝ) ≤ (1 / r + 1) * (1 + (a : ℝ) * r) := by
      push_cast
      have hmul : (1 / r + 1) * (1 + (a : ℝ) * r) = 1 / r + (a : ℝ) + 1 + (a : ℝ) * r := by
        field_simp [hr.ne']; ring
      rw [hmul]
      have : 0 ≤ 1 / r + (a : ℝ) * r := by positivity
      linarith
    have hpos : 0 ≤ 1 + (a : ℝ) * r := by positivity
    calc ((a + 1 : ℕ) : ℝ)
        ≤ (1 / r + 1) * (1 + (a : ℝ) * r) := h1
      _ ≤ max 1 (1 / r + 1) * (1 + (a : ℝ) * r) := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
      _ ≤ max 1 (1 / r + 1) * ((p : ℝ) ^ ε) ^ a :=
          mul_le_mul_of_nonneg_left hber (le_trans (by norm_num) (le_max_left _ _))
  -- Build a single uniform constant M0 for all primes p < P0
  have h_one_le_prod : ∀ (s : Finset ℕ) (g : ℕ → ℝ), (∀ x ∈ s, 1 ≤ g x) → 1 ≤ ∏ x ∈ s, g x := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := hg a (Finset.mem_insert_self a s)
      have h2 := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      nlinarith only [h1, h2]
  have h_prod_le_prod : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
    intro s f g hf hfg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
        (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
  have h_prod_rpow : ∀ (s : Finset ℕ) (g : ℕ → ℝ),
      (∀ x ∈ s, 0 ≤ g x) → (∏ x ∈ s, g x) ^ ε = ∏ x ∈ s, (g x) ^ ε := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hg a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun x hx => hg x (Finset.mem_insert_of_mem hx)),
        ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))]
  let C : ℝ := ∏ p ∈ (Finset.range P0).filter Nat.Prime,
    max 1 (1 / ((p : ℝ) ^ ε - 1) + 1)
  have hC_ge1 : 1 ≤ C := by
    dsimp only [C]
    exact h_one_le_prod _ _ fun _ _ => le_max_left _ _
  refine ⟨C, by linarith, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard_eq : ((Nat.divisors n).card : ℝ) =
      ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ)) := by
    have hnat : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hn0
    rw [hnat, Nat.cast_prod]
  have hn_eq : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hn0
    conv_lhs => rw [hfac, Nat.cast_prod]
    rw [h_prod_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ ε), ← Real.rpow_mul (Nat.cast_nonneg p),
      ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  rw [hcard_eq, hn_eq]
  let f : ℕ → ℝ := fun p => if p < P0 then max 1 (1 / ((p : ℝ) ^ ε - 1) + 1) else 1
  have hprod_le : (∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ))) ≤
      (∏ p ∈ n.primeFactors, f p) * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    rw [← Finset.prod_mul_distrib]
    refine h_prod_le_prod _ _ _ (fun _ _ => by positivity) (fun p hp => ?_)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hlt : p < P0
    · simp only [f, hlt, ite_true]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hpe : 1 < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
      let r : ℝ := (p : ℝ) ^ ε - 1
      have hr : 0 < r := by linarith
      have hber : 1 + (n.factorization p : ℝ) * r ≤ ((p : ℝ) ^ ε) ^ (n.factorization p) := by
        have h := one_add_mul_le_pow (show -2 ≤ r by linarith) (n.factorization p)
        simpa [r] using h
      have h1 : ((n.factorization p + 1 : ℕ) : ℝ) ≤ (1 / r + 1) * (1 + (n.factorization p : ℝ) * r) := by
        push_cast
        have hmul : (1 / r + 1) * (1 + (n.factorization p : ℝ) * r) =
            1 / r + (n.factorization p : ℝ) + 1 + (n.factorization p : ℝ) * r := by
          field_simp [hr.ne']; ring
        rw [hmul]
        have : 0 ≤ 1 / r + (n.factorization p : ℝ) * r := by positivity
        linarith
      calc ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ (1 / r + 1) * (1 + (n.factorization p : ℝ) * r) := h1
        _ ≤ max 1 (1 / r + 1) * (1 + (n.factorization p : ℝ) * r) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ max 1 (1 / r + 1) * ((p : ℝ) ^ ε) ^ (n.factorization p) :=
            mul_le_mul_of_nonneg_left hber (le_trans (by norm_num) (le_max_left _ _))
    · simp only [f, hlt, ite_false, one_mul]
      exact hprime_ge p (n.factorization p) hpp (not_lt.mp hlt)
  have hf_le_C : ∏ p ∈ n.primeFactors, f p ≤ C := by
    have hfilt : ∏ p ∈ n.primeFactors, f p =
        ∏ p ∈ n.primeFactors.filter (fun p => p < P0), max 1 (1 / ((p : ℝ) ^ ε - 1) + 1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P0)]
      have h2 : ∏ p ∈ n.primeFactors.filter (fun p => ¬p < P0), f p = 1 :=
        Finset.prod_eq_one fun p hp => by
          rw [Finset.mem_filter] at hp; simp [f, hp.2]
      rw [h2, mul_one]
      refine Finset.prod_congr rfl fun p hp => by
        rw [Finset.mem_filter] at hp; simp [f, hp.2]
    rw [hfilt]
    have hsub : n.primeFactors.filter (fun p => p < P0) ⊆ (Finset.range P0).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_range.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    have hCeq : C = (∏ p ∈ ((Finset.range P0).filter Nat.Prime) \ (n.primeFactors.filter (fun p => p < P0)),
        max 1 (1 / ((p : ℝ) ^ ε - 1) + 1)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p < P0), max 1 (1 / ((p : ℝ) ^ ε - 1) + 1)) :=
      (Finset.prod_sdiff hsub).symm
    rw [hCeq]
    have hge1 : 1 ≤ ∏ p ∈ ((Finset.range P0).filter Nat.Prime) \ (n.primeFactors.filter (fun p => p < P0)),
        max 1 (1 / ((p : ℝ) ^ ε - 1) + 1) :=
      h_one_le_prod _ _ fun _ _ => le_max_left _ _
    have hnn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => p < P0), max 1 (1 / ((p : ℝ) ^ ε - 1) + 1) :=
      Finset.prod_nonneg fun _ _ => le_trans (by norm_num) (le_max_left _ _)
    nlinarith only [hge1, hnn]
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hf_le_C (Finset.prod_nonneg fun _ _ => by positivity))

/-! ### Section 5: Oscillatory integral toolkit (weighted VdC, N-fold IBP, 2D product-phase) -/

end

end HeathBrown1979
