import Mathlib
import Conjectures.Goldbach.GouRatiosBalancedComplexWeights.ShiftedContours
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Growth

open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouSmoothedBounds GouMellinSelector GouAveraging GouMainContours GouConductorProjection
open GouInductionError GouExactCharacter GouSelectorTransform GouGrowth

namespace GouComplexWeights
noncomputable section

def AW (N q : ℕ) (α β : ℂ) : ℂ :=
  average (fun p => pairsW q α β (scaled N (freq p)))

def BW (N : ℕ) (η : ℝ) (q : ℕ) (α β : ℂ) : ℂ :=
  betaFactor α β * (N : ℂ) ^ (1 - α - β) * (count q : ℂ) *
    lineR (α.re + β.re) ((N : ℝ) / q) (2 * η) q

theorem average_sum_W (N : ℕ) (hN : 32 ≤ N) {α β : ℂ} (hα : 0 ≤ α.re) (hβ : 0 ≤ β.re) :
    average (fun p => ∑ q ∈ N.divisors, pairsW q α β (scaled N (freq p))) =
      ∑ q ∈ N.divisors, AW N q α β := by
  have hi (q : ℕ) : Integrable (fun p => phase p * pairsW q α β (scaled N (freq p))) box :=
    continuous_box_integrable
      ((show Continuous phase by unfold phase freq; fun_prop).mul (pairsW_continuous N q hα hβ hN))
  unfold AW GouAveraging.average
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun q _ => hi q), Finset.mul_sum]

theorem main_sum_W (N : ℕ) (hN : 0 < N) (he : Even N) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    {α β : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re ≤ 1 / 2)
    (hβ0 : 0 ≤ β.re) (hβ1 : β.re ≤ 1 / 2) (him : α.im + β.im = 0) :
    (∑ q ∈ N.divisors, BW N η q α β) +
        betaFactor α β * (N : ℂ) ^ (2 - α - β) * M (1 - ((α.re + β.re : ℝ) : ℂ)) =
      (N.totient : ℂ) * (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β := by
  have hmc := main_contour_R N hN he (r := α.re + β.re) ⟨by linarith, by linarith⟩
    (by positivity : 0 < 2 * η) (by linarith)
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpow : (N : ℂ) ^ (1 - α - β) * (N : ℂ) = (N : ℂ) ^ (2 - α - β) := by
    conv_lhs => rhs; rw [← Complex.cpow_one (N : ℂ)]
    rw [← Complex.cpow_add _ _ hNne]
    congr 1
    ring
  unfold BW
  have hsum : (∑ q ∈ N.divisors, betaFactor α β * (N : ℂ) ^ (1 - α - β) * (count q : ℂ) *
      lineR (α.re + β.re) ((N : ℝ) / q) (2 * η) q) =
      (betaFactor α β * (N : ℂ) ^ (1 - α - β)) *
        (∑ q ∈ N.divisors, (count q : ℂ) * lineR (α.re + β.re) ((N : ℝ) / q) (2 * η) q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hsum]
  calc
    (betaFactor α β * (N : ℂ) ^ (1 - α - β)) *
        (∑ q ∈ N.divisors, (count q : ℂ) * lineR (α.re + β.re) ((N : ℝ) / q) (2 * η) q) +
        betaFactor α β * (N : ℂ) ^ (2 - α - β) * M (1 - ((α.re + β.re : ℝ) : ℂ))
        = (betaFactor α β * (N : ℂ) ^ (1 - α - β)) *
          ((∑ q ∈ N.divisors, (count q : ℂ) * lineR (α.re + β.re) ((N : ℝ) / q) (2 * η) q) +
            (N : ℂ) * M (1 - ((α.re + β.re : ℝ) : ℂ))) := by
        rw [← hNpow]; ring
    _ = (betaFactor α β * (N : ℂ) ^ (1 - α - β)) * ((N.totient : ℂ) * (SS N : ℂ)) := by rw [hmc]
    _ = _ := by ring

theorem primitive_sum_bound_W (hGRH : GouRatioBounds.GRH) {ω η δ : ℝ} (hω : ω ≤ 1 / 2)
    (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hδ : 0 < δ) {Cq : ℝ} (hCq : 0 < Cq)
    (hqbound : ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ N : ℝ, 32 ≤ N →
      ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        ‖average (fun p => pairsW q α β (scaled N (freq p))) -
            betaFactor α β * (N : ℂ) ^ (1 - α - β) * (count q : ℂ) *
              lineR (α.re + β.re) (N / (q : ℝ)) (2 * η) q‖ ≤
          Cq * xiWeight α.im * N ^ (1 + 2 * η) * (q : ℝ) ^ (1 - ω + 105 * η + δ)) :
    ∃ Cp Cl : ℝ, 0 < Cp ∧ 0 < Cl ∧ ∀ N : ℕ, 32 ≤ N → Even N →
      ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        ‖(∑ q ∈ N.divisors, AW N q α β) -
            (N.totient : ℂ) * (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ ≤
          Cp * ((N : ℝ) ^ (3 / 2 + η) * (1 + |α.im|) + (N : ℝ) ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) +
            Cl * (N : ℝ) ^ (1 + 2 * η) +
            Cq * (N.divisors.card : ℝ) * xiWeight α.im * (N : ℝ) ^ (2 - ω + 107 * η + δ) := by
  obtain ⟨Cp, hCp, hp⟩ := principal_error_W hGRH hη hη1
  obtain ⟨Cl0, hCl0, hl⟩ := principal_line_bound_R hη hη1
  obtain ⟨Cβ, hCβ, hβb⟩ := betaFactor_bound
  refine ⟨Cp, Cβ * Cl0, hCp, by positivity, ?_⟩
  intro N hN he α β hα0 hα1 hβ0 hβ1 him
  have hN0 : 0 < N := by omega
  have hNR : 32 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR0 : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hNR1 : 1 ≤ (N : ℝ) := by linarith
  have hxi := xiWeight_pos α.im
  let d : ℕ → ℂ := fun q =>
    AW N q α β - BW N η q α β -
      (if q = 1 then betaFactor α β * (N : ℂ) ^ (2 - α - β) * M (1 - ((α.re + β.re : ℝ) : ℂ)) else 0)
  have hd : ∑ q ∈ N.divisors, d q =
      (∑ q ∈ N.divisors, AW N q α β) -
        (N.totient : ℂ) * (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β := by
    simp only [d, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' _ _]
    simp only [Nat.one_mem_divisors.mpr hN0.ne', ite_true]
    linear_combination -(main_sum_W N hN0 he hη hη1 hα0 hα1 hβ0 hβ1 him)
  have hdq (q : ℕ) (hq : q ∈ N.divisors) :
      ‖d q‖ ≤ (if q = 1 then
        Cp * ((N : ℝ) ^ (3 / 2 + η) * (1 + |α.im|) + (N : ℝ) ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) +
          (Cβ * Cl0) * (N : ℝ) ^ (1 + 2 * η)
      else 0) + Cq * xiWeight α.im * (N : ℝ) ^ (2 - ω + 107 * η + δ) := by
    have hq0 : 0 < q := Nat.pos_of_mem_divisors hq
    letI : NeZero q := ⟨hq0.ne'⟩
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN0 (Nat.dvd_of_mem_divisors hq)
    by_cases hq1 : q = 1
    · subst q
      have hprincipal := hp N hNR α β hα0 hα1 hβ0 hβ1 him
      have hline := hl (α.re + β.re) ⟨by linarith, by linarith⟩ N hNR1
      have hbf := hβb α β hα0 hα1 hβ0 hβ1 him
      have hNpow : ‖(N : ℂ) ^ (1 - α - β)‖ ≤ (N : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR0]
        have hre : (1 - α - β).re = 1 - α.re - β.re := by simp
        rw [hre]
        calc
          (N : ℝ) ^ (1 - α.re - β.re) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      have hB : ‖BW N η 1 α β‖ ≤ (Cβ * Cl0) * (N : ℝ) ^ (1 + 2 * η) := by
        simp only [BW, count, one_ne_zero, dite_false, ite_false, ite_true, Nat.cast_one,
          div_one, mul_one]
        rw [norm_mul, norm_mul]
        calc
          ‖betaFactor α β‖ * ‖(N : ℂ) ^ (1 - α - β)‖ * ‖lineR (α.re + β.re) (N : ℝ) (2 * η) 1‖
              ≤ Cβ * (N : ℝ) * (Cl0 * (N : ℝ) ^ (2 * η)) := by gcongr
          _ = (Cβ * Cl0) * ((N : ℝ) * (N : ℝ) ^ (2 * η)) := by ring
          _ = (Cβ * Cl0) * (N : ℝ) ^ (1 + 2 * η) := by rw [Real.rpow_add hNR0, Real.rpow_one]
      have hnorm : ‖d 1‖ ≤
          Cp * ((N : ℝ) ^ (3 / 2 + η) * (1 + |α.im|) + (N : ℝ) ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) +
            (Cβ * Cl0) * (N : ℝ) ^ (1 + 2 * η) := by
        have hed : d 1 = (AW N 1 α β -
            betaFactor α β * (N : ℂ) ^ (2 - α - β) * M (1 - ((α.re + β.re : ℝ) : ℂ))) -
            BW N η 1 α β := by dsimp [d]; ring
        rw [hed]
        exact (norm_sub_le _ _).trans (add_le_add hprincipal hB)
      simp only [ite_true]
      exact hnorm.trans (le_add_of_nonneg_right (by positivity))
    · by_cases hq2 : q = 2
      · subst q
        have hd2 : d 2 = 0 := by
          simp [d, AW, BW, pairsW_two, GouPrincipal.count_two, GouAveraging.average]
        rw [hd2, norm_zero]
        positivity
      · have hh := hqbound q (by omega) N hNR α β hα0 hα1 hβ0 hβ1 him
        have hepow : (N : ℝ) ^ (1 + 2 * η) * (N : ℝ) ^ (1 - ω + 105 * η + δ) =
            (N : ℝ) ^ (2 - ω + 107 * η + δ) := by
          rw [← Real.rpow_add hNR0]; congr 1; ring
        have hbn : ‖d q‖ ≤ Cq * xiWeight α.im * (N : ℝ) ^ (2 - ω + 107 * η + δ) := by
          dsimp [d, AW, BW]
          rw [if_neg hq1, sub_zero]
          calc
            _ ≤ Cq * xiWeight α.im * (N : ℝ) ^ (1 + 2 * η) * (q : ℝ) ^ (1 - ω + 105 * η + δ) := hh
            _ ≤ Cq * xiWeight α.im * (N : ℝ) ^ (1 + 2 * η) * (N : ℝ) ^ (1 - ω + 105 * η + δ) := by
              gcongr; linarith
            _ = _ := by rw [mul_assoc (Cq * xiWeight α.im), hepow]
        simpa only [hq1, ite_false, zero_add] using hbn
  rw [← hd]
  calc
    _ ≤ ∑ q ∈ N.divisors, ‖d q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ N.divisors, ((if q = 1 then
          Cp * ((N : ℝ) ^ (3 / 2 + η) * (1 + |α.im|) + (N : ℝ) ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) +
            (Cβ * Cl0) * (N : ℝ) ^ (1 + 2 * η)
        else 0) + Cq * xiWeight α.im * (N : ℝ) ^ (2 - ω + 107 * η + δ)) := Finset.sum_le_sum hdq
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const]
      simp only [Nat.one_mem_divisors.mpr hN0.ne', ite_true, nsmul_eq_mul]
      ring

set_option maxHeartbeats 1500000 in
theorem pointwise_W (hGRH : GouRatioBounds.GRH) {ω : ℝ} (hω : ω ≤ 1 / 2)
    (hRC : GouRatiosInput.RC ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ N : ℕ, 32 ≤ N → Even N →
      ∀ α β : ℂ, 0 ≤ α.re → α.re ≤ ω → 0 ≤ β.re → β.re ≤ ω →
        α.im + β.im = 0 → |α.im| ≤ κ * Real.log (N : ℝ) →
        ‖weightedConv N α β -
            (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ ≤
          C * (N : ℝ) ^ (1 - ω + ε) := by
  let ε' : ℝ := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'14 : ε' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨a, ha, ha1, hqunif⟩ := uniform_difference_W hGRH hω hRC
  let η : ℝ := min (a / 2) (min (1 / 32) (ε' / 1070))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hηa : η < a := (min_le_left _ _).trans_lt (by linarith)
  have hη1 : η ≤ 1 / 16 := (hηa.trans_le ha1).le
  have hηε : 107 * η ≤ ε' / 10 := by
    have hh : η ≤ ε' / 1070 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let δ : ℝ := ε' / 10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let κ : ℝ := min (1 / 10) (ε' / (10 * Real.pi))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  obtain ⟨Cq, hCq, hq⟩ := hqunif η hη hηa δ hδ
  obtain ⟨Cp, Cl, hCp, hCl, hprim⟩ := primitive_sum_bound_W hGRH hω hη hη1 hδ hCq hq
  obtain ⟨Bind, Kp, hBind, hKp, hind⟩ := integrated_induction_W hGRH hη hη1
  obtain ⟨C0, hC0, hbasic⟩ := GouGrowth.basic_bounds hδ hBind
  obtain ⟨L2, hL2, hlog2⟩ := GouGrowth.log_power 2 hδ
  let CE : ℝ := Bind * (Real.log 4 + 3) * L2
  have hCE : 0 < CE := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [CE]; positivity
  let Ctot : ℝ :=
    C0 + Real.exp 20 * (C0 * (2 * CE + C0) + 2 * Kp * C0 ^ 2) +
      2 * Cp * C0 * L2 + Cl * C0 + Cq * C0 ^ 2 * L2
  have hC0pos : 0 < C0 := by linarith
  refine ⟨Ctot, κ, by dsimp [Ctot]; positivity, hκ, ?_⟩
  intro N hN he α β hα0 hαω hβ0 hβω him hξ
  have hα1 : α.re ≤ 1 / 2 := hαω.trans hω
  have hβ1 : β.re ≤ 1 / 2 := hβω.trans hω
  have hN0 : 0 < N := by omega
  letI : NeZero N := ⟨hN0.ne'⟩
  have hNR : 32 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNR0 : 0 < (N : ℝ) := by linarith
  have hNR1 : 1 ≤ (N : ℝ) := by linarith
  have hφ0 : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  obtain ⟨hD0, hD, _, _, hbad, hR, hT⟩ := hbasic N hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR1
  have hξ_le_log : |α.im| ≤ Real.log (N : ℝ) := by
    have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    nlinarith
  have hL2N : (1 + Real.log (N : ℝ)) ^ 2 ≤ L2 * (N : ℝ) ^ δ := hlog2 N hNR1
  have h1ξ : 1 + |α.im| ≤ L2 * (N : ℝ) ^ δ := by
    calc
      1 + |α.im| ≤ 1 + Real.log (N : ℝ) := by linarith
      _ ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
      _ ≤ L2 * (N : ℝ) ^ δ := hL2N
  have h1ξsq : (1 + |α.im|) ^ 2 ≤ L2 * (N : ℝ) ^ δ := by
    calc
      (1 + |α.im|) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 := by gcongr
      _ ≤ L2 * (N : ℝ) ^ δ := hL2N
  have hexp_ξ : Real.exp (Real.pi * |α.im|) ≤ (N : ℝ) ^ δ := by
    have hκpi : κ ≤ ε' / (10 * Real.pi) := min_le_right _ _
    have hpi : Real.pi * |α.im| ≤ δ * Real.log (N : ℝ) := by
      have h1 : Real.pi * (κ * Real.log (N : ℝ)) ≤ Real.pi * (ε' / (10 * Real.pi) * Real.log (N : ℝ)) := by
        gcongr
      have h2 : Real.pi * (ε' / (10 * Real.pi) * Real.log (N : ℝ)) = δ * Real.log (N : ℝ) := by
        dsimp [δ]; field_simp [Real.pi_ne_zero]
      have h3 : Real.pi * |α.im| ≤ Real.pi * (κ * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hξ Real.pi_pos.le
      linarith
    rw [Real.rpow_def_of_pos hNR0, mul_comm (Real.log (N : ℝ)) δ]
    exact Real.exp_le_exp.mpr hpi
  have hxi_bd : xiWeight α.im ≤ L2 * (N : ℝ) ^ (2 * δ) := by
    unfold xiWeight
    calc
      (1 + |α.im|) ^ 2 * Real.exp (Real.pi * |α.im|)
          ≤ (L2 * (N : ℝ) ^ δ) * (N : ℝ) ^ δ :=
        mul_le_mul h1ξsq hexp_ξ (Real.exp_pos _).le (by positivity)
      _ = L2 * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) := by ring
      _ = L2 * (N : ℝ) ^ (2 * δ) := by rw [← Real.rpow_add hNR0]; congr 2; ring
  have hEnv_bd : envelopeW Bind η (N : ℝ) |α.im| ≤ CE * (N : ℝ) ^ (1 / 2 + η + δ) := by
    unfold envelopeW
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog4N : Real.log (4 * (N : ℝ)) + 2 + |α.im| ≤ (Real.log 4 + 3) * (1 + Real.log (N : ℝ)) := by
      rw [Real.log_mul (by norm_num) hNR0.ne']
      nlinarith
    have hL1 : 1 + Real.log (N : ℝ) ≤ L2 * (N : ℝ) ^ δ :=
      (show 1 + Real.log (N : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 by nlinarith).trans hL2N
    calc
      Bind * (N : ℝ) ^ (1 / 2 + η) * (Real.log (4 * (N : ℝ)) + 2 + |α.im|)
          ≤ Bind * (N : ℝ) ^ (1 / 2 + η) * ((Real.log 4 + 3) * (L2 * (N : ℝ) ^ δ)) := by
        gcongr
        exact hlog4N.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
      _ = CE * ((N : ℝ) ^ (1 / 2 + η) * (N : ℝ) ^ δ) := by dsimp [CE]; ring
      _ = CE * (N : ℝ) ^ (1 / 2 + η + δ) := by rw [← Real.rpow_add hNR0]
  have h1 := hind N hN α β hα0 hα1 hβ0 hβ1 him
  rw [exact_character_average_W N hN hα0 hβ0, average_sum_W N hN hα0 hβ0] at h1
  have h2 := hprim N hN he α β hα0 hα1 hβ0 hβ1 him
  have hraw : (N.totient : ℝ) * ‖weightedCoprimeConv N α β -
      (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ ≤
      Real.exp 20 * ((N.totient : ℝ) * omission N * (2 * envelopeW Bind η (N : ℝ) |α.im| + omission N) +
          2 * Kp * omission N * (N : ℝ)) +
        Cp * ((N : ℝ) ^ (3 / 2 + η) * (1 + |α.im|) + (N : ℝ) ^ (1 + 2 * η) * (1 + |α.im|) ^ 2) +
        Cl * (N : ℝ) ^ (1 + 2 * η) +
        Cq * (N.divisors.card : ℝ) * xiWeight α.im * (N : ℝ) ^ (2 - ω + 107 * η + δ) := by
    have heq : (N.totient : ℝ) * ‖weightedCoprimeConv N α β -
        (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ =
        ‖(N.totient : ℂ) * weightedCoprimeConv N α β -
          (N.totient : ℂ) * (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ := by
      rw [show (N.totient : ℂ) * weightedCoprimeConv N α β -
            (N.totient : ℂ) * (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β =
          (N.totient : ℂ) * (weightedCoprimeConv N α β -
            (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β) by ring,
        norm_mul, Complex.norm_natCast]
    rw [heq]
    calc
      _ = ‖((N.totient : ℂ) * weightedCoprimeConv N α β - ∑ q ∈ N.divisors, AW N q α β) +
            ((∑ q ∈ N.divisors, AW N q α β) -
              (N.totient : ℂ) * (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β)‖ := by
        congr 1; ring
      _ ≤ ‖(N.totient : ℂ) * weightedCoprimeConv N α β - ∑ q ∈ N.divisors, AW N q α β‖ +
          ‖(∑ q ∈ N.divisors, AW N q α β) -
            (N.totient : ℂ) * (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ :=
        norm_add_le _ _
      _ ≤ _ := by linarith [add_le_add h1 h2]
  have hnorm : ‖weightedCoprimeConv N α β -
      (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ ≤
      Real.exp 20 * (omission N * (2 * envelopeW Bind η (N : ℝ) |α.im| + omission N) +
          2 * Kp * omission N * ((N : ℝ) / N.totient)) +
        Cp * (((N : ℝ) / N.totient) * (N : ℝ) ^ (1 / 2 + η) * (1 + |α.im|) +
          ((N : ℝ) / N.totient) * (N : ℝ) ^ (2 * η) * (1 + |α.im|) ^ 2) +
        Cl * ((N : ℝ) / N.totient) * (N : ℝ) ^ (2 * η) +
        Cq * (N.divisors.card : ℝ) * ((N : ℝ) / N.totient) * xiWeight α.im *
          (N : ℝ) ^ (1 - ω + 107 * η + δ) := by
    apply (mul_le_mul_iff_right₀ hφ0).mp
    refine hraw.trans_eq ?_
    rw [show (3 / 2 + η : ℝ) = 1 + (1 / 2 + η) by ring,
      show (1 + 2 * η : ℝ) = 1 + 2 * η by ring,
      show (2 - ω + 107 * η + δ : ℝ) = 1 + (1 - ω + 107 * η + δ) by ring]
    rw [Real.rpow_add hNR0 1 (1 / 2 + η), Real.rpow_add hNR0 1 (2 * η),
      Real.rpow_add hNR0 1 (1 - ω + 107 * η + δ), Real.rpow_one]
    field_simp [hφ0.ne']
  have hexp (r : ℝ) (hr : r ≤ 1 - ω + ε') : (N : ℝ) ^ r ≤ (N : ℝ) ^ (1 - ω + ε') :=
    Real.rpow_le_rpow_of_exponent_le hNR1 hr
  have hadd (r s : ℝ) : (N : ℝ) ^ r * (N : ℝ) ^ s = (N : ℝ) ^ (r + s) :=
    (Real.rpow_add hNR0 r s).symm
  have hD' : omission N ≤ C0 * (N : ℝ) ^ (1 / 2 + η + δ) :=
    hD.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)) hC0pos.le)
  have hT1 : omission N * (2 * envelopeW Bind η (N : ℝ) |α.im| + omission N) ≤
      C0 * (2 * CE + C0) * (N : ℝ) ^ (1 - ω + ε') := by
    have hE0 := envelopeW_nonneg (η := η) hBind.le hNR (abs_nonneg α.im)
    calc
      _ ≤ (C0 * (N : ℝ) ^ δ) * ((2 * CE + C0) * (N : ℝ) ^ (1 / 2 + η + δ)) :=
        mul_le_mul hD (by linarith) (by positivity) (by positivity)
      _ = C0 * (2 * CE + C0) * ((N : ℝ) ^ δ * (N : ℝ) ^ (1 / 2 + η + δ)) := by ring
      _ = C0 * (2 * CE + C0) * (N : ℝ) ^ (1 / 2 + η + 2 * δ) := by rw [hadd]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp _ (by dsimp [δ]; linarith)) (by positivity)
  have hT2 : 2 * Kp * omission N * ((N : ℝ) / N.totient) ≤
      2 * Kp * C0 ^ 2 * (N : ℝ) ^ (1 - ω + ε') := by
    calc
      _ ≤ 2 * Kp * (C0 * (N : ℝ) ^ δ) * (C0 * (N : ℝ) ^ δ) := by gcongr
      _ = 2 * Kp * C0 ^ 2 * ((N : ℝ) ^ δ * (N : ℝ) ^ δ) := by ring
      _ = 2 * Kp * C0 ^ 2 * (N : ℝ) ^ (2 * δ) := by rw [hadd]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp _ (by dsimp [δ]; linarith)) (by positivity)
  have hT3a : ((N : ℝ) / N.totient) * (N : ℝ) ^ (1 / 2 + η) * (1 + |α.im|) ≤
      C0 * L2 * (N : ℝ) ^ (1 - ω + ε') := by
    calc
      _ ≤ (C0 * (N : ℝ) ^ δ) * (N : ℝ) ^ (1 / 2 + η) * (L2 * (N : ℝ) ^ δ) := by gcongr
      _ = C0 * L2 * ((N : ℝ) ^ δ * (N : ℝ) ^ (1 / 2 + η) * (N : ℝ) ^ δ) := by ring
      _ = C0 * L2 * (N : ℝ) ^ (1 / 2 + η + 2 * δ) := by rw [hadd, hadd]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp _ (by dsimp [δ]; linarith)) (by positivity)
  have hT3b : ((N : ℝ) / N.totient) * (N : ℝ) ^ (2 * η) * (1 + |α.im|) ^ 2 ≤
      C0 * L2 * (N : ℝ) ^ (1 - ω + ε') := by
    calc
      _ ≤ (C0 * (N : ℝ) ^ δ) * (N : ℝ) ^ (2 * η) * (L2 * (N : ℝ) ^ δ) := by gcongr
      _ = C0 * L2 * ((N : ℝ) ^ δ * (N : ℝ) ^ (2 * η) * (N : ℝ) ^ δ) := by ring
      _ = C0 * L2 * (N : ℝ) ^ (2 * η + 2 * δ) := by rw [hadd, hadd]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp _ (by dsimp [δ]; linarith)) (by positivity)
  have hT4 : Cl * ((N : ℝ) / N.totient) * (N : ℝ) ^ (2 * η) ≤
      Cl * C0 * (N : ℝ) ^ (1 - ω + ε') := by
    calc
      _ ≤ Cl * (C0 * (N : ℝ) ^ δ) * (N : ℝ) ^ (2 * η) := by gcongr
      _ = Cl * C0 * ((N : ℝ) ^ δ * (N : ℝ) ^ (2 * η)) := by ring
      _ = Cl * C0 * (N : ℝ) ^ (2 * η + δ) := by rw [hadd]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp _ (by dsimp [δ]; linarith)) (by positivity)
  have hT5 : Cq * (N.divisors.card : ℝ) * ((N : ℝ) / N.totient) * xiWeight α.im *
      (N : ℝ) ^ (1 - ω + 107 * η + δ) ≤ Cq * C0 ^ 2 * L2 * (N : ℝ) ^ (1 - ω + ε') := by
    have hxi0 := (xiWeight_pos α.im).le
    calc
      _ ≤ Cq * (C0 * (N : ℝ) ^ δ) * (C0 * (N : ℝ) ^ δ) * (L2 * (N : ℝ) ^ (2 * δ)) *
            (N : ℝ) ^ (1 - ω + 107 * η + δ) := by gcongr
      _ = Cq * C0 ^ 2 * L2 *
            (((N : ℝ) ^ δ * (N : ℝ) ^ δ) * (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (1 - ω + 107 * η + δ)) := by
          ring
      _ = Cq * C0 ^ 2 * L2 * (N : ℝ) ^ (1 - ω + 107 * η + 5 * δ) := by
          rw [hadd, hadd, hadd]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hexp _ (by dsimp [δ]; linarith)) (by positivity)
  have hcop : ‖weightedCoprimeConv N α β -
      (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ ≤
      (Real.exp 20 * (C0 * (2 * CE + C0) + 2 * Kp * C0 ^ 2) +
        2 * Cp * C0 * L2 + Cl * C0 + Cq * C0 ^ 2 * L2) * (N : ℝ) ^ (1 - ω + ε') := by
    have h12 := mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) (Real.exp_pos 20).le
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hT3a hT3b) hCp.le
    linarith
  have hnoncop : ‖weightedConv N α β - weightedCoprimeConv N α β‖ ≤ C0 * (N : ℝ) ^ (1 - ω + ε') :=
    (noncoprime_diff_W (by omega) hα0 hβ0).trans
      (hbad.trans (mul_le_mul_of_nonneg_left (hexp _ (by dsimp [δ]; linarith)) hC0pos.le))
  have hfin : ‖weightedConv N α β - (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ ≤
      Ctot * (N : ℝ) ^ (1 - ω + ε') := by
    calc
      _ = ‖(weightedConv N α β - weightedCoprimeConv N α β) +
            (weightedCoprimeConv N α β -
              (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β)‖ := by congr 1; ring
      _ ≤ ‖weightedConv N α β - weightedCoprimeConv N α β‖ +
          ‖weightedCoprimeConv N α β -
            (SS N : ℂ) * (N : ℂ) ^ (1 - α - β) * betaFactor α β‖ := norm_add_le _ _
      _ ≤ _ := by dsimp [Ctot]; linarith [add_le_add hnoncop hcop]
  exact hfin.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)) (by dsimp [Ctot]; positivity))

end
end GouComplexWeights
