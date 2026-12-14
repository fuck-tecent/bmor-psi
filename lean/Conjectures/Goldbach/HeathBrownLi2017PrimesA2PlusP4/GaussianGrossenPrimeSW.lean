import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianGrossenMuSW
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz

/-!
# Grossencharacter Siegel–Walfisz for Gaussian Primes (`gLambda` and `gPrimeBall`)

Extends `GaussianChen.gaussian_siegel_walfisz_primeBall` (frequency `k = 0`) to ALL
Hecke Grossencharacter frequencies `k : ℤ` (`|k| ≤ (log X)^B`) using the analytic
continuation and strip lower bound of `gGrossenLFunction χ k` from `GaussianGrossenLFunc`
and the Riesz-Mellin inversion engine from `GaussianGrossenMuSW`.

Main exported theorems:
- `gaussian_grossen_gLambda_ap_sw`: `gLambda (primary z) * gAngleChar k z` in congruence classes
- `gaussian_grossen_primeBall_ap_sw`: `(Real.log (gnorm p)) * gAngleChar k p` on `gPrimeBall X`
- `gaussian_grossen_primeInterval_ap_sw`: unweighted `gAngleChar k p` on prime annuli `M < gnorm p ≤ M'`
-/

open scoped BigOperators Classical FourierTransform
open Complex Real MeasureTheory Filter Topology GaussianChen

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

/-! ### Part 1: Logarithmic Derivative Identity for `gGrossenLFunction` -/

lemma LSeries_gGrossenPrimeCoeff_eq_neg_logDeriv {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenPrimeCoeff χ k) s =
      -deriv (gGrossenLFunction χ k) s / gGrossenLFunction χ k s := by
  have habsD : LSeries.abscissaOfAbsConv (gGrossenDirCoeff χ k) < (s.re : EReal) :=
    lt_of_le_of_lt
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hz =>
        LSeriesSummable_gGrossenDirCoeff hd χ k hz)
      (by exact_mod_cast hs)
  have hconv : LSeries (gGrossenPrimeCoeff χ k) s * LSeries (gGrossenDirCoeff χ k) s =
      LSeries (LSeries.logMul (gGrossenDirCoeff χ k)) s := by
    rw [← LSeries_convolution' (LSeriesSummable_gGrossenPrimeCoeff hd χ k hs)
      (LSeriesSummable_gGrossenDirCoeff hd χ k hs),
      gGrossenPrimeCoeff_conv_dirCoeff he k]
  have hderiv_L : deriv (LSeries (gGrossenDirCoeff χ k)) s =
      -LSeries (LSeries.logMul (gGrossenDirCoeff χ k)) s :=
    (LSeries_hasDerivAt habsD).deriv
  have hderiv_eq : deriv (gGrossenLFunction χ k) s = deriv (LSeries (gGrossenDirCoeff χ k)) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs] with z hz
    exact gGrossenLFunction_eq_LSeries hd k hz
  have hne : LSeries (gGrossenDirCoeff χ k) s ≠ 0 := LSeries_gGrossenDirCoeff_ne_zero hd he k hs
  rw [gGrossenLFunction_eq_LSeries hd k hs, hderiv_eq, hderiv_L, neg_neg, ← hconv,
    mul_div_cancel_right₀ _ hne]

/-! ### Part 2: `holoRiesz` Derivative Bounds for `-L'/L` at `k ≠ 0` -/

private lemma gGrossenPrime_logDerivRiesz_bound_nonzero (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → ∀ k : ℤ, k ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n
            (holoRiesz (fun s => -deriv (gGrossenLFunction χ k) s / gGrossenLFunction χ k s))
            ((σ : ℂ) + I * t)‖ ≤
          D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) *
            (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith
  obtain ⟨c, hc, hl⟩ := gGrossenLFunction_strip_lower (ε := ε / 2) (by linarith) (by linarith)
  obtain ⟨K0, hK0, hb⟩ := deriv_gGrossenLFunction_norm_small_power (ε := ε / 8) (by linarith) (by linarith)
  let K : ℝ := K0 * (3 : ℝ) ^ (ε / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 16)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 4) / 4 := by
    have : rad ≤ ε / 16 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hKrad : K * rad ≤ c / 2 := by
    calc K * rad ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 * K / c) / rad ^ n
  refine ⟨D, by dsimp [D]; positivity, fun d hd χ he k hk σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 2)
  have hX1 : 1 ≤ X := by
    dsimp [X]
    have h1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
    have h2 : (1 : ℝ) ≤ (k.natAbs : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
    have h3 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
    nlinarith [one_le_mul_of_one_le_of_one_le h1 h2]
  have hX0 : 0 < X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hP0 : 0 < P := by linarith
  have hlow : c / P ≤ ‖gGrossenLFunction χ k ((σ : ℂ) + I * t)‖ := by
    have h := hl d hd χ he k hk σ t hσ hσ2
    rwa [Real.rpow_neg hX0.le, ← div_eq_mul_inv] at h
  have hder : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gGrossenLFunction χ k) w‖ ≤ K * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have h := hb d hd χ he k (Or.inr hk) w (by linarith)
    have hsq : (((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖w‖ + 2) ^ 2 ≤ (3 * X) ^ 2 := by
      have h1 : ‖w‖ + 2 ≤ 3 * (|t| + 2) := hnorm
      have h2 : ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), Nat.cast_nonneg (α := ℝ) k.natAbs]
      have hprod : (((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) * (‖w‖ + 2) ≤ 3 * X := by
        dsimp [X]
        calc (((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) * (‖w‖ + 2)
            ≤ (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) * (3 * (|t| + 2)) :=
              mul_le_mul h2 h1 (by positivity) (by positivity)
          _ = 3 * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)) := by ring
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hprod 2
    calc ‖deriv (gGrossenLFunction χ k) w‖
        ≤ K0 * ((3 * X) ^ 2) ^ (2 * (ε / 8)) :=
          h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le)
      _ = K0 * (3 * X) ^ (ε / 2) := by
          rw [← Real.rpow_natCast (3 * X) 2, ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring
      _ = K * P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K, P]; ring
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (gGrossenLFunction χ k) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    exact gGrossenLFunction_analyticAt hd he (Or.inr hk) (by linarith)
  have hball_lo : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      c / (2 * P) ≤ ‖gGrossenLFunction χ k w‖ := by
    intro w hw
    have hd_lip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (han z hz).differentiableAt)
      hder (convex_closedBall _ _) hw (Metric.mem_closedBall_self (by positivity))
    have hdist : ‖((σ : ℂ) + I * t) - w‖ ≤ rad / P ^ 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hsub_bd : ‖gGrossenLFunction χ k ((σ : ℂ) + I * t) - gGrossenLFunction χ k w‖ ≤ c / (2 * P) := by
      calc _ ≤ (K * P) * (rad / P ^ 2) := hd_lip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (K * rad) / P := by field_simp [hP0.ne']
        _ ≤ (c / 2) / P := div_le_div_of_nonneg_right hKrad hP0.le
        _ = c / (2 * P) := by ring
    have htri := norm_add_le
      (gGrossenLFunction χ k ((σ : ℂ) + I * t) - gGrossenLFunction χ k w) (gGrossenLFunction χ k w)
    rw [sub_add_cancel] at htri
    have heq : c / P = 2 * (c / (2 * P)) := by ring
    linarith
  have hr_pos : 0 < rad / P ^ 2 := by positivity
  have hr1 : rad / P ^ 2 ≤ 1 / 4 := (div_le_self hrad.le (one_le_pow₀ hP1)).trans hrad1
  have hld_an : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (fun s => -deriv (gGrossenLFunction χ k) s / gGrossenLFunction χ k s) w := fun w hw =>
    (han w hw).deriv.neg.div (han w hw) (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hball_lo w hw)))
  have hld_bd : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖-deriv (gGrossenLFunction χ k) w / gGrossenLFunction χ k w‖ ≤ (2 * K / c) * P ^ 2 := fun w hw => by
    rw [norm_div, norm_neg]
    have hnum : ‖deriv (gGrossenLFunction χ k) w‖ ≤ K * P := hder w hw
    have hden : c / (2 * P) ≤ ‖gGrossenLFunction χ k w‖ := hball_lo w hw
    calc ‖deriv (gGrossenLFunction χ k) w‖ / ‖gGrossenLFunction χ k w‖
        ≤ (K * P) / (c / (2 * P)) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 * K / c) * P ^ 2 := by field_simp [hc.ne', hP0.ne']
  have hh := holoRiesz_iteratedDeriv_bound n hr_pos hr1 (by positivity) (by simpa using hσ) hld_an hld_bd
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  have hPpow : P ^ (2 * n + 2) ≤ X ^ (1 / 2 : ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    dsimp [ε]; push_cast; field_simp; linarith
  have hr_pow : (rad / P ^ 2) ^ n = rad ^ n / P ^ (2 * n) := by rw [div_pow, ← pow_mul]
  have hstep : (n.factorial : ℝ) * (16 * ((2 * K / c) * P ^ 2) / (|t| + 2) ^ 2) / (rad / P ^ 2) ^ n =
      D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 := by
    rw [hr_pow, pow_add]; dsimp [D]; field_simp [hrad.ne', hc.ne', hP0.ne']; ring
  rw [hstep] at hh
  refine hh.trans ?_
  calc D * P ^ (2 * n + 2) / (|t| + 2) ^ 2
      ≤ D * X ^ (1 / 2 : ℝ) / (|t| + 2) ^ 2 := by gcongr
    _ = D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
        dsimp [X]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
        have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
        field_simp; rw [← ht]; ring

/-! ### Part 3: Weighted-Prefix & Unsmoothed Prime SW at `k ≠ 0` -/

private lemma gGrossenPrimeWeighted_error_bound_nonzero (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → ∀ k : ℤ, k ≠ 0 → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) x‖ ≤
          D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  let n : ℕ := ⌈a⌉₊
  let D1 : ℕ → ℝ := fun m => Classical.choose (gGrossenPrime_logDerivRiesz_bound_nonzero m)
  have hD1 : ∀ m, 0 < D1 m := fun m => (Classical.choose_spec (gGrossenPrime_logDerivRiesz_bound_nonzero m)).1
  have hb1 := fun m => (Classical.choose_spec (gGrossenPrime_logDerivRiesz_bound_nonzero m)).2
  let J : ℝ := |∫ t, OAI.LargePrimeGaps.decayMajorant t| + 1
  let D : ℝ := (2 * Real.pi) ^ n * D1 n * J * Real.exp 1
  have hDpos : 0 < D := by dsimp [D, J]; have := hD1 n; positivity
  refine ⟨D, hDpos, fun d hd χ he k hk x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  let σ : ℝ := 1 + 1 / Real.log x
  have hσ : 1 < σ := by dsimp [σ]; linarith [one_div_pos.2 hlog]
  have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith [(div_le_one hlog).2 hL]
  let g : ℂ → ℂ := fun s => -deriv (gGrossenLFunction χ k) s / gGrossenLFunction χ k s
  have hgan : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s := fun s hs =>
    (gGrossenLFunction_analyticAt hd he (Or.inr hk) (by linarith)).deriv.neg.div
      (gGrossenLFunction_analyticAt hd he (Or.inr hk) (by linarith))
      (gGrossenLFunction_ne_zero_of_one_le_re hd he hk hs)
  have hriesz_eq : OAI.LargePrimeGaps.rieszSum (gGrossenPrimeCoeff χ k) x =
      mellinInv σ (holoRiesz g) (1 / x) := by
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (gGrossenPrimeCoeff χ k)
      (LSeriesSummable_gGrossenPrimeCoeff hd χ k (by simpa using hσ))]
    unfold mellinInv holoRiesz
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [g]
    have hre : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
    rw [LSeries_gGrossenPrimeCoeff_eq_neg_logDeriv hd he k hre]
  have hm := holoRiesz_mellinInv_bound (g := g)
    (Q := (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ))
    (by positivity) hgan D1 hD1 (fun m σ' t' h1 h2 => hb1 m d hd χ he k hk σ' t' h1 h2) n hσ.le hσ2 hx
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0, hriesz_eq,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc x * ‖mellinInv σ (holoRiesz g) (1 / x)‖
      ≤ x * (((2 * Real.pi) ^ n * D1 n * J) *
          (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n) :=
        mul_le_mul_of_nonneg_left hm hx0.le
    _ = D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
        dsimp [D, σ]
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
    _ ≤ D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
        have hn : a ≤ (n : ℝ) := Nat.le_ceil a
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)

private lemma sum_gPrimaryBall_gLambda_eq_sum_grossenPrime {d : GaussianInt}
    (χ : GaussianChar d) (k : ℤ) (X : ℕ) :
    ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z =
      ∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeff χ k n := by
  rw [sum_gPrimaryBall_eq_sum_norm X (fun z => (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z)]
  have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]; rfl

theorem gaussian_grossen_gLambda_sw_nonzero (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ (χ : GaussianChar d), IsEvenChar χ →
          ∀ (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
            ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨D, hD, hb⟩ := gGrossenPrimeWeighted_error_bound_nonzero (B + 2 * A + 2)
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * A + 4) (by norm_num : (0 : ℝ) < 1 / 2)
  have hev2 := (Filter.eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨X1, hX1⟩ := hev1
  obtain ⟨X2, hX2⟩ := hev2
  let N0 : ℕ := max 3 (max ⌈X1⌉₊ ⌈X2⌉₊)
  let Csmall : ℝ := 20 * (Real.log (N0 : ℝ)) ^ (A + 1)
  let Cbig : ℝ := 15 * D + 168
  have hN0_gt1 : (1 : ℝ) < (N0 : ℝ) := by
    have : 3 ≤ N0 := le_max_left _ _; exact_mod_cast (by omega : 1 < N0)
  have hlogN0 : 0 < Real.log (N0 : ℝ) := Real.log_pos hN0_gt1
  refine ⟨max Csmall Cbig, by dsimp [Csmall, Cbig]; positivity, fun X hX d hd hd_le χ he k hk hk_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z‖ ≤
        Real.log (X : ℝ) * ((gPrimaryBall X).card : ℝ) := by
      calc _ ≤ ∑ z ∈ gPrimaryBall X, ‖(gLambda z : ℂ) * gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
            have hgl : gLambda z ≤ Real.log (X : ℝ) := by
              have hle := gLambda_le_log_gnorm (isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1)
              have hgn : (gnorm z : ℝ) ≤ (X : ℝ) := by exact_mod_cast (mem_gPrimaryBall.1 hz).2
              have hgn_pos : (0 : ℝ) < gnorm z := by
                exact_mod_cast (gnorm_pos_iff z).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1)
              exact hle.trans (Real.log_le_log hgn_pos hgn)
            have h1 := norm_gCharEval_le_one hd χ z
            have h2 := norm_gAngleChar_le_one k z
            have h12 : ‖gCharEval χ z‖ * ‖gAngleChar k z‖ ≤ 1 := by
              nlinarith [norm_nonneg (gCharEval χ z), norm_nonneg (gAngleChar k z)]
            calc gLambda z * ‖gCharEval χ z‖ * ‖gAngleChar k z‖
                = gLambda z * (‖gCharEval χ z‖ * ‖gAngleChar k z‖) := by ring
              _ ≤ gLambda z * 1 := mul_le_mul_of_nonneg_left h12 (gLambda_nonneg z)
              _ = gLambda z := mul_one _
              _ ≤ Real.log (X : ℝ) := hgl
        _ = ((gPrimaryBall X).card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = Real.log (X : ℝ) * ((gPrimaryBall X).card : ℝ) := mul_comm _ _
    have hcard : ((gPrimaryBall X).card : ℝ) ≤ 20 * (X : ℝ) := by
      have hpos_eq : 4 * (gPrimaryBall X).card = (gBallPos X).card := (card_gBallPos X).symm
      have hsub : gBallPos X ⊆ (gBall X).filter (fun z => 0 < gnorm z) := fun z hz =>
        Finset.mem_filter.2 ⟨mem_gBall.2 (mem_gBallPos.1 hz).2, (gnorm_pos_iff z).2 (mem_gBallPos.1 hz).1⟩
      have hann := card_gBall_annulus_le 0 X (Nat.zero_le X)
      have hle1 : ((gBallPos X).card : ℝ) ≤ (((gBall X).filter (fun z => 0 < gnorm z)).card : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hsub)
      have h4 : (4 : ℝ) * ((gPrimaryBall X).card : ℝ) = ((gBallPos X).card : ℝ) := by exact_mod_cast hpos_eq
      have hrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        rw [Real.sqrt_le_left hXpos.le]; nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (by omega : 1 ≤ X)]
      simp only [Nat.cast_zero, sub_zero] at hann
      nlinarith [Real.pi_lt_four, show (2 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX]
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ (A + 1) ≤ (Real.log (N0 : ℝ)) ^ (A + 1) :=
      Real.rpow_le_rpow hlogX_pos.le hlog_le (by linarith)
    calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z‖
        ≤ Real.log (X : ℝ) * (20 * (X : ℝ)) :=
          htriv.trans (mul_le_mul_of_nonneg_left hcard hlogX_pos.le)
      _ = 20 * (Real.log (X : ℝ)) ^ (A + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [Real.rpow_add hlogX_pos, Real.rpow_one]
          have hne : (Real.log (X : ℝ)) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos A).ne'
          field_simp [hne]
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by dsimp [Csmall]; gcongr
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by gcongr; exact le_max_left _ _
  · push Not at hsmall
    have hX_ge_X1 : X1 ≤ (X : ℝ) :=
      (Nat.le_ceil X1).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right 3 _)).trans hsmall.le)
    have hX_ge_X2 : X2 ≤ (X : ℝ) :=
      (Nat.le_ceil X2).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 3 _)).trans hsmall.le)
    have hpow_rt : (Real.log (X : ℝ)) ^ (2 * A + 4) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hX1 (X : ℝ) hX_ge_X1
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (hX2 (X : ℝ) hX_ge_X2)
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let K : ℝ := A + 2
    let a : ℝ := B + 2 * A + 2
    let Q : ℝ := (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ K
    have hx1 : (1 : ℝ) < x := by dsimp [x]; exact_mod_cast (by omega : 1 < X)
    have hx2 : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hX
    have hL0 : 0 < L := hlogX_pos
    have hpK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ K := Real.one_le_rpow hL1 (by dsimp [K]; linarith)
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith)
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hLy_le : Real.log (x + h) ≤ 2 * L := by
      have h2x : x + h ≤ x ^ 2 := by nlinarith [hx2, hhx]
      have hlog2 : Real.log (x + h) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) h2x
      rw [Real.log_pow] at hlog2; push_cast at hlog2; exact hlog2
    have hQ_le : Q ≤ 3 * L ^ B := by
      dsimp [Q]
      have h1 : (gnorm d : ℝ) + 2 ≤ 3 * L ^ B := by linarith [Real.one_le_rpow hL1 hB.le]
      have h2 : (k.natAbs : ℝ) + 2 ≤ 3 * L ^ B := by linarith [Real.one_le_rpow hL1 hB.le]
      have hprod : ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) ≤ (3 * L ^ B) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      calc _ ≤ ((3 * L ^ B) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hprod (by norm_num)
        _ = 3 * L ^ B := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    let scale : ℝ := 2 * Real.log (x + h)
    have hscale_pos : 0 < scale := by dsimp [scale]; linarith
    let b : ℕ → ℂ := fun n =>
      if n ≤ ⌊x + h⌋₊ then ((scale⁻¹ : ℝ) : ℂ) * gGrossenPrimeCoeff χ k n else 0
    have hb_le : ∀ n, ‖b n‖ ≤ (gRepCount n : ℝ) := by
      intro n
      dsimp only [b]
      by_cases hn : n ≤ ⌊x + h⌋₊
      · rw [ite_eq_left hn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hscale_pos)]
        by_cases hrep : gRepCount n = 0
        · have hempty : gPrimaryNormSet n = ∅ := Finset.card_eq_zero.1 hrep
          have h0 : gGrossenPrimeCoeff χ k n = 0 := by unfold gGrossenPrimeCoeff; rw [hempty, Finset.sum_empty]
          rw [h0, norm_zero, mul_zero]; exact Nat.cast_nonneg _
        · have hrep1 : (1 : ℝ) ≤ (gRepCount n : ℝ) := by exact_mod_cast (by omega : 1 ≤ gRepCount n)
          by_cases hn0 : n = 0
          · subst hn0; simp [gGrossenPrimeCoeff_zero]
          · have h1 := norm_gGrossenPrimeCoeff_le hd χ k n
            have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).1 hn
            have hlog_n : Real.log (n : ℝ) ≤ Real.log (x + h) :=
              Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hn_le
            calc scale⁻¹ * ‖gGrossenPrimeCoeff χ k n‖
                ≤ scale⁻¹ * (2 * Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hscale_pos.le)
              _ ≤ scale⁻¹ * scale := by dsimp [scale]; gcongr
              _ = 1 := inv_mul_cancel₀ hscale_pos.ne'
              _ ≤ (gRepCount n : ℝ) := hrep1
      · rw [ite_eq_right hn, norm_zero]; exact Nat.cast_nonneg _
    have hu_b := gRepCount_prefix_unsmoothing hb_le hx1.le hh0
    have hwp_b_x : OAI.LargePrimeGaps.weightedPrefix b x =
        ((scale⁻¹ : ℝ) : ℂ) * OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) x := by
      unfold OAI.LargePrimeGaps.weightedPrefix
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : n ≤ ⌊x + h⌋₊ := (Finset.mem_Ioc.1 hn).2.trans (Nat.floor_mono (by linarith))
      dsimp only [b]; rw [ite_eq_left hle]; ring
    have hwp_b_xh : OAI.LargePrimeGaps.weightedPrefix b (x + h) =
        ((scale⁻¹ : ℝ) : ℂ) * OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) (x + h) := by
      unfold OAI.LargePrimeGaps.weightedPrefix
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : n ≤ ⌊x + h⌋₊ := (Finset.mem_Ioc.1 hn).2
      dsimp only [b]; rw [ite_eq_left hle]; ring
    have hsum_b : ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, b n =
        ((scale⁻¹ : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeff χ k n := by
      rw [show ⌊x⌋₊ = X from Nat.floor_natCast (R := ℝ) X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hle : n ≤ ⌊x + h⌋₊ := (Finset.mem_Ioc.1 hn).2.trans
        (by rw [← Nat.floor_natCast (R := ℝ) X]; exact Nat.floor_mono (by linarith))
      dsimp only [b]; rw [ite_eq_left hle]
    rw [hsum_b, hwp_b_x, hwp_b_xh, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hscale_pos)] at hu_b
    have hu : ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeff χ k n‖ ≤
        (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) (x + h)‖ +
          ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) x‖) / h +
        scale * (h + 10 * Real.sqrt (x + h) + 20) := by
      have hm := mul_le_mul_of_nonneg_left hu_b hscale_pos.le
      have hL_eq : scale * (scale⁻¹ * ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeff χ k n‖) =
          ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeff χ k n‖ := mul_inv_cancel_left₀ hscale_pos.ne' _
      have hR_eq : scale * ((scale⁻¹ * ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) (x + h)‖ +
            scale⁻¹ * ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) x‖) / h +
            (h + 10 * Real.sqrt (x + h) + 20)) =
          (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) x‖) / h +
          scale * (h + 10 * Real.sqrt (x + h) + 20) := by
        field_simp [hscale_pos.ne', hh0.ne']
      linarith
    rw [sum_gPrimaryBall_gLambda_eq_sum_grossenPrime]
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb d hd χ he k hk x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      have h1 := hb d hd χ he k hk (x + h) (by linarith) hLy1
      have hpow_m : (Real.log (x + h)) ^ (-a) ≤ L ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos hL0 hLy (by dsimp [a]; linarith)
      have hsq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith [hXpos, hhx]
      calc _ ≤ D * Q * (4 * x ^ 2) * L ^ (-a) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hpow_m (by positivity) (by positivity))
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) (x + h)‖ +
          ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeff χ k) x‖) / h ≤
        15 * D * x * L ^ (-A) := by
      calc _ ≤ (5 * D * Q * x ^ 2 * L ^ (-a)) / h := by
            refine div_le_div_of_nonneg_right ?_ hh0.le; linarith [hEx, hEy]
        _ ≤ (5 * D * (3 * L ^ B) * x ^ 2 * L ^ (-a)) / h := by gcongr
        _ = 15 * D * x * (L ^ B * L ^ (-a) * L ^ K) := by
            dsimp [h]; field_simp [hXpos.ne', hpK.ne']; ring
        _ = 15 * D * x * L ^ (-A) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 2; dsimp [a, K]; ring
    have htail : scale * (h + 10 * Real.sqrt (x + h) + 20) ≤ 168 * x * L ^ (-A) := by
      have hLA1_rt : L ^ (A + 1) ≤ x ^ (1 / 2 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A + 1 ≤ 2 * A + 4)).trans hpow_rt
      have hrt_le : Real.sqrt (x + h) ≤ 2 * x * L ^ (-(A + 1)) := by
        have h1 : Real.sqrt (x + h) ≤ 2 * Real.sqrt x := by
          have : x + h ≤ 4 * x := by linarith
          calc Real.sqrt (x + h) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt this
            _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have h2 : Real.sqrt x ≤ x * L ^ (-(A + 1)) := by
          rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 (A + 1))]
          calc Real.sqrt x * L ^ (A + 1) ≤ Real.sqrt x * x ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hLA1_rt (Real.sqrt_nonneg _)
            _ = x := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]
        linarith
      have h1_le : (1 : ℝ) ≤ x * L ^ (-(A + 1)) := by
        have hx_ge1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hXpos.le]; linarith
        linarith [show Real.sqrt x ≤ x * L ^ (-(A + 1)) from by
          rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 (A + 1))]
          calc Real.sqrt x * L ^ (A + 1) ≤ Real.sqrt x * x ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hLA1_rt (Real.sqrt_nonneg _)
            _ = x := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]]
      have hh_le : h ≤ x * L ^ (-(A + 1)) := by
        dsimp [h, K]; rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hXpos.le
      have hinner : h + 10 * Real.sqrt (x + h) + 20 ≤ 42 * x * L ^ (-(A + 1)) := by linarith
      have hscale_le : scale ≤ 4 * L := by dsimp [scale]; linarith
      calc scale * (h + 10 * Real.sqrt (x + h) + 20)
          ≤ (4 * L) * (42 * x * L ^ (-(A + 1))) :=
            mul_le_mul hscale_le hinner (by positivity) (by positivity)
        _ = 168 * x * (L ^ (1 : ℝ) * L ^ (-(A + 1))) := by rw [Real.rpow_one]; ring
        _ = 168 * x * L ^ (-A) := by
            rw [← Real.rpow_add hL0, show (1 : ℝ) + -(A + 1) = -A by ring]
    calc ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeff χ k n‖
        ≤ 15 * D * x * L ^ (-A) + 168 * x * L ^ (-A) := hu.trans (add_le_add herr htail)
      _ = Cbig * x / L ^ A := by dsimp [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ A := by gcongr; exact le_max_right _ _

/-! ### Part 4: Grossencharacter Prime Siegel–Walfisz in Congruence Classes -/

/-- **Grossencharacter Siegel–Walfisz for `gLambda` in congruence classes (`gBallPos X`)**:
for ALL `k : ℤ` (`|k| ≤ (log X)^B`) and ALL `d ≠ 0` (`gnorm d ≤ (log X)^B`), `IsCoprime a d`:
`‖∑_{z ∈ gBallPos X, z ≡ a (mod d)} gLambda (primary z) * gAngleChar k z - 1_{k=0} * 4 X / gPhi d‖ ≤ C * X / (log X)^A`. -/
theorem gaussian_grossen_gLambda_ap_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ k : ℤ, (k.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
            ‖(∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
                (gLambda (primary z) : ℂ) * gAngleChar k z) -
              (if k = 0 then ((4 * (X : ℝ) / (gPhi d : ℝ) : ℝ) : ℂ) else 0)‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C0, hC0, hsw0⟩ := gaussian_siegel_walfisz_gLambda_ap A B hA hB
  obtain ⟨C1, hC1, hsw1⟩ := gaussian_grossen_gLambda_sw_nonzero A B hA hB
  refine ⟨max C0 (4 * C1), by positivity, fun X hX d hd hd_le a hacop k hk_le => ?_⟩
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    have hcongr : ∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
          (gLambda (primary z) : ℂ) * gAngleChar 0 z =
        ((∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a), gLambda (primary z) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [gAngleChar_zero_freq (mem_gBallPos.1 (Finset.mem_filter.1 hz).1).1, mul_one]
    rw [hcongr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hsw0 X hX d hd hd_le a hacop).trans (by gcongr; exact le_max_left _ _)
  · rw [ite_eq_right hk, sub_zero]
    let _ : Fintype (GMod d) := fintypeGMod hd
    let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
    have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
    have hphi_ne : (gPhi d : ℂ) ≠ 0 := by exact_mod_cast (gPhi_pos hd).ne'
    have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 hacop
    have horth : ∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
          (gLambda (primary z) : ℂ) * gAngleChar k z =
        (gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
          ∑ z ∈ gBallPos X, ((gLambda (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z := by
      rw [Finset.mul_sum]
      have hswap : ∑ χ : GaussianChar d, (gPhi d : ℂ)⁻¹ * ((χ (gModMk d a))⁻¹ *
            ∑ z ∈ gBallPos X, ((gLambda (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z) =
          ∑ z ∈ gBallPos X, ((gLambda (primary z) : ℂ) * gAngleChar k z) *
            ((gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ * χ (gModMk d z)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun χ _ => by unfold gCharEval; ring
      have hinv_eq : ∀ χ : GaussianChar d, (χ (gModMk d a))⁻¹ = χ⁻¹ (gModMk d a) := by
        intro χ
        have hmul : χ (gModMk d a) * χ⁻¹ (gModMk d a) = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hau]
        have hne : χ (gModMk d a) ≠ 0 := MulChar.apply_ne_zero_iff.2 hau
        exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
      rw [hswap, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp_rw [hinv_eq]
      rw [sum_gaussianChar_inv_mul hd hau (gModMk d z)]
      by_cases hmz : gModMk d z = gModMk d a
      · rw [ite_eq_left hmz, ite_eq_left hmz.symm, inv_mul_cancel₀ hphi_ne, mul_one]
      · rw [ite_eq_right hmz, ite_eq_right (Ne.symm hmz), mul_zero, mul_zero]
    have hball_char : ∀ χ : GaussianChar d,
        ∑ z ∈ gBallPos X, ((gLambda (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z =
          if IsEvenChar χ then
            4 * ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z
          else 0 := by
      intro χ
      by_cases he : IsEvenChar χ
      · rw [ite_eq_left he, sum_gBallPos_eq_sum_units_primary]
        have hcongr : ∀ u ∈ gUnits,
            ∑ z ∈ gPrimaryBall X, ((gLambda (primary (u * z)) : ℂ) * gAngleChar k (u * z)) * gCharEval χ (u * z) =
              ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z := by
          intro u hu
          have hu' := (mem_gUnits_iff u).1 hu
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [primary_mul_unit hu', primary_eq_self (mem_gPrimaryBall.1 hz).1,
            gAngleChar_mul, gAngleChar_unit k hu', one_mul,
            gCharEval_mul, isEvenChar_unit he hu', one_mul]; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
      · rw [ite_eq_right he]
        have hgi_u : IsUnit gi := (mem_gUnits_iff gi).1 (by simp [gUnits])
        exact sum_gBallPos_eq_zero_of_not_even he X (fun z => (gLambda (primary z) : ℂ) * gAngleChar k z)
          (fun z => by rw [primary_mul_unit hgi_u, gAngleChar_mul, gAngleChar_unit k hgi_u, one_mul])
    rw [horth, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_bd : ‖∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
          ∑ z ∈ gBallPos X, ((gLambda (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z‖ ≤
        (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
      calc _ ≤ ∑ χ : GaussianChar d, ‖(χ (gModMk d a))⁻¹ *
                ∑ z ∈ gBallPos X, ((gLambda (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z‖ := norm_sum_le _ _
        _ ≤ ∑ _χ : GaussianChar d, (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [hball_char χ, norm_mul, norm_inv, norm_gChar_apply hd χ (gModMk d a), ite_eq_left hau,
              inv_one, one_mul]
            by_cases he : IsEvenChar χ
            · rw [ite_eq_left he, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
              have h1 := mul_le_mul_of_nonneg_left (hsw1 X hX d hd hd_le χ he k hk hk_le) (by norm_num : (0 : ℝ) ≤ 4)
              have heq : 4 * (C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) =
                  4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
              linarith
            · rw [ite_eq_right he, norm_zero]
              have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
              positivity
        _ = (gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
            rw [Finset.sum_const, Finset.card_univ, card_gaussianChar hd, nsmul_eq_mul]
    calc (gPhi d : ℝ)⁻¹ * _ ≤ (gPhi d : ℝ)⁻¹ * ((gPhi d : ℝ) * (4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = 4 * C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := inv_mul_cancel_left₀ hphi_pos.ne' _
      _ ≤ max C0 (4 * C1) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by gcongr; exact le_max_right _ _

/-- **Grossencharacter Siegel–Walfisz for Gaussian primes (`gPrimeBall X`, `log`-weighted)**
in congruence classes mod `d` for ALL frequencies `k : ℤ`. -/
theorem gaussian_grossen_primeBall_ap_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ k : ℤ, (k.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
            ‖(∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a),
                (Real.log (gnorm p : ℝ) : ℂ) * gAngleChar k p) -
              (if k = 0 then ((4 * (X : ℝ) / (gPhi d : ℝ) : ℝ) : ℂ) else 0)‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C1, hC1, hap⟩ := gaussian_grossen_gLambda_ap_sw A B hA hB
  have hev := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let C2 : ℝ := max 160 (160 * (Real.log (N0 : ℝ)) ^ (A + 2))
  refine ⟨C1 + C2, by dsimp [C2]; positivity, fun X hX d hd hd_le a hacop k hk_le => ?_⟩
  have hsub : (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a) ⊆
      (gBallPos X).filter (fun z => gModMk d z = gModMk d a) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpP, hmod⟩
    rcases mem_gPrimeBall.1 hpP with ⟨hpr, hgn⟩
    exact Finset.mem_filter.2 ⟨mem_gBallPos.2 ⟨hpr.ne_zero, hgn⟩, hmod⟩
  have hprime_eq : ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a),
        (Real.log (gnorm p : ℝ) : ℂ) * gAngleChar k p =
      ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a),
        (gLambda (primary p) : ℂ) * gAngleChar k p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).1
    rw [gLambda_prime (isPrimaryPrime_primary hpr), gnorm_primary]
  have hdiff_le : ‖(∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
        (gLambda (primary z) : ℂ) * gAngleChar k z) -
      ∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a),
        (Real.log (gnorm p : ℝ) : ℂ) * gAngleChar k p‖ ≤
      160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    rw [hprime_eq, ← Finset.sum_sdiff_eq_sub hsub]
    calc _ ≤ ∑ z ∈ ((gBallPos X).filter (fun z => gModMk d z = gModMk d a)) \
              ((gPrimeBall X).filter (fun p => gModMk d p = gModMk d a)),
            ‖(gLambda (primary z) : ℂ) * gAngleChar k z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ ((gBallPos X).filter (fun z => gModMk d z = gModMk d a)) \
              ((gPrimeBall X).filter (fun p => gModMk d p = gModMk d a)),
            gLambda (primary z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg _)]
          nlinarith [gLambda_nonneg (primary z), norm_gAngleChar_le_one k z]
      _ ≤ ∑ z ∈ gBallPos X \ gPrimeBall X, gLambda (primary z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => gLambda_nonneg _)
          intro z hz
          rcases Finset.mem_sdiff.1 hz with ⟨hz1, hz2⟩
          rcases Finset.mem_filter.1 hz1 with ⟨hzB, hmod⟩
          exact Finset.mem_sdiff.2 ⟨hzB, fun hP => hz2 (Finset.mem_filter.2 ⟨hP, hmod⟩)⟩
      _ = 4 * (gPsi X - gTheta X) := by
          have hPsub : gPrimeBall X ⊆ gBallPos X := fun p hp =>
            mem_gBallPos.2 ⟨(mem_gPrimeBall.1 hp).1.ne_zero, (mem_gPrimeBall.1 hp).2⟩
          rw [Finset.sum_sdiff_eq_sub hPsub, sum_gBallPos_eq_sum_units_primary]
          have hL : ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall X, gLambda (primary (u * z)) = 4 * gPsi X := by
            have hc : ∀ u ∈ gUnits, ∑ z ∈ gPrimaryBall X, gLambda (primary (u * z)) = gPsi X := fun u hu => by
              unfold gPsi
              refine Finset.sum_congr rfl fun z hz => by
                rw [primary_mul_unit ((mem_gUnits_iff u).1 hu), primary_eq_self (mem_gPrimaryBall.1 hz).1]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
          have hR : ∑ p ∈ gPrimeBall X, gLambda (primary p) = 4 * gTheta X := by
            have h1 : ∑ p ∈ gPrimeBall X, gLambda (primary p) =
                ∑ z ∈ gBallPos X, if Prime z then gLambda (primary z) else 0 := by
              rw [← Finset.sum_filter]; congr 1; ext z
              simp only [Finset.mem_filter, mem_gPrimeBall, mem_gBallPos]
              exact ⟨fun ⟨hp, hn⟩ => ⟨⟨hp.ne_zero, hn⟩, hp⟩, fun ⟨⟨_, hn⟩, hp⟩ => ⟨hp, hn⟩⟩
            rw [h1, sum_gBallPos_eq_sum_units_primary]
            have hc : ∀ u ∈ gUnits,
                ∑ z ∈ gPrimaryBall X, (if Prime (u * z) then gLambda (primary (u * z)) else 0) = gTheta X := by
              intro u hu
              have hu' := (mem_gUnits_iff u).1 hu
              unfold gTheta
              rw [← Finset.sum_filter]
              have hfilt : (gPrimaryBall X).filter (fun z => Prime (u * z)) = gPrimaryPrimes X := by
                ext z; simp only [Finset.mem_filter, mem_gPrimaryBall, mem_gPrimaryPrimes, IsPrimaryPrime]
                have hass : Associated (u * z) z := associated_unit_mul_left z u hu'
                exact ⟨fun ⟨⟨hp, hn⟩, hpr⟩ => ⟨⟨hp, hass.prime_iff.1 hpr⟩, hn⟩,
                  fun ⟨⟨hp, hpr⟩, hn⟩ => ⟨⟨hp, hn⟩, hass.prime_iff.2 hpr⟩⟩
              rw [hfilt]
              refine Finset.sum_congr rfl fun p hp => by
                rw [primary_mul_unit hu', primary_eq_self (mem_gPrimaryPrimes.1 hp).1.1,
                  gLambda_prime (mem_gPrimaryPrimes.1 hp).1]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
          rw [hL, hR]; ring
      _ ≤ 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have h1 := gPsi_sub_gTheta_le X hX
          linarith
  have hpp_le : 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
      C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hpow_pos : 0 < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hlog_pos A
    rw [le_div_iff₀ hpow_pos]
    have hmul_log : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 2) := by
      rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlog_pos]; congr 1; push_cast; ring
    by_cases hbig : N0 ≤ X
    · have hX_ge : X0 ≤ (X : ℝ) := (Nat.le_ceil X0).trans (by exact_mod_cast (le_max_right 3 _).trans hbig)
      have hlog_le : (Real.log (X : ℝ)) ^ (A + 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hX0 (X : ℝ) hX_ge
      calc 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
          = 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2) := by rw [mul_assoc, hmul_log]
        _ ≤ 160 * Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 160 * (X : ℝ) := by rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt hXpos.le]
        _ ≤ C2 * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le
    · push Not at hbig
      have hrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        rw [Real.sqrt_le_left hXpos.le]
        have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
        nlinarith
      have hlog_le : (Real.log (X : ℝ)) ^ (A + 2) ≤ (Real.log (N0 : ℝ)) ^ (A + 2) :=
        Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hXpos (by exact_mod_cast hbig.le)) (by linarith)
      calc 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A
          = 160 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 2) := by rw [mul_assoc, hmul_log]
        _ ≤ 160 * (X : ℝ) * (Real.log (N0 : ℝ)) ^ (A + 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrt (by norm_num)) hlog_le (by positivity) (by positivity)
        _ = 160 * (Real.log (N0 : ℝ)) ^ (A + 2) * (X : ℝ) := by ring
        _ ≤ C2 * (X : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le
  have h1 := hap X hX d hd hd_le a hacop k hk_le
  have htri := norm_add_le
    ((∑ p ∈ (gPrimeBall X).filter (fun p => gModMk d p = gModMk d a),
        (Real.log (gnorm p : ℝ) : ℂ) * gAngleChar k p) -
      (∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
        (gLambda (primary z) : ℂ) * gAngleChar k z))
    ((∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
        (gLambda (primary z) : ℂ) * gAngleChar k z) -
      (if k = 0 then ((4 * (X : ℝ) / (gPhi d : ℝ) : ℝ) : ℂ) else 0))
  rw [sub_add_sub_cancel] at htri
  rw [norm_sub_rev] at hdiff_le
  calc _ ≤ C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        linarith [htri, hdiff_le, hpp_le, h1]
    _ = (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-! ### Part 5: Unweighted Prime Annulus Grossencharacter Siegel–Walfisz -/

/-- **Unweighted Grossencharacter Siegel–Walfisz on prime annuli `M < gnorm p ≤ M'`**:
for any `2 ≤ M ≤ M'` with `M' ≤ 2 * M`, `gnorm d ≤ (log M)^B`, `|k| ≤ (log M)^B`, `IsCoprime a d`:
`‖(∑_{p ∈ gPrimeBall M' \ gPrimeBall M, p ≡ a (mod d)} gAngleChar k p) - 1_{k=0} * (4 / gPhi d) * (∑_{n ∈ Ioc M M'} (log n)⁻¹)‖ ≤ C * M / (log M)^A`. -/
theorem gaussian_grossen_primeInterval_ap_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M M' : ℕ), 2 ≤ M → M ≤ M' → M' ≤ 2 * M →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (M : ℝ)) ^ B →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ k : ℤ, (k.natAbs : ℝ) ≤ (Real.log (M : ℝ)) ^ B →
            ‖(∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a),
                gAngleChar k p) -
              (if k = 0 then (((4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Ioc M M', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0)‖ ≤
              C * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by
  obtain ⟨C0, hC0, hsw⟩ := gaussian_grossen_primeBall_ap_sw A B hA hB
  refine ⟨12 * C0, by positivity, fun M M' hM hMM' hM'2 d hd hd_le a hacop k hk_le => ?_⟩
  -- Define cumulative error E(n) = (∑_{p ∈ gPrimeBall n, p ≡ a} log(gnorm p) * angle(k, p)) - 1_{k=0} * 4 n / gPhi d
  let S : ℕ → ℂ := fun n =>
    ∑ p ∈ (gPrimeBall n).filter (fun p => gModMk d p = gModMk d a),
      (Real.log (gnorm p : ℝ) : ℂ) * gAngleChar k p
  let main : ℕ → ℂ := fun n =>
    if k = 0 then ((4 * (n : ℝ) / (gPhi d : ℝ) : ℝ) : ℂ) else 0
  let E : ℕ → ℂ := fun n => S n - main n
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hE_bd : ∀ n ∈ Finset.Icc M M', ‖E n‖ ≤ 2 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by
    intro n hn
    rcases Finset.mem_Icc.1 hn with ⟨hMn, hnM'⟩
    have hn2 : 2 ≤ n := le_trans hM hMn
    have hlog_mono : Real.log (M : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMn)
    have hpowB : (Real.log (M : ℝ)) ^ B ≤ (Real.log (n : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogM_pos.le hlog_mono hB.le
    have hpowA : (Real.log (M : ℝ)) ^ A ≤ (Real.log (n : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogM_pos.le hlog_mono hA.le
    have h1 := hsw n hn2 d hd (hd_le.trans hpowB) a hacop k (hk_le.trans hpowB)
    have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (hnM'.trans hM'2)
    calc ‖E n‖ ≤ C0 * (n : ℝ) / (Real.log (n : ℝ)) ^ A := h1
      _ ≤ C0 * (2 * (M : ℝ)) / (Real.log (M : ℝ)) ^ A := by
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_le hC0.le)
            (Real.rpow_pos_of_pos hlogM_pos A) hpowA
      _ = 2 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by ring
  -- Rewrite unweighted sum on (M, M'] via norm grouping + summation by parts
  have hstep_S : ∀ n : ℕ, 1 ≤ n →
      S n - S (n - 1) =
        ∑ p ∈ ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)).filter (fun p => gnorm p = n),
          (Real.log (n : ℝ) : ℂ) * gAngleChar k p := by
    intro n hn
    have hsub : (gPrimeBall (n - 1)).filter (fun p => gModMk d p = gModMk d a) ⊆
        (gPrimeBall n).filter (fun p => gModMk d p = gModMk d a) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpP, hmod⟩
      rcases mem_gPrimeBall.1 hpP with ⟨hpr, hgn⟩
      exact Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨hpr, by omega⟩, hmod⟩
    dsimp only [S]
    rw [← Finset.sum_sdiff_eq_sub hsub]
    have hsdiff : ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)) \
        ((gPrimeBall (n - 1)).filter (fun p => gModMk d p = gModMk d a)) =
        ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)).filter (fun p => gnorm p = n) := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimeBall]
      constructor
      · rintro ⟨⟨⟨hpr, hle⟩, hmod⟩, hnot⟩
        refine ⟨⟨⟨hpr, hle⟩, hmod⟩, ?_⟩
        by_contra hne; exact hnot ⟨⟨hpr, by omega⟩, hmod⟩
      · rintro ⟨⟨⟨hpr, hle⟩, hmod⟩, heq⟩
        exact ⟨⟨⟨hpr, hle⟩, hmod⟩, fun ⟨⟨_, hle'⟩, _⟩ => by omega⟩
    rw [hsdiff]
    refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have hstep_main : ∀ n : ℕ, 1 ≤ n →
      main n - main (n - 1) = if k = 0 then ((4 / (gPhi d : ℝ) : ℝ) : ℂ) else 0 := by
    intro n hn
    dsimp only [main]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
      rw [← Complex.ofReal_sub, hcast]; congr 1; ring
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, sub_self]
  -- Express target difference as ∑_{n ∈ Ioc M M'} (log n)⁻¹ * (E n - E (n - 1))
  have hdiff_eq :
      (∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a), gAngleChar k p) -
        (if k = 0 then (((4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Ioc M M', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0) =
      ∑ n ∈ Finset.Ioc M M', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * (E n - E (n - 1)) := by
    have hsum_ann : ∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a), gAngleChar k p =
        ∑ n ∈ Finset.Ioc M M', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * (S n - S (n - 1)) := by
      have hgroup : ∑ p ∈ (gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a), gAngleChar k p =
          ∑ n ∈ Finset.Ioc M M',
            ∑ p ∈ ((gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a)).filter
              (fun p => gnorm p = n), gAngleChar k p := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
        rcases Finset.mem_filter.1 hp with ⟨hpD, _⟩
        rcases Finset.mem_sdiff.1 hpD with ⟨hp1, hp2⟩
        rcases mem_gPrimeBall.1 hp1 with ⟨hpr, hle1⟩
        have hgt : M < gnorm p := by
          by_contra hle; push Not at hle; exact hp2 (mem_gPrimeBall.2 ⟨hpr, hle⟩)
        exact Finset.mem_Ioc.2 ⟨hgt, hle1⟩
      rw [hgroup]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_Ioc.1 hn with ⟨hMn, hnM'⟩
      have hlogn_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      rw [hstep_S n (by omega), Finset.mul_sum]
      have hset : ((gPrimeBall M' \ gPrimeBall M).filter (fun p => gModMk d p = gModMk d a)).filter
            (fun p => gnorm p = n) =
          ((gPrimeBall n).filter (fun p => gModMk d p = gModMk d a)).filter (fun p => gnorm p = n) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimeBall]
        constructor
        · rintro ⟨⟨⟨⟨hpr, _⟩, _⟩, hmod⟩, heq⟩; exact ⟨⟨⟨hpr, by omega⟩, hmod⟩, heq⟩
        · rintro ⟨⟨⟨hpr, _⟩, hmod⟩, heq⟩
          exact ⟨⟨⟨⟨hpr, by omega⟩, fun ⟨_, hle⟩ => by omega⟩, hmod⟩, heq⟩
      rw [hset]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne',
        Complex.ofReal_one, one_mul]
    have hsum_main : (if k = 0 then (((4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Ioc M M', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) else 0) =
        ∑ n ∈ Finset.Ioc M M', (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * (main n - main (n - 1)) := by
      by_cases hk : k = 0
      · rw [ite_eq_left hk, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hMn := (Finset.mem_Ioc.1 hn).1
        rw [hstep_main n (by omega), ite_eq_left hk]; ring
      · rw [ite_eq_right hk]; symm
        refine Finset.sum_eq_zero fun n hn => ?_
        have hMn := (Finset.mem_Ioc.1 hn).1
        rw [hstep_main n (by omega), ite_eq_right hk, mul_zero]
    rw [hsum_ann, hsum_main, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [E]; ring
  rw [hdiff_eq]
  -- Summation by parts on Ioc M M'
  by_cases hMeq : M = M'
  · subst hMeq; simp; positivity
  have hMlt : M < M' := lt_of_le_of_ne hMM' hMeq
  let w : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
  have hw_pos : ∀ n ∈ Finset.Icc M M', 0 < w n := fun n hn =>
    inv_pos.2 (Real.log_pos (by have := (Finset.mem_Icc.1 hn).1; exact_mod_cast (by omega : 1 < n)))
  have hw_anti : ∀ n ∈ Finset.Ico M M', w (n + 1) ≤ w n := fun n hn => by
    have h1 := (Finset.mem_Ico.1 hn).1
    exact inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n))
  have hsbp : ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * (E n - E (n - 1)) =
      ((w M' : ℝ) : ℂ) * E M' - ((w (M + 1) : ℝ) : ℂ) * E M +
        ∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * E n := by
    have hsplit : ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * (E n - E (n - 1)) =
        (∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * E n) -
        ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * E (n - 1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hshift : ∑ n ∈ Finset.Ioc M M', ((w n : ℝ) : ℂ) * E (n - 1) =
        ∑ m ∈ Finset.Ico M M', ((w (m + 1) : ℝ) : ℂ) * E m := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; rcases Finset.mem_Ioc.1 hn with ⟨h1, h2⟩; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      · intro n1 hn1 n2 hn2 h; rcases Finset.mem_Ioc.1 hn1 with ⟨h1, _⟩; rcases Finset.mem_Ioc.1 hn2 with ⟨h2, _⟩; omega
      · intro m hm; rcases Finset.mem_Ico.1 hm with ⟨h1, h2⟩
        exact ⟨m + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rcases Finset.mem_Ioc.1 hn with ⟨h1, _⟩; rw [Nat.sub_add_cancel (by omega)]
    have hIoc_eq : Finset.Ioc M M' = insert M' (Finset.Ico (M + 1) M') := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hIco_eq : Finset.Ico M M' = insert M (Finset.Ico (M + 1) M') := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, hshift, hIoc_eq, hIco_eq,
      Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    have hsub : ∑ n ∈ Finset.Ico (M + 1) M', ((w n : ℝ) : ℂ) * E n -
        ∑ n ∈ Finset.Ico (M + 1) M', ((w (n + 1) : ℝ) : ℂ) * E n =
        ∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * E n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    linear_combination hsub
  rw [hsbp]
  let Bnd : ℝ := 2 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A
  have hBnd_nn : 0 ≤ Bnd := by dsimp [Bnd]; positivity
  have htele : ∑ n ∈ Finset.Ico (M + 1) M', (w n - w (n + 1)) = w (M + 1) - w M' := by
    have h1 : ∀ k : ℕ, ∑ i ∈ Finset.range k, (w (M + 1 + i) - w (M + 1 + i + 1)) =
        w (M + 1) - w (M + 1 + k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, show M + 1 + (k + 1) = M + 1 + k + 1 by omega]; ring
    have hbij : ∑ n ∈ Finset.Ico (M + 1) M', (w n - w (n + 1)) =
        ∑ i ∈ Finset.range (M' - (M + 1)), (w (M + 1 + i) - w (M + 1 + i + 1)) := by
      symm; refine Finset.sum_bij (fun i _ => M + 1 + i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      · intro i1 _ i2 _ h; omega
      · intro n hn; rcases Finset.mem_Ico.1 hn with ⟨h1, h2⟩
        exact ⟨n - (M + 1), Finset.mem_range.2 (by omega), by omega⟩
      · intro i _; rfl
    rw [hbij, h1]; congr 2; omega
  have hmid : ‖∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * E n‖ ≤
      (w (M + 1) - w M') * Bnd := by
    calc _ ≤ ∑ n ∈ Finset.Ico (M + 1) M', ‖(((w n - w (n + 1) : ℝ) : ℂ)) * E n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico (M + 1) M', (w n - w (n + 1)) * Bnd := by
          refine Finset.sum_le_sum fun n hn => ?_
          rcases Finset.mem_Ico.1 hn with ⟨h1, h2⟩
          have hnn : 0 ≤ w n - w (n + 1) := sub_nonneg.2 (hw_anti n (Finset.mem_Ico.2 ⟨by omega, h2⟩))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hE_bd n (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hnn
      _ = (∑ n ∈ Finset.Ico (M + 1) M', (w n - w (n + 1))) * Bnd := (Finset.sum_mul _ _ _).symm
      _ = (w (M + 1) - w M') * Bnd := by rw [htele]
  have h1 : ‖((w M' : ℝ) : ℂ) * E M'‖ ≤ w M' * Bnd := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hw_pos M' (Finset.mem_Icc.2 ⟨hMM', le_rfl⟩))]
    exact mul_le_mul_of_nonneg_left (hE_bd M' (Finset.mem_Icc.2 ⟨hMM', le_rfl⟩))
      (hw_pos M' (Finset.mem_Icc.2 ⟨hMM', le_rfl⟩)).le
  have h2 : ‖((w (M + 1) : ℝ) : ℂ) * E M‖ ≤ w (M + 1) * Bnd := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hw_pos (M + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))]
    exact mul_le_mul_of_nonneg_left (hE_bd M (Finset.mem_Icc.2 ⟨le_rfl, hMM'⟩))
      (hw_pos (M + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).le
  have hwM1_le : w (M + 1) ≤ 3 := by
    have hlog2 : (1 / 3 : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      have h1 : (Real.exp (1 / 3 : ℝ)) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have h3 : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        nlinarith [Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3 : ℝ) - 1)]
      have h2 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + 1)
      rw [← Real.log_exp (1 / 3 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) (h1.trans h2)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hlog2
    dsimp [w]; norm_num at hinv; simpa only [Nat.cast_add, Nat.cast_one] using hinv
  have htri : ‖((w M' : ℝ) : ℂ) * E M' - ((w (M + 1) : ℝ) : ℂ) * E M +
        ∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * E n‖ ≤
      ‖((w M' : ℝ) : ℂ) * E M'‖ + ‖((w (M + 1) : ℝ) : ℂ) * E M‖ +
        ‖∑ n ∈ Finset.Ico (M + 1) M', (((w n - w (n + 1) : ℝ) : ℂ)) * E n‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  calc _ ≤ (w M' * Bnd + w (M + 1) * Bnd) + (w (M + 1) - w M') * Bnd := by linarith [htri, h1, h2, hmid]
    _ = 2 * w (M + 1) * Bnd := by ring
    _ ≤ 2 * 3 * Bnd := by gcongr
    _ = 12 * C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ A := by dsimp [Bnd]; ring

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
