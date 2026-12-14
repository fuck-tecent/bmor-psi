import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianGrossenLFunc
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianFactorization

open scoped BigOperators Classical FourierTransform
open Complex Real MeasureTheory Filter Topology Set GaussianChen

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

/-!
# Gaussian Grossencharacter Möbius Siegel–Walfisz Theorem

Proves uniform Siegel–Walfisz cancellation for `gMu` twisted by any even Hecke character `χ`
and any Grossencharacter angle frequency `k : ℤ` (`|k| ≤ (log X)^B`, `N(d) ≤ (log X)^B`),
including `χ = 1, k = 0` (since `1 / gZeta` is analytic on `Re(s) ≥ 1`), together with the
congruence-class version on `gBallPos X` and the bridge to `ArithmeticFunction.moebius w.norm.natAbs`
on `HeathBrownLi2017PrimesA2PlusP4.IsPrimary` primitive Gaussian integers.
-/

/-! ### Part 1: Generic Holomorphic Riesz Derivative Bound and `gMu` Unsmoothing -/

/-- Riesz-smoothed transform `g(s) / (s * (s + 1))`. -/
def holoRiesz (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  g s / (s * (s + 1))

lemma holoRiesz_iteratedDeriv_bound {g : ℂ → ℂ} {z : ℂ} {r M : ℝ}
    (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hM : 0 ≤ M) (hz : 1 ≤ z.re)
    (hg : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ g w)
    (hb : ∀ w ∈ Metric.closedBall z r, ‖g w‖ ≤ M) :
    ‖iteratedDeriv n (holoRiesz g) z‖ ≤
      (n.factorial : ℝ) * ((16 * M) / (|z.im| + 2) ^ 2) / r ^ n := by
  have hdiff : DiffContOnCl ℂ (holoRiesz g) (Metric.ball z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0, hw1, _⟩ := OAI.LargePrimeGaps.near_line_denominator hz hr1 hw
    exact ((hg w hw).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero hw0 hw1)).differentiableWithinAt
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff fun w hw => ?_
  have hwm : w ∈ Metric.closedBall z r := Metric.sphere_subset_closedBall hw
  obtain ⟨hw0, hw1, hden⟩ := OAI.LargePrimeGaps.near_line_denominator hz hr1 hwm
  have hnorm : 0 < ‖w‖ * ‖w + 1‖ := mul_pos (norm_pos_iff.2 hw0) (norm_pos_iff.2 hw1)
  have hb1 : 1 / (‖w‖ * ‖w + 1‖) ≤ 16 / (|z.im| + 2) ^ 2 :=
    (div_le_div_iff₀ hnorm (by positivity)).2 (by nlinarith)
  simp only [holoRiesz, norm_div, norm_mul]
  calc ‖g w‖ / (‖w‖ * ‖w + 1‖)
      = ‖g w‖ * (1 / (‖w‖ * ‖w + 1‖)) := by ring
    _ ≤ M * (16 / (|z.im| + 2) ^ 2) := mul_le_mul (hb w hwm) hb1 (by positivity) hM
    _ = (16 * M) / (|z.im| + 2) ^ 2 := by ring

/-- Generic vertical Fourier-decay + Mellin-inversion bound for `holoRiesz g`. -/
lemma holoRiesz_mellinInv_bound {g : ℂ → ℂ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hg : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s)
    (D : ℕ → ℝ) (hD : ∀ m, 0 < D m)
    (hb : ∀ m : ℕ, ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv m (holoRiesz g) ((σ : ℂ) + I * t)‖ ≤
        D m * Q * (|t| + 2) ^ (-(3 / 2 : ℝ)))
    (n : ℕ) {σ x : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (hx : 1 < x) :
    ‖mellinInv σ (holoRiesz g) (1 / x)‖ ≤
      ((2 * Real.pi) ^ n * D n * (|∫ t, OAI.LargePrimeGaps.decayMajorant t| + 1)) *
        Q * x ^ σ / (Real.log x) ^ n := by
  let V : ℝ → ℂ := fun t => holoRiesz g ((σ : ℂ) + 2 * Real.pi * t * I)
  have hV_an : ∀ t : ℝ, AnalyticAt ℂ (holoRiesz g) ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    intro t
    have hre : (1 : ℝ) ≤ ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)).re := by simp [hσ]
    have hs0 : (σ : ℂ) + (2 * Real.pi * I) * (t : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs1 : (σ : ℂ) + (2 * Real.pi * I) * (t : ℂ) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (hg _ hre).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs0 hs1)
  have hV_eq : V = fun t : ℝ => holoRiesz g ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    ext t; dsimp [V]; congr 1; ring
  have hV_cd : ContDiff ℝ ⊤ V := hV_eq ▸ OAI.LargePrimeGaps.vertical_contDiff hV_an
  have hV_bd : ∀ m : ℕ, ∀ t : ℝ,
      ‖iteratedDeriv m V t‖ ≤ ((2 * Real.pi) ^ m * D m * Q) * OAI.LargePrimeGaps.decayMajorant t := by
    intro m t
    rw [hV_eq, congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv hV_an m) t, norm_mul, norm_pow]
    have hc : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    rw [hc]
    have heq : (σ : ℂ) + 2 * Real.pi * I * (t : ℂ) = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
      dsimp [OAI.LargePrimeGaps.decayMajorant]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]; norm_num
      nlinarith [abs_nonneg t, Real.pi_gt_three]
    calc (2 * Real.pi) ^ m * ‖iteratedDeriv m (holoRiesz g) ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ))‖
        ≤ (2 * Real.pi) ^ m * (D m * Q * (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hb m σ (2 * Real.pi * t) hσ hσ2) (by positivity)
      _ ≤ (2 * Real.pi) ^ m * (D m * Q * OAI.LargePrimeGaps.decayMajorant t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (mul_nonneg (hD m).le hQ)) (by positivity)
      _ = ((2 * Real.pi) ^ m * D m * Q) * OAI.LargePrimeGaps.decayMajorant t := by ring
  have hV_int : ∀ m : ℕ, Integrable (iteratedDeriv m V) := fun m =>
    OAI.LargePrimeGaps.integrable_of_decay_bound
      (hV_cd.continuous_iteratedDeriv m (by simp)) (hV_bd m)
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hb' : (∫ t, ‖iteratedDeriv n V t‖) ≤ ((2 * Real.pi) ^ n * D n * Q) * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hV_cd.continuous_iteratedDeriv n (by simp)) (hV_bd n)
  have hf := OAI.LargePrimeGaps.fourierInv_decay hV_cd hV_int n hb' (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.2 hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0)]
  have heq_log : -(Real.log (1 / x)) = Real.log x := by simp
  rw [heq_log]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ V (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith [le_abs_self J]
  have hDn : 0 < D n := hD n
  calc x ^ σ * ‖𝓕⁻ V (Real.log x)‖
      ≤ x ^ σ * (((2 * Real.pi) ^ n * D n * Q) * J / |Real.log x| ^ n) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (((2 * Real.pi) ^ n * D n * Q) * (|J| + 1) / (Real.log x) ^ n) := by
        rw [abs_of_pos hlog]; gcongr
    _ = ((2 * Real.pi) ^ n * D n * (|J| + 1)) * Q * x ^ σ / (Real.log x) ^ n := by ring

/-- Generic unsmoothing for Gaussian arithmetic coefficients bounded by `gRepCount`. -/
lemma gRepCount_prefix_unsmoothing {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ (gRepCount n : ℝ))
    {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ ≤
      (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) / h +
      (h + 10 * Real.sqrt (x + h) + 20) := by
  have hx0 : 0 ≤ x := by linarith
  have hdiff := OAI.LargePrimeGaps.weightedPrefix_difference hh.le a (x := x)
  have hsum_eq : (h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n) =
      (OAI.LargePrimeGaps.weightedPrefix a (x + h) - OAI.LargePrimeGaps.weightedPrefix a x) -
        ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((x + h - (n : ℝ) : ℝ) : ℂ) * a n := by
    linear_combination -hdiff
  have htail_bd : ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((x + h - (n : ℝ) : ℝ) : ℂ) * a n‖ ≤
      h * (h + 10 * Real.sqrt (x + h) + 20) := by
    have hpt : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊,
        ‖((x + h - (n : ℝ) : ℝ) : ℂ) * a n‖ ≤ h * (gRepCount n : ℝ) := by
      intro n hn
      rcases Finset.mem_Ioc.1 hn with ⟨hn_lo, hn_hi⟩
      have h1 : x < (n : ℝ) := (Nat.floor_lt hx0).1 hn_lo
      have h2 : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).1 hn_hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) (ha n) (norm_nonneg _) hh.le
    have hsum_rep : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (gRepCount n : ℝ) ≤
        h + 10 * Real.sqrt (x + h) + 20 := by
      have hle : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
      have hcard_eq : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, gRepCount n =
          (gPrimaryBall ⌊x + h⌋₊).card - (gPrimaryBall ⌊x⌋₊).card := by
        have h1 := card_gPrimaryBall_eq_sum_gRepCount ⌊x + h⌋₊
        have h2 := card_gPrimaryBall_eq_sum_gRepCount ⌊x⌋₊
        have hsplit : Finset.Icc 1 ⌊x + h⌋₊ = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊) := by
          rw [Finset.disjoint_left]; intro n h1' h2'
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1' h2'; omega
        rw [h1, h2, hsplit, Finset.sum_union hdisj, Nat.add_sub_cancel_left]
      have hsub : gPrimaryBall ⌊x⌋₊ ⊆ gPrimaryBall ⌊x + h⌋₊ := fun z hz =>
        mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hz).1, (mem_gPrimaryBall.1 hz).2.trans hle⟩
      have h4_eq : 4 * ((gPrimaryBall ⌊x + h⌋₊).card - (gPrimaryBall ⌊x⌋₊).card) =
          ((gBall ⌊x + h⌋₊).filter (fun z => ⌊x⌋₊ < gnorm z)).card := by
        have hb1 := card_gBallPos ⌊x + h⌋₊
        have hb2 := card_gBallPos ⌊x⌋₊
        have hsubP : gBallPos ⌊x⌋₊ ⊆ gBallPos ⌊x + h⌋₊ := fun z hz =>
          mem_gBallPos.2 ⟨(mem_gBallPos.1 hz).1, (mem_gBallPos.1 hz).2.trans hle⟩
        have hfilt2 : (gBall ⌊x + h⌋₊).filter (fun z => ⌊x⌋₊ < gnorm z) =
            gBallPos ⌊x + h⌋₊ \ gBallPos ⌊x⌋₊ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gBall, mem_gBallPos]
          by_cases hz0 : z = 0
          · subst hz0; simp [gnorm_zero]
          · simp [hz0]
        rw [hfilt2, Finset.card_sdiff_of_subset hsubP, hb1, hb2]; omega
      have hann := card_gBall_annulus_le ⌊x⌋₊ ⌊x + h⌋₊ hle
      have hcast : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (gRepCount n : ℝ)) =
          (((gBall ⌊x + h⌋₊).filter (fun z => ⌊x⌋₊ < gnorm z)).card : ℝ) / 4 := by
        rw [← Nat.cast_sum, hcard_eq, ← h4_eq]; push_cast; ring
      rw [hcast]
      have hdiff_fl : (⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) ≤ h + 1 := by
        have h1 : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith)
        have h2 : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
        linarith
      have hrt_le : Real.sqrt (⌊x + h⌋₊ : ℝ) ≤ Real.sqrt (x + h) :=
        Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
      have hleR : (⌊x⌋₊ : ℝ) ≤ (⌊x + h⌋₊ : ℝ) := by exact_mod_cast hle
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hpi0 : 0 < Real.pi := Real.pi_pos
      nlinarith [Real.sqrt_nonneg (x + h), hann]
    calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((x + h - (n : ℝ) : ℝ) : ℂ) * a n‖
        ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖((x + h - (n : ℝ) : ℝ) : ℂ) * a n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, h * (gRepCount n : ℝ) := Finset.sum_le_sum hpt
      _ = h * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (gRepCount n : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ h * (h + 10 * Real.sqrt (x + h) + 20) := mul_le_mul_of_nonneg_left hsum_rep hh.le
  have hnorm_lhs : h * ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ =
      ‖(h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have htri : ‖(h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)‖ ≤
      (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) +
        h * (h + 10 * Real.sqrt (x + h) + 20) := by
    rw [hsum_eq]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) htail_bd)
  rw [← hnorm_lhs] at htri
  have hdiv := (le_div_iff₀ hh).2 (by linarith [htri] : ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ * h ≤
    (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) +
      h * (h + 10 * Real.sqrt (x + h) + 20))
  calc ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖
      ≤ ((‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) +
          h * (h + 10 * Real.sqrt (x + h) + 20)) / h := hdiv
    _ = (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) / h +
          (h + 10 * Real.sqrt (x + h) + 20) := by field_simp [hh.ne']

/-! ### Part 2: Finite Euler Factor Lower Bound on `Re(s) ≥ 3/4` -/

/-- General finite Euler factor `∏_{p ∈ S} (1 - u(p) N(p)^{-s})` with `‖u(p)‖ ≤ 1`. -/
def gFiniteEuler (S : Finset GaussianInt) (u : GaussianInt → ℂ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1 - u p * (gnorm p : ℂ) ^ (-s))

lemma norm_one_sub_prime_pow_ge {p : GaussianInt} (hp : Prime p) {u : ℂ} (hu : ‖u‖ ≤ 1)
    {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    (1 / 3 : ℝ) ≤ ‖(1 : ℂ) - u * (gnorm p : ℂ) ^ (-s)‖ := by
  have h2 : (2 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast gnorm_prime_ge_two hp
  have hp0 : (0 : ℝ) < (gnorm p : ℝ) := by linarith
  have hpow : (gnorm p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    calc (gnorm p : ℝ) ^ (-s.re)
        ≤ (gnorm p : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by norm_num)
  have h2_lt : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [Real.rpow_neg (by norm_num), inv_le_comm₀ hpos (by norm_num)]
    have h4 : ((3 / 2 : ℝ)) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hle := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hpos.le h4
    simpa [one_div] using hle
  have hterm : ‖u * (gnorm p : ℂ) ^ (-s)‖ ≤ 2 / 3 := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    exact ((mul_le_of_le_one_left (Real.rpow_nonneg hp0.le _) hu).trans hpow).trans h2_lt
  have htri := norm_add_le ((1 : ℂ) - u * (gnorm p : ℂ) ^ (-s)) (u * (gnorm p : ℂ) ^ (-s))
  rw [sub_add_cancel, norm_one] at htri
  linarith

lemma gFiniteEuler_analyticAt (S : Finset GaussianInt) (hS : ∀ p ∈ S, Prime p)
    (u : GaussianInt → ℂ) {s : ℂ} :
    AnalyticAt ℂ (gFiniteEuler S u) s := by
  unfold gFiniteEuler
  refine Finset.analyticAt_fun_prod S fun p hp => ?_
  have hne : (gnorm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := gnorm_prime_ge_two (hS p hp); omega)
  exact analyticAt_const.sub (analyticAt_const.mul ((analyticAt_const.cpow analyticAt_id.neg) (by
    rw [Complex.mem_slitPlane_iff]; left; exact_mod_cast (show 0 < gnorm p by have := gnorm_prime_ge_two (hS p hp); omega))))

lemma gFiniteEuler_ne_zero (S : Finset GaussianInt) (hS : ∀ p ∈ S, Prime p)
    (u : GaussianInt → ℂ) (hu : ∀ p ∈ S, ‖u p‖ ≤ 1) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    gFiniteEuler S u s ≠ 0 := by
  unfold gFiniteEuler
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (norm_one_sub_prime_pow_ge (hS p hp) (hu p hp) hs))

/-- Small-power bound for `(gFiniteEuler S u s)⁻¹` on `Re(s) ≥ 3/4` when `S ⊆ gPrimeFactors d`. -/
lemma norm_gFiniteEuler_inv_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : GaussianInt), d ≠ 0 →
      ∀ (S : Finset GaussianInt), S ⊆ gPrimeFactors d →
      ∀ (u : GaussianInt → ℂ), (∀ p ∈ S, ‖u p‖ ≤ 1) →
      ∀ s : ℂ, 3 / 4 ≤ s.re →
        ‖(gFiniteEuler S u s)⁻¹‖ ≤ C * (gnorm d : ℝ) ^ ε := by
  let M : ℕ := ⌈(3 : ℝ) ^ (1 / ε)⌉₊
  let C : ℝ := (3 : ℝ) ^ (gPrimaryPrimes M).card
  refine ⟨C, by dsimp [C]; positivity, fun d hd S hSd u hu s hs => ?_⟩
  unfold gFiniteEuler
  rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  have hfac : ∀ p ∈ S, (‖(1 : ℂ) - u p * (gnorm p : ℂ) ^ (-s)‖)⁻¹ ≤ 3 := by
    intro p hp
    have hge := norm_one_sub_prime_pow_ge (mem_gPrimeFactors.1 (hSd hp)).2.1.2 (hu p hp) hs
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hge
    norm_num at h1; exact h1
  let S1 := S.filter (fun p => gnorm p ≤ M)
  let S2 := S.filter (fun p => ¬ gnorm p ≤ M)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => gnorm p ≤ M)]
  have h1 : ∏ p ∈ S1, (‖(1 : ℂ) - u p * (gnorm p : ℂ) ^ (-s)‖)⁻¹ ≤ C := by
    have hsub : S1 ⊆ gPrimaryPrimes M := fun p hp =>
      mem_gPrimaryPrimes.2 ⟨(mem_gPrimeFactors.1 (hSd (Finset.mem_filter.1 hp).1)).2.1,
        (Finset.mem_filter.1 hp).2⟩
    calc ∏ p ∈ S1, (‖(1 : ℂ) - u p * (gnorm p : ℂ) ^ (-s)‖)⁻¹
        ≤ ∏ _p ∈ S1, (3 : ℝ) := by
            gcongr with p hp
            exact hfac p (Finset.mem_filter.1 hp).1
      _ = (3 : ℝ) ^ S1.card := Finset.prod_const _
      _ ≤ (3 : ℝ) ^ (gPrimaryPrimes M).card := pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub)
  have h2 : ∏ p ∈ S2, (‖(1 : ℂ) - u p * (gnorm p : ℂ) ^ (-s)‖)⁻¹ ≤ (gnorm d : ℝ) ^ ε := by
    have hgt : ∀ p ∈ S2, 3 ≤ (gnorm p : ℝ) ^ ε := by
      intro p hp
      have hM : (M : ℝ) < (gnorm p : ℝ) := by
        have := (Finset.mem_filter.1 hp).2; exact_mod_cast (show M < gnorm p by omega)
      have h3le : (3 : ℝ) ^ (1 / ε) ≤ (gnorm p : ℝ) := (Nat.le_ceil _).trans hM.le
      calc (3 : ℝ) = ((3 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (gnorm p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h3le hε.le
    have hprod_rpow : ∀ T : Finset GaussianInt,
        ∏ p ∈ T, (gnorm p : ℝ) ^ ε = ((∏ p ∈ T, gnorm p : ℕ) : ℝ) ^ ε := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert p U hpU ih =>
        rw [Finset.prod_insert hpU, Finset.prod_insert hpU, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
    calc ∏ p ∈ S2, (‖(1 : ℂ) - u p * (gnorm p : ℂ) ^ (-s)‖)⁻¹
        ≤ ∏ p ∈ S2, (gnorm p : ℝ) ^ ε := by
            gcongr with p hp
            exact (hfac p (Finset.mem_filter.1 hp).1).trans (hgt p hp)
      _ = ((∏ p ∈ S2, gnorm p : ℕ) : ℝ) ^ ε := hprod_rpow S2
      _ ≤ (gnorm d : ℝ) ^ ε := by
            refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le
            have hdvd : (∏ p ∈ S2, gnorm p) ∣ gnorm d := by
              rw [gnorm_eq_prod_gPrimeFactors hd]
              have hS2d : S2 ⊆ gPrimeFactors d := (Finset.filter_subset _ _).trans hSd
              calc (∏ p ∈ S2, gnorm p)
                  ∣ ∏ p ∈ S2, gnorm p ^ gVal d p :=
                    Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                      dvd_pow_self _ ((gVal_pos_iff hd (mem_gPrimeFactors.1 (hS2d hp)).2.1.2).2
                        (mem_gPrimeFactors.1 (hS2d hp)).2.2).ne'
                _ ∣ ∏ p ∈ gPrimeFactors d, gnorm p ^ gVal d p :=
                    Finset.prod_dvd_prod_of_subset _ _ _ hS2d
            exact_mod_cast Nat.le_of_dvd ((gnorm_pos_iff d).2 hd) hdvd
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity) (by dsimp [C]; positivity)

/-! ### Part 3: Imprimitive Euler Factorization & `chi4.IsPrimitive` -/

private lemma chi4_isPrimitive : chi4.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive]
  have hdvd : chi4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level chi4
  have hpos : 0 < chi4.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : chi4.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hcases : chi4.conductor = 1 ∨ chi4.conductor = 2 ∨ chi4.conductor = 4 := by
    interval_cases h : chi4.conductor
    · left; rfl
    · right; left; rfl
    · norm_num at hdvd
    · right; right; rfl
  rcases hcases with h1 | h2 | h4
  · exfalso; apply chi4_ne_one
    have hfac := DirichletCharacter.factorsThrough_conductor chi4
    rw [h1] at hfac
    rcases hfac with ⟨_, ψ, hψ⟩
    have hψ1 : ψ = 1 := by
      ext x
      have hx : x = 1 := Subsingleton.elim x 1
      rw [hx]; simp
    rw [hψ, hψ1, map_one]
  · exfalso; apply chi4_ne_one
    have hfac := DirichletCharacter.factorsThrough_conductor chi4
    rw [h2] at hfac
    rcases hfac with ⟨_, ψ, hψ⟩
    have hψ1 : ψ = 1 := by
      ext x
      have hx : x = 1 := Units.ext (by
        have hu : IsUnit (x : ZMod 2) := x.isUnit
        generalize (x : ZMod 2) = y at hu ⊢
        revert y hu; decide)
      rw [hx]; simp
    rw [hψ, hψ1, map_one]
  · exact h4

/-- Exact Euler factorization `L_G(s, χ) = gFiniteEuler S (gCharEval χs) s * L_G(s, χs)` for `Re(s) > 1`. -/
lemma LSeries_gDirCoeff_eq_euler_mul_primitive {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) {s : ℂ} (hs : 1 < s.re) :
    let c := gConductor hd χ
    let χs := gPrimitiveChar hd χ
    let S := (gPrimeFactors d).filter (fun p => ¬ p ∣ c)
    LSeries (gDirCoeff χ) s = gFiniteEuler S (gCharEval χs) s * LSeries (gDirCoeff χs) s := by
  dsimp only
  let c := gConductor hd χ
  let χs := gPrimitiveChar hd χ
  have hc_ne : c ≠ 0 := gConductor_ne_zero hd χ
  have hχs_even : IsEvenChar χs := gPrimitiveChar_isEven hd he
  let S := (gPrimeFactors d).filter (fun p => ¬ p ∣ c)
  have hS_sub : S ⊆ gPrimeFactors d := Finset.filter_subset _ _
  have hprod_ne : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => (mem_gPrimeFactors.1 (hS_sub hp)).2.1.2.ne_zero
  let dS := primary (∏ p ∈ S, p)
  have hdS_ne : dS ≠ 0 := primary_ne_zero_iff.2 hprod_ne
  have hdS_pf : gPrimeFactors dS = S := by
    ext p
    rw [gPrimeFactors_primary]
    constructor
    · intro hp
      have hpp := (mem_gPrimeFactors.1 hp).2.1
      have hv := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hS_sub hq)).2.1) hpp
      have hpos : 0 < gVal (∏ q ∈ S, q) p :=
        (gVal_pos_iff hprod_ne hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
      rw [hv] at hpos
      by_contra hnot; simp [hnot] at hpos
    · intro hp
      exact mem_gPrimeFactors.2 ⟨hprod_ne, (mem_gPrimeFactors.1 (hS_sub hp)).2.1,
        Finset.dvd_prod_of_mem _ hp⟩
  have hdS_dvd_d : dS ∣ d := by
    rw [(primary_associated _).dvd_iff_dvd_left]
    have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ gPrimeFactors d, p ^ gVal d p := by
      calc (∏ p ∈ S, p) ∣ ∏ p ∈ S, p ^ gVal d p := Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
            dvd_pow_self p ((gVal_pos_iff hd (mem_gPrimeFactors.1 (hS_sub hp)).2.1.2).2
              (mem_gPrimeFactors.1 (hS_sub hp)).2.2).ne'
        _ ∣ ∏ p ∈ gPrimeFactors d, p ^ gVal d p := Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
    exact dvd_trans h1 (associated_prod_gPrimeFactors d hd).symm.dvd
  -- Expand gFiniteEuler S (gCharEval χs) s = ∑_{e ∈ gDivisors dS} gMu e * χs e * N(e)^(-s)
  have heuler_sum : gFiniteEuler S (gCharEval χs) s =
      ∑ e ∈ gDivisors dS, (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-s) := by
    unfold gFiniteEuler
    rw [Finset.prod_sub]
    have hsum_pow : ∑ T ∈ S.powerset,
        ((-1 : ℂ) ^ T.card * ∏ p ∈ T, (gCharEval χs p * (gnorm p : ℂ) ^ (-s))) =
        ∑ e ∈ (gDivisors dS).filter gSquarefree, (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-s) := by
      refine Finset.sum_bij (fun T _ => primary (∏ p ∈ T, p)) ?_ ?_ ?_ ?_
      · intro T hT
        have hsub := Finset.mem_powerset.1 hT
        have hne : (∏ p ∈ T, p) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun p hp => (mem_gPrimeFactors.1 (hS_sub (hsub hp))).2.1.2.ne_zero
        have hsq : gSquarefree (primary (∏ p ∈ T, p)) := by
          refine ⟨primary_ne_zero_iff.2 hne, fun p hp => ?_⟩
          have hpp := (mem_gPrimeFactors.1 hp).2.1
          rw [gVal_primary hne hpp.2,
            gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hS_sub (hsub hq))).2.1) hpp]
          split_ifs <;> omega
        have hdvd : primary (∏ p ∈ T, p) ∣ dS := by
          rw [(primary_associated _).dvd_iff_dvd_left, (primary_associated _).dvd_iff_dvd_right]
          exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
        exact Finset.mem_filter.2 ⟨mem_gDivisors.2 ⟨hdS_ne, isPrimary_primary hne, hdvd⟩, hsq⟩
      · intro T1 hT1 T2 hT2 heq
        have hsub1 := Finset.mem_powerset.1 hT1
        have hsub2 := Finset.mem_powerset.1 hT2
        have hne1 : (∏ p ∈ T1, p) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun p hp => (mem_gPrimeFactors.1 (hS_sub (hsub1 hp))).2.1.2.ne_zero
        have hne2 : (∏ p ∈ T2, p) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun p hp => (mem_gPrimeFactors.1 (hS_sub (hsub2 hp))).2.1.2.ne_zero
        ext p
        by_cases hpp : IsPrimaryPrime p
        · have hv1 := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hS_sub (hsub1 hq))).2.1) hpp
          have hv2 := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hS_sub (hsub2 hq))).2.1) hpp
          have hveq : gVal (∏ q ∈ T1, q) p = gVal (∏ q ∈ T2, q) p := by
            rw [← gVal_primary hne1 hpp.2, heq, gVal_primary hne2 hpp.2]
          rw [hv1, hv2] at hveq
          by_cases h1 : p ∈ T1 <;> by_cases h2 : p ∈ T2 <;> simp [h1, h2] at hveq ⊢
        · exact ⟨fun h => absurd (mem_gPrimeFactors.1 (hS_sub (hsub1 h))).2.1 hpp,
                 fun h => absurd (mem_gPrimeFactors.1 (hS_sub (hsub2 h))).2.1 hpp⟩
      · intro e he
        rcases Finset.mem_filter.1 he with ⟨hed, hsq⟩
        rcases mem_gDivisors.1 hed with ⟨_, hep, hed_dvd⟩
        have hsub : gPrimeFactors e ⊆ S := by
          rw [← hdS_pf]
          exact fun p hp => mem_gPrimeFactors.2 ⟨hdS_ne, (mem_gPrimeFactors.1 hp).2.1,
            dvd_trans (mem_gPrimeFactors.1 hp).2.2 hed_dvd⟩
        refine ⟨gPrimeFactors e, Finset.mem_powerset.2 hsub, ?_⟩
        have hprod_eq : ∏ p ∈ gPrimeFactors e, p = ∏ p ∈ gPrimeFactors e, p ^ gVal e p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          have h1 : 1 ≤ gVal e p := (gVal_pos_iff (isPrimary_ne_zero hep)
            (mem_gPrimeFactors.1 hp).2.1.2).2 (mem_gPrimeFactors.1 hp).2.2
          have hle : gVal e p ≤ 1 := hsq.2 p hp
          have hv1 : gVal e p = 1 := by omega
          rw [hv1, pow_one]
        rw [hprod_eq]
        exact (associated_iff_primary_eq.1 (associated_prod_gPrimeFactors e (isPrimary_ne_zero hep))).symm.trans
          (primary_eq_self hep)
      · intro T hT
        have hsub := Finset.mem_powerset.1 hT
        have hne : (∏ p ∈ T, p) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun p hp => (mem_gPrimeFactors.1 (hS_sub (hsub hp))).2.1.2.ne_zero
        have hpf : gPrimeFactors (primary (∏ p ∈ T, p)) = T := by
          ext p; rw [gPrimeFactors_primary]
          constructor
          · intro hp
            have hpp := (mem_gPrimeFactors.1 hp).2.1
            have hv := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hS_sub (hsub hq))).2.1) hpp
            have hpos : 0 < gVal (∏ q ∈ T, q) p := (gVal_pos_iff hne hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
            rw [hv] at hpos; by_contra hnot; simp [hnot] at hpos
          · intro hp
            exact mem_gPrimeFactors.2 ⟨hne, (mem_gPrimeFactors.1 (hS_sub (hsub hp))).2.1,
              Finset.dvd_prod_of_mem _ hp⟩
        have hsq : gSquarefree (primary (∏ p ∈ T, p)) := by
          refine ⟨primary_ne_zero_iff.2 hne, fun p hp => ?_⟩
          have hpp := (mem_gPrimeFactors.1 hp).2.1
          rw [gVal_primary hne hpp.2,
            gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hS_sub (hsub hq))).2.1) hpp]
          split_ifs <;> omega
        have hmu : (gMu (primary (∏ p ∈ T, p)) : ℂ) = (-1 : ℂ) ^ T.card := by
          unfold gMu; rw [ite_eq_left ⟨isPrimary_primary hne, hsq⟩, hpf]; push_cast; rfl
        have hch : gCharEval χs (primary (∏ p ∈ T, p)) = ∏ p ∈ T, gCharEval χs p := by
          rw [isEvenChar_primary hχs_even]
          clear hpf hsq hmu hne hT hsub
          induction T using Finset.induction_on with
          | empty => simp [gCharEval_one]
          | @insert p U hpU ih => rw [Finset.prod_insert hpU, Finset.prod_insert hpU, gCharEval_mul, ih]
        have hpow : (gnorm (primary (∏ p ∈ T, p)) : ℂ) ^ (-s) = ∏ p ∈ T, (gnorm p : ℂ) ^ (-s) := by
          rw [gnorm_primary, gnorm_prod]
          clear hpf hsq hmu hch hne hT hsub
          induction T using Finset.induction_on with
          | empty => simp
          | @insert p U hpU ih =>
            rw [Finset.prod_insert hpU, Finset.prod_insert hpU, Nat.cast_mul,
              ← Complex.ofReal_natCast (gnorm p), ← Complex.ofReal_natCast (∏ q ∈ U, gnorm q),
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
              Complex.ofReal_natCast, Complex.ofReal_natCast, ih]
        rw [Finset.prod_mul_distrib, hmu, hch, hpow]; ring
    have hsum_all : ∑ e ∈ (gDivisors dS).filter gSquarefree, (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-s) =
        ∑ e ∈ gDivisors dS, (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-s) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => by by_cases h : gSquarefree e <;> simp [gMu, h]
    rw [← hsum_all, ← hsum_pow]
    refine Finset.sum_congr rfl fun T _ => by simp only [Finset.prod_const, one_pow, mul_one]
  -- Identify convolution a ⍟ gDirCoeff χs = gDirCoeff χ
  let a : ℕ → ℂ := fun n =>
    ∑ e ∈ (gDivisors dS).filter (fun e => gnorm e = n), (gMu e : ℂ) * gCharEval χs e
  have ha_fin : a =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (gnorm dS)] with n hn
    refine Finset.sum_eq_zero fun e he => ?_
    exfalso
    have hle := gnorm_le_of_dvd hdS_ne (mem_gDivisors.1 (Finset.mem_filter.1 he).1).2.2
    have heq := (Finset.mem_filter.1 he).2; omega
  have ha_summ : LSeriesSummable a s := (LSeriesSummable_congr' s ha_fin).2 LSeriesSummable_zero
  have ha_LSeries : LSeries a s = gFiniteEuler S (gCharEval χs) s := by
    rw [heuler_sum]
    have hsupp : ∀ n, n ∉ Finset.Icc 1 (gnorm dS) → LSeries.term a s n = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · rw [LSeries.term_of_ne_zero hn0]
        have hgt : gnorm dS < n := by simp only [Finset.mem_Icc, not_and, not_le] at hn; exact hn (Nat.pos_of_ne_zero hn0)
        have ha0 : a n = 0 := Finset.sum_eq_zero fun e he => by
          exfalso; have := gnorm_le_of_dvd hdS_ne (mem_gDivisors.1 (Finset.mem_filter.1 he).1).2.2
          have := (Finset.mem_filter.1 he).2; omega
        simp [ha0]
    rw [LSeries, tsum_eq_sum hsupp]
    have hrew : ∑ n ∈ Finset.Icc 1 (gnorm dS), LSeries.term a s n =
        ∑ n ∈ Finset.Icc 1 (gnorm dS),
          ∑ e ∈ (gDivisors dS).filter (fun e => gnorm e = n), (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-s) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
      rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
      dsimp [a]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
    rw [hrew]
    refine Finset.sum_fiberwise_of_maps_to (fun e he => ?_) _
    have hed := mem_gDivisors.1 he
    exact Finset.mem_Icc.2 ⟨(gnorm_pos_iff e).2 (isPrimary_ne_zero hed.2.1), gnorm_le_of_dvd hdS_ne hed.2.2⟩
  have hconv : LSeries.convolution a (gDirCoeff χs) = gDirCoeff χ := by
    funext n
    have ha_eq : ∀ k, a k =
        ∑ x ∈ gPrimaryNormSet k, (if x ∈ gDivisors dS then (gMu x : ℂ) * gCharEval χs x else 0) := by
      intro k
      show ∑ x ∈ (gDivisors dS).filter (fun e => gnorm e = k), (gMu x : ℂ) * gCharEval χs x = _
      rw [← Finset.sum_filter]; congr 1; ext x
      simp only [Finset.mem_filter, mem_gDivisors, mem_gPrimaryNormSet]
      exact ⟨fun ⟨⟨_, hp, hdvd⟩, hgn⟩ => ⟨⟨hp, hgn⟩, ⟨hdS_ne, hp, hdvd⟩⟩,
             fun ⟨⟨hp, hgn⟩, ⟨_, _, hdvd⟩⟩ => ⟨⟨hdS_ne, hp, hdvd⟩, hgn⟩⟩
    have hcf : LSeries.convolution a (gDirCoeff χs) =
        LSeries.convolution
          (fun k => ∑ x ∈ gPrimaryNormSet k, (if x ∈ gDivisors dS then (gMu x : ℂ) * gCharEval χs x else 0))
          (fun k => ∑ y ∈ gPrimaryNormSet k, gCharEval χs y) := by
      funext k; simp only [LSeries.convolution_def, ha_eq, gDirCoeff]
    rw [hcf, gPrimaryNormSet_conv]
    unfold gDirCoeff
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, _⟩
    have hrew : ∑ e ∈ gDivisors z,
          (if e ∈ gDivisors dS then (gMu e : ℂ) * gCharEval χs e else 0) *
            gCharEval χs (primary (z / e)) =
        gCharEval χs z * ∑ e ∈ (gDivisors z).filter (fun e => e ∈ gDivisors dS), (gMu e : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e hde => ?_
      by_cases hedS : e ∈ gDivisors dS
      · rw [ite_eq_left hedS, ite_eq_left hedS]
        have hmul : gCharEval χs e * gCharEval χs (primary (z / e)) = gCharEval χs z := by
          rw [← gCharEval_mul, ← isEvenChar_primary hχs_even, primary_mul_cofactor hde, primary_eq_self hzp]
        calc ((gMu e : ℂ) * gCharEval χs e) * gCharEval χs (primary (z / e))
            = (gCharEval χs e * gCharEval χs (primary (z / e))) * (gMu e : ℂ) := by ring
          _ = gCharEval χs z * (gMu e : ℂ) := by rw [hmul]
      · simp [hedS]
    rw [hrew]
    have hgcd_ne : EuclideanDomain.gcd z dS ≠ 0 := fun h0 =>
      hdS_ne (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_right z dS))
    have hfilt : (gDivisors z).filter (fun e => e ∈ gDivisors dS) = gDivisors (EuclideanDomain.gcd z dS) := by
      ext e; simp only [Finset.mem_filter, mem_gDivisors]
      exact ⟨fun ⟨⟨_, hep, hez⟩, ⟨_, _, hed⟩⟩ => ⟨hgcd_ne, hep, EuclideanDomain.dvd_gcd hez hed⟩,
             fun ⟨_, hep, heg⟩ => ⟨⟨isPrimary_ne_zero hzp, hep, dvd_trans heg (EuclideanDomain.gcd_dvd_left z dS)⟩,
               ⟨hdS_ne, hep, dvd_trans heg (EuclideanDomain.gcd_dvd_right z dS)⟩⟩⟩
    rw [hfilt]
    have hmuC : ∑ e ∈ gDivisors (EuclideanDomain.gcd z dS), (gMu e : ℂ) =
        if IsUnit (EuclideanDomain.gcd z dS) then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ℂ) (sum_gDivisors_gMu hgcd_ne); simpa using this
    rw [hmuC]
    have hcop_iff : IsUnit (EuclideanDomain.gcd z dS) ↔ IsCoprime z dS := by
      constructor
      · intro hu
        have hbez := EuclideanDomain.gcd_eq_gcd_ab z dS
        rcases hu with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA z dS * u.inv, EuclideanDomain.gcdB z dS * u.inv, ?_⟩
        calc EuclideanDomain.gcdA z dS * u.inv * z + EuclideanDomain.gcdB z dS * u.inv * dS
            = (z * EuclideanDomain.gcdA z dS + dS * EuclideanDomain.gcdB z dS) * u.inv := by ring
          _ = u.val * u.inv := by rw [← hbez, hu]
          _ = 1 := u.val_inv
      · rintro ⟨x, y, hxy⟩
        exact isUnit_of_dvd_one ⟨x * (z / EuclideanDomain.gcd z dS) + y * (dS / EuclideanDomain.gcd z dS), by
          have hz1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_left z dS)
          have hd1 := EuclideanDomain.mul_div_cancel' hgcd_ne (EuclideanDomain.gcd_dvd_right z dS)
          calc 1 = x * z + y * dS := hxy.symm
            _ = x * (EuclideanDomain.gcd z dS * (z / EuclideanDomain.gcd z dS)) +
                y * (EuclideanDomain.gcd z dS * (dS / EuclideanDomain.gcd z dS)) := by rw [hz1, hd1]
            _ = EuclideanDomain.gcd z dS * (x * (z / EuclideanDomain.gcd z dS) +
                y * (dS / EuclideanDomain.gcd z dS)) := by ring⟩
    by_cases hcop : IsCoprime z d
    · have hcopS : IsCoprime z dS := by
        rcases hdS_dvd_d with ⟨t, ht⟩
        rcases hcop with ⟨u, v, huv⟩
        exact ⟨u, v * t, by rw [ht] at huv; linear_combination huv⟩
      rw [ite_eq_left (hcop_iff.2 hcopS), mul_one, ← gPrimitiveChar_eval_of_isCoprime hd χ hcop]
    · rw [gCharEval_eq_zero_of_not_isCoprime _ hcop]
      by_cases hcopc : IsCoprime z c
      · have hncopS : ¬ IsCoprime z dS := by
          intro hcopS
          apply hcop
          rw [← gCoprime_iff_isCoprime (isPrimary_ne_zero hzp) hd]
          refine ⟨isPrimary_ne_zero hzp, hd, Finset.disjoint_left.2 fun p hpz hpd => ?_⟩
          by_cases hpc : p ∣ c
          · have hgc := (gCoprime_iff_isCoprime (isPrimary_ne_zero hzp) hc_ne).2 hcopc
            exact Finset.disjoint_left.1 hgc.2.2 hpz
              (mem_gPrimeFactors.2 ⟨hc_ne, (mem_gPrimeFactors.1 hpd).2.1, hpc⟩)
          · have hpS : p ∈ gPrimeFactors dS := by rw [hdS_pf]; exact Finset.mem_filter.2 ⟨hpd, hpc⟩
            have hgc := (gCoprime_iff_isCoprime (isPrimary_ne_zero hzp) hdS_ne).2 hcopS
            exact Finset.disjoint_left.1 hgc.2.2 hpz hpS
        rw [ite_eq_right (fun hu => hncopS (hcop_iff.1 hu)), mul_zero]
      · rw [gCharEval_eq_zero_of_not_isCoprime _ hcopc, zero_mul]
  rw [← hconv, LSeries_convolution' ha_summ (LSeriesSummable_gDirCoeff hc_ne χs hs), ha_LSeries]

/-! ### Part 4: `holoRiesz` Bounds for All Three Regimes and Unified `gMu` Siegel–Walfisz -/

private lemma gGrossen_invRiesz_bound_nonzero (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → ∀ k : ℤ, k ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (holoRiesz (fun s => (gGrossenLFunction χ k s)⁻¹)) ((σ : ℂ) + I * t)‖ ≤
          D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith
  obtain ⟨c, hc, hl⟩ := gGrossenLFunction_strip_lower hε hε1
  obtain ⟨K0, hK0, hb⟩ := deriv_gGrossenLFunction_norm_small_power (ε := ε / 4) (by linarith) (by linarith)
  let K : ℝ := K0 * (9 : ℝ) ^ (ε / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 8)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 2) / 4 := by
    have : rad ≤ ε / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hKrad : K * rad ≤ c / 2 := by
    calc K * rad ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 / c) / rad ^ n
  refine ⟨D, by dsimp [D]; positivity, fun d hd χ he k hk σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX1 : 1 ≤ X := by
    dsimp [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs])) (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hP0 : 0 < P := by linarith
  have hlow : c / P ≤ ‖gGrossenLFunction χ k ((σ : ℂ) + I * t)‖ := by
    have h := hl d hd χ he k hk σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h
    simpa only [P, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hder : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gGrossenLFunction χ k) w‖ ≤ K * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have h := hb d hd χ he k (Or.inr hk) w (by linarith)
    rw [show 2 * (ε / 4) = ε / 2 by ring] at h
    have hbase : (((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖w‖ + 2) ^ 2 ≤ 9 * X ^ 2 := by
      have h1 : ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs, Nat.cast_nonneg (α := ℝ) (gnorm d)]
      have h2 := mul_le_mul h1 hnorm (by positivity) (by positivity)
      have hsq := pow_le_pow_left₀ (by positivity) h2 2
      dsimp [X]; linarith
    calc ‖deriv (gGrossenLFunction χ k) w‖
        ≤ K0 * (9 * X ^ 2) ^ (ε / 2) :=
          h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by positivity)) hK0.le)
      _ = K * (X ^ 2) ^ (ε / 2) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp [K]; ring
      _ = K * P := by rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le]; dsimp [P]; congr 2; push_cast; ring
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (gGrossenLFunction χ k) w := fun w hw => by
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
  have hinv_an : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (fun s => (gGrossenLFunction χ k s)⁻¹) w := fun w hw =>
    (han w hw).inv (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hball_lo w hw)))
  have hinv_bd : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖(gGrossenLFunction χ k w)⁻¹‖ ≤ (2 / c) * P := fun w hw => by
    rw [norm_inv]
    have h := inv_anti₀ (by positivity : 0 < c / (2 * P)) (hball_lo w hw)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hh := holoRiesz_iteratedDeriv_bound n hr_pos hr1 (by positivity) (by simpa using hσ) hinv_an hinv_bd
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  have hPpow : P ^ (2 * n + 1) ≤ X ^ (1 / 2 : ℝ) := by
    have hle : P ^ (2 * n + 1) ≤ P ^ (2 * n + 2) := pow_le_pow_right₀ hP1 (by omega)
    have heq : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
      dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le]
      congr 1; dsimp [ε]; push_cast; field_simp; ring
    exact hle.trans_eq heq
  have hr_pow : (rad / P ^ 2) ^ n = rad ^ n / P ^ (2 * n) := by rw [div_pow, ← pow_mul]
  have hstep : (n.factorial : ℝ) * (16 * ((2 / c) * P) / (|t| + 2) ^ 2) / (rad / P ^ 2) ^ n =
      D * P ^ (2 * n + 1) / (|t| + 2) ^ 2 := by
    rw [hr_pow, pow_succ]; dsimp [D]; field_simp [hrad.ne', hc.ne', hP0.ne']; ring
  rw [hstep] at hh
  refine hh.trans ?_
  calc D * P ^ (2 * n + 1) / (|t| + 2) ^ 2
      ≤ D * X ^ (1 / 2 : ℝ) / (|t| + 2) ^ 2 := by gcongr
    _ = D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
        dsimp [X]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
        have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
        field_simp; rw [← ht]; ring

private lemma gZeroFreq_nonprincipal_invRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt) (hd : d ≠ 0) (χ : GaussianChar d),
      IsEvenChar χ → χ ≠ 1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        let c := gConductor hd χ
        let χs := gPrimitiveChar hd χ
        let S := (gPrimeFactors d).filter (fun p => ¬ p ∣ c)
        ‖iteratedDeriv n (holoRiesz (fun s => (gFiniteEuler S (gCharEval χs) s * gLFunction χs s)⁻¹))
            ((σ : ℂ) + I * t)‖ ≤
          D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith
  obtain ⟨c0, hc0, hl⟩ := gLFunction_strip_lower (ε := ε / 2) (by linarith) (by linarith)
  obtain ⟨K0, hK0, hb⟩ := deriv_gLFunction_norm_small_power (ε := ε / 8) (by linarith) (by linarith)
  obtain ⟨Ce, hCe, heul⟩ := norm_gFiniteEuler_inv_le_rpow (ε := ε / 2) (by linarith)
  let K : ℝ := K0 * (9 : ℝ) ^ (ε / 4)
  have hK : 0 < K := by dsimp [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 16)) (c0 / (2 * K))
  have hrad : 0 < rad := by dsimp [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 4) / 4 := by
    have : rad ≤ ε / 16 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hKrad : K * rad ≤ c0 / 2 := by
    calc K * rad ≤ K * (c0 / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c0 / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 * Ce / c0) / rad ^ n
  refine ⟨D, by dsimp [D]; positivity, fun d hd χ he hχ σ t hσ hσ2 => ?_⟩
  dsimp only
  let c := gConductor hd χ
  let χs := gPrimitiveChar hd χ
  let S := (gPrimeFactors d).filter (fun p => ¬ p ∣ c)
  have hc_prim : GaussianChen.IsPrimary c := gConductor_isPrimary hd χ
  have hc_ne : c ≠ 0 := isPrimary_ne_zero hc_prim
  have hc_le : (gnorm c : ℝ) ≤ (gnorm d : ℝ) := by
    exact_mod_cast gnorm_le_of_dvd hd (gConductor_dvd hd χ)
  have hχs_prim : gIsPrimitive χs := gPrimitiveChar_isPrimitive hd χ
  have hχs_even : IsEvenChar χs := gPrimitiveChar_isEven hd he
  have hχs_ne1 : χs ≠ 1 := fun h1 => hχ (by
    change gPrimitiveChar hd χ = 1 at h1
    rw [eq_gChangeLevel_gPrimitiveChar hd χ, h1, gChangeLevel_one])
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 2)
  have hX1 : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hP0 : 0 < P := by linarith
  have hlow : c0 / P ≤ ‖gLFunction χs ((σ : ℂ) + I * t)‖ := by
    have h := hl c hc_prim χs hχs_prim hχs_even hχs_ne1 σ t hσ hσ2
    have hXc : ((gnorm c : ℝ) + 2) * (|t| + 2) ≤ X := by dsimp [X]; nlinarith [abs_nonneg t]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hXc (show -(ε / 2) ≤ 0 by linarith)
    calc c0 / P = c0 * X ^ (-(ε / 2)) := by dsimp [P]; rw [Real.rpow_neg hX0.le, div_eq_mul_inv]
      _ ≤ c0 * (((gnorm c : ℝ) + 2) * (|t| + 2)) ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left hpow hc0.le
      _ ≤ ‖gLFunction χs ((σ : ℂ) + I * t)‖ := h
  have hder : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gLFunction χs) w‖ ≤ K * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have h := hb c hc_ne χs hχs_even hχs_ne1 w (by linarith)
    rw [show 2 * (ε / 8) = ε / 4 by ring] at h
    have hsq : (gnorm c : ℝ) * (‖w‖ + 2) ^ 2 ≤ 9 * (((gnorm d : ℝ) + 2) * (|t| + 2) ^ 2) := by
      have h1 : (‖w‖ + 2) ^ 2 ≤ 9 * (|t| + 2) ^ 2 := by nlinarith [hnorm, norm_nonneg w, abs_nonneg t]
      have h2 : (gnorm c : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith
      nlinarith [mul_le_mul h2 h1 (by positivity) (by positivity)]
    have hd2 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
    calc ‖deriv (gLFunction χs) w‖
        ≤ K0 * (9 * (((gnorm d : ℝ) + 2) * (|t| + 2) ^ 2)) ^ (ε / 4) :=
          h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le)
      _ = K * (((gnorm d : ℝ) + 2) ^ (ε / 4) * ((|t| + 2) ^ 2) ^ (ε / 4)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
          dsimp [K]; ring
      _ = K * (((gnorm d : ℝ) + 2) ^ (ε / 4) * (|t| + 2) ^ (ε / 2)) := by
          rw [← Real.rpow_natCast (|t| + 2) 2, ← Real.rpow_mul (by positivity)]; congr 3; push_cast; ring
      _ ≤ K * (((gnorm d : ℝ) + 2) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) := by
          have hd_mono : ((gnorm d : ℝ) + 2) ^ (ε / 4) ≤ ((gnorm d : ℝ) + 2) ^ (ε / 2) :=
            Real.rpow_le_rpow_of_exponent_le hd2 (by linarith)
          gcongr
      _ = K * P := by rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hanL : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2), AnalyticAt ℂ (gLFunction χs) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    exact gLFunction_analyticAt hc_ne hχs_even hχs_ne1 (by linarith)
  have hball_lo : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      c0 / (2 * P) ≤ ‖gLFunction χs w‖ := by
    intro w hw
    have hd_lip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hanL z hz).differentiableAt)
      hder (convex_closedBall _ _) hw (Metric.mem_closedBall_self (by positivity))
    have hdist : ‖((σ : ℂ) + I * t) - w‖ ≤ rad / P ^ 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hsub_bd : ‖gLFunction χs ((σ : ℂ) + I * t) - gLFunction χs w‖ ≤ c0 / (2 * P) := by
      calc _ ≤ (K * P) * (rad / P ^ 2) := hd_lip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (K * rad) / P := by field_simp [hP0.ne']
        _ ≤ (c0 / 2) / P := div_le_div_of_nonneg_right hKrad hP0.le
        _ = c0 / (2 * P) := by ring
    have htri := norm_add_le (gLFunction χs ((σ : ℂ) + I * t) - gLFunction χs w) (gLFunction χs w)
    rw [sub_add_cancel] at htri
    have heq : c0 / P = 2 * (c0 / (2 * P)) := by ring
    linarith
  have hr_pos : 0 < rad / P ^ 2 := by positivity
  have hr1 : rad / P ^ 2 ≤ 1 / 4 := (div_le_self hrad.le (one_le_pow₀ hP1)).trans hrad1
  have hS_sub : S ⊆ gPrimeFactors d := Finset.filter_subset _ _
  have hS_prime : ∀ p ∈ S, Prime p := fun p hp => (mem_gPrimeFactors.1 (hS_sub hp)).2.1.2
  have hS_norm : ∀ p ∈ S, ‖gCharEval χs p‖ ≤ 1 := fun p _ => norm_gCharEval_le_one hc_ne χs p
  have hinv_an : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (fun s => (gFiniteEuler S (gCharEval χs) s * gLFunction χs s)⁻¹) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have hneE := gFiniteEuler_ne_zero S hS_prime (gCharEval χs) hS_norm (s := w) (by linarith)
    have hneL := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hball_lo w hw))
    exact ((gFiniteEuler_analyticAt S hS_prime (gCharEval χs)).mul (hanL w hw)).inv (mul_ne_zero hneE hneL)
  have hinv_bd : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖(gFiniteEuler S (gCharEval χs) w * gLFunction χs w)⁻¹‖ ≤ (2 * Ce / c0) * P ^ 2 := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    rw [mul_inv, norm_mul]
    have hE := heul d hd S hS_sub (gCharEval χs) hS_norm w (by linarith)
    have hdP : (gnorm d : ℝ) ^ (ε / 2) ≤ P :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp [X]; nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]) (by positivity)
    have hL : ‖(gLFunction χs w)⁻¹‖ ≤ (2 / c0) * P := by
      rw [norm_inv]
      have h := inv_anti₀ (by positivity : 0 < c0 / (2 * P)) (hball_lo w hw)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    calc ‖(gFiniteEuler S (gCharEval χs) w)⁻¹‖ * ‖(gLFunction χs w)⁻¹‖
        ≤ (Ce * P) * ((2 / c0) * P) :=
          mul_le_mul (hE.trans (mul_le_mul_of_nonneg_left hdP hCe.le)) hL (norm_nonneg _) (by positivity)
      _ = (2 * Ce / c0) * P ^ 2 := by ring
  have hh := holoRiesz_iteratedDeriv_bound n hr_pos hr1 (by positivity) (by simpa using hσ) hinv_an hinv_bd
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  have hr_pow : (rad / P ^ 2) ^ n = rad ^ n / P ^ (2 * n) := by rw [div_pow, ← pow_mul]
  have hstep : (n.factorial : ℝ) * (16 * ((2 * Ce / c0) * P ^ 2) / (|t| + 2) ^ 2) / (rad / P ^ 2) ^ n =
      D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 := by
    rw [hr_pow, pow_add]; dsimp [D]; field_simp [hrad.ne', hc0.ne', hP0.ne']; ring
  rw [hstep] at hh
  have hPpow : P ^ (2 * n + 2) ≤ X ^ (1 / 2 : ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    dsimp [ε]; push_cast; field_simp; linarith
  refine hh.trans ?_
  calc D * P ^ (2 * n + 2) / (|t| + 2) ^ 2
      ≤ D * X ^ (1 / 2 : ℝ) / (|t| + 2) ^ 2 := by gcongr
    _ = D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
        dsimp [X]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
        have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
        field_simp; rw [← ht]; ring

/-- Analytic inverse of `L_G(s, 1_d)` on `Re(s) ≥ 1`:
`(s - 1) * (gEulerFactor d s)⁻¹ * (poleRemovedL 1 s)⁻¹ * (chi4.LFunction s)⁻¹`. -/
def gPrincipalInv (d : GaussianInt) (s : ℂ) : ℂ :=
  (s - 1) * (gEulerFactor d s)⁻¹ *
    (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s)⁻¹ * (chi4.LFunction s)⁻¹

lemma gPrincipalInv_eq_inv_LSeries {d : GaussianInt} (hd : d ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    gPrincipalInv d s = (LSeries (gDirCoeff (1 : GaussianChar d)) s)⁻¹ := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
  rw [LSeries_gDirCoeff_one_eq_eulerFactor_mul_gZeta hd hs, gZeta]
  unfold gPrincipalInv
  have hpr : OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s := by
    unfold OAI.LargePrimeGaps.poleRemovedL
    rw [ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    simp [DirichletCharacter.LFunctionTrivChar]
  rw [hpr, mul_inv, mul_inv, mul_inv]
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  field_simp [hs1ne]

lemma gPrincipalInv_analyticAt {d : GaussianInt} (hd : d ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (gPrincipalInv d) s := by
  unfold gPrincipalInv
  have hE_eq : gEulerFactor d = gFiniteEuler (gPrimeFactors d) (fun _ => 1) := by
    ext z; simp [gEulerFactor, gFiniteEuler]
  have hEp : ∀ p ∈ gPrimeFactors d, Prime p := fun p hp => (mem_gPrimeFactors.1 hp).2.1.2
  have hEan : AnalyticAt ℂ (gEulerFactor d) s := hE_eq ▸ gFiniteEuler_analyticAt _ hEp (fun _ => 1)
  have hEne : gEulerFactor d s ≠ 0 :=
    hE_eq ▸ gFiniteEuler_ne_zero _ hEp (fun _ => 1) (fun _ _ => by simp) (by linarith)
  have hPan := (OAI.LargePrimeGaps.poleRemovedL_differentiable (1 : DirichletCharacter ℂ 1)).analyticAt s
  have hPne := OAI.LargePrimeGaps.poleRemovedL_ne_zero (1 : DirichletCharacter ℂ 1) hs
  have hCan := (DirichletCharacter.differentiable_LFunction chi4_ne_one).analyticAt s
  have hCne := DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) hs
  exact (((analyticAt_id.sub analyticAt_const).mul (hEan.inv hEne)).mul (hPan.inv hPne)).mul (hCan.inv hCne)

private lemma gPrincipal_invRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (holoRiesz (gPrincipalInv d)) ((σ : ℂ) + I * t)‖ ≤
        D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (6 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith
  obtain ⟨c1, hc1, hl1⟩ := OAI.LargePrimeGaps.principal_strip_lower hε hε1
  obtain ⟨K1₀, hK1₀, hb1⟩ := OAI.LargePrimeGaps.principal_deriv_growth hε hε1
  obtain ⟨c4, hc4, hl4⟩ := OAI.LargePrimeGaps.nonprincipal_strip_lower hε hε1
  obtain ⟨K4₀, hK4₀, hb4⟩ := OAI.LargePrimeGaps.LFunction_deriv_norm_small_power (ε := ε / 2)
    (by linarith) (by linarith)
  obtain ⟨Ce, hCe, heul⟩ := norm_gFiniteEuler_inv_le_rpow (ε := ε) hε
  let K1 : ℝ := 3 * K1₀ * (3 : ℝ) ^ ε
  let K4 : ℝ := K4₀ * (18 : ℝ) ^ ε
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hK4 : 0 < K4 := by dsimp [K4]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 4)) (min (c1 / (2 * K1)) (c4 / (12 * K4)))
  have hrad : 0 < rad := by dsimp [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hK1rad : K1 * rad ≤ c1 / 2 := by
    have h : rad ≤ c1 / (2 * K1) := (min_le_right _ _).trans (min_le_left _ _)
    calc K1 * rad ≤ K1 * (c1 / (2 * K1)) := mul_le_mul_of_nonneg_left h hK1.le
      _ = c1 / 2 := by field_simp [hK1.ne']
  have hK4rad : K4 * rad ≤ c4 / (2 * (6 : ℝ) ^ ε) := by
    have h : rad ≤ c4 / (12 * K4) := (min_le_right _ _).trans (min_le_right _ _)
    have h6le : (6 : ℝ) ^ ε ≤ 6 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hε1
    calc K4 * rad ≤ K4 * (c4 / (12 * K4)) := mul_le_mul_of_nonneg_left h hK4.le
      _ = c4 / 12 := by field_simp [hK4.ne']
      _ ≤ c4 / (2 * (6 : ℝ) ^ ε) := div_le_div_of_nonneg_left hc4.le (by positivity) (by linarith)
  let Mconst : ℝ := 3 * Ce * (2 / c1) * (2 * (6 : ℝ) ^ ε / c4)
  let D : ℝ := (n.factorial : ℝ) * (16 * Mconst) / rad ^ n
  refine ⟨D, by dsimp [D, Mconst]; positivity, fun d hd σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX1 : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hP0 : 0 < P := by linarith
  have htP : (|t| + 2) ^ ε ≤ P :=
    Real.rpow_le_rpow (by positivity) (by dsimp [X]; nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]) hε.le
  have hdP : (gnorm d : ℝ) ^ ε ≤ P :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp [X]; nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), abs_nonneg t]) hε.le
  have hP1_lo : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      c1 * (|t| + 2) / (2 * P) ≤ ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖ := by
    intro w hw
    have hl := hl1 σ t hσ hσ2
    have hlow : c1 * (|t| + 2) / P ≤ ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + I * t)‖ :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) htP).trans hl
    have hder : ∀ z ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
        ‖deriv (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) z‖ ≤ K1 * (|t| + 2) * P := by
      intro z hz
      obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hz
      calc ‖deriv (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) z‖
          ≤ K1₀ * (‖z‖ + 2) * (‖z‖ + 2) ^ ε := hb1 z hre
        _ ≤ K1₀ * (3 * (|t| + 2)) * (3 * (|t| + 2)) ^ ε := by gcongr
        _ = K1 * (|t| + 2) * (|t| + 2) ^ ε := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp [K1]; ring
        _ ≤ K1 * (|t| + 2) * P := by gcongr
    have hd_lip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (OAI.LargePrimeGaps.poleRemovedL_differentiable _).differentiableAt)
      hder (convex_closedBall _ _) hw (Metric.mem_closedBall_self (by positivity))
    have hdist : ‖((σ : ℂ) + I * t) - w‖ ≤ rad / P ^ 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hsub : ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + I * t) -
        OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖ ≤ c1 * (|t| + 2) / (2 * P) := by
      calc _ ≤ (K1 * (|t| + 2) * P) * (rad / P ^ 2) := hd_lip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (K1 * rad) * (|t| + 2) / P := by field_simp [hP0.ne']
        _ ≤ (c1 / 2) * (|t| + 2) / P := by gcongr
        _ = c1 * (|t| + 2) / (2 * P) := by ring
    have htri := norm_add_le
      (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + I * t) -
        OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w)
      (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w)
    rw [sub_add_cancel] at htri
    have heq : c1 * (|t| + 2) / P = 2 * (c1 * (|t| + 2) / (2 * P)) := by ring
    linarith
  have hC4_lo : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      c4 / (2 * (6 : ℝ) ^ ε * P) ≤ ‖chi4.LFunction w‖ := by
    intro w hw
    have hl := hl4 4 chi4 chi4_isPrimitive chi4_ne_one σ t hσ hσ2
    have h6 : (((4 : ℕ) : ℝ) + 2) * (|t| + 2) = 6 * (|t| + 2) := by norm_num
    rw [h6, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) (by positivity)] at hl
    have hlow : c4 / ((6 : ℝ) ^ ε * P) ≤ ‖chi4.LFunction ((σ : ℂ) + I * t)‖ := by
      calc c4 / ((6 : ℝ) ^ ε * P)
          ≤ c4 / ((6 : ℝ) ^ ε * (|t| + 2) ^ ε) := div_le_div_of_nonneg_left hc4.le (by positivity) (by gcongr)
        _ = c4 * ((6 : ℝ) ^ ε * (|t| + 2) ^ ε)⁻¹ := div_eq_mul_inv _ _
        _ ≤ ‖chi4.LFunction ((σ : ℂ) + I * t)‖ := hl
    have hder : ∀ z ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
        ‖deriv chi4.LFunction z‖ ≤ K4 * P := by
      intro z hz
      obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hz
      have h := hb4 4 chi4 chi4_ne_one z (by linarith)
      rw [show 2 * (ε / 2) = ε by ring, show ((4 : ℕ) : ℝ) + 2 = 6 by norm_num] at h
      calc ‖deriv chi4.LFunction z‖
          ≤ K4₀ * (6 * (3 * (|t| + 2))) ^ ε :=
            h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hε.le) hK4₀.le)
        _ = K4 * (|t| + 2) ^ ε := by rw [show 6 * (3 * (|t| + 2)) = 18 * (|t| + 2) by ring,
            Real.mul_rpow (by norm_num) (by positivity)]; dsimp [K4]; ring
        _ ≤ K4 * P := mul_le_mul_of_nonneg_left htP hK4.le
    have hd_lip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (DirichletCharacter.differentiable_LFunction chi4_ne_one).differentiableAt)
      hder (convex_closedBall _ _) hw (Metric.mem_closedBall_self (by positivity))
    have hdist : ‖((σ : ℂ) + I * t) - w‖ ≤ rad / P ^ 2 := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hsub : ‖chi4.LFunction ((σ : ℂ) + I * t) - chi4.LFunction w‖ ≤ c4 / (2 * (6 : ℝ) ^ ε * P) := by
      calc _ ≤ (K4 * P) * (rad / P ^ 2) := hd_lip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (K4 * rad) / P := by field_simp [hP0.ne']
        _ ≤ (c4 / (2 * (6 : ℝ) ^ ε)) / P := div_le_div_of_nonneg_right hK4rad hP0.le
        _ = c4 / (2 * (6 : ℝ) ^ ε * P) := by ring
    have htri := norm_add_le (chi4.LFunction ((σ : ℂ) + I * t) - chi4.LFunction w) (chi4.LFunction w)
    rw [sub_add_cancel] at htri
    have heq : c4 / ((6 : ℝ) ^ ε * P) = 2 * (c4 / (2 * (6 : ℝ) ^ ε * P)) := by ring
    linarith
  have hr_pos : 0 < rad / P ^ 2 := by positivity
  have hr1 : rad / P ^ 2 ≤ 1 / 4 := (div_le_self hrad.le (one_le_pow₀ hP1)).trans hrad1
  have hE_eq : gEulerFactor d = gFiniteEuler (gPrimeFactors d) (fun _ => 1) := by
    ext z; simp [gEulerFactor, gFiniteEuler]
  have hEp : ∀ p ∈ gPrimeFactors d, Prime p := fun p hp => (mem_gPrimeFactors.1 hp).2.1.2
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2), AnalyticAt ℂ (gPrincipalInv d) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    unfold gPrincipalInv
    have hEan : AnalyticAt ℂ (gEulerFactor d) w := hE_eq ▸ gFiniteEuler_analyticAt _ hEp (fun _ => 1)
    have hEne : gEulerFactor d w ≠ 0 :=
      hE_eq ▸ gFiniteEuler_ne_zero _ hEp (fun _ => 1) (fun _ _ => by simp) (by linarith)
    have hPan := (OAI.LargePrimeGaps.poleRemovedL_differentiable (1 : DirichletCharacter ℂ 1)).analyticAt w
    have hPne := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hP1_lo w hw))
    have hCan := (DirichletCharacter.differentiable_LFunction chi4_ne_one).analyticAt w
    have hCne := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hC4_lo w hw))
    exact (((analyticAt_id.sub analyticAt_const).mul (hEan.inv hEne)).mul (hPan.inv hPne)).mul (hCan.inv hCne)
  have hbd : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖gPrincipalInv d w‖ ≤ Mconst * P ^ 3 := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    unfold gPrincipalInv
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv]
    have hw1 : ‖w - 1‖ ≤ 3 * (|t| + 2) := by
      have := norm_sub_le w 1; rw [norm_one] at this; linarith
    have hE : (‖gEulerFactor d w‖)⁻¹ ≤ Ce * P := by
      have h1 := heul d hd (gPrimeFactors d) Subset.rfl (fun _ => 1) (fun _ _ => by simp) w (by linarith)
      rw [← hE_eq, norm_inv] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hdP hCe.le)
    have hP1i : (‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖)⁻¹ ≤
        (2 / c1) * P / (|t| + 2) := by
      have h := inv_anti₀ (by positivity : 0 < c1 * (|t| + 2) / (2 * P)) (hP1_lo w hw)
      refine h.trans_eq ?_; field_simp [hc1.ne', hP0.ne', (show (0 : ℝ) < |t| + 2 by positivity).ne']
    have hC4i : (‖chi4.LFunction w‖)⁻¹ ≤ (2 * (6 : ℝ) ^ ε / c4) * P := by
      have h := inv_anti₀ (by positivity : 0 < c4 / (2 * (6 : ℝ) ^ ε * P)) (hC4_lo w hw)
      refine h.trans_eq ?_; field_simp [hc4.ne', hP0.ne']
    have h12 : ‖w - 1‖ * (‖gEulerFactor d w‖)⁻¹ ≤ (3 * (|t| + 2)) * (Ce * P) :=
      mul_le_mul hw1 hE (by positivity) (by positivity)
    have h123 : ‖w - 1‖ * (‖gEulerFactor d w‖)⁻¹ *
        (‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖)⁻¹ ≤
        (3 * (|t| + 2)) * (Ce * P) * ((2 / c1) * P / (|t| + 2)) :=
      mul_le_mul h12 hP1i (by positivity) (by positivity)
    have h1234 := mul_le_mul h123 hC4i (by positivity) (by positivity)
    refine h1234.trans_eq ?_
    have htne : |t| + 2 ≠ 0 := by positivity
    dsimp [Mconst]; field_simp [htne]
  have hh := holoRiesz_iteratedDeriv_bound n hr_pos hr1 (by positivity) (by simpa using hσ) han hbd
  simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  have hr_pow : (rad / P ^ 2) ^ n = rad ^ n / P ^ (2 * n) := by rw [div_pow, ← pow_mul]
  have hstep : (n.factorial : ℝ) * (16 * (Mconst * P ^ 3) / (|t| + 2) ^ 2) / (rad / P ^ 2) ^ n =
      D * P ^ (2 * n + 3) / (|t| + 2) ^ 2 := by
    rw [hr_pow, pow_add]; dsimp [D]; field_simp [hrad.ne', hP0.ne']
  rw [hstep] at hh
  have hPpow : P ^ (2 * n + 3) ≤ X ^ (1 / 2 : ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    dsimp [ε]; push_cast; field_simp; linarith
  refine hh.trans ?_
  calc D * P ^ (2 * n + 3) / (|t| + 2) ^ 2
      ≤ D * X ^ (1 / 2 : ℝ) / (|t| + 2) ^ 2 := by gcongr
    _ = D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
        dsimp [X]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
        have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
          rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
        field_simp; rw [← ht]; ring

/-- Unified weighted-sum bound for `gGrossenMuCoeff χ k` for ALL `(d, χ, k)`. -/
private lemma gGrossenMuWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → ∀ k : ℤ, ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) x‖ ≤
          D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  let n : ℕ := ⌈a⌉₊
  let D1 : ℕ → ℝ := fun m => Classical.choose (gGrossen_invRiesz_bound_nonzero m)
  have hD1 : ∀ m, 0 < D1 m := fun m => (Classical.choose_spec (gGrossen_invRiesz_bound_nonzero m)).1
  have hb1 : ∀ m, ∀ d : GaussianInt, d ≠ 0 → ∀ χ : GaussianChar d, IsEvenChar χ → ∀ k : ℤ, k ≠ 0 →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv m (holoRiesz (fun s => (gGrossenLFunction χ k s)⁻¹)) ((σ : ℂ) + I * t)‖ ≤
          D1 m * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) :=
    fun m => (Classical.choose_spec (gGrossen_invRiesz_bound_nonzero m)).2
  let D2 : ℕ → ℝ := fun m => Classical.choose (gZeroFreq_nonprincipal_invRiesz_bound m)
  have hD2 : ∀ m, 0 < D2 m := fun m => (Classical.choose_spec (gZeroFreq_nonprincipal_invRiesz_bound m)).1
  have hb2 := fun m => (Classical.choose_spec (gZeroFreq_nonprincipal_invRiesz_bound m)).2
  let D3 : ℕ → ℝ := fun m => Classical.choose (gPrincipal_invRiesz_bound m)
  have hD3 : ∀ m, 0 < D3 m := fun m => (Classical.choose_spec (gPrincipal_invRiesz_bound m)).1
  have hb3 := fun m => (Classical.choose_spec (gPrincipal_invRiesz_bound m)).2
  have hDmax : 0 < max (D1 n) (max (D2 n) (D3 n)) := lt_of_lt_of_le (hD1 n) (le_max_left _ _)
  let J : ℝ := |∫ t, OAI.LargePrimeGaps.decayMajorant t| + 1
  let D : ℝ := (2 * Real.pi) ^ n * max (D1 n) (max (D2 n) (D3 n)) * J * Real.exp 1
  have hDpos : 0 < D := by dsimp [D, J]; positivity
  refine ⟨D, hDpos, fun d hd χ he k x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  let σ : ℝ := 1 + 1 / Real.log x
  have hσ : 1 < σ := by dsimp [σ]; linarith [one_div_pos.2 hlog]
  have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith [(div_le_one hlog).2 hL]
  have hwp : OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) x =
      (x : ℂ) * OAI.LargePrimeGaps.rieszSum (gGrossenMuCoeff χ k) x :=
    OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0
  have hriesz_eq : ∀ g : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → g s = (LSeries (gGrossenDirCoeff χ k) s)⁻¹) →
      OAI.LargePrimeGaps.rieszSum (gGrossenMuCoeff χ k) x = mellinInv σ (holoRiesz g) (1 / x) := by
    intro g hg_eq
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (gGrossenMuCoeff χ k)
      (LSeriesSummable_gGrossenMuCoeff hd χ k (by simpa using hσ))]
    unfold mellinInv holoRiesz
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hre : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
    rw [LSeries_gGrossenMuCoeff_eq_inv hd he k hre, hg_eq _ hre]
  have hstep_from_mellin : ∀ g : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → g s = (LSeries (gGrossenDirCoeff χ k) s)⁻¹) →
      ‖mellinInv σ (holoRiesz g) (1 / x)‖ ≤
        ((2 * Real.pi) ^ n * max (D1 n) (max (D2 n) (D3 n)) * J) *
          (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n →
      ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) x‖ ≤
        D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
    intro g hg_eq hmell
    rw [hwp, hriesz_eq g hg_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    calc x * ‖mellinInv σ (holoRiesz g) (1 / x)‖
        ≤ x * (((2 * Real.pi) ^ n * max (D1 n) (max (D2 n) (D3 n)) * J) *
            (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n) :=
          mul_le_mul_of_nonneg_left hmell hx0.le
      _ = D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
          dsimp [D, σ]
          rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
      _ ≤ D * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
          have hn : a ≤ (n : ℝ) := Nat.le_ceil a
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)
  have hQ_mono : ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) ≤
      (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), Nat.cast_nonneg (α := ℝ) k.natAbs]
  by_cases hk : k ≠ 0
  · let g : ℂ → ℂ := fun s => (gGrossenLFunction χ k s)⁻¹
    refine hstep_from_mellin g (fun s hs => by dsimp [g]; rw [gGrossenLFunction_eq_LSeries hd k hs]) ?_
    have hgan : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s := fun s hs =>
      (gGrossenLFunction_analyticAt hd he (Or.inr hk) (by linarith)).inv
        (gGrossenLFunction_ne_zero_of_one_le_re hd he hk hs)
    have hm := holoRiesz_mellinInv_bound (g := g) (Q := (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ))
      (by positivity) hgan D1 hD1 (fun m σ' t' h1 h2 => hb1 m d hd χ he k hk σ' t' h1 h2) n hσ.le hσ2 hx
    refine hm.trans ?_
    have hDle : D1 n ≤ max (D1 n) (max (D2 n) (D3 n)) := le_max_left _ _
    dsimp [J]; gcongr
  · push Not at hk; subst hk
    have hdir0 : gGrossenDirCoeff χ 0 = gDirCoeff χ := by
      ext m; unfold gGrossenDirCoeff gDirCoeff
      refine Finset.sum_congr rfl fun z hz => by
        rw [gAngleChar_zero_freq (isPrimary_ne_zero (mem_gPrimaryNormSet.1 hz).1), mul_one]
    by_cases hχ : χ ≠ 1
    · let c := gConductor hd χ
      let χs := gPrimitiveChar hd χ
      let S := (gPrimeFactors d).filter (fun p => ¬ p ∣ c)
      have hc_prim : GaussianChen.IsPrimary c := gConductor_isPrimary hd χ
      have hc_ne : c ≠ 0 := isPrimary_ne_zero hc_prim
      have hχs_prim : gIsPrimitive χs := gPrimitiveChar_isPrimitive hd χ
      have hχs_even : IsEvenChar χs := gPrimitiveChar_isEven hd he
      have hχs_ne1 : χs ≠ 1 := fun h1 => hχ (by
        change gPrimitiveChar hd χ = 1 at h1
        rw [eq_gChangeLevel_gPrimitiveChar hd χ, h1, gChangeLevel_one])
      let g : ℂ → ℂ := fun s => (gFiniteEuler S (gCharEval χs) s * gLFunction χs s)⁻¹
      refine hstep_from_mellin g (fun s hs => by
        dsimp [g]; rw [hdir0, LSeries_gDirCoeff_eq_euler_mul_primitive hd he hs, gLFunction_eq_LSeries hc_ne hs]) ?_
      have hS_sub : S ⊆ gPrimeFactors d := Finset.filter_subset _ _
      have hS_prime : ∀ p ∈ S, Prime p := fun p hp => (mem_gPrimeFactors.1 (hS_sub hp)).2.1.2
      have hS_norm : ∀ p ∈ S, ‖gCharEval χs p‖ ≤ 1 := fun p _ => norm_gCharEval_le_one hc_ne χs p
      have hgan : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s := fun s hs =>
        ((gFiniteEuler_analyticAt S hS_prime (gCharEval χs)).mul
          (gLFunction_analyticAt hc_ne hχs_even hχs_ne1 (by linarith))).inv
          (mul_ne_zero (gFiniteEuler_ne_zero S hS_prime (gCharEval χs) hS_norm (s := s) (by linarith))
            (gLFunction_ne_zero_of_one_le_re hc_prim hχs_prim hχs_even hχs_ne1 hs))
      have hm := holoRiesz_mellinInv_bound (g := g) (Q := ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ))
        (by positivity) hgan D2 hD2 (fun m σ' t' h1 h2 => hb2 m d hd χ he hχ σ' t' h1 h2) n hσ.le hσ2 hx
      refine hm.trans ?_
      have hDle : D2 n ≤ max (D1 n) (max (D2 n) (D3 n)) := (le_max_left _ _).trans (le_max_right _ _)
      have hJ0 : 0 ≤ J := by dsimp [J]; positivity
      have hstep1 : (2 * Real.pi) ^ n * D2 n * J ≤ (2 * Real.pi) ^ n * max (D1 n) (max (D2 n) (D3 n)) * J := by
        gcongr
      have hstep2 : ((2 * Real.pi) ^ n * D2 n * J) * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) ≤
          ((2 * Real.pi) ^ n * max (D1 n) (max (D2 n) (D3 n)) * J) *
            (((gnorm d : ℝ) + 2) * (((0 : ℤ).natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) :=
        mul_le_mul hstep1 hQ_mono (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hstep2 (by positivity)) (by positivity)
    · push Not at hχ; subst hχ
      let g : ℂ → ℂ := gPrincipalInv d
      refine hstep_from_mellin g (fun s hs => by dsimp [g]; rw [hdir0, gPrincipalInv_eq_inv_LSeries hd hs]) ?_
      have hm := holoRiesz_mellinInv_bound (g := g) (Q := ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ))
        (by positivity) (fun s hs => gPrincipalInv_analyticAt hd hs) D3 hD3
        (fun m σ' t' h1 h2 => hb3 m d hd σ' t' h1 h2) n hσ.le hσ2 hx
      refine hm.trans ?_
      have hDle : D3 n ≤ max (D1 n) (max (D2 n) (D3 n)) := (le_max_right _ _).trans (le_max_right _ _)
      have hJ0 : 0 ≤ J := by dsimp [J]; positivity
      have hstep1 : (2 * Real.pi) ^ n * D3 n * J ≤ (2 * Real.pi) ^ n * max (D1 n) (max (D2 n) (D3 n)) * J := by
        gcongr
      have hstep2 : ((2 * Real.pi) ^ n * D3 n * J) * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) ≤
          ((2 * Real.pi) ^ n * max (D1 n) (max (D2 n) (D3 n)) * J) *
            (((gnorm d : ℝ) + 2) * (((0 : ℤ).natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ) :=
        mul_le_mul hstep1 hQ_mono (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hstep2 (by positivity)) (by positivity)

private lemma sum_gPrimaryBall_gMu_eq_sum_coeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (X : ℕ) :
    ∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z =
      ∑ n ∈ Finset.Ioc 0 X, gGrossenMuCoeff χ k n := by
  rw [sum_gPrimaryBall_eq_sum_norm X (fun z => (gMu z : ℂ) * gCharEval χ z * gAngleChar k z)]
  have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]; rfl

/-- **Gaussian Grossencharacter Möbius Siegel–Walfisz Theorem**:
for all `A, B > 0`, there exists `C > 0` such that for every `X ≥ 2`, every `d ≠ 0` with
`gnorm d ≤ (log X)^B`, every even `χ : GaussianChar d` (principal OR nonprincipal!),
and every `k : ℤ` with `|k| ≤ (log X)^B`:
`‖∑_{z ∈ gPrimaryBall X} gMu z * χ(z) * (z/‖z‖)^{4k}‖ ≤ C * X / (log X)^A`. -/
theorem gaussian_grossen_mu_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ (χ : GaussianChar d), IsEvenChar χ →
          ∀ (k : ℤ), (k.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
            ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨D, hD, hb⟩ := gGrossenMuWeighted_error_bound (B + 2 * A + 1)
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * A + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hev2 := eventually_ge_atTop (Real.exp 1)
  rw [Filter.eventually_atTop] at hev1 hev2
  obtain ⟨X1, hX1⟩ := hev1
  obtain ⟨X2, hX2⟩ := hev2
  let N0 : ℕ := max 3 (max ⌈X1⌉₊ ⌈X2⌉₊)
  let Csmall : ℝ := 20 * (Real.log (N0 : ℝ)) ^ A
  let Cbig : ℝ := 15 * D + 42
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX d hd hd_le χ he k hk_le
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z‖ ≤ 20 * (X : ℝ) := by
      calc ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖(gMu z : ℂ) * gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, norm_mul]
            have h1 : ‖(gMu z : ℂ)‖ ≤ 1 := by unfold gMu; split_ifs <;> simp
            have h2 := norm_gCharEval_le_one hd χ z
            have h3 := norm_gAngleChar_le_one k z
            have h12 : ‖(gMu z : ℂ)‖ * ‖gCharEval χ z‖ ≤ 1 :=
              (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
            exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty (by omega)
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hA.le
    calc ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z‖
        ≤ 20 * (X : ℝ) := htriv
      _ = (20 * (Real.log (X : ℝ)) ^ A) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos A).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by dsimp [Csmall]; gcongr
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by gcongr; exact le_max_left _ _
  · push Not at hsmall
    have hX_ge_X1 : X1 ≤ (X : ℝ) := by
      have h1 : (⌈X1⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_max_left _ _).trans (le_max_right 3 _)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith [Nat.le_ceil X1]
    have hX_ge_X2 : X2 ≤ (X : ℝ) := by
      have h1 : (⌈X2⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_max_right _ _).trans (le_max_right 3 _)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith [Nat.le_ceil X2]
    have hpow_rt : (Real.log (X : ℝ)) ^ (2 * A + 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hX1 (X : ℝ) hX_ge_X1
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) (hX2 (X : ℝ) hX_ge_X2)
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let K : ℝ := A + 1
    let a : ℝ := B + 2 * A + 1
    let Q : ℝ := (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ K
    have hx1 : 1 < x := by dsimp [x]; exact_mod_cast (by omega : 1 < X)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hpK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ K := Real.one_le_rpow hL1 (by dsimp [K]; linarith)
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith)
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hQ_le : Q ≤ 3 * L ^ B := by
      have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
      have h1 : (gnorm d : ℝ) + 2 ≤ 3 * L ^ B := by linarith
      have h2 : (k.natAbs : ℝ) + 2 ≤ 3 * L ^ B := by linarith
      have hprod : ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) ≤ (3 * L ^ B) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      dsimp [Q]; rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2))
          ≤ Real.sqrt ((3 * L ^ B) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = 3 * L ^ B := Real.sqrt_sq (by positivity)
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb d hd χ he k x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-a) := hb d hd χ he k (x + h) (by linarith) hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-a) := by
            refine mul_le_mul (by gcongr; linarith)
              (Real.rpow_le_rpow_of_nonpos hL0 hLy (by dsimp [a]; linarith)) (by positivity) (by positivity)
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have hu := gRepCount_prefix_unsmoothing (norm_gGrossenMuCoeff_le hd χ k) hx1.le hh0
    rw [Nat.floor_natCast] at hu
    rw [sum_gPrimaryBall_gMu_eq_sum_coeff χ k X]
    have herr : (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeff χ k) x‖) / h ≤ 15 * D * x * L ^ (-A) := by
      calc _ ≤ (5 * D * Q * x ^ 2 * L ^ (-a)) / h := by
            refine div_le_div_of_nonneg_right ?_ hh0.le; linarith [hEx, hEy]
        _ ≤ (5 * D * (3 * L ^ B) * x ^ 2 * L ^ (-a)) / h := by gcongr
        _ = 15 * D * x * (L ^ B * L ^ (-a) * L ^ K) := by
            dsimp [h]; field_simp [hXpos.ne', hpK.ne']; ring
        _ = 15 * D * x * L ^ (-A) := by
            rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 2; dsimp [a, K]; ring
    have htail : h + 10 * Real.sqrt (x + h) + 20 ≤ 42 * x * L ^ (-A) := by
      have hLA_rt : L ^ A ≤ x ^ (1 / 2 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A ≤ 2 * A + 2)).trans hpow_rt
      have hrt_le : Real.sqrt (x + h) ≤ 2 * x * L ^ (-A) := by
        have h1 : Real.sqrt (x + h) ≤ 2 * Real.sqrt x := by
          have : x + h ≤ 4 * x := by linarith
          calc Real.sqrt (x + h) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt this
            _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have h2 : Real.sqrt x ≤ x * L ^ (-A) := by
          rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)]
          calc Real.sqrt x * L ^ A ≤ Real.sqrt x * x ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hLA_rt (Real.sqrt_nonneg _)
            _ = x := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]
        linarith
      have h1_le : (1 : ℝ) ≤ x * L ^ (-A) := by
        have hx_ge1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hXpos.le]; linarith
        linarith [show Real.sqrt x ≤ x * L ^ (-A) from by
          rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 A)]
          calc Real.sqrt x * L ^ A ≤ Real.sqrt x * x ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hLA_rt (Real.sqrt_nonneg _)
            _ = x := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]]
      have hh_le : h ≤ x * L ^ (-A) := by
        dsimp [h, K]; rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hXpos.le
      linarith
    calc ‖∑ n ∈ Finset.Ioc 0 X, gGrossenMuCoeff χ k n‖
        ≤ 15 * D * x * L ^ (-A) + 42 * x * L ^ (-A) := hu.trans (add_le_add herr htail)
      _ = Cbig * x / L ^ A := by dsimp [Cbig]; rw [Real.rpow_neg hL0.le, div_eq_mul_inv]; ring
      _ ≤ max Csmall Cbig * x / L ^ A := by gcongr; exact le_max_right _ _

/-- **Gaussian Grossencharacter Möbius Siegel–Walfisz in Congruence Classes (`gBallPos X`)**:
for any `d ≠ 0` (`gnorm d ≤ (log X)^B`), any `a` coprime to `d`, and any `|k| ≤ (log X)^B`:
`‖∑_{z ∈ gBallPos X, z ≡ a (mod d)} gMu (primary z) * gAngleChar k z‖ ≤ C * X / (log X)^A`. -/
theorem gaussian_grossen_mu_ap_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
        ∀ a : GaussianInt, IsCoprime a d →
          ∀ k : ℤ, (k.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
            ‖∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
                (gMu (primary z) : ℂ) * gAngleChar k z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C0, hC0, hsw⟩ := gaussian_grossen_mu_sw A B hA hB
  refine ⟨4 * C0, by positivity, fun X hX d hd hd_le a hacop k hk_le => ?_⟩
  let _ : Fintype (GMod d) := fintypeGMod hd
  let _ : Fintype (GaussianChar d) := fintypeGaussianChar hd
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
  have hphi_ne : (gPhi d : ℂ) ≠ 0 := by exact_mod_cast (gPhi_pos hd).ne'
  have hau : IsUnit (gModMk d a) := isUnit_gModMk_iff.2 hacop
  have horth : ∑ z ∈ (gBallPos X).filter (fun z => gModMk d z = gModMk d a),
        (gMu (primary z) : ℂ) * gAngleChar k z =
      (gPhi d : ℂ)⁻¹ * ∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
        ∑ z ∈ gBallPos X, ((gMu (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z := by
    rw [Finset.mul_sum]
    have hswap : ∑ χ : GaussianChar d, (gPhi d : ℂ)⁻¹ * ((χ (gModMk d a))⁻¹ *
          ∑ z ∈ gBallPos X, ((gMu (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z) =
        ∑ z ∈ gBallPos X, ((gMu (primary z) : ℂ) * gAngleChar k z) *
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
      ∑ z ∈ gBallPos X, ((gMu (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z =
        if IsEvenChar χ then
          4 * ∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z
        else 0 := by
    intro χ
    by_cases he : IsEvenChar χ
    · rw [ite_eq_left he, sum_gBallPos_eq_sum_units_primary]
      have hcongr : ∀ u ∈ gUnits,
          ∑ z ∈ gPrimaryBall X, ((gMu (primary (u * z)) : ℂ) * gAngleChar k (u * z)) * gCharEval χ (u * z) =
            ∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z := by
        intro u hu
        have hu' := (mem_gUnits_iff u).1 hu
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [primary_mul_unit hu', primary_eq_self (mem_gPrimaryBall.1 hz).1,
          gAngleChar_mul, gAngleChar_unit k hu', one_mul,
          gCharEval_mul, isEvenChar_unit he hu', one_mul]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
    · rw [ite_eq_right he]
      have hgi_u : IsUnit gi := (mem_gUnits_iff gi).1 (by simp [gUnits])
      exact sum_gBallPos_eq_zero_of_not_even he X (fun z => (gMu (primary z) : ℂ) * gAngleChar k z)
        (fun z => by rw [primary_mul_unit hgi_u, gAngleChar_mul, gAngleChar_unit k hgi_u, one_mul])
  rw [horth, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_bd : ‖∑ χ : GaussianChar d, (χ (gModMk d a))⁻¹ *
        ∑ z ∈ gBallPos X, ((gMu (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z‖ ≤
      (gPhi d : ℝ) * (4 * C0 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    calc _ ≤ ∑ χ : GaussianChar d, ‖(χ (gModMk d a))⁻¹ *
              ∑ z ∈ gBallPos X, ((gMu (primary z) : ℂ) * gAngleChar k z) * gCharEval χ z‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : GaussianChar d, (4 * C0 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [hball_char χ, norm_mul, norm_inv, norm_gChar_apply hd χ (gModMk d a), ite_eq_left hau,
            inv_one, one_mul]
          by_cases he : IsEvenChar χ
          · rw [ite_eq_left he, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
            have h1 := mul_le_mul_of_nonneg_left (hsw X hX d hd hd_le χ he k hk_le) (by norm_num : (0 : ℝ) ≤ 4)
            have heq : 4 * (C0 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) =
                4 * C0 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
            linarith
          · rw [ite_eq_right he, norm_zero]
            have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
            positivity
      _ = (gPhi d : ℝ) * (4 * C0 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          rw [Finset.sum_const, Finset.card_univ, card_gaussianChar hd, nsmul_eq_mul]
  calc (gPhi d : ℝ)⁻¹ * _ ≤ (gPhi d : ℝ)⁻¹ * ((gPhi d : ℝ) * (4 * C0 * (X : ℝ) / (Real.log (X : ℝ)) ^ A)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = 4 * C0 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := inv_mul_cancel_left₀ hphi_pos.ne' _

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
