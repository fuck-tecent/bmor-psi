import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISpinCore

/-!
# 2D Gaussian Poisson Summation, 2D Gauss Sums, and `gQuad` Off-Diagonal Bound (Pod 4)
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

private lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ z.norm :=
  GaussianChen.gnorm_nonneg_int z

private lemma exists_unique_primary_assoc_spin {w : GaussianInt} (hodd : Odd w.norm) :
    ∃! z : GaussianInt, Associated w z ∧ IsPrimary z := by
  obtain ⟨u, ⟨hu_norm, hu_prim⟩, _⟩ := exists_unique_primary_associate hodd
  have hu_unit : IsUnit u := isUnit_iff_dvd_one.mpr ⟨star u, by rw [mul_star_eq_norm, hu_norm]; rfl⟩
  obtain ⟨uU, huU⟩ := hu_unit
  refine ⟨u * w, ⟨⟨uU, by rw [huU, mul_comm]⟩, hu_prim⟩, fun z ⟨hz_ass, hz_prim⟩ => ?_⟩
  exact eq_of_associated_primary hz_prim hu_prim (hz_ass.symm.trans ⟨uU, by rw [huU, mul_comm]⟩)

open scoped BigOperators Classical
open Real (pi sqrt)
open Complex (I)
open GaussianChen (gnorm gSquarefree gDivisors gMu gTau)
open Zsqrtd (re_add re_sub im_add im_sub)
open Complex (ofReal_add ofReal_mul ofReal_exp norm_real)
open Real (exp_pos exp_add)
open Finset (sum_congr sum_const mul_sum sum_le_sum mem_image mem_product mem_range)

/-! ### Section 1: 1D Shifted Gaussian Poisson Summation & 2D Tail Bounds -/

private def gEquivProd : (ℤ × ℤ) ≃ GaussianInt where
  toFun p := ⟨p.1, p.2⟩
  invFun z := (z.re, z.im)
  left_inv _ := rfl
  right_inv z := by cases z; rfl

private lemma gEquivProd_norm (p : ℤ × ℤ) :
    ((gEquivProd p).norm : ℝ) = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  have h : (gEquivProd p).norm = p.1 ^ 2 + p.2 ^ 2 := by
    rw [gnorm_eq]; rfl
  rw [h]; push_cast; rfl

private lemma norm_exp_two_pi_I_mul_real (x : ℝ) :
    ‖Complex.exp (2 * pi * I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * pi * I * (x : ℂ)).re = 0 := by
    have : 2 * pi * I * (x : ℂ) = ((2 * pi * x : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

private lemma exp_two_pi_I_mul_int (n : ℤ) :
    Complex.exp (2 * pi * I * (n : ℂ)) = 1 := by
  rw [show 2 * pi * I * (n : ℂ) = (n : ℂ) * (2 * pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma exp_neg_sq_le_inv_sq {c x : ℝ} (hc : 0 < c) (hx : x ≠ 0) :
    Real.exp (-c * x ^ 2) ≤ (c * x ^ 2)⁻¹ := by
  have hu : 0 < c * x ^ 2 := mul_pos hc (sq_pos_of_ne_zero hx)
  rw [show -c * x ^ 2 = -(c * x ^ 2) by ring, Real.exp_neg]
  exact inv_anti₀ hu (by linarith [Real.add_one_le_exp (c * x ^ 2)])

private lemma summable_exp_neg_pi_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-pi * a * (n : ℝ) ^ 2) := by
  have h1 : Summable fun n : ℤ => (pi * a)⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
    have hbase : Summable fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
    exact (hbase.mul_left (pi * a)⁻¹).congr (fun n => by simp [one_div])
  have h0 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) (fun b hb => by simp_all)
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_) (h1.add h0)
  by_cases hn : n = 0
  · subst hn; simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, inv_zero, ↓reduceIte]
    linarith
  · simp only [hn, ↓reduceIte, add_zero]
    have hle := exp_neg_sq_le_inv_sq (mul_pos Real.pi_pos ha) (Int.cast_ne_zero.mpr hn)
    have hrew : -pi * a * (n : ℝ) ^ 2 = -(pi * a) * (n : ℝ) ^ 2 := by ring
    rw [hrew]; exact hle.trans_eq (by rw [mul_inv])

lemma summable_exp_neg_pi_gnorm {β : ℝ} (hβ : 0 < β) :
    Summable fun h : GaussianInt => Real.exp (-pi * β * (h.norm : ℝ)) := by
  have hs1 := summable_exp_neg_pi_mul_int_sq hβ
  have hprod := hs1.mul_of_nonneg hs1 (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  rw [← gEquivProd.summable_iff]
  refine hprod.congr (fun p => ?_)
  dsimp only [Function.comp_apply]
  rw [gEquivProd_norm, ← exp_add]; congr 1; ring

lemma tsum_exp_neg_pi_gnorm_eq {β : ℝ} (hβ : 0 < β) :
    ∑' h : GaussianInt, Real.exp (-pi * β * (h.norm : ℝ)) =
      (∑' n : ℤ, Real.exp (-pi * β * (n : ℝ) ^ 2)) ^ 2 := by
  have hs1 := summable_exp_neg_pi_mul_int_sq hβ
  have hs1n : Summable fun n : ℤ => ‖Real.exp (-pi * β * (n : ℝ) ^ 2)‖ :=
    hs1.congr (fun n => (Real.norm_of_nonneg (exp_pos _).le).symm)
  rw [← gEquivProd.tsum_eq]
  have h1 : (fun p : ℤ × ℤ => Real.exp (-pi * β * ((gEquivProd p).norm : ℝ))) =
      (fun p : ℤ × ℤ => Real.exp (-pi * β * (p.1 : ℝ) ^ 2) *
        Real.exp (-pi * β * (p.2 : ℝ) ^ 2)) := by
    ext p; rw [gEquivProd_norm, ← exp_add]; congr 1; ring
  rw [h1, ← tsum_mul_tsum_of_summable_norm hs1n hs1n, sq]

/-- 1D Gaussian Fourier transform: `FourierTransform.fourier (fun x => exp(-π a x²)) w = a^(-1/2) exp(-π w² / a)`. -/
private lemma fourier_gaussian_pi {a : ℝ} (ha : 0 < a) (w : ℝ) :
    FourierTransform.fourier (fun x : ℝ => Complex.exp (-(pi * a : ℂ) * (x : ℂ) ^ 2)) w =
      ((sqrt a)⁻¹ : ℂ) * Complex.exp (-(pi / a : ℂ) * (w : ℂ) ^ 2) := by
  rw [Real.fourier_eq]
  have hchar : ∀ v : ℝ,
      Real.fourierChar (-inner ℝ v w) • Complex.exp (-(pi * a : ℂ) * (v : ℂ) ^ 2) =
      Complex.exp (I * (-2 * pi * w : ℂ) * (v : ℂ)) *
        Complex.exp (-(pi * a : ℂ) * (v : ℂ) ^ 2) := fun v => by
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hinner : inner ℝ v w = v * w := mul_comm w v
    rw [hinner]
    congr 1; congr 1; push_cast; ring
  simp_rw [hchar]
  have hre : 0 < ((pi * a : ℝ) : ℂ).re := by simp [mul_pos Real.pi_pos ha]
  have hfg := fourierIntegral_gaussian hre (-2 * pi * w : ℂ)
  have hcast : ((pi * a : ℝ) : ℂ) = (pi * a : ℂ) := by push_cast; rfl
  rw [hcast] at hfg
  rw [hfg]
  have hpi_ne : (pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1 : (pi : ℂ) / (pi * a : ℂ) = ((a⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]; field_simp [hpi_ne, ha_ne]
  have h2 : (((a⁻¹ : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) = ((sqrt a)⁻¹ : ℂ) := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le, ← Real.sqrt_eq_rpow]
    push_cast; rfl
  have h3 : -(-2 * pi * (w : ℂ)) ^ 2 / (4 * (pi * a : ℂ)) =
      -(pi / a : ℂ) * (w : ℂ) ^ 2 := by
    field_simp [hpi_ne, ha_ne]; ring
  rw [h1, h2, h3]

/-- **1D Shifted Gaussian Poisson Summation**: for all `a > 0` and `x : ℝ`,
`∑' n : ℤ, exp(-π a (x + n)²) = (√a)⁻¹ * ∑' k : ℤ, exp(-π k² / a) * exp(2πi k x)`. -/
lemma gaussian_poisson_1d_shift {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∑' n : ℤ, Complex.exp (-(pi * a : ℂ) * ((x + (n : ℝ)) : ℂ) ^ 2) =
      ((sqrt a)⁻¹ : ℂ) *
        ∑' k : ℤ, Complex.exp (-(pi / a : ℂ) * (k : ℂ) ^ 2) *
          Complex.exp (2 * pi * I * (k : ℂ) * (x : ℂ)) := by
  let f : ℝ → ℂ := fun t => Complex.exp (-(pi * a : ℂ) * (t : ℂ) ^ 2)
  have hcont : Continuous f := by fun_prop
  have hdecay : ∀ c : ℝ, 0 < c →
      (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)) =O[Filter.cocompact ℝ]
        fun t : ℝ => |t| ^ (-(2 : ℝ)) := fun c hc => by
    rw [Asymptotics.isBigO_iff]
    refine ⟨c⁻¹, Filter.eventually_iff_exists_mem.mpr ⟨{t : ℝ | 1 ≤ |t|}, ?_, fun t ht => ?_⟩⟩
    · rw [Filter.mem_cocompact]
      exact ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, fun t ht => by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at ht
        exact ht.le⟩
    · have ht0 : t ≠ 0 := by intro h0; simp [h0] at ht; linarith
      have hnorm : ‖Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)‖ = Real.exp (-c * t ^ 2) := by
        rw [Complex.norm_exp]; congr 1
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          sq, mul_zero, sub_zero, zero_mul]
      rw [hnorm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      have hpow : |t| ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two, sq_abs]
      rw [hpow]
      exact (exp_neg_sq_le_inv_sq hc ht0).trans_eq (by rw [mul_inv])
  have hf_dec : f =O[Filter.cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
    have h := hdecay (pi * a) (mul_pos Real.pi_pos ha)
    simpa [f] using h
  have hff_dec : FourierTransform.fourier f =O[Filter.cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
    have heq : FourierTransform.fourier f = fun w : ℝ =>
        ((sqrt a)⁻¹ : ℂ) * Complex.exp (-(pi / a : ℂ) * (w : ℂ) ^ 2) :=
      funext (fourier_gaussian_pi ha)
    rw [heq]
    have h := (hdecay (pi / a) (div_pos Real.pi_pos ha)).const_mul_left ((sqrt a)⁻¹ : ℂ)
    simpa using h
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont (by norm_num : (1 : ℝ) < 2) hf_dec hff_dec x
  have hlhs : (∑' n : ℤ, f (x + (n : ℝ))) =
      ∑' n : ℤ, Complex.exp (-(pi * a : ℂ) * ((x + (n : ℝ)) : ℂ) ^ 2) :=
    tsum_congr (fun n => by simp [f])
  rw [← hlhs, hpois]
  have hrhs : (∑' k : ℤ, FourierTransform.fourier f (k : ℝ) * (fourier k) (x : AddCircle (1 : ℝ))) =
      ∑' k : ℤ, ((sqrt a)⁻¹ : ℂ) *
        (Complex.exp (-(pi / a : ℂ) * (k : ℂ) ^ 2) *
          Complex.exp (2 * pi * I * (k : ℂ) * (x : ℂ))) := by
    refine tsum_congr (fun k => ?_)
    rw [fourier_gaussian_pi ha, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_intCast]
    ring
  rw [hrhs, tsum_mul_left]

/-- Elementary 1D Gaussian sum upper bound: for all `β > 0`,
`∑' n : ℤ, Real.exp (-π * β * n²) ≤ 1 + (sqrt β)⁻¹`. -/
lemma tsum_exp_neg_pi_int_sq_le {β : ℝ} (hβ : 0 < β) :
    ∑' n : ℤ, Real.exp (-pi * β * (n : ℝ) ^ 2) ≤ 1 + (sqrt β)⁻¹ := by
  have hs := summable_exp_neg_pi_mul_int_sq hβ
  have hs_nat : Summable (fun n : ℕ => Real.exp (-pi * β * (n : ℝ) ^ 2)) :=
    (hs.comp_injective Nat.cast_injective).congr (fun n => by simp)
  have hpos_sum : ∑' n : ℤ, Real.exp (-pi * β * (n : ℝ) ^ 2) =
      1 + 2 * ∑' k : ℕ, Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hsplit := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => Real.exp (-pi * β * (n : ℝ) ^ 2))
      (hs.comp_injective Nat.cast_injective)
      (hs.comp_injective (fun a b h => by omega))
    rw [hsplit]
    have hnat : ∑' n : ℕ, Real.exp (-pi * β * ((n : ℤ) : ℝ) ^ 2) =
        1 + ∑' k : ℕ, Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      have h0 := hs_nat.tsum_eq_zero_add
      simpa using h0
    have hneg : ∑' n : ℕ, Real.exp (-pi * β * (((-(n + 1 : ℕ) : ℤ) : ℝ)) ^ 2) =
        ∑' k : ℕ, Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_congr (fun k => by congr 1; push_cast; ring)
    rw [hnat]
    have hneg' : (∑' n : ℕ, Real.exp (-pi * β * ((-(↑n + 1) : ℤ) : ℝ) ^ 2)) =
        ∑' k : ℕ, Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_congr (fun k => by congr 1; push_cast; ring)
    rw [hneg']; ring
  rw [hpos_sum]
  have hint_le : ∀ k : ℕ,
      Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-pi * β * t ^ 2) := fun k => by
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hc : Continuous (fun t : ℝ => Real.exp (-pi * β * t ^ 2)) := by fun_prop
    have hbound : ∀ t ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-pi * β * t ^ 2) := fun t ht => by
      refine Real.exp_le_exp.mpr ?_
      have hsq : t ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) k]
      nlinarith [mul_pos Real.pi_pos hβ]
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      intervalIntegrable_const (hc.intervalIntegrable _ _) hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub1, one_mul] at hmono; exact hmono
  have hsum_le_int : ∑' k : ℕ, Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      (2 * sqrt β)⁻¹ := by
    refine Real.tsum_le_of_sum_range_le (fun _ => (exp_pos _).le) (fun N => ?_)
    calc ∑ k ∈ Finset.range N, Real.exp (-pi * β * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-pi * β * t ^ 2) :=
          sum_le_sum (fun k _ => hint_le k)
      _ = ∫ t in (0 : ℝ)..(N : ℝ), Real.exp (-pi * β * t ^ 2) := by
          have hc : Continuous (fun t : ℝ => Real.exp (-pi * β * t ^ 2)) := by fun_prop
          simpa using intervalIntegral.sum_integral_adjacent_intervals
            (f := fun t : ℝ => Real.exp (-pi * β * t ^ 2))
            (a := fun k : ℕ => (k : ℝ))
            (fun k _ => hc.intervalIntegrable _ _)
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-pi * β * t ^ 2) := by
          rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
          refine MeasureTheory.setIntegral_mono_set
            ((integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hβ)).integrableOn.congr_fun
              (fun t _ => by ring_nf) measurableSet_Ioi)
            (Filter.Eventually.of_forall (fun _ => (exp_pos _).le))
            (Filter.Eventually.of_forall (fun t ht => ht.1))
      _ = (2 * sqrt β)⁻¹ := by
          have heq : (fun t : ℝ => Real.exp (-pi * β * t ^ 2)) =
              (fun t : ℝ => Real.exp (-(pi * β) * t ^ 2)) := by ext t; ring_nf
          rw [heq, integral_gaussian_Ioi (pi * β),
              Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
          have hspi : sqrt pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hsb : sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
          field_simp [hspi, hsb]
  linarith [show 2 * (2 * sqrt β)⁻¹ = (sqrt β)⁻¹ by
    have hsb : sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'; field_simp [hsb]]

/-- **Universal 2D nonzero Gaussian tail bound**: for ALL `β > 0`,
`β * ∑' h : GaussianInt, (if h = 0 then 0 else exp(-π β N(h))) ≤ 16`. -/
lemma gaussian_2d_nonzero_weighted_le {β : ℝ} (hβ : 0 < β) :
    β * ∑' h : GaussianInt, (if h = 0 then (0 : ℝ) else Real.exp (-pi * β * (h.norm : ℝ))) ≤ 16 := by
  have hs_full := summable_exp_neg_pi_gnorm hβ
  have hs_nz : Summable (fun h : GaussianInt =>
      if h = 0 then (0 : ℝ) else Real.exp (-pi * β * (h.norm : ℝ))) :=
    Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
      (fun h => by by_cases hh : h = 0 <;> simp [hh]) hs_full
  by_cases hβ1 : β ≤ 1
  · have hle_full : ∑' h : GaussianInt, (if h = 0 then (0 : ℝ) else Real.exp (-pi * β * (h.norm : ℝ))) ≤
        ∑' h : GaussianInt, Real.exp (-pi * β * (h.norm : ℝ)) :=
      hs_nz.tsum_le_tsum (fun h => by by_cases hh : h = 0 <;> simp [hh]) hs_full
    have h1d := tsum_exp_neg_pi_int_sq_le hβ
    have hsb_le : (1 : ℝ) ≤ (sqrt β)⁻¹ := by
      rw [one_le_inv₀ (Real.sqrt_pos.mpr hβ)]; exact Real.sqrt_le_one.mpr hβ1
    have hsq_le : (∑' n : ℤ, Real.exp (-pi * β * (n : ℝ) ^ 2)) ^ 2 ≤ 4 / β := by
      have hnn : 0 ≤ ∑' n : ℤ, Real.exp (-pi * β * (n : ℝ) ^ 2) :=
        tsum_nonneg (fun _ => (exp_pos _).le)
      calc (∑' n : ℤ, Real.exp (-pi * β * (n : ℝ) ^ 2)) ^ 2
          ≤ (2 * (sqrt β)⁻¹) ^ 2 := pow_le_pow_left₀ hnn (by linarith) 2
        _ = 4 / β := by rw [mul_pow, inv_pow, Real.sq_sqrt hβ.le]; ring
    have hmul : β * (4 / β) = 4 := by field_simp [hβ.ne']
    rw [tsum_exp_neg_pi_gnorm_eq hβ] at hle_full
    nlinarith [hle_full, hsq_le, hmul]
  · push Not at hβ1
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    have hs_half := summable_exp_neg_pi_gnorm hhalf_pos
    have hpt : ∀ h : GaussianInt,
        (if h = 0 then (0 : ℝ) else Real.exp (-pi * β * (h.norm : ℝ))) ≤
        Real.exp (-pi * (β / 2)) * Real.exp (-pi * (1 / 2) * (h.norm : ℝ)) := fun h => by
      by_cases hh : h = 0
      · simp [hh]; positivity
      · simp only [hh, ↓reduceIte, ← exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hn1 : (1 : ℝ) ≤ (h.norm : ℝ) := by
          have hpos : 0 < gnorm h := (GaussianChen.gnorm_pos_iff h).mpr hh
          have hcast : ((gnorm h : ℕ) : ℤ) = h.norm := Int.natAbs_of_nonneg (gnorm_nonneg h)
          have : (1 : ℤ) ≤ h.norm := by omega
          exact_mod_cast this
        have hmul_nn : 0 ≤ (β - 1 / 2) * ((h.norm : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith [Real.pi_pos, hmul_nn]
    have hsum_le : ∑' h : GaussianInt, (if h = 0 then (0 : ℝ) else Real.exp (-pi * β * (h.norm : ℝ))) ≤
        Real.exp (-pi * (β / 2)) * ∑' h : GaussianInt, Real.exp (-pi * (1 / 2) * (h.norm : ℝ)) := by
      rw [← tsum_mul_left]
      exact hs_nz.tsum_le_tsum hpt (hs_half.mul_left _)
    have hhalf_val : ∑' h : GaussianInt, Real.exp (-pi * (1 / 2) * (h.norm : ℝ)) ≤ 9 := by
      rw [tsum_exp_neg_pi_gnorm_eq hhalf_pos]
      have h1d := tsum_exp_neg_pi_int_sq_le hhalf_pos
      have hsq2 : (sqrt (1 / 2 : ℝ))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr hhalf_pos) (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      have hnn : 0 ≤ ∑' n : ℤ, Real.exp (-pi * (1 / 2) * (n : ℝ) ^ 2) :=
        tsum_nonneg (fun _ => (exp_pos _).le)
      calc (∑' n : ℤ, Real.exp (-pi * (1 / 2) * (n : ℝ) ^ 2)) ^ 2
          ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ hnn (by linarith) 2
        _ = 9 := by norm_num
    have hβ_exp : β * Real.exp (-pi * (β / 2)) ≤ 1 := by
      have hpi2 : (1 : ℝ) ≤ pi / 2 := by linarith [Real.pi_gt_three]
      have h1 : Real.exp (pi * (β / 2)) ≥ pi * (β / 2) + 1 := by
        linarith [Real.add_one_le_exp (pi * (β / 2))]
      rw [show -pi * (β / 2) = -(pi * (β / 2)) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (exp_pos _)]
      nlinarith
    calc β * ∑' h : GaussianInt, (if h = 0 then (0 : ℝ) else Real.exp (-pi * β * (h.norm : ℝ)))
        ≤ β * (Real.exp (-pi * (β / 2)) * 9) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hhalf_val (exp_pos _).le)) hβ.le
      _ = (β * Real.exp (-pi * (β / 2))) * 9 := by ring
      _ ≤ 1 * 9 := mul_le_mul_of_nonneg_right hβ_exp (by norm_num)
      _ ≤ 16 := by norm_num

/-! ### Section 2: Explicit Residue Set `gResSet q` & 2D Gauss Sum Bound -/

/-- Explicit complete residue system modulo `q : GaussianInt` (for `q ≠ 0`):
factoring `q = g * q_p`, takes `0 ≤ re < g * N(q_p)` and `0 ≤ im < g`. -/
def gResSet (q : GaussianInt) : Finset GaussianInt :=
  let g := Int.gcd q.re q.im
  let N₀ := (gPrimPart q).norm.natAbs
  (Finset.range (g * N₀) ×ˢ Finset.range g).image (fun p => ⟨(p.1 : ℤ), (p.2 : ℤ)⟩)

lemma card_gResSet (q : GaussianInt) : (gResSet q).card = q.norm.natAbs := by
  unfold gResSet
  dsimp only
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have hfac := gnorm_eq_gcd_sq_mul_primPart q
    have hna := congrArg Int.natAbs hfac
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna
    rw [hna]; ring
  · intro a b hab
    have h1 : (a.1 : ℤ) = (b.1 : ℤ) := congrArg Zsqrtd.re hab
    have h2 : (a.2 : ℤ) = (b.2 : ℤ) := congrArg Zsqrtd.im hab
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

private lemma exists_bezout_of_isRelPrime {a b : GaussianInt} (hcop : IsRelPrime a b) :
    ∃ c d : GaussianInt, a * c + b * d = 1 := by
  have hunit : IsUnit (EuclideanDomain.gcd a b) :=
    hcop (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
  rcases hunit with ⟨w, hw⟩
  refine ⟨EuclideanDomain.gcdA a b * (w⁻¹ : GaussianIntˣ),
          EuclideanDomain.gcdB a b * (w⁻¹ : GaussianIntˣ), ?_⟩
  have h := EuclideanDomain.gcd_eq_gcd_ab a b
  rw [← hw] at h
  have h1 : ((w : GaussianInt) * ((w⁻¹ : GaussianIntˣ) : GaussianInt)) =
      (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * ((w⁻¹ : GaussianIntˣ) : GaussianInt) :=
    congrArg (· * ((w⁻¹ : GaussianIntˣ) : GaussianInt)) h
  rw [Units.mul_inv] at h1
  linear_combination -h1

lemma gResSet_inj_mod {q z₁ z₂ : GaussianInt} (hq : q ≠ 0)
    (hz₁ : z₁ ∈ gResSet q) (hz₂ : z₂ ∈ gResSet q) (hdvd : q ∣ z₁ - z₂) : z₁ = z₂ := by
  set g := Int.gcd q.re q.im
  set qp := gPrimPart q
  set N₀ := qp.norm.natAbs
  have hspec : ((g : ℕ) : GaussianInt) * qp = q := gPrimPart_spec q
  have hqp_prim : IsPrimitive qp := gPrimPart_isPrimitive hq
  have hg_pos : 0 < g := by
    by_contra h0; have : g = 0 := by omega
    have h := Int.gcd_eq_zero_iff.mp this
    exact hq (Zsqrtd.ext h.1 h.2)
  have hN0_pos : 0 < N₀ := by
    have hqp_ne0 : qp ≠ 0 := fun h0 => hq (by rw [← hspec, h0, mul_zero])
    exact (GaussianChen.gnorm_pos_iff qp).mpr hqp_ne0
  simp only [gResSet, mem_image, mem_product, mem_range] at hz₁ hz₂
  rcases hz₁ with ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩
  rcases hz₂ with ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩
  rcases hdvd with ⟨m, hm⟩
  have hdiff_im : (y₁ : ℤ) - (y₂ : ℤ) = (g : ℤ) * (qp * m).im := by
    have h := congrArg Zsqrtd.im hm
    rw [← hspec, mul_assoc, gmul_im] at h
    simpa using h
  have hy_eq : y₁ = y₂ := by
    have hgdvd : (g : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) := ⟨(qp * m).im, hdiff_im⟩
    rcases hgdvd with ⟨k, hk⟩
    have hy1' : (y₁ : ℤ) < (g : ℤ) := by exact_mod_cast hy₁
    have hy2' : (y₂ : ℤ) < (g : ℤ) := by exact_mod_cast hy₂
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  subst hy_eq
  have hdiff_re : (x₁ : ℤ) - (x₂ : ℤ) = (g : ℤ) * (qp * m).re := by
    have h := congrArg Zsqrtd.re hm
    rw [← hspec, mul_assoc, gmul_re] at h
    simpa using h
  have hqpm_im : (qp * m).im = 0 := by
    have : (g : ℤ) * (qp * m).im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hg_pos.ne')
  set x' : ℤ := (qp * m).re
  have hqpm_eq : qp * m = ⟨x', 0⟩ := Zsqrtd.ext rfl hqpm_im
  have hmul_star : ((N₀ : ℕ) : GaussianInt) * m = ⟨x', 0⟩ * star qp := by
    have h1 : star qp * (qp * m) = star qp * ⟨x', 0⟩ := congrArg (star qp * ·) hqpm_eq
    have h2 : star qp * (qp * m) = (qp * star qp) * m := by ring
    have hN0_eq : (N₀ : ℤ) = qp.norm := Int.natAbs_of_nonneg (gnorm_nonneg qp)
    rw [h2, mul_star_eq_norm, ← hN0_eq] at h1
    simpa [mul_comm] using h1
  have hN0_dvd_re : (N₀ : ℤ) ∣ x' * qp.re := by
    have h := congrArg Zsqrtd.re hmul_star
    rw [gmul_re, gmul_re] at h
    simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, sub_zero] at h
    have hst : (star qp).re = qp.re := rfl
    rw [hst] at h
    exact ⟨m.re, h.symm⟩
  have hN0_dvd_im : (N₀ : ℤ) ∣ x' * qp.im := by
    have h := congrArg Zsqrtd.im hmul_star
    rw [gmul_im, gmul_im] at h
    simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero] at h
    have hst : (star qp).im = -qp.im := rfl
    rw [hst] at h
    exact ⟨-m.im, by linarith⟩
  have hN0_dvd_x' : (N₀ : ℤ) ∣ x' := by
    have hbez : (1 : ℤ) = qp.re * Int.gcdA qp.re qp.im + qp.im * Int.gcdB qp.re qp.im := by
      have h := Int.gcd_eq_gcd_ab qp.re qp.im
      have h1 : Int.gcd qp.re qp.im = 1 := hqp_prim
      rw [h1, Nat.cast_one] at h; exact h
    have hlin : x' = (x' * qp.re) * Int.gcdA qp.re qp.im + (x' * qp.im) * Int.gcdB qp.re qp.im := by
      linear_combination x' * hbez
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_left hN0_dvd_re _) (dvd_mul_of_dvd_left hN0_dvd_im _)
  have hgN0_dvd : ((g * N₀ : ℕ) : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) := by
    rcases hN0_dvd_x' with ⟨t, ht⟩
    exact ⟨t, by push_cast; rw [hdiff_re, ht]; ring⟩
  rcases hgN0_dvd with ⟨t, ht⟩
  have hbound1 : (x₁ : ℤ) < ((g * N₀ : ℕ) : ℤ) := by exact_mod_cast hx₁
  have hbound2 : (x₂ : ℤ) < ((g * N₀ : ℕ) : ℤ) := by exact_mod_cast hx₂
  have ht0 : t = 0 := by nlinarith
  have hx_eq : x₁ = x₂ := by rw [ht0, mul_zero] at ht; omega
  subst hx_eq; rfl

lemma exists_mem_gResSet_mod {q : GaussianInt} (hq : q ≠ 0) (z : GaussianInt) :
    ∃ u ∈ gResSet q, q ∣ z - u := by
  set g := Int.gcd q.re q.im
  set qp := gPrimPart q
  set N₀ := qp.norm.natAbs
  have hspec : ((g : ℕ) : GaussianInt) * qp = q := gPrimPart_spec q
  have hqp_prim : IsPrimitive qp := gPrimPart_isPrimitive hq
  have hg_pos : 0 < g := by
    by_contra h0; have : g = 0 := by omega
    have h := Int.gcd_eq_zero_iff.mp this
    exact hq (Zsqrtd.ext h.1 h.2)
  have hN0_pos : 0 < N₀ := by
    have hqp_ne0 : qp ≠ 0 := fun h0 => hq (by rw [← hspec, h0, mul_zero])
    exact (GaussianChen.gnorm_pos_iff qp).mpr hqp_ne0
  set w_im : GaussianInt := ⟨Int.gcdB qp.re qp.im, Int.gcdA qp.re qp.im⟩
  have hqw_im : (q * w_im).im = (g : ℤ) := by
    rw [← hspec, mul_assoc, gmul_im]
    simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero]
    have hbez := Int.gcd_eq_gcd_ab qp.re qp.im
    have h1 : Int.gcd qp.re qp.im = 1 := hqp_prim
    rw [h1, Nat.cast_one] at hbez
    have him : (qp * w_im).im = 1 := by rw [gmul_im]; dsimp only [w_im]; linarith
    rw [him, mul_one]
  set k₁ : ℤ := z.im / (g : ℤ)
  set z₁ : GaussianInt := z - (k₁ : GaussianInt) * (q * w_im)
  have hz1_im : z₁.im = z.im % (g : ℤ) := by
    dsimp only [z₁]
    rw [im_sub, gmul_im]
    simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero, hqw_im]
    have hdiv := Int.mul_ediv_add_emod z.im (g : ℤ)
    dsimp only [k₁]; linarith
  have hqsp : q * star qp = ((g * N₀ : ℕ) : GaussianInt) := by
    have hN0_eq : (N₀ : ℤ) = qp.norm := Int.natAbs_of_nonneg (gnorm_nonneg qp)
    rw [← hspec, mul_assoc, mul_star_eq_norm, ← hN0_eq]; push_cast; rfl
  set k₂ : ℤ := z₁.re / ((g * N₀ : ℕ) : ℤ)
  set u : GaussianInt := z₁ - (k₂ : GaussianInt) * (q * star qp)
  have hu_im : u.im = z₁.im := by
    dsimp only [u]; rw [hqsp, im_sub, gmul_im]; simp
  have hu_re : u.re = z₁.re % ((g * N₀ : ℕ) : ℤ) := by
    dsimp only [u]; rw [hqsp, re_sub, gmul_re]
    simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, sub_zero]
    have hdiv := Int.mul_ediv_add_emod z₁.re ((g * N₀ : ℕ) : ℤ)
    dsimp only [k₂]; linarith
  have hu_re_nn : 0 ≤ u.re := by rw [hu_re]; exact Int.emod_nonneg _ (by positivity)
  have hu_re_lt : u.re < ((g * N₀ : ℕ) : ℤ) := by rw [hu_re]; exact Int.emod_lt_of_pos _ (by positivity)
  have hu_im_nn : 0 ≤ u.im := by rw [hu_im, hz1_im]; exact Int.emod_nonneg _ (by positivity)
  have hu_im_lt : u.im < (g : ℤ) := by rw [hu_im, hz1_im]; exact Int.emod_lt_of_pos _ (by positivity)
  refine ⟨u, ?_, ?_⟩
  · simp only [gResSet, mem_image, mem_product, mem_range]
    refine ⟨(u.re.toNat, u.im.toNat), ⟨?_, ?_⟩, ?_⟩
    · have : (u.re.toNat : ℤ) = u.re := Int.toNat_of_nonneg hu_re_nn
      exact_mod_cast (show (u.re.toNat : ℤ) < ((g * N₀ : ℕ) : ℤ) by linarith)
    · have : (u.im.toNat : ℤ) = u.im := Int.toNat_of_nonneg hu_im_nn
      exact_mod_cast (show (u.im.toNat : ℤ) < (g : ℤ) by linarith)
    · exact Zsqrtd.ext (Int.toNat_of_nonneg hu_re_nn) (Int.toNat_of_nonneg hu_im_nn)
  · refine ⟨(k₁ : GaussianInt) * w_im + (k₂ : GaussianInt) * star qp, ?_⟩
    dsimp only [u, z₁]; ring

/-- Canonical residue of `z` modulo `q ≠ 0` in `gResSet q`. -/
noncomputable def gModRep (q : GaussianInt) (z : GaussianInt) : GaussianInt :=
  if hq : q = 0 then 0 else Classical.choose (exists_mem_gResSet_mod hq z)

lemma gModRep_mem {q : GaussianInt} (hq : q ≠ 0) (z : GaussianInt) :
    gModRep q z ∈ gResSet q := by
  simp only [gModRep, hq, ↓reduceDIte]
  exact (Classical.choose_spec (exists_mem_gResSet_mod hq z)).1

lemma gModRep_dvd {q : GaussianInt} (hq : q ≠ 0) (z : GaussianInt) :
    q ∣ z - gModRep q z := by
  simp only [gModRep, hq, ↓reduceDIte]
  exact (Classical.choose_spec (exists_mem_gResSet_mod hq z)).2

lemma gModRep_eq_of_mem_dvd {q z u : GaussianInt} (hq : q ≠ 0)
    (hu : u ∈ gResSet q) (hdvd : q ∣ z - u) : gModRep q z = u := by
  refine gResSet_inj_mod hq (gModRep_mem hq z) hu ?_
  have h1 := gModRep_dvd hq z
  have hsub : gModRep q z - u = (z - u) - (z - gModRep q z) := by ring
  rw [hsub]; exact dvd_sub hdvd h1

/-- Summation of any `q`-periodic function over `gResSet q` is invariant under affine
automorphisms `u ↦ a * u + b` with `IsRelPrime a q`. -/
lemma sum_gResSet_affine {q a b : GaussianInt} (hq : q ≠ 0) (hcop : IsRelPrime a q)
    {f : GaussianInt → ℂ} (hf : ∀ x y, q ∣ x - y → f x = f y) :
    ∑ u ∈ gResSet q, f (a * u + b) = ∑ u ∈ gResSet q, f u := by
  refine Finset.sum_nbij (fun u => gModRep q (a * u + b)) ?_ ?_ ?_ ?_
  · intro u _; exact gModRep_mem hq _
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    have hd1 := gModRep_dvd hq (a * u₁ + b)
    have hd2 := gModRep_dvd hq (a * u₂ + b)
    rw [heq] at hd1
    have hda : q ∣ a * (u₁ - u₂) := by
      have : a * (u₁ - u₂) = (a * u₁ + b - gModRep q (a * u₂ + b)) - (a * u₂ + b - gModRep q (a * u₂ + b)) := by ring
      rw [this]; exact dvd_sub hd1 hd2
    have hcop' : IsRelPrime q a := hcop.symm
    have hd : q ∣ u₁ - u₂ := hcop'.dvd_of_dvd_mul_left hda
    exact gResSet_inj_mod hq hu₁ hu₂ hd
  · intro v hv
    obtain ⟨c, d, hbez⟩ := exists_bezout_of_isRelPrime hcop
    set u := gModRep q (c * (v - b))
    refine ⟨u, gModRep_mem hq _, ?_⟩
    refine gModRep_eq_of_mem_dvd hq hv ?_
    have hdu := gModRep_dvd hq (c * (v - b))
    have h1 : a * u + b - v = -(a * (c * (v - b) - u)) - q * (d * (v - b)) := by
      linear_combination (v - b) * hbez
    rw [h1]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right hdu a)) (dvd_mul_right q _)
  · intro u _
    exact hf (a * u + b) (gModRep q (a * u + b)) (gModRep_dvd hq _)

/-- 2D quadratic Gauss sum modulo odd-norm primary `q`:
`gGaussSum q k = ∑ u ∈ gResSet q, gQuad u q * exp(2πi * Re(u * k * star q) / N(q))`. -/
noncomputable def gGaussSum (q k : GaussianInt) : ℂ :=
  ∑ u ∈ gResSet q, (gQuad u q : ℂ) *
    Complex.exp (2 * pi * I * (((u * k * star q).re : ℝ) / (q.norm : ℝ)))

private lemma gAddChar_periodic {q k x y : GaussianInt} (hq : q ≠ 0) (hdvd : q ∣ x - y) :
    Complex.exp (2 * pi * I * (((x * k * star q).re : ℝ) / (q.norm : ℝ))) =
      Complex.exp (2 * pi * I * (((y * k * star q).re : ℝ) / (q.norm : ℝ))) := by
  rcases hdvd with ⟨m, hm⟩
  have hdiff : x * k * star q - y * k * star q = (q.norm : GaussianInt) * (m * k) := by
    calc x * k * star q - y * k * star q
        = (x - y) * star q * k := by ring
      _ = (q * m) * star q * k := by rw [hm]
      _ = (q * star q) * (m * k) := by ring
      _ = (q.norm : GaussianInt) * (m * k) := by rw [mul_star_eq_norm]
  have hre : (x * k * star q).re - (y * k * star q).re = q.norm * (m * k).re := by
    have h := congrArg Zsqrtd.re hdiff
    rw [re_sub] at h; rw [h, gmul_re]; simp
  have hqn_ne : (q.norm : ℝ) ≠ 0 := by
    have hpos : 0 < q.norm.natAbs := (GaussianChen.gnorm_pos_iff q).mpr hq
    have hcast : (q.norm.natAbs : ℤ) = q.norm := Int.natAbs_of_nonneg (gnorm_nonneg q)
    exact_mod_cast (by omega : q.norm ≠ 0)
  have h1 : (((x * k * star q).re : ℝ) / (q.norm : ℝ)) =
      (((y * k * star q).re : ℝ) / (q.norm : ℝ)) + ((m * k).re : ℝ) := by
    have hreR : ((x * k * star q).re : ℝ) - ((y * k * star q).re : ℝ) =
        (q.norm : ℝ) * ((m * k).re : ℝ) := by exact_mod_cast hre
    field_simp [hqn_ne]; linarith
  rw [show ((((x * k * star q).re : ℝ) : ℂ) / ((q.norm : ℝ) : ℂ)) =
      ((((x * k * star q).re : ℝ) / (q.norm : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      h1, ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast,
      exp_two_pi_I_mul_int, mul_one]; simp

private lemma exists_gQuad_eq_neg_one_of_prime {π : GaussianInt}
    (hπ_prim : IsPrimary π) (hπ : Prime π) : ∃ a : GaussianInt, gQuad a π = -1 := by
  have hodd := odd_norm_of_isPrimary hπ_prim
  have hne := ne_zero_of_odd_norm hodd
  have hgt1 : 1 < π.norm.natAbs := by
    have h2 := GaussianChen.gnorm_prime_ge_two hπ; change 2 ≤ π.norm.natAbs at h2; omega
  obtain ⟨p, hp, hπp⟩ := GaussianChen.exists_natPrime_dvd_of_prime hπ
  have hp_odd : p ≠ 2 := by
    intro h2; subst h2
    have hd : gnorm π ∣ 2 ^ 2 := by
      have := GaussianChen.gnorm_dvd_of_dvd hπp; rwa [GaussianChen.gnorm_natCast] at this
    have h2dvd : 2 ∣ π.norm.natAbs := by
      have hne1 : gnorm π ≠ 1 := by change π.norm.natAbs ≠ 1; omega
      obtain ⟨r, hr, hrπ⟩ := Nat.exists_prime_and_dvd hne1
      have hr2 : r = 2 := (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow (dvd_trans hrπ hd))).resolve_left hr.ne_one
      rwa [← hr2]
    have hna_odd : Odd π.norm.natAbs := by
      have hcast := Int.natAbs_of_nonneg (gnorm_nonneg π); rcases hodd with ⟨t, ht⟩; exact ⟨π.norm.natAbs / 2, by omega⟩
    rcases hna_odd with ⟨t, ht⟩; rcases h2dvd with ⟨k, hk⟩; omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc_nsq⟩ : ∃ c : ZMod p, ¬ IsSquare c := by
    have hcard_lt : (Finset.univ.image (fun x : ZMod p => x ^ 2)).card < Fintype.card (ZMod p) := by
      have hne_neg : (1 : ZMod p) ≠ (-1 : ZMod p) := by
        intro h
        have h20 : (2 : ZMod p) = 0 := by linear_combination h
        have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        exact hp_odd ((Nat.prime_two.eq_one_or_self_of_dvd p h2d).resolve_left hp.ne_one)
      have hsub : Finset.univ.image (fun x : ZMod p => x ^ 2) ⊆
          (Finset.univ.erase (-1 : ZMod p)).image (fun x : ZMod p => x ^ 2) := by
        intro y hy; rcases mem_image.mp hy with ⟨x, _, rfl⟩
        by_cases hx : x = -1
        · subst hx; exact mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨hne_neg, Finset.mem_univ _⟩, by ring⟩
        · exact mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
      have hlt : (Finset.univ.erase (-1 : ZMod p)).card < Fintype.card (ZMod p) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        exact Nat.pred_lt hp.ne_zero
      exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans Finset.card_image_le) hlt
    have hex : ∃ c ∈ (Finset.univ : Finset (ZMod p)), c ∉ Finset.univ.image (fun x : ZMod p => x ^ 2) := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (fun x hx => hall x hx); rw [Finset.card_univ] at this; omega
    rcases hex with ⟨c, _, hc⟩
    exact ⟨c, fun ⟨r, hr⟩ => hc (mem_image.mpr ⟨r, Finset.mem_univ _, by rw [sq, ← hr]⟩)⟩
  have hleg_c : jacobiSym (c.val : ℤ) p = -1 :=
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa [ZMod.natCast_zmod_val] using hc_nsq)
  by_cases hprim : IsPrimitive π
  · have hnorm_p : π.norm.natAbs = p := by
      have hd : π.norm.natAbs ∣ p ^ 2 := by
        have := GaussianChen.gnorm_dvd_of_dvd hπp; rwa [GaussianChen.gnorm_natCast] at this
      have hnot_p2 : ¬ p ^ 2 ∣ π.norm.natAbs := fun h2 => by
        have hp_eq : π.norm.natAbs = p ^ 2 := Nat.dvd_antisymm hd h2
        rcases hπp with ⟨q, hq⟩
        have hqn : q.norm.natAbs = 1 := by
          have h1 := congrArg gnorm hq
          rw [GaussianChen.gnorm_natCast, GaussianChen.gnorm_mul] at h1
          have h1' : p ^ 2 = π.norm.natAbs * q.norm.natAbs := h1
          rw [hp_eq] at h1'
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by linarith)
        rcases (GaussianChen.isUnit_iff_gnorm_eq_one q).mpr hqn with ⟨u, hu⟩
        have hm : π = (p : GaussianInt) * (u⁻¹ : GaussianIntˣ) := by rw [hq, ← hu]; simp [mul_assoc]
        have hpre : (p : ℤ) ∣ π.re := ⟨((u⁻¹ : GaussianIntˣ) : GaussianInt).re, by
          have := congrArg Zsqrtd.re hm; simpa [gmul_re] using this⟩
        have hpim : (p : ℤ) ∣ π.im := ⟨((u⁻¹ : GaussianIntˣ) : GaussianInt).im, by
          have := congrArg Zsqrtd.im hm; simpa [gmul_im] using this⟩
        have h1 : (p : ℤ) ∣ (Int.gcd π.re π.im : ℤ) := Int.dvd_coe_gcd hpre hpim
        rw [show Int.gcd π.re π.im = 1 from hprim, Nat.cast_one] at h1
        have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
      rcases (Nat.dvd_prime_pow hp).mp hd with ⟨k, hk2, hkeq⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · simp at hkeq; omega
      · simpa using hkeq
      · exact absurd (by rw [hkeq]) hnot_p2
    have hre_ne0 : (π.re : ZMod p) ≠ 0 := by
      intro h0
      have hpre : (p : ℤ) ∣ π.re := (ZMod.intCast_zmod_eq_zero_iff_dvd π.re p).mp h0
      have hpn : (p : ℤ) ∣ π.norm := by rw [← Int.natAbs_of_nonneg (gnorm_nonneg π), hnorm_p]
      rw [gnorm_eq] at hpn
      have hpim : (p : ℤ) ∣ π.im := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
        ((dvd_add_right (dvd_pow hpre two_ne_zero)).mp hpn)
      have h1 : (p : ℤ) ∣ (Int.gcd π.re π.im : ℤ) := Int.dvd_coe_gcd hpre hpim
      rw [show Int.gcd π.re π.im = 1 from hprim, Nat.cast_one] at h1
      have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
    set x : ZMod p := c * (π.re : ZMod p)⁻¹
    refine ⟨⟨(x.val : ℤ), 0⟩, ?_⟩
    rw [gQuad_of_primitive _ hprim, hnorm_p]
    have hre_eq : ((⟨(x.val : ℤ), 0⟩ : GaussianInt) * star π).re = (x.val : ℤ) * π.re := by
      rw [gmul_re]; simp only [zero_mul, sub_zero]; rfl
    rw [hre_eq]
    have hmod : ((((x.val : ℤ) * π.re) : ℤ) : ZMod p) = ((c.val : ℤ) : ZMod p) := by
      rw [Int.cast_mul]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val, x]
      rw [mul_assoc, inv_mul_cancel₀ hre_ne0, mul_one]
    rw [jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff _ _ p).mp hmod), hleg_c]
  · have hgcd_p : Int.gcd π.re π.im = p := by
      have hd : (Int.gcd π.re π.im) ^ 2 ∣ p ^ 2 := by
        have h1 : gnorm π ∣ p ^ 2 := by
          have := GaussianChen.gnorm_dvd_of_dvd hπp; rwa [GaussianChen.gnorm_natCast] at this
        have h2 : (Int.gcd π.re π.im) ^ 2 ∣ gnorm π := by
          have hna := congrArg Int.natAbs (gnorm_eq_gcd_sq_mul_primPart π)
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna
          exact ⟨(gPrimPart π).norm.natAbs, hna⟩
        exact dvd_trans h2 h1
      exact (hp.eq_one_or_self_of_dvd _ ((Nat.pow_dvd_pow_iff two_ne_zero).mp hd)).resolve_left hprim
    have hbp_n1 : (gPrimPart π).norm.natAbs = 1 := by
      have hd : gnorm π ∣ p ^ 2 := by
        have := GaussianChen.gnorm_dvd_of_dvd hπp; rwa [GaussianChen.gnorm_natCast] at this
      have hna := congrArg Int.natAbs (gnorm_eq_gcd_sq_mul_primPart π)
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, hgcd_p] at hna
      have hd' : p ^ 2 * (gPrimPart π).norm.natAbs ∣ p ^ 2 * 1 := by simpa [gnorm, hna] using hd
      exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hd')
    obtain ⟨x, y, hxy⟩ : ∃ x y : ZMod p, x ^ 2 + y ^ 2 = c := by
      set S₁ : Finset (ZMod p) := Finset.univ.image (fun t : ZMod p => t ^ 2)
      set S₂ : Finset (ZMod p) := Finset.univ.image (fun t : ZMod p => c - t ^ 2)
      have hcard_sq : (p + 1) / 2 ≤ S₁.card := by
        have hsum : ∑ y ∈ S₁, (Finset.univ.filter (fun t : ZMod p => t ^ 2 = y)).card = p := by
          rw [← Finset.card_biUnion]
          · have hu : S₁.biUnion (fun y => Finset.univ.filter (fun t : ZMod p => t ^ 2 = y)) = Finset.univ := by
              ext t; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact ⟨t ^ 2, mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, rfl⟩
            rw [hu, Finset.card_univ, ZMod.card]
          · intro y₁ _ y₂ _ hne_y
            exact Finset.disjoint_left.mpr (fun t ht1 ht2 =>
              hne_y ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2))
        have h0_mem : (0 : ZMod p) ∈ S₁ := mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
        have hS1_pos : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨0, h0_mem⟩
        have h0_card : (Finset.univ.filter (fun t : ZMod p => t ^ 2 = 0)).card = 1 := by
          rw [show Finset.univ.filter (fun t : ZMod p => t ^ 2 = 0) = {0} by ext t; simp,
              Finset.card_singleton]
        have hle2 : ∀ y ∈ S₁.erase 0, (Finset.univ.filter (fun t : ZMod p => t ^ 2 = y)).card ≤ 2 := fun y hy => by
          rcases mem_image.mp (Finset.mem_of_mem_erase hy) with ⟨r, _, rfl⟩
          have hsub : Finset.univ.filter (fun t : ZMod p => t ^ 2 = r ^ 2) ⊆ {r, -r} := fun t ht => by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp ht).2 with h | h <;> simp [h]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have htot : ∑ y ∈ S₁, (Finset.univ.filter (fun t : ZMod p => t ^ 2 = y)).card ≤ 1 + 2 * (S₁.card - 1) := by
          rw [← Finset.add_sum_erase _ _ h0_mem, h0_card]
          have h2 := Finset.sum_le_card_nsmul (S₁.erase 0) _ 2 hle2
          rw [Finset.card_erase_of_mem h0_mem, smul_eq_mul, mul_comm] at h2; omega
        rw [hsum] at htot; omega
      have hcard_S2 : S₂.card = S₁.card := by
        rw [show S₂ = S₁.image (fun z => c - z) by ext z; simp [S₁, S₂],
            Finset.card_image_of_injective _ (fun a b h => by linear_combination -h)]
      have hinter : (S₁ ∩ S₂).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hun := Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp)
        have hle_p : (S₁ ∪ S₂).card ≤ p := by have := Finset.card_le_univ (S₁ ∪ S₂); rwa [ZMod.card] at this
        have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
        omega
      rcases hinter with ⟨z, hz⟩
      rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
      rcases mem_image.mp hz1 with ⟨x, _, hxz⟩
      rcases mem_image.mp hz2 with ⟨y, _, hyz⟩
      exact ⟨x, y, by linear_combination hxz - hyz⟩
    refine ⟨⟨(x.val : ℤ), (y.val : ℤ)⟩, ?_⟩
    unfold gQuad
    rw [hgcd_p, hbp_n1, jacobiSym.one_right, mul_one]
    have hnorm_mod : ((⟨(x.val : ℤ), (y.val : ℤ)⟩ : GaussianInt).norm : ZMod p) = ((c.val : ℤ) : ZMod p) := by
      rw [gnorm_eq]; push_cast; simp only [ZMod.natCast_zmod_val]; exact hxy
    rw [jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff _ _ p).mp hnorm_mod), hleg_c]

/-- Factor a squarefree odd-norm primary `q` (`1 < q.norm`) as `π * q'` with primary prime `π`,
primary squarefree `q'`, `IsRelPrime π q'`, and `q'.norm.natAbs < q.norm.natAbs`. -/
private lemma exists_primary_prime_factor_split {q : GaussianInt} (hq : IsPrimary q)
    (hsqf : gSquarefree q) (hgt1 : 1 < q.norm) :
    ∃ π q' : GaussianInt, IsPrimary π ∧ Prime π ∧ IsPrimary q' ∧ gSquarefree q' ∧
      IsRelPrime π q' ∧ q = π * q' ∧ q'.norm.natAbs < q.norm.natAbs := by
  have hodd := odd_norm_of_isPrimary hq
  have hne := ne_zero_of_odd_norm hodd
  have hnotu : ¬ IsUnit q := by
    rw [GaussianChen.isUnit_iff_gnorm_eq_one]
    have hcast : (q.norm.natAbs : ℤ) = q.norm := Int.natAbs_of_nonneg (gnorm_nonneg q)
    change q.norm.natAbs ≠ 1; omega
  obtain ⟨π₀, hπ₀_pr, hπ₀_dvd⟩ := GaussianChen.exists_prime_and_dvd_of_not_isUnit hne hnotu
  have hπ₀_odd : Odd π₀.norm := by
    rcases hπ₀_dvd with ⟨r, hr⟩; rw [hr, Zsqrtd.norm_mul] at hodd; exact (Int.odd_mul.mp hodd).1
  obtain ⟨π, ⟨⟨u, hu⟩, hπ_prim⟩, _⟩ := exists_unique_primary_assoc_spin hπ₀_odd
  have hπ_pr : Prime π := Associated.prime ⟨u, hu⟩ hπ₀_pr
  have hπ_dvd : π ∣ q := dvd_trans ⟨(u⁻¹ : GaussianIntˣ), by rw [← hu]; simp [mul_assoc]⟩ hπ₀_dvd
  rcases hπ_dvd with ⟨q', hq'⟩
  have hq'_odd : Odd q'.norm := by rw [hq', Zsqrtd.norm_mul] at hodd; exact (Int.odd_mul.mp hodd).2
  have hq'_prim : IsPrimary q' := by
    obtain ⟨q₀, ⟨⟨v, hv⟩, hq₀_prim⟩, _⟩ := exists_unique_primary_assoc_spin hq'_odd
    have hmul_eq : π * q₀ = q := eq_of_associated_primary (isPrimary_mul hπ_prim hq₀_prim) hq
      ⟨v⁻¹, by rw [← hv, hq']; simp [mul_assoc]⟩
    have hq'_eq : q' = q₀ := mul_left_cancel₀ hπ_pr.ne_zero (by rw [← hq', hmul_eq])
    rwa [hq'_eq]
  have hcop : IsRelPrime π q' := fun d hd1 hd2 => by
    by_contra hdu
    have hd0 : d ≠ 0 := fun h0 => hne (by rw [hq']; exact zero_dvd_iff.mp (h0 ▸ dvd_mul_of_dvd_right hd2 π))
    obtain ⟨p', hp', hp'd⟩ := GaussianChen.exists_prime_and_dvd_of_not_isUnit hd0 hdu
    exact (GaussianChen.gSquarefree_iff_forall_prime.mp hsqf).2 p' hp'
      (by rw [sq, hq']; exact mul_dvd_mul (dvd_trans hp'd hd1) (dvd_trans hp'd hd2))
  have hq'_sqf : gSquarefree q' :=
    GaussianChen.gSquarefree_iff_forall_prime.mpr ⟨ne_zero_of_odd_norm hq'_odd, fun p hp hp2 =>
      (GaussianChen.gSquarefree_iff_forall_prime.mp hsqf).2 p hp (by rw [hq']; exact dvd_mul_of_dvd_right hp2 π)⟩
  have hlt : q'.norm.natAbs < q.norm.natAbs := by
    have hmul : q.norm.natAbs = π.norm.natAbs * q'.norm.natAbs := by rw [hq', Zsqrtd.norm_mul, Int.natAbs_mul]
    have hπ2 : 2 ≤ π.norm.natAbs := GaussianChen.gnorm_prime_ge_two hπ_pr
    have hq'pos : 0 < q'.norm.natAbs := (GaussianChen.gnorm_pos_iff q').mpr (ne_zero_of_odd_norm hq'_odd)
    nlinarith
  exact ⟨π, q', hπ_prim, hπ_pr, hq'_prim, hq'_sqf, hcop, hq', hlt⟩

/-- `gGaussSum q 0 = 0` for any squarefree odd-norm primary `q` with `1 < q.norm`. -/
lemma gGaussSum_zero_eq_zero {q : GaussianInt} (hq : IsPrimary q)
    (hsqf : gSquarefree q) (hgt1 : 1 < q.norm) :
    gGaussSum q 0 = 0 := by
  have hodd := odd_norm_of_isPrimary hq
  have hne := ne_zero_of_odd_norm hodd
  obtain ⟨π, q', hπ_prim, hπ_pr, hq'_prim, _, hcop, hq', _⟩ :=
    exists_primary_prime_factor_split hq hsqf hgt1
  obtain ⟨a₀, ha₀⟩ := exists_gQuad_eq_neg_one_of_prime hπ_prim hπ_pr
  obtain ⟨c₁, c₂, hbez⟩ := exists_bezout_of_isRelPrime hcop
  set a := a₀ * (q' * c₂) + 1 * (π * c₁)
  have hga : gQuad a q = -1 := by
    have hm1 : π ∣ a - a₀ := ⟨c₁ * (1 - a₀), by dsimp only [a]; linear_combination a₀ * hbez⟩
    have hm2 : q' ∣ a - 1 := ⟨c₂ * (a₀ - 1), by dsimp only [a]; linear_combination hbez⟩
    rw [hq', gQuad_mul_right a hπ_prim hq'_prim,
        gQuad_mod (odd_norm_of_isPrimary hπ_prim) hm1,
        gQuad_mod (odd_norm_of_isPrimary hq'_prim) hm2,
        ha₀, gQuad_one_left hq'_prim]; ring
  have ha_cop : IsRelPrime a q := fun d hd1 hd2 => by
    by_contra hnot
    have := gQuad_eq_zero_of_not_isRelPrime hq (fun h => hnot (h hd1 hd2)); omega
  have hsum_eq : gGaussSum q 0 = ∑ u ∈ gResSet q, (gQuad u q : ℂ) := by unfold gGaussSum; simp
  rw [hsum_eq]
  have hshift := sum_gResSet_affine hne ha_cop (b := 0) (f := fun u => (gQuad u q : ℂ))
    (fun x y hd => by rw [gQuad_mod hodd hd])
  have hneg : ∑ u ∈ gResSet q, (gQuad (a * u + 0) q : ℂ) = -(∑ u ∈ gResSet q, (gQuad u q : ℂ)) := by
    simp only [add_zero, gQuad_mul_left _ _ hq, hga, Int.cast_neg, neg_one_mul, Finset.sum_neg_distrib]
  have heq : (∑ u ∈ gResSet q, (gQuad u q : ℂ)) = -(∑ u ∈ gResSet q, (gQuad u q : ℂ)) :=
    hshift.symm.trans hneg
  linear_combination (1 / 2 : ℂ) * heq

/-- Additive orthogonality over `gResSet q`: if `¬ q ∣ k`, then
`∑ u ∈ gResSet q, exp(2πi * Re(u * k * star q) / N(q)) = 0`. -/
private lemma sum_gResSet_addChar_eq_zero {q k : GaussianInt} (hq : q ≠ 0) (hndvd : ¬ q ∣ k) :
    ∑ u ∈ gResSet q, Complex.exp (2 * pi * I * (((u * k * star q).re : ℝ) / (q.norm : ℝ))) = 0 := by
  have hnot_re_im : ¬ ((q.norm ∣ (k * star q).re) ∧ (q.norm ∣ (k * star q).im)) := by
    intro ⟨h1, h2⟩
    rcases h1 with ⟨xr, hxr⟩; rcases h2 with ⟨xi, hxi⟩
    have hd : (q.norm : GaussianInt) ∣ k * star q :=
      ⟨⟨xr, xi⟩, by ext <;> simp [hxr, hxi]⟩
    rw [← mul_star_eq_norm] at hd
    rcases hd with ⟨m, hm⟩
    have hsq_ne : star q ≠ 0 := fun h0 => hq (by simpa using congrArg star h0)
    have hkeq : k = q * m := mul_right_cancel₀ hsq_ne (by linear_combination hm)
    exact hndvd ⟨m, hkeq⟩
  obtain ⟨b, hb⟩ : ∃ b : GaussianInt, ¬ (q.norm ∣ (b * k * star q).re) := by
    by_cases h1 : q.norm ∣ (k * star q).re
    · have h2 : ¬ q.norm ∣ (k * star q).im := fun h2 => hnot_re_im ⟨h1, h2⟩
      refine ⟨⟨0, -1⟩, fun hd => h2 ?_⟩
      have hre : ((⟨0, -1⟩ : GaussianInt) * k * star q).re = (k * star q).im := by
        rw [mul_assoc, gmul_re]; ring
      rwa [hre] at hd
    · exact ⟨1, by simpa using h1⟩
  have hqn_pos : 0 < q.norm := by
    have hpos : 0 < q.norm.natAbs := (GaussianChen.gnorm_pos_iff q).mpr hq
    have hcast : (q.norm.natAbs : ℤ) = q.norm := Int.natAbs_of_nonneg (gnorm_nonneg q)
    omega
  have hqn_ne : (q.norm : ℝ) ≠ 0 := by exact_mod_cast hqn_pos.ne'
  set ζ : ℂ := Complex.exp (2 * pi * I * (((b * k * star q).re : ℝ) / (q.norm : ℝ)))
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2pi_ne : (2 * pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq_eq : ((((b * k * star q).re : ℝ) / (q.norm : ℝ)) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc (2 * pi * I : ℂ) * (((b * k * star q).re : ℝ) / (q.norm : ℝ))
          = (n : ℂ) * (2 * pi * I) := by simpa [mul_assoc] using hn
        _ = (2 * pi * I) * (n : ℂ) := by ring
    have hreal : ((b * k * star q).re : ℝ) / (q.norm : ℝ) = (n : ℝ) := by exact_mod_cast hq_eq
    have hint : (b * k * star q).re = q.norm * n := by
      have h1 : ((b * k * star q).re : ℝ) = (q.norm : ℝ) * (n : ℝ) := by
        rw [div_eq_iff hqn_ne] at hreal; linarith
      exact_mod_cast h1
    exact hb ⟨n, hint⟩
  have hshift := sum_gResSet_affine hq (a := 1) (b := b) isRelPrime_one_left
    (f := fun u => Complex.exp (2 * pi * I * (((u * k * star q).re : ℝ) / (q.norm : ℝ))))
    (fun x y hd => gAddChar_periodic hq hd)
  have hfactor : ∑ u ∈ gResSet q,
      Complex.exp (2 * pi * I * ((((1 * u + b) * k * star q).re : ℝ) / (q.norm : ℝ))) =
      ζ * ∑ u ∈ gResSet q,
        Complex.exp (2 * pi * I * (((u * k * star q).re : ℝ) / (q.norm : ℝ))) := by
    rw [mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    have hre : ((1 * u + b) * k * star q).re = (u * k * star q).re + (b * k * star q).re := by
      rw [one_mul, add_mul, add_mul, re_add]
    rw [hre, Int.cast_add, ofReal_add, add_div, mul_add, Complex.exp_add, mul_comm]
  have heq : (1 - ζ) * ∑ u ∈ gResSet q,
      Complex.exp (2 * pi * I * (((u * k * star q).re : ℝ) / (q.norm : ℝ))) = 0 := by
    linear_combination -hshift + hfactor
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hζ_ne1.symm)

/-- For any odd-norm primary Gaussian prime `π` and ANY `k : GaussianInt`,
`‖gGaussSum π k‖ ≤ √(π.norm)`. -/
private lemma norm_gGaussSum_prime_le {π : GaussianInt} (hπ_prim : IsPrimary π)
    (hπ : Prime π) (k : GaussianInt) :
    ‖gGaussSum π k‖ ≤ sqrt (π.norm : ℝ) := by
  have hodd := odd_norm_of_isPrimary hπ_prim
  have hne := ne_zero_of_odd_norm hodd
  have hπn_nn : (0 : ℝ) ≤ (π.norm : ℝ) := by exact_mod_cast gnorm_nonneg π
  have hgt1 : 1 < π.norm := by
    have h1 : 2 ≤ π.norm.natAbs := GaussianChen.gnorm_prime_ge_two hπ
    have hcast : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg (gnorm_nonneg π)
    omega
  have hsqf : gSquarefree π :=
    GaussianChen.gSquarefree_iff_forall_prime.mpr ⟨hne, fun p hp hp2 => by
      rcases hp2 with ⟨m, hm⟩
      have h1 : gnorm p ^ 2 * gnorm m = gnorm π := by
        have := congrArg gnorm hm; simpa [GaussianChen.gnorm_mul, GaussianChen.gnorm_pow] using this.symm
      have hp_dvd : p ∣ π := ⟨p * m, by rw [hm, sq, mul_assoc]⟩
      have hassoc : Associated p π := by
        rcases hp_dvd with ⟨r, hr⟩
        rcases hπ.irreducible.isUnit_or_isUnit hr with hpu | hru
        · exact absurd hpu hp.not_isUnit
        · rcases hru with ⟨u, hu⟩; exact ⟨u, by rw [hr, hu]⟩
      have heq_gn : gnorm p = gnorm π := by
        rcases hassoc with ⟨u, hu⟩
        have := congrArg gnorm hu
        rwa [GaussianChen.gnorm_mul, (GaussianChen.isUnit_iff_gnorm_eq_one _).mp u.isUnit, mul_one] at this
      have hm_pos : 0 < gnorm m := (GaussianChen.gnorm_pos_iff m).mpr (fun h0 => hne (by rw [hm, h0, mul_zero]))
      have hp2_ge : 2 ≤ gnorm π := GaussianChen.gnorm_prime_ge_two hπ
      rw [heq_gn] at h1; nlinarith⟩
  by_cases hkdvd : π ∣ k
  · -- If `π ∣ k`, every additive character is `1`, so `gGaussSum π k = gGaussSum π 0 = 0`!
    have heq0 : gGaussSum π k = gGaussSum π 0 := by
      unfold gGaussSum
      refine sum_congr rfl (fun u _ => congrArg ((gQuad u π : ℂ) * ·) ?_)
      have hd : π ∣ u * k - 0 := by rw [sub_zero]; exact dvd_mul_of_dvd_right hkdvd u
      have hper := gAddChar_periodic (k := 1) hne hd
      simpa [mul_one, zero_mul] using hper
    rw [heq0, gGaussSum_zero_eq_zero hπ_prim hsqf hgt1, norm_zero]
    exact Real.sqrt_nonneg _
  · -- `¬ π ∣ k`: expand `‖gGaussSum π k‖² = gGaussSum π k * conj(gGaussSum π k)`!
    suffices hsq : ‖gGaussSum π k‖ ^ 2 ≤ (π.norm : ℝ) by
      exact Real.le_sqrt_of_sq_le hsq
    have hnorm_sq : (‖gGaussSum π k‖ ^ 2 : ℂ) = gGaussSum π k * starRingEnd ℂ (gGaussSum π k) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    suffices hC : gGaussSum π k * starRingEnd ℂ (gGaussSum π k) = (π.norm : ℂ) by
      have h1 : ((‖gGaussSum π k‖ ^ 2 : ℝ) : ℂ) = ((π.norm : ℝ) : ℂ) := by
        push_cast; rw [hnorm_sq, hC]
      exact_mod_cast (Complex.ofReal_injective h1).le
    have hconj : starRingEnd ℂ (gGaussSum π k) =
        ∑ y ∈ gResSet π, (gQuad y π : ℂ) *
          Complex.exp (2 * pi * I * ((((-y) * k * star π).re : ℝ) / (π.norm : ℝ))) := by
      unfold gGaussSum; rw [map_sum]
      refine sum_congr rfl (fun y _ => ?_)
      rw [map_mul, map_intCast, ← Complex.exp_conj]
      refine congrArg ((gQuad y π : ℂ) * ·) ?_
      have hre : ((-y) * k * star π).re = -((y * k * star π).re) := by rw [neg_mul, neg_mul, Zsqrtd.re_neg]
      rw [hre]; congr 1
      simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
      push_cast; ring
    rw [hconj]
    unfold gGaussSum
    rw [Finset.sum_mul]
    simp_rw [mul_sum]
    have hinner : ∀ x ∈ gResSet π,
        (∑ y ∈ gResSet π,
          ((gQuad x π : ℂ) * Complex.exp (2 * pi * I * (((x * k * star π).re : ℝ) / (π.norm : ℝ)))) *
          ((gQuad y π : ℂ) * Complex.exp (2 * pi * I * ((((-y) * k * star π).re : ℝ) / (π.norm : ℝ))))) =
        if π ∣ x then 0 else
          ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
            Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ))) := fun x _ => by
      by_cases hx : π ∣ x
      · simp only [hx, ↓reduceIte]
        have hx0 : gQuad x π = 0 := gQuad_eq_zero_of_not_isRelPrime hπ_prim (fun h => hπ.not_isUnit (h hx dvd_rfl))
        simp [hx0]
      · simp only [hx, ↓reduceIte]
        have hcop_x : IsRelPrime x π := fun d hd1 hd2 => by
          rcases hπ.irreducible.isUnit_or_isUnit (show π = d * (π / d) by
            rcases hd2 with ⟨r, hr⟩; rw [hr, mul_div_cancel_left₀ _ (fun h0 => hne (by rw [hr, h0, zero_mul]))]) with hdu | hqu
          · exact hdu
          · exfalso
            have hd_assoc : Associated d π := by
              rcases hd2 with ⟨r, hr⟩
              rcases hqu with ⟨u, hu⟩
              have hr_eq : r = (u : GaussianInt) := by
                have h1 : π / d = r := by rw [hr, mul_div_cancel_left₀ _ (fun h0 => hne (by rw [hr, h0, zero_mul]))]
                rw [← h1, ← hu]
              exact ⟨u, by rw [hr, hr_eq]⟩
            exact hx (dvd_trans hd_assoc.symm.dvd hd1)
        have hx_sq : (gQuad x π : ℂ) * (gQuad x π : ℂ) = 1 := by
          have := gQuad_sq_eq_one_of_isRelPrime hπ_prim hcop_x
          have : (gQuad x π : ℂ) ^ 2 = 1 := by exact_mod_cast this
          simpa [sq] using this
        have hshift := sum_gResSet_affine hne (a := x) (b := 0) hcop_x
          (f := fun y => ((gQuad x π : ℂ) * Complex.exp (2 * pi * I * (((x * k * star π).re : ℝ) / (π.norm : ℝ)))) *
            ((gQuad y π : ℂ) * Complex.exp (2 * pi * I * ((((-y) * k * star π).re : ℝ) / (π.norm : ℝ)))))
          (fun y₁ y₂ hd => by
            rw [gQuad_mod hodd hd,
                gAddChar_periodic (x := -y₁) (y := -y₂) hne
                  (by rw [show -y₁ - -y₂ = -(y₁ - y₂) by ring]; exact dvd_neg.mpr hd)])
        rw [← hshift]
        refine sum_congr rfl (fun t _ => ?_)
        rw [add_zero, gQuad_mul_left x t hπ_prim, Int.cast_mul]
        have hexp : Complex.exp (2 * pi * I * (((x * k * star π).re : ℝ) / (π.norm : ℝ))) *
            Complex.exp (2 * pi * I * ((((-(x * t)) * k * star π).re : ℝ) / (π.norm : ℝ))) =
            Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ))) := by
          rw [← Complex.exp_add, ← mul_add, ← add_div]
          have hre : (x * k * star π).re + ((-(x * t)) * k * star π).re = (x * ((1 - t) * k) * star π).re := by
            rw [← re_add]; congr 1; ring
          rw [← ofReal_add, ← Int.cast_add, hre]
        calc ((gQuad x π : ℂ) * Complex.exp (2 * pi * I * (((x * k * star π).re : ℝ) / (π.norm : ℝ)))) *
              ((gQuad x π : ℂ) * (gQuad t π : ℂ) * Complex.exp (2 * pi * I * ((((-(x * t)) * k * star π).re : ℝ) / (π.norm : ℝ))))
            = ((gQuad x π : ℂ) * (gQuad x π : ℂ)) * (gQuad t π : ℂ) *
              (Complex.exp (2 * pi * I * (((x * k * star π).re : ℝ) / (π.norm : ℝ))) *
               Complex.exp (2 * pi * I * ((((-(x * t)) * k * star π).re : ℝ) / (π.norm : ℝ)))) := by ring
          _ = (gQuad t π : ℂ) * Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ))) := by
              rw [hx_sq, one_mul, hexp]
    rw [sum_congr rfl hinner]
    have h0_mem : (0 : GaussianInt) ∈ gResSet π := by
      have hg_pos : 0 < Int.gcd π.re π.im := Nat.pos_of_ne_zero (fun h0 => by
        have := Int.gcd_eq_zero_iff.mp h0; exact hne (Zsqrtd.ext this.1 this.2))
      have hN0_pos : 0 < (gPrimPart π).norm.natAbs :=
        (GaussianChen.gnorm_pos_iff _).mpr (fun h0 => hne (by rw [← gPrimPart_spec π, h0, mul_zero]))
      simp only [gResSet, mem_image, mem_product, mem_range]
      exact ⟨(0, 0), ⟨by positivity, hg_pos⟩, rfl⟩
    have hdvd_iff_zero : ∀ x ∈ gResSet π, π ∣ x ↔ x = 0 := fun x hx =>
      ⟨fun hd => gResSet_inj_mod hne hx h0_mem (by simpa using hd), fun h0 => by simp [h0]⟩
    have hrew : (∑ x ∈ gResSet π, if π ∣ x then (0 : ℂ) else
        ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
          Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) =
        ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
          ((∑ x ∈ gResSet π, Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) - 1) := by
      have h1 : ∀ x ∈ gResSet π,
          (if π ∣ x then (0 : ℂ) else
            ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
              Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) =
          (if x = 0 then (0 : ℂ) else
            ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
              Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) :=
        fun x hx => by simp [hdvd_iff_zero x hx]
      rw [sum_congr rfl h1, ← Finset.add_sum_erase _ _ h0_mem]
      simp only [↓reduceIte, zero_add]
      have h2 : ∑ x ∈ (gResSet π).erase 0, (if x = 0 then (0 : ℂ) else
          ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
            Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) =
          ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
            ∑ x ∈ (gResSet π).erase 0, Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ))) := by
        have h2a : ∀ x ∈ (gResSet π).erase 0,
            (if x = 0 then (0 : ℂ) else
              ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
                Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) =
            ∑ t ∈ gResSet π, (gQuad t π : ℂ) *
              Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ))) :=
          fun x hx => by simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
        rw [sum_congr rfl h2a, Finset.sum_comm]
        refine sum_congr rfl (fun t _ => by rw [mul_sum])
      rw [h2]
      refine sum_congr rfl (fun t _ => ?_)
      congr 1
      have hsub := Finset.add_sum_erase (gResSet π)
        (fun x => Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) h0_mem
      simp only [zero_mul, Zsqrtd.re_zero, Int.cast_zero, zero_div, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero] at hsub
      linear_combination hsub
    rw [hrew]
    have hsplit : (∑ t ∈ gResSet π, (gQuad t π : ℂ) *
        ((∑ x ∈ gResSet π, Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ)))) - 1)) =
        (∑ t ∈ gResSet π, (gQuad t π : ℂ) *
          (∑ x ∈ gResSet π, Complex.exp (2 * pi * I * (((x * ((1 - t) * k) * star π).re : ℝ) / (π.norm : ℝ))))) -
        (∑ t ∈ gResSet π, (gQuad t π : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl (fun t _ => by ring)
    rw [hsplit]
    have hsum_q0 : (∑ t ∈ gResSet π, (gQuad t π : ℂ)) = 0 := by
      have h0 := gGaussSum_zero_eq_zero hπ_prim hsqf hgt1
      unfold gGaussSum at h0; simpa using h0
    rw [hsum_q0, sub_zero]
    set t₁ := gModRep π 1
    have ht1_mem : t₁ ∈ gResSet π := gModRep_mem hne 1
    rw [Finset.sum_eq_single t₁]
    · have hd1 : π ∣ 1 - t₁ := gModRep_dvd hne 1
      have hgt1_eq : gQuad t₁ π = 1 := by
        rw [← gQuad_mod hodd hd1, gQuad_one_left hπ_prim]
      have hS1 : ∑ x ∈ gResSet π, Complex.exp (2 * pi * I * (((x * ((1 - t₁) * k) * star π).re : ℝ) / (π.norm : ℝ))) =
          (π.norm : ℂ) := by
        have hterm : ∀ x ∈ gResSet π,
            Complex.exp (2 * pi * I * (((x * ((1 - t₁) * k) * star π).re : ℝ) / (π.norm : ℝ))) = 1 := fun x _ => by
          have hd : π ∣ x * ((1 - t₁) * k) - 0 := by
            rw [sub_zero]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd1 k) x
          have hp := gAddChar_periodic (k := 1) hne hd
          simpa [mul_one, zero_mul] using hp
        rw [sum_congr rfl hterm, sum_const, card_gResSet, nsmul_eq_mul, mul_one]
        have hcast : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg (gnorm_nonneg π)
        rw [← Int.cast_natCast (R := ℂ), hcast]
      rw [hgt1_eq, Int.cast_one, one_mul, hS1]
    · intro t ht htne
      have hnd1 : ¬ π ∣ 1 - t := fun hd => htne (gModRep_eq_of_mem_dvd hne ht hd).symm
      have hnd : ¬ π ∣ (1 - t) * k := fun hd => by
        rcases hπ.dvd_or_dvd hd with h1 | h2
        · exact hnd1 h1
        · exact hkdvd h2
      rw [sum_gResSet_addChar_eq_zero hne hnd, mul_zero]
    · intro habs; exact absurd ht1_mem habs

/-- Multiplicativity of `‖gGaussSum q k‖` for coprime odd-norm primary `q₁, q₂`. -/
private lemma norm_gGaussSum_mul_coprime {q₁ q₂ : GaussianInt} (hq₁ : IsPrimary q₁) (hq₂ : IsPrimary q₂)
    (hcop : IsRelPrime q₁ q₂) (k : GaussianInt) :
    ‖gGaussSum (q₁ * q₂) k‖ = ‖gGaussSum q₁ k‖ * ‖gGaussSum q₂ k‖ := by
  have hodd₁ := odd_norm_of_isPrimary hq₁
  have hodd₂ := odd_norm_of_isPrimary hq₂
  have hne₁ := ne_zero_of_odd_norm hodd₁
  have hne₂ := ne_zero_of_odd_norm hodd₂
  have hq12 := isPrimary_mul hq₁ hq₂
  have hodd12 := odd_norm_of_isPrimary hq12
  have hne12 := ne_zero_of_odd_norm hodd12
  have hcrt : gGaussSum (q₁ * q₂) k =
      ((gQuad q₂ q₁ * gQuad q₁ q₂ : ℤ) : ℂ) * gGaussSum q₁ k * gGaussSum q₂ k := by
    unfold gGaussSum
    have hbij : ∑ u ∈ gResSet (q₁ * q₂), (gQuad u (q₁ * q₂) : ℂ) *
        Complex.exp (2 * pi * I * (((u * k * star (q₁ * q₂)).re : ℝ) / ((q₁ * q₂).norm : ℝ))) =
        ∑ p ∈ gResSet q₁ ×ˢ gResSet q₂,
          (gQuad (p.1 * q₂ + p.2 * q₁) (q₁ * q₂) : ℂ) *
            Complex.exp (2 * pi * I * ((((p.1 * q₂ + p.2 * q₁) * k * star (q₁ * q₂)).re : ℝ) / ((q₁ * q₂).norm : ℝ))) := by
      symm
      refine Finset.sum_nbij (fun p => gModRep (q₁ * q₂) (p.1 * q₂ + p.2 * q₁)) ?_ ?_ ?_ ?_
      · intro p _; exact gModRep_mem hne12 _
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hd1 := gModRep_dvd hne12 (p₁.1 * q₂ + p₁.2 * q₁)
        have hd2 := gModRep_dvd hne12 (p₂.1 * q₂ + p₂.2 * q₁)
        rw [heq] at hd1
        have hdiff : q₁ * q₂ ∣ (p₁.1 - p₂.1) * q₂ + (p₁.2 - p₂.2) * q₁ := by
          have : (p₁.1 - p₂.1) * q₂ + (p₁.2 - p₂.2) * q₁ =
              (p₁.1 * q₂ + p₁.2 * q₁ - gModRep (q₁ * q₂) (p₂.1 * q₂ + p₂.2 * q₁)) -
              (p₂.1 * q₂ + p₂.2 * q₁ - gModRep (q₁ * q₂) (p₂.1 * q₂ + p₂.2 * q₁)) := by ring
          rw [this]; exact dvd_sub hd1 hd2
        have hd_q1 : q₁ ∣ (p₁.1 - p₂.1) * q₂ := by
          have h1 : q₁ ∣ (p₁.1 - p₂.1) * q₂ + (p₁.2 - p₂.2) * q₁ := dvd_trans (dvd_mul_right q₁ q₂) hdiff
          exact (dvd_add_left (dvd_mul_left q₁ _)).mp h1
        have hd_q2 : q₂ ∣ (p₁.2 - p₂.2) * q₁ := by
          have h2 : q₂ ∣ (p₁.1 - p₂.1) * q₂ + (p₁.2 - p₂.2) * q₁ := dvd_trans (dvd_mul_left q₂ q₁) hdiff
          exact (dvd_add_right (dvd_mul_left q₂ _)).mp h2
        have h1eq : p₁.1 = p₂.1 := gResSet_inj_mod hne₁ (mem_product.mp hp₁).1 (mem_product.mp hp₂).1
          (hcop.dvd_of_dvd_mul_right hd_q1)
        have h2eq : p₁.2 = p₂.2 := gResSet_inj_mod hne₂ (mem_product.mp hp₁).2 (mem_product.mp hp₂).2
          (hcop.symm.dvd_of_dvd_mul_right hd_q2)
        exact Prod.ext h1eq h2eq
      · intro v hv
        obtain ⟨c₁, c₂, hbez⟩ := exists_bezout_of_isRelPrime hcop
        set u₁ := gModRep q₁ (v * c₂)
        set u₂ := gModRep q₂ (v * c₁)
        refine ⟨(u₁, u₂), mem_product.mpr ⟨gModRep_mem hne₁ _, gModRep_mem hne₂ _⟩, ?_⟩
        refine gModRep_eq_of_mem_dvd hne12 hv ?_
        have hrew : u₁ * q₂ + u₂ * q₁ - v = -((v * c₂ - u₁) * q₂) - (v * c₁ - u₂) * q₁ := by
          linear_combination v * hbez
        rw [hrew]
        exact dvd_sub (dvd_neg.mpr (mul_dvd_mul (gModRep_dvd hne₁ (v * c₂)) dvd_rfl))
          (by rw [mul_comm q₁ q₂]; exact mul_dvd_mul (gModRep_dvd hne₂ (v * c₁)) dvd_rfl)
      · intro p _
        have hd := gModRep_dvd hne12 (p.1 * q₂ + p.2 * q₁)
        rw [gQuad_mod hodd12 hd, gAddChar_periodic hne12 hd]
    rw [hbij, Finset.sum_product]
    have hrhs : (((gQuad q₂ q₁ * gQuad q₁ q₂ : ℤ) : ℂ) *
        ∑ u₁ ∈ gResSet q₁, (gQuad u₁ q₁ : ℂ) * Complex.exp (2 * pi * I * (((u₁ * k * star q₁).re : ℝ) / (q₁.norm : ℝ)))) *
        (∑ u₂ ∈ gResSet q₂, (gQuad u₂ q₂ : ℂ) * Complex.exp (2 * pi * I * (((u₂ * k * star q₂).re : ℝ) / (q₂.norm : ℝ)))) =
        ∑ u₁ ∈ gResSet q₁, ∑ u₂ ∈ gResSet q₂,
          ((gQuad q₂ q₁ * gQuad q₁ q₂ : ℤ) : ℂ) *
            ((gQuad u₁ q₁ : ℂ) * Complex.exp (2 * pi * I * (((u₁ * k * star q₁).re : ℝ) / (q₁.norm : ℝ)))) *
            ((gQuad u₂ q₂ : ℂ) * Complex.exp (2 * pi * I * (((u₂ * k * star q₂).re : ℝ) / (q₂.norm : ℝ)))) := by
      rw [mul_assoc, Finset.sum_mul, mul_sum]
      refine sum_congr rfl (fun u₁ _ => ?_)
      rw [mul_sum, mul_sum]
      refine sum_congr rfl (fun u₂ _ => by ring)
    rw [hrhs]
    refine sum_congr rfl (fun u₁ _ => sum_congr rfl (fun u₂ _ => ?_))
    have hgq : gQuad (u₁ * q₂ + u₂ * q₁) (q₁ * q₂) =
        gQuad q₂ q₁ * gQuad q₁ q₂ * gQuad u₁ q₁ * gQuad u₂ q₂ := by
      rw [gQuad_mul_right _ hq₁ hq₂]
      have hm1 : gQuad (u₁ * q₂ + u₂ * q₁) q₁ = gQuad (u₁ * q₂) q₁ :=
        gQuad_mod hodd₁ ⟨u₂, by ring⟩
      have hm2 : gQuad (u₁ * q₂ + u₂ * q₁) q₂ = gQuad (u₂ * q₁) q₂ :=
        gQuad_mod hodd₂ ⟨u₁, by ring⟩
      rw [hm1, hm2, gQuad_mul_left _ _ hq₁, gQuad_mul_left _ _ hq₂]; ring
    have hqn1_ne : (q₁.norm : ℝ) ≠ 0 := by
      have : 0 < q₁.norm.natAbs := (GaussianChen.gnorm_pos_iff q₁).mpr hne₁
      have : (q₁.norm.natAbs : ℤ) = q₁.norm := Int.natAbs_of_nonneg (gnorm_nonneg q₁)
      exact_mod_cast (by omega : q₁.norm ≠ 0)
    have hqn2_ne : (q₂.norm : ℝ) ≠ 0 := by
      have : 0 < q₂.norm.natAbs := (GaussianChen.gnorm_pos_iff q₂).mpr hne₂
      have : (q₂.norm.natAbs : ℤ) = q₂.norm := Int.natAbs_of_nonneg (gnorm_nonneg q₂)
      exact_mod_cast (by omega : q₂.norm ≠ 0)
    have hexp_split :
        (((u₁ * q₂ + u₂ * q₁) * k * star (q₁ * q₂)).re : ℝ) / ((q₁ * q₂).norm : ℝ) =
        ((u₁ * k * star q₁).re : ℝ) / (q₁.norm : ℝ) + ((u₂ * k * star q₂).re : ℝ) / (q₂.norm : ℝ) := by
      have hmul_id : (u₁ * q₂ + u₂ * q₁) * k * star (q₁ * q₂) =
          (q₂.norm : GaussianInt) * (u₁ * k * star q₁) + (q₁.norm : GaussianInt) * (u₂ * k * star q₂) := by
        rw [star_mul]
        calc (u₁ * q₂ + u₂ * q₁) * k * (star q₂ * star q₁)
            = (q₂ * star q₂) * (u₁ * k * star q₁) + (q₁ * star q₁) * (u₂ * k * star q₂) := by ring
          _ = _ := by rw [mul_star_eq_norm, mul_star_eq_norm]
      have hre : ((u₁ * q₂ + u₂ * q₁) * k * star (q₁ * q₂)).re =
          q₂.norm * (u₁ * k * star q₁).re + q₁.norm * (u₂ * k * star q₂).re := by
        rw [hmul_id, re_add, gmul_re, gmul_re]; simp
      rw [hre, Zsqrtd.norm_mul]
      push_cast; field_simp [hqn1_ne, hqn2_ne]
    dsimp only
    rw [hgq, show ((((u₁ * q₂ + u₂ * q₁) * k * star (q₁ * q₂)).re : ℝ) : ℂ) / (((q₁ * q₂).norm : ℝ) : ℂ) =
        ((((u₁ * q₂ + u₂ * q₁) * k * star (q₁ * q₂)).re : ℝ) / ((q₁ * q₂).norm : ℝ) : ℝ) by push_cast; rfl,
        hexp_split, ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring
  rw [hcrt, norm_mul, norm_mul]
  have hq1_sq : gQuad q₂ q₁ ^ 2 = 1 := gQuad_sq_eq_one_of_isRelPrime hq₁ hcop.symm
  have hq2_sq : gQuad q₁ q₂ ^ 2 = 1 := gQuad_sq_eq_one_of_isRelPrime hq₂ hcop
  have hnorm1 : ‖((gQuad q₂ q₁ * gQuad q₁ q₂ : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    have hsq : (((gQuad q₂ q₁ * gQuad q₁ q₂ : ℤ) : ℝ)) ^ 2 = 1 := by
      have : (gQuad q₂ q₁ * gQuad q₁ q₂) ^ 2 = 1 := by rw [mul_pow, hq1_sq, hq2_sq, one_mul]
      exact_mod_cast this
    have habs : |((gQuad q₂ q₁ * gQuad q₁ q₂ : ℤ) : ℝ)| ^ 2 = 1 := by rw [sq_abs]; exact hsq
    nlinarith [abs_nonneg ((gQuad q₂ q₁ * gQuad q₁ q₂ : ℤ) : ℝ)]
  rw [hnorm1, one_mul]

/-- **2D Gauss Sum Bound**: for ALL squarefree odd-norm primary `q` and ALL `k : GaussianInt`,
`‖gGaussSum q k‖ ≤ sqrt (q.norm : ℝ)`. -/
lemma norm_gGaussSum_le_sqrt {q : GaussianInt} (hq : IsPrimary q)
    (hsqf : gSquarefree q) (k : GaussianInt) :
    ‖gGaussSum q k‖ ≤ sqrt (q.norm : ℝ) := by
  suffices hall : ∀ n : ℕ, ∀ q : GaussianInt, q.norm.natAbs = n →
      IsPrimary q → gSquarefree q → ‖gGaussSum q k‖ ≤ sqrt (q.norm : ℝ) from
    hall q.norm.natAbs q rfl hq hsqf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hqn hqp hqsq
    have hodd := odd_norm_of_isPrimary hqp
    by_cases h1 : q.norm = 1
    · have hq1 : q = 1 := eq_of_associated_primary hqp isPrimary_one
        (associated_one_iff_isUnit.mpr (isUnit_iff_dvd_one.mpr ⟨star q, by rw [mul_star_eq_norm, h1]; rfl⟩))
      subst hq1
      have hres1 : gResSet 1 = {0} := by
        have h0 : (0 : GaussianInt) ∈ gResSet 1 := by
          simp only [gResSet, mem_image, mem_product, mem_range]
          exact ⟨(0, 0), ⟨by decide, by decide⟩, rfl⟩
        have hc1 : (gResSet 1).card = 1 := by rw [card_gResSet]; decide
        exact Finset.card_eq_one.mp hc1 |>.elim (fun x hx => by rw [hx] at h0; rw [← Finset.mem_singleton.mp h0] at hx; exact hx)
      unfold gGaussSum; rw [hres1, Finset.sum_singleton, gQuad_one_right]; simp [gnorm_eq]
    · have hgt1 : 1 < q.norm := by
        have hnn := gnorm_nonneg q
        have hgn := (GaussianChen.gnorm_pos_iff q).mpr (ne_zero_of_odd_norm hodd)
        change 0 < q.norm.natAbs at hgn
        have hcast := Int.natAbs_of_nonneg hnn; omega
      obtain ⟨π, q', hπ_prim, hπ_pr, hq'_prim, hq'_sqf, hcop, hq', hlt⟩ :=
        exists_primary_prime_factor_split hqp hqsq hgt1
      rw [hq', norm_gGaussSum_mul_coprime hπ_prim hq'_prim hcop k, Zsqrtd.norm_mul, Int.cast_mul,
          Real.sqrt_mul (by exact_mod_cast gnorm_nonneg π)]
      exact mul_le_mul (norm_gGaussSum_prime_le hπ_prim hπ_pr k)
        (ih q'.norm.natAbs (by omega) q' rfl hq'_prim hq'_sqf) (norm_nonneg _) (Real.sqrt_nonneg _)

/-! ### Section 3: 2D Gaussian Poisson Summation for `gQuad` & Diagonal Pair Count -/

/-- **2D Shifted Gaussian Poisson Summation for `gQuad` on a mod-4 congruence class**:
for squarefree odd-norm primary `q` with `1 < q.norm`, ANY `r : GaussianInt`, and ANY `T > 0`:
`‖∑' w, if 4 ∣ (w - r) then exp(-π N(w) / T) * gQuad w q else 0‖ ≤ 16 * √(q.norm)`. -/
lemma gaussian_poisson_gQuad_mod4_bound {q : GaussianInt} {T : ℝ}
    (hq : IsPrimary q) (hsqf : gSquarefree q) (hgt1 : 1 < q.norm)
    (hT : 0 < T) (r : GaussianInt) :
    ‖∑' w : GaussianInt, if (4 : GaussianInt) ∣ w - r then
        (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0‖ ≤
      16 * sqrt (q.norm : ℝ) := by
  have hodd := odd_norm_of_isPrimary hq
  have hne := ne_zero_of_odd_norm hodd
  have hqn_pos : (0 : ℝ) < (q.norm : ℝ) := by exact_mod_cast (show (0 : ℤ) < q.norm by omega)
  set α : ℝ := 16 * (q.norm : ℝ) / T
  have hα : 0 < α := by positivity
  have h2d_shift : ∀ u : GaussianInt,
      ∑' m : GaussianInt,
        (Real.exp (-pi * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) / T) : ℂ) =
      ((α⁻¹ : ℝ) : ℂ) *
        ∑' h : GaussianInt,
          (Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
            Complex.exp (2 * pi * I *
              ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)))) := fun u => by
    set v : GaussianInt := r + 4 * u
    set ξx : ℝ := ((v * star q).re : ℝ) / (4 * (q.norm : ℝ))
    set ξy : ℝ := ((v * star q).im : ℝ) / (4 * (q.norm : ℝ))
    have hnorm_id : ∀ m : GaussianInt,
        (((v + 4 * q * m).norm : ℤ) : ℝ) / T =
        α * ((ξx + (m.re : ℝ)) ^ 2 + (ξy + (m.im : ℝ)) ^ 2) := fun m => by
      have hmul : (v + 4 * q * m) * star q = v * star q + (4 * q.norm : GaussianInt) * m := by
        calc (v + 4 * q * m) * star q = v * star q + 4 * (q * star q) * m := by ring
          _ = _ := by rw [mul_star_eq_norm]
      have hre : ((v + 4 * q * m) * star q).re = (v * star q).re + 4 * q.norm * m.re := by
        rw [hmul, re_add, gmul_re]; simp
      have him : ((v + 4 * q * m) * star q).im = (v * star q).im + 4 * q.norm * m.im := by
        rw [hmul, im_add, gmul_im]; simp
      have hnq : ((v + 4 * q * m).norm : ℝ) * (q.norm : ℝ) = (((v + 4 * q * m) * star q).norm : ℝ) := by
        rw [Zsqrtd.norm_mul, norm_star_eq]; push_cast; rfl
      have hnq' : (((v + 4 * q * m) * star q).norm : ℝ) =
          (((v * star q).re : ℝ) + 4 * (q.norm : ℝ) * (m.re : ℝ)) ^ 2 +
          (((v * star q).im : ℝ) + 4 * (q.norm : ℝ) * (m.im : ℝ)) ^ 2 := by
        rw [gnorm_eq, hre, him]; push_cast; ring
      have hTne : T ≠ 0 := hT.ne'
      have hqne : (q.norm : ℝ) ≠ 0 := hqn_pos.ne'
      dsimp only [α, ξx, ξy]
      have h1 : ((v + 4 * q * m).norm : ℝ) =
          16 * (q.norm : ℝ) * ((((v * star q).re : ℝ) / (4 * (q.norm : ℝ)) + (m.re : ℝ)) ^ 2 +
            (((v * star q).im : ℝ) / (4 * (q.norm : ℝ)) + (m.im : ℝ)) ^ 2) := by
        apply mul_right_cancel₀ hqne; rw [hnq, hnq']; field_simp [hqne]; ring
      rw [h1]; field_simp [hTne]
    have hsum1 : ∀ x : ℝ, Summable (fun n : ℤ =>
        ‖Complex.exp (-(pi * α : ℂ) * ((x + (n : ℝ)) : ℂ) ^ 2)‖) := fun x => by
      have hbound : ∀ n : ℤ, ‖Complex.exp (-(pi * α : ℂ) * ((x + (n : ℝ)) : ℂ) ^ 2)‖ =
          Real.exp (-pi * α * (x + (n : ℝ)) ^ 2) := fun n => by
        rw [Complex.norm_exp]; congr 1
        have : (-(pi * α : ℂ) * ((x + (n : ℝ)) : ℂ) ^ 2) =
            ((-pi * α * (x + (n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      simp_rw [hbound]
      refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_)
        ((summable_exp_neg_pi_mul_int_sq (half_pos hα)).mul_left (Real.exp (pi * α * x ^ 2)))
      rw [← exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : (n : ℝ) ^ 2 / 2 - x ^ 2 ≤ (x + (n : ℝ)) ^ 2 := by nlinarith [sq_nonneg (2 * x + (n : ℝ))]
      nlinarith [mul_pos Real.pi_pos hα]
    have hsum2 : ∀ x : ℝ, Summable (fun k : ℤ =>
        ‖Complex.exp (-(pi / α : ℂ) * (k : ℂ) ^ 2) *
          Complex.exp (2 * pi * I * (k : ℂ) * (x : ℂ))‖) := fun x => by
      have hnorm : ∀ k : ℤ, ‖Complex.exp (-(pi / α : ℂ) * (k : ℂ) ^ 2) *
          Complex.exp (2 * pi * I * (k : ℂ) * (x : ℂ))‖ =
          Real.exp (-pi * α⁻¹ * (k : ℝ) ^ 2) := fun k => by
        rw [norm_mul, Complex.norm_exp, show 2 * pi * I * (k : ℂ) * (x : ℂ) =
            2 * pi * I * (((k : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
            norm_exp_two_pi_I_mul_real, mul_one]
        congr 1
        have : (-(pi / α : ℂ) * (k : ℂ) ^ 2) = ((-pi * α⁻¹ * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
          push_cast; rw [div_eq_mul_inv]; ring
        rw [this, Complex.ofReal_re]
      simp_rw [hnorm]
      exact summable_exp_neg_pi_mul_int_sq (inv_pos.mpr hα)
    rw [← gEquivProd.tsum_eq]
    have hlhs_prod : (∑' p : ℤ × ℤ,
        (Real.exp (-pi * (((v + 4 * q * gEquivProd p).norm : ℤ) : ℝ) / T) : ℂ)) =
        (∑' n₁ : ℤ, Complex.exp (-(pi * α : ℂ) * ((ξx + (n₁ : ℝ)) : ℂ) ^ 2)) *
        (∑' n₂ : ℤ, Complex.exp (-(pi * α : ℂ) * ((ξy + (n₂ : ℝ)) : ℂ) ^ 2)) := by
      rw [tsum_mul_tsum_of_summable_norm (hsum1 ξx) (hsum1 ξy)]
      refine tsum_congr (fun p => ?_)
      rw [← Complex.exp_add, show -pi * (((v + 4 * q * gEquivProd p).norm : ℤ) : ℝ) / T =
          -pi * ((((v + 4 * q * gEquivProd p).norm : ℤ) : ℝ) / T) by ring, hnorm_id (gEquivProd p),
          ofReal_exp]
      congr 1; rw [show (gEquivProd p).re = p.1 from rfl, show (gEquivProd p).im = p.2 from rfl]
      push_cast; ring
    rw [hlhs_prod, gaussian_poisson_1d_shift hα ξx, gaussian_poisson_1d_shift hα ξy]
    have hinv_sq : ((sqrt α)⁻¹ : ℂ) * ((sqrt α)⁻¹ : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt hα.le]
    have hmul_rhs :
        (((sqrt α)⁻¹ : ℂ) * ∑' k₁ : ℤ, Complex.exp (-(pi / α : ℂ) * (k₁ : ℂ) ^ 2) *
            Complex.exp (2 * pi * I * (k₁ : ℂ) * (ξx : ℂ))) *
        (((sqrt α)⁻¹ : ℂ) * ∑' k₂ : ℤ, Complex.exp (-(pi / α : ℂ) * (k₂ : ℂ) ^ 2) *
            Complex.exp (2 * pi * I * (k₂ : ℂ) * (ξy : ℂ))) =
        ((α⁻¹ : ℝ) : ℂ) * ∑' p : ℤ × ℤ,
          (Complex.exp (-(pi / α : ℂ) * (p.1 : ℂ) ^ 2) *
            Complex.exp (2 * pi * I * (p.1 : ℂ) * (ξx : ℂ))) *
          (Complex.exp (-(pi / α : ℂ) * (p.2 : ℂ) ^ 2) *
            Complex.exp (2 * pi * I * (p.2 : ℂ) * (ξy : ℂ))) := by
      rw [← tsum_mul_tsum_of_summable_norm (hsum2 ξx) (hsum2 ξy)]
      set S₁ := ∑' k₁ : ℤ, Complex.exp (-(pi / α : ℂ) * (k₁ : ℂ) ^ 2) *
          Complex.exp (2 * pi * I * (k₁ : ℂ) * (ξx : ℂ))
      set S₂ := ∑' k₂ : ℤ, Complex.exp (-(pi / α : ℂ) * (k₂ : ℂ) ^ 2) *
          Complex.exp (2 * pi * I * (k₂ : ℂ) * (ξy : ℂ))
      calc (((sqrt α)⁻¹ : ℂ) * S₁) * (((sqrt α)⁻¹ : ℂ) * S₂)
          = (((sqrt α)⁻¹ : ℂ) * ((sqrt α)⁻¹ : ℂ)) * (S₁ * S₂) := by ring
        _ = ((α⁻¹ : ℝ) : ℂ) * (S₁ * S₂) := by rw [hinv_sq]
    rw [hmul_rhs]; congr 1; rw [← gEquivProd.tsum_eq]
    refine tsum_congr (fun p => ?_)
    have hdot : (p.1 : ℝ) * ξx + (p.2 : ℝ) * ξy =
        ((v * star (gEquivProd p) * star q).re : ℝ) / (4 * (q.norm : ℝ)) := by
      have hre_dot : (v * star (gEquivProd p) * star q).re =
          p.1 * (v * star q).re + p.2 * (v * star q).im := by
        rw [show v * star (gEquivProd p) * star q = (v * star q) * star (gEquivProd p) by ring, gmul_re,
            show (star (gEquivProd p)).re = p.1 from rfl, show (star (gEquivProd p)).im = -p.2 from rfl]; ring
      rw [hre_dot]; dsimp only [ξx, ξy]; push_cast; ring
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [gEquivProd_norm p, show ((((v * star (gEquivProd p) * star q).re : ℝ) : ℂ) / (4 * ((q.norm : ℝ) : ℂ))) =
        ((((v * star (gEquivProd p) * star q).re : ℝ) / (4 * (q.norm : ℝ)) : ℝ) : ℂ) by push_cast; rfl, ← hdot]
    push_cast; ring
  have hlhs_eq : (∑' w : GaussianInt, if (4 : GaussianInt) ∣ w - r then
        (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0) =
      ∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
        ∑' m : GaussianInt, (Real.exp (-pi * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) / T) : ℂ) := by
    have hstep1 : (∑' w : GaussianInt, if (4 : GaussianInt) ∣ w - r then
          (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0) =
        ∑' z : GaussianInt, (Real.exp (-pi * (((r + 4 * z).norm : ℤ) : ℝ) / T) * (gQuad (r + 4 * z) q : ℝ) : ℂ) := by
      let S : Set GaussianInt := {w | (4 : GaussianInt) ∣ w - r}
      have hsub : (∑' w : GaussianInt, if (4 : GaussianInt) ∣ w - r then
            (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0) =
          ∑' w : S, (Real.exp (-pi * (w.1.norm : ℝ) / T) * (gQuad w.1 q : ℝ) : ℂ) := by
        rw [← tsum_subtype_eq_of_support_subset (s := S) (fun w hw => by
          by_contra h
          have hnd : ¬ (4 : GaussianInt) ∣ w - r := h
          exact hw (by simp [hnd]))]
        refine tsum_congr (fun w => by have hw2 : (4 : GaussianInt) ∣ w.1 - r := w.2; simp [hw2])
      let e4 : GaussianInt ≃ S :=
        { toFun := fun z => ⟨r + 4 * z, ⟨z, by ring⟩⟩
          invFun := fun w => (w.1 - r) / 4
          left_inv := fun z => by
            dsimp only; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by decide : (4 : GaussianInt) ≠ 0)]
          right_inv := fun w => Subtype.ext (by
            rcases w.2 with ⟨z, hz⟩; dsimp only
            rw [hz, mul_div_cancel_left₀ _ (by decide : (4 : GaussianInt) ≠ 0)]; linear_combination -hz) }
      rw [hsub, ← e4.tsum_eq]; rfl
    rw [hstep1]
    have hsplit_u : ∀ u ∈ gResSet q,
        Summable (fun m : GaussianInt =>
          (Real.exp (-pi * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) / T) : ℂ)) := fun u _ => by
      refine Summable.of_norm_bounded (g := fun m : GaussianInt =>
        Real.exp (pi * (((r + 4 * u).norm : ℤ) : ℝ) / T) *
          Real.exp (-pi * (α / 2) * (m.norm : ℝ)))
        ((summable_exp_neg_pi_gnorm (half_pos hα)).mul_left _) (fun m => ?_)
      rw [norm_real, Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hid2 : ∀ a b : GaussianInt, 2 * (a + b).norm + 2 * a.norm - b.norm = (2 * a + b).norm := fun a b => by
        rw [gnorm_eq, gnorm_eq, gnorm_eq, gnorm_eq, re_add, im_add,
            re_add, im_add, gmul_re, gmul_im]; simp; ring
      have hpar : (4 * q * m).norm ≤ 2 * (r + 4 * u + 4 * q * m).norm + 2 * (r + 4 * u).norm := by
        linarith [hid2 (r + 4 * u) (4 * q * m), gnorm_nonneg (2 * (r + 4 * u) + 4 * q * m)]
      have hparR : 16 * (q.norm : ℝ) * (m.norm : ℝ) ≤
          2 * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) + 2 * (((r + 4 * u).norm : ℤ) : ℝ) := by
        have h4qm : ((4 * q * m).norm : ℝ) = 16 * (q.norm : ℝ) * (m.norm : ℝ) := by
          rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, show (4 : GaussianInt).norm = 16 by rw [gnorm_eq]; norm_num]
          push_cast; ring
        rw [← h4qm]; exact_mod_cast hpar
      have hpi := mul_le_mul_of_nonneg_left hparR (div_pos Real.pi_pos hT).le
      have hrew1 : pi / T * (16 * (q.norm : ℝ) * (m.norm : ℝ)) =
          2 * (pi * (α / 2) * (m.norm : ℝ)) := by dsimp only [α]; ring
      have hrew2 : pi / T * (2 * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) +
          2 * (((r + 4 * u).norm : ℤ) : ℝ)) =
          2 * (pi * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) / T +
            pi * (((r + 4 * u).norm : ℤ) : ℝ) / T) := by ring
      have hneg1 : -pi * (α / 2) * (m.norm : ℝ) = -(pi * (α / 2) * (m.norm : ℝ)) := by ring
      have hneg2 : -pi * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) / T =
          -(pi * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) / T) := by ring
      linarith
    have hfiber : (∑' z : GaussianInt,
          (Real.exp (-pi * (((r + 4 * z).norm : ℤ) : ℝ) / T) * (gQuad (r + 4 * z) q : ℝ) : ℂ)) =
        ∑ u ∈ gResSet q, ∑' m : GaussianInt,
          (Real.exp (-pi * (((r + 4 * (u + q * m)).norm : ℤ) : ℝ) / T) * (gQuad (r + 4 * (u + q * m)) q : ℝ) : ℂ) := by
      let e : {u // u ∈ gResSet q} × GaussianInt ≃ GaussianInt :=
        { toFun := fun p => p.1.1 + q * p.2
          invFun := fun z => (⟨gModRep q z, gModRep_mem hne z⟩, (z - gModRep q z) / q)
          left_inv := fun p => by
            have hu_eq : gModRep q (p.1.1 + q * p.2) = p.1.1 :=
              gModRep_eq_of_mem_dvd hne p.1.2 ⟨p.2, by ring⟩
            refine Prod.ext (Subtype.ext hu_eq) ?_
            dsimp only; rw [hu_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
          right_inv := fun z => by
            rcases gModRep_dvd hne z with ⟨m, hm⟩
            dsimp only; rw [hm, mul_div_cancel_left₀ _ hne]; linear_combination -hm }
      rw [← e.tsum_eq]
      have hsum_row : ∀ u : {u // u ∈ gResSet q}, Summable (fun m : GaussianInt =>
          (Real.exp (-pi * (((r + 4 * (u.1 + q * m)).norm : ℤ) : ℝ) / T) *
            (gQuad (r + 4 * (u.1 + q * m)) q : ℝ) : ℂ)) := fun u => by
        have hrew : ∀ m : GaussianInt,
            (Real.exp (-pi * (((r + 4 * (u.1 + q * m)).norm : ℤ) : ℝ) / T) *
              (gQuad (r + 4 * (u.1 + q * m)) q : ℝ) : ℂ) =
            (gQuad (r + 4 * u.1) q : ℂ) *
              (Real.exp (-pi * (((r + 4 * u.1 + 4 * q * m).norm : ℤ) : ℝ) / T) : ℂ) := fun m => by
          rw [gQuad_mod hodd (a₁ := r + 4 * (u.1 + q * m)) (a₂ := r + 4 * u.1) ⟨4 * m, by ring⟩,
              show r + 4 * (u.1 + q * m) = r + 4 * u.1 + 4 * q * m by ring]
          push_cast; ring
        simp_rw [hrew]; exact (hsplit_u u.1 u.2).mul_left _
      have hsum_prod : Summable (fun p : {u // u ∈ gResSet q} × GaussianInt =>
          (Real.exp (-pi * (((r + 4 * (p.1.1 + q * p.2)).norm : ℤ) : ℝ) / T) *
            (gQuad (r + 4 * (p.1.1 + q * p.2)) q : ℝ) : ℂ)) := by
        have h1 : Summable (fun p : {u // u ∈ gResSet q} × GaussianInt =>
            ‖(Real.exp (-pi * (((r + 4 * (p.1.1 + q * p.2)).norm : ℤ) : ℝ) / T) *
              (gQuad (r + 4 * (p.1.1 + q * p.2)) q : ℝ) : ℂ)‖) := by
          rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
          refine ⟨fun u => ?_, Summable.of_finite⟩
          have hs_re : Summable (fun m : GaussianInt =>
              Real.exp (-pi * (((r + 4 * u.1 + 4 * q * m).norm : ℤ) : ℝ) / T)) :=
            (Complex.reCLM.summable (hsplit_u u.1 u.2)).congr (fun m => Complex.ofReal_re _)
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs_re
          rw [show r + 4 * (u.1 + q * m) = r + 4 * u.1 + 4 * q * m by ring,
              norm_mul, norm_real, norm_real,
              Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
          have hq1 : |(gQuad (r + 4 * u.1 + 4 * q * m) q : ℝ)| ≤ 1 := by exact_mod_cast gQuad_abs_le_one _ _
          exact (mul_le_mul_of_nonneg_left hq1 (exp_pos _).le).trans_eq (mul_one _)
        exact h1.of_norm
      change (∑' p : {u // u ∈ gResSet q} × GaussianInt,
          (Real.exp (-pi * (((r + 4 * (p.1.1 + q * p.2)).norm : ℤ) : ℝ) / T) *
            (gQuad (r + 4 * (p.1.1 + q * p.2)) q : ℝ) : ℂ)) = _
      rw [hsum_prod.tsum_prod' hsum_row, tsum_fintype, ← Finset.sum_attach (gResSet q)]; rfl
    rw [hfiber]
    refine sum_congr rfl (fun u _ => ?_)
    have hmul_out : ∀ m : GaussianInt,
        (Real.exp (-pi * (((r + 4 * (u + q * m)).norm : ℤ) : ℝ) / T) *
          (gQuad (r + 4 * (u + q * m)) q : ℝ) : ℂ) =
        (gQuad (r + 4 * u) q : ℂ) *
          (Real.exp (-pi * (((r + 4 * u + 4 * q * m).norm : ℤ) : ℝ) / T) : ℂ) := fun m => by
      rw [gQuad_mod hodd (a₁ := r + 4 * (u + q * m)) (a₂ := r + 4 * u) ⟨4 * m, by ring⟩,
          show r + 4 * (u + q * m) = r + 4 * u + 4 * q * m by ring]
      push_cast; ring
    simp_rw [hmul_out]; rw [tsum_mul_left]
  rw [hlhs_eq]; simp_rw [h2d_shift]
  have hs_exp_inv : Summable (fun h : GaussianInt => Real.exp (-pi * α⁻¹ * (h.norm : ℝ))) :=
    summable_exp_neg_pi_gnorm (inv_pos.mpr hα)
  have hsum_h : ∀ u ∈ gResSet q, Summable (fun h : GaussianInt =>
      (gQuad (r + 4 * u) q : ℂ) * (((α⁻¹ : ℝ) : ℂ) *
        ((Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))))))) := fun u _ => by
    refine Summable.of_norm_bounded (g := fun h : GaussianInt => α⁻¹ * Real.exp (-pi * α⁻¹ * (h.norm : ℝ)))
      (hs_exp_inv.mul_left _) (fun h => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, norm_real, norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hα.le), Real.norm_of_nonneg (exp_pos _).le,
        show ((((r + 4 * u) * star h * star q).re : ℝ) : ℂ) / (4 * ((q.norm : ℝ) : ℂ)) =
          ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)) : ℝ) by push_cast; rfl,
        norm_exp_two_pi_I_mul_real, mul_one, div_eq_mul_inv]
    have hq_le1 : |(gQuad (r + 4 * u) q : ℝ)| ≤ 1 := by exact_mod_cast gQuad_abs_le_one _ _
    exact (mul_le_mul_of_nonneg_right hq_le1 (by positivity)).trans_eq (one_mul _)
  have hswap : (∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
      (((α⁻¹ : ℝ) : ℂ) * ∑' h : GaussianInt,
        (Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)))))) =
      ∑' h : GaussianInt, ((α⁻¹ : ℝ) : ℂ) * (Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
        ∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)))) := by
    have h1 : ∀ u ∈ gResSet q,
        (gQuad (r + 4 * u) q : ℂ) * (((α⁻¹ : ℝ) : ℂ) * ∑' h : GaussianInt,
          (Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
            Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))))) =
        ∑' h : GaussianInt, (gQuad (r + 4 * u) q : ℂ) * (((α⁻¹ : ℝ) : ℂ) *
          ((Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
            Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)))))) :=
      fun u _ => by rw [← tsum_mul_left, ← tsum_mul_left]
    rw [sum_congr rfl h1, ← Summable.tsum_finsetSum hsum_h]
    refine tsum_congr (fun h => by rw [mul_sum]; refine sum_congr rfl (fun u _ => by ring))
  rw [hswap]
  have hq_odd_nat : Odd q.norm.natAbs := by
    have hcast := Int.natAbs_of_nonneg (gnorm_nonneg q); rcases hodd with ⟨t, ht⟩; exact ⟨q.norm.natAbs / 2, by omega⟩
  have hcop4 : IsRelPrime (4 : GaussianInt) q := fun d hd4 hdq => by
    have hd_n : d.norm.natAbs ∣ 2 ^ 4 := by
      have := GaussianChen.gnorm_dvd_of_dvd hd4
      rwa [show gnorm (4 : GaussianInt) = 2 ^ 4 by rw [gnorm, gnorm_eq]; norm_num] at this
    have hd_odd : Odd d.norm.natAbs := hq_odd_nat.of_dvd_nat (GaussianChen.gnorm_dvd_of_dvd hdq)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd_n with ⟨j, _, hjeq⟩
    have hj0 : j = 0 := by
      by_contra h0; have h2d : 2 ∣ d.norm.natAbs := by rw [hjeq]; exact dvd_pow_self 2 h0
      rcases hd_odd with ⟨t, ht⟩; rcases h2d with ⟨s, hs⟩; omega
    exact (GaussianChen.isUnit_iff_gnorm_eq_one d).mpr (by change d.norm.natAbs = 1; rw [hjeq, hj0, pow_zero])
  obtain ⟨inv4, hinv4⟩ : ∃ inv4 : ℤ, q.norm ∣ 4 * inv4 - 1 := by
    have hbez := Int.gcd_eq_gcd_ab (4 : ℤ) q.norm
    have hg1 : Int.gcd (4 : ℤ) q.norm = 1 := by
      rw [Int.gcd_def, show (4 : ℤ).natAbs = 4 by rfl]; exact (Nat.coprime_two_left.mpr hq_odd_nat).pow_left 2
    rw [hg1, Nat.cast_one] at hbez
    exact ⟨Int.gcdA (4 : ℤ) q.norm, ⟨-Int.gcdB (4 : ℤ) q.norm, by linarith⟩⟩
  have hinner_bound : ∀ h : GaussianInt,
      ‖∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))))‖ ≤
        if h = 0 then 0 else sqrt (q.norm : ℝ) := fun h => by
    by_cases hh : h = 0
    · subst hh; simp only [star_zero, mul_zero, zero_mul, Zsqrtd.re_zero, Int.cast_zero, zero_div,
        Complex.ofReal_zero, Complex.exp_zero, mul_one, ↓reduceIte]
      have hsh := sum_gResSet_affine hne hcop4 (b := r) (f := fun v => (gQuad v q : ℂ))
        (fun x y hd => by rw [gQuad_mod hodd hd])
      rw [show (∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ)) = ∑ v ∈ gResSet q, (gQuad v q : ℂ) by
          simpa [add_comm] using hsh]
      have h0 := gGaussSum_zero_eq_zero hq hsqf hgt1; unfold gGaussSum at h0
      rw [show (∑ v ∈ gResSet q, (gQuad v q : ℂ)) = 0 by simpa using h0, norm_zero]
    · simp only [hh, ↓reduceIte]
      set φ₀ : ℝ := ((r * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)) -
          ((inv4 * (r * star h * star q).re : ℝ) / (q.norm : ℝ))
      set c₀ : ℂ := Complex.exp (2 * pi * I * (φ₀ : ℂ))
      have hc0_norm : ‖c₀‖ = 1 := norm_exp_two_pi_I_mul_real φ₀
      have hrel : (∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))))) =
          c₀ * gGaussSum q ((inv4 : GaussianInt) * star h) := by
        have hsh := sum_gResSet_affine hne hcop4 (b := r)
          (f := fun v => (gQuad v q : ℂ) *
            Complex.exp (2 * pi * I * (((v * ((inv4 : GaussianInt) * star h) * star q).re : ℝ) / (q.norm : ℝ))))
          (fun x y hd => by rw [gQuad_mod hodd hd, gAddChar_periodic hne hd])
        unfold gGaussSum; rw [← hsh, mul_sum]
        refine sum_congr rfl (fun u _ => ?_)
        rw [add_comm (4 * u) r]
        have hrew_exp : Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)))) =
            c₀ * Complex.exp (2 * pi * I * ((((r + 4 * u) * ((inv4 : GaussianInt) * star h) * star q).re : ℝ) / (q.norm : ℝ))) := by
          dsimp only [c₀]; rw [← Complex.exp_add, ← mul_add]
          rcases hinv4 with ⟨t, ht⟩
          have h1 : (((r + 4 * u) * ((inv4 : GaussianInt) * star h) * star q).re : ℤ) =
              inv4 * (r * star h * star q).re + (4 * inv4) * (u * star h * star q).re := by
            have hmul : (r + 4 * u) * ((inv4 : GaussianInt) * star h) * star q =
                (inv4 : GaussianInt) * (r * star h * star q) + ((4 * inv4 : ℤ) : GaussianInt) * (u * star h * star q) := by
              push_cast; ring
            rw [hmul, re_add, gmul_re, gmul_re]; simp
          have h2 : (((r + 4 * u) * star h * star q).re : ℤ) =
              (r * star h * star q).re + 4 * (u * star h * star q).re := by
            have hmul : (r + 4 * u) * star h * star q =
                r * star h * star q + (4 : GaussianInt) * (u * star h * star q) := by ring
            rw [hmul, re_add, gmul_re]; simp
          have hdiff_int : ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))) =
              (φ₀ + ((((r + 4 * u) * ((inv4 : GaussianInt) * star h) * star q).re : ℝ) / (q.norm : ℝ))) +
              ((-(t * (u * star h * star q).re) : ℤ) : ℝ) := by
            have htR : (4 : ℝ) * (inv4 : ℝ) - 1 = (q.norm : ℝ) * (t : ℝ) := by exact_mod_cast ht
            have hqne : (q.norm : ℝ) ≠ 0 := hqn_pos.ne'
            dsimp only [φ₀]; rw [h1, h2]; push_cast; field_simp [hqne]
            linear_combination -4 * ((u * star h * star q).re : ℝ) * htR
          rw [show ((((r + 4 * u) * star h * star q).re : ℝ) : ℂ) / (4 * ((q.norm : ℝ) : ℂ)) =
              ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ)) : ℝ) by push_cast; rfl,
              hdiff_int, ofReal_add, mul_add, Complex.exp_add,
              Complex.ofReal_intCast, exp_two_pi_I_mul_int, mul_one]
          congr 1; push_cast; ring
        rw [hrew_exp]; ring
      rw [hrel, norm_mul, hc0_norm, one_mul]
      exact norm_gGaussSum_le_sqrt hq hsqf _
  have hs_rhs : Summable (fun h : GaussianInt =>
      if h = 0 then (0 : ℝ) else α⁻¹ * Real.exp (-pi * α⁻¹ * (h.norm : ℝ)) * sqrt (q.norm : ℝ)) :=
    Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity)
      (fun h => by
        by_cases hh : h = 0
        · simp only [hh, ↓reduceIte]; positivity
        · simp only [hh, ↓reduceIte]; exact le_rfl)
      ((hs_exp_inv.mul_left α⁻¹).mul_right (sqrt (q.norm : ℝ)))
  have hnorm_le : ∀ h : GaussianInt,
      ‖((α⁻¹ : ℝ) : ℂ) * (Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
        ∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))))‖ ≤
      if h = 0 then (0 : ℝ) else α⁻¹ * Real.exp (-pi * α⁻¹ * (h.norm : ℝ)) * sqrt (q.norm : ℝ) := fun h => by
    rw [norm_mul, norm_mul, norm_real, norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hα.le), Real.norm_of_nonneg (exp_pos _).le]
    have h1 := mul_le_mul_of_nonneg_left (hinner_bound h) (by positivity : 0 ≤ α⁻¹ * Real.exp (-pi / α * (h.norm : ℝ)))
    by_cases hh : h = 0
    · simp only [hh, ↓reduceIte, mul_zero] at h1 ⊢; exact h1
    · simp only [hh, ↓reduceIte] at h1 ⊢; simpa [div_eq_mul_inv] using h1
  calc ‖∑' h : GaussianInt, ((α⁻¹ : ℝ) : ℂ) * (Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
        ∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))))‖
      ≤ ∑' h : GaussianInt, ‖((α⁻¹ : ℝ) : ℂ) * (Real.exp (-pi / α * (h.norm : ℝ)) : ℂ) *
        ∑ u ∈ gResSet q, (gQuad (r + 4 * u) q : ℂ) *
          Complex.exp (2 * pi * I * ((((r + 4 * u) * star h * star q).re : ℝ) / (4 * (q.norm : ℝ))))‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hs_rhs)
    _ ≤ ∑' h : GaussianInt, (if h = 0 then (0 : ℝ) else α⁻¹ * Real.exp (-pi * α⁻¹ * (h.norm : ℝ)) * sqrt (q.norm : ℝ)) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hs_rhs).tsum_le_tsum hnorm_le hs_rhs
    _ = (α⁻¹ * ∑' h : GaussianInt, (if h = 0 then (0 : ℝ) else Real.exp (-pi * α⁻¹ * (h.norm : ℝ)))) * sqrt (q.norm : ℝ) := by
        rw [← tsum_mul_left, ← tsum_mul_right]; refine tsum_congr (fun h => by split_ifs <;> ring)
    _ ≤ 16 * sqrt (q.norm : ℝ) :=
        mul_le_mul_of_nonneg_right (gaussian_2d_nonzero_weighted_le (inv_pos.mpr hα)) (Real.sqrt_nonneg _)

/-! ### Section 4: Universal `gQuad` Off-Diagonal Bound & Separated Bilinear Bound -/

private lemma dvd_four_iff (z : GaussianInt) :
    (4 : GaussianInt) ∣ z ↔ 4 ∣ z.re ∧ 4 ∣ z.im := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨⟨m.re, by have := congrArg Zsqrtd.re hm; simpa [gmul_re] using this⟩,
           ⟨m.im, by have := congrArg Zsqrtd.im hm; simpa [gmul_im] using this⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

private lemma isPrimary_iff_mod4 (w : GaussianInt) :
    IsPrimary w ↔ (4 : GaussianInt) ∣ w - 1 ∨ (4 : GaussianInt) ∣ w - ⟨3, 2⟩ := by
  unfold IsPrimary
  rw [dvd_four_iff, dvd_four_iff]
  simp only [re_sub, im_sub, Zsqrtd.re_one, Zsqrtd.im_one, sub_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hre : w.re % 4 = 1
    · left; exact ⟨⟨(w.re - 1) / 4, by omega⟩, ⟨w.im / 4, by omega⟩⟩
    · right; exact ⟨⟨(w.re - 3) / 4, by omega⟩, ⟨(w.im - 2) / 4, by omega⟩⟩
  · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩) <;> refine ⟨by omega, by omega, by omega⟩

private lemma not_both_mod4 (w : GaussianInt) :
    ¬ ((4 : GaussianInt) ∣ w - 1 ∧ (4 : GaussianInt) ∣ w - ⟨3, 2⟩) := by
  rw [dvd_four_iff, dvd_four_iff]
  simp only [re_sub, im_sub, Zsqrtd.re_one, Zsqrtd.im_one]
  rintro ⟨⟨⟨a, ha⟩, _⟩, ⟨⟨b, hb⟩, _⟩⟩; omega

private lemma isPrimary_mul_left_iff {d w : GaussianInt} (hd : IsPrimary d) :
    IsPrimary (d * w) ↔ IsPrimary w := by
  refine ⟨fun hdw => ?_, isPrimary_mul hd⟩
  have hodd_w : Odd w.norm := by
    have h := odd_norm_of_isPrimary hdw; rw [Zsqrtd.norm_mul] at h; exact (Int.odd_mul.mp h).2
  obtain ⟨w₀, ⟨⟨u, hu⟩, hw₀⟩, _⟩ := exists_unique_primary_assoc_spin hodd_w
  have heq : d * w = d * w₀ := eq_of_associated_primary hdw (isPrimary_mul hd hw₀)
    ⟨u, by rw [← hu]; ring⟩
  rwa [mul_left_cancel₀ (ne_zero_of_odd_norm (odd_norm_of_isPrimary hd)) heq]

lemma isPrimary_star_iff (w : GaussianInt) : IsPrimary (star w) ↔ IsPrimary w := by
  unfold IsPrimary
  have hre : (star w).re = w.re := rfl
  have him : (star w).im = -w.im := rfl
  rw [hre, him]; constructor <;> (rintro ⟨h1, h2, h3⟩; refine ⟨by omega, by omega, by omega⟩)

lemma gQuad_star_eq (u v : GaussianInt) : gQuad (star u) (star v) = gQuad u v := by
  unfold gQuad
  have hgcd : Int.gcd (star v).re (star v).im = Int.gcd v.re v.im := by
    change Int.gcd v.re (-v.im) = Int.gcd v.re v.im; simp [Int.gcd_neg]
  have hgp : gPrimPart (star v) = star (gPrimPart v) := by
    unfold gPrimPart; rw [hgcd]; ext
    · rfl
    · change (-v.im) / (Int.gcd v.re v.im : ℤ) = -(v.im / (Int.gcd v.re v.im : ℤ))
      exact Int.neg_ediv_of_dvd (Int.gcd_dvd_right v.re v.im)
  rw [hgcd, hgp, norm_star_eq, norm_star_eq, star_star]
  have hre : (star u * gPrimPart v).re = (u * star (gPrimPart v)).re := by
    rw [gmul_re, gmul_re]; change u.re * (gPrimPart v).re - (-u.im) * (gPrimPart v).im =
      u.re * (gPrimPart v).re - u.im * (-(gPrimPart v).im); ring
  rw [hre]

lemma gQuad_symm_star {u v : GaussianInt} (hu : IsPrimary u) (hv : IsPrimary v) :
    gQuad u (star v) = gQuad v (star u) := by
  rw [gQuad_symm_primary hu ((isPrimary_star_iff v).mpr hv), ← gQuad_star_eq, star_star]

lemma exists_primary_sqf_mul_sq {a : GaussianInt} (ha : IsPrimary a) :
    ∃ q s : GaussianInt, IsPrimary q ∧ IsPrimary s ∧ gSquarefree q ∧ a = q * s ^ 2 := by
  suffices hall : ∀ n : ℕ, ∀ a : GaussianInt, a.norm.natAbs = n → IsPrimary a →
      ∃ q s : GaussianInt, IsPrimary q ∧ IsPrimary s ∧ gSquarefree q ∧ a = q * s ^ 2 from
    hall a.norm.natAbs a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a han hap
    by_cases hsqf : gSquarefree a
    · exact ⟨a, 1, hap, isPrimary_one, hsqf, by ring⟩
    · have hodd := odd_norm_of_isPrimary hap
      have hne := ne_zero_of_odd_norm hodd
      rw [GaussianChen.gSquarefree_iff_forall_prime] at hsqf
      push Not at hsqf
      obtain ⟨p, hp, hp2⟩ := hsqf hne
      have hp_odd : Odd p.norm := by
        rcases hp2 with ⟨r, hr⟩; rw [hr, sq, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hodd
        exact (Int.odd_mul.mp (Int.odd_mul.mp hodd).1).1
      obtain ⟨π, ⟨⟨u, hu⟩, hπ_prim⟩, _⟩ := exists_unique_primary_assoc_spin hp_odd
      have hπ_pr : Prime π := Associated.prime ⟨u, hu⟩ hp
      have hπ2_dvd : π ^ 2 ∣ a := by
        rcases hp2 with ⟨r, hr⟩
        refine ⟨(u⁻¹ : GaussianIntˣ) ^ 2 * r, ?_⟩
        rw [hr, ← hu]; simp [sq, mul_assoc, mul_left_comm, mul_comm]
      rcases hπ2_dvd with ⟨a', ha'⟩
      have ha'_prim : IsPrimary a' := (isPrimary_mul_left_iff (by rw [sq]; exact isPrimary_mul hπ_prim hπ_prim)).mp (ha' ▸ hap)
      have hlt : a'.norm.natAbs < n := by
        have hmul : a.norm.natAbs = π.norm.natAbs ^ 2 * a'.norm.natAbs := by
          rw [ha', Zsqrtd.norm_mul, sq, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul, sq]
        have hπ2 : 2 ≤ π.norm.natAbs := GaussianChen.gnorm_prime_ge_two hπ_pr
        have ha'pos : 0 < a'.norm.natAbs := (GaussianChen.gnorm_pos_iff a').mpr (ne_zero_of_odd_norm (odd_norm_of_isPrimary ha'_prim))
        have hsq4 : 4 ≤ π.norm.natAbs ^ 2 := by nlinarith
        nlinarith
      obtain ⟨q, s', hq, hs', hqsq, ha'eq⟩ := ih a'.norm.natAbs hlt a' rfl ha'_prim
      exact ⟨q, π * s', hq, isPrimary_mul hπ_prim hs', hqsq, by rw [ha', ha'eq]; ring⟩

private lemma sum_gDivisors_gMu_dvd_eq {s : GaussianInt} (hs : IsPrimary s) (w : GaussianInt) :
    ∑ d ∈ gDivisors s, (if d ∣ w then gMu d else 0) =
      if IsRelPrime w s then 1 else 0 := by
  have hs_ne := ne_zero_of_odd_norm (odd_norm_of_isPrimary hs)
  set g := EuclideanDomain.gcd w s
  have hg_ne : g ≠ 0 := fun h0 => hs_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right w s))
  rw [← Finset.sum_filter]
  have hfilt : (gDivisors s).filter (fun d => d ∣ w) = gDivisors g := by
    ext d; simp only [Finset.mem_filter, GaussianChen.mem_gDivisors]
    exact ⟨fun ⟨⟨_, hp, hds⟩, hdw⟩ => ⟨hg_ne, hp, EuclideanDomain.dvd_gcd hdw hds⟩,
           fun ⟨_, hp, hdg⟩ => ⟨⟨hs_ne, hp, dvd_trans hdg (EuclideanDomain.gcd_dvd_right w s)⟩,
             dvd_trans hdg (EuclideanDomain.gcd_dvd_left w s)⟩⟩
  rw [hfilt, GaussianChen.sum_gDivisors_gMu hg_ne]
  have hiff : IsUnit g ↔ IsRelPrime w s :=
    ⟨fun hu d hdw hds => isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hdw hds) hu,
     fun hcop => hcop (EuclideanDomain.gcd_dvd_left w s) (EuclideanDomain.gcd_dvd_right w s)⟩
  simp [hiff]

/-- **Universal `T`-Uniform Off-Diagonal Bound**: for ALL squarefree odd-norm primary `q` (`1 < q.norm`),
odd-norm primary `s`, and `T > 0`:
`‖∑' w primary, exp(-π N(w) / T) * gQuad w (q * s²)‖ ≤ 32 * gTau s * √N(q)`. -/
lemma gaussian_weighted_gQuad_offdiag_bound {q s : GaussianInt} {T : ℝ}
    (hq : IsPrimary q) (hs : IsPrimary s) (hsqf : gSquarefree q)
    (hgt1 : 1 < q.norm) (hT : 0 < T) :
    ‖∑' w : GaussianInt, if IsPrimary w then
        (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w (q * s ^ 2) : ℝ) : ℂ) else 0‖ ≤
      32 * (gTau s : ℝ) * sqrt (q.norm : ℝ) := by
  have hrew : ∀ w : GaussianInt,
      (if IsPrimary w then (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w (q * s ^ 2) : ℝ) : ℂ) else 0) =
      ∑ d ∈ gDivisors s, (gMu d : ℂ) *
        (if IsPrimary w ∧ d ∣ w then (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0) := fun w => by
    by_cases hw : IsPrimary w
    · simp only [hw, true_and, ↓reduceIte]
      have hgq : gQuad w (q * s ^ 2) = gQuad w q * (if IsRelPrime w s then 1 else 0) := by
        rw [sq, gQuad_mul_right w hq (isPrimary_mul hs hs), gQuad_mul_right w hs hs, ← sq]
        by_cases hc : IsRelPrime w s
        · simp [hc, gQuad_sq_eq_one_of_isRelPrime hs hc]
        · simp [hc, gQuad_eq_zero_of_not_isRelPrime hs hc]
      rw [hgq, ← sum_gDivisors_gMu_dvd_eq hs w, Int.cast_mul, Int.cast_sum, ofReal_mul,
          Complex.ofReal_sum, ← mul_assoc, mul_sum]
      refine sum_congr rfl (fun d _ => by
        by_cases hd : d ∣ w
        · simp only [hd, ↓reduceIte]; push_cast; ring
        · simp [hd])
    · simp [hw]
  simp_rw [hrew]
  have hs_d : ∀ d ∈ gDivisors s, Summable (fun w : GaussianInt =>
      (gMu d : ℂ) *
        (if IsPrimary w ∧ d ∣ w then (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0)) := fun d _ => by
    refine Summable.of_norm_bounded (g := fun w : GaussianInt => Real.exp (-pi * T⁻¹ * (w.norm : ℝ)))
      (summable_exp_neg_pi_gnorm (inv_pos.mpr hT)) (fun w => ?_)
    have hmu1 : ‖(gMu d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; unfold gMu; split_ifs <;> simp
    rw [norm_mul]
    by_cases hc : IsPrimary w ∧ d ∣ w
    · simp only [hc, and_self, ↓reduceIte, norm_mul, norm_real, Real.norm_of_nonneg (exp_pos _).le,
        Real.norm_eq_abs]
      have hq1 : |(gQuad w q : ℝ)| ≤ 1 := by exact_mod_cast gQuad_abs_le_one w q
      have h1 : Real.exp (-pi * (w.norm : ℝ) / T) * |(gQuad w q : ℝ)| ≤ Real.exp (-pi * T⁻¹ * (w.norm : ℝ)) := by
        rw [show -pi * T⁻¹ * (w.norm : ℝ) = -pi * (w.norm : ℝ) / T by ring]
        exact (mul_le_mul_of_nonneg_left hq1 (exp_pos _).le).trans_eq (mul_one _)
      exact (mul_le_mul hmu1 h1 (by positivity) zero_le_one).trans_eq (one_mul _)
    · simp only [hc, ↓reduceIte, norm_zero, mul_zero]; positivity
  rw [Summable.tsum_finsetSum hs_d]
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∀ d ∈ gDivisors s,
      ‖∑' w : GaussianInt, (gMu d : ℂ) *
        (if IsPrimary w ∧ d ∣ w then (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0)‖ ≤
        32 * sqrt (q.norm : ℝ) := fun d hd => by
    rw [tsum_mul_left, norm_mul]
    have hmu1 : ‖(gMu d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; unfold gMu; split_ifs <;> simp
    have hd_dvd_s : d ∣ s := (GaussianChen.mem_gDivisors.mp hd).2.2
    have hd_odd : Odd d.norm := by
      rcases hd_dvd_s with ⟨r, hr⟩
      have h := odd_norm_of_isPrimary hs; rw [hr, Zsqrtd.norm_mul] at h; exact (Int.odd_mul.mp h).1
    obtain ⟨d', ⟨⟨u, hu⟩, hd'_prim⟩, _⟩ := exists_unique_primary_assoc_spin hd_odd
    have hd'_ne : d' ≠ 0 := ne_zero_of_odd_norm (odd_norm_of_isPrimary hd'_prim)
    have hd'_pos : (0 : ℝ) < (d'.norm : ℝ) := by
      have hpos : 0 < d'.norm.natAbs := (GaussianChen.gnorm_pos_iff d').mpr hd'_ne
      have hcast : (d'.norm.natAbs : ℤ) = d'.norm := Int.natAbs_of_nonneg (gnorm_nonneg d')
      exact_mod_cast (by omega : (0 : ℤ) < d'.norm)
    have hd_iff : ∀ w : GaussianInt, d ∣ w ↔ d' ∣ w := fun w =>
      ⟨fun h => dvd_trans ⟨(u⁻¹ : GaussianIntˣ), by rw [← hu]; simp [mul_assoc]⟩ h,
       fun h => dvd_trans ⟨u, hu.symm⟩ h⟩
    let S : Set GaussianInt := {w | d' ∣ w}
    let ed : GaussianInt ≃ S :=
      { toFun := fun w' => ⟨d' * w', dvd_mul_right d' w'⟩
        invFun := fun w => w.1 / d'
        left_inv := fun w' => by dsimp only; exact mul_div_cancel_left₀ w' hd'_ne
        right_inv := fun w => Subtype.ext (by rcases w.2 with ⟨w', hw'⟩; dsimp only; rw [hw', mul_div_cancel_left₀ _ hd'_ne]) }
    have hreindex : (∑' w : GaussianInt, if IsPrimary w ∧ d ∣ w then
          (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0) =
        (gQuad d' q : ℂ) * ∑' w' : GaussianInt, if IsPrimary w' then
          (Real.exp (-pi * (w'.norm : ℝ) / (T / (d'.norm : ℝ))) * (gQuad w' q : ℝ) : ℂ) else 0 := by
      have hsub : (∑' w : GaussianInt, if IsPrimary w ∧ d ∣ w then
            (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0) =
          ∑' w : S, if IsPrimary w.1 then (Real.exp (-pi * (w.1.norm : ℝ) / T) * (gQuad w.1 q : ℝ) : ℂ) else 0 := by
        rw [← tsum_subtype_eq_of_support_subset (s := S) (fun w hw => by
          by_contra h; have hnd : ¬ d ∣ w := fun hdw => h ((hd_iff w).mp hdw); exact hw (by simp [hnd]))]
        refine tsum_congr (fun w => by have hdw : d ∣ w.1 := (hd_iff w.1).mpr w.2; simp [hdw])
      rw [hsub, ← ed.tsum_eq, ← tsum_mul_left]
      refine tsum_congr (fun w' => ?_)
      change (if IsPrimary (d' * w') then
          (Real.exp (-pi * ((d' * w').norm : ℝ) / T) * (gQuad (d' * w') q : ℝ) : ℂ) else 0) = _
      by_cases hw' : IsPrimary w'
      · have hdw' : IsPrimary (d' * w') := (isPrimary_mul_left_iff hd'_prim).mpr hw'
        simp only [hw', hdw', ↓reduceIte, Zsqrtd.norm_mul, Int.cast_mul, gQuad_mul_left d' w' hq]
        rw [show -pi * ((d'.norm : ℝ) * (w'.norm : ℝ)) / T = -pi * (w'.norm : ℝ) / (T / (d'.norm : ℝ)) by
          field_simp [hT.ne', hd'_pos.ne']]
        push_cast; ring
      · have hndw' : ¬ IsPrimary (d' * w') := fun h => hw' ((isPrimary_mul_left_iff hd'_prim).mp h)
        simp [hw', hndw']
    rw [hreindex, norm_mul]
    set T' : ℝ := T / (d'.norm : ℝ)
    have hT' : 0 < T' := div_pos hT hd'_pos
    have hsumm : ∀ r : GaussianInt, Summable (fun w' : GaussianInt =>
        if (4 : GaussianInt) ∣ w' - r then
          (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0) := fun r => by
      refine Summable.of_norm_bounded (g := fun w' => Real.exp (-pi * T'⁻¹ * (w'.norm : ℝ)))
        (summable_exp_neg_pi_gnorm (inv_pos.mpr hT')) (fun w' => ?_)
      by_cases hr : (4 : GaussianInt) ∣ w' - r
      · simp only [hr, ↓reduceIte, norm_mul, norm_real, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
        rw [show -pi * T'⁻¹ * (w'.norm : ℝ) = -pi * (w'.norm : ℝ) / T' by ring]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast gQuad_abs_le_one w' q) (exp_pos _).le).trans_eq (mul_one _)
      · simp only [hr, ↓reduceIte, norm_zero]; positivity
    have hsplit : (∑' w' : GaussianInt, if IsPrimary w' then
          (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0) =
        (∑' w' : GaussianInt, if (4 : GaussianInt) ∣ w' - 1 then
          (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0) +
        (∑' w' : GaussianInt, if (4 : GaussianInt) ∣ w' - ⟨3, 2⟩ then
          (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0) := by
      rw [← (hsumm 1).tsum_add (hsumm ⟨3, 2⟩)]
      refine tsum_congr (fun w' => ?_)
      by_cases h1 : (4 : GaussianInt) ∣ w' - 1
      · have h2 : ¬ (4 : GaussianInt) ∣ w' - ⟨3, 2⟩ := fun h2 => not_both_mod4 w' ⟨h1, h2⟩
        have hp : IsPrimary w' := (isPrimary_iff_mod4 w').mpr (Or.inl h1)
        simp [h1, h2, hp]
      · by_cases h2 : (4 : GaussianInt) ∣ w' - ⟨3, 2⟩
        · have hp : IsPrimary w' := (isPrimary_iff_mod4 w').mpr (Or.inr h2)
          simp [h1, h2, hp]
        · have hp : ¬ IsPrimary w' := fun hp => ((isPrimary_iff_mod4 w').mp hp).elim h1 h2
          simp [h1, h2, hp]
    have hsum_bd : ‖∑' w' : GaussianInt, if IsPrimary w' then
          (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0‖ ≤
        32 * sqrt (q.norm : ℝ) := by
      rw [hsplit]
      have h1 := gaussian_poisson_gQuad_mod4_bound hq hsqf hgt1 hT' 1
      have h2 := gaussian_poisson_gQuad_mod4_bound hq hsqf hgt1 hT' ⟨3, 2⟩
      linarith [norm_add_le
        (∑' w' : GaussianInt, if (4 : GaussianInt) ∣ w' - 1 then
          (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0)
        (∑' w' : GaussianInt, if (4 : GaussianInt) ∣ w' - ⟨3, 2⟩ then
          (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0)]
    have hgd1 : ‖(gQuad d' q : ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast]; exact_mod_cast gQuad_abs_le_one d' q
    calc ‖(gMu d : ℂ)‖ * (‖(gQuad d' q : ℂ)‖ *
            ‖∑' w' : GaussianInt, if IsPrimary w' then
              (Real.exp (-pi * (w'.norm : ℝ) / T') * (gQuad w' q : ℝ) : ℂ) else 0‖)
        ≤ 1 * (1 * (32 * sqrt (q.norm : ℝ))) :=
          mul_le_mul hmu1 (mul_le_mul hgd1 hsum_bd (norm_nonneg _) zero_le_one) (by positivity) zero_le_one
      _ = 32 * sqrt (q.norm : ℝ) := by ring
  calc ∑ d ∈ gDivisors s,
        ‖∑' w : GaussianInt, (gMu d : ℂ) *
          (if IsPrimary w ∧ d ∣ w then (Real.exp (-pi * (w.norm : ℝ) / T) * (gQuad w q : ℝ) : ℂ) else 0)‖
      ≤ ∑ _d ∈ gDivisors s, (32 * sqrt (q.norm : ℝ)) := sum_le_sum hterm_le
    _ = 32 * (gTau s : ℝ) * sqrt (q.norm : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; unfold gTau; ring

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
