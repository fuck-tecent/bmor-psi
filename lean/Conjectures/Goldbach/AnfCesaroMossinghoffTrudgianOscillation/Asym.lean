import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Generate

/-!
# Pointwise estimates at the origin

We factor the difference of squares before estimating it.  The coefficient
of `D` is at least one for all positive arguments and tends to two when
`t * D t` tends to zero.  This keeps the initial one-sided estimate independent
of the prime number theorem.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace CesOsc

namespace Asym

def ratio (t : ℝ) : ℝ := t / (1 - Real.exp (-t))

def factor (t : ℝ) : ℝ := ratio t * (t * P t + 1)

lemma denom_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))

lemma one_le_ratio {t : ℝ} (ht : 0 < t) : 1 ≤ ratio t := by
  rw [ratio, le_div_iff₀ (denom_pos ht)]
  linarith [Real.add_one_le_exp (-t)]

lemma ratio_le {t : ℝ} (ht : 0 < t) : ratio t ≤ 1 + t := by
  have h : (1 + t) * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
    linarith [Real.add_one_le_exp t]
  rw [ratio, div_le_iff₀ (denom_pos ht)]
  linarith

lemma ratio_tendsto : Tendsto ratio (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact eventually_mem_nhdsWithin.mono fun _ ht => one_le_ratio ht
  · exact eventually_mem_nhdsWithin.mono fun _ ht => ratio_le ht

lemma factor_tendsto (hD : Tendsto (fun t => t * D t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto factor (𝓝[>] 0) (𝓝 2) := by
  have hu : Tendsto (fun t => t * P t + 1) (𝓝[>] 0) (𝓝 2) := by
    have h : Tendsto (fun t => t * D t + 2) (𝓝[>] 0) (𝓝 2) := by
      simpa using hD.add (tendsto_const_nhds (x := (2 : ℝ)))
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [D]
    field_simp
    ring
  unfold factor
  simpa using ratio_tendsto.mul hu

lemma scaled_correction {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    |1 - ratio t ^ 2 * (Real.exp (-t) * (1 + Real.exp (-t)) / 2)| ≤ 3 * t := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have he' := Real.exp_pos (-t)
  have hr := one_le_ratio ht
  have hl : 1 - 2 * t ≤ Real.exp (-t) * (1 + Real.exp (-t)) / 2 := by
    nlinarith [Real.add_one_le_exp (-t), sq_nonneg (Real.exp (-t) - 1)]
  have hu : Real.exp (-t) * (1 + Real.exp (-t)) / 2 ≤ 1 := by
    nlinarith
  rw [abs_sub_le_iff]
  constructor
  · have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n := 2))
      (show 0 ≤ Real.exp (-t) * (1 + Real.exp (-t)) / 2 by positivity)
    linarith
  · have h := mul_le_mul_of_nonneg_left hu (sq_nonneg (ratio t))
    have h' := pow_le_pow_left₀ (show 0 ≤ ratio t by linarith) (ratio_le ht) 2
    nlinarith

lemma error_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    |t^2 * U t - factor t * D t| ≤ 6 := by
  have he := denom_pos ht
  have h : t^2 * U t - factor t * D t =
      ratio t / t * (1 - ratio t ^ 2 * (Real.exp (-t) * (1 + Real.exp (-t)) / 2)) := by
    rw [U_eq ht, factor, D, ratio]
    field_simp
    ring
  have hr : 0 ≤ ratio t := le_trans zero_le_one (one_le_ratio ht)
  rw [h, abs_mul, abs_of_nonneg (div_nonneg hr ht.le)]
  refine (mul_le_mul_of_nonneg_left (scaled_correction ht ht') (div_nonneg hr ht.le)).trans ?_
  calc
    ratio t / t * (3 * t) = 3 * ratio t := by field_simp
    _ ≤ 6 := by linarith [ratio_le ht]

lemma exp_domination {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) * Real.exp (-x) ≤ 16 * Real.exp (-x / 2) := by
  have h : x ^ ((3 : ℝ) / 2) ≤ 16 * Real.exp (x / 2) := by
    calc
      _ ≤ (x + 1) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hx (by linarith) (by norm_num)
      _ ≤ (x + 1) ^ ((2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (x + 1) ^ 2 := by rw [Real.rpow_natCast]
      _ ≤ (4 * Real.exp (x / 4)) ^ 2 := by
        exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (x / 4)]) 2
      _ = _ := by
        rw [show x / 2 = x / 4 + x / 4 by ring, Real.exp_add]
        ring
  refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma geom_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * (1 - Real.exp (-(t / 2)))⁻¹ ≤ 3 := by
  rw [← div_eq_mul_inv, show t / (1 - Real.exp (-(t / 2))) = 2 * ratio (t / 2) by
    rw [ratio]
    ring]
  linarith [ratio_le (show 0 < t / 2 by positivity)]

lemma err_all {s : ℝ} (hs : hyp s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, s * err n ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs.2
  have hs' : |s| = 1 := by rcases hs.1 with h | h <;> simp [h]
  refine ⟨(N : ℝ)^4 + 1, by positivity, fun n => ?_⟩
  by_cases h : N ≤ n
  · exact (hN n h).trans (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ (N : ℝ)^4 by positivity]) (by positivity))
  calc
    s * err n ≤ |s * err n| := le_abs_self _
    _ ≤ (n : ℝ)^4 := by simpa [abs_mul, hs'] using abs_err_le n
    _ ≤ _ := by
      by_cases hn : n = 0
      · simp [hn, Real.zero_rpow (show (3 : ℝ) / 2 ≠ 0 by norm_num)]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have h' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_not_ge h
      exact (pow_le_pow_left₀ (by positivity) h' 4).trans
        ((show (N : ℝ) ^ 4 ≤ (N : ℝ)^4 + 1 by linarith).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn' (by norm_num))))

lemma term_bound {t s C : ℝ} (ht : 0 < t) (hC : 0 < C) {n : ℕ}
    (hn : s * err n ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    t ^ ((3 : ℝ) / 2) * (s * (err n * Real.exp (-(n : ℝ) * t))) ≤
      (C * 16) * Real.exp (-(t / 2)) ^ n := by
  have hnt : -(n : ℝ) * t = -(t * (n : ℝ)) := by ring
  calc
    _ = t ^ ((3 : ℝ) / 2) * (s * err n) * Real.exp (-(t * (n : ℝ))) := by
      rw [hnt]
      ring
    _ ≤ t ^ ((3 : ℝ) / 2) * (C * (n : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(t * (n : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
    _ = C * ((t * (n : ℝ)) ^ ((3 : ℝ) / 2) * Real.exp (-(t * (n : ℝ)))) := by
      rw [Real.mul_rpow ht.le (Nat.cast_nonneg n)]
      ring
    _ ≤ C * (16 * Real.exp (-(t * (n : ℝ)) / 2)) :=
      mul_le_mul_of_nonneg_left (exp_domination (by positivity)) hC.le
    _ = _ := by
      rw [← Real.exp_nat_mul, show -(t * (n : ℝ)) / 2 = n * (-(t / 2)) by ring, mul_assoc]

lemma sum_bound {t s C : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hC : 0 < C)
    (h : ∀ n : ℕ, s * err n ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    s * (t^2 * U t) ≤ 48 * C * t ^ (-(1 : ℝ) / 2) := by
  have hr : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := hasSum_geometric_of_lt_one (Real.exp_nonneg _) hr
  have hs := ((summable_U ht).mul_left s).mul_left (t ^ ((3 : ℝ) / 2))
  have hsum' : t ^ ((3 : ℝ) / 2) * (s * U t) ≤ C * 16 * (1 - Real.exp (-(t / 2)))⁻¹ := by
    have hle := hs.tsum_le_tsum (fun n => term_bound ht hC (h n))
      (hg.summable.mul_left (C * 16))
    simpa only [U, tsum_mul_left, hg.tsum_eq] using hle
  have hbound : t * (t ^ ((3 : ℝ) / 2) * (s * U t)) ≤ 48 * C := by
    refine (mul_le_mul_of_nonneg_left hsum' ht.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left (geom_bound ht ht') hC.le]
  have hexp : t ^ ((3 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2) = t := by
    rw [← Real.rpow_add ht]
    norm_num
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hbound
    (show 0 ≤ t ^ (-(1 : ℝ) / 2) by positivity))
  linear_combination -t * s * U t * hexp

end Asym

open Asym

/-- The eventual one-sided bound on the Goldbach error controls the same side
of the exponentially weighted prime sum near the origin. -/
theorem lowerD_of_hyp {s : ℝ} (hs : hyp s) : lowerD s := by
  obtain ⟨C, hC, h⟩ := err_all hs
  refine ⟨48 * C + 6, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  obtain ⟨ht, ht'⟩ := ht
  by_cases hsD : s * D t ≤ 0
  · exact hsD.trans (by positivity)
  have hfactor : 1 ≤ factor t :=
    one_le_mul_of_one_le_of_one_le (one_le_ratio ht)
      (le_add_of_nonneg_left (mul_nonneg ht.le (P_nonneg t)))
  have hcomp : s * D t ≤ factor t * (s * D t) :=
    le_mul_of_one_le_left (le_of_not_ge hsD) hfactor
  have he : |s * (t^2 * U t - factor t * D t)| ≤ 6 := by
    have hs' : |s| = 1 := by rcases hs.1 with h' | h' <;> simp [h']
    rw [abs_mul, hs', one_mul]
    exact error_bound ht ht'
  have ht'': 1 ≤ t ^ (-(1 : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht' (by norm_num)
  linarith [(abs_le.mp he).1, sum_bound ht ht' hC h]

/-- The prime number theorem input converts the bounded correction into an
estimate of the difference from the linear term with coefficient two. -/
theorem asym_U (hD : Tendsto (fun t => t * D t) (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |t ^ 2 * U t - 2 * D t| ≤ ε * |D t| + C := by
  refine ⟨6, by norm_num, fun ε hε => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    Metric.tendsto_nhds.mp (factor_tendsto hD) ε hε] with t ht h
  rw [Real.dist_eq] at h
  calc
    _ = |(factor t - 2) * D t + (t^2 * U t - factor t * D t)| := by
      congr 1
      ring
    _ ≤ |(factor t - 2) * D t| + |t^2 * U t - factor t * D t| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right h.le (abs_nonneg _)) (error_bound ht.1 ht.2)

end CesOsc
