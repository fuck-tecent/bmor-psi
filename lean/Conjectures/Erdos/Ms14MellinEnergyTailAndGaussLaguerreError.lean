import Mathlib

namespace Ms14MellinAux

noncomputable section

open MeasureTheory Set Filter Topology Real

private def recPair (a : ℕ) (x : ℝ) (init : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  Nat.rec init (fun k acc =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ)
    (acc.2, (x + 2 * m + (a : ℝ) - 1) * acc.2 - (m - 1) * (m + (a : ℝ) - 1) * acc.1)) n

private def N_gl (a j : ℕ) (x : ℝ) : ℝ :=
  (recPair a x (0, 1) (j - 1)).2

private def D_gl (a j : ℕ) (x : ℝ) : ℝ :=
  (recPair a x (1, x + (a : ℝ) + 1) (j - 1)).2

private def p_lag (a j : ℕ) (t : ℝ) : ℝ :=
  (Finset.range (j + 1)).sum fun k =>
    (-1 : ℝ) ^ (j + k) *
      ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
      (Nat.choose (j + a) (j - k) : ℝ) * t ^ k

private def D_fn (x : ℝ) : ℝ :=
  MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
    (fun u : ℝ => Real.exp (-(x * u)) / (1 + u) ^ 2)

private def lagWeight (a : ℕ) (t : ℝ) : ℝ :=
  t ^ a * Real.exp (-t) / (Nat.factorial a : ℝ)

/-! ### Part 1: Improper exponential and Gamma moment integrals -/

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-t)) (Ioi (0 : ℝ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine (Real.GammaIntegral_convergent hpos).congr_fun ?_ measurableSet_Ioi
  intro t ht
  dsimp only
  have h1 : ((n : ℝ) + 1) - 1 = (n : ℝ) := by ring
  rw [h1, Real.rpow_natCast, mul_comm]

private lemma integral_pow_mul_exp_neg_Ioi (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-t) = (Nat.factorial n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hG : Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ) := Real.Gamma_nat_eq_factorial n
  rw [← hG, Real.Gamma_eq_integral hpos]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  dsimp only
  have h1 : ((n : ℝ) + 1) - 1 = (n : ℝ) := by ring
  rw [h1, Real.rpow_natCast, mul_comm]

private lemma tendsto_scaled_pow_mul_exp_neg {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Tendsto (fun u : ℝ => (x * u) ^ k * Real.exp (-(x * u))) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hx)

private lemma integral_u3_exp_neg_Ioi_one {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioi (1 : ℝ), u ^ 3 * Real.exp (-(x * u)) =
      Real.exp (-x) * (x ^ 3 + 3 * x ^ 2 + 6 * x + 6) / x ^ 4 := by
  let g : ℝ → ℝ := fun u =>
    -Real.exp (-(x * u)) * ((x * u) ^ 3 + 3 * (x * u) ^ 2 + 6 * (x * u) + 6) / x ^ 4
  have hxne : x ≠ 0 := hx.ne'
  have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt g (u ^ 3 * Real.exp (-(x * u))) u := by
    intro u _
    have hxu : HasDerivAt (fun v : ℝ => x * v) x u := by
      simpa using (hasDerivAt_id u).const_mul x
    have hexp : HasDerivAt (fun v : ℝ => Real.exp (-(x * v)))
        (Real.exp (-(x * u)) * (-x)) u := (hxu.neg).exp
    have hpoly : HasDerivAt
        (fun v : ℝ => (x * v) ^ 3 + 3 * (x * v) ^ 2 + 6 * (x * v) + 6)
        (3 * (x * u) ^ 2 * x + 3 * (2 * (x * u) ^ 1 * x) + 6 * x) u := by
      have h3 : HasDerivAt (fun v : ℝ => (x * v) ^ 3) (3 * (x * u) ^ 2 * x) u := by
        have h := (hasDerivAt_pow 3 (x * u)).comp u hxu
        norm_num at h
        exact h
      have h2 : HasDerivAt (fun v : ℝ => 3 * (x * v) ^ 2) (3 * (2 * (x * u) ^ 1 * x)) u := by
        have h := ((hasDerivAt_pow 2 (x * u)).comp u hxu).const_mul (3 : ℝ)
        norm_num at h
        simpa [pow_one] using h
      have h1 : HasDerivAt (fun v : ℝ => 6 * (x * v)) (6 * x) u := by
        simpa using hxu.const_mul 6
      simpa using ((h3.add h2).add h1).add_const (6 : ℝ)
    have hprod := (hexp.neg.mul hpoly).div_const (x ^ 4)
    convert hprod using 1
    simp only [Pi.neg_apply]
    field_simp [hxne]
    ring
  have hnonneg : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ u ^ 3 * Real.exp (-(x * u)) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
    positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    have h3 := tendsto_scaled_pow_mul_exp_neg hx 3
    have h2 := (tendsto_scaled_pow_mul_exp_neg hx 2).const_mul (3 : ℝ)
    have h1 := (tendsto_scaled_pow_mul_exp_neg hx 1).const_mul (6 : ℝ)
    have h0 := (tendsto_scaled_pow_mul_exp_neg hx 0).const_mul (6 : ℝ)
    have hsum := (((h3.add h2).add h1).add h0).neg.div_const (x ^ 4)
    have hzero : -(0 + 3 * 0 + 6 * 0 + 6 * 0) / x ^ 4 = 0 := by ring
    rw [hzero] at hsum
    refine hsum.congr (fun u => ?_)
    simp only [g, pow_zero, one_mul]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint]
  simp only [g, mul_one]
  ring

private lemma integral_t_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-(c * t)) = 1 / c ^ 2 := by
  let g : ℝ → ℝ := fun t => -((c * t + 1) * Real.exp (-(c * t))) / c ^ 2
  have hcne : c ≠ 0 := hc.ne'
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (t * Real.exp (-(c * t))) t := by
    intro t _
    have hct : HasDerivAt (fun v : ℝ => c * v) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hexp : HasDerivAt (fun v : ℝ => Real.exp (-(c * v)))
        (Real.exp (-(c * t)) * (-c)) t := (hct.neg).exp
    have hlin : HasDerivAt (fun v : ℝ => c * v + 1) c t := hct.add_const 1
    have hprod := ((hlin.mul hexp).neg).div_const (c ^ 2)
    convert hprod using 1
    field_simp [hcne]
    ring
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t * Real.exp (-(c * t)) := by
    intro t ht
    have ht0 : 0 < t := ht
    positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 := tendsto_scaled_pow_mul_exp_neg hc 1
    have h0 := tendsto_scaled_pow_mul_exp_neg hc 0
    have hsum := (h1.add h0).neg.div_const (c ^ 2)
    have hzero : -(0 + 0) / c ^ 2 = 0 := by ring
    rw [hzero] at hsum
    refine hsum.congr (fun t => ?_)
    simp only [g, pow_one, pow_zero, one_mul]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint]
  simp only [g, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one]
  ring

private lemma integrableOn_pow_mul_exp_neg_div_add (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-t) / (x + t)) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ => x⁻¹ * (t ^ n * Real.exp (-t))) (Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_exp_neg_Ioi n).const_mul x⁻¹
  have hcont : ContinuousOn (fun t : ℝ => t ^ n * Real.exp (-t) / (x + t)) (Ioi (0 : ℝ)) := by
    refine ((continuousOn_pow n).mul (continuousOn_id.neg.rexp)).div
      (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    have ht0 : 0 < t := ht
    linarith
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hxt : 0 < x + t := by linarith
  have hnum : 0 ≤ t ^ n * Real.exp (-t) := by positivity
  rw [Real.norm_of_nonneg (div_nonneg hnum hxt.le), div_eq_mul_inv, mul_comm (t ^ n * _)]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ hxt hx).mpr (by linarith)) hnum

private lemma D_fn_eq_mellin {x : ℝ} (hx : 0 < x) :
    D_fn x = ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (x + t) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u t => t * Real.exp (-(t + (x + t) * u))
  have hF_u : ∀ u ∈ Ioi (0 : ℝ),
      ∫ t in Ioi (0 : ℝ), F u t = Real.exp (-(x * u)) / (1 + u) ^ 2 := by
    intro u hu
    have hu0 : 0 < u := hu
    have h1u : 0 < 1 + u := by linarith
    have heq : (fun t : ℝ => F u t) =
        fun t : ℝ => Real.exp (-(x * u)) * (t * Real.exp (-((1 + u) * t))) := by
      ext t
      simp only [F]
      have harg : -(t + (x + t) * u) = -(x * u) + -((1 + u) * t) := by ring
      rw [harg, Real.exp_add]
      ring
    rw [heq, integral_const_mul, integral_t_mul_exp_neg_mul_Ioi h1u]
    ring
  have hF_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫ u in Ioi (0 : ℝ), F u t = t * Real.exp (-t) / (x + t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hxt : 0 < x + t := by linarith
    have heq : (fun u : ℝ => F u t) =
        fun u : ℝ => (t * Real.exp (-t)) * Real.exp (-(x + t) * u) := by
      ext u
      simp only [F]
      have harg : -(t + (x + t) * u) = (-t) + -(x + t) * u := by ring
      rw [harg, Real.exp_add]
      ring
    rw [heq, integral_const_mul, integral_exp_mul_Ioi (by linarith : -(x + t) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hxt.ne']
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hcont : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      fun_prop
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hxt : 0 < x + t := by linarith
      change Integrable (fun u : ℝ => F u t) μ
      have heq : (fun u : ℝ => F u t) =
          fun u : ℝ => (t * Real.exp (-t)) * Real.exp (-(x + t) * u) := by
        ext u
        simp only [F]
        have harg : -(t + (x + t) * u) = (-t) + -(x + t) * u := by ring
        rw [harg, Real.exp_add]
        ring
      rw [heq]
      exact (integrableOn_exp_mul_Ioi (by linarith : -(x + t) < 0) 0).const_mul _
    · have hint1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t) / (x + t)) (Ioi (0 : ℝ)) := by
        simpa [pow_one] using integrableOn_pow_mul_exp_neg_div_add 1 hx
      refine hint1.congr_fun ?_ measurableSet_Ioi
      intro t ht
      dsimp only [Function.uncurry]
      have ht0 : 0 < t := ht
      have hnorm : ∫ u in Ioi (0 : ℝ), ‖F u t‖ = ∫ u in Ioi (0 : ℝ), F u t := by
        refine setIntegral_congr_fun measurableSet_Ioi ?_
        intro u _
        exact Real.norm_of_nonneg (by positivity)
      change t * Real.exp (-t) / (x + t) = ∫ u in Ioi (0 : ℝ), ‖F u t‖
      rw [hnorm, hF_t t ht]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : D_fn x = ∫ u, ∫ t, F u t ∂μ ∂μ := by
    unfold D_fn
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro u hu
    exact (hF_u u hu).symm
  have hrhs : ∫ t, ∫ u, F u t ∂μ ∂μ = ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) / (x + t) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    exact hF_t t ht
  exact hlhs.trans (hswap.trans hrhs)

private lemma one_sub_x_mul_D_fn {x : ℝ} (hx : 0 < x) :
    1 - x * D_fn x =
      2 * ∫ t in Ioi (0 : ℝ), (t ^ 2 * Real.exp (-t) / 2) / (x + t) := by
  rw [D_fn_eq_mellin hx]
  have h1 : (1 : ℝ) = ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) := by
    simpa [pow_one, Nat.factorial_one] using (integral_pow_mul_exp_neg_Ioi 1).symm
  have hintA : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi (0 : ℝ)) := by
    simpa [pow_one] using integrableOn_pow_mul_exp_neg_Ioi 1
  have hintB : IntegrableOn (fun t : ℝ => x * (t * Real.exp (-t) / (x + t))) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t) / (x + t)) (Ioi (0 : ℝ)) := by
      simpa [pow_one] using integrableOn_pow_mul_exp_neg_div_add 1 hx
    exact h1.const_mul x
  rw [h1, ← integral_const_mul, ← integral_sub hintA hintB, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have ht0 : 0 < t := ht
  have hxt : x + t ≠ 0 := by linarith
  field_simp [hxt]
  ring

/-! ### Part 2: Associated Laguerre polynomial combinatorics and recurrence -/

private def lagCoeff (a j k : ℕ) : ℝ :=
  if k ≤ j then
    ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) * (Nat.choose (j + a) (j - k) : ℝ)
  else 0

private lemma lagCoeff_mul_den (a j k : ℕ) (hk : k ≤ j) :
    lagCoeff a j k * ((Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ) *
        (Nat.factorial (a + k) : ℝ)) =
      (Nat.factorial j : ℝ) * (Nat.factorial (j + a) : ℝ) := by
  simp only [lagCoeff, hk, ite_true]
  have hkne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch_nat : Nat.choose (j + a) (j - k) * Nat.factorial (j - k) * Nat.factorial (a + k) =
      Nat.factorial (j + a) := by
    have hle : j - k ≤ j + a := by omega
    have hsub : j + a - (j - k) = a + k := by omega
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial hle
  have hch : (Nat.choose (j + a) (j - k) : ℝ) * (Nat.factorial (j - k) : ℝ) *
      (Nat.factorial (a + k) : ℝ) = (Nat.factorial (j + a) : ℝ) := by
    exact_mod_cast hch_nat
  calc
    ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) * (Nat.choose (j + a) (j - k) : ℝ) *
        ((Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ) * (Nat.factorial (a + k) : ℝ))
      = (Nat.factorial j : ℝ) *
          ((Nat.choose (j + a) (j - k) : ℝ) * (Nat.factorial (j - k) : ℝ) *
            (Nat.factorial (a + k) : ℝ)) := by
          field_simp [hkne]
    _ = (Nat.factorial j : ℝ) * (Nat.factorial (j + a) : ℝ) := by rw [hch]

private lemma lagCoeff_eq_choose (a j k : ℕ) (hk : k ≤ j) :
    lagCoeff a j k =
      (Nat.choose j k : ℝ) * ((Nat.factorial (j + a) : ℝ) / (Nat.factorial (k + a) : ℝ)) := by
  have hden : ((Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ) *
      (Nat.factorial (a + k) : ℝ)) ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  rw [lagCoeff_mul_den a j k hk]
  have hch_nat : Nat.choose j k * Nat.factorial k * Nat.factorial (j - k) = Nat.factorial j :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hch : (Nat.choose j k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ) =
      (Nat.factorial j : ℝ) := by
    exact_mod_cast hch_nat
  have hka : k + a = a + k := Nat.add_comm k a
  have hka_ne : (Nat.factorial (a + k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hka]
  symm
  calc
    (Nat.choose j k : ℝ) * ((Nat.factorial (j + a) : ℝ) / (Nat.factorial (a + k) : ℝ)) *
        ((Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ) * (Nat.factorial (a + k) : ℝ))
      = ((Nat.choose j k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (j - k) : ℝ)) *
          (Nat.factorial (j + a) : ℝ) := by
          field_simp [hka_ne]
    _ = (Nat.factorial j : ℝ) * (Nat.factorial (j + a) : ℝ) := by rw [hch]

private lemma lagCoeff_rec (a n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    lagCoeff a (n + 1) k =
      (if 1 ≤ k then lagCoeff a n (k - 1) else 0) +
        (2 * (n : ℝ) + (a : ℝ) + 1) * lagCoeff a n k -
        (n : ℝ) * ((n : ℝ) + (a : ℝ)) * lagCoeff a (n - 1) k := by
  let D : ℝ := (Nat.factorial k : ℝ) * (Nat.factorial (n + 1 - k) : ℝ) *
    (Nat.factorial (a + k) : ℝ)
  have hD : D ≠ 0 := by positivity
  apply mul_right_cancel₀ hD
  let B : ℝ := (Nat.factorial n : ℝ) * (Nat.factorial (n + a) : ℝ)
  have hL : lagCoeff a (n + 1) k * D = ((n : ℝ) + 1) * ((n : ℝ) + (a : ℝ) + 1) * B := by
    rw [lagCoeff_mul_den a (n + 1) k hk]
    have h1 : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : (Nat.factorial (n + 1 + a) : ℝ) =
        ((n : ℝ) + (a : ℝ) + 1) * (Nat.factorial (n + a) : ℝ) := by
      have heq : n + 1 + a = (n + a) + 1 := by omega
      rw [heq, Nat.factorial_succ]; push_cast; ring
    rw [h1, h2]
    dsimp [B]
    ring
  have hT1 : (if 1 ≤ k then lagCoeff a n (k - 1) else 0) * D =
      (k : ℝ) * ((a : ℝ) + (k : ℝ)) * B := by
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ite_true]
      have hkm1 : k - 1 ≤ n := by omega
      have hsub : n - (k - 1) = n + 1 - k := by omega
      have hfk : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
        cases k with
        | zero => omega
        | succ k' =>
          rw [Nat.factorial_succ, Nat.add_sub_cancel]
          push_cast; ring
      have hfak : (Nat.factorial (a + k) : ℝ) =
          ((a : ℝ) + (k : ℝ)) * (Nat.factorial (a + (k - 1)) : ℝ) := by
        cases k with
        | zero => omega
        | succ k' =>
          have heq : a + (k' + 1) = (a + k') + 1 := by omega
          rw [heq, Nat.factorial_succ, Nat.add_sub_cancel]
          push_cast; ring
      have hden_eq : D = (k : ℝ) * ((a : ℝ) + (k : ℝ)) *
          ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (n - (k - 1)) : ℝ) *
            (Nat.factorial (a + (k - 1)) : ℝ)) := by
        dsimp [D]
        rw [hsub, hfk, hfak]
        ring
      rw [hden_eq, ← mul_assoc, mul_comm (lagCoeff a n (k - 1)), mul_assoc,
        lagCoeff_mul_den a n (k - 1) hkm1]
    · have hk0 : k = 0 := by omega
      simp [hk0]
  have hT2 : lagCoeff a n k * D = ((n : ℝ) + 1 - (k : ℝ)) * B := by
    by_cases hkn : k ≤ n
    · have hfn : (Nat.factorial (n + 1 - k) : ℝ) =
          ((n : ℝ) + 1 - (k : ℝ)) * (Nat.factorial (n - k) : ℝ) := by
        have heq : n + 1 - k = (n - k) + 1 := by omega
        rw [heq, Nat.factorial_succ]
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
        push_cast
        rw [hcast]
        ring
      have hden_eq : D = ((n : ℝ) + 1 - (k : ℝ)) *
          ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ) *
            (Nat.factorial (a + k) : ℝ)) := by
        dsimp [D]
        rw [hfn]
        ring
      rw [hden_eq, ← mul_assoc, mul_comm (lagCoeff a n k), mul_assoc,
        lagCoeff_mul_den a n k hkn]
    · have hk_eq : k = n + 1 := by omega
      have hzero : lagCoeff a n k = 0 := by simp [lagCoeff, hkn]
      rw [hzero, zero_mul, hk_eq]
      push_cast
      ring
  have hT3 : (n : ℝ) * ((n : ℝ) + (a : ℝ)) * lagCoeff a (n - 1) k * D =
      ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) - (k : ℝ)) * B := by
    by_cases hkn1 : k ≤ n - 1
    · have hkn : k ≤ n := by omega
      have hfn1 : (Nat.factorial (n + 1 - k) : ℝ) =
          ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) - (k : ℝ)) * (Nat.factorial (n - 1 - k) : ℝ) := by
        have heq1 : n + 1 - k = (n - k) + 1 := by omega
        have heq2 : n - k = (n - 1 - k) + 1 := by omega
        rw [heq1, Nat.factorial_succ, heq2, Nat.factorial_succ]
        have hc1 : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
          rw [Nat.cast_sub hkn1, Nat.cast_sub hn]; simp
        push_cast
        rw [hc1]
        ring
      have hden_eq : D = ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) - (k : ℝ)) *
          ((Nat.factorial k : ℝ) * (Nat.factorial (n - 1 - k) : ℝ) *
            (Nat.factorial (a + k) : ℝ)) := by
        dsimp [D]
        rw [hfn1]
        ring
      have hB_eq : (n : ℝ) * ((n : ℝ) + (a : ℝ)) *
          ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (n - 1 + a) : ℝ)) = B := by
        cases n with
        | zero => omega
        | succ n' =>
          have h1 : (Nat.factorial (n' + 1) : ℝ) = ((n' : ℝ) + 1) * (Nat.factorial n' : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have h2 : (Nat.factorial (n' + 1 + a) : ℝ) =
              ((n' : ℝ) + 1 + (a : ℝ)) * (Nat.factorial (n' + a) : ℝ) := by
            have heq : n' + 1 + a = (n' + a) + 1 := by omega
            rw [heq, Nat.factorial_succ]; push_cast; ring
          dsimp [B]
          rw [h1, h2]
          push_cast
          ring
      calc
        (n : ℝ) * ((n : ℝ) + (a : ℝ)) * lagCoeff a (n - 1) k * D
          = ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) - (k : ℝ)) *
              ((n : ℝ) * ((n : ℝ) + (a : ℝ)) *
                (lagCoeff a (n - 1) k *
                  ((Nat.factorial k : ℝ) * (Nat.factorial (n - 1 - k) : ℝ) *
                    (Nat.factorial (a + k) : ℝ)))) := by
              rw [hden_eq]; ring
        _ = ((n : ℝ) + 1 - (k : ℝ)) * ((n : ℝ) - (k : ℝ)) * B := by
              rw [lagCoeff_mul_den a (n - 1) k hkn1, hB_eq]
    · simp only [lagCoeff, hkn1, ite_false, mul_zero, zero_mul]
      have hcases : k = n ∨ k = n + 1 := by omega
      rcases hcases with rfl | rfl
      · ring
      · push_cast; ring
  rw [hL, sub_mul, add_mul (if 1 ≤ k then lagCoeff a n (k - 1) else 0), hT1,
    mul_assoc ((2 * (n : ℝ) + (a : ℝ) + 1)), hT2, hT3]
  ring

private lemma p_lag_eq_sum_lagCoeff (a j N : ℕ) (hjN : j ≤ N) (t : ℝ) :
    p_lag a j t =
      (Finset.range (N + 1)).sum fun k => (-1 : ℝ) ^ (j + k) * lagCoeff a j k * t ^ k := by
  unfold p_lag
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjN))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [lagCoeff, hkj, ite_true]
    ring
  · intro k _ hkj
    have hgt : ¬ k ≤ j := by
      rw [Finset.mem_range] at hkj
      omega
    simp [lagCoeff, hgt]

private lemma p_lag_rec (a n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    p_lag a (n + 1) t =
      (t - (2 * (n : ℝ) + (a : ℝ) + 1)) * p_lag a n t -
        (n : ℝ) * ((n : ℝ) + (a : ℝ)) * p_lag a (n - 1) t := by
  have h1 := p_lag_eq_sum_lagCoeff a (n + 1) (n + 1) le_rfl t
  have h2 := p_lag_eq_sum_lagCoeff a n (n + 1) (Nat.le_succ n) t
  have h3 := p_lag_eq_sum_lagCoeff a (n - 1) (n + 1) (by omega) t
  have ht_mul : t * p_lag a n t =
      (Finset.range (n + 2)).sum fun k =>
        (-1 : ℝ) ^ (n + 1 + k) * (if 1 ≤ k then lagCoeff a n (k - 1) else 0) * t ^ k := by
    rw [p_lag_eq_sum_lagCoeff a n n le_rfl t, Finset.mul_sum]
    rw [Finset.sum_range_succ' (fun k =>
      (-1 : ℝ) ^ (n + 1 + k) * (if 1 ≤ k then lagCoeff a n (k - 1) else 0) * t ^ k)]
    simp only [show ¬(1 ≤ 0) by omega, ite_false, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1le : 1 ≤ k + 1 := Nat.succ_pos k
    simp only [h1le, ite_true, Nat.add_sub_cancel]
    have hpow : (-1 : ℝ) ^ (n + 1 + (k + 1)) = (-1 : ℝ) ^ (n + k) := by
      have heq : n + 1 + (k + 1) = (n + k) + 2 := by omega
      rw [heq, pow_add]
      norm_num
    rw [hpow, pow_succ]
    ring
  rw [h1, sub_mul, ht_mul, h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign1 : (-1 : ℝ) ^ (n + k) = -((-1 : ℝ) ^ (n + 1 + k)) := by
    have heq : n + 1 + k = (n + k) + 1 := by omega
    rw [heq, pow_succ]
    ring
  have hsign2 : (-1 : ℝ) ^ (n - 1 + k) = (-1 : ℝ) ^ (n + 1 + k) := by
    have heq : n + 1 + k = (n - 1 + k) + 2 := by omega
    rw [heq, pow_add (-1 : ℝ) (n - 1 + k) 2]
    norm_num
  rw [hsign1, hsign2, lagCoeff_rec a n k hn hkle]
  ring

private lemma recPair_eq_of_rec {a : ℕ} {x : ℝ} {f : ℕ → ℝ}
    (hrec : ∀ n, 1 ≤ n →
      f (n + 1) = (x + 2 * ((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) * f n -
        (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) * f (n - 1)) :
    ∀ n, recPair a x (f 0, f 1) n = (f n, f (n + 1))
  | 0 => rfl
  | k + 1 => by
      have ih := recPair_eq_of_rec hrec k
      change (let acc := recPair a x (f 0, f 1) k
        let m : ℝ := ((k + 2 : ℕ) : ℝ)
        (acc.2, (x + 2 * m + (a : ℝ) - 1) * acc.2 - (m - 1) * (m + (a : ℝ) - 1) * acc.1)) =
        (f (k + 1), f (k + 2))
      rw [ih]
      simp only [Prod.mk.injEq, true_and]
      have hstep := hrec (k + 1) (Nat.succ_pos k)
      rw [Nat.add_sub_cancel] at hstep
      rw [hstep]

private lemma p_lag_zero (a : ℕ) (t : ℝ) : p_lag a 0 t = 1 := by
  simp [p_lag]

private lemma p_lag_one (a : ℕ) (t : ℝ) : p_lag a 1 t = t - ((a : ℝ) + 1) := by
  simp [p_lag, Finset.sum_range_succ]
  ring

private lemma D_gl_eq_p_lag (a j : ℕ) (x : ℝ) (hj : 1 ≤ j) :
    D_gl a j x = (-1 : ℝ) ^ j * p_lag a j (-x) := by
  let f : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * p_lag a n (-x)
  have hf0 : f 0 = 1 := by simp [f, p_lag_zero]
  have hf1 : f 1 = x + (a : ℝ) + 1 := by simp [f, p_lag_one]; ring
  have hrec : ∀ n, 1 ≤ n →
      f (n + 1) = (x + 2 * ((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) * f n -
        (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) * f (n - 1) := by
    intro n hn
    dsimp [f]
    rw [p_lag_rec a n hn (-x)]
    have hpow1 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
    have hpow2 : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n - 1) := by
      have heq : n + 1 = (n - 1) + 2 := by omega
      rw [heq, pow_add]; norm_num
    push_cast
    calc
      (-1 : ℝ) ^ (n + 1) *
          ((-x - (2 * (n : ℝ) + (a : ℝ) + 1)) * p_lag a n (-x) -
            (n : ℝ) * ((n : ℝ) + (a : ℝ)) * p_lag a (n - 1) (-x))
        = (-(-1 : ℝ) ^ n) * ((-x - (2 * (n : ℝ) + (a : ℝ) + 1)) * p_lag a n (-x)) -
            (-1 : ℝ) ^ (n - 1) * ((n : ℝ) * ((n : ℝ) + (a : ℝ)) * p_lag a (n - 1) (-x)) := by
            rw [mul_sub, ← hpow1, ← hpow2]
      _ = (x + 2 * ((n : ℝ) + 1) + (a : ℝ) - 1) * ((-1 : ℝ) ^ n * p_lag a n (-x)) -
            ((n : ℝ) + 1 - 1) * ((n : ℝ) + 1 + (a : ℝ) - 1) *
              ((-1 : ℝ) ^ (n - 1) * p_lag a (n - 1) (-x)) := by ring
  have hpair := recPair_eq_of_rec hrec (j - 1)
  have hinit : ((1 : ℝ), x + (a : ℝ) + 1) = (f 0, f 1) := Prod.ext hf0.symm hf1.symm
  unfold D_gl
  rw [hinit, hpair]
  have heq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [heq]

private lemma D_gl_pos (a j : ℕ) (x : ℝ) (hj : 1 ≤ j) (hx : 0 < x) :
    0 < D_gl a j x := by
  rw [D_gl_eq_p_lag a j x hj]
  unfold p_lag
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (j + k) *
        ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
        (Nat.choose (j + a) (j - k) : ℝ) * (-x) ^ k) =
      ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
        (Nat.choose (j + a) (j - k) : ℝ) * x ^ k := by
    intro k _
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + k) * (-x) ^ k = x ^ k := by
      rw [neg_eq_neg_one_mul x, mul_pow, ← mul_assoc, ← pow_add, ← pow_add]
      have hev : j + (j + k) + k = 2 * (j + k) := by omega
      rw [hev, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ j * ((-1 : ℝ) ^ (j + k) *
          ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
          (Nat.choose (j + a) (j - k) : ℝ) * (-x) ^ k)
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + k) * (-x) ^ k) *
            (((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
              (Nat.choose (j + a) (j - k) : ℝ)) := by ring
      _ = ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
            (Nat.choose (j + a) (j - k) : ℝ) * x ^ k := by rw [hsign]; ring
  rw [Finset.sum_congr rfl hterm]
  have h0_mem : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
  have h0_pos : (0 : ℝ) <
      ((Nat.factorial j : ℝ) / (Nat.factorial 0 : ℝ)) *
        (Nat.choose (j + a) (j - 0) : ℝ) * x ^ 0 := by
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero, pow_zero, mul_one]
    have h1 : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have h2 : (0 : ℝ) < (Nat.choose (j + a) j : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right j a))
    positivity
  refine lt_of_lt_of_le h0_pos ?_
  exact Finset.single_le_sum
    (f := fun k => ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
      (Nat.choose (j + a) (j - k) : ℝ) * x ^ k)
    (fun k _ => by positivity) h0_mem

/-! ### Part 3: Orthogonality of associated Laguerre polynomials -/

private lemma alt_choose_sum_succ (j : ℕ) (g : ℕ → ℝ) :
    (Finset.range (j + 2)).sum (fun k => (-1 : ℝ) ^ k * (Nat.choose (j + 1) k : ℝ) * g k) =
      (Finset.range (j + 1)).sum (fun k =>
        (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * (g k - g (k + 1))) := by
  have hL : (Finset.range (j + 2)).sum (fun k => (-1 : ℝ) ^ k * (Nat.choose (j + 1) k : ℝ) * g k) =
      (Finset.range (j + 1)).sum (fun k =>
        (-1 : ℝ) ^ (k + 1) * (Nat.choose j (k + 1) : ℝ) * g (k + 1) -
        (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * g (k + 1)) + g 0 := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  have h1 : (Finset.range (j + 1)).sum (fun k =>
        (-1 : ℝ) ^ (k + 1) * (Nat.choose j (k + 1) : ℝ) * g (k + 1)) + g 0 =
      (Finset.range (j + 1)).sum (fun k => (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * g k) := by
    rw [Finset.sum_range_succ (fun k => (-1 : ℝ) ^ (k + 1) * (Nat.choose j (k + 1) : ℝ) * g (k + 1)),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self j)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k => (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * g k)]
    simp
  rw [hL, Finset.sum_sub_distrib]
  have hR : (Finset.range (j + 1)).sum (fun k =>
        (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * (g k - g (k + 1))) =
      (Finset.range (j + 1)).sum (fun k => (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * g k) -
      (Finset.range (j + 1)).sum (fun k => (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * g (k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hR, ← h1]
  ring

private lemma alternating_choose_mul_choose_eq_zero :
    ∀ (m j c : ℕ), m < j →
      (Finset.range (j + 1)).sum (fun k =>
        (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * (Nat.choose (k + c) m : ℝ)) = 0
  | 0, j, c, hj => by
      have hbin : ((-1 : ℝ) + 1) ^ j =
          (Finset.range (j + 1)).sum (fun k =>
            (-1 : ℝ) ^ k * (1 : ℝ) ^ (j - k) * (Nat.choose j k : ℝ)) := by
        exact add_pow (-1 : ℝ) 1 j
      have hz : ((-1 : ℝ) + 1) ^ j = 0 := by
        rw [neg_add_cancel]
        exact zero_pow (by omega)
      rw [hz] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Nat.choose_zero_right]
  | m + 1, j, c, hj => by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hj' : m < j' := by omega
      rw [alt_choose_sum_succ j' (fun k => (Nat.choose (k + c) (m + 1) : ℝ))]
      have hterm : ∀ k ∈ Finset.range (j' + 1),
          (-1 : ℝ) ^ k * (Nat.choose j' k : ℝ) *
            ((Nat.choose (k + c) (m + 1) : ℝ) - (Nat.choose (k + 1 + c) (m + 1) : ℝ)) =
          -((-1 : ℝ) ^ k * (Nat.choose j' k : ℝ) * (Nat.choose (k + c) m : ℝ)) := by
        intro k _
        have hkc : k + 1 + c = (k + c) + 1 := by omega
        rw [hkc, Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
        alternating_choose_mul_choose_eq_zero m j' c hj', neg_zero]

private lemma integrableOn_pow_mul_lagWeight (a m : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ m * lagWeight a t) (Ioi (0 : ℝ)) := by
  have h : Integrable (fun t : ℝ => (t ^ (m + a) * Real.exp (-t)) / (Nat.factorial a : ℝ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_pow_mul_exp_neg_Ioi (m + a)).div_const (Nat.factorial a : ℝ)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [lagWeight, pow_add]
  ring

private lemma integrableOn_p_lag_mul_pow_mul_lagWeight (a j m : ℕ) :
    IntegrableOn (fun t : ℝ => p_lag a j t * t ^ m * lagWeight a t) (Ioi (0 : ℝ)) := by
  have heq : (fun t : ℝ => p_lag a j t * t ^ m * lagWeight a t) =
      fun t : ℝ => (Finset.range (j + 1)).sum fun k =>
        ((-1 : ℝ) ^ (j + k) * lagCoeff a j k) * (t ^ (k + m) * lagWeight a t) := by
    ext t
    rw [p_lag_eq_sum_lagCoeff a j j le_rfl t, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ =>
    (integrableOn_pow_mul_lagWeight a (k + m)).const_mul _

private lemma p_lag_orthogonal (a j m : ℕ) (hm : m < j) :
    ∫ t in Ioi (0 : ℝ), p_lag a j t * t ^ m * lagWeight a t = 0 := by
  have heq : (fun t : ℝ => p_lag a j t * t ^ m * lagWeight a t) =
      fun t : ℝ => (Finset.range (j + 1)).sum fun k =>
        ((-1 : ℝ) ^ (j + k) * lagCoeff a j k / (Nat.factorial a : ℝ)) *
          (t ^ (k + m + a) * Real.exp (-t)) := by
    ext t
    rw [p_lag_eq_sum_lagCoeff a j j le_rfl t, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [lagWeight, pow_add]
    ring
  rw [heq, integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range (j + 1),
        ∫ t in Ioi (0 : ℝ),
          ((-1 : ℝ) ^ (j + k) * lagCoeff a j k / (Nat.factorial a : ℝ)) *
            (t ^ (k + m + a) * Real.exp (-t)) =
        ((-1 : ℝ) ^ j * ((Nat.factorial (j + a) : ℝ) / (Nat.factorial a : ℝ)) *
            (Nat.factorial m : ℝ)) *
          ((-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * (Nat.choose (k + (m + a)) m : ℝ)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi (k + m + a),
        lagCoeff_eq_choose a j k hkj]
      have hch_nat : Nat.choose (k + (m + a)) m * Nat.factorial m * Nat.factorial (k + a) =
          Nat.factorial (k + m + a) := by
        have hle : m ≤ k + (m + a) := by omega
        have hsub : k + (m + a) - m = k + a := by omega
        have hsum : k + (m + a) = k + m + a := by omega
        rw [← hsub, ← hsum]
        exact Nat.choose_mul_factorial_mul_factorial hle
      have hch : (Nat.choose (k + (m + a)) m : ℝ) * (Nat.factorial m : ℝ) *
          (Nat.factorial (k + a) : ℝ) = (Nat.factorial (k + m + a) : ℝ) := by
        exact_mod_cast hch_nat
      have hka_ne : (Nat.factorial (k + a) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have ha_ne : (Nat.factorial a : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hch, pow_add]
      field_simp [hka_ne, ha_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      alternating_choose_mul_choose_eq_zero m j (m + a) hm, mul_zero]
  · intro k _
    exact (integrableOn_pow_mul_exp_neg_Ioi (k + m + a)).const_mul _

/-! ### Part 4: Divided difference polynomial, numerator recurrence, and positive-square remainder -/

private def geomDiff (k : ℕ) (x t : ℝ) : ℝ :=
  -((Finset.range k).sum fun r => (-x) ^ (k - 1 - r) * t ^ r)

private lemma mul_geomDiff : ∀ (k : ℕ) (x t : ℝ),
    (x + t) * geomDiff k x t = (-x) ^ k - t ^ k
  | 0, x, t => by simp [geomDiff]
  | k + 1, x, t => by
      have hstep : geomDiff (k + 1) x t = (-x) * geomDiff k x t - t ^ k := by
        unfold geomDiff
        rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hsum : (Finset.range k).sum (fun r => (-x) ^ (k - r) * t ^ r) =
            (-x) * (Finset.range k).sum (fun r => (-x) ^ (k - 1 - r) * t ^ r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r < k := Finset.mem_range.mp hr
          have heq : k - r = (k - 1 - r) + 1 := by omega
          rw [heq, pow_succ]
          ring
        rw [hsum]
        ring
      rw [hstep, mul_sub, ← mul_assoc, mul_comm (x + t) (-x), mul_assoc, mul_geomDiff k x t,
        pow_succ, pow_succ]
      ring

private def q_div (a j : ℕ) (x t : ℝ) : ℝ :=
  (Finset.range (j + 1)).sum fun k =>
    (-1 : ℝ) ^ (j + k) * lagCoeff a j k * geomDiff k x t

private lemma mul_q_div (a j : ℕ) (x t : ℝ) :
    (x + t) * q_div a j x t = p_lag a j (-x) - p_lag a j t := by
  rw [q_div, p_lag_eq_sum_lagCoeff a j j le_rfl (-x), p_lag_eq_sum_lagCoeff a j j le_rfl t,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (x + t) * ((-1 : ℝ) ^ (j + k) * lagCoeff a j k * geomDiff k x t)
      = (-1 : ℝ) ^ (j + k) * lagCoeff a j k * ((x + t) * geomDiff k x t) := by ring
    _ = (-1 : ℝ) ^ (j + k) * lagCoeff a j k * ((-x) ^ k - t ^ k) := by rw [mul_geomDiff]
    _ = (-1 : ℝ) ^ (j + k) * lagCoeff a j k * (-x) ^ k -
        (-1 : ℝ) ^ (j + k) * lagCoeff a j k * t ^ k := by ring

private lemma integrableOn_q_div_mul_lagWeight (a j : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ => q_div a j x t * lagWeight a t) (Ioi (0 : ℝ)) := by
  have heq : (fun t : ℝ => q_div a j x t * lagWeight a t) =
      fun t : ℝ => (Finset.range (j + 1)).sum fun k =>
        (Finset.range k).sum fun r =>
          (-((-1 : ℝ) ^ (j + k) * lagCoeff a j k * (-x) ^ (k - 1 - r))) *
            (t ^ r * lagWeight a t) := by
    ext t
    simp only [q_div, geomDiff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => ?_
  exact (integrableOn_pow_mul_lagWeight a r).const_mul _

private lemma integrableOn_p_lag_mul_q_div_mul_lagWeight (a j : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ => p_lag a j t * q_div a j x t * lagWeight a t) (Ioi (0 : ℝ)) := by
  have heq : (fun t : ℝ => p_lag a j t * q_div a j x t * lagWeight a t) =
      fun t : ℝ => (Finset.range (j + 1)).sum fun k =>
        (Finset.range k).sum fun r =>
          (-((-1 : ℝ) ^ (j + k) * lagCoeff a j k * (-x) ^ (k - 1 - r))) *
            (p_lag a j t * t ^ r * lagWeight a t) := by
    ext t
    simp only [q_div, geomDiff, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_neg, mul_neg, neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => ?_
  exact (integrableOn_p_lag_mul_pow_mul_lagWeight a j r).const_mul _

private lemma integral_p_lag_mul_q_div_mul_lagWeight (a j : ℕ) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), p_lag a j t * q_div a j x t * lagWeight a t = 0 := by
  have heq : (fun t : ℝ => p_lag a j t * q_div a j x t * lagWeight a t) =
      fun t : ℝ => (Finset.range (j + 1)).sum fun k =>
        (Finset.range k).sum fun r =>
          (-((-1 : ℝ) ^ (j + k) * lagCoeff a j k * (-x) ^ (k - 1 - r))) *
            (p_lag a j t * t ^ r * lagWeight a t) := by
    ext t
    simp only [q_div, geomDiff, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_neg, mul_neg, neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [heq, integral_finsetSum]
  · refine Finset.sum_eq_zero fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hrj : r < j := lt_of_lt_of_le hrk hkj
      rw [integral_const_mul, p_lag_orthogonal a j r hrj, mul_zero]
    · intro r _
      exact (integrableOn_p_lag_mul_pow_mul_lagWeight a j r).const_mul _
  · intro k _
    refine integrable_finsetSum _ fun r _ => ?_
    exact (integrableOn_p_lag_mul_pow_mul_lagWeight a j r).const_mul _

private def Q_num (a j : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (-1 : ℝ) ^ j * q_div a j x t * lagWeight a t

private lemma N_gl_eq_Q_num (a j : ℕ) (x : ℝ) (hj : 1 ≤ j) (hx : 0 < x) :
    N_gl a j x = Q_num a j x := by
  have hQ0 : Q_num a 0 x = 0 := by
    unfold Q_num q_div geomDiff
    simp
  have hQ1 : Q_num a 1 x = 1 := by
    unfold Q_num
    have hq1 : ∀ t : ℝ, (-1 : ℝ) ^ 1 * q_div a 1 x t = 1 := by
      intro t
      simp [q_div, geomDiff, lagCoeff, Finset.sum_range_succ]
    have heq : (fun t : ℝ => (-1 : ℝ) ^ 1 * q_div a 1 x t * lagWeight a t) =
        fun t : ℝ => (Nat.factorial a : ℝ)⁻¹ * (t ^ a * Real.exp (-t)) := by
      ext t
      rw [hq1 t, one_mul, lagWeight, div_eq_inv_mul]
    rw [heq, integral_const_mul, integral_pow_mul_exp_neg_Ioi a]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))
  have hrec : ∀ n, 1 ≤ n →
      Q_num a (n + 1) x =
        (x + 2 * ((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) * Q_num a n x -
          (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) * Q_num a (n - 1) x := by
    intro n hn
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        (-1 : ℝ) ^ (n + 1) * q_div a (n + 1) x t * lagWeight a t =
          (x + 2 * ((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) *
              ((-1 : ℝ) ^ n * q_div a n x t * lagWeight a t) -
            (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) *
              ((-1 : ℝ) ^ (n - 1) * q_div a (n - 1) x t * lagWeight a t) +
            (-1 : ℝ) ^ n * (p_lag a n t * t ^ 0 * lagWeight a t) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hxt : x + t ≠ 0 := by linarith
      have hcore : (-1 : ℝ) ^ (n + 1) * q_div a (n + 1) x t =
          (x + 2 * ((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) * ((-1 : ℝ) ^ n * q_div a n x t) -
            (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) *
              ((-1 : ℝ) ^ (n - 1) * q_div a (n - 1) x t) +
            (-1 : ℝ) ^ n * p_lag a n t := by
        apply mul_left_cancel₀ hxt
        have hpow1 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
        have hpow2 : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) := by
          have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
          conv_rhs => rw [heq, pow_succ]
          ring
        have hq1 := mul_q_div a (n + 1) x t
        have hq0 := mul_q_div a n x t
        have hqm := mul_q_div a (n - 1) x t
        have hr1 := p_lag_rec a n hn (-x)
        have hr2 := p_lag_rec a n hn t
        rw [hpow1, hpow2]
        push_cast
        linear_combination
          (-((-1 : ℝ) ^ n)) * hq1 +
          (-((-1 : ℝ) ^ n)) * hr1 -
          (-((-1 : ℝ) ^ n)) * hr2 -
          (x + 2 * ((n : ℝ) + 1) + (a : ℝ) - 1) * (-1 : ℝ) ^ n * hq0 -
          ((n : ℝ) + 1 - 1) * ((n : ℝ) + 1 + (a : ℝ) - 1) * (-1 : ℝ) ^ n * hqm
      simp only [pow_zero, mul_one]
      rw [hcore]
      ring
    have hint1 : IntegrableOn (fun t : ℝ =>
        (x + 2 * ((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) *
          ((-1 : ℝ) ^ n * q_div a n x t * lagWeight a t)) (Ioi (0 : ℝ)) := by
      have hq : Integrable (fun t : ℝ => (-1 : ℝ) ^ n * (q_div a n x t * lagWeight a t))
          (volume.restrict (Ioi (0 : ℝ))) :=
        (integrableOn_q_div_mul_lagWeight a n x).const_mul ((-1 : ℝ) ^ n)
      have hq' : IntegrableOn (fun t : ℝ => (-1 : ℝ) ^ n * q_div a n x t * lagWeight a t)
          (Ioi (0 : ℝ)) :=
        hq.congr (ae_of_all _ fun t => by ring)
      exact hq'.const_mul _
    have hint2 : IntegrableOn (fun t : ℝ =>
        (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) *
          ((-1 : ℝ) ^ (n - 1) * q_div a (n - 1) x t * lagWeight a t)) (Ioi (0 : ℝ)) := by
      have hq : Integrable (fun t : ℝ => (-1 : ℝ) ^ (n - 1) * (q_div a (n - 1) x t * lagWeight a t))
          (volume.restrict (Ioi (0 : ℝ))) :=
        (integrableOn_q_div_mul_lagWeight a (n - 1) x).const_mul ((-1 : ℝ) ^ (n - 1))
      have hq' : IntegrableOn (fun t : ℝ => (-1 : ℝ) ^ (n - 1) * q_div a (n - 1) x t * lagWeight a t)
          (Ioi (0 : ℝ)) :=
        hq.congr (ae_of_all _ fun t => by ring)
      exact hq'.const_mul _
    have hint3 : IntegrableOn (fun t : ℝ =>
        (-1 : ℝ) ^ n * (p_lag a n t * t ^ 0 * lagWeight a t)) (Ioi (0 : ℝ)) :=
      (integrableOn_p_lag_mul_pow_mul_lagWeight a n 0).const_mul _
    have hint12 : IntegrableOn (fun t : ℝ =>
        (x + 2 * ((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) *
            ((-1 : ℝ) ^ n * q_div a n x t * lagWeight a t) -
          (((n + 1 : ℕ) : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) + (a : ℝ) - 1) *
            ((-1 : ℝ) ^ (n - 1) * q_div a (n - 1) x t * lagWeight a t)) (Ioi (0 : ℝ)) :=
      hint1.sub hint2
    unfold Q_num
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_add hint12 hint3, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      p_lag_orthogonal a n 0 (by omega), mul_zero, add_zero]
  have hpair := recPair_eq_of_rec (f := fun n => Q_num a n x) hrec (j - 1)
  have hinit : ((0 : ℝ), (1 : ℝ)) = (Q_num a 0 x, Q_num a 1 x) := Prod.ext hQ0.symm hQ1.symm
  unfold N_gl
  rw [hinit, hpair]
  have heq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [heq]

private lemma integrableOn_err_integrand (a j : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => ((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t) (Ioi (0 : ℝ)) := by
  have hp2 : IntegrableOn (fun t : ℝ => (p_lag a j t) ^ 2 * lagWeight a t) (Ioi (0 : ℝ)) := by
    have heq : (fun t : ℝ => (p_lag a j t) ^ 2 * lagWeight a t) =
        fun t : ℝ => (Finset.range (j + 1)).sum fun k =>
          ((-1 : ℝ) ^ (j + k) * lagCoeff a j k) * (p_lag a j t * t ^ k * lagWeight a t) := by
      ext t
      rw [sq, p_lag_eq_sum_lagCoeff a j j le_rfl t, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact integrable_finsetSum _ fun k _ =>
      (integrableOn_p_lag_mul_pow_mul_lagWeight a j k).const_mul _
  have hdom := hp2.const_mul x⁻¹
  have hcont_p : Continuous (p_lag a j) := by
    unfold p_lag
    fun_prop
  have hcont : ContinuousOn (fun t : ℝ => ((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t)
      (Ioi (0 : ℝ)) := by
    refine (((hcont_p.continuousOn.pow 2).div (continuousOn_const.add continuousOn_id) ?_).mul ?_)
    · intro t ht
      have ht0 : 0 < t := ht
      dsimp only [Pi.add_apply, id_eq]
      linarith
    · unfold lagWeight
      exact ((continuousOn_pow a).mul continuousOn_id.neg.rexp).div_const _
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hxt : 0 < x + t := by linarith
  have hw : 0 ≤ lagWeight a t := by unfold lagWeight; positivity
  have hnum : 0 ≤ (p_lag a j t) ^ 2 * lagWeight a t := mul_nonneg (sq_nonneg _) hw
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hxt.le) hw)]
  have hrewrite : ((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t =
      (x + t)⁻¹ * ((p_lag a j t) ^ 2 * lagWeight a t) := by
    rw [div_eq_mul_inv]; ring
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hxt hx).mpr (by linarith)) hnum

private lemma gauss_laguerre_remainder (a j : ℕ) {x : ℝ} (hj : 1 ≤ j) (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), lagWeight a t / (x + t)) - N_gl a j x / D_gl a j x =
      ((p_lag a j (-x)) ^ 2)⁻¹ *
        ∫ t in Ioi (0 : ℝ), ((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t := by
  have hD_eq := D_gl_eq_p_lag a j x hj
  have hD_pos := D_gl_pos a j x hj hx
  have hN_eq := N_gl_eq_Q_num a j x hj hx
  have hP_ne : p_lag a j (-x) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hD_eq
    linarith
  have hND : N_gl a j x / D_gl a j x =
      ∫ t in Ioi (0 : ℝ), (p_lag a j (-x))⁻¹ * (q_div a j x t * lagWeight a t) := by
    rw [hN_eq, hD_eq, Q_num, div_eq_inv_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hsign_sq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsign_ne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [hsign_ne, hP_ne]
  have hint_mu : IntegrableOn (fun t : ℝ => lagWeight a t / (x + t)) (Ioi (0 : ℝ)) := by
    have h : Integrable (fun t : ℝ => (t ^ a * Real.exp (-t) / (x + t)) / (Nat.factorial a : ℝ))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (integrableOn_pow_mul_exp_neg_div_add a hx).div_const (Nat.factorial a : ℝ)
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only [lagWeight]
    ring
  have hint_q : IntegrableOn (fun t : ℝ => (p_lag a j (-x))⁻¹ * (q_div a j x t * lagWeight a t))
      (Ioi (0 : ℝ)) :=
    (integrableOn_q_div_mul_lagWeight a j x).const_mul _
  have hint_err : IntegrableOn (fun t : ℝ =>
      ((p_lag a j (-x)) ^ 2)⁻¹ * (((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t)) (Ioi (0 : ℝ)) :=
    (integrableOn_err_integrand a j hx).const_mul _
  have hint_orth : IntegrableOn (fun t : ℝ =>
      ((p_lag a j (-x)) ^ 2)⁻¹ * (p_lag a j t * q_div a j x t * lagWeight a t)) (Ioi (0 : ℝ)) :=
    (integrableOn_p_lag_mul_q_div_mul_lagWeight a j x).const_mul _
  rw [hND, ← integral_sub hint_mu hint_q]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      lagWeight a t / (x + t) - (p_lag a j (-x))⁻¹ * (q_div a j x t * lagWeight a t) =
        ((p_lag a j (-x)) ^ 2)⁻¹ * (((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t) +
        ((p_lag a j (-x)) ^ 2)⁻¹ * (p_lag a j t * q_div a j x t * lagWeight a t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hxt : x + t ≠ 0 := by linarith
    have hq := mul_q_div a j x t
    field_simp [hxt, hP_ne]
    rw [hq]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hint_err hint_orth,
    integral_const_mul, integral_const_mul,
    integral_p_lag_mul_q_div_mul_lagWeight a j x, mul_zero, add_zero]

private lemma err_integral_pos (a j : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in Ioi (0 : ℝ), ((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t := by
  let f : ℝ → ℝ := fun t => ((p_lag a j t) ^ 2 / (x + t)) * lagWeight a t
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hxt : 0 < x + t := by linarith
    have hw : 0 ≤ lagWeight a t := by unfold lagWeight; positivity
    exact mul_nonneg (div_nonneg (sq_nonneg _) hxt.le) hw
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg (integrableOn_err_integrand a j hx)]
  have hp0 : p_lag a j 0 ≠ 0 := by
    unfold p_lag
    rw [Finset.sum_range_succ']
    have hrest : (Finset.range j).sum (fun k =>
        (-1 : ℝ) ^ (j + (k + 1)) *
          ((Nat.factorial j : ℝ) / (Nat.factorial (k + 1) : ℝ)) *
          (Nat.choose (j + a) (j - (k + 1)) : ℝ) * (0 : ℝ) ^ (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hrest, zero_add]
    simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.sub_zero, pow_zero,
      mul_one]
    have h1 : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have h2 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h3 : (Nat.choose (j + a) j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right j a)).ne'
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hcont_p : Continuous (p_lag a j) := by
    unfold p_lag
    fun_prop
  have hopen : IsOpen {t : ℝ | p_lag a j t ≠ 0} :=
    isOpen_ne.preimage hcont_p
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hp0
  have hsub : Ioo (0 : ℝ) δ ⊆ Function.support f ∩ Ioi (0 : ℝ) := by
    intro t ht
    refine ⟨?_, ht.1⟩
    have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    have hpt_ne : p_lag a j t ≠ 0 := hball hmem
    have ht0 : 0 < t := ht.1
    have hxt : 0 < x + t := by linarith
    have hw_pos : 0 < lagWeight a t := by unfold lagWeight; positivity
    exact ne_of_gt (mul_pos (div_pos (sq_pos_of_ne_zero hpt_ne) hxt) hw_pos)
  have hvol : 0 < volume (Ioo (0 : ℝ) δ) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le hvol (measure_mono hsub)

end

end Ms14MellinAux

theorem Conjectures.Erdos.Ms14MellinEnergyTailAndGaussLaguerreError :
    (let recPair : ℕ → ℝ → ℝ × ℝ → ℕ → ℝ × ℝ := fun a x init n =>
      Nat.rec init (fun k acc =>
        let m : ℝ := ((k + 2 : ℕ) : ℝ)
        (acc.2, (x + 2 * m + (a : ℝ) - 1) * acc.2 - (m - 1) * (m + (a : ℝ) - 1) * acc.1)) n
    let N_gl : ℕ → ℕ → ℝ → ℝ := fun a j x => (recPair a x (0, 1) (j - 1)).2
    let D_gl : ℕ → ℕ → ℝ → ℝ := fun a j x => (recPair a x (1, x + (a : ℝ) + 1) (j - 1)).2
    let p_lag : ℕ → ℕ → ℝ → ℝ := fun a j t =>
      (Finset.range (j + 1)).sum fun k =>
        (-1 : ℝ) ^ (j + k) *
          ((Nat.factorial j : ℝ) / (Nat.factorial k : ℝ)) *
          (Nat.choose (j + a) (j - k) : ℝ) * t ^ k
    let D_fn : ℝ → ℝ := fun x =>
      MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun u : ℝ => Real.exp (-(x * u)) / (1 + u) ^ 2)
    (∀ x : ℝ, 0 < x →
      MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (1 : ℝ)))
        (fun u : ℝ => u ^ 3 * Real.exp (-(x * u))) =
        Real.exp (-x) * (x ^ 3 + 3 * x ^ 2 + 6 * x + 6) / x ^ 4 ∧
      D_fn x =
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => t * Real.exp (-t) / (x + t)) ∧
      1 - x * D_fn x =
        2 * MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => (t ^ 2 * Real.exp (-t) / 2) / (x + t))) ∧
    (∀ (a j : ℕ) (x : ℝ), 1 ≤ j → 0 < x →
      let mu_int : ℝ :=
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => (t ^ a * Real.exp (-t) / (Nat.factorial a : ℝ)) / (x + t))
      let err_int : ℝ :=
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => ((p_lag a j t) ^ 2 / (x + t)) * (t ^ a * Real.exp (-t) / (Nat.factorial a : ℝ)))
      D_gl a j x = (-1 : ℝ) ^ j * p_lag a j (-x) ∧
      0 < D_gl a j x ∧
      mu_int - N_gl a j x / D_gl a j x = ((p_lag a j (-x)) ^ 2)⁻¹ * err_int ∧
      0 < mu_int - N_gl a j x / D_gl a j x) ∧
    (∀ (j : ℕ) (x : ℝ), 1 ≤ j → 0 < x →
      N_gl 1 j x / D_gl 1 j x < D_fn x ∧
      D_fn x < (1 - 2 * (N_gl 2 j x / D_gl 2 j x)) / x)) := by
  dsimp only
  have hpart1 : ∀ x : ℝ, 0 < x →
      MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (1 : ℝ)))
        (fun u : ℝ => u ^ 3 * Real.exp (-(x * u))) =
        Real.exp (-x) * (x ^ 3 + 3 * x ^ 2 + 6 * x + 6) / x ^ 4 ∧
      Ms14MellinAux.D_fn x =
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => t * Real.exp (-t) / (x + t)) ∧
      1 - x * Ms14MellinAux.D_fn x =
        2 * MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => (t ^ 2 * Real.exp (-t) / 2) / (x + t)) := by
    intro x hx
    exact ⟨Ms14MellinAux.integral_u3_exp_neg_Ioi_one hx,
      Ms14MellinAux.D_fn_eq_mellin hx,
      Ms14MellinAux.one_sub_x_mul_D_fn hx⟩
  have hpart2 : ∀ (a j : ℕ) (x : ℝ), 1 ≤ j → 0 < x →
      let mu_int : ℝ :=
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => (t ^ a * Real.exp (-t) / (Nat.factorial a : ℝ)) / (x + t))
      let err_int : ℝ :=
        MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun t : ℝ => ((Ms14MellinAux.p_lag a j t) ^ 2 / (x + t)) *
            (t ^ a * Real.exp (-t) / (Nat.factorial a : ℝ)))
      Ms14MellinAux.D_gl a j x = (-1 : ℝ) ^ j * Ms14MellinAux.p_lag a j (-x) ∧
      0 < Ms14MellinAux.D_gl a j x ∧
      mu_int - Ms14MellinAux.N_gl a j x / Ms14MellinAux.D_gl a j x =
        ((Ms14MellinAux.p_lag a j (-x)) ^ 2)⁻¹ * err_int ∧
      0 < mu_int - Ms14MellinAux.N_gl a j x / Ms14MellinAux.D_gl a j x := by
    intro a j x hj hx
    have hD_eq := Ms14MellinAux.D_gl_eq_p_lag a j x hj
    have hD_pos := Ms14MellinAux.D_gl_pos a j x hj hx
    have hrem := Ms14MellinAux.gauss_laguerre_remainder a j hj hx
    have herr_pos := Ms14MellinAux.err_integral_pos a j hx
    have hP_ne : Ms14MellinAux.p_lag a j (-x) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hD_eq
      linarith
    have hrem_pos : 0 < ((Ms14MellinAux.p_lag a j (-x)) ^ 2)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), ((Ms14MellinAux.p_lag a j t) ^ 2 / (x + t)) *
          Ms14MellinAux.lagWeight a t :=
      mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hP_ne)) herr_pos
    refine ⟨hD_eq, hD_pos, hrem, ?_⟩
    change 0 < (∫ t in Set.Ioi (0 : ℝ), Ms14MellinAux.lagWeight a t / (x + t)) -
      Ms14MellinAux.N_gl a j x / Ms14MellinAux.D_gl a j x
    rw [hrem]
    exact hrem_pos
  refine ⟨hpart1, hpart2, ?_⟩
  intro j x hj hx
  obtain ⟨_, hD_eq, h1_eq⟩ := hpart1 x hx
  have h1_pos := (hpart2 1 j x hj hx).2.2.2
  have h2_pos := (hpart2 2 j x hj hx).2.2.2
  have hmu1 : MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
      (fun t : ℝ => (t ^ 1 * Real.exp (-t) / (Nat.factorial 1 : ℝ)) / (x + t)) =
      Ms14MellinAux.D_fn x := by
    rw [hD_eq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [pow_one, Nat.factorial_one]
  have hmu2 : 2 * MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
      (fun t : ℝ => (t ^ 2 * Real.exp (-t) / (Nat.factorial 2 : ℝ)) / (x + t)) =
      1 - x * Ms14MellinAux.D_fn x := by
    rw [h1_eq]
    simp only [Nat.factorial_two, Nat.cast_ofNat]
  constructor
  · change Ms14MellinAux.N_gl 1 j x / Ms14MellinAux.D_gl 1 j x < Ms14MellinAux.D_fn x
    rw [hmu1] at h1_pos
    linarith
  · change Ms14MellinAux.D_fn x <
      (1 - 2 * (Ms14MellinAux.N_gl 2 j x / Ms14MellinAux.D_gl 2 j x)) / x
    rw [lt_div_iff₀ hx]
    linarith

