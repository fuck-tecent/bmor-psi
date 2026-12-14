import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLiAnalyticCore

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 3: Complex rational basis `psiC`, `psiErrC`, and `C^2` bounds -/

/-- Complex rational basis `ψ_k(v) = (1 + i v)^(-k)`. -/
noncomputable def psiC (k : ℕ) (v : ℝ) : ℂ :=
  (((1 : ℂ) + Complex.I * (v : ℂ)) ^ k)⁻¹

lemma norm_psiC_eq (k : ℕ) (v : ℝ) :
    ‖psiC k v‖ = (1 + v ^ 2) ^ (-(k : ℝ) / 2) := by
  unfold psiC
  rw [norm_inv, norm_pow, norm_one_add_I_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1; ring

lemma norm_psiC_le_inv_sq {k : ℕ} (hk : 4 ≤ k) (v : ℝ) :
    ‖psiC k v‖ ≤ 1 / (1 + v ^ 2) ^ 2 := by
  rw [norm_psiC_eq]
  have hge1 : (1 : ℝ) ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg v]
  have hexp : -(k : ℝ) / 2 ≤ -2 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc (1 + v ^ 2) ^ (-(k : ℝ) / 2) ≤ (1 + v ^ 2) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hge1 hexp
    _ = 1 / (1 + v ^ 2) ^ 2 := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]

lemma wSixHat_even_eq_psiC (v : ℝ) :
    wSixHat_even v = (1440 / (2 * Real.pi) ^ 7) * (psiC 7 v).re := by
  unfold wSixHat_even
  rw [wSixHat_neg, Complex.add_conj]
  unfold wSixHat psiC
  have h1 : (720 : ℂ) / ((2 * (Real.pi : ℂ)) ^ 7 * ((1 : ℂ) + Complex.I * (v : ℂ)) ^ 7) =
      (((720 / (2 * Real.pi) ^ 7 : ℝ) : ℂ)) * (((1 : ℂ) + Complex.I * (v : ℂ)) ^ 7)⁻¹ := by
    push_cast; rw [div_eq_mul_inv, mul_inv]; ring
  rw [h1]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma wSixHat_odd_eq_psiC (v : ℝ) :
    wSixHat_odd v = -(1440 / (2 * Real.pi) ^ 7) * (psiC 7 v).im := by
  unfold wSixHat_odd
  rw [wSixHat_neg, Complex.sub_conj]
  unfold wSixHat psiC
  have h1 : (720 : ℂ) / ((2 * (Real.pi : ℂ)) ^ 7 * ((1 : ℂ) + Complex.I * (v : ℂ)) ^ 7) =
      (((720 / (2 * Real.pi) ^ 7 : ℝ) : ℂ)) * (((1 : ℂ) + Complex.I * (v : ℂ)) ^ 7)⁻¹ := by
    push_cast; rw [div_eq_mul_inv, mul_inv]; ring
  rw [h1]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma hasDerivAt_psiC (k : ℕ) (v : ℝ) :
    HasDerivAt (psiC k) (-(k : ℂ) * Complex.I * psiC (k + 1) v) v := by
  induction k with
  | zero =>
    have hfun : psiC 0 = fun _ => (1 : ℂ) := by ext x; simp [psiC]
    rw [hfun]
    simpa using hasDerivAt_const v (1 : ℂ)
  | succ m ih =>
    have h1 : HasDerivAt (psiC 1) (-Complex.I * psiC 2 v) v := by
      have hz : HasDerivAt (fun x : ℝ => (1 : ℂ) + Complex.I * (x : ℂ)) Complex.I v := by
        have h := Complex.ofRealCLM.hasDerivAt (x := v)
        simpa using (h.const_mul Complex.I).const_add (1 : ℂ)
      have hinv := hz.inv (one_add_I_mul_ne_zero v)
      have hfun : psiC 1 = fun x : ℝ => ((1 : ℂ) + Complex.I * (x : ℂ))⁻¹ := by ext x; simp [psiC]
      rw [hfun]
      convert hinv using 1
      unfold psiC; ring
    have hmul : psiC (m + 1) = fun x : ℝ => psiC m x * psiC 1 x := by
      ext x; unfold psiC; rw [pow_succ, mul_inv, pow_one]
    rw [hmul]
    convert ih.mul h1 using 1
    have hstep1 : psiC (m + 1) v * psiC 1 v = psiC (m + 1 + 1) v := by
      unfold psiC; rw [pow_one, ← mul_inv, ← pow_succ]
    have hstep2 : psiC m v * psiC 2 v = psiC (m + 1 + 1) v := by
      unfold psiC; rw [← mul_inv, ← pow_add]
    push_cast
    linear_combination (m : ℂ) * Complex.I * hstep1 + Complex.I * hstep2

lemma hasDerivAt_psiC_exp (k : ℕ) (α : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => psiC k (α * Real.exp (-s)))
      ((k : ℂ) * (psiC k (α * Real.exp (-t)) - psiC (k + 1) (α * Real.exp (-t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => α * Real.exp (-s)) (-(α * Real.exp (-t))) t := by
    have := ((hasDerivAt_neg t).exp).const_mul α
    convert this using 1; ring
  have h2 := (hasDerivAt_psiC k (α * Real.exp (-t))).scomp t h1
  refine h2.congr_deriv ?_
  unfold psiC
  rw [Complex.real_smul]
  have hz_ne : (1 : ℂ) + Complex.I * ((α * Real.exp (-t) : ℝ) : ℂ) ≠ 0 := one_add_I_mul_ne_zero _
  field_simp [hz_ne]
  push_cast; ring

/-- Exact integration-by-parts recurrence for `∫_{u > 0} psiC k (u^2) du`. -/
lemma integral_psiC_sq_recurrence {k : ℕ} (hk : 3 ≤ k) :
    (k : ℂ) * ((∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)) - ∫ u in Set.Ioi (0 : ℝ), psiC (k + 1) (u ^ 2)) =
      (1 / 2 : ℂ) * ∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2) := by
  have hint_k : ∀ m : ℕ, 3 ≤ m → IntegrableOn (fun u : ℝ => psiC m (u ^ 2)) (Set.Ioi 0) := by
    intro m hm
    have hcont : Continuous (fun u : ℝ => psiC m (u ^ 2)) := by
      unfold psiC
      exact ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))).pow m).inv₀
        (fun u => pow_ne_zero m (one_add_I_mul_ne_zero (u ^ 2)))
    have hdom : IntegrableOn (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_psiC_eq]
    have hge1 : (1 : ℝ) ≤ 1 + (u ^ 2) ^ 2 := by nlinarith [sq_nonneg (u ^ 2)]
    have hexp : -(m : ℝ) / 2 ≤ -1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hle : 1 + u ^ 2 ≤ 2 * (1 + (u ^ 2) ^ 2) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
    calc (1 + (u ^ 2) ^ 2) ^ (-(m : ℝ) / 2) ≤ (1 + (u ^ 2) ^ 2) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hge1 hexp
      _ = 2 / (2 * (1 + (u ^ 2) ^ 2)) := by rw [Real.rpow_neg_one]; field_simp
      _ ≤ 2 / (1 + u ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
  have hF : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => (x : ℂ) * psiC k (x ^ 2))
        ((1 - 2 * (k : ℂ)) * psiC k (u ^ 2) + 2 * (k : ℂ) * psiC (k + 1) (u ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => psiC k (x ^ 2))
        ((-(k : ℂ) * Complex.I * psiC (k + 1) (u ^ 2)) * (2 * (u : ℂ))) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      refine ((hasDerivAt_psiC k (u ^ 2)).scomp u hsq).congr_deriv ?_
      rw [Complex.real_smul]; push_cast; ring
    convert h1.mul h2 using 1
    unfold psiC
    have hz_ne : (1 : ℂ) + Complex.I * ((u ^ 2 : ℝ) : ℂ) ≠ 0 := one_add_I_mul_ne_zero _
    field_simp [hz_ne]; push_cast; ring
  have hcont0 : ContinuousWithinAt (fun x : ℝ => (x : ℂ) * psiC k (x ^ 2)) (Set.Ici 0) 0 := by
    have hcont : Continuous (fun x : ℝ => (x : ℂ) * psiC k (x ^ 2)) :=
      Complex.continuous_ofReal.mul
        (((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))).pow k).inv₀
          (fun u => pow_ne_zero k (one_add_I_mul_ne_zero (u ^ 2))))
    exact hcont.continuousWithinAt
  have htend : Tendsto (fun x : ℝ => (x : ℂ) * psiC k (x ^ 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ x : ℝ in atTop, ‖(x : ℂ) * psiC k (x ^ 2)‖ ≤ x⁻¹ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_psiC_eq]
      have hge1 : (1 : ℝ) ≤ 1 + (x ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2)]
      have hexp : -(k : ℝ) / 2 ≤ -1 := by
        have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have h1 : (1 + (x ^ 2) ^ 2) ^ (-(k : ℝ) / 2) ≤ (1 + (x ^ 2) ^ 2) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hge1 hexp
      rw [Real.rpow_neg_one] at h1
      have hx2 : x ^ 2 ≤ 1 + (x ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
      calc x * (1 + (x ^ 2) ^ 2) ^ (-(k : ℝ) / 2) ≤ x * (1 + (x ^ 2) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ x * (x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hx2) (by linarith)
        _ = x⁻¹ := by field_simp [show x ≠ 0 by linarith]
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbd tendsto_inv_atTop_zero
  have hint_comb : IntegrableOn (fun u : ℝ =>
      (1 - 2 * (k : ℂ)) * psiC k (u ^ 2) + 2 * (k : ℂ) * psiC (k + 1) (u ^ 2)) (Set.Ioi 0) :=
    ((hint_k k hk).const_mul _).add ((hint_k (k + 1) (by omega)).const_mul _)
  have h0 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hF hint_comb htend
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h0
  rw [integral_add ((hint_k k hk).const_mul _) ((hint_k (k + 1) (by omega)).const_mul _),
    integral_const_mul, integral_const_mul] at h0
  linear_combination -(1 / 2 : ℂ) * h0

/-- Complex sum-minus-integral remainder for `psiC k (β * s^2)`. -/
noncomputable def psiErrC (k : ℕ) (β : ℝ) : ℂ :=
  (∑' s : ℕ, psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)) -
    (((Real.sqrt β)⁻¹ : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)

lemma summable_psiC_sq {k : ℕ} (hk : 4 ≤ k) {β : ℝ} (hβ : 0 < β) :
    Summable (fun s : ℕ => psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded
    (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left (β ^ 2)⁻¹)
    (fun s => ?_)
  have hs : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
  have hs2 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hs
  have hs4 : ((s + 1 : ℕ) : ℝ) ^ 2 ≤ ((s + 1 : ℕ) : ℝ) ^ 4 := by nlinarith
  have hge1 : 1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2 ≤ (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (β * ((s + 1 : ℕ) : ℝ) ^ 2)]
  calc ‖psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖
      ≤ 1 / (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 2 := norm_psiC_le_inv_sq hk _
    _ ≤ 1 / (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hge1
    _ ≤ 1 / (β ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 4) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity); nlinarith
    _ ≤ (β ^ 2)⁻¹ * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [show (β ^ 2)⁻¹ * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 / (β ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hs4 (sq_nonneg β))

set_option maxHeartbeats 800000 in
/-- Uniform bound `‖psiErrC k β‖ ≤ (8 * k + 16) * min 1 (√β)⁻¹` for `k ≥ 4`, `β > 0`. -/
theorem norm_psiErrC_le {k : ℕ} (hk : 4 ≤ k) {β : ℝ} (hβ : 0 < β) :
    ‖psiErrC k β‖ ≤ ((k : ℝ) * 8 + 16) * min 1 (Real.sqrt β)⁻¹ := by
  have hint_norm : IntegrableOn (fun u : ℝ => psiC k (u ^ 2)) (Set.Ioi 0) := by
    have hcont : Continuous (fun u : ℝ => psiC k (u ^ 2)) := by
      unfold psiC
      exact ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))).pow k).inv₀
        (fun u => pow_ne_zero k (one_add_I_mul_ne_zero (u ^ 2)))
    have hdom : IntegrableOn (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    filter_upwards with u
    have hge1 : 1 + (u ^ 2) ^ 2 ≤ (1 + (u ^ 2) ^ 2) ^ 2 := by nlinarith [sq_nonneg (u ^ 2)]
    have hle : 1 + u ^ 2 ≤ 2 * (1 + (u ^ 2) ^ 2) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
    calc ‖psiC k (u ^ 2)‖ ≤ 1 / (1 + (u ^ 2) ^ 2) ^ 2 := norm_psiC_le_inv_sq hk _
      _ ≤ 1 / (1 + (u ^ 2) ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hge1
      _ = 2 / (2 * (1 + (u ^ 2) ^ 2)) := by field_simp
      _ ≤ 2 / (1 + u ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
  have hint_val_le : ‖∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)‖ ≤ 4 := by
    have hdom : IntegrableOn (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    calc ‖∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), ‖psiC k (u ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on hint_norm.norm hdom measurableSet_Ioi (fun u _ => ?_)
          have hge1 : 1 + (u ^ 2) ^ 2 ≤ (1 + (u ^ 2) ^ 2) ^ 2 := by nlinarith [sq_nonneg (u ^ 2)]
          have hle : 1 + u ^ 2 ≤ 2 * (1 + (u ^ 2) ^ 2) := by nlinarith [sq_nonneg (u ^ 2 - 1)]
          calc ‖psiC k (u ^ 2)‖ ≤ 1 / (1 + (u ^ 2) ^ 2) ^ 2 := norm_psiC_le_inv_sq hk _
            _ ≤ 1 / (1 + (u ^ 2) ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hge1
            _ = 2 / (2 * (1 + (u ^ 2) ^ 2)) := by field_simp
            _ ≤ 2 / (1 + u ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
      _ = Real.pi := by
          have hfull : (∫ u : ℝ, (2 : ℝ) / (1 + u ^ 2)) = 2 * Real.pi := by
            have : (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) = fun u => 2 * (1 + u ^ 2)⁻¹ := by
              ext u; simp [div_eq_mul_inv]
            rw [this, integral_const_mul, integral_univ_inv_one_add_sq]
          have hint_all : Integrable (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) :=
            (integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by simp [div_eq_mul_inv]))
          have hsplit : (∫ u : ℝ, (2 : ℝ) / (1 + u ^ 2)) =
              (∫ u in Set.Iic (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) + ∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2) := by
            rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
          have hneg : (∫ u in Set.Iic (0 : ℝ), (2 : ℝ) / (1 + u ^ 2)) =
              ∫ u in Set.Ioi (0 : ℝ), (2 : ℝ) / (1 + u ^ 2) := by
            rw [MeasureTheory.integral_Iic_eq_integral_Iio]
            have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
              ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
              exact ⟨fun ⟨x, hx, h⟩ => by linarith, fun hy => ⟨-y, by linarith, neg_neg y⟩⟩
            have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
              (fun x (_ : x ∈ Set.Ioi (0 : ℝ)) => (hasDerivAt_neg x).hasDerivWithinAt)
              (fun _ _ _ _ h => neg_injective h) (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2))
            rw [himg] at hsub; rw [hsub]; simp
          linarith
      _ ≤ 4 := Real.pi_lt_four.le
  by_cases hβ1 : 1 ≤ β
  · have hmin : min 1 (Real.sqrt β)⁻¹ = (Real.sqrt β)⁻¹ := by
      apply min_eq_right; rw [inv_le_one₀ (Real.sqrt_pos.mpr hβ), Real.one_le_sqrt]; exact hβ1
    rw [hmin]; unfold psiErrC
    have hsum_le : ‖∑' s : ℕ, psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖ ≤ 2 * (Real.sqrt β)⁻¹ := by
      have hbd : ∀ s : ℕ, ‖psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖ ≤
          (Real.sqrt β)⁻¹ * (1 / ((s + 1 : ℕ) : ℝ) ^ 2) := by
        intro s
        have hs : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        have hsq : Real.sqrt β ≤ β ^ 2 := by
          have h1 : Real.sqrt β ≤ β := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
          nlinarith
        have hge1 : 1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2 ≤ (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (β * ((s + 1 : ℕ) : ℝ) ^ 2)]
        calc ‖psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖
            ≤ 1 / (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 2 := norm_psiC_le_inv_sq hk _
          _ ≤ 1 / (1 + (β * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hge1
          _ ≤ 1 / (β ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 4) := by
              apply div_le_div_of_nonneg_left zero_le_one (by positivity); nlinarith
          _ ≤ 1 / (Real.sqrt β * ((s + 1 : ℕ) : ℝ) ^ 2) := by
              apply div_le_div_of_nonneg_left zero_le_one (by positivity)
              have hs2 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hs
              exact mul_le_mul hsq (by nlinarith) (sq_nonneg _) (sq_nonneg β)
          _ = (Real.sqrt β)⁻¹ * (1 / ((s + 1 : ℕ) : ℝ) ^ 2) := by ring
      have hsum_rhs : Summable (fun s : ℕ => (Real.sqrt β)⁻¹ * ((1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2)) :=
        ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
          (fun r => by simp [one_div]) |>.mul_left _
      calc ‖∑' s : ℕ, psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖
          ≤ ∑' s : ℕ, ‖psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖ := norm_tsum_le_tsum_norm (summable_psiC_sq hk hβ).norm
        _ ≤ ∑' s : ℕ, (Real.sqrt β)⁻¹ * (1 / ((s + 1 : ℕ) : ℝ) ^ 2) :=
            (summable_psiC_sq hk hβ).norm.tsum_le_tsum hbd hsum_rhs
        _ = (Real.sqrt β)⁻¹ * ∑' s : ℕ, 1 / ((s + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
        _ ≤ (Real.sqrt β)⁻¹ * 2 := mul_le_mul_of_nonneg_left tsum_inv_succ_sq_le_two (by positivity)
        _ = 2 * (Real.sqrt β)⁻¹ := mul_comm _ _
    calc ‖_ - _‖ ≤ ‖∑' s : ℕ, psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖ +
          ‖(((Real.sqrt β)⁻¹ : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)‖ := norm_sub_le _ _
      _ = ‖∑' s : ℕ, psiC k (β * ((s + 1 : ℕ) : ℝ) ^ 2)‖ +
          (Real.sqrt β)⁻¹ * ‖∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ 2 * (Real.sqrt β)⁻¹ + (Real.sqrt β)⁻¹ * 4 := by
          nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg β)]
      _ ≤ ((k : ℝ) * 8 + 16) * (Real.sqrt β)⁻¹ := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg β)]
  · -- Case `0 < β < 1`: apply `sum_sub_integral_le_integral_abs_deriv` to `.re` and `.im`!
    push Not at hβ1
    have hmin : min 1 (Real.sqrt β)⁻¹ = 1 := by
      apply min_eq_left; rw [one_le_inv₀ (Real.sqrt_pos.mpr hβ), Real.sqrt_le_one]; exact hβ1.le
    rw [hmin, mul_one]
    have hpart : ∀ (L : ℂ →L[ℝ] ℝ), ‖L‖ ≤ 1 →
        |L (psiErrC k β)| ≤ (k : ℝ) * 4 := by
      intro L hL
      let f : ℝ → ℝ := fun x => L (psiC k (β * x ^ 2))
      let f' : ℝ → ℝ := fun x => L ((-(k : ℂ) * Complex.I * psiC (k + 1) (β * x ^ 2)) * ((2 * β * x : ℝ) : ℂ))
      have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' x) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => β * t ^ 2) (2 * β * x) x := by
          convert (hasDerivAt_pow 2 x).const_mul β using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => psiC k (β * t ^ 2))
            ((-(k : ℂ) * Complex.I * psiC (k + 1) (β * x ^ 2)) * ((2 * β * x : ℝ) : ℂ)) x := by
          refine ((hasDerivAt_psiC k (β * x ^ 2)).scomp x h1).congr_deriv ?_
          rw [Complex.real_smul]; ring
        exact L.hasFDerivAt.comp_hasDerivAt x h2
      have hf'_cont : ContinuousOn f' (Set.Ici 0) := by
        have hcont_psi : Continuous (fun x : ℝ => psiC (k + 1) (β * x ^ 2)) := by
          unfold psiC
          exact ((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_pow 2))))).pow (k + 1)).inv₀
            (fun x => pow_ne_zero (k + 1) (one_add_I_mul_ne_zero _))
        have hc : Continuous f' :=
          L.continuous.comp ((continuous_const.mul hcont_psi).mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
        exact hc.continuousOn
      have hf_int_C : IntegrableOn (fun x : ℝ => psiC k (β * x ^ 2)) (Set.Ioi 0) := by
        have himg : (fun x : ℝ => Real.sqrt β * x) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
          ext u; simp only [Set.mem_image, Set.mem_Ioi]
          exact ⟨fun ⟨x, hx, h⟩ => by rw [← h]; exact mul_pos (Real.sqrt_pos.mpr hβ) hx,
                 fun hu => ⟨u / Real.sqrt β, div_pos hu (Real.sqrt_pos.mpr hβ),
                   mul_div_cancel₀ u (Real.sqrt_pos.mpr hβ).ne'⟩⟩
        have hinj : Set.InjOn (fun x : ℝ => Real.sqrt β * x) (Set.Ioi (0 : ℝ)) :=
          fun _ _ _ _ h => mul_left_cancel₀ (Real.sqrt_pos.mpr hβ).ne' h
        have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => Real.sqrt β * t) (Real.sqrt β) (Set.Ioi 0) x :=
          fun x _ => by simpa using ((hasDerivAt_id x).const_mul (Real.sqrt β)).hasDerivWithinAt
        have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioi hd hinj (g := fun u : ℝ => psiC k (u ^ 2))
        rw [himg] at hiff
        have h1 : IntegrableOn (fun x : ℝ => (Real.sqrt β)⁻¹ • (|Real.sqrt β| • psiC k ((Real.sqrt β * x) ^ 2)))
            (Set.Ioi 0) := (hiff.mp hint_norm).smul (Real.sqrt β)⁻¹
        refine h1.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only
        rw [abs_of_pos (Real.sqrt_pos.mpr hβ), inv_smul_smul₀ (Real.sqrt_pos.mpr hβ).ne', mul_pow, Real.sq_sqrt hβ.le]
      have hf_int : IntegrableOn f (Set.Ioi 0) := L.integrable_comp hf_int_C
      have hg_int : IntegrableOn (fun v : ℝ => (k : ℝ) / (1 + v ^ 2)) (Set.Ioi 0) :=
        ((integrable_inv_one_add_sq.const_mul (k : ℝ)).congr (Eventually.of_forall (fun v => by
          simp [div_eq_mul_inv]))).integrableOn
      have hcov_f' : IntegrableOn (fun x : ℝ => (2 * β * x) * ((k : ℝ) / (1 + (β * x ^ 2) ^ 2))) (Set.Ioi 0) ∧
          (∫ x in Set.Ioi (0 : ℝ), (2 * β * x) * ((k : ℝ) / (1 + (β * x ^ 2) ^ 2))) =
            ∫ v in Set.Ioi (0 : ℝ), (k : ℝ) / (1 + v ^ 2) := by
        have himg : (fun x : ℝ => β * x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
          ext v; simp only [Set.mem_image, Set.mem_Ioi]
          exact ⟨fun ⟨x, hx, h⟩ => by rw [← h]; positivity,
                 fun hv => ⟨Real.sqrt (v / β), Real.sqrt_pos.mpr (div_pos hv hβ), by
                   rw [Real.sq_sqrt (div_nonneg hv.le hβ.le), mul_div_cancel₀ v hβ.ne']⟩⟩
        have hinj : Set.InjOn (fun x : ℝ => β * x ^ 2) (Set.Ioi (0 : ℝ)) := by
          intro x₁ hx₁ x₂ hx₂ h
          have h1 := congr_arg Real.sqrt (mul_left_cancel₀ hβ.ne' h)
          simpa [Real.sqrt_sq (Set.mem_Ioi.mp hx₁).le, Real.sqrt_sq (Set.mem_Ioi.mp hx₂).le] using h1
        have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => β * t ^ 2) (2 * β * x) (Set.Ioi 0) x :=
          fun x _ => by convert ((hasDerivAt_pow 2 x).const_mul β).hasDerivWithinAt using 1; ring
        have hiff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioi hd hinj (g := fun v : ℝ => (k : ℝ) / (1 + v ^ 2))
        rw [himg] at hiff
        have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj
          (fun v : ℝ => (k : ℝ) / (1 + v ^ 2))
        rw [himg] at hsub
        refine ⟨(hiff.mp hg_int).congr_fun (fun x hx => by
          dsimp only
          rw [abs_of_pos (mul_pos (mul_pos two_pos hβ) (Set.mem_Ioi.mp hx)), smul_eq_mul]) measurableSet_Ioi, ?_⟩
        rw [hsub]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        rw [abs_of_pos (mul_pos (mul_pos two_pos hβ) (Set.mem_Ioi.mp hx)), smul_eq_mul]
      have hf'_le : ∀ x ∈ Set.Ioi (0 : ℝ), |f' x| ≤ (2 * β * x) * ((k : ℝ) / (1 + (β * x ^ 2) ^ 2)) := by
        intro x hx
        have hx_pos : 0 < x := Set.mem_Ioi.mp hx
        have h1 : |f' x| ≤ ‖L‖ * ‖(-(k : ℂ) * Complex.I * psiC (k + 1) (β * x ^ 2)) * ((2 * β * x : ℝ) : ℂ)‖ := by
          simpa [f', Real.norm_eq_abs] using
            L.le_opNorm ((-(k : ℂ) * Complex.I * psiC (k + 1) (β * x ^ 2)) * ((2 * β * x : ℝ) : ℂ))
        have hnorm : ‖(-(k : ℂ) * Complex.I * psiC (k + 1) (β * x ^ 2)) * ((2 * β * x : ℝ) : ℂ)‖ ≤
            (2 * β * x) * ((k : ℝ) / (1 + (β * x ^ 2) ^ 2)) := by
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hge1 : 1 + (β * x ^ 2) ^ 2 ≤ (1 + (β * x ^ 2) ^ 2) ^ 2 := by nlinarith [sq_nonneg (β * x ^ 2)]
          have hp : ‖psiC (k + 1) (β * x ^ 2)‖ ≤ 1 / (1 + (β * x ^ 2) ^ 2) :=
            (norm_psiC_le_inv_sq (by omega) _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hge1)
          calc (k : ℝ) * ‖psiC (k + 1) (β * x ^ 2)‖ * (2 * β * x)
              ≤ (k : ℝ) * (1 / (1 + (β * x ^ 2) ^ 2)) * (2 * β * x) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg k)) (by positivity)
            _ = (2 * β * x) * ((k : ℝ) / (1 + (β * x ^ 2) ^ 2)) := by ring
        calc |f' x| ≤ 1 * ((2 * β * x) * ((k : ℝ) / (1 + (β * x ^ 2) ^ 2))) :=
              h1.trans (mul_le_mul hL hnorm (norm_nonneg _) zero_le_one)
          _ = _ := one_mul _
      have hf'_int : IntegrableOn (fun x => |f' x|) (Set.Ioi 0) :=
        Integrable.mono' hcov_f'.1 (hf'_cont.abs.aestronglyMeasurable measurableSet_Ici |>.mono_set Set.Ioi_subset_Ici_self)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hf'_le x hx)
      have hL_eq : L (psiErrC k β) = (∑' s : ℕ, f ((s + 1 : ℕ) : ℝ)) - ∫ x in Set.Ioi (0 : ℝ), f x := by
        unfold psiErrC
        rw [map_sub, L.map_tsum (summable_psiC_sq hk hβ)]
        congr 1
        have hcomp := integral_Ioi_comp_mul_sq (fun v => psiC k v) hβ
        rw [← Complex.real_smul, ← hcomp]
        exact (L.integral_comp_comm hf_int_C).symm
      rw [hL_eq]
      have hmain := sum_sub_integral_le_integral_abs_deriv hf_deriv hf'_cont hf_int hf'_int
        (L.hasSum (summable_psiC_sq hk hβ).hasSum).summable
      have hint_le : (∫ x in Set.Ioi (0 : ℝ), |f' x|) ≤ (k : ℝ) * 4 := by
        calc ∫ x in Set.Ioi (0 : ℝ), |f' x|
            ≤ ∫ x in Set.Ioi (0 : ℝ), (2 * β * x) * ((k : ℝ) / (1 + (β * x ^ 2) ^ 2)) :=
              MeasureTheory.setIntegral_mono_on hf'_int hcov_f'.1 measurableSet_Ioi hf'_le
          _ = ∫ v in Set.Ioi (0 : ℝ), (k : ℝ) / (1 + v ^ 2) := hcov_f'.2
          _ ≤ ∫ v : ℝ, (k : ℝ) / (1 + v ^ 2) :=
              MeasureTheory.setIntegral_le_integral
                ((integrable_inv_one_add_sq.const_mul (k : ℝ)).congr (Eventually.of_forall (fun t => by
                  simp [div_eq_mul_inv])))
                (Eventually.of_forall (fun v => by positivity))
          _ = (k : ℝ) * Real.pi := by
              have : (fun v : ℝ => (k : ℝ) / (1 + v ^ 2)) = fun v => (k : ℝ) * (1 + v ^ 2)⁻¹ := by
                ext v; simp [div_eq_mul_inv]
              rw [this, integral_const_mul, integral_univ_inv_one_add_sq]
          _ ≤ (k : ℝ) * 4 := mul_le_mul_of_nonneg_left Real.pi_lt_four.le (Nat.cast_nonneg k)
      exact hmain.trans hint_le
    have hre := hpart Complex.reCLM Complex.reCLM_norm.le
    have him := hpart Complex.imCLM Complex.imCLM_norm.le
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
    have htri : ‖psiErrC k β‖ ≤ |(psiErrC k β).re| + |(psiErrC k β).im| := Complex.norm_le_abs_re_add_abs_im _
    linarith [htri, hre, him]

/-- Exact derivative of `t ↦ psiErrC k (α * exp(-t))`! -/
theorem hasDerivAt_psiErrC_exp {k : ℕ} (hk : 4 ≤ k) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ => psiErrC k (α * Real.exp (-s)))
      ((k : ℂ) * (psiErrC k (α * Real.exp (-t)) - psiErrC (k + 1) (α * Real.exp (-t)))) t := by
  unfold psiErrC
  -- Term-by-term derivative of the `tsum` on `Ioo (t - 1) (t + 1)` using `hasDerivAt_tsum_of_isPreconnected`.
  let U : Set ℝ := Set.Ioo (t - 1) (t + 1)
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_conn : IsPreconnected U := isPreconnected_Ioo
  have ht_mem : t ∈ U := ⟨by linarith, by linarith⟩
  let γ0 : ℝ := α * Real.exp (-(t + 1))
  have hγ0_pos : 0 < γ0 := by positivity
  let bound : ℕ → ℝ := fun s => (2 * (k : ℝ)) / (γ0 ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2)
  have hbound_sum : Summable bound := by
    have h1 := ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left
      ((2 * (k : ℝ)) / γ0 ^ 2)
    refine h1.congr (fun s => by
      dsimp only [bound, Function.comp_apply]
      have hs_ne : (((s + 1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
      field_simp [hγ0_pos.ne', hs_ne])
  let gTerm : ℕ → ℝ → ℂ := fun s x => psiC k (α * Real.exp (-x) * ((s + 1 : ℕ) : ℝ) ^ 2)
  let gTerm' : ℕ → ℝ → ℂ := fun s x => (k : ℂ) * (psiC k (α * Real.exp (-x) * ((s + 1 : ℕ) : ℝ) ^ 2) -
      psiC (k + 1) (α * Real.exp (-x) * ((s + 1 : ℕ) : ℝ) ^ 2))
  have htsum_deriv : HasDerivAt (fun x : ℝ => ∑' s : ℕ, gTerm s x) (∑' s : ℕ, gTerm' s t) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g := gTerm) (g' := gTerm')
      hbound_sum hU_open hU_conn ?_ ?_ ht_mem ?_ ht_mem
    · intro s y _
      have h1 := hasDerivAt_psiC_exp k (α * ((s + 1 : ℕ) : ℝ) ^ 2) y
      have heq_f : gTerm s = fun x : ℝ => psiC k ((α * ((s + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-x)) := by
        ext x; dsimp only [gTerm]; congr 1; ring
      have heq_d : gTerm' s y = (k : ℂ) * (psiC k ((α * ((s + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-y)) -
          psiC (k + 1) ((α * ((s + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-y))) := by
        dsimp only [gTerm']; congr 2 <;> (congr 1; ring)
      rw [heq_f, heq_d]; exact h1
    · intro s y hy
      dsimp only [gTerm']
      have hγ_le : γ0 ≤ α * Real.exp (-y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.2])) hα.le
      have hs : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
      have hs2 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hs
      have hbd1 : ∀ m : ℕ, 4 ≤ m →
          ‖psiC m (α * Real.exp (-y) * ((s + 1 : ℕ) : ℝ) ^ 2)‖ ≤ 1 / (γ0 ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2) := by
        intro m hm
        have hge1 : 1 + (α * Real.exp (-y) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2 ≤
            (1 + (α * Real.exp (-y) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (α * Real.exp (-y) * ((s + 1 : ℕ) : ℝ) ^ 2)]
        calc ‖psiC m (α * Real.exp (-y) * ((s + 1 : ℕ) : ℝ) ^ 2)‖
            ≤ 1 / (1 + (α * Real.exp (-y) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) ^ 2 := norm_psiC_le_inv_sq hm _
          _ ≤ 1 / (1 + (α * Real.exp (-y) * ((s + 1 : ℕ) : ℝ) ^ 2) ^ 2) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hge1
          _ ≤ 1 / ((α * Real.exp (-y)) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 4) := by
              apply div_le_div_of_nonneg_left zero_le_one (by positivity); nlinarith
          _ ≤ 1 / (γ0 ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2) := by
              apply div_le_div_of_nonneg_left zero_le_one (by positivity)
              exact mul_le_mul (pow_le_pow_left₀ hγ0_pos.le hγ_le 2) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
      rw [norm_mul, Complex.norm_natCast]
      calc (k : ℝ) * ‖psiC k _ - psiC (k + 1) _‖
          ≤ (k : ℝ) * (‖psiC k _‖ + ‖psiC (k + 1) _‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg k)
        _ ≤ (k : ℝ) * (1 / (γ0 ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2) + 1 / (γ0 ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hbd1 k hk) (hbd1 (k + 1) (by omega))) (Nat.cast_nonneg k)
        _ = bound s := by dsimp only [bound]; ring
    · exact summable_psiC_sq hk (by positivity)
  have htsum_eq : (∑' s : ℕ, (k : ℂ) * (psiC k (α * Real.exp (-t) * ((s + 1 : ℕ) : ℝ) ^ 2) -
        psiC (k + 1) (α * Real.exp (-t) * ((s + 1 : ℕ) : ℝ) ^ 2))) =
      (k : ℂ) * ((∑' s : ℕ, psiC k (α * Real.exp (-t) * ((s + 1 : ℕ) : ℝ) ^ 2)) -
        ∑' s : ℕ, psiC (k + 1) (α * Real.exp (-t) * ((s + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [tsum_mul_left, (summable_psiC_sq hk (by positivity)).tsum_sub (summable_psiC_sq (by omega) (by positivity))]
  -- Derivative of `(Real.sqrt (α * Real.exp (-s)))⁻¹ = (Real.sqrt α)⁻¹ * Real.exp (s / 2)`.
  have hsqrt_eq : ∀ s : ℝ, (Real.sqrt (α * Real.exp (-s)))⁻¹ = (Real.sqrt α)⁻¹ * Real.exp (s / 2) := by
    intro s
    rw [Real.sqrt_mul hα.le, mul_inv, Real.sqrt_eq_rpow (Real.exp (-s)), ← Real.exp_mul, ← Real.exp_neg]
    congr 2; ring
  have hsqrt_deriv : HasDerivAt (fun s : ℝ => (((Real.sqrt (α * Real.exp (-s)))⁻¹ : ℝ) : ℂ))
      ((1 / 2 : ℂ) * (((Real.sqrt (α * Real.exp (-t)))⁻¹ : ℝ) : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (Real.sqrt α)⁻¹ * Real.exp (s / 2))
        ((1 / 2 : ℝ) * ((Real.sqrt α)⁻¹ * Real.exp (t / 2))) t := by
      have ha : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      convert (ha.exp).const_mul (Real.sqrt α)⁻¹ using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => (((Real.sqrt α)⁻¹ * Real.exp (s / 2) : ℝ) : ℂ))
        ((((1 / 2 : ℝ) * ((Real.sqrt α)⁻¹ * Real.exp (t / 2)) : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    have hfun : (fun s : ℝ => (((Real.sqrt (α * Real.exp (-s)))⁻¹ : ℝ) : ℂ)) =
        fun s : ℝ => (((Real.sqrt α)⁻¹ * Real.exp (s / 2) : ℝ) : ℂ) := by
      ext s; rw [hsqrt_eq s]
    rw [hfun]
    convert h2 using 1
    rw [hsqrt_eq t]; push_cast; rfl
  have hsub := htsum_deriv.sub (hsqrt_deriv.mul_const (∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)))
  convert hsub using 1
  rw [htsum_eq]
  have hrec := integral_psiC_sq_recurrence (by omega : 3 ≤ k)
  set S1 : ℂ := ∑' s : ℕ, psiC k (α * Real.exp (-t) * ((s + 1 : ℕ) : ℝ) ^ 2)
  set S2 : ℂ := ∑' s : ℕ, psiC (k + 1) (α * Real.exp (-t) * ((s + 1 : ℕ) : ℝ) ^ 2)
  set I1 : ℂ := ∫ u in Set.Ioi (0 : ℝ), psiC k (u ^ 2)
  set I2 : ℂ := ∫ u in Set.Ioi (0 : ℝ), psiC (k + 1) (u ^ 2)
  set R : ℂ := (((Real.sqrt (α * Real.exp (-t)))⁻¹ : ℝ) : ℂ)
  linear_combination -R * hrec

set_option maxHeartbeats 800000 in
/-- Explicit `C^2([0, 2])` bound for `t ↦ wSixHat_jac u (α * exp(-t))` (used for the `m₀ > K` tail). -/
theorem wSixHat_jac_C2_bound (u : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ F' F'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (fun s => wSixHat_jac u (α * Real.exp (-s))) (F' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t) ∧
      ContinuousOn F'' (Set.Icc (0 : ℝ) 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2,
        |wSixHat_jac u (α * Real.exp (-t))| ≤ 50000 * min 1 (α ^ 2)⁻¹ ∧
        |F' t| ≤ 50000 * min 1 (α ^ 2)⁻¹ ∧
        |F'' t| ≤ 50000 * min 1 (α ^ 2)⁻¹) := by
  let c : ℝ := 1440 / (2 * Real.pi) ^ 7
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h67 : (1440 : ℝ) ≤ 6 ^ 7 := by norm_num
    rw [div_le_one (by positivity)]
    exact h67.trans (pow_le_pow_left₀ (by norm_num) hpi 7)
  let L : ℂ →L[ℝ] ℝ := if u % 4 = 1 then Complex.reCLM else -Complex.imCLM
  have hL_norm : ‖L‖ ≤ 1 := by
    dsimp only [L]; split_ifs
    · exact Complex.reCLM_norm.le
    · rw [norm_neg]; exact Complex.imCLM_norm.le
  have hF_eq : ∀ s : ℝ, wSixHat_jac u (α * Real.exp (-s)) = c * L (psiC 7 (α * Real.exp (-s))) := by
    intro s; unfold wSixHat_jac; dsimp only [c, L]
    split_ifs
    · rw [wSixHat_even_eq_psiC]; rfl
    · rw [wSixHat_odd_eq_psiC]; simp [neg_mul]
  let F' : ℝ → ℝ := fun s => c * L (7 * (psiC 7 (α * Real.exp (-s)) - psiC 8 (α * Real.exp (-s))))
  let F'' : ℝ → ℝ := fun s => c * L (49 * psiC 7 (α * Real.exp (-s)) - 105 * psiC 8 (α * Real.exp (-s)) +
    56 * psiC 9 (α * Real.exp (-s)))
  have hpsi_bd : ∀ (m : ℕ), 4 ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) 2,
      ‖psiC m (α * Real.exp (-t))‖ ≤ 100 * min 1 (α ^ 2)⁻¹ := by
    intro m hm t ht
    have he_ge : Real.exp (-2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    have he2 : (1 : ℝ) / 10 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 2)]
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul he1 he1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ 10 := by norm_num
    have he_ge' : (1 : ℝ) / 10 ≤ Real.exp (-t) := he2.trans he_ge
    have hbase : ‖psiC m (α * Real.exp (-t))‖ ≤ 1 / (1 + (α * Real.exp (-t)) ^ 2) := by
      have hge1 : 1 + (α * Real.exp (-t)) ^ 2 ≤ (1 + (α * Real.exp (-t)) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (α * Real.exp (-t))]
      exact (norm_psiC_le_inv_sq hm _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hge1)
    refine hbase.trans ?_
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100), le_min_iff]
    constructor
    · rw [mul_one, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (α * Real.exp (-t))]
    · have h1 : (α / 10) ^ 2 ≤ (α * Real.exp (-t)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have h2 : α ^ 2 / 100 ≤ 1 + (α * Real.exp (-t)) ^ 2 := by linarith
      calc 1 / (1 + (α * Real.exp (-t)) ^ 2) ≤ 1 / (α ^ 2 / 100) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) h2
        _ = 100 * (α ^ 2)⁻¹ := by field_simp [hα.ne']
  refine ⟨F', F'', ?_, ?_, ?_, ?_⟩
  · intro t _
    have hfun : (fun s => wSixHat_jac u (α * Real.exp (-s))) = fun s => c * L (psiC 7 (α * Real.exp (-s))) :=
      funext hF_eq
    rw [hfun]
    have hd := (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_psiC_exp 7 α t)).const_mul c
    simpa [F'] using hd
  · intro t _
    have hd7 := hasDerivAt_psiC_exp 7 α t
    have hd8 := hasDerivAt_psiC_exp 8 α t
    have hcomb : HasDerivAt (fun s => (7 : ℂ) * (psiC 7 (α * Real.exp (-s)) - psiC 8 (α * Real.exp (-s))))
        (49 * psiC 7 (α * Real.exp (-t)) - 105 * psiC 8 (α * Real.exp (-t)) +
          56 * psiC 9 (α * Real.exp (-t))) t := by
      convert (hd7.sub hd8).const_mul (7 : ℂ) using 1; ring
    have hd := (L.hasFDerivAt.comp_hasDerivAt t hcomb).const_mul c
    simpa [F', F''] using hd
  · have hcont_p : ∀ m : ℕ, Continuous (fun s : ℝ => psiC m (α * Real.exp (-s))) := fun m => by
      unfold psiC
      exact ((continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg))))).pow m).inv₀
        (fun s => pow_ne_zero m (one_add_I_mul_ne_zero _))
    exact (continuous_const.mul (L.continuous.comp
      (((continuous_const.mul (hcont_p 7)).sub (continuous_const.mul (hcont_p 8))).add
        (continuous_const.mul (hcont_p 9))))).continuousOn
  · intro t ht
    have hb7 := hpsi_bd 7 (by omega) t ht
    have hb8 := hpsi_bd 8 (by omega) t ht
    have hb9 := hpsi_bd 9 (by omega) t ht
    have hL_le : ∀ z : ℂ, |c * L z| ≤ ‖z‖ := fun z => by
      rw [abs_mul, abs_of_pos hc_pos]
      have h1 : |L z| ≤ ‖L‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm z
      calc c * |L z| ≤ 1 * (1 * ‖z‖) :=
            mul_le_mul hc_le1 (h1.trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))) (abs_nonneg _) zero_le_one
        _ = ‖z‖ := by ring
    have hmin_nn : 0 ≤ min 1 (α ^ 2)⁻¹ := le_min zero_le_one (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · rw [hF_eq t]; linarith [hL_le (psiC 7 (α * Real.exp (-t))), hb7]
    · have h1 := hL_le (7 * (psiC 7 (α * Real.exp (-t)) - psiC 8 (α * Real.exp (-t))))
      have h2 : ‖(7 : ℂ) * (psiC 7 (α * Real.exp (-t)) - psiC 8 (α * Real.exp (-t)))‖ ≤
          7 * (‖psiC 7 (α * Real.exp (-t))‖ + ‖psiC 8 (α * Real.exp (-t))‖) := by
        rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      dsimp only [F']; linarith [h1, h2, hb7, hb8]
    · set z7 : ℂ := psiC 7 (α * Real.exp (-t))
      set z8 : ℂ := psiC 8 (α * Real.exp (-t))
      set z9 : ℂ := psiC 9 (α * Real.exp (-t))
      have h1 := hL_le (49 * z7 - 105 * z8 + 56 * z9)
      have h2 : ‖(49 : ℂ) * z7 - 105 * z8 + 56 * z9‖ ≤ 49 * ‖z7‖ + 105 * ‖z8‖ + 56 * ‖z9‖ := by
        calc _ ≤ ‖(49 : ℂ) * z7 - 105 * z8‖ + ‖(56 : ℂ) * z9‖ := norm_add_le _ _
          _ ≤ ‖(49 : ℂ) * z7‖ + ‖(105 : ℂ) * z8‖ + ‖(56 : ℂ) * z9‖ := by
              linarith [norm_sub_le ((49 : ℂ) * z7) (105 * z8)]
          _ = 49 * ‖z7‖ + 105 * ‖z8‖ + 56 * ‖z9‖ := by simp only [norm_mul, Complex.norm_ofNat]
      dsimp only [F'']; linarith [h1, h2, hb7, hb8, hb9]

set_option maxHeartbeats 800000 in
/-- Explicit `C^2([0, 2])` bound for the `M₃` square-sum remainder
`t ↦ ∑_{s ≥ 1} wSixHat_jac u (α e^{-t} s^2) - (√(α e^{-t}))⁻¹ ∫_0^∞ wSix(x^2) dx`. -/
theorem wSixHat_jac_sq_err_C2_bound (u : ℕ) {α : ℝ} (hα : 0 < α) :
    let F : ℝ → ℝ := fun t =>
      (∑' s : ℕ, wSixHat_jac u (α * Real.exp (-t) * ((s + 1 : ℕ) : ℝ) ^ 2)) -
        (Real.sqrt (α * Real.exp (-t)))⁻¹ * ∫ x in Set.Ioi (0 : ℝ), wSix (x ^ 2)
    ∃ F' F'' : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F (F' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t) ∧
      ContinuousOn F'' (Set.Icc (0 : ℝ) 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2,
        |F t| ≤ 100000 * min 1 (Real.sqrt α)⁻¹ ∧
        |F' t| ≤ 100000 * min 1 (Real.sqrt α)⁻¹ ∧
        |F'' t| ≤ 100000 * min 1 (Real.sqrt α)⁻¹) := by
  intro F
  let c : ℝ := 1440 / (2 * Real.pi) ^ 7
  have hc_pos : 0 < c := by positivity
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_one (by positivity)]
    exact (by norm_num : (1440 : ℝ) ≤ 6 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hpi 7)
  let L : ℂ →L[ℝ] ℝ := if u % 4 = 1 then Complex.reCLM else -Complex.imCLM
  have hL_norm : ‖L‖ ≤ 1 := by
    dsimp only [L]; split_ifs
    · exact Complex.reCLM_norm.le
    · rw [norm_neg]; exact Complex.imCLM_norm.le
  have hw_eq : ∀ v : ℝ, wSixHat_jac u v = c * L (psiC 7 v) := by
    intro v; unfold wSixHat_jac; dsimp only [c, L]
    split_ifs
    · rw [wSixHat_even_eq_psiC]; rfl
    · rw [wSixHat_odd_eq_psiC]; simp [neg_mul]
  have hint_psi7 : IntegrableOn (fun x : ℝ => psiC 7 (x ^ 2)) (Set.Ioi 0) := by
    have hcont : Continuous (fun u : ℝ => psiC 7 (u ^ 2)) := by
      unfold psiC
      exact ((continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2)))).pow 7).inv₀
        (fun u => pow_ne_zero 7 (one_add_I_mul_ne_zero (u ^ 2)))
    have hdom : IntegrableOn (fun u : ℝ => (2 : ℝ) / (1 + u ^ 2)) (Set.Ioi 0) :=
      ((integrable_inv_one_add_sq.const_mul 2).congr (Eventually.of_forall (fun t => by
        simp [div_eq_mul_inv]))).integrableOn
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    filter_upwards with x
    have hge1 : 1 + (x ^ 2) ^ 2 ≤ (1 + (x ^ 2) ^ 2) ^ 2 := by nlinarith [sq_nonneg (x ^ 2)]
    have hle : 1 + x ^ 2 ≤ 2 * (1 + (x ^ 2) ^ 2) := by nlinarith [sq_nonneg (x ^ 2 - 1)]
    calc ‖psiC 7 (x ^ 2)‖ ≤ 1 / (1 + (x ^ 2) ^ 2) ^ 2 := norm_psiC_le_inv_sq (by omega) _
      _ ≤ 1 / (1 + (x ^ 2) ^ 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hge1
      _ = 2 / (2 * (1 + (x ^ 2) ^ 2)) := by field_simp
      _ ≤ 2 / (1 + x ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
  have hF_eq : ∀ s : ℝ, F s = c * L (psiErrC 7 (α * Real.exp (-s))) := by
    intro s; dsimp only [F]; unfold psiErrC
    rw [map_sub, L.map_tsum (summable_psiC_sq (by omega) (by positivity)),
      ← Complex.real_smul, map_smul, smul_eq_mul, ← L.integral_comp_comm hint_psi7,
      mul_sub, ← tsum_mul_left]
    congr 1
    · refine tsum_congr (fun k => hw_eq _)
    · rw [← fresnel_wSix_jac u]
      have hint_eq : (∫ x in Set.Ioi (0 : ℝ), wSixHat_jac u (x ^ 2)) =
          c * ∫ x in Set.Ioi (0 : ℝ), L (psiC 7 (x ^ 2)) := by
        rw [← integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => hw_eq _)
      rw [hint_eq]; ring
  let F' : ℝ → ℝ := fun s => c * L (7 * (psiErrC 7 (α * Real.exp (-s)) - psiErrC 8 (α * Real.exp (-s))))
  let F'' : ℝ → ℝ := fun s => c * L (49 * psiErrC 7 (α * Real.exp (-s)) - 105 * psiErrC 8 (α * Real.exp (-s)) +
    56 * psiErrC 9 (α * Real.exp (-s)))
  have herr_bd : ∀ (m : ℕ), 4 ≤ m → m ≤ 9 → ∀ t ∈ Set.Icc (0 : ℝ) 2,
      ‖psiErrC m (α * Real.exp (-t))‖ ≤ 300 * min 1 (Real.sqrt α)⁻¹ := by
    intro m hm1 hm2 t ht
    have hb := norm_psiErrC_le hm1 (by positivity : 0 < α * Real.exp (-t))
    have hcoeff : (m : ℝ) * 8 + 16 ≤ 88 := by
      have : (m : ℝ) ≤ 9 := by exact_mod_cast hm2
      linarith
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hsqrt_le : (Real.sqrt (α * Real.exp (-t)))⁻¹ ≤ 3 * (Real.sqrt α)⁻¹ := by
      rw [Real.sqrt_mul hα.le, mul_inv, Real.sqrt_eq_rpow (Real.exp (-t)), ← Real.exp_mul, ← Real.exp_neg]
      have harg : -(-t * (1 / 2)) = t / 2 := by ring
      rw [harg]
      have he_le : Real.exp (t / 2) ≤ 3 :=
        (Real.exp_le_exp.mpr (by linarith [ht.2] : t / 2 ≤ 1)).trans he1
      calc (Real.sqrt α)⁻¹ * Real.exp (t / 2) ≤ (Real.sqrt α)⁻¹ * 3 :=
            mul_le_mul_of_nonneg_left he_le (by positivity)
        _ = 3 * (Real.sqrt α)⁻¹ := mul_comm _ _
    have hmin_le' : min 1 (Real.sqrt (α * Real.exp (-t)))⁻¹ ≤ 3 * min 1 (Real.sqrt α)⁻¹ := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), le_min_iff]
      exact ⟨(min_le_left _ _).trans (by norm_num), (min_le_right _ _).trans hsqrt_le⟩
    have hmin_nn : 0 ≤ min 1 (Real.sqrt (α * Real.exp (-t)))⁻¹ := le_min zero_le_one (by positivity)
    calc ‖psiErrC m (α * Real.exp (-t))‖ ≤ ((m : ℝ) * 8 + 16) * min 1 (Real.sqrt (α * Real.exp (-t)))⁻¹ := hb
      _ ≤ 88 * (3 * min 1 (Real.sqrt α)⁻¹) := mul_le_mul hcoeff hmin_le' hmin_nn (by norm_num)
      _ ≤ 300 * min 1 (Real.sqrt α)⁻¹ := by nlinarith [le_min zero_le_one (inv_nonneg.mpr (Real.sqrt_nonneg α))]
  refine ⟨F', F'', ?_, ?_, ?_, ?_⟩
  · intro t _
    have hfun : F = fun s => c * L (psiErrC 7 (α * Real.exp (-s))) := funext hF_eq
    rw [hfun]
    simpa [F'] using (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_psiErrC_exp (k := 7) (by omega) hα t)).const_mul c
  · intro t _
    have hd7 := hasDerivAt_psiErrC_exp (k := 7) (by omega) hα t
    have hd8 := hasDerivAt_psiErrC_exp (k := 8) (by omega) hα t
    have hcomb : HasDerivAt (fun s => (7 : ℂ) * (psiErrC 7 (α * Real.exp (-s)) - psiErrC 8 (α * Real.exp (-s))))
        (49 * psiErrC 7 (α * Real.exp (-t)) - 105 * psiErrC 8 (α * Real.exp (-t)) +
          56 * psiErrC 9 (α * Real.exp (-t))) t := by
      convert (hd7.sub hd8).const_mul (7 : ℂ) using 1; ring
    simpa [F', F''] using (L.hasFDerivAt.comp_hasDerivAt t hcomb).const_mul c
  · have hcont_e : ∀ m : ℕ, 4 ≤ m → Continuous (fun s : ℝ => psiErrC m (α * Real.exp (-s))) :=
      fun m hm => continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_psiErrC_exp hm hα t).continuousAt)
    exact (continuous_const.mul (L.continuous.comp
      (((continuous_const.mul (hcont_e 7 (by omega))).sub (continuous_const.mul (hcont_e 8 (by omega)))).add
        (continuous_const.mul (hcont_e 9 (by omega)))))).continuousOn
  · intro t ht
    have hb7 := herr_bd 7 (by omega) (by omega) t ht
    have hb8 := herr_bd 8 (by omega) (by omega) t ht
    have hb9 := herr_bd 9 (by omega) (by omega) t ht
    have hL_le : ∀ z : ℂ, |c * L z| ≤ ‖z‖ := fun z => by
      rw [abs_mul, abs_of_pos hc_pos]
      have h1 : |L z| ≤ ‖L‖ * ‖z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm z
      calc c * |L z| ≤ 1 * (1 * ‖z‖) :=
            mul_le_mul hc_le1 (h1.trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))) (abs_nonneg _) zero_le_one
        _ = ‖z‖ := by ring
    have hmin_nn : 0 ≤ min 1 (Real.sqrt α)⁻¹ := le_min zero_le_one (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · rw [hF_eq t]; linarith [hL_le (psiErrC 7 (α * Real.exp (-t))), hb7]
    · have h1 := hL_le (7 * (psiErrC 7 (α * Real.exp (-t)) - psiErrC 8 (α * Real.exp (-t))))
      have h2 : ‖(7 : ℂ) * (psiErrC 7 (α * Real.exp (-t)) - psiErrC 8 (α * Real.exp (-t)))‖ ≤
          7 * (‖psiErrC 7 (α * Real.exp (-t))‖ + ‖psiErrC 8 (α * Real.exp (-t))‖) := by
        rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      dsimp only [F']; linarith [h1, h2, hb7, hb8]
    · set z7 : ℂ := psiErrC 7 (α * Real.exp (-t))
      set z8 : ℂ := psiErrC 8 (α * Real.exp (-t))
      set z9 : ℂ := psiErrC 9 (α * Real.exp (-t))
      have h1 := hL_le (49 * z7 - 105 * z8 + 56 * z9)
      have h2 : ‖(49 : ℂ) * z7 - 105 * z8 + 56 * z9‖ ≤ 49 * ‖z7‖ + 105 * ‖z8‖ + 56 * ‖z9‖ := by
        calc _ ≤ ‖(49 : ℂ) * z7 - 105 * z8‖ + ‖(56 : ℂ) * z9‖ := norm_add_le _ _
          _ ≤ ‖(49 : ℂ) * z7‖ + ‖(105 : ℂ) * z8‖ + ‖(56 : ℂ) * z9‖ := by
              linarith [norm_sub_le ((49 : ℂ) * z7) (105 * z8)]
          _ = 49 * ‖z7‖ + 105 * ‖z8‖ + 56 * ‖z9‖ := by simp only [norm_mul, Complex.norm_ofNat]
      dsimp only [F'']; linarith [h1, h2, hb7, hb8, hb9]


end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
