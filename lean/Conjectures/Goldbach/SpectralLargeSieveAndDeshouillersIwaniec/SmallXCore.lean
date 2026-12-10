import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.ScalarStep5
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SpectralGap
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.GammaFactor
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.MellinStep0

/-!
# Step 5 for X < 1: the abstract analytic core (assembly Sections 2-3)

After the contour shift to `Re w = 2 δ` (assembly (2.1)) the quantity to bound is
`(1/π) ∫_ℝ g(t) (A s_t)⁻¹ (4 π s_t ⟪v t, R(λ_t) u t⟫ - D t - E t) dt` with
`s_t = 1/2 + δ + i t`, `λ_t = lamT δ t`, `g(t) = Phi(w_t) (4π/X)^(w_t)`, `w_t = 2 δ + 2 i t`.
Here the vectors `u`, `v`, the diagonal `D` and the remainder `E` are abstract; only
the bounds of assembly 3.2, 3.3, 3.6 enter.

* `main_core`: split `|t| <= 1` (frozen vectors + difference) and `|t| > 1` (far).
  Frozen: functional calculus, constant `π/δ` (`norm_integral_inner_res_le`,
  `frozen_weight_hK`); difference: `∫ |t|/dist <= 1/δ`; far: `<= 1/δ`.
  Result: `H ((π+1) U V + U' V + U V') / δ`, a single `1/δ`.
* `DE_core`: diagonal and remainder, no `1/δ` at all.
* `smallX_core`: everything combined, constant absolute.
* `deltaX`, `inv_deltaX_le`, `norm_cpow_line_le`, `Phi_line_decay`, `smallX_core_eps`:
  the choice `δ = min(ε/2, 1/(1+|log X|))`, so `1/δ <= (2/ε)(1+|log X|)` and
  `|(4π/X)^(w_t)| <= (4π)^2 e^2`; the final abstract statement.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

/-! ## 1. Pointwise facts -/

lemma sLine_re (δ t : ℝ) : ((1 / 2 : ℂ) + δ + t * Complex.I).re = 1 / 2 + δ := by
  simp

lemma sLine_im (δ t : ℝ) : ((1 / 2 : ℂ) + δ + t * Complex.I).im = t := by
  simp

lemma continuous_sLine (δ : ℝ) : Continuous fun t : ℝ => (1 / 2 : ℂ) + δ + t * Complex.I := by
  fun_prop

lemma sq_le_slitDist_lamT {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    δ ^ 2 ≤ slitDist (1 / 4) (lamT δ t) := by
  rw [slitDist_lamT hδ]
  split_ifs with h
  · nlinarith
  · nlinarith [sq_nonneg t]

lemma continuous_res_lamT {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun t : ℝ => res Tc (lamT δ t) :=
  (differentiableOn_res Tc_isSelfAdjoint Tc_re_inner_nonneg Tc_re_inner_le
    (by norm_num : (0:ℝ) < 4 / 5)).continuousOn.comp_continuous (continuous_lamT δ)
    (lamT_mem_slit_four_fifths hδ)

lemma norm_inner_res_lamT_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) (x y : L2F) :
    ‖⟪y, res Tc (lamT δ t) x⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ / slitDist (1 / 4) (lamT δ t) := by
  have hd := slitDist_pos (lamT_mem_slit hδ t)
  calc ‖⟪y, res Tc (lamT δ t) x⟫_ℂ‖ ≤ ‖y‖ * ‖res Tc (lamT δ t) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖res Tc (lamT δ t)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((res Tc (lamT δ t)).le_opNorm x) (norm_nonneg _)
    _ ≤ ‖y‖ * (1 / slitDist (1 / 4) (lamT δ t) * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_res_Tc_le (lamT_mem_slit hδ t)) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖y‖ * ‖x‖ / slitDist (1 / 4) (lamT δ t) := by ring

lemma rpow_neg_five_halves_le_one (t : ℝ) : (1 + |t|) ^ (-(5/2) : ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

lemma rpow_neg_le_inv_one_add_sq {r : ℝ} (hr : 2 ≤ r) (t : ℝ) :
    (1 + |t|) ^ (-r) ≤ (1 + t ^ 2)⁻¹ := by
  have h1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  rw [Real.rpow_neg (by positivity)]
  have h2 : (1 + |t|) ^ (2 : ℝ) ≤ (1 + |t|) ^ r := Real.rpow_le_rpow_of_exponent_le h1 hr
  rw [Real.rpow_two] at h2
  have h3 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  exact inv_anti₀ (by positivity) (le_trans h3 h2)

/-! ## 2. The main term (assembly 3.5) -/

/-- Assembly 3.5 with an abstract weight `h` of size `H (1+|t|)^(-5/2)`:
far part `<= H U V / δ`, frozen part `<= H (π/δ) U V`, difference part `<= H (U' V + U V') / δ`. -/
theorem main_core {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {h : ℝ → ℂ} (hh : Continuous h) {H : ℝ} (hH : ∀ t, ‖h t‖ ≤ H * (1 + |t|) ^ (-(5/2) : ℝ))
    {u v : ℝ → L2F} (hu : Continuous u) (hv : Continuous v)
    {U V U' V' : ℝ} (hU : ∀ t, ‖u t‖ ≤ U) (hV : ∀ t, ‖v t‖ ≤ V)
    (hU' : ∀ t, |t| ≤ 1 → ‖u t - u 0‖ ≤ U' * |t|)
    (hV' : ∀ t, |t| ≤ 1 → ‖v t - v 0‖ ≤ V' * |t|) :
    Integrable (fun t => h t * ⟪v t, res Tc (lamT δ t) (u t)⟫_ℂ) ∧
    ‖∫ t, h t * ⟪v t, res Tc (lamT δ t) (u t)⟫_ℂ‖ ≤
      H * ((Real.pi + 1) * U * V + (U' * V + U * V')) / δ := by
  have hH0 : 0 ≤ H := by
    have := le_trans (norm_nonneg _) (hH 0)
    simpa using this
  have hU0 : 0 ≤ U := le_trans (norm_nonneg _) (hU 0)
  have hV0 : 0 ≤ V := le_trans (norm_nonneg _) (hV 0)
  have hU'0 : 0 ≤ U' := by
    have := le_trans (norm_nonneg _) (hU' 1 (by simp))
    simpa using this
  have hV'0 : 0 ≤ V' := by
    have := le_trans (norm_nonneg _) (hV' 1 (by simp))
    simpa using this
  have hRc := continuous_res_lamT hδ
  set F : ℝ → ℂ := fun t => h t * ⟪v t, res Tc (lamT δ t) (u t)⟫_ℂ with hFdef
  have hFc : Continuous F := hh.mul (hv.inner (hRc.clm_apply hu))
  -- pointwise far bound
  have hFfar : ∀ t, ‖F t‖ ≤
      H * U * V * ((1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t)) := by
    intro t
    have hd := slitDist_pos (lamT_mem_slit hδ t)
    have h1 := norm_inner_res_lamT_le hδ t (u t) (v t)
    have h2 : ‖v t‖ * ‖u t‖ / slitDist (1 / 4) (lamT δ t) ≤ V * U / slitDist (1 / 4) (lamT δ t) :=
      div_le_div_of_nonneg_right (mul_le_mul (hV t) (hU t) (norm_nonneg _) hV0) hd.le
    rw [hFdef, norm_mul]
    calc ‖h t‖ * ‖⟪v t, res Tc (lamT δ t) (u t)⟫_ℂ‖
        ≤ (H * (1 + |t|) ^ (-(5/2) : ℝ)) * (V * U / slitDist (1 / 4) (lamT δ t)) :=
          mul_le_mul (hH t) (h1.trans h2) (norm_nonneg _) (mul_nonneg hH0 (by positivity))
      _ = H * U * V * ((1 + |t|) ^ (-(5/2) : ℝ) / slitDist (1 / 4) (lamT δ t)) := by ring
  obtain ⟨hfarI, hfarB⟩ := integral_far_le hδ hδ1
  have hFfarI : IntegrableOn F {t : ℝ | 1 < |t|} :=
    (hfarI.const_mul (H * U * V)).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall hFfar)
  have hFfarI' : IntegrableOn F (Set.Icc (-1 : ℝ) 1)ᶜ := by
    rw [← far_set_eq]
    exact hFfarI
  have hFI : Integrable F := by
    have := (hFc.integrableOn_Icc (a := (-1 : ℝ)) (b := 1)).union hFfarI'
    rwa [Set.union_compl_self, integrableOn_univ] at this
  refine ⟨hFI, ?_⟩
  -- split into |t| <= 1 and |t| > 1
  have hsplit : ∫ t, F t = (∫ t in (-1:ℝ)..1, F t) + ∫ t in {t : ℝ | 1 < |t|}, F t := by
    rw [← integral_add_compl (measurableSet_Icc (a := (-1:ℝ)) (b := 1)) hFI, far_set_eq,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  -- frozen + difference on |t| <= 1
  have c1 : Continuous fun t => h t * ⟪v 0, res Tc (lamT δ t) (u 0)⟫_ℂ :=
    hh.mul (continuous_const.inner (hRc.clm_apply continuous_const))
  have c2 : Continuous fun t => h t * (⟪v t, res Tc (lamT δ t) (u t - u 0)⟫_ℂ +
      ⟪v t - v 0, res Tc (lamT δ t) (u 0)⟫_ℂ) :=
    hh.mul ((hv.inner (hRc.clm_apply (hu.sub continuous_const))).add
      ((hv.sub continuous_const).inner (hRc.clm_apply continuous_const)))
  have hnear_eq : ∫ t in (-1:ℝ)..1, F t =
      (∫ t in (-1:ℝ)..1, h t * ⟪v 0, res Tc (lamT δ t) (u 0)⟫_ℂ) +
      ∫ t in (-1:ℝ)..1, h t * (⟪v t, res Tc (lamT δ t) (u t - u 0)⟫_ℂ +
        ⟪v t - v 0, res Tc (lamT δ t) (u 0)⟫_ℂ) := by
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    congr 1
    funext t
    rw [hFdef, map_sub, inner_sub_right, inner_sub_left]
    ring
  have hHnear : ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖h t‖ ≤ H := fun t _ =>
    (hH t).trans (mul_le_of_le_one_right hH0 (rpow_neg_five_halves_le_one t))
  -- frozen part: functional calculus
  have hfroz := norm_integral_inner_res_le Tc_isSelfAdjoint Tc_re_inner_nonneg Tc_re_inner_le
    (by norm_num : (0:ℝ) < 4 / 5) (continuous_lamT δ) (lamT_mem_slit_four_fifths hδ)
    (by norm_num : (-1:ℝ) ≤ 1) hh (frozen_weight_hK hδ hh hHnear) (u 0) (v 0)
  have hHpi : 0 ≤ H * (Real.pi / δ) := mul_nonneg hH0 (by positivity)
  have hfroz' : ‖∫ t in (-1:ℝ)..1, h t * ⟪v 0, res Tc (lamT δ t) (u 0)⟫_ℂ‖ ≤
      H * (Real.pi / δ) * U * V :=
    hfroz.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hU 0) hHpi) (hV 0) (norm_nonneg _)
      (mul_nonneg hHpi hU0))
  -- difference part
  have hK0 : 0 ≤ H * (U' * V + U * V') :=
    mul_nonneg hH0 (add_nonneg (mul_nonneg hU'0 hV0) (mul_nonneg hU0 hV'0))
  have hdiff : ‖∫ t in (-1:ℝ)..1, h t * (⟪v t, res Tc (lamT δ t) (u t - u 0)⟫_ℂ +
        ⟪v t - v 0, res Tc (lamT δ t) (u 0)⟫_ℂ)‖ ≤ H * (U' * V + U * V') * (1 / δ) := by
    have hgc : Continuous fun t : ℝ =>
        H * (U' * V + U * V') * (|t| / slitDist (1 / 4) (lamT δ t)) :=
      continuous_const.mul (continuous_abs.div (continuous_slitDist_lamT δ)
        (fun t => (slitDist_pos (lamT_mem_slit hδ t)).ne'))
    refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun t ht => ?_) (hgc.intervalIntegrable _ _)).trans ?_
    · have ht1 : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2⟩
      have hd := slitDist_pos (lamT_mem_slit hδ t)
      have e1 := norm_inner_res_lamT_le hδ t (u t - u 0) (v t)
      have e2 := norm_inner_res_lamT_le hδ t (u 0) (v t - v 0)
      rw [norm_mul]
      calc ‖h t‖ * ‖⟪v t, res Tc (lamT δ t) (u t - u 0)⟫_ℂ +
            ⟪v t - v 0, res Tc (lamT δ t) (u 0)⟫_ℂ‖
          ≤ H * (‖v t‖ * ‖u t - u 0‖ / slitDist (1 / 4) (lamT δ t) +
              ‖v t - v 0‖ * ‖u 0‖ / slitDist (1 / 4) (lamT δ t)) :=
            mul_le_mul (hHnear t ⟨ht.1.le, ht.2⟩) ((norm_add_le _ _).trans (add_le_add e1 e2))
              (norm_nonneg _) hH0
        _ ≤ H * (V * (U' * |t|) / slitDist (1 / 4) (lamT δ t) +
              V' * |t| * U / slitDist (1 / 4) (lamT δ t)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (div_le_div_of_nonneg_right
                (mul_le_mul (hV t) (hU' t ht1) (norm_nonneg _) hV0) hd.le)
              (div_le_div_of_nonneg_right
                (mul_le_mul (hV' t ht1) (hU 0) (norm_nonneg _)
                  (mul_nonneg hV'0 (abs_nonneg t))) hd.le)) hH0
        _ = H * (U' * V + U * V') * (|t| / slitDist (1 / 4) (lamT δ t)) := by ring
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_div_slitDist_le_inv hδ) hK0
  -- far part
  have hfar : ‖∫ t in {t : ℝ | 1 < |t|}, F t‖ ≤ H * U * V * (1 / δ) := by
    refine (MeasureTheory.norm_integral_le_of_norm_le (hfarI.const_mul (H * U * V))
      (Filter.Eventually.of_forall hFfar)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hfarB (mul_nonneg (mul_nonneg hH0 hU0) hV0)
  rw [hsplit, hnear_eq]
  calc ‖(∫ t in (-1:ℝ)..1, h t * ⟪v 0, res Tc (lamT δ t) (u 0)⟫_ℂ) +
        (∫ t in (-1:ℝ)..1, h t * (⟪v t, res Tc (lamT δ t) (u t - u 0)⟫_ℂ +
          ⟪v t - v 0, res Tc (lamT δ t) (u 0)⟫_ℂ)) + ∫ t in {t : ℝ | 1 < |t|}, F t‖
      ≤ ‖∫ t in (-1:ℝ)..1, h t * ⟪v 0, res Tc (lamT δ t) (u 0)⟫_ℂ‖ +
        ‖∫ t in (-1:ℝ)..1, h t * (⟪v t, res Tc (lamT δ t) (u t - u 0)⟫_ℂ +
          ⟪v t - v 0, res Tc (lamT δ t) (u 0)⟫_ℂ)‖ + ‖∫ t in {t : ℝ | 1 < |t|}, F t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ H * (Real.pi / δ) * U * V + H * (U' * V + U * V') * (1 / δ) + H * U * V * (1 / δ) :=
        by exact add_le_add (add_le_add hfroz' hdiff) hfar
    _ = H * ((Real.pi + 1) * U * V + (U' * V + U * V')) / δ := by ring

/-! ## 3. The weight `g (A s)⁻¹ (4 π s)` -/

lemma continuous_Ainv_line {δ : ℝ} (hδ : 0 ≤ δ) :
    Continuous fun t : ℝ => (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ :=
  DISoft.A_inv_differentiableOn.continuousOn.comp_continuous (continuous_sLine δ)
    (fun t => by
      show 0 < ((1 / 2 : ℂ) + δ + t * Complex.I).re
      rw [sLine_re]
      linarith)

lemma rpow_weight_eq {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x / x ^ 4 = x ^ (-(5/2) : ℝ) := by
  rw [show (-(5/2) : ℝ) = (1 / 2 + 1) - ((4 : ℕ) : ℝ) by norm_num, Real.rpow_sub hx,
    Real.rpow_add hx, Real.rpow_one, Real.rpow_natCast]

lemma rpow_weight_eq' {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) / x ^ 4 = x ^ (-(7/2) : ℝ) := by
  rw [show (-(7/2) : ℝ) = 1 / 2 - ((4 : ℕ) : ℝ) by norm_num, Real.rpow_sub hx,
    Real.rpow_natCast]

/-- The full weight of the main term has size `6 π G CA (1+|t|)^(-5/2)` (assembly 3.1). -/
theorem norm_weight_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {g : ℝ → ℂ} {G CA : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ G / (1 + |t|) ^ 4) (hCA : 0 ≤ CA)
    (hA : ∀ t : ℝ, ‖(DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹‖ ≤ CA * (1 + |t|) ^ (1 / 2 : ℝ))
    (t : ℝ) :
    ‖g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
        (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I))‖
      ≤ 6 * Real.pi * G * CA * (1 + |t|) ^ (-(5/2) : ℝ) := by
  have hG0 : 0 ≤ G := by
    have := le_trans (norm_nonneg _) (hg 0)
    simpa using this
  have hx : 0 < 1 + |t| := by positivity
  have hs : ‖(1 / 2 : ℂ) + δ + t * Complex.I‖ ≤ 3 / 2 * (1 + |t|) := by
    have := Complex.norm_le_abs_re_add_abs_im ((1 / 2 : ℂ) + δ + t * Complex.I)
    rw [sLine_re, sLine_im, abs_of_nonneg (by linarith)] at this
    nlinarith [abs_nonneg t]
  have h4 : ‖(4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I) : ℂ)‖ ≤ 6 * Real.pi * (1 + |t|) := by
    rw [norm_mul, norm_mul]
    have hn4 : ‖(4 : ℂ)‖ = 4 := by simp
    have hnp : ‖(Real.pi : ℂ)‖ = Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hn4, hnp]
    nlinarith [Real.pi_pos]
  rw [norm_mul, norm_mul]
  calc ‖g t‖ * ‖(DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹‖ *
        ‖(4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I) : ℂ)‖
      ≤ G / (1 + |t|) ^ 4 * (CA * (1 + |t|) ^ (1 / 2 : ℝ)) * (6 * Real.pi * (1 + |t|)) := by
        apply mul_le_mul (mul_le_mul (hg t) (hA t) (norm_nonneg _) (by positivity)) h4
          (norm_nonneg _) (by positivity)
    _ = 6 * Real.pi * G * CA * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) / (1 + |t|) ^ 4) := by
        ring
    _ = 6 * Real.pi * G * CA * (1 + |t|) ^ (-(5/2) : ℝ) := by rw [rpow_weight_eq hx]

/-! ## 4. Diagonal and remainder (assembly 3.6) -/

/-- Diagonal and remainder: `‖∫ g (A s)⁻¹ E‖ <= π G CA E0` when `‖E t‖ <= E0` (no `1/δ`). -/
theorem DE_core {δ : ℝ} (hδ0 : 0 ≤ δ) {g : ℝ → ℂ} (hgc : Continuous g) {G CA : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ G / (1 + |t|) ^ 4) (hCA : 0 ≤ CA)
    (hA : ∀ t : ℝ, ‖(DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹‖ ≤ CA * (1 + |t|) ^ (1 / 2 : ℝ))
    {E : ℝ → ℂ} (hEc : Continuous E) {E0 : ℝ} (hE : ∀ t, ‖E t‖ ≤ E0) :
    Integrable (fun t => g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ * E t) ∧
    ‖∫ t, g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ * E t‖ ≤ Real.pi * G * CA * E0 := by
  have hG0 : 0 ≤ G := by
    have := le_trans (norm_nonneg _) (hg 0)
    simpa using this
  have hE0 : 0 ≤ E0 := le_trans (norm_nonneg _) (hE 0)
  have hc : Continuous fun t => g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ * E t :=
    (hgc.mul (continuous_Ainv_line hδ0)).mul hEc
  have hpt : ∀ t : ℝ, ‖g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ * E t‖ ≤
      G * CA * E0 * (1 + t ^ 2)⁻¹ := by
    intro t
    have hx : 0 < 1 + |t| := by positivity
    rw [norm_mul, norm_mul]
    calc ‖g t‖ * ‖(DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹‖ * ‖E t‖
        ≤ G / (1 + |t|) ^ 4 * (CA * (1 + |t|) ^ (1 / 2 : ℝ)) * E0 :=
          mul_le_mul (mul_le_mul (hg t) (hA t) (norm_nonneg _) (by positivity)) (hE t)
            (norm_nonneg _) (by positivity)
      _ = G * CA * E0 * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 4) := by ring
      _ = G * CA * E0 * (1 + |t|) ^ (-(7/2) : ℝ) := by rw [rpow_weight_eq' hx]
      _ ≤ G * CA * E0 * (1 + t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (rpow_neg_le_inv_one_add_sq (by norm_num) t)
            (mul_nonneg (mul_nonneg hG0 hCA) hE0)
  have hI : Integrable fun t : ℝ => G * CA * E0 * (1 + t ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  refine ⟨hI.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hpt), ?_⟩
  refine (MeasureTheory.norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  ring

/-- Helper for the concrete diagonal `Γ(2s+1) (4π)^(-2s-1) c` on the line `s = 1/2 + δ + i t`. -/
lemma norm_diag_line_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (c : ℂ) (t : ℝ) :
    ‖Complex.Gamma (2 * ((1 / 2 : ℂ) + δ + t * Complex.I) + 1) *
        (4 * Real.pi) ^ (-2 * ((1 / 2 : ℂ) + δ + t * Complex.I) - 1) * c‖ ≤ 24 * ‖c‖ := by
  rw [norm_mul, neg_mul]
  have h := diag_factor_bound ((1 / 2 : ℂ) + δ + t * Complex.I) (by rw [sLine_re]; linarith)
    (by rw [sLine_re]; linarith)
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

lemma continuous_diag_line {δ : ℝ} (hδ0 : 0 ≤ δ) (c : ℂ) :
    Continuous fun t : ℝ => Complex.Gamma (2 * ((1 / 2 : ℂ) + δ + t * Complex.I) + 1) *
        (4 * Real.pi) ^ (-2 * ((1 / 2 : ℂ) + δ + t * Complex.I) - 1) * c := by
  have hG : Continuous fun t : ℝ => Complex.Gamma (2 * ((1 / 2 : ℂ) + δ + t * Complex.I) + 1) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hre : 0 < (2 * ((1 / 2 : ℂ) + δ + t * Complex.I) + 1).re := by
      simp
      linarith
    exact (differentiableAt_Gamma_of_re_pos hre).continuousAt.comp
      (f := fun t : ℝ => 2 * ((1 / 2 : ℂ) + δ + t * Complex.I) + 1) (by fun_prop)
  have hP : Continuous fun t : ℝ => (4 * (Real.pi : ℂ)) ^ (-2 * ((1 / 2 : ℂ) + δ + t * Complex.I) - 1) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (by norm_num) this))
  exact (hG.mul hP).mul continuous_const

/-! ## 5. Assembly with an abstract weight `g` -/

/-- Assembly 3.5 + 3.6 with abstract `g`, `u`, `v`, `D`, `E` and the compiled `A`.
With `S = U V + U' V + U V'` the bound is `C G (S/δ + D0 + R0)`, `C` absolute. -/
theorem smallX_core : ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (g : ℝ → ℂ) (u v : ℝ → L2F) (D E : ℝ → ℂ)
    (G U V U' V' D0 R0 : ℝ), 0 < δ → δ ≤ 1 → Continuous g → (∀ t, ‖g t‖ ≤ G / (1 + |t|) ^ 4) →
    Continuous u → Continuous v → (∀ t, ‖u t‖ ≤ U) → (∀ t, ‖v t‖ ≤ V) →
    (∀ t, |t| ≤ 1 → ‖u t - u 0‖ ≤ U' * |t|) → (∀ t, |t| ≤ 1 → ‖v t - v 0‖ ≤ V' * |t|) →
    Continuous D → (∀ t, ‖D t‖ ≤ D0) → Continuous E → (∀ t, ‖E t‖ ≤ R0) →
    ‖∫ t : ℝ, g t * ((DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
        (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I) *
          ⟪v t, res Tc (lam ((1 / 2 : ℂ) + δ + t * Complex.I)) (u t)⟫_ℂ - D t - E t))‖
      ≤ C * G * ((U * V + U' * V + U * V') / δ + D0 + R0) := by
  obtain ⟨CA, hCA0, hCA⟩ := A_inv_bound_sqrt
  refine ⟨6 * Real.pi * (Real.pi + 1) * (CA + 1), by positivity, ?_⟩
  intro δ g u v D E G U V U' V' D0 R0 hδ hδ1 hgc hg hu hv hU hV hU' hV' hDc hD hEc hE
  have hG0 : 0 ≤ G := by
    have := le_trans (norm_nonneg _) (hg 0)
    simpa using this
  have hU0 : 0 ≤ U := le_trans (norm_nonneg _) (hU 0)
  have hV0 : 0 ≤ V := le_trans (norm_nonneg _) (hV 0)
  have hU'0 : 0 ≤ U' := by
    have := le_trans (norm_nonneg _) (hU' 1 (by simp))
    simpa using this
  have hV'0 : 0 ≤ V' := by
    have := le_trans (norm_nonneg _) (hV' 1 (by simp))
    simpa using this
  have hD0 : 0 ≤ D0 := le_trans (norm_nonneg _) (hD 0)
  have hR0 : 0 ≤ R0 := le_trans (norm_nonneg _) (hE 0)
  have hA : ∀ t : ℝ, ‖(DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹‖ ≤
      CA * (1 + |t|) ^ (1 / 2 : ℝ) := by
    intro t
    have := hCA ((1 / 2 : ℂ) + δ + t * Complex.I) (by rw [sLine_re]; linarith)
      (by rw [sLine_re]; linarith)
    rwa [sLine_im] at this
  -- the main term
  have hwc : Continuous fun t : ℝ => g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
      (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I)) :=
    (hgc.mul (continuous_Ainv_line hδ.le)).mul (continuous_const.mul (continuous_sLine δ))
  obtain ⟨hMI, hMB⟩ := main_core hδ hδ1 hwc (norm_weight_le hδ.le hδ1 hg hCA0 hA) hu hv hU hV hU' hV'
  -- diagonal + remainder
  obtain ⟨hQI, hQB⟩ := DE_core hδ.le hgc hg hCA0 hA (hDc.add hEc)
    (E0 := D0 + R0) (fun t => (norm_add_le _ _).trans (add_le_add (hD t) (hE t)))
  simp only [Pi.add_apply] at hQI hQB
  have hl : ∀ t : ℝ, lam ((1 / 2 : ℂ) + δ + t * Complex.I) = lamT δ t := fun t =>
    (lamT_eq δ t).symm
  have hfun : (fun t : ℝ => g t * ((DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
        (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I) *
          ⟪v t, res Tc (lam ((1 / 2 : ℂ) + δ + t * Complex.I)) (u t)⟫_ℂ - D t - E t))) =
      fun t => g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
          (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I)) *
          ⟪v t, res Tc (lamT δ t) (u t)⟫_ℂ -
        g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ * (D t + E t) := by
    funext t
    rw [hl t]
    ring
  rw [hfun, integral_sub hMI hQI]
  set S := U * V + U' * V + U * V' with hS
  have hS0 : 0 ≤ S := by positivity
  have hX1 : (Real.pi + 1) * U * V + (U' * V + U * V') ≤ (Real.pi + 1) * S := by
    rw [hS]
    nlinarith [Real.pi_pos, mul_nonneg hU'0 hV0, mul_nonneg hU0 hV'0]
  have hk : 6 * Real.pi * G * CA * ((Real.pi + 1) * U * V + (U' * V + U * V')) ≤
      6 * Real.pi * (Real.pi + 1) * (CA + 1) * G * S := by
    have h6 : 0 ≤ 6 * Real.pi * G := by positivity
    have e1 : CA * ((Real.pi + 1) * U * V + (U' * V + U * V')) ≤ (CA + 1) * ((Real.pi + 1) * S) :=
      (mul_le_mul_of_nonneg_left hX1 hCA0).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left e1 h6]
  have hk2 : Real.pi * G * CA * (D0 + R0) ≤ 6 * Real.pi * (Real.pi + 1) * (CA + 1) * G * (D0 + R0) := by
    have hDR : 0 ≤ G * (D0 + R0) := mul_nonneg hG0 (add_nonneg hD0 hR0)
    have : Real.pi * CA ≤ 6 * Real.pi * (Real.pi + 1) * (CA + 1) := by
      have h1 : CA ≤ 6 * (Real.pi + 1) * (CA + 1) := by
        nlinarith [mul_nonneg hCA0 Real.pi_pos.le, Real.pi_pos]
      nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]
    nlinarith [mul_le_mul_of_nonneg_right this hDR]
  calc _ ≤ ‖∫ t : ℝ, g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
          (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I)) *
          ⟪v t, res Tc (lamT δ t) (u t)⟫_ℂ‖ +
        ‖∫ t : ℝ, g t * (DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ * (D t + E t)‖ :=
        norm_sub_le _ _
    _ ≤ 6 * Real.pi * G * CA * ((Real.pi + 1) * U * V + (U' * V + U * V')) / δ +
          Real.pi * G * CA * (D0 + R0) := add_le_add hMB hQB
    _ ≤ 6 * Real.pi * (Real.pi + 1) * (CA + 1) * G * S / δ +
          6 * Real.pi * (Real.pi + 1) * (CA + 1) * G * (D0 + R0) :=
        by exact add_le_add (div_le_div_of_nonneg_right hk hδ.le) hk2
    _ = 6 * Real.pi * (Real.pi + 1) * (CA + 1) * G * (S / δ + D0 + R0) := by ring

/-! ## 6. The choice of δ and the concrete weight `g` -/

/-- The choice of assembly Section 3: `δ = min(ε/2, 1/(1+|log X|))`. -/
noncomputable def deltaX (ε X : ℝ) : ℝ := min (ε / 2) (1 / (1 + |Real.log X|))

lemma deltaX_pos {ε : ℝ} (hε : 0 < ε) (X : ℝ) : 0 < deltaX ε X :=
  lt_min (by positivity) (by positivity)

lemma deltaX_le_one {ε : ℝ} (hε2 : ε ≤ 2) (X : ℝ) : deltaX ε X ≤ 1 :=
  (min_le_left _ _).trans (by linarith)

lemma deltaX_mul_abs_log_le (ε X : ℝ) : deltaX ε X * |Real.log X| ≤ 1 := by
  have hL : 0 < 1 + |Real.log X| := by positivity
  have h1 : deltaX ε X ≤ 1 / (1 + |Real.log X|) := min_le_right _ _
  have h2 : deltaX ε X * (1 + |Real.log X|) ≤ 1 := by
    calc deltaX ε X * (1 + |Real.log X|) ≤ 1 / (1 + |Real.log X|) * (1 + |Real.log X|) :=
          mul_le_mul_of_nonneg_right h1 hL.le
      _ = 1 := by field_simp
  by_cases hd : 0 ≤ deltaX ε X
  · nlinarith
  · push Not at hd
    nlinarith [abs_nonneg (Real.log X)]

/-- `1/δ <= (2/ε) (1 + |log X|)`: the single log. -/
lemma inv_deltaX_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) (X : ℝ) :
    1 / deltaX ε X ≤ 2 / ε * (1 + |Real.log X|) := by
  have hL : 1 ≤ 1 + |Real.log X| := by linarith [abs_nonneg (Real.log X)]
  have h2e : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  rcases min_choice (ε / 2) (1 / (1 + |Real.log X|)) with h | h
  · rw [deltaX, h, one_div_div]
    calc 2 / ε = 2 / ε * 1 := (mul_one _).symm
      _ ≤ 2 / ε * (1 + |Real.log X|) := mul_le_mul_of_nonneg_left hL (by positivity)
  · rw [deltaX, h, one_div_one_div]
    calc 1 + |Real.log X| = 1 * (1 + |Real.log X|) := (one_mul _).symm
      _ ≤ 2 / ε * (1 + |Real.log X|) := mul_le_mul_of_nonneg_right h2e (by positivity)

/-- `|(4π/X)^(w_t)| = (4π/X)^(2δ) <= (4π)^2 e^2` when `δ <= 1` and `δ |log X| <= 1`. -/
lemma norm_cpow_line_le {X δ : ℝ} (hX : 0 < X) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδL : δ * |Real.log X| ≤ 1) (t : ℝ) :
    ‖((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I)‖ ≤
      (4 * Real.pi) ^ 2 * Real.exp 2 := by
  have h4 : 0 < 4 * Real.pi := by positivity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have hre : ((2 * δ : ℂ) + 2 * t * Complex.I).re = 2 * δ := by simp
  rw [hre, Real.rpow_def_of_pos (by positivity), Real.log_div h4.ne' hX.ne']
  have hl4 : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hb : (Real.log (4 * Real.pi) - Real.log X) * (2 * δ) ≤
      Real.log (4 * Real.pi) + Real.log (4 * Real.pi) + 2 := by
    have hp : 0 ≤ |Real.log X| + Real.log X := by linarith [neg_abs_le (Real.log X)]
    nlinarith [mul_nonneg hδ0 hp, mul_nonneg (sub_nonneg.2 hδ1) hl4]
  calc Real.exp ((Real.log (4 * Real.pi) - Real.log X) * (2 * δ))
      ≤ Real.exp (Real.log (4 * Real.pi) + Real.log (4 * Real.pi) + 2) := Real.exp_le_exp.2 hb
    _ = (4 * Real.pi) ^ 2 * Real.exp 2 := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log h4]
        ring

/-- `Phi_decay` on the line `w = 2 δ + 2 i t`, `0 <= δ <= 1`: `‖Phi‖ <= C (1+|t|)^(-4)`. -/
theorem Phi_line_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : ℝ) (φ : ℝ → ℝ), 0 < X → ContDiff ℝ 4 φ →
    Function.support φ ⊆ Set.Icc (X / 2) (2 * X) →
    (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) →
    ∀ δ t : ℝ, 0 ≤ δ → δ ≤ 1 → ‖Phi X φ (2 * δ + 2 * t * Complex.I)‖ ≤ C / (1 + |t|) ^ 4 := by
  obtain ⟨C, hC⟩ := Phi_decay 2
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro X φ hX hφ hsupp hder δ t hδ0 hδ1
  have hre : ((2 : ℂ) * δ + 2 * t * Complex.I).re = 2 * δ := by simp
  have him : ((2 : ℂ) * δ + 2 * t * Complex.I).im = 2 * t := by simp
  have hw := hC X φ hX hφ hsupp hder ((2 : ℂ) * δ + 2 * t * Complex.I)
    (by rw [hre, abs_of_nonneg (by linarith)]; linarith)
  have hn : |t| ≤ ‖(2 : ℂ) * δ + 2 * t * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((2 : ℂ) * δ + 2 * t * Complex.I)
    rw [him, abs_mul, abs_two] at this
    linarith [abs_nonneg t]
  have hp : 0 < (1 + |t|) ^ 4 := by positivity
  calc ‖Phi X φ ((2 : ℂ) * δ + 2 * t * Complex.I)‖
      ≤ C / (1 + ‖(2 : ℂ) * δ + 2 * t * Complex.I‖) ^ 4 := hw
    _ ≤ max C 0 / (1 + ‖(2 : ℂ) * δ + 2 * t * Complex.I‖) ^ 4 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 / (1 + |t|) ^ 4 :=
        div_le_div_of_nonneg_left (le_max_right _ _) hp
          (pow_le_pow_left₀ (by positivity) (by linarith) 4)

/-- The final abstract statement for `X < 1` (assembly 3.7), with the concrete weight
`g t = Phi(w_t) (4π/X)^(w_t)`, `δ = deltaX ε X`, and abstract `u`, `v`, `D`, `E`:
`‖K‖ <= C ((1/ε) (1 + |log X|) (U V + U' V + U V') + D0 + R0)`, `C` absolute. -/
theorem smallX_core_eps : ∃ C : ℝ, 0 < C ∧ ∀ (ε X : ℝ) (φ : ℝ → ℝ) (u v : ℝ → L2F)
    (D E : ℝ → ℂ) (U V U' V' D0 R0 : ℝ), 0 < ε → ε ≤ 2 → 0 < X → ContDiff ℝ 4 φ →
    Function.support φ ⊆ Set.Icc (X / 2) (2 * X) →
    (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) →
    Continuous u → Continuous v → (∀ t, ‖u t‖ ≤ U) → (∀ t, ‖v t‖ ≤ V) →
    (∀ t, |t| ≤ 1 → ‖u t - u 0‖ ≤ U' * |t|) → (∀ t, |t| ≤ 1 → ‖v t - v 0‖ ≤ V' * |t|) →
    Continuous D → (∀ t, ‖D t‖ ≤ D0) → Continuous E → (∀ t, ‖E t‖ ≤ R0) →
    ‖(1 / Real.pi : ℂ) * ∫ t : ℝ, Phi X φ (2 * deltaX ε X + 2 * t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * deltaX ε X : ℂ) + 2 * t * Complex.I) *
        ((DISoft.A ((1 / 2 : ℂ) + deltaX ε X + t * Complex.I))⁻¹ *
          (4 * Real.pi * ((1 / 2 : ℂ) + deltaX ε X + t * Complex.I) *
            ⟪v t, res Tc (lam ((1 / 2 : ℂ) + deltaX ε X + t * Complex.I)) (u t)⟫_ℂ -
            D t - E t))‖
      ≤ C * (1 / ε * (1 + |Real.log X|) * (U * V + U' * V + U * V') + D0 + R0) := by
  obtain ⟨C1, hC1, hcore⟩ := smallX_core
  obtain ⟨CP, hCP0, hPhi⟩ := Phi_line_decay
  set K0 : ℝ := (4 * Real.pi) ^ 2 * Real.exp 2 with hK0
  have hK00 : 0 ≤ K0 := by positivity
  refine ⟨2 * C1 * (CP * K0 + 1), by positivity, ?_⟩
  intro ε X φ u v D E U V U' V' D0 R0 hε hε2 hX hφ hsupp hder hu hv hU hV hU' hV' hDc hD hEc hE
  set δ := deltaX ε X with hδdef
  have hδ : 0 < δ := deltaX_pos hε X
  have hδ1 : δ ≤ 1 := deltaX_le_one hε2 X
  have hδL : δ * |Real.log X| ≤ 1 := deltaX_mul_abs_log_le ε X
  have hU0 : 0 ≤ U := le_trans (norm_nonneg _) (hU 0)
  have hV0 : 0 ≤ V := le_trans (norm_nonneg _) (hV 0)
  have hU'0 : 0 ≤ U' := by
    have := le_trans (norm_nonneg _) (hU' 1 (by simp))
    simpa using this
  have hV'0 : 0 ≤ V' := by
    have := le_trans (norm_nonneg _) (hV' 1 (by simp))
    simpa using this
  have hD0 : 0 ≤ D0 := le_trans (norm_nonneg _) (hD 0)
  have hR0 : 0 ≤ R0 := le_trans (norm_nonneg _) (hE 0)
  set g : ℝ → ℂ := fun t => Phi X φ (2 * δ + 2 * t * Complex.I) *
    ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I) with hgdef
  have hgc : Continuous g := by
    have hb : ((4 * Real.pi / X : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 4 * Real.pi / X := by positivity
      exact_mod_cast this.ne'
    exact ((Phi_differentiable X φ hX hφ hsupp).continuous.comp (by fun_prop)).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl hb))
  have hg : ∀ t, ‖g t‖ ≤ CP * K0 / (1 + |t|) ^ 4 := by
    intro t
    rw [hgdef, norm_mul]
    have h1 := hPhi X φ hX hφ hsupp hder δ t hδ.le hδ1
    have h2 := norm_cpow_line_le hX hδ.le hδ1 hδL t
    calc _ ≤ CP / (1 + |t|) ^ 4 * K0 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = CP * K0 / (1 + |t|) ^ 4 := by ring
  have hmain := hcore δ g u v D E (CP * K0) U V U' V' D0 R0 hδ hδ1 hgc hg hu hv hU hV hU' hV'
    hDc hD hEc hE
  have hpi : ‖(1 / Real.pi : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  set S := U * V + U' * V + U * V' with hS
  have hS0 : 0 ≤ S := by positivity
  have hinv := inv_deltaX_le hε hε2 X
  rw [← hδdef] at hinv
  have hSd : S / δ ≤ 2 * (1 / ε * (1 + |Real.log X|) * S) := by
    calc S / δ = S * (1 / δ) := by ring
      _ ≤ S * (2 / ε * (1 + |Real.log X|)) := mul_le_mul_of_nonneg_left hinv hS0
      _ = 2 * (1 / ε * (1 + |Real.log X|) * S) := by ring
  have ha : 0 ≤ 1 / ε * (1 + |Real.log X|) * S := by positivity
  have hG0 : 0 ≤ CP * K0 := mul_nonneg hCP0 hK00
  rw [norm_mul]
  calc ‖(1 / Real.pi : ℂ)‖ * ‖∫ t : ℝ, g t *
        ((DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
          (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I) *
            ⟪v t, res Tc (lam ((1 / 2 : ℂ) + δ + t * Complex.I)) (u t)⟫_ℂ - D t - E t))‖
      ≤ 1 * (C1 * (CP * K0) * (S / δ + D0 + R0)) :=
        mul_le_mul hpi hmain (norm_nonneg _) zero_le_one
    _ ≤ 1 * (C1 * (CP * K0) * (2 * (1 / ε * (1 + |Real.log X|) * S) + D0 + R0)) := by
        gcongr
    _ ≤ 2 * C1 * (CP * K0 + 1) * (1 / ε * (1 + |Real.log X|) * S + D0 + R0) := by
        have hb : 0 ≤ D0 + R0 := add_nonneg hD0 hR0
        nlinarith [mul_nonneg hC1.le ha, mul_nonneg hC1.le hb,
          mul_nonneg (mul_nonneg hC1.le hG0) hb, mul_nonneg (mul_nonneg hC1.le hG0) ha]

end DISoft.SR
