import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorMainTermCore

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators Topology

noncomputable section

/-! ### Section 3: Exact `z = t / (2 π m)` basis oscillatory integrals and `O(1/h^2)` decay -/

private def g0u (u : ℝ) : ℝ := hbGaussCDF (2 * u)
private def g1u (u : ℝ) : ℝ := (1 / Real.sqrt Real.pi) * Real.exp (-u ^ 2)
private def g2u (u : ℝ) : ℝ := -(2 / Real.sqrt Real.pi) * u * Real.exp (-u ^ 2)

private lemma hasDerivAt_g0u (u : ℝ) : HasDerivAt g0u (g1u u) u := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have h2 := (hasDerivAt_hbGaussCDF (2 * u)).comp u h1
  refine h2.congr_deriv ?_
  unfold g1u
  have hsq : -(2 * u) ^ 2 / 4 = -u ^ 2 := by ring
  rw [hsq]; ring

private lemma hasDerivAt_g1u (u : ℝ) : HasDerivAt g1u (g2u u) u := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * u ^ 1)) u := (hasDerivAt_pow 2 u).neg
  have h2 := h1.exp.const_mul (1 / Real.sqrt Real.pi)
  refine h2.congr_deriv ?_
  unfold g2u; ring

private def f0u (r : ℕ) (u : ℝ) : ℝ := u ^ r * g0u u
private def f1u (r : ℕ) (u : ℝ) : ℝ := (r : ℝ) * u ^ (r - 1) * g0u u + u ^ r * g1u u
private def f2u (r : ℕ) (u : ℝ) : ℝ :=
  (r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * g0u u + 2 * (r : ℝ) * u ^ (r - 1) * g1u u + u ^ r * g2u u

private lemma hasDerivAt_f0u (r : ℕ) (u : ℝ) : HasDerivAt (f0u r) (f1u r u) u := by
  have h := (hasDerivAt_pow r u).mul (hasDerivAt_g0u u)
  exact h.congr_deriv (by unfold f1u; ring)

private lemma hasDerivAt_f1u (r : ℕ) (u : ℝ) : HasDerivAt (f1u r) (f2u r u) u := by
  have h1 : HasDerivAt (fun x : ℝ => (r : ℝ) * x ^ (r - 1) * g0u x)
      ((r : ℝ) * (((r - 1 : ℕ) : ℝ) * u ^ (r - 1 - 1)) * g0u u + (r : ℝ) * u ^ (r - 1) * g1u u) u :=
    ((hasDerivAt_pow (r - 1) u).const_mul (r : ℝ)).mul (hasDerivAt_g0u u)
  have h2 : HasDerivAt (fun x : ℝ => x ^ r * g1u x)
      ((r : ℝ) * u ^ (r - 1) * g1u u + u ^ r * g2u u) u :=
    (hasDerivAt_pow r u).mul (hasDerivAt_g1u u)
  refine (h1.add h2).congr_deriv ?_
  unfold f2u
  have hsub : r - 1 - 1 = r - 2 := by omega
  rw [hsub]; ring

/-- Basis profile `φ_r(z) = (log z)^r * hbGaussCDF (2 log z) / z` for `z > 0` (`0` for `z ≤ 0`). -/
def phiBasis (r : ℕ) (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else f0u r (Real.log z) / z

/-- First derivative of `phiBasis r` on `(0, ∞)`. -/
def phiBasis1 (r : ℕ) (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else (f1u r (Real.log z) - f0u r (Real.log z)) / z ^ 2

/-- Second derivative of `phiBasis r` on `(0, ∞)`. -/
def phiBasis2 (r : ℕ) (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else (f2u r (Real.log z) - 3 * f1u r (Real.log z) + 2 * f0u r (Real.log z)) / z ^ 3

lemma phiBasis_eq_of_pos {r : ℕ} {z : ℝ} (hz : 0 < z) :
    phiBasis r z = (Real.log z) ^ r * hbGaussCDF (2 * Real.log z) / z := by
  simp [phiBasis, f0u, g0u, not_le.mpr hz]

lemma hasDerivAt_phiBasis {r : ℕ} {z : ℝ} (hz : 0 < z) :
    HasDerivAt (phiBasis r) (phiBasis1 r z) z := by
  have hev : phiBasis r =ᶠ[𝓝 z] fun x => f0u r (Real.log x) / x := by
    filter_upwards [lt_mem_nhds hz] with x hx
    simp [phiBasis, not_le.mpr hx]
  have hcomp : HasDerivAt (fun x => f0u r (Real.log x)) (f1u r (Real.log z) * z⁻¹) z :=
    (hasDerivAt_f0u r (Real.log z)).comp z (Real.hasDerivAt_log hz.ne')
  have hdiv := hcomp.div (hasDerivAt_id z) hz.ne'
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [phiBasis1, not_le.mpr hz, ↓reduceIte, id_eq]
  field_simp [hz.ne']

lemma hasDerivAt_phiBasis1 {r : ℕ} {z : ℝ} (hz : 0 < z) :
    HasDerivAt (phiBasis1 r) (phiBasis2 r z) z := by
  have hev : phiBasis1 r =ᶠ[𝓝 z] fun x => (f1u r (Real.log x) - f0u r (Real.log x)) / x ^ 2 := by
    filter_upwards [lt_mem_nhds hz] with x hx
    simp [phiBasis1, not_le.mpr hx]
  have h1 : HasDerivAt (fun x => f1u r (Real.log x)) (f2u r (Real.log z) * z⁻¹) z :=
    (hasDerivAt_f1u r (Real.log z)).comp z (Real.hasDerivAt_log hz.ne')
  have h0 : HasDerivAt (fun x => f0u r (Real.log x)) (f1u r (Real.log z) * z⁻¹) z :=
    (hasDerivAt_f0u r (Real.log z)).comp z (Real.hasDerivAt_log hz.ne')
  have hdiv := (h1.sub h0).div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz.ne')
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [phiBasis2, not_le.mpr hz, ↓reduceIte, Pi.sub_apply]
  field_simp [hz.ne']
  ring

private lemma abs_pow_mul_exp_neg_quarter_le (k : ℕ) (hk : k ≤ 2) (u : ℝ) :
    |u| ^ k * Real.exp (-u ^ 2 / 4) ≤ 4 := by
  have hexp_pos : 0 < Real.exp (u ^ 2 / 4) := Real.exp_pos _
  have hadd : u ^ 2 / 4 + 1 ≤ Real.exp (u ^ 2 / 4) := Real.add_one_le_exp (u ^ 2 / 4)
  have hinv : Real.exp (-u ^ 2 / 4) = (Real.exp (u ^ 2 / 4))⁻¹ := by
    rw [show -u ^ 2 / 4 = -(u ^ 2 / 4) by ring, Real.exp_neg]
  rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  interval_cases k
  · simp only [pow_zero]; linarith [sq_nonneg u]
  · simp only [pow_one]
    have h1 : |u| ≤ u ^ 2 / 4 + 1 := by nlinarith [sq_nonneg (|u| - 2), hsq]
    linarith
  · rw [hsq]; linarith

private lemma g_bounds_nonneg (u : ℝ) :
    |g0u u| ≤ 1 ∧ |g1u u| ≤ 1 ∧ |g2u u| ≤ 2 := by
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
  have hinv : 1 / Real.sqrt Real.pi ≤ 1 := by rw [div_le_one (by positivity)]; exact hpi
  have hexp1 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  refine ⟨?_, ?_, ?_⟩
  · unfold g0u; rw [abs_of_nonneg (hbGaussCDF_bounds _).1]; exact (hbGaussCDF_bounds _).2
  · unfold g1u
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hinv hexp1 (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one 1)
  · unfold g2u
    have habs : |-(2 / Real.sqrt Real.pi) * u * Real.exp (-u ^ 2)| =
        (2 / Real.sqrt Real.pi) * (|u| * Real.exp (-u ^ 2)) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.sqrt Real.pi),
        abs_of_nonneg (Real.exp_pos _).le]; ring
    rw [habs]
    have hu : |u| * Real.exp (-u ^ 2) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      have h1 : u ^ 2 + 1 ≤ Real.exp (u ^ 2) := Real.add_one_le_exp (u ^ 2)
      have h2 : |u| ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
      linarith
    have h2 : 2 / Real.sqrt Real.pi ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact (mul_le_mul h2 hu (by positivity) (by norm_num)).trans_eq (mul_one 2)

private lemma g_bounds_nonpos {u : ℝ} (hu : u ≤ 0) :
    |g0u u| ≤ 2 * Real.exp (-u ^ 2 / 2) ∧
    |g1u u| ≤ Real.exp (-u ^ 2 / 2) ∧
    |g2u u| ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have hpi : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
  have hinv : 1 / Real.sqrt Real.pi ≤ 1 := by rw [div_le_one (by positivity)]; exact hpi
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hexp_le : Real.exp (-u ^ 2) ≤ Real.exp (-u ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  refine ⟨?_, ?_, ?_⟩
  · unfold g0u
    rw [abs_of_nonneg (hbGaussCDF_bounds _).1]
    have h := hbGaussCDF_le_exp_of_nonpos (L := 2 * u) (by linarith)
    rw [show -(2 * u) ^ 2 / 8 = -u ^ 2 / 2 by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right hsq2 (Real.exp_pos _).le)
  · unfold g1u
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hinv hexp_le (Real.exp_pos _).le (by norm_num)).trans_eq (one_mul _)
  · unfold g2u
    have hexp2 : Real.exp (-u ^ 2) = Real.exp (-u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have habs : |-(2 / Real.sqrt Real.pi) * u * Real.exp (-u ^ 2)| =
        (2 / Real.sqrt Real.pi) * (|u| * Real.exp (-u ^ 2 / 2)) * Real.exp (-u ^ 2 / 2) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.sqrt Real.pi),
        abs_of_nonneg (Real.exp_pos _).le, hexp2]
      ring
    rw [habs]
    have hu1 : |u| * Real.exp (-u ^ 2 / 2) ≤ 1 := by
      rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      have h1 : u ^ 2 / 2 + 1 ≤ Real.exp (u ^ 2 / 2) := Real.add_one_le_exp (u ^ 2 / 2)
      have h2 : |u| ≤ u ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
      linarith
    have h2 : 2 / Real.sqrt Real.pi ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (2 / Real.sqrt Real.pi) * (|u| * Real.exp (-u ^ 2 / 2)) * Real.exp (-u ^ 2 / 2)
        ≤ (2 * 1) * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 hu1 (by positivity) (by norm_num)) (Real.exp_pos _).le
      _ = 2 * Real.exp (-u ^ 2 / 2) := by ring

lemma phiBasis_bounds_ge_one {r : ℕ} (hr : r ≤ 2) {z : ℝ} (hz : 1 ≤ z) :
    |phiBasis r z| ≤ (1 + Real.log z) ^ r / z ∧
    |phiBasis1 r z| ≤ 4 * (1 + Real.log z) ^ r / z ^ 2 ∧
    |phiBasis2 r z| ≤ 24 * (1 + Real.log z) ^ r / z ^ 3 := by
  have hz0 : 0 < z := by linarith
  set u : ℝ := Real.log z
  have hu : 0 ≤ u := Real.log_nonneg hz
  have h1u : 1 ≤ 1 + u := by linarith
  have hg := g_bounds_nonneg u
  have hf0 : |f0u r u| ≤ (1 + u) ^ r := by
    unfold f0u
    rw [abs_mul, abs_pow, abs_of_nonneg hu]
    calc u ^ r * |g0u u| ≤ (1 + u) ^ r * 1 :=
          mul_le_mul (pow_le_pow_left₀ hu (by linarith) r) hg.1 (abs_nonneg _) (by positivity)
      _ = (1 + u) ^ r := mul_one _
  have hf1 : |f1u r u| ≤ 3 * (1 + u) ^ r := by
    unfold f1u
    have h1 : |(r : ℝ) * u ^ (r - 1) * g0u u| ≤ 2 * (1 + u) ^ r := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_pow, abs_of_nonneg hu]
      have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
      have hpow : u ^ (r - 1) ≤ (1 + u) ^ r :=
        (pow_le_pow_left₀ hu (by linarith) (r - 1)).trans (pow_le_pow_right₀ h1u (Nat.sub_le r 1))
      calc (r : ℝ) * u ^ (r - 1) * |g0u u| ≤ 2 * (1 + u) ^ r * 1 :=
            mul_le_mul (mul_le_mul hr2 hpow (by positivity) (by norm_num)) hg.1 (abs_nonneg _) (by positivity)
        _ = 2 * (1 + u) ^ r := mul_one _
    have h2 : |u ^ r * g1u u| ≤ (1 + u) ^ r := by
      rw [abs_mul, abs_pow, abs_of_nonneg hu]
      calc u ^ r * |g1u u| ≤ (1 + u) ^ r * 1 :=
            mul_le_mul (pow_le_pow_left₀ hu (by linarith) r) hg.2.1 (abs_nonneg _) (by positivity)
        _ = (1 + u) ^ r := mul_one _
    linarith [abs_add_le ((r : ℝ) * u ^ (r - 1) * g0u u) (u ^ r * g1u u)]
  have hf2 : |f2u r u| ≤ 10 * (1 + u) ^ r := by
    unfold f2u
    have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    have hr1 : ((r - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (Nat.sub_le r 1).trans hr
    have h1 : |(r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * g0u u| ≤ 4 * (1 + u) ^ r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg hu]
      have hpow : u ^ (r - 2) ≤ (1 + u) ^ r :=
        (pow_le_pow_left₀ hu (by linarith) (r - 2)).trans (pow_le_pow_right₀ h1u (Nat.sub_le r 2))
      have hprod : (r : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) (r - 1)]
      calc (r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * |g0u u| ≤ 4 * (1 + u) ^ r * 1 :=
            mul_le_mul (mul_le_mul hprod hpow (by positivity) (by norm_num)) hg.1 (abs_nonneg _) (by positivity)
        _ = 4 * (1 + u) ^ r := mul_one _
    have h2 : |2 * (r : ℝ) * u ^ (r - 1) * g1u u| ≤ 4 * (1 + u) ^ r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Nat.cast_nonneg r), abs_pow, abs_of_nonneg hu]
      have hpow : u ^ (r - 1) ≤ (1 + u) ^ r :=
        (pow_le_pow_left₀ hu (by linarith) (r - 1)).trans (pow_le_pow_right₀ h1u (Nat.sub_le r 1))
      calc 2 * (r : ℝ) * u ^ (r - 1) * |g1u u| ≤ 4 * (1 + u) ^ r * 1 :=
            mul_le_mul (mul_le_mul (by linarith) hpow (by positivity) (by norm_num)) hg.2.1 (abs_nonneg _) (by positivity)
        _ = 4 * (1 + u) ^ r := mul_one _
    have h3 : |u ^ r * g2u u| ≤ 2 * (1 + u) ^ r := by
      rw [abs_mul, abs_pow, abs_of_nonneg hu]
      calc u ^ r * |g2u u| ≤ (1 + u) ^ r * 2 :=
            mul_le_mul (pow_le_pow_left₀ hu (by linarith) r) hg.2.2 (abs_nonneg _) (by positivity)
        _ = 2 * (1 + u) ^ r := by ring
    have htri1 := abs_add_le ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * g0u u + 2 * (r : ℝ) * u ^ (r - 1) * g1u u) (u ^ r * g2u u)
    have htri2 := abs_add_le ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * g0u u) (2 * (r : ℝ) * u ^ (r - 1) * g1u u)
    linarith only [htri1, htri2, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · simp only [phiBasis, not_le.mpr hz0, ↓reduceIte, abs_div, abs_of_pos hz0]
    exact div_le_div_of_nonneg_right hf0 hz0.le
  · simp only [phiBasis1, not_le.mpr hz0, ↓reduceIte, abs_div, abs_of_pos (pow_pos hz0 2)]
    have hnum : |f1u r u - f0u r u| ≤ 4 * (1 + u) ^ r := by linarith only [abs_sub (f1u r u) (f0u r u), hf1, hf0]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  · simp only [phiBasis2, not_le.mpr hz0, ↓reduceIte, abs_div, abs_of_pos (pow_pos hz0 3)]
    have htri1 := abs_add_le (f2u r u - 3 * f1u r u) (2 * f0u r u)
    have htri2 := abs_sub (f2u r u) (3 * f1u r u)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at htri2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
    have hnum : |f2u r u - 3 * f1u r u + 2 * f0u r u| ≤ 24 * (1 + u) ^ r := by
      have hnn : 0 ≤ (1 + u) ^ r := by positivity
      linarith only [htri1, htri2, hf2, hf1, hf0, hnn]
    exact div_le_div_of_nonneg_right hnum (by positivity)

lemma phiBasis_bounds_le_one {r : ℕ} (hr : r ≤ 2) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    |phiBasis r z| ≤ 32 * Real.exp 16 * z ∧
    |phiBasis1 r z| ≤ 128 * Real.exp 16 * z ∧
    |phiBasis2 r z| ≤ 800 * Real.exp 16 * z := by
  set u : ℝ := Real.log z
  have hu : u ≤ 0 := Real.log_nonpos hz0.le hz1
  have hg := g_bounds_nonpos hu
  have hz_exp : z = Real.exp u := (Real.exp_log hz0).symm
  have hexp_tail : Real.exp (-u ^ 2 / 4) * z⁻¹ ^ 4 ≤ Real.exp 16 := by
    rw [hz_exp, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast; nlinarith [sq_nonneg (u + 8)]
  have hexp_split : Real.exp (-u ^ 2 / 2) = Real.exp (-u ^ 2 / 4) * Real.exp (-u ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow_g : ∀ k : ℕ, k ≤ 2 → |u| ^ k * Real.exp (-u ^ 2 / 2) ≤ 4 * Real.exp 16 * z ^ 4 := by
    intro k hk
    have h1 := abs_pow_mul_exp_neg_quarter_le k hk u
    have hz4_pos : 0 < z ^ 4 := pow_pos hz0 4
    have h2 : Real.exp (-u ^ 2 / 4) ≤ Real.exp 16 * z ^ 4 := by
      have := mul_le_mul_of_nonneg_right hexp_tail hz4_pos.le
      rw [inv_pow, mul_assoc, inv_mul_cancel₀ hz4_pos.ne', mul_one] at this
      exact this
    rw [hexp_split, ← mul_assoc]
    calc (|u| ^ k * Real.exp (-u ^ 2 / 4)) * Real.exp (-u ^ 2 / 4)
        ≤ 4 * (Real.exp 16 * z ^ 4) := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = 4 * Real.exp 16 * z ^ 4 := by ring
  have hB_nn : 0 ≤ Real.exp 16 * z ^ 4 := by positivity
  have hf0 : |f0u r u| ≤ 8 * Real.exp 16 * z ^ 4 := by
    unfold f0u
    rw [abs_mul, abs_pow]
    calc |u| ^ r * |g0u u| ≤ |u| ^ r * (2 * Real.exp (-u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hg.1 (by positivity)
      _ = 2 * (|u| ^ r * Real.exp (-u ^ 2 / 2)) := by ring
      _ ≤ 2 * (4 * Real.exp 16 * z ^ 4) := mul_le_mul_of_nonneg_left (hpow_g r hr) (by norm_num)
      _ = 8 * Real.exp 16 * z ^ 4 := by ring
  have hf1 : |f1u r u| ≤ 20 * Real.exp 16 * z ^ 4 := by
    unfold f1u
    have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    have h1 : |(r : ℝ) * u ^ (r - 1) * g0u u| ≤ 16 * Real.exp 16 * z ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_pow]
      calc (r : ℝ) * |u| ^ (r - 1) * |g0u u|
          ≤ 2 * |u| ^ (r - 1) * (2 * Real.exp (-u ^ 2 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr2 (by positivity)) hg.1 (abs_nonneg _) (by positivity)
        _ = 4 * (|u| ^ (r - 1) * Real.exp (-u ^ 2 / 2)) := by ring
        _ ≤ 4 * (4 * Real.exp 16 * z ^ 4) :=
            mul_le_mul_of_nonneg_left (hpow_g (r - 1) ((Nat.sub_le r 1).trans hr)) (by norm_num)
        _ = 16 * Real.exp 16 * z ^ 4 := by ring
    have h2 : |u ^ r * g1u u| ≤ 4 * Real.exp 16 * z ^ 4 := by
      rw [abs_mul, abs_pow]
      calc |u| ^ r * |g1u u| ≤ |u| ^ r * Real.exp (-u ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hg.2.1 (by positivity)
        _ ≤ 4 * Real.exp 16 * z ^ 4 := hpow_g r hr
    linarith [abs_add_le ((r : ℝ) * u ^ (r - 1) * g0u u) (u ^ r * g1u u)]
  have hf2 : |f2u r u| ≤ 56 * Real.exp 16 * z ^ 4 := by
    unfold f2u
    have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    have hprod : (r : ℝ) * ((r - 1 : ℕ) : ℝ) ≤ 4 := by
      have hr1 : ((r - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (Nat.sub_le r 1).trans hr
      nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) (r - 1)]
    have h1 : |(r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * g0u u| ≤ 32 * Real.exp 16 * z ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      calc (r : ℝ) * ((r - 1 : ℕ) : ℝ) * |u| ^ (r - 2) * |g0u u|
          ≤ 4 * |u| ^ (r - 2) * (2 * Real.exp (-u ^ 2 / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hprod (by positivity)) hg.1 (abs_nonneg _) (by positivity)
        _ = 8 * (|u| ^ (r - 2) * Real.exp (-u ^ 2 / 2)) := by ring
        _ ≤ 8 * (4 * Real.exp 16 * z ^ 4) :=
            mul_le_mul_of_nonneg_left (hpow_g (r - 2) ((Nat.sub_le r 2).trans hr)) (by norm_num)
        _ = 32 * Real.exp 16 * z ^ 4 := by ring
    have h2 : |2 * (r : ℝ) * u ^ (r - 1) * g1u u| ≤ 16 * Real.exp 16 * z ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Nat.cast_nonneg r), abs_pow]
      calc 2 * (r : ℝ) * |u| ^ (r - 1) * |g1u u|
          ≤ 4 * |u| ^ (r - 1) * Real.exp (-u ^ 2 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hg.2.1 (abs_nonneg _) (by positivity)
        _ = 4 * (|u| ^ (r - 1) * Real.exp (-u ^ 2 / 2)) := by ring
        _ ≤ 4 * (4 * Real.exp 16 * z ^ 4) :=
            mul_le_mul_of_nonneg_left (hpow_g (r - 1) ((Nat.sub_le r 1).trans hr)) (by norm_num)
        _ = 16 * Real.exp 16 * z ^ 4 := by ring
    have h3 : |u ^ r * g2u u| ≤ 8 * Real.exp 16 * z ^ 4 := by
      rw [abs_mul, abs_pow]
      calc |u| ^ r * |g2u u| ≤ |u| ^ r * (2 * Real.exp (-u ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hg.2.2 (by positivity)
        _ = 2 * (|u| ^ r * Real.exp (-u ^ 2 / 2)) := by ring
        _ ≤ 2 * (4 * Real.exp 16 * z ^ 4) := mul_le_mul_of_nonneg_left (hpow_g r hr) (by norm_num)
        _ = 8 * Real.exp 16 * z ^ 4 := by ring
    have htri1 := abs_add_le ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * g0u u + 2 * (r : ℝ) * u ^ (r - 1) * g1u u) (u ^ r * g2u u)
    have htri2 := abs_add_le ((r : ℝ) * ((r - 1 : ℕ) : ℝ) * u ^ (r - 2) * g0u u) (2 * (r : ℝ) * u ^ (r - 1) * g1u u)
    linarith only [htri1, htri2, h1, h2, h3]
  have hz2_le : z ^ 2 ≤ z := by nlinarith
  have hz3_le : z ^ 3 ≤ z := by nlinarith [hz2_le]
  refine ⟨?_, ?_, ?_⟩
  · simp only [phiBasis, not_le.mpr hz0, ↓reduceIte, abs_div, abs_of_pos hz0]
    calc |f0u r u| / z ≤ (8 * Real.exp 16 * z ^ 4) / z := div_le_div_of_nonneg_right hf0 hz0.le
      _ = 8 * Real.exp 16 * z ^ 3 := by field_simp [hz0.ne']
      _ ≤ 32 * Real.exp 16 * z := by nlinarith [Real.exp_pos 16, hz3_le, hz0]
  · simp only [phiBasis1, not_le.mpr hz0, ↓reduceIte, abs_div, abs_of_pos (pow_pos hz0 2)]
    have hnum : |f1u r u - f0u r u| ≤ 28 * Real.exp 16 * z ^ 4 := by
      linarith only [abs_sub (f1u r u) (f0u r u), hf1, hf0]
    calc |f1u r u - f0u r u| / z ^ 2 ≤ (28 * Real.exp 16 * z ^ 4) / z ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 28 * Real.exp 16 * z ^ 2 := by field_simp [hz0.ne']
      _ ≤ 128 * Real.exp 16 * z := by nlinarith [Real.exp_pos 16, hz2_le, hz0]
  · simp only [phiBasis2, not_le.mpr hz0, ↓reduceIte, abs_div, abs_of_pos (pow_pos hz0 3)]
    have htri1 := abs_add_le (f2u r u - 3 * f1u r u) (2 * f0u r u)
    have htri2 := abs_sub (f2u r u) (3 * f1u r u)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at htri2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
    have hnum : |f2u r u - 3 * f1u r u + 2 * f0u r u| ≤ 132 * Real.exp 16 * z ^ 4 := by
      linarith only [htri1, htri2, hf2, hf1, hf0]
    calc |f2u r u - 3 * f1u r u + 2 * f0u r u| / z ^ 3 ≤ (132 * Real.exp 16 * z ^ 4) / z ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 132 * Real.exp 16 * z := by field_simp [hz0.ne']
      _ ≤ 800 * Real.exp 16 * z := by nlinarith [Real.exp_pos 16, hz0]

/-! #### Elementary tail integrals of `(1 + log x)^r / x^2` and `(1 + log x)^r / x^3` on `Ioi a` -/

lemma integrableOn_log_div_sq {r : ℕ} (hr : r ≤ 2) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => (1 + Real.log x) ^ r / x ^ 2) (Set.Ioi a) volume ∧
    (∫ x in Set.Ioi a, (1 + Real.log x) ^ r / x ^ 2) ≤ 5 * (1 + Real.log a) ^ r / a := by
  have ha0 : 0 < a := by linarith
  have hLa : 1 ≤ 1 + Real.log a := by linarith [Real.log_nonneg ha]
  have hlog_tend : ∀ k : ℕ, Tendsto (fun x : ℝ => (1 + Real.log x) ^ k / x) atTop (𝓝 0) := by
    intro k
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
    have hsum : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [add_div] using h2.add h1
    have hpow : Tendsto (fun x : ℝ => ((1 + Real.log x) / x ^ (1 / ((k : ℝ) + 1))) ^ k) atTop (𝓝 (0 ^ k)) :=
      hsum.pow k
    have hrest : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := h2
    have hmul : Tendsto (fun x : ℝ => ((1 + Real.log x) / x ^ (1 / ((k : ℝ) + 1))) ^ k * (1 / x ^ (1 / ((k : ℝ) + 1))))
        atTop (𝓝 (0 ^ k * 0)) := hpow.mul hrest
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le, mul_one_div, div_div,
      ← Real.rpow_add hx]
    have hexp : 1 / ((k : ℝ) + 1) * (k : ℝ) + 1 / ((k : ℝ) + 1) = 1 := by
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    rw [hexp, Real.rpow_one]
  interval_cases r
  · let F : ℝ → ℝ := fun x => -1 / x
    have hd : ∀ x ∈ Set.Ici a, HasDerivAt F ((1 + Real.log x) ^ 0 / x ^ 2) x := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx
      have h := (hasDerivAt_inv hx0.ne').neg
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [F, neg_div, one_div]) |>.congr_deriv ?_
      simp
    have htend : Tendsto F atTop (𝓝 0) := by
      simpa [F, neg_div] using (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop tendsto_id
    have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => by positivity) htend
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => by positivity) htend
    refine ⟨hint, ?_⟩
    rw [hval]; simp only [F, zero_sub, neg_div, neg_neg, pow_zero, mul_one]
    exact div_le_div_of_nonneg_right (by norm_num) ha0.le
  · let F : ℝ → ℝ := fun x => -(1 + Real.log x + 1) / x
    have hd : ∀ x ∈ Set.Ici a, HasDerivAt F ((1 + Real.log x) ^ 1 / x ^ 2) x := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx
      have hnum : HasDerivAt (fun y => -(1 + Real.log y + 1)) (-x⁻¹) x :=
        (((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_log hx0.ne')).add (hasDerivAt_const x (1 : ℝ))).neg.congr_deriv (by ring)
      refine (hnum.div (hasDerivAt_id x) hx0.ne').congr_deriv ?_
      simp only [id_eq]; field_simp [hx0.ne']; ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have h1 := (hlog_tend 1).neg
      have h2 := (hlog_tend 0).neg
      have hsum := h1.add h2
      simp only [neg_zero, add_zero] at hsum
      refine hsum.congr' (Eventually.of_forall fun x => ?_)
      simp only [F, pow_one, pow_zero]; ring
    have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hd
      (fun x hx => div_nonneg (pow_nonneg (by linarith [Real.log_nonneg (ha.trans (le_of_lt hx))]) 1) (sq_nonneg x)) htend
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd
      (fun x hx => div_nonneg (pow_nonneg (by linarith [Real.log_nonneg (ha.trans (le_of_lt hx))]) 1) (sq_nonneg x)) htend
    refine ⟨hint, ?_⟩
    rw [hval]; simp only [F, zero_sub, neg_div, neg_neg, pow_one]
    exact div_le_div_of_nonneg_right (by linarith) ha0.le
  · let F : ℝ → ℝ := fun x => -((1 + Real.log x) ^ 2 + 2 * (1 + Real.log x) + 2) / x
    have hd : ∀ x ∈ Set.Ici a, HasDerivAt F ((1 + Real.log x) ^ 2 / x ^ 2) x := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx
      have hL : HasDerivAt (fun y => 1 + Real.log y) x⁻¹ x := (Real.hasDerivAt_log hx0.ne').const_add 1
      have hnum : HasDerivAt (fun y => -((1 + Real.log y) ^ 2 + 2 * (1 + Real.log y) + 2))
          (-(2 * (1 + Real.log x) * x⁻¹ + 2 * x⁻¹)) x := by
        have hsq : HasDerivAt (fun y => (1 + Real.log y) ^ 2) (2 * (1 + Real.log x) ^ 1 * x⁻¹) x := hL.pow 2
        exact ((hsq.add (hL.const_mul 2)).add (hasDerivAt_const x 2)).neg.congr_deriv (by ring)
      refine (hnum.div (hasDerivAt_id x) hx0.ne').congr_deriv ?_
      simp only [id_eq]; field_simp [hx0.ne']; ring
    have htend : Tendsto F atTop (𝓝 0) := by
      have h2 := (hlog_tend 2).neg
      have h1 := ((hlog_tend 1).const_mul 2).neg
      have h0 := ((hlog_tend 0).const_mul 2).neg
      have hsum := (h2.add h1).add h0
      simp only [mul_zero, neg_zero, add_zero] at hsum
      refine hsum.congr' (Eventually.of_forall fun x => ?_)
      simp only [F, pow_one, pow_zero]; ring
    have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hd (fun x _ => by positivity) htend
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => by positivity) htend
    refine ⟨hint, ?_⟩
    rw [hval]; simp only [F, zero_sub, neg_div, neg_neg]
    exact div_le_div_of_nonneg_right (by nlinarith) ha0.le

lemma integrableOn_log_div_cube {r : ℕ} (hr : r ≤ 2) {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ => (1 + Real.log x) ^ r / x ^ 3) (Set.Ioi a) volume ∧
    (∫ x in Set.Ioi a, (1 + Real.log x) ^ r / x ^ 3) ≤ 5 * (1 + Real.log a) ^ r / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hint2, hval2⟩ := integrableOn_log_div_sq hr ha
  have hdom : IntegrableOn (fun x : ℝ => (1 / a) * ((1 + Real.log x) ^ r / x ^ 2)) (Set.Ioi a) volume :=
    hint2.const_mul (1 / a)
  have hle : ∀ x ∈ Set.Ioi a, ‖(1 + Real.log x) ^ r / x ^ 3‖ ≤ (1 / a) * ((1 + Real.log x) ^ r / x ^ 2) := by
    intro x hx
    have hx1 : 1 ≤ x := ha.trans (le_of_lt hx)
    have hx0 : 0 < x := by linarith
    have hL : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : x⁻¹ ≤ a⁻¹ := inv_anti₀ ha0 (le_of_lt hx)
    calc (1 + Real.log x) ^ r / x ^ 3
        = x⁻¹ * ((1 + Real.log x) ^ r / x ^ 2) := by field_simp [hx0.ne']
      _ ≤ (1 / a) * ((1 + Real.log x) ^ r / x ^ 2) := by
          rw [one_div]; exact mul_le_mul_of_nonneg_right hinv (by positivity)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (1 + Real.log x) ^ r / x ^ 3) (volume.restrict (Set.Ioi a)) := by
    have hc : ContinuousOn (fun x : ℝ => (1 + Real.log x) ^ r / x ^ 3) (Set.Ioi a) := by
      have hl : ContinuousOn Real.log (Set.Ioi a) := Real.continuousOn_log.mono fun x hx => (ha0.trans hx).ne'
      exact ((continuousOn_const.add hl).pow r).div (continuousOn_id.pow 3) fun x hx => pow_ne_zero 3 (ha0.trans hx).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hint3 : IntegrableOn (fun x : ℝ => (1 + Real.log x) ^ r / x ^ 3) (Set.Ioi a) volume :=
    hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono hle)
  refine ⟨hint3, ?_⟩
  calc ∫ x in Set.Ioi a, (1 + Real.log x) ^ r / x ^ 3
      ≤ ∫ x in Set.Ioi a, (1 / a) * ((1 + Real.log x) ^ r / x ^ 2) :=
        MeasureTheory.setIntegral_mono_on hint3 hdom measurableSet_Ioi fun x hx =>
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hle x hx)
    _ = (1 / a) * ∫ x in Set.Ioi a, (1 + Real.log x) ^ r / x ^ 2 := MeasureTheory.integral_const_mul _ _
    _ ≤ (1 / a) * (5 * (1 + Real.log a) ^ r / a) := mul_le_mul_of_nonneg_left hval2 (by positivity)
    _ = 5 * (1 + Real.log a) ^ r / a ^ 2 := by ring

lemma integrableOn_phiBasis1 {r : ℕ} (hr : r ≤ 2) :
    IntegrableOn (phiBasis1 r) (Set.Ioi (0 : ℝ)) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext z; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hz; by_cases h1 : z ≤ 1; exact Or.inl ⟨hz, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hz, _⟩ | h1); exact hz; linarith
  rw [hunion, integrableOn_union]
  have hcont : ContinuousOn (phiBasis1 r) (Set.Ioi (0 : ℝ)) := fun z hz =>
    (hasDerivAt_phiBasis1 hz).continuousAt.continuousWithinAt
  constructor
  · refine (integrableOn_const (C := 128 * Real.exp 16) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun z hz => ?_
    rw [Real.norm_eq_abs]
    exact (phiBasis_bounds_le_one hr hz.1 hz.2).2.1.trans (by nlinarith [Real.exp_pos 16, hz.2])
  · obtain ⟨hint, _⟩ := integrableOn_log_div_sq hr le_rfl
    refine (hint.const_mul 4).mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_
    rw [Real.norm_eq_abs]
    exact (phiBasis_bounds_ge_one hr (le_of_lt hz)).2.1.trans_eq (by ring)

lemma integrableOn_phiBasis2 {r : ℕ} (hr : r ≤ 2) :
    IntegrableOn (phiBasis2 r) (Set.Ioi (0 : ℝ)) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext z; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hz; by_cases h1 : z ≤ 1; exact Or.inl ⟨hz, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hz, _⟩ | h1); exact hz; linarith
  rw [hunion, integrableOn_union]
  have hcont : ContinuousOn (phiBasis2 r) (Set.Ioi (0 : ℝ)) := by
    have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) := Real.continuousOn_log.mono fun z hz => hz.ne'
    have hg0 : Continuous g0u := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_g0u u).continuousAt
    have hg1 : Continuous g1u := continuous_iff_continuousAt.mpr fun u => (hasDerivAt_g1u u).continuousAt
    have hg2 : Continuous g2u := by unfold g2u; fun_prop
    have hf0c : Continuous (f0u r) := (continuous_pow r).mul hg0
    have hf1c : Continuous (f1u r) := ((continuous_const.mul (continuous_pow (r - 1))).mul hg0).add ((continuous_pow r).mul hg1)
    have hf2c : Continuous (f2u r) :=
      (((continuous_const.mul (continuous_pow (r - 2))).mul hg0).add
        ((continuous_const.mul (continuous_pow (r - 1))).mul hg1)).add ((continuous_pow r).mul hg2)
    have hmain : ContinuousOn (fun z => (f2u r (Real.log z) - 3 * f1u r (Real.log z) + 2 * f0u r (Real.log z)) / z ^ 3)
        (Set.Ioi (0 : ℝ)) :=
      (((hf2c.comp_continuousOn hlog).sub (continuousOn_const.mul (hf1c.comp_continuousOn hlog))).add
        (continuousOn_const.mul (hf0c.comp_continuousOn hlog))).div (continuousOn_id.pow 3)
        fun z hz => pow_ne_zero 3 hz.ne'
    exact hmain.congr fun z hz => by simp [phiBasis2, not_le.mpr (Set.mem_Ioi.mp hz)]
  constructor
  · refine (integrableOn_const (C := 800 * Real.exp 16) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun z hz => ?_
    rw [Real.norm_eq_abs]
    exact (phiBasis_bounds_le_one hr hz.1 hz.2).2.2.trans (by nlinarith [Real.exp_pos 16, hz.2])
  · obtain ⟨hint, _⟩ := integrableOn_log_div_cube hr le_rfl
    refine (hint.const_mul 24).mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_
    rw [Real.norm_eq_abs]
    exact (phiBasis_bounds_ge_one hr (le_of_lt hz)).2.2.trans_eq (by ring)

/-- Exact `t`-independent oscillatory basis constant `J_r(h) = -(2πih)⁻¹ ∫_0^∞ φ_r'(z) e^{2πihz} dz`. -/
def basisOscIntegral (r h : ℕ) : ℂ :=
  -(1 / (((2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I)) *
    ∫ z in Set.Ioi (0 : ℝ), (phiBasis1 r z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)

private lemma tendsto_intervalIntegral_Ioi_zero {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    Tendsto (fun n : ℕ => ∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), g z) atTop
      (𝓝 (∫ z in Set.Ioi (0 : ℝ), g z)) := by
  have heq : ∀ n : ℕ, (∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), g z) =
      ∫ z in Set.Ioi (0 : ℝ), (Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)).indicator g z := by
    intro n
    have hle : (1 / ((n : ℝ) + 2)) ≤ (n : ℝ) + 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    rw [intervalIntegral.integral_of_le hle,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    congr 1
    have hsub : Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ⊆ Set.Ioi (0 : ℝ) := fun z hz =>
      lt_trans (by positivity) hz.1
    rw [Set.inter_eq_right.mpr hsub]
  simp_rw [heq]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => hg.aestronglyMeasurable.indicator measurableSet_Ioc) hg.norm
    (fun n => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_
  refine tendsto_const_nhds.congr' ?_
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 2) < z := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / z)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hn' : 1 / z < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2))
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hz).mp hn'
    linarith
  have h2 : ∀ᶠ n : ℕ in atTop, z ≤ (n : ℝ) + 2 := by
    obtain ⟨N, hN⟩ := exists_nat_gt z
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    exact le_of_lt (lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2)))
  filter_upwards [h1.and h2] with n hn
  exact (Set.indicator_of_mem (show z ∈ Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) from ⟨hn.1, hn.2⟩) g).symm

private lemma tendsto_intervalIntegral_Ioo_zero {Z₀ : ℝ} (hZ : 0 < Z₀) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) Z₀) volume) :
    Tendsto (fun n : ℕ => ∫ z in (Z₀ / ((n : ℝ) + 2))..Z₀, g z) atTop
      (𝓝 (∫ z in Set.Ioo (0 : ℝ) Z₀, g z)) := by
  have hgIoc : IntegrableOn g (Set.Ioc (0 : ℝ) Z₀) volume :=
    hg.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have heq : ∀ n : ℕ, (∫ z in (Z₀ / ((n : ℝ) + 2))..Z₀, g z) =
      ∫ z in Set.Ioc (0 : ℝ) Z₀, (Set.Ioc (Z₀ / ((n : ℝ) + 2)) Z₀).indicator g z := by
    intro n
    have hle : Z₀ / ((n : ℝ) + 2) ≤ Z₀ :=
      div_le_self hZ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    congr 1
    have hsub : Set.Ioc (Z₀ / ((n : ℝ) + 2)) Z₀ ⊆ Set.Ioc (0 : ℝ) Z₀ := fun z hz =>
      ⟨lt_trans (by positivity) hz.1, hz.2⟩
    rw [Set.inter_eq_right.mpr hsub]
  simp_rw [heq]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => hgIoc.aestronglyMeasurable.indicator measurableSet_Ioc) hgIoc.norm
    (fun n => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _) ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun z hz => ?_
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (Z₀ / z)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn' : Z₀ / z < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2))
  have hlt : Z₀ / ((n : ℝ) + 2) < z := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hz.1).mp hn'
    linarith
  exact (Set.indicator_of_mem (show z ∈ Set.Ioc (Z₀ / ((n : ℝ) + 2)) Z₀ from ⟨hlt, hz.2⟩) g).symm

/-- Rapid `O(1/h^2)` decay of the exact `t`-independent basis integrals `J_r(h)` via 2-fold IBP. -/
theorem norm_basisOscIntegral_le {r : ℕ} (hr : r ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → ‖basisOscIntegral r h‖ ≤ C / (h : ℝ) ^ 2 := by
  have hint1 := integrableOn_phiBasis1 hr
  have hint2 := integrableOn_phiBasis2 hr
  let I2 : ℝ := ∫ z in Set.Ioi (0 : ℝ), |phiBasis2 r z|
  have hI2_nn : 0 ≤ I2 := MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  refine ⟨(I2 + 1) / (4 * Real.pi ^ 2), by positivity, fun h hh => ?_⟩
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  set ω : ℝ := 2 * Real.pi * (h : ℝ)
  have hω_pos : 0 < ω := by positivity
  have hωI : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω_pos.ne') Complex.I_ne_zero
  let g1 : ℝ → ℂ := fun z => (phiBasis1 r z : ℂ) * Complex.exp (((ω * z : ℝ) : ℂ) * Complex.I)
  let g2 : ℝ → ℂ := fun z => (phiBasis2 r z : ℂ) * Complex.exp (((ω * z : ℝ) : ℂ) * Complex.I)
  have hg1_int : IntegrableOn g1 (Set.Ioi (0 : ℝ)) volume := by
    refine hint1.norm.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun z _ => ?_)
    · exact ((Complex.continuous_ofReal.comp_continuousOn
        (fun z hz => (hasDerivAt_phiBasis1 hz).continuousAt.continuousWithinAt)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · dsimp only [g1]
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hg2_int : IntegrableOn g2 (Set.Ioi (0 : ℝ)) volume := by
    refine hint2.norm.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun z _ => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hint2.aestronglyMeasurable).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
    · dsimp only [g2]
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hibp_n : ∀ n : ℕ,
      (∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), g1 z) =
        (((phiBasis1 r ((n : ℝ) + 2) : ℂ) * Complex.exp (((ω * ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
          (phiBasis1 r (1 / ((n : ℝ) + 2)) : ℂ) * Complex.exp (((ω * (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)) /
          ((ω : ℂ) * Complex.I)) -
        (1 / ((ω : ℂ) * Complex.I)) * (∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), g2 z) := by
    intro n
    have ha0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_le_one_of_le₀ h1 (by positivity)]
    refine ibp_osc_one hle hω_pos.ne' (fun z hz => ?_) ?_
    · rw [Set.uIcc_of_le hle] at hz
      exact (hasDerivAt_phiBasis1 (lt_of_lt_of_le ha0 hz.1)).ofReal_comp
    · have hsub : Set.Ioc (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ⊆ Set.Ioi (0 : ℝ) := fun z hz =>
        lt_trans ha0 hz.1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hint2.mono_set hsub).aestronglyMeasurable |> fun hm =>
        (hint2.mono_set hsub).norm.mono' hm (Eventually.of_forall fun z => by simp [Complex.norm_real]))
  have hbd_hi : Tendsto (fun n : ℕ => (phiBasis1 r ((n : ℝ) + 2) : ℂ) *
      Complex.exp (((ω * ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlog_bd : Tendsto (fun x : ℝ => 4 * (1 + Real.log x) ^ r / x ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
        simpa [add_div] using h2.add h1
      have hpow : Tendsto (fun x : ℝ => 4 * ((1 + Real.log x) / x ^ (1 / 2 : ℝ)) ^ r * (1 / x)) atTop (𝓝 0) := by
        have h3 : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa using ((hsq.pow r).const_mul 4).mul h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have := Real.log_nonneg hx; positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx0 : 0 < x := by linarith
        have hL : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
        rw [div_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0.le]
        have hr_le : (1 / 2 : ℝ) * (r : ℝ) ≤ 1 := by
          have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr
          linarith
        have hxpow : x ^ ((1 / 2 : ℝ) * (r : ℝ)) ≤ x := by
          calc x ^ ((1 / 2 : ℝ) * (r : ℝ)) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hr_le
            _ = x := Real.rpow_one x
        calc 4 * (1 + Real.log x) ^ r / x ^ 2
            = 4 * ((1 + Real.log x) ^ r / x) * (1 / x) := by ring
          _ ≤ 4 * ((1 + Real.log x) ^ r / x ^ ((1 / 2 : ℝ) * (r : ℝ))) * (1 / x) := by
              gcongr
    have hcomp := hlog_bd.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    filter_upwards [hcomp.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (phiBasis_bounds_ge_one hr (by linarith [Nat.cast_nonneg (α := ℝ) n])).2.1.trans_lt hn
  have hbd_lo : Tendsto (fun n : ℕ => (phiBasis1 r (1 / ((n : ℝ) + 2)) : ℂ) *
      Complex.exp (((ω * (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => 128 * Real.exp 16 * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul (128 * Real.exp 16)
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : (1 / ((n : ℝ) + 2)) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact (phiBasis_bounds_le_one hr (by positivity) h1).2.1.trans_lt hn
  have hrhs_tend : Tendsto (fun n : ℕ =>
      (((phiBasis1 r ((n : ℝ) + 2) : ℂ) * Complex.exp (((ω * ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I) -
        (phiBasis1 r (1 / ((n : ℝ) + 2)) : ℂ) * Complex.exp (((ω * (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)) /
        ((ω : ℂ) * Complex.I)) -
      (1 / ((ω : ℂ) * Complex.I)) * (∫ z in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), g2 z)) atTop
      (𝓝 (-(1 / ((ω : ℂ) * Complex.I)) * (∫ z in Set.Ioi (0 : ℝ), g2 z))) := by
    have h1 := ((hbd_hi.sub hbd_lo).div_const ((ω : ℂ) * Complex.I)).sub
      ((tendsto_intervalIntegral_Ioi_zero hg2_int).const_mul (1 / ((ω : ℂ) * Complex.I)))
    simpa only [sub_self, zero_div, zero_sub, neg_mul] using h1
  have hI1_eq : (∫ z in Set.Ioi (0 : ℝ), g1 z) = -(1 / ((ω : ℂ) * Complex.I)) * (∫ z in Set.Ioi (0 : ℝ), g2 z) :=
    tendsto_nhds_unique (tendsto_intervalIntegral_Ioi_zero hg1_int) (hrhs_tend.congr fun n => (hibp_n n).symm)
  unfold basisOscIntegral
  change ‖-(1 / ((ω : ℂ) * Complex.I)) * ∫ z in Set.Ioi (0 : ℝ), g1 z‖ ≤ _
  rw [hI1_eq, norm_mul, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hω_pos, Complex.norm_I, mul_one]
  have hnorm_g2 : ‖∫ z in Set.Ioi (0 : ℝ), g2 z‖ ≤ I2 := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_on hg2_int.norm hint2.norm measurableSet_Ioi fun z _ => ?_
    dsimp only [g2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc (1 / ω) * ((1 / ω) * ‖∫ z in Set.Ioi (0 : ℝ), g2 z‖)
      ≤ (1 / ω) * ((1 / ω) * (I2 + 1)) := by gcongr; linarith
    _ = (I2 + 1) / (4 * Real.pi ^ 2) / (h : ℝ) ^ 2 := by dsimp only [ω]; ring

/-- Truncation error `‖∫_0^{Z₀} φ_r(z) e^{2πihz} dz - J_r(h)‖ ≤ C * (1 + log Z₀)^r / (h * Z₀)` for `Z₀ ≥ 1`. -/
theorem norm_trunc_basisOscIntegral_sub_le {r : ℕ} (hr : r ≤ 2) {h : ℕ} (hh : 1 ≤ h)
    {Z₀ : ℝ} (hZ : 1 ≤ Z₀) :
    ‖(∫ z in Set.Ioo (0 : ℝ) Z₀,
        (phiBasis r z : ℂ) * Complex.exp (((2 * Real.pi * (h : ℝ) * z : ℝ) : ℂ) * Complex.I)) -
      basisOscIntegral r h‖ ≤
      21 * (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hZ0 : 0 < Z₀ := by linarith
  set ω : ℝ := 2 * Real.pi * (h : ℝ)
  have hω_pos : 0 < ω := by positivity
  let g0 : ℝ → ℂ := fun z => (phiBasis r z : ℂ) * Complex.exp (((ω * z : ℝ) : ℂ) * Complex.I)
  let g1 : ℝ → ℂ := fun z => (phiBasis1 r z : ℂ) * Complex.exp (((ω * z : ℝ) : ℂ) * Complex.I)
  have hint1 := integrableOn_phiBasis1 hr
  have hg1_Ioi : IntegrableOn g1 (Set.Ioi (0 : ℝ)) volume := by
    refine hint1.norm.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun z _ => ?_)
    · exact ((Complex.continuous_ofReal.comp_continuousOn
        (fun z hz => (hasDerivAt_phiBasis1 hz).continuousAt.continuousWithinAt)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · dsimp only [g1]; rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hLZ : 0 ≤ 1 + Real.log Z₀ := by linarith [Real.log_nonneg hZ]
  have hg0_Ioo : IntegrableOn g0 (Set.Ioo (0 : ℝ) Z₀) volume := by
    have hcont : ContinuousOn g0 (Set.Ioo (0 : ℝ) Z₀) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (fun z (hz : z ∈ Set.Ioo (0 : ℝ) Z₀) => (hasDerivAt_phiBasis hz.1).continuousAt.continuousWithinAt)).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := max (32 * Real.exp 16) ((1 + Real.log Z₀) ^ r))
      (hs := measure_Ioo_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun z hz => ?_
    dsimp only [g0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases hz1 : z ≤ 1
    · exact ((phiBasis_bounds_le_one hr hz.1 hz1).1.trans (by nlinarith [Real.exp_pos 16, hz1])).trans (le_max_left _ _)
    · have hz1' : 1 ≤ z := le_of_not_ge hz1
      have hL : 1 + Real.log z ≤ 1 + Real.log Z₀ := by linarith [Real.log_le_log hz.1 (le_of_lt hz.2)]
      have hLz : 0 ≤ 1 + Real.log z := by linarith [Real.log_nonneg hz1']
      have h1 : |phiBasis r z| ≤ (1 + Real.log Z₀) ^ r :=
        ((phiBasis_bounds_ge_one hr hz1').1.trans (div_le_self (by positivity) hz1')).trans
          (pow_le_pow_left₀ hLz hL r)
      exact h1.trans (le_max_right _ _)
  have hg1_Ioo : IntegrableOn g1 (Set.Ioo (0 : ℝ) Z₀) volume := hg1_Ioi.mono_set Set.Ioo_subset_Ioi_self
  have hibp_n : ∀ n : ℕ,
      (∫ z in (Z₀ / ((n : ℝ) + 2))..Z₀, g0 z) =
        (((phiBasis r Z₀ : ℂ) * Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I) -
          (phiBasis r (Z₀ / ((n : ℝ) + 2)) : ℂ) * Complex.exp (((ω * (Z₀ / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)) /
          ((ω : ℂ) * Complex.I)) -
        (1 / ((ω : ℂ) * Complex.I)) * (∫ z in (Z₀ / ((n : ℝ) + 2))..Z₀, g1 z) := by
    intro n
    have hle : Z₀ / ((n : ℝ) + 2) ≤ Z₀ := div_le_self hZ0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have ha0 : 0 < Z₀ / ((n : ℝ) + 2) := by positivity
    refine ibp_osc_one hle hω_pos.ne' (fun z hz => ?_) ?_
    · rw [Set.uIcc_of_le hle] at hz
      exact (hasDerivAt_phiBasis (lt_of_lt_of_le ha0 hz.1)).ofReal_comp
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hsub : Set.Ioc (Z₀ / ((n : ℝ) + 2)) Z₀ ⊆ Set.Ioi (0 : ℝ) := fun z hz => lt_trans ha0 hz.1
      exact (hint1.mono_set hsub).norm.mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (hint1.mono_set hsub).aestronglyMeasurable)
        (Eventually.of_forall fun z => by simp [Complex.norm_real])
  have hbd_lo : Tendsto (fun n : ℕ => (phiBasis r (Z₀ / ((n : ℝ) + 2)) : ℂ) *
      Complex.exp (((ω * (Z₀ / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => 32 * Real.exp 16 * (Z₀ / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).const_mul (32 * Real.exp 16)
    have hle1 : ∀ᶠ n : ℕ in atTop, Z₀ / ((n : ℝ) + 2) ≤ 1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt Z₀
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      exact div_le_one_of_le₀ (le_of_lt (lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 2)))) (by positivity)
    filter_upwards [(ht.eventually (gt_mem_nhds hε)).and hle1] with n hn
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (phiBasis_bounds_le_one hr (by positivity) hn.2).1.trans_lt hn.1
  have hrhs_tend : Tendsto (fun n : ℕ =>
      (((phiBasis r Z₀ : ℂ) * Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I) -
        (phiBasis r (Z₀ / ((n : ℝ) + 2)) : ℂ) * Complex.exp (((ω * (Z₀ / ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I)) /
        ((ω : ℂ) * Complex.I)) -
      (1 / ((ω : ℂ) * Complex.I)) * (∫ z in (Z₀ / ((n : ℝ) + 2))..Z₀, g1 z)) atTop
      (𝓝 (((phiBasis r Z₀ : ℂ) * Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I) -
        (1 / ((ω : ℂ) * Complex.I)) * (∫ z in Set.Ioo (0 : ℝ) Z₀, g1 z))) := by
    have h1 := (((tendsto_const_nhds (x := (phiBasis r Z₀ : ℂ) *
        Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I))).sub hbd_lo).div_const ((ω : ℂ) * Complex.I)).sub
      ((tendsto_intervalIntegral_Ioo_zero hZ0 hg1_Ioo).const_mul (1 / ((ω : ℂ) * Complex.I)))
    simpa only [sub_zero] using h1
  have hI0_eq : (∫ z in Set.Ioo (0 : ℝ) Z₀, g0 z) =
      ((phiBasis r Z₀ : ℂ) * Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I) -
      (1 / ((ω : ℂ) * Complex.I)) * (∫ z in Set.Ioo (0 : ℝ) Z₀, g1 z) :=
    tendsto_nhds_unique (tendsto_intervalIntegral_Ioo_zero hZ0 hg0_Ioo) (hrhs_tend.congr fun n => (hibp_n n).symm)
  have hsplit_Ioi : (∫ z in Set.Ioi (0 : ℝ), g1 z) =
      (∫ z in Set.Ioo (0 : ℝ) Z₀, g1 z) + ∫ z in Set.Ioi Z₀, g1 z := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) Z₀ ∪ Set.Ioi Z₀ := by
      ext z; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hz; by_cases h1 : z ≤ Z₀; exact Or.inl ⟨hz, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨hz, _⟩ | h1); exact hz; linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) Z₀) (Set.Ioi Z₀) :=
      Set.disjoint_left.mpr fun z h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hg1_Ioi.mono_set Set.Ioc_subset_Ioi_self) (hg1_Ioi.mono_set (Set.Ioi_subset_Ioi hZ0.le))]
  have hdiff : (∫ z in Set.Ioo (0 : ℝ) Z₀, g0 z) - basisOscIntegral r h =
      ((phiBasis r Z₀ : ℂ) * Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I) +
      (1 / ((ω : ℂ) * Complex.I)) * (∫ z in Set.Ioi Z₀, g1 z) := by
    unfold basisOscIntegral
    change (∫ z in Set.Ioo (0 : ℝ) Z₀, g0 z) - (-(1 / ((ω : ℂ) * Complex.I)) * ∫ z in Set.Ioi (0 : ℝ), g1 z) = _
    rw [hI0_eq, hsplit_Ioi]; ring
  change ‖(∫ z in Set.Ioo (0 : ℝ) Z₀, g0 z) - basisOscIntegral r h‖ ≤ _
  rw [hdiff]
  have hterm1 : ‖((phiBasis r Z₀ : ℂ) * Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I)‖ ≤
      (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hω_pos, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
    have h1 := (phiBasis_bounds_ge_one hr hZ).1
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc |phiBasis r Z₀| / ω ≤ ((1 + Real.log Z₀) ^ r / Z₀) / (2 * Real.pi * (h : ℝ)) :=
          div_le_div_of_nonneg_right h1 hω_pos.le
      _ = ((1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀)) / (2 * Real.pi) := by ring
      _ ≤ (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := div_le_self (by positivity) h2pi
  have hterm2 : ‖(1 / ((ω : ℂ) * Complex.I)) * (∫ z in Set.Ioi Z₀, g1 z)‖ ≤
      20 * (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos,
      Complex.norm_I, mul_one]
    obtain ⟨hint_sq, hval_sq⟩ := integrableOn_log_div_sq hr hZ
    have htail : ‖∫ z in Set.Ioi Z₀, g1 z‖ ≤ 20 * (1 + Real.log Z₀) ^ r / Z₀ := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ z in Set.Ioi Z₀, ‖g1 z‖
          ≤ ∫ z in Set.Ioi Z₀, 4 * ((1 + Real.log z) ^ r / z ^ 2) := by
            refine MeasureTheory.setIntegral_mono_on (hg1_Ioi.mono_set (Set.Ioi_subset_Ioi hZ0.le)).norm
              (hint_sq.const_mul 4) measurableSet_Ioi fun z hz => ?_
            dsimp only [g1]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact (phiBasis_bounds_ge_one hr (hZ.trans (le_of_lt hz))).2.1.trans_eq (by ring)
        _ = 4 * ∫ z in Set.Ioi Z₀, (1 + Real.log z) ^ r / z ^ 2 := MeasureTheory.integral_const_mul _ _
        _ ≤ 4 * (5 * (1 + Real.log Z₀) ^ r / Z₀) := mul_le_mul_of_nonneg_left hval_sq (by norm_num)
        _ = 20 * (1 + Real.log Z₀) ^ r / Z₀ := by ring
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc (1 / ω) * ‖∫ z in Set.Ioi Z₀, g1 z‖
        ≤ (1 / (2 * Real.pi * (h : ℝ))) * (20 * (1 + Real.log Z₀) ^ r / Z₀) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (20 * (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀)) / (2 * Real.pi) := by ring
      _ ≤ 20 * (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := div_le_self (by positivity) h2pi
  calc ‖_ + _‖ ≤ ‖((phiBasis r Z₀ : ℂ) * Complex.exp (((ω * Z₀ : ℝ) : ℂ) * Complex.I)) / ((ω : ℂ) * Complex.I)‖ +
        ‖(1 / ((ω : ℂ) * Complex.I)) * (∫ z in Set.Ioi Z₀, g1 z)‖ := norm_add_le _ _
    _ ≤ (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) + 20 * (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := add_le_add hterm1 hterm2
    _ = 21 * (1 + Real.log Z₀) ^ r / ((h : ℝ) * Z₀) := by ring


lemma ibp_osc_gen_one {a b : ℝ} (hab : a ≤ b) {F F' q : ℝ → ℝ} {u w' : ℝ → ℂ}
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF'_cont : ContinuousOn F' (Set.Icc a b))
    (hFq : ∀ x ∈ Set.Icc a b, F' x * q x = 1)
    (hw : ∀ x ∈ Set.Icc a b, HasDerivAt (fun s => u s * (q s : ℂ)) (w' x) x)
    (hw'_cont : ContinuousOn w' (Set.Icc a b)) :
    ∫ x in a..b, u x * Complex.exp ((F x : ℂ) * Complex.I) =
      (-Complex.I) *
        ((u b * (q b : ℂ) * Complex.exp ((F b : ℂ) * Complex.I) -
          u a * (q a : ℂ) * Complex.exp ((F a : ℂ) * Complex.I)) -
          ∫ x in a..b, w' x * Complex.exp ((F x : ℂ) * Complex.I)) := by
  let w : ℝ → ℂ := fun x => u x * (q x : ℂ)
  let v : ℝ → ℂ := fun x => Complex.exp ((F x : ℂ) * Complex.I)
  let v' : ℝ → ℂ := fun x => (F' x : ℂ) * Complex.I * Complex.exp ((F x : ℂ) * Complex.I)
  have hw_u : ∀ x ∈ Set.uIcc a b, HasDerivAt w (w' x) x := by rw [Set.uIcc_of_le hab]; exact hw
  have hv_u : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx
    have h1 : HasDerivAt (fun s => (F s : ℂ) * Complex.I) ((F' x : ℂ) * Complex.I) x :=
      (hF x hx).ofReal_comp.mul_const Complex.I
    exact h1.cexp.congr_deriv (by dsimp [v']; ring)
  have hFc : ContinuousOn F (Set.Icc a b) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hw'_int : IntervalIntegrable w' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw'_cont.integrableOn_Icc
  have hv'_int : IntervalIntegrable v' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (((Complex.continuous_ofReal.comp_continuousOn hF'_cont).mul continuousOn_const).mul
        (Complex.continuous_exp.comp_continuousOn
          ((Complex.continuous_ofReal.comp_continuousOn hFc).mul continuousOn_const))).integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw_u hv_u hw'_int hv'_int
  have hlhs : ∫ x in a..b, w x * v' x =
      Complex.I * ∫ x in a..b, u x * Complex.exp ((F x : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    have hFqC : (F' x : ℂ) * (q x : ℂ) = 1 := by exact_mod_cast hFq x hx
    dsimp only [w, v']
    calc u x * (q x : ℂ) * ((F' x : ℂ) * Complex.I * Complex.exp ((F x : ℂ) * Complex.I))
        = Complex.I * (u x * (((F' x : ℂ) * (q x : ℂ)) * Complex.exp ((F x : ℂ) * Complex.I))) := by ring
      _ = Complex.I * (u x * Complex.exp ((F x : ℂ) * Complex.I)) := by rw [hFqC, one_mul]
  rw [hlhs] at hibp
  have hmul := congrArg (fun z : ℂ => (-Complex.I) * z) hibp
  have hI : (-Complex.I) * (Complex.I * ∫ x in a..b, u x * Complex.exp ((F x : ℂ) * Complex.I)) =
      ∫ x in a..b, u x * Complex.exp ((F x : ℂ) * Complex.I) := by
    rw [← mul_assoc]; simp
  rw [hI] at hmul
  exact hmul


end

end HeathBrown1979
