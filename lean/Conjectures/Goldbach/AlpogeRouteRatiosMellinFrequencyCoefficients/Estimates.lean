import Conjectures.Goldbach.AlpogeRouteRatiosMellinFrequencyCoefficients.GammaStirling
import Conjectures.Goldbach.AlpogeRouteRatiosMellinFrequencyCoefficients.Kernel

open Complex Set
open scoped Topology

namespace BFrequency
noncomputable section

def height (z : ℂ) : ℝ := 1 + |z.im|

def weight (z : ℂ) : ℝ :=
  Real.exp (-(Real.pi / 2) * |z.im|) * (height z) ^ (z.re - 1 / 2)

theorem height_one (z : ℂ) : 1 ≤ height z := by
  unfold height
  linarith [abs_nonneg z.im]

theorem height_pos (z : ℂ) : 0 < height z := zero_lt_one.trans_le (height_one z)

theorem weight_pos (z : ℂ) : 0 < weight z := by
  unfold weight
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (height_pos z) _)

theorem weight_cont : Continuous weight := by
  have h (z : ℂ) : weight z =
      Real.exp (-(Real.pi / 2) * |z.im| + Real.log (height z) * (z.re - 1/2)) := by
    rw [weight, Real.rpow_def_of_pos (height_pos z), ← Real.exp_add]
  have hl : Continuous (fun z : ℂ => Real.log (height z)) :=
    (show Continuous height by unfold height; fun_prop).log (fun z => (height_pos z).ne')
  change Continuous (fun z : ℂ => weight z)
  simp_rw [h]
  fun_prop

def Γbound (C : ℝ) : Prop :=
  ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 4 →
    ‖Complex.Gamma z‖ ≤ C * weight z ∧ weight z ≤ C * ‖Complex.Gamma z‖

private theorem gamma_cont_at {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  apply Complex.differentiableAt_Gamma
  intro n h
  have hh := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem gamma_pos {z : ℂ} (hz : 0 < z.re) : 0 < ‖Complex.Gamma z‖ :=
  norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)

private theorem gamma_compact : ∃ U V : ℝ, ∀ z : ℂ,
    1 / 2 ≤ z.re → z.re ≤ 3 / 4 → |z.im| ≤ 1 →
    ‖Complex.Gamma z‖ ≤ |U| * weight z ∧ weight z ≤ |V| * ‖Complex.Gamma z‖ := by
  let S : Set ℂ := Icc (1/2:ℝ) (3/4) ×ℂ Icc (-1:ℝ) 1
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hnum : ContinuousOn (fun z : ℂ => ‖Complex.Gamma z‖) S := by
    intro z hz
    exact (gamma_cont_at (by linarith [hz.1.1])).norm.continuousWithinAt
  have hden : ContinuousOn weight S := weight_cont.continuousOn
  obtain ⟨U, hU⟩ := hS.exists_bound_of_continuousOn
    (hnum.div hden (fun z _ => (weight_pos z).ne'))
  obtain ⟨V, hV⟩ := hS.exists_bound_of_continuousOn
    (hden.div hnum (fun z hz => (gamma_pos (by linarith [hz.1.1])).ne'))
  refine ⟨U,V,?_⟩
  intro z h₀ h₁ hz
  have hz' : z ∈ S := ⟨⟨h₀,h₁⟩,abs_le.mp hz⟩
  have hu := (hU z hz').trans (le_abs_self U)
  have hv := (hV z hz').trans (le_abs_self V)
  change ‖‖Complex.Gamma z‖ / weight z‖ ≤ |U| at hu
  change ‖weight z / ‖Complex.Gamma z‖‖ ≤ |V| at hv
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (weight_pos z).le)] at hu
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (weight_pos z).le (norm_nonneg _))] at hv
  exact ⟨(div_le_iff₀ (weight_pos z)).mp hu, (div_le_iff₀ (gamma_pos (by linarith))).mp hv⟩

theorem gamma_envelope : ∃ C : ℝ, 0 < C ∧ Γbound C := by
  obtain ⟨c, C, hc, hcC, hLarge⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (1/2) (3/4)
  obtain ⟨U,V,hSmall⟩ := gamma_compact
  have hC : 0 < C := hc.trans_le hcC
  let K := C + 2/c + |U| + |V| + 1
  have hk : 0 < K := by dsimp [K]; positivity
  have hcK : C ≤ K := by dsimp [K]; linarith [show 0 ≤ 2/c by positivity,abs_nonneg U,abs_nonneg V]
  have hiK : 2/c ≤ K := by dsimp [K]; linarith [abs_nonneg U,abs_nonneg V]
  have huK : |U| ≤ K := by dsimp [K]; linarith [show 0 ≤ 2/c by positivity,abs_nonneg V]
  have hvK : |V| ≤ K := by dsimp [K]; linarith [show 0 ≤ 2/c by positivity,abs_nonneg U]
  refine ⟨K,hk,?_⟩
  intro z h₀ h₁
  by_cases hz : 1 ≤ |z.im|
  · have h := hLarge ⟨h₀,h₁⟩ hz
    rw [Complex.re_add_im] at h
    have hy : 0 ≤ z.re - 1/2 := by linarith
    have hp : |z.im| ^ (z.re-1/2) ≤ height z ^ (z.re-1/2) := by
      apply Real.rpow_le_rpow (abs_nonneg _)
      · unfold height; linarith
      · exact hy
    have hp' : height z ^ (z.re-1/2) ≤ 2 * |z.im| ^ (z.re-1/2) := by
      calc
        _ ≤ (2 * |z.im|) ^ (z.re-1/2) := by
          apply Real.rpow_le_rpow (height_pos z).le _ hy
          unfold height; linarith
        _ = 2 ^ (z.re-1/2) * |z.im| ^ (z.re-1/2) := by
          rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
          calc
            (2:ℝ) ^ (z.re-1/2) ≤ 2 ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = _ := Real.rpow_one _
    constructor
    · calc
        _ ≤ C * Real.exp (-(Real.pi/2) * |z.im|) * |z.im| ^ (z.re-1/2) := h.2
        _ ≤ C * weight z := by
          unfold weight
          exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
        _ ≤ K * weight z := mul_le_mul_of_nonneg_right hcK (weight_pos z).le
    · calc
        _ ≤ Real.exp (-(Real.pi/2)*|z.im|) * (2 * |z.im| ^ (z.re-1/2)) := by
          exact mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = (2/c) * (c * Real.exp (-(Real.pi/2)*|z.im|) * |z.im| ^ (z.re-1/2)) := by
          field_simp [hc.ne']
        _ ≤ (2/c)*‖Complex.Gamma z‖ := mul_le_mul_of_nonneg_left h.1 (by positivity)
        _ ≤ K*‖Complex.Gamma z‖ := mul_le_mul_of_nonneg_right hiK (norm_nonneg _)
  · obtain ⟨hU,hV⟩ := hSmall z h₀ h₁ (le_of_lt (not_le.mp hz))
    exact ⟨hU.trans (mul_le_mul_of_nonneg_right huK (weight_pos z).le),
      hV.trans (mul_le_mul_of_nonneg_right hvK (norm_nonneg _))⟩

private theorem near_exp_power {s a : ℂ} {ρ : ℝ}
    (ha₀ : 1/2 ≤ a.re) (ha₁ : a.re ≤ 3/4)
    (hr : ρ ≤ 1) (hx : s.re-a.re ≤ ρ) (hy : |s.im-a.im| ≤ ρ) :
    weight s / weight a ≤ (2 * Real.exp (Real.pi/2)) * height s ^ ρ := by
  have hh : height s ≤ 2*height a := by
    have hj := abs_add_le a.im (s.im-a.im)
    rw [show a.im+(s.im-a.im)=s.im by ring] at hj
    unfold height
    linarith [abs_nonneg a.im]
  have hh' : |a.im| - |s.im| ≤ 1 := by
    have hj := abs_add_le s.im (a.im-s.im)
    rw [show s.im+(a.im-s.im)=a.im by ring,abs_sub_comm a.im s.im] at hj
    linarith
  have h_exp : Real.exp (-(Real.pi/2)*|s.im|) / Real.exp (-(Real.pi/2)*|a.im|) ≤
      Real.exp (Real.pi/2) := by
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (show 0 ≤ 1-(|a.im|-|s.im|) by linarith)]
  have h_pow : height s ^ (s.re-1/2) / height a ^ (a.re-1/2) ≤ 2*height s ^ ρ := by
    have h_e : height s ^ (s.re-1/2) / height a ^ (a.re-1/2) =
        height s ^ (s.re-a.re) * (height s / height a) ^ (a.re-1/2) := by
      rw [Real.div_rpow (height_pos s).le (height_pos a).le, ← mul_div_assoc,
        ← Real.rpow_add (height_pos s)]
      congr 1
      congr 1
      ring
    have h_p : (height s / height a) ^ (a.re-1/2) ≤ 2 := by
      calc
        _ ≤ (2:ℝ) ^ (a.re-1/2) := Real.rpow_le_rpow (div_nonneg (height_pos s).le (height_pos a).le)
          ((div_le_iff₀ (height_pos a)).mpr hh) (by linarith)
        _ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := Real.rpow_one _
    rw [h_e]
    calc
      _ ≤ height s ^ ρ * 2 := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (height_one s) hx) h_p
        (Real.rpow_nonneg (div_nonneg (height_pos s).le (height_pos a).le) _)
        (Real.rpow_nonneg (height_pos s).le _)
      _ = _ := mul_comm _ _
  unfold weight
  rw [mul_div_mul_comm]
  exact (mul_le_mul h_exp h_pow (div_nonneg (Real.rpow_nonneg (height_pos s).le _)
    (Real.rpow_nonneg (height_pos a).le _)) (Real.exp_pos _).le).trans_eq (by ring)

theorem gamma_near {C ρ : ℝ} (hC : 0 < C) (hG : Γbound C) {s a : ℂ}
    (hs₀ : 1/2 ≤ s.re) (hs₁ : s.re ≤ 3/4)
    (ha₀ : 1/2 ≤ a.re) (ha₁ : a.re ≤ 3/4)
    (hr : ρ ≤ 1) (hx : s.re-a.re ≤ ρ) (hy : |s.im-a.im| ≤ ρ) :
    ‖Complex.Gamma s / Complex.Gamma a‖ ≤
      (C^2 * (2 * Real.exp (Real.pi/2))) * height s ^ ρ := by
  rw [norm_div]
  calc
    _ ≤ C^2 * weight s / weight a := by
      apply (div_le_div_iff₀ (gamma_pos (by linarith)) (weight_pos a)).mpr
      exact (mul_le_mul (hG s hs₀ hs₁).1 (hG a ha₀ ha₁).2 (weight_pos a).le (mul_nonneg hC.le (weight_pos s).le)).trans_eq (by ring)
    _ ≤ _ := by
      rw [mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (near_exp_power ha₀ ha₁ hr hx hy) (by positivity)

def cosAt (z : ℂ) : ℂ := (Complex.cos ((Real.pi:ℂ) * z / 2))

theorem cos_at_upper (z : ℂ) : ‖cosAt z‖ ≤ Real.exp (Real.pi/2 * |z.im|) := by
  have h := GouCosineBounds.cos_norm_upper ((Real.pi:ℂ)*z/2)
  have hh : |((Real.pi:ℂ)*z/2).im| = Real.pi/2 * |z.im| := by
    simp [Complex.mul_im, Complex.div_ofNat_im, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    ring
  simpa only [cosAt, hh] using h

private theorem real_cos_low {u η : ℝ} (hη : 0 < η) (h₀ : 1 + η ≤ u) (h₁ : u ≤ 2) :
    η ≤ |Real.cos (Real.pi * u / 2)| := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hx : 0 ≤ Real.pi/2*(u-1) := mul_nonneg (by positivity) (by linarith)
  have hy : Real.pi/2*(u-1) ≤ Real.pi/2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show u-1 ≤ 1 by linarith) (show 0 ≤ Real.pi/2 by positivity)
  have hs := Real.mul_le_sin hx hy
  have he : 2/Real.pi * (Real.pi/2*(u-1)) = u-1 := by field_simp [hp.ne']
  rw [he] at hs
  have hcos : Real.cos (Real.pi*u/2) = - Real.sin (Real.pi/2*(u-1)) := by
    rw [show Real.pi*u/2 = Real.pi/2*(u-1)+Real.pi/2 by ring, Real.cos_add_pi_div_two]
  rw [hcos, abs_neg, abs_of_nonneg (by linarith : 0 ≤ Real.sin (Real.pi/2*(u-1)))]
  linarith

theorem cos_at_inv_bound {η : ℝ} (hη : 0 < η) {z : ℂ} (h₀ : 1+η ≤ z.re) (h₁ : z.re ≤ 2) :
    ‖(cosAt z)⁻¹‖ ≤ 2/η * Real.exp (-(Real.pi/2)*|z.im|) := by
  let v : ℂ := (Real.pi:ℂ)*z/2
  have vre : v.re=Real.pi*z.re/2 := by simp [v,Complex.mul_re]
  have vim : |v.im|=Real.pi/2*|z.im| := by
    simp [v,Complex.mul_im,Complex.div_ofNat_im,abs_div,abs_mul,abs_of_pos Real.pi_pos]
    ring
  have hlo := GouCosineBounds.cos_norm_lower v
  rw [vre, vim] at hlo
  have hlow : η * Real.exp (Real.pi/2*|z.im|) / 2 ≤ ‖cosAt z‖ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (real_cos_low hη h₀ h₁) (by positivity)) (by norm_num)).trans hlo
  rw [norm_inv]
  calc
    _ ≤ (η * Real.exp (Real.pi/2*|z.im|) / 2)⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hlow) (by positivity)).mpr hlow
    _ = _ := by
      rw [neg_mul, Real.exp_neg]
      field_simp [hη.ne', (Real.exp_pos (Real.pi / 2 * |z.im|)).ne']
      <;> ring

end
end BFrequency
