import Conjectures.Goldbach.Ogp05Divisor.DvPVal
import Conjectures.Goldbach.Ogp05Divisor.AdSFourier

open Finset Real Filter MeasureTheory GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05
namespace Inversion

def prob (X : ℕ) : ℝ :=
  (((As05.S X).filter fun w => tau (As05.Z w) = tau (As05.Z w + 1)).card : ℝ) / (As05.S X).card

def offset (z : G) : ℤ := (B2 (z+1) : ℤ) - B2 z

lemma offset_repr (z : G) (t : ℝ) :
    phase (t * ((B2 (z+1) : ℝ) - B2 z)) = Fourier.phase (offset z) t := by
  rw [phase,Fourier.phase,offset]
  congr 1
  push_cast
  ring

lemma cont (X : ℕ) : Continuous (chi X) := by
  change Continuous (fun t => chi X t)
  unfold chi phase
  fun_prop

/- Based on the phase integral in Dv05Aux.Fourier, adapted from
   Conjectures.Goldbach.Ogp04ShortDifference (OgpSd). -/
lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, Fourier.phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,Fourier.phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold Fourier.phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

lemma single {z : G} (hz : z ≠ 0) (hz' : z+1 ≠ 0) :
    (∫ t in -π..π, (good z:ℂ) * phase (t * ((B2 (z+1) : ℝ) - B2 z))) =
      if tau z = tau (z+1) then (2*π:ℂ) else 0 := by
  simp_rw [offset_repr]
  rw [intervalIntegral.integral_const_mul,phase_integral]
  have h : offset z = 0 ↔ B2 z = B2 (z+1) := by
    rw [offset,sub_eq_zero,eq_comm,Int.natCast_inj]
  by_cases ho : oddPart z = oddPart (z+1) <;> simp [good,ho,tau_iff hz hz',h]

lemma extract (X : ℕ) :
    (∫ t in -π..π, chi X t) / (2*π:ℂ) = (prob X : ℂ) := by
  unfold chi
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · have h := sum_congr (s₁ := As05.S X) rfl fun w hw =>
      single (As05.in_S.mp hw).2.1 (As05.in_S.mp hw).2.2
    rw [h,←sum_filter,sum_const,nsmul_eq_mul,div_right_comm,
      mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))]
    simp [prob]
  · intro w _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

lemma tail {c W t : ℝ} (hc : 0 < c) (hc' : c < 1) (hW : 1 ≤ W) (ht : W^(-3/8:ℝ) ≤ |t|) :
    ‖(c:ℂ) * Fourier.gauss W t‖ ≤ 24/W := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc'.le).trans (Fourier.gauss_tail hW ht)

lemma local_inv {X : ℕ} {H L c : ℝ} (hc : 0 < c) (hc' : c < 1) (hH : 0 < H) (hW : 1 ≤ V X)
    (hh : ∀ t : ℝ, |t| ≤ π → (V X)^(-3/8:ℝ) ≤ |t| → ‖chi X t‖ ≤ H / V X)
    (hl : ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖chi X t - (↑(c * Real.exp (-(V X)*t^2)):ℂ)‖ ≤ L * (V X)^(-1/4:ℝ)) :
    ‖(prob X : ℂ) - (c:ℂ) * ((∫ t in -π..π, Fourier.gauss (V X) t) / (2*π:ℂ))‖ ≤
      (H+24) / V X + (L/π)/(V X)^(5/8:ℝ) := by
  have hw : 0 < V X := by linarith
  let G := fun t => (c:ℂ) * Fourier.gauss (V X) t
  have hf := cont X
  have hg : Continuous G := by unfold G Fourier.gauss; fun_prop
  have hrπ : (V X)^(-3/8:ℝ) ≤ π := (Real.rpow_le_one_of_one_le_of_nonpos hW
    (by norm_num : (-3/8:ℝ)≤0)).trans (by linarith only [Real.pi_gt_three])
  have h1 (t : ℝ) (ht : |t| ≤ (V X)^(-3/8:ℝ)) :
      ‖chi X t-G t‖ ≤ L * (V X)^(-1/4:ℝ) := by
    simpa only [G,Fourier.gauss,Complex.ofReal_mul] using hl t ht
  have h2 (t : ℝ) (ht : |t| ≤ π) (ht' : (V X)^(-3/8:ℝ) ≤ |t|) :
      ‖chi X t-G t‖ ≤ (H+24) / V X := by
    rw [add_div]
    exact (norm_sub_le ..).trans (add_le_add (hh t ht ht') (tail hc hc' hW ht'))
  rw [←extract,←mul_div_assoc,←intervalIntegral.integral_const_mul,←sub_div,
    norm_div,←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos]
  change ‖(∫ t in -π..π, chi X t) - (∫ t in -π..π, G t)‖ / (2*π) ≤ _
  rw [←intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)]
  apply (div_le_div_of_nonneg_right
    (Fourier.three_intervals (by positivity) hrπ (by positivity : 0 ≤ (H+24)/V X)
      (hf.sub hg) h1 h2) Real.two_pi_pos.le).trans_eq
  have he : (V X)^(-3/8:ℝ) * (V X)^(-1/4:ℝ) = ((V X)^(5/8:ℝ))⁻¹ := by
    rw [←Real.rpow_add hw,←Real.rpow_neg hw.le]
    norm_num
  rw [show 2 * (V X)^(-3/8:ℝ) * (L * (V X)^(-1/4:ℝ)) =
        2*L*((V X)^(-3/8:ℝ) * (V X)^(-1/4:ℝ)) by ring, he]
  field_simp

end Inversion

theorem invert
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ π →
      (V X)^(-3/8:ℝ) ≤ |t| → ‖chi X t‖ ≤ C / V X)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖chi X t - (↑(c * Real.exp (-(V X)*t^2)):ℂ)‖ ≤ C * (V X)^(-1/4:ℝ)) :
    ∃ c K : ℝ, 0 < c ∧ c < 1 ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      |((((As05.S X).filter fun w => tau (As05.Z w) = tau (As05.Z w + 1)).card : ℝ) /
      (As05.S X).card) - c / (2 * Real.sqrt (Real.pi * V X))| ≤ K / V X^(5/8:ℝ) := by
  obtain ⟨H,hH,hhigh⟩ := hh
  obtain ⟨L,hL,hlow⟩ := hl
  obtain ⟨D,hD,hgauss⟩ := Fourier.gauss_bound
  have hv : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨c,H+24+L/π+D,hc,hc',by positivity,?_⟩
  filter_upwards [hhigh,hlow,hv.eventually (eventually_ge_atTop 1)] with X h1 h2 h3
  have hw : 0 < V X := by linarith
  have h0 := hgauss (V X) h3 0
  simp only [neg_zero, Fourier.phase,Int.cast_zero, zero_mul,Complex.exp_zero,mul_one,
    Fourier.density,zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, Real.exp_zero] at h0
  apply Fourier.all_bounds hH hD h3 _ (Inversion.local_inv hc hc' hH h3 h1 h2)
  rw [show c / (2 * √(π * V X)) = c * (1 / (2 * √(π * V X))) by ring,
    Complex.ofReal_mul, ← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc'.le).trans h0

end Dv05
