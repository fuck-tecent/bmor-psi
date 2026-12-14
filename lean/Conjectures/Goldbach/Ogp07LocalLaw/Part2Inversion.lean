import Mathlib

namespace OgpLaw

noncomputable section
open MeasureTheory
open scoped Classical

variable {k : ℕ}

def cube (k : ℕ) (R : ℝ) : Set (Fin (k+1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)

def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def wave (L : ℝ) (a : Fin (k+1) → ℤ) (t : Fin (k+1) → ℝ) : ℂ :=
  cis ((∑ i, t i * ((a i : ℝ) - L)) / Real.sqrt L)

def phi (V : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Fin (k+1) → ℤ) (L : ℝ) (t : Fin (k+1) → ℝ) : ℂ :=
  (∑ z ∈ V, wave L (A z) t) / (V.card : ℂ)

private def tone (L : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (((n : ℂ) / Real.sqrt L * Complex.I) * t)

private theorem tone_integral (L : ℝ) (hL : 0 < L) (n : ℤ) :
    (∫ x in Set.Icc (-(Real.pi * Real.sqrt L)) (Real.pi * Real.sqrt L), tone L n x) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) * Real.sqrt L else 0 := by
  have hr : 0 < Real.pi * Real.sqrt L := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hr.le)]
  by_cases hn : n = 0
  · subst n
    simp only [tone, Int.cast_zero, zero_div, zero_mul, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  rw [ite_eq_right hn]
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  have hc : (n : ℂ) / Real.sqrt L * Complex.I ≠ 0 :=
    mul_ne_zero (div_ne_zero (by exact_mod_cast hn) hs) Complex.I_ne_zero
  unfold tone
  rw [integral_exp_mul_complex hc]
  suffices he : Complex.exp ((n : ℂ) / Real.sqrt L * Complex.I * ↑(Real.pi * Real.sqrt L)) =
      Complex.exp ((n : ℂ) / Real.sqrt L * Complex.I * ↑(-(Real.pi * Real.sqrt L))) by
    rw [he, sub_self, zero_div]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n, ?_⟩
  push_cast
  field_simp
  ring

private theorem wave_factor (L : ℝ) (a b : Fin (k+1) → ℤ) (t : Fin (k+1) → ℝ) :
    wave L b t * star (wave L a t) = ∏ i, tone L (b i - a i) (t i) := by
  unfold wave cis tone
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

private theorem wave_integral (L : ℝ) (hL : 0 < L) (a b : Fin (k+1) → ℤ) :
    (∫ t in cube k (Real.pi * Real.sqrt L), wave L b t * star (wave L a t)) =
      if ∀ i, b i = a i then (((2 * Real.pi : ℝ) : ℂ) * Real.sqrt L) ^ (k+1) else 0 := by
  simp_rw [wave_factor]
  unfold cube
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (E := fun _ => ℝ) (fun i => tone L (b i - a i))]
  simp_rw [tone_integral L hL, sub_eq_zero]
  by_cases h : ∀ i, b i = a i
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)


theorem lattice (V : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Fin (k+1) → ℤ) (L : ℝ) (hL : 0 < L) (a : Fin (k+1) → ℤ) :
  ((L ^ (((k : ℝ)+1)/2) * ((V.filter (fun z => ∀ i, A z i = a i)).card : ℝ) / V.card : ℝ) : ℂ) =
  (∫ t in cube k (Real.pi * Real.sqrt L), phi V A L t * star (wave L a t)) / (↑(2 * Real.pi) : ℂ) ^ (k+1) := by
  have hint : ∀ z ∈ V, Integrable (fun t => wave L (A z) t * star (wave L a t))
      (volume.restrict (cube k (Real.pi * Real.sqrt L))) := by
    intro z _
    have hc : Continuous (fun t => wave L (A z) t * star (wave L a t)) := by
      unfold wave cis
      fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hp : L ^ (((k : ℝ) + 1) / 2) = Real.sqrt L ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  rw [hp]
  simp only [phi, div_mul_eq_mul_div, Finset.sum_mul]
  rw [integral_div, integral_finsetSum V hint]
  simp_rw [wave_integral L hL]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_pow]
  push_cast
  have hc : (2 * (Real.pi : ℂ)) ^ (k+1) ≠ 0 := pow_ne_zero _
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  rw [div_right_comm, ← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ hc]
  ring

def gaussian (t : Fin (k+1) → ℝ) : ℂ := (Real.exp (-(∑ i, (t i)^2)/2) : ℝ)

private theorem gaussian_factor (t : Fin (k+1) → ℝ) :
    gaussian t = ∏ i, Complex.exp (-(1/2 : ℂ) * (t i : ℂ)^2) := by
  rw [gaussian, Complex.ofReal_exp, ← Complex.exp_sum, ← Finset.mul_sum]
  push_cast
  ring_nf

theorem integrable_gaussian (k : ℕ) : Integrable (gaussian (k := k)) := by
  rw [show gaussian (k := k) = fun t => ∏ i, Complex.exp (-(1/2 : ℂ) * (t i : ℂ)^2)
    from funext gaussian_factor, volume_pi]
  exact Integrable.fintype_prod
    (f := fun (_ : Fin (k+1)) (x : ℝ) => Complex.exp (-(1/2 : ℂ) * (x : ℂ)^2))
    (fun _ => integrable_cexp_neg_mul_sq (by norm_num))

private def gaussTone (L : ℝ) (a : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((L : ℂ) - a) / Real.sqrt L) * t) *
    Complex.exp (-(1/2 : ℂ) * (t : ℂ)^2)

private theorem gauss_factor (L : ℝ) (a : Fin (k+1) → ℤ) (t : Fin (k+1) → ℝ) :
    gaussian t * star (wave L a t) = ∏ i, gaussTone L (a i) (t i) := by
  unfold wave cis gaussTone
  rw [gaussian_factor, mul_comm, Finset.prod_mul_distrib, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply congrArg (fun z : ℂ => z * ∏ i, Complex.exp (-(1/2 : ℂ) * (t i : ℂ)^2))
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

set_option maxHeartbeats 500000 in
private theorem gauss_tone_integral (L : ℝ) (hL : 0 < L) (a : ℤ) :
    (∫ x, gaussTone L a x) =
      ((Real.sqrt (2 * Real.pi) * Real.exp (-((a : ℝ)-L)^2/(2*L)) : ℝ) : ℂ) := by
  unfold gaussTone
  rw [fourierIntegral_gaussian (show 0 < (1/2 : ℂ).re by norm_num),
    Complex.ofReal_mul, Real.sqrt_eq_rpow (2 * Real.pi), Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
  refine congrArg₂ (· * ·) ?_ ?_
  · push_cast
    ring_nf
  · apply congrArg Complex.exp
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hL.le]
    push_cast
    ring

theorem gaussian_lattice (L : ℝ) (hL : 0 < L) (a : Fin (k+1) → ℤ) :
    ((Real.exp (-(∑ i, ((a i : ℝ)-L)^2)/(2*L))/(2*Real.pi)^(((k : ℝ)+1)/2) : ℝ) : ℂ) =
      (∫ t, gaussian t * star (wave L a t)) / (↑(2 * Real.pi) : ℂ) ^ (k+1) := by
  simp_rw [gauss_factor]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ) (fun i => gaussTone L (a i))]
  simp_rw [gauss_tone_integral L hL]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_pow,
    ← Complex.ofReal_div]
  have hp : (2 * Real.pi) ^ (((k : ℝ) + 1) / 2) = Real.sqrt (2 * Real.pi) ^ (k + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [hp]
  have hpos : 0 < Real.sqrt (2 * Real.pi) ^ (k+1) := by positivity
  congr 1
  apply (div_eq_div_iff hpos.ne' (by positivity)).mpr
  rw [mul_right_comm, ← mul_pow, Real.mul_self_sqrt (by positivity), mul_comm]

end
end OgpLaw
