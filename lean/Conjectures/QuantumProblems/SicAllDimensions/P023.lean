import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P013
import Conjectures.QuantumProblems.SicAllDimensions.P020
import Conjectures.QuantumProblems.SicAllDimensions.P022

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real Set
namespace SIC
noncomputable def shintaniF1 (z tau : ℂ) : ℂ :=
  qPochhammer z tau
noncomputable def shintaniF2 (z tau : ℂ) : ℂ :=
  qPochhammer ((z - 1) / tau) (-1 / tau)
lemma shintaniF1_add_one (z tau : ℂ) :
    shintaniF1 (z + 1) tau = shintaniF1 z tau := by
  simpa only [shintaniF1, Int.cast_one] using qPochhammer_add_intCast z tau 1
lemma shintaniF1_add_tau (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniF1 (z + tau) tau * (1 - Complex.exp (2 * π * I * z)) =
      shintaniF1 z tau := by
  have h := qPochhammerFin_natCast_mul_qPochhammer_add 1 z tau htau
  simp [qPochhammerFin] at h
  simpa [shintaniF1, mul_comm] using h
lemma shintaniF2_add_one (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniF2 (z + 1) tau =
      (1 - Complex.exp (2 * π * I * (z / tau))) * shintaniF2 z tau := by
  have hinv := neg_one_div_im_pos tau htau
  have h := qPochhammerFin_natCast_mul_qPochhammer_add
    1 (z / tau) (-1 / tau) hinv
  simp [qPochhammerFin] at h
  unfold shintaniF2
  convert h.symm using 1 <;> ring_nf
lemma shintaniF2_add_tau (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniF2 (z + tau) tau = shintaniF2 z tau := by
  have hinv := neg_one_div_im_pos tau htau
  unfold shintaniF2
  have h := qPochhammer_add_intCast_mul_add_intCast
    ((z - 1) / tau) (-1 / tau) hinv 0 1 (by simp [qPochhammerFin])
  have htaune : tau ≠ 0 := fun hzero => by simp [hzero] at htau
  have hbase : (z + tau - 1) / tau = (z - 1) / tau + 1 := by
    field_simp
    ring
  rw [hbase]
  simpa [qPochhammerFin] using h
lemma shintaniF1_differentiable (tau : ℂ) (htau : 0 < tau.im) :
    Differentiable ℂ (fun z => shintaniF1 z tau) := by
  simpa only [shintaniF1] using qPochhammer_differentiable tau htau
lemma shintaniF2_differentiable (tau : ℂ) (htau : 0 < tau.im) :
    Differentiable ℂ (fun z => shintaniF2 z tau) := by
  have hinv := neg_one_div_im_pos tau htau
  unfold shintaniF2
  exact (qPochhammer_differentiable (-1 / tau) hinv).comp (by fun_prop)
lemma shintaniF1_eq_zero_iff (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniF1 z tau = 0 ↔
      ∃ n : ℕ, ∃ k : ℤ, z = k - n * tau := by
  simpa only [shintaniF1] using qPochhammer_eq_zero_iff z tau htau
lemma shintaniF2_eq_zero_iff (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniF2 z tau = 0 ↔
      ∃ n : ℕ, ∃ k : ℤ, z = (n + 1 : ℕ) + k * tau := by
  have hinv := neg_one_div_im_pos tau htau
  have htau0 : tau ≠ 0 := fun hzero => by simp [hzero] at htau
  rw [shintaniF2, qPochhammer_eq_zero_iff _ _ hinv]
  constructor
  · rintro ⟨n, k, h⟩
    refine ⟨n, k, ?_⟩
    field_simp [htau0] at h
    push_cast at h ⊢
    linear_combination h
  · rintro ⟨n, k, h⟩
    refine ⟨n, k, ?_⟩
    subst z
    field_simp [htau0]
    push_cast
    ring
lemma shintaniF1_ne_zero_of_not_mem_lattice (z tau : ℂ) (htau : 0 < tau.im)
    (hz : ∀ m n : ℤ, z ≠ m + n * tau) : shintaniF1 z tau ≠ 0 := by
  intro hzero
  obtain ⟨n, k, hk⟩ := (shintaniF1_eq_zero_iff z tau htau).mp hzero
  apply hz k (-n)
  simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_eq_add_neg] using hk
lemma shintaniF2_ne_zero_of_not_mem_lattice (z tau : ℂ) (htau : 0 < tau.im)
    (hz : ∀ m n : ℤ, z ≠ m + n * tau) : shintaniF2 z tau ≠ 0 := by
  intro hzero
  obtain ⟨n, k, hk⟩ := (shintaniF2_eq_zero_iff z tau htau).mp hzero
  exact hz (n + 1) k (by exact_mod_cast hk)
lemma shintaniF1_zero (tau : ℂ) :
    shintaniF1 0 tau = 0 := by
  simpa only [shintaniF1] using qPochhammer_zero tau
lemma shintaniF2_zero_ne_zero (tau : ℂ) (htau : 0 < tau.im) :
    shintaniF2 0 tau ≠ 0 := by
  rw [ne_eq, shintaniF2_eq_zero_iff 0 tau htau, not_exists]
  intro n
  rw [not_exists]
  intro k h
  have him := congrArg Complex.im h
  simp only [Complex.natCast_im, Complex.add_im, zero_add, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
  have hk : k = 0 := by
    have hkR : (k : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_right htau.ne'
    exact_mod_cast hkR
  subst k
  have hre := congrArg Complex.re h
  norm_num [Complex.mul_re] at hre
  have hnpos : (0 : ℝ) < n + 1 := by positivity
  linarith
lemma shintaniF1_hasDerivAt_zero (tau : ℂ) (htau : 0 < tau.im) :
    HasDerivAt (fun z => shintaniF1 z tau)
      (-2 * π * I * shintaniF1 tau tau) 0 := by
  simpa only [shintaniF1] using qPochhammer_hasDerivAt_zero tau htau
lemma shintaniF1_deriv_ne_zero_of_eq_zero (z tau : ℂ) (htau : 0 < tau.im)
    (hz : shintaniF1 z tau = 0) : deriv (fun w => shintaniF1 w tau) z ≠ 0 := by
  simpa only [shintaniF1] using qPochhammer_deriv_ne_zero_of_eq_zero z tau htau hz
end SIC
end
end

section
noncomputable section
open Complex Real Set
namespace SIC
set_option maxHeartbeats 1000000 in
lemma eta_eq_exp_mul_shintaniF1 (tau : ℂ) :
    ModularForm.eta tau =
      Complex.exp (π * I * tau / 12) * shintaniF1 tau tau := by
  unfold ModularForm.eta shintaniF1 qPochhammer
  congr 1
  · simp [Function.Periodic.qParam]
    congr 1
    ring
  · apply tprod_congr
    intro n
    rw [ModularForm.eta_q_eq_cexp]
    congr 2
    ring
theorem qPochhammer_self_div_eq_eta (τ σ : ℂ) :
    qPochhammer τ τ / qPochhammer σ σ =
      Complex.exp (π * I * (σ - τ) / 12) * (ModularForm.eta τ / ModularForm.eta σ) := by
  rw [eta_eq_exp_mul_shintaniF1 τ, eta_eq_exp_mul_shintaniF1 σ]
  rw [show π * I * (σ - τ) / 12 = π * I * σ / 12 - π * I * τ / 12 by ring,
    Complex.exp_sub]
  change qPochhammer τ τ / qPochhammer σ σ =
    (Complex.exp (π * I * σ / 12) / Complex.exp (π * I * τ / 12)) *
      ((Complex.exp (π * I * τ / 12) * qPochhammer τ τ) /
        (Complex.exp (π * I * σ / 12) * qPochhammer σ σ))
  have hτ : Complex.exp (π * I * τ / 12) ≠ 0 := Complex.exp_ne_zero _
  have hσ : Complex.exp (π * I * σ / 12) ≠ 0 := Complex.exp_ne_zero _
  symm
  calc
    _ = (Complex.exp (π * I * τ / 12) * Complex.exp (π * I * σ / 12) *
          qPochhammer τ τ) /
        (Complex.exp (π * I * τ / 12) * Complex.exp (π * I * σ / 12) *
          qPochhammer σ σ) := by
          rw [div_mul_div_comm]
          congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (mul_ne_zero hτ hσ)
set_option maxHeartbeats 1000000 in
lemma eta_neg_inv_eq_exp_mul_shintaniF2 (tau : ℂ) :
    ModularForm.eta (-1 / tau) =
      Complex.exp (-π * I / (12 * tau)) * shintaniF2 0 tau := by
  unfold ModularForm.eta shintaniF2 qPochhammer
  congr 1
  · simp [Function.Periodic.qParam]
    congr 1
    ring
  · apply tprod_congr
    intro n
    rw [ModularForm.eta_q_eq_cexp]
    congr 2
    ring
lemma shintaniEtaProductTransform (tau : ℂ) (htau : 0 < tau.im) :
    Complex.exp (-π * I / (12 * tau)) * shintaniF2 0 tau =
      (Complex.sqrt I)⁻¹ * Complex.sqrt tau *
        (Complex.exp (π * I * tau / 12) * shintaniF1 tau tau) := by
  rw [← eta_neg_inv_eq_exp_mul_shintaniF2]
  rw [show ModularForm.eta (-1 / tau) =
      (Complex.sqrt I)⁻¹ * Complex.sqrt tau * ModularForm.eta tau by
    simpa [Function.comp_apply, mul_assoc] using ModularForm.eta_comp_eq_csqrt_I_inv htau]
  rw [eta_eq_exp_mul_shintaniF1]
noncomputable def shintaniDoubleSineProductPhase (z tau : ℂ) : ℂ :=
  π * I / 2 * (z ^ 2 / tau - (1 + tau⁻¹) * z)
noncomputable def shintaniFTilde (z tau : ℂ) : ℂ :=
  (shintaniF1 z tau / shintaniF2 z tau) *
    Complex.exp (shintaniDoubleSineProductPhase z tau)
lemma tendsto_shintaniF1_div (tau : ℂ) (htau : 0 < tau.im) :
    Filter.Tendsto (fun z : ℂ => shintaniF1 z tau / z)
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ)
      (nhds (-2 * π * I * shintaniF1 tau tau)) := by
  have h := (shintaniF1_hasDerivAt_zero tau htau).tendsto_slope_zero
  simpa only [zero_add, shintaniF1_zero tau, sub_zero, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using h
lemma tendsto_shintaniFTilde_div (tau : ℂ) (htau : 0 < tau.im) :
    Filter.Tendsto (fun z : ℂ => shintaniFTilde z tau / z)
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ)
      (nhds
        (-2 * π * I * shintaniF1 tau tau /
          shintaniF2 0 tau)) := by
  have hF1 := tendsto_shintaniF1_div tau htau
  have hF2 : Filter.Tendsto (fun z : ℂ => shintaniF2 z tau)
      (nhds 0) (nhds (shintaniF2 0 tau)) :=
    (shintaniF2_differentiable tau htau).continuous.tendsto 0
  have hF2inv : Filter.Tendsto (fun z : ℂ => (shintaniF2 z tau)⁻¹)
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ) (nhds (shintaniF2 0 tau)⁻¹) :=
    (hF2.inv₀ (shintaniF2_zero_ne_zero tau htau)).mono_left inf_le_left
  have hphaseNhds : Filter.Tendsto
      (fun z : ℂ => Complex.exp (shintaniDoubleSineProductPhase z tau))
      (nhds 0) (nhds (Complex.exp (shintaniDoubleSineProductPhase 0 tau))) :=
    (by
      unfold shintaniDoubleSineProductPhase
      fun_prop : ContinuousAt
        (fun z : ℂ => Complex.exp (shintaniDoubleSineProductPhase z tau)) 0)
  have hphase : Filter.Tendsto
      (fun z : ℂ => Complex.exp (shintaniDoubleSineProductPhase z tau))
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ) (nhds 1) := by
    change Filter.Tendsto
      (fun z : ℂ => Complex.exp (shintaniDoubleSineProductPhase z tau))
      (nhds 0 ⊓ Filter.principal ({0} : Set ℂ)ᶜ) (nhds 1)
    simpa [shintaniDoubleSineProductPhase] using hphaseNhds.mono_left inf_le_left
  have hproduct := (hF1.mul hF2inv).mul hphase
  convert hproduct using 1
  · funext z
    unfold shintaniFTilde
    simp only [div_eq_mul_inv]
    ring
  · simp only [mul_one, div_eq_mul_inv]
noncomputable def shintaniDoubleSineProduct (z tau : ℂ) : ℂ :=
  Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
    (shintaniF1 z tau / shintaniF2 z tau) *
  Complex.exp (shintaniDoubleSineProductPhase z tau)
lemma sqrt_I_ne_zero : Complex.sqrt I ≠ 0 := by
  rw [Complex.sqrt, Complex.cpow_ne_zero_iff]
  exact Or.inl I_ne_zero
private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  unfold Complex.sqrt
  change (z ^ ((2 : ℂ)⁻¹)) ^ (2 : ℕ) = z
  exact Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)
lemma shintaniDoubleSineProduct_limitConstant (tau : ℂ) (htau : 0 < tau.im) :
    Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
        (-2 * π * I * shintaniF1 tau tau / shintaniF2 0 tau) =
      2 * π / Complex.sqrt tau := by
  have htau0 : tau ≠ 0 := fun hzero => by simp [hzero] at htau
  have hI0 : Complex.sqrt I ≠ 0 := sqrt_I_ne_zero
  have htauSqrt0 : Complex.sqrt tau ≠ 0 := by
    rw [Complex.sqrt, Complex.cpow_ne_zero_iff]
    exact Or.inl htau0
  have hF2 := shintaniF2_zero_ne_zero tau htau
  have hEta := shintaniEtaProductTransform tau htau
  have hExp :
      Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
          Complex.exp (-π * I / (12 * tau)) =
        Complex.exp (π * I * tau / 12) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hperiods :
      Complex.sqrt tau * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
          shintaniF1 tau tau =
        Complex.sqrt I * shintaniF2 0 tau := by
    rw [← hExp] at hEta
    have hmul := congrArg (fun w : ℂ => Complex.sqrt I * w) hEta
    have hcancel :
        Complex.exp (-π * I / (12 * tau)) *
            (Complex.sqrt I * shintaniF2 0 tau) =
          Complex.exp (-π * I / (12 * tau)) *
            (Complex.sqrt tau * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
              shintaniF1 tau tau) := by
      calc
        _ = Complex.sqrt I *
            (Complex.exp (-π * I / (12 * tau)) * shintaniF2 0 tau) := by ring
        _ = Complex.sqrt I *
            ((Complex.sqrt I)⁻¹ * Complex.sqrt tau *
              ((Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
                  Complex.exp (-π * I / (12 * tau))) *
                shintaniF1 tau tau)) := hmul
        _ = _ := by field_simp
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) hcancel).symm
  apply (eq_div_iff htauSqrt0).2
  calc
    Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
          (-2 * π * I * shintaniF1 tau tau / shintaniF2 0 tau) *
        Complex.sqrt tau =
      (-2 * π * I) * Complex.sqrt I *
        (Complex.sqrt tau * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
          shintaniF1 tau tau) / shintaniF2 0 tau := by ring
    _ = (-2 * π * I) * Complex.sqrt I *
        (Complex.sqrt I * shintaniF2 0 tau) / shintaniF2 0 tau := by
      rw [hperiods]
    _ = (-2 * π * I) * (Complex.sqrt I * Complex.sqrt I) := by
      field_simp
    _ = (-2 * π * I) * I := by
      rw [show Complex.sqrt I * Complex.sqrt I = I by
        simpa only [pow_two] using complex_sqrt_sq I]
    _ = 2 * π := by
      rw [show (-2 * π * I) * I = (-2 * π) * (I * I) by ring,
        Complex.I_mul_I]
      ring
lemma tendsto_shintaniDoubleSineProduct_div (tau : ℂ) (htau : 0 < tau.im) :
    Filter.Tendsto (fun z : ℂ => shintaniDoubleSineProduct z tau / z)
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ) (nhds (2 * π / Complex.sqrt tau)) := by
  have h : Filter.Tendsto
      (fun z : ℂ =>
        (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹))) *
          (shintaniFTilde z tau / z))
      (nhdsWithin 0 ({0} : Set ℂ)ᶜ)
      (nhds
        ((Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹))) *
          (-2 * π * I * shintaniF1 tau tau / shintaniF2 0 tau))) :=
    tendsto_const_nhds.mul (tendsto_shintaniFTilde_div tau htau)
  convert h using 1
  · funext z
    unfold shintaniDoubleSineProduct shintaniFTilde
    simp only [div_eq_mul_inv]
    ring
  · rw [shintaniDoubleSineProduct_limitConstant tau htau]
noncomputable def sigmaSKoppExpArg (z tau : ℂ) : ℂ :=
  faddeevSExpArg (z - 1) tau
lemma sigmaSKoppExpArg_eq (z tau : ℂ) (htau : tau ≠ 0) :
    sigmaSKoppExpArg z tau =
      2 * π * I * ((tau - 3 + tau⁻¹) / 24 + ((tau - z) * (1 - z)) / (4 * tau)) :=
  faddeevSExpArg_sub_one z tau htau
lemma sigmaSKoppExpArg_add_shift (z tau : ℂ) (htau : tau ≠ 0) :
    sigmaSKoppExpArg z tau + π * I * (z / tau) + (-π / 2 * I) =
      faddeevSExpArg z tau := by
  have h := faddeevSExpArg_add_one (z - 1) tau htau
  rw [show z - 1 + 1 = z by ring] at h
  unfold sigmaSKoppExpArg
  linear_combination -h
private lemma sqrt_I_eq_exp_pi_div_four_mul_I :
    Complex.sqrt I = Complex.exp (π / 4 * I) := by
  rw [Complex.sqrt_I, Complex.exp_mul_I]
  rw [show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  rw [Real.sqrt_inv]
  have hsqrtR : Real.sqrt 2 ≠ 0 := by positivity
  push_cast
  field_simp [hsqrtR]
  have hsqrtC : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
  rw [hsqrtC]
  ring
private lemma sigmaSKoppExpArg_eq_shintaniDoubleSineProductPhase (z tau : ℂ)
    (htau : tau ≠ 0) :
    sigmaSKoppExpArg z tau =
      π / 4 * I + π * I / 12 * (tau + tau⁻¹) +
        shintaniDoubleSineProductPhase z tau := by
  rw [sigmaSKoppExpArg_eq z tau htau]
  unfold shintaniDoubleSineProductPhase
  field_simp
  ring
lemma shintaniDoubleSineProduct_eq_exp_sigmaSKoppExpArg
    (z tau : ℂ) (htau : tau ≠ 0) :
    shintaniDoubleSineProduct z tau =
      Complex.exp (sigmaSKoppExpArg z tau) *
        (shintaniF1 z tau / shintaniF2 z tau) := by
  unfold shintaniDoubleSineProduct
  rw [sqrt_I_eq_exp_pi_div_four_mul_I]
  rw [show
      Complex.exp (π / 4 * I) * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
          (shintaniF1 z tau / shintaniF2 z tau) *
          Complex.exp (shintaniDoubleSineProductPhase z tau) =
        (Complex.exp (π / 4 * I) * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
          Complex.exp (shintaniDoubleSineProductPhase z tau)) *
          (shintaniF1 z tau / shintaniF2 z tau) by ring]
  rw [← Complex.exp_add, ← Complex.exp_add,
    ← sigmaSKoppExpArg_eq_shintaniDoubleSineProductPhase z tau htau]
private lemma sigmaSKoppExpArg_add_one (z tau : ℂ) (htau : tau ≠ 0) :
    sigmaSKoppExpArg (z + 1) tau =
      sigmaSKoppExpArg z tau + π * I * (z / tau - 1 / 2) := by
  have h := faddeevSExpArg_add_one (z - 1) tau htau
  unfold sigmaSKoppExpArg
  rw [show z + 1 - 1 = z - 1 + 1 by ring]
  linear_combination h
lemma shintaniDoubleSineProduct_add_one (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniDoubleSineProduct (z + 1) tau =
      shintaniDoubleSineProduct z tau /
        (2 * Complex.sin (π * z / tau)) := by
  have htau0 : tau ≠ 0 := fun hzero => by simp [hzero] at htau
  rw [shintaniDoubleSineProduct_eq_exp_sigmaSKoppExpArg (z + 1) tau htau0,
    shintaniDoubleSineProduct_eq_exp_sigmaSKoppExpArg z tau htau0,
    shintaniF1_add_one z tau,
    shintaniF2_add_one z tau htau,
    sigmaSKoppExpArg_add_one z tau htau0, Complex.exp_add]
  rw [show π * I * (z / tau - 1 / 2) =
      π * I * (z / tau) - π / 2 * I by ring,
    one_sub_exp_two_pi_I_eq_two_exp_shift (z / tau),
    show π * (z / tau) = π * z / tau by ring]
  by_cases hs : Complex.sin (π * z / tau) = 0
  · simp [hs]
  by_cases hf : shintaniF2 z tau = 0
  · simp [hf]
  field_simp [Complex.exp_ne_zero, hs, hf]
end SIC
end
end

section
noncomputable section
open Complex Real Filter Topology
namespace SIC
private def shintaniGammaSide (z tau : ℂ) : ℂ :=
  barnesDoubleGammaInv z 1 tau * shintaniF2 z tau
private def shintaniProductSide (z tau : ℂ) : ℂ :=
  barnesDoubleGammaInv (1 + tau - z) 1 tau *
    (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)) * shintaniF1 z tau *
      Complex.exp (shintaniDoubleSineProductPhase z tau))
private lemma shintaniGammaSide_differentiable (tau : ℂ) (htau : 0 < tau.im) :
    Differentiable ℂ (fun z => shintaniGammaSide z tau) := by
  exact (differentiable_barnesDoubleGammaInv tau (Or.inr htau.ne')).mul
    (shintaniF2_differentiable tau htau)
private lemma shintaniProductSide_differentiable (tau : ℂ) (htau : 0 < tau.im) :
    Differentiable ℂ (fun z => shintaniProductSide z tau) := by
  unfold shintaniProductSide
  apply Differentiable.mul
  · exact (differentiable_barnesDoubleGammaInv tau
      (Or.inr htau.ne')).comp (by fun_prop)
  · apply Differentiable.mul
    · exact ((differentiable_const (c :=
        Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)))).mul
          (shintaniF1_differentiable tau htau))
    · unfold shintaniDoubleSineProductPhase
      fun_prop
private lemma exists_pos_lattice_of_reflected_gamma_eq_zero (z tau : ℂ)
    (htau : 0 < tau.im) (hz : barnesDoubleGammaInv (1 + tau - z) 1 tau = 0) :
    ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * tau ∧ 1 ≤ m ∧ 1 ≤ n := by
  rcases (barnesDoubleGammaInv_eq_zero_iff
    (1 + tau - z) tau (Or.inr htau.ne')).mp hz with h | ⟨p, h⟩
  · refine ⟨1, 1, ?_, by omega, by omega⟩
    linear_combination -h
  · refine ⟨(p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1, ?_, by omega, by omega⟩
    unfold barnesDoubleGammaLatticePoint at h
    push_cast at h ⊢
    linear_combination -h
private lemma shintaniF2_eq_zero_of_one_le (tau : ℂ) (htau : 0 < tau.im) (m n : ℤ)
    (hm : 1 ≤ m) : shintaniF2 ((m : ℂ) + (n : ℂ) * tau) tau = 0 := by
  rw [shintaniF2_eq_zero_iff _ tau htau]
  let a := (m - 1).toNat
  have ha : (a : ℤ) + 1 = m := by
    dsimp [a]
    omega
  refine ⟨a, n, ?_⟩
  exact_mod_cast (congrArg (fun k : ℤ => (k : ℂ) + (n : ℂ) * tau) ha).symm
private lemma barnesDoubleGammaInv_eq_zero_of_nonpos (tau : ℂ) (htau : 0 < tau.im)
    (m n : ℤ) (hm : m ≤ 0) (hn : n ≤ 0) :
    barnesDoubleGammaInv ((m : ℂ) + (n : ℂ) * tau) 1 tau = 0 := by
  let a := (-m).toNat
  let b := (-n).toNat
  have ha : (a : ℤ) = -m := by
    dsimp [a]
    omega
  have hb : (b : ℤ) = -n := by
    dsimp [b]
    omega
  by_cases hab : (a, b) = (0, 0)
  · have ham : m = 0 := by have := congrArg Prod.fst hab; dsimp at this; omega
    have hbn : n = 0 := by have := congrArg Prod.snd hab; dsimp at this; omega
    simp [ham, hbn]
  · rw [barnesDoubleGammaInv_eq_zero_iff _ tau (Or.inr htau.ne')]
    right
    refine ⟨⟨(a, b), hab⟩, ?_⟩
    unfold barnesDoubleGammaLatticePoint
    push_cast
    rw [show (a : ℂ) = -(m : ℂ) by exact_mod_cast ha,
      show (b : ℂ) = -(n : ℂ) by exact_mod_cast hb]
    ring
private lemma shintaniProductSide_eq_zero_iff (z tau : ℂ) :
    shintaniProductSide z tau = 0 ↔
      barnesDoubleGammaInv (1 + tau - z) 1 tau = 0 ∨ shintaniF1 z tau = 0 := by
  simp only [shintaniProductSide, mul_eq_zero, sqrt_I_ne_zero, Complex.exp_ne_zero, false_or,
    or_false]
private lemma isPeriodLatticePoint_of_productSide_eq_zero (z tau : ℂ) (htau : 0 < tau.im)
    (hz : shintaniProductSide z tau = 0) : IsPeriodLatticePoint tau z := by
  have hz' := (shintaniProductSide_eq_zero_iff z tau).mp hz
  rcases hz' with hgamma | hf₁
  · obtain ⟨m, n, hmn, -, -⟩ :=
      exists_pos_lattice_of_reflected_gamma_eq_zero z tau htau hgamma
    exact ⟨m, n, hmn⟩
  · obtain ⟨n, k, hk⟩ := (shintaniF1_eq_zero_iff z tau htau).mp hf₁
    refine ⟨k, -(n : ℤ), ?_⟩
    simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_eq_add_neg] using hk
private lemma shintaniProductSide_ne_zero (z tau : ℂ) (htau : 0 < tau.im)
    (hz : ¬ IsPeriodLatticePoint tau z) : shintaniProductSide z tau ≠ 0 :=
  fun h => hz (isPeriodLatticePoint_of_productSide_eq_zero z tau htau h)
private lemma gammaSide_eq_zero_of_productSide_eq_zero (z tau : ℂ)
    (htau : 0 < tau.im) (hz : shintaniProductSide z tau = 0) : shintaniGammaSide z tau = 0 := by
  have hz' := (shintaniProductSide_eq_zero_iff z tau).mp hz
  unfold shintaniGammaSide
  rcases hz' with hgamma | hf₁
  · obtain ⟨m, n, rfl, hm, -⟩ :=
      exists_pos_lattice_of_reflected_gamma_eq_zero z tau htau hgamma
    rw [shintaniF2_eq_zero_of_one_le tau htau m n hm, mul_zero]
  · obtain ⟨a, k, rfl⟩ := (shintaniF1_eq_zero_iff z tau htau).mp hf₁
    have hform : (k : ℂ) - (a : ℂ) * tau =
        (k : ℂ) + ((-(a : ℤ) : ℤ) : ℂ) * tau := by
      push_cast
      ring
    rw [hform]
    by_cases hk : 1 ≤ k
    · rw [shintaniF2_eq_zero_of_one_le tau htau k (-(a : ℤ)) hk, mul_zero]
    · have hk0 : k ≤ 0 := by omega
      rw [barnesDoubleGammaInv_eq_zero_of_nonpos tau htau k (-(a : ℤ)) hk0 (by omega),
        zero_mul]
private lemma reflected_gamma_ne_zero_of_shintaniF1_eq_zero (z tau : ℂ)
    (htau : 0 < tau.im) (hf₁ : shintaniF1 z tau = 0) :
    barnesDoubleGammaInv (1 + tau - z) 1 tau ≠ 0 := by
  intro hgamma
  obtain ⟨m, n, hmn, -, hn⟩ :=
    exists_pos_lattice_of_reflected_gamma_eq_zero z tau htau hgamma
  obtain ⟨a, k, hk⟩ := (shintaniF1_eq_zero_iff z tau htau).mp hf₁
  have hk' : z = (k : ℂ) + ((-(a : ℤ) : ℤ) : ℂ) * tau := by
    simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_eq_add_neg] using hk
  have hcoords := (intCast_add_intCast_mul_eq_iff tau htau.ne' m n k (-(a : ℤ))).mp
    (hmn.symm.trans hk')
  omega
private lemma shintaniF1_ne_zero_of_reflected_gamma_eq_zero (z tau : ℂ)
    (htau : 0 < tau.im) (hgamma : barnesDoubleGammaInv (1 + tau - z) 1 tau = 0) :
    shintaniF1 z tau ≠ 0 := by
  intro hf₁
  exact reflected_gamma_ne_zero_of_shintaniF1_eq_zero z tau htau hf₁ hgamma
private lemma deriv_reflected_gamma_ne_zero (z tau : ℂ) (htau : 0 < tau.im)
    (hz : barnesDoubleGammaInv (1 + tau - z) 1 tau = 0) :
    deriv (fun w => barnesDoubleGammaInv (1 + tau - w) 1 tau) z ≠ 0 := by
  have houter : deriv (fun w => barnesDoubleGammaInv w 1 tau) (1 + tau - z) ≠ 0 := by
    rcases (barnesDoubleGammaInv_eq_zero_iff
      (1 + tau - z) tau (Or.inr htau.ne')).mp hz with h | ⟨p, hp⟩
    · rw [h, deriv_barnesDoubleGammaInv_zero tau (Or.inr htau.ne')]
      exact one_ne_zero
    · rw [hp]
      exact deriv_barnesDoubleGammaInv_neg_ne_zero tau
        (Or.inr htau.ne') (barnesDoubleGammaLatticePoint_one_injective tau htau) p
  change deriv ((fun u : ℂ => barnesDoubleGammaInv u 1 tau) ∘
    (fun w : ℂ => 1 + tau - w)) z ≠ 0
  rw [deriv_comp z (differentiable_barnesDoubleGammaInv tau
    (Or.inr htau.ne') (1 + tau - z)) (by fun_prop)]
  rw [deriv_const_sub]
  simpa using houter
private lemma deriv_shintaniProductSide_ne_zero (z tau : ℂ) (htau : 0 < tau.im)
    (hz : shintaniProductSide z tau = 0) :
    deriv (fun w => shintaniProductSide w tau) z ≠ 0 := by
  have hsqrt : Complex.sqrt I ≠ 0 := sqrt_I_ne_zero
  have hA : DifferentiableAt ℂ
      (fun w => barnesDoubleGammaInv (1 + tau - w) 1 tau) z :=
    ((differentiable_barnesDoubleGammaInv tau
      (Or.inr htau.ne')) (1 + tau - z)).comp z (by fun_prop)
  have hF : DifferentiableAt ℂ (fun w => shintaniF1 w tau) z :=
    shintaniF1_differentiable tau htau z
  have hE : DifferentiableAt ℂ
      (fun w => Complex.exp (shintaniDoubleSineProductPhase w tau)) z := by
    unfold shintaniDoubleSineProductPhase
    fun_prop
  let C := Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹))
  have hB : DifferentiableAt ℂ
      (fun w => C * shintaniF1 w tau *
        Complex.exp (shintaniDoubleSineProductPhase w tau)) z :=
    (hF.const_mul C).mul hE
  have hC : C ≠ 0 := mul_ne_zero hsqrt (Complex.exp_ne_zero _)
  have hz' := (shintaniProductSide_eq_zero_iff z tau).mp hz
  unfold shintaniProductSide
  rw [deriv_fun_mul hA hB]
  rcases hz' with hgamma | hf₁
  · rw [hgamma, zero_mul, add_zero]
    exact mul_ne_zero (deriv_reflected_gamma_ne_zero z tau htau hgamma)
      (mul_ne_zero (mul_ne_zero hC
        (shintaniF1_ne_zero_of_reflected_gamma_eq_zero z tau htau hgamma))
        (Complex.exp_ne_zero _))
  · have hgamma := reflected_gamma_ne_zero_of_shintaniF1_eq_zero z tau htau hf₁
    have hBderiv : deriv (fun w => C * shintaniF1 w tau *
        Complex.exp (shintaniDoubleSineProductPhase w tau)) z =
        C * deriv (fun w => shintaniF1 w tau) z *
          Complex.exp (shintaniDoubleSineProductPhase z tau) := by
      rw [deriv_fun_mul (hF.const_mul C) hE, deriv_const_mul C hF, hf₁]
      ring
    simp only [hf₁, mul_zero, zero_mul]
    rw [hBderiv]
    simpa only [zero_add] using mul_ne_zero hgamma (mul_ne_zero (mul_ne_zero hC
      (shintaniF1_deriv_ne_zero_of_eq_zero z tau htau hf₁)) (Complex.exp_ne_zero _))
private lemma shintani_phase_add_one (z tau : ℂ) (htau : 0 < tau.im) :
    (1 - Complex.exp (2 * π * I * (z / tau))) *
        Complex.exp (shintaniDoubleSineProductPhase z tau) =
      2 * Complex.sin (π * z / tau) *
        Complex.exp (shintaniDoubleSineProductPhase (z + 1) tau) := by
  have htau0 : tau ≠ 0 := fun h => by simp [h] at htau
  have hphase : shintaniDoubleSineProductPhase (z + 1) tau =
      shintaniDoubleSineProductPhase z tau + π * I * (z / tau) - π / 2 * I := by
    unfold shintaniDoubleSineProductPhase
    field_simp
    ring
  rw [one_sub_exp_two_pi_I_eq_two_exp_shift, hphase]
  rw [show shintaniDoubleSineProductPhase z tau + π * I * (z / tau) - π / 2 * I =
      shintaniDoubleSineProductPhase z tau + (π * I * (z / tau) - π / 2 * I) by ring,
    Complex.exp_add]
  rw [show π * (z / tau) = π * z / tau by ring]
  ring
private lemma shintani_phase_add_tau (z tau : ℂ) (htau : 0 < tau.im) :
    (1 - Complex.exp (2 * π * I * z)) *
        Complex.exp (shintaniDoubleSineProductPhase z tau) =
      2 * Complex.sin (π * z) *
        Complex.exp (shintaniDoubleSineProductPhase (z + tau) tau) := by
  have htau0 : tau ≠ 0 := fun h => by simp [h] at htau
  have hphase : shintaniDoubleSineProductPhase (z + tau) tau =
      shintaniDoubleSineProductPhase z tau + π * I * z - π / 2 * I := by
    unfold shintaniDoubleSineProductPhase
    field_simp
    ring
  rw [one_sub_exp_two_pi_I_eq_two_exp_shift, hphase]
  rw [show shintaniDoubleSineProductPhase z tau + π * I * z - π / 2 * I =
      shintaniDoubleSineProductPhase z tau + (π * I * z - π / 2 * I) by ring,
    Complex.exp_add]
  ring
private lemma shintaniGammaSide_add_one_mul (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniGammaSide (z + 1) tau * shintaniProductSide z tau =
      shintaniGammaSide z tau * shintaniProductSide (z + 1) tau := by
  have hgamma := barnesDoubleGammaInv_reflect_add_one z tau (Or.inr htau.ne')
  have hphase := shintani_phase_add_one z tau htau
  unfold shintaniGammaSide shintaniProductSide
  rw [shintaniF2_add_one z tau htau, shintaniF1_add_one z tau,
    show 1 + tau - (z + 1) = tau - z by ring]
  calc
    _ = (barnesDoubleGammaInv (z + 1) 1 tau *
          barnesDoubleGammaInv (1 + tau - z) 1 tau) *
        (shintaniF2 z tau *
          (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹))) *
          shintaniF1 z tau *
          ((1 - Complex.exp (2 * π * I * (z / tau))) *
            Complex.exp (shintaniDoubleSineProductPhase z tau))) := by ring
    _ = (barnesDoubleGammaInv (z + 1) 1 tau *
          barnesDoubleGammaInv (1 + tau - z) 1 tau *
          (2 * Complex.sin (π * z / tau))) *
        (shintaniF2 z tau *
          (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹))) *
          shintaniF1 z tau *
          Complex.exp (shintaniDoubleSineProductPhase (z + 1) tau)) := by
      rw [hphase]
      ring
    _ = _ := by
      rw [hgamma]
      ring
private lemma shintaniGammaSide_add_tau_mul (z tau : ℂ) (htau : 0 < tau.im) :
    shintaniGammaSide (z + tau) tau * shintaniProductSide z tau =
      shintaniGammaSide z tau * shintaniProductSide (z + tau) tau := by
  have hgamma := barnesDoubleGammaInv_reflect_add_tau z tau (Or.inr htau.ne')
  have hphase := shintani_phase_add_tau z tau htau
  have hf₁ := shintaniF1_add_tau z tau htau
  unfold shintaniGammaSide shintaniProductSide
  rw [shintaniF2_add_tau z tau htau,
    show 1 + tau - (z + tau) = 1 - z by ring]
  rw [← hf₁]
  calc
    _ = (barnesDoubleGammaInv (z + tau) 1 tau *
          barnesDoubleGammaInv (1 + tau - z) 1 tau) *
        (shintaniF2 z tau *
          (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹))) *
          shintaniF1 (z + tau) tau *
          ((1 - Complex.exp (2 * π * I * z)) *
            Complex.exp (shintaniDoubleSineProductPhase z tau))) := by ring
    _ = (barnesDoubleGammaInv (z + tau) 1 tau *
          barnesDoubleGammaInv (1 + tau - z) 1 tau *
          (2 * Complex.sin (π * z))) *
        (shintaniF2 z tau *
          (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹))) *
          shintaniF1 (z + tau) tau *
          Complex.exp (shintaniDoubleSineProductPhase (z + tau) tau)) := by
      rw [hphase]
      ring
    _ = _ := by
      rw [hgamma]
      ring
private def shintaniQuotient (tau : ℂ) : ℂ → ℂ :=
  removableQuotient (fun z => shintaniGammaSide z tau) (fun z => shintaniProductSide z tau)
    {z | shintaniProductSide z tau = 0}
private lemma shintaniQuotient_differentiable (tau : ℂ) (htau : 0 < tau.im) :
    Differentiable ℂ (shintaniQuotient tau) := by
  apply differentiable_removableQuotient
    (shintaniGammaSide_differentiable tau htau)
    (shintaniProductSide_differentiable tau htau)
  · intro z hz
    exact hz
  · intro z hz
    exact gammaSide_eq_zero_of_productSide_eq_zero z tau htau hz
  · intro z hz
    exact hz
  · intro z hz
    exact deriv_shintaniProductSide_ne_zero z tau htau hz
set_option maxHeartbeats 1000000 in
private lemma shintaniQuotient_periodic_one (tau : ℂ) (htau : 0 < tau.im) :
    Function.Periodic (shintaniQuotient tau) 1 := by
  apply periodic_of_forall_not_isPeriodLatticePoint tau htau.ne'
    (shintaniQuotient_differentiable tau htau).continuous
  intro z hz
  have hz1 : ¬ IsPeriodLatticePoint tau (z + 1) :=
    fun h => hz ((isPeriodLatticePoint_add_one_iff tau z).mp h)
  have hDz := shintaniProductSide_ne_zero z tau htau hz
  have hDz1 := shintaniProductSide_ne_zero (z + 1) tau htau hz1
  unfold shintaniQuotient
  rw [removableQuotient_of_not_mem _ _ (by exact hDz1),
    removableQuotient_of_not_mem _ _ (by exact hDz)]
  exact (div_eq_div_iff hDz1 hDz).2 (shintaniGammaSide_add_one_mul z tau htau)
set_option maxHeartbeats 1000000 in
private lemma shintaniQuotient_periodic_tau (tau : ℂ) (htau : 0 < tau.im) :
    Function.Periodic (shintaniQuotient tau) tau := by
  apply periodic_of_forall_not_isPeriodLatticePoint tau htau.ne'
    (shintaniQuotient_differentiable tau htau).continuous
  intro z hz
  have hzτ : ¬ IsPeriodLatticePoint tau (z + tau) :=
    fun h => hz ((isPeriodLatticePoint_add_tau_iff tau z).mp h)
  have hDz := shintaniProductSide_ne_zero z tau htau hz
  have hDzτ := shintaniProductSide_ne_zero (z + tau) tau htau hzτ
  unfold shintaniQuotient
  rw [removableQuotient_of_not_mem _ _ (by exact hDzτ),
    removableQuotient_of_not_mem _ _ (by exact hDz)]
  exact (div_eq_div_iff hDzτ hDz).2 (shintaniGammaSide_add_tau_mul z tau htau)
private lemma shintaniQuotient_zero (tau : ℂ) (htau : 0 < tau.im) :
    shintaniQuotient tau 0 = 1 := by
  have htau0 : tau ≠ 0 := fun h => by simp [h] at htau
  have hsqrtTau : Complex.sqrt tau ≠ 0 := by
    rw [Complex.sqrt, Complex.cpow_ne_zero_iff]
    exact Or.inl htau0
  have hlimit : 2 * (π : ℂ) / Complex.sqrt tau ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hsqrtTau
  have heq : shintaniQuotient tau =ᶠ[𝓝[≠] 0]
      (fun z => (shintaniDoubleSineGamma z tau / z) /
        (shintaniDoubleSineProduct z tau / z)) := by
    filter_upwards [eventually_not_isPeriodLatticePoint tau htau.ne' 0] with z hz
    have hz0 : z ≠ 0 := fun h => hz (h ▸ isPeriodLatticePoint_zero tau)
    have hlattice := (not_isPeriodLatticePoint_iff tau z).mp hz
    have hf₂ := shintaniF2_ne_zero_of_not_mem_lattice z tau htau hlattice
    have hD := shintaniProductSide_ne_zero z tau htau hz
    have hgamma : barnesDoubleGammaInv (1 + tau - z) 1 tau ≠ 0 :=
      fun h => hD ((shintaniProductSide_eq_zero_iff z tau).mpr (Or.inl h))
    unfold shintaniQuotient
    rw [removableQuotient_of_not_mem _ _ (by simpa using hD)]
    unfold shintaniGammaSide shintaniProductSide shintaniDoubleSineGamma
      barnesDoubleSineGamma shintaniDoubleSineProduct
    field_simp
  have hratio : Tendsto
      (fun z => (shintaniDoubleSineGamma z tau / z) /
        (shintaniDoubleSineProduct z tau / z))
      (𝓝[≠] 0) (𝓝 1) := by
    have hfun :
        (fun z => (shintaniDoubleSineGamma z tau / z) /
          (shintaniDoubleSineProduct z tau / z)) =
        (fun z => shintaniDoubleSineGamma z tau / z) /
          (fun z => shintaniDoubleSineProduct z tau / z) := by
      funext z
      simp
    rw [hfun]
    simpa only [div_self hlimit] using
      (tendsto_shintaniDoubleSineGamma_div tau htau).div
        (tendsto_shintaniDoubleSineProduct_div tau htau) hlimit
  have hpunctured : Tendsto (shintaniQuotient tau) (𝓝[≠] 0) (𝓝 1) :=
    hratio.congr' heq.symm
  have hcontinuous : Tendsto (shintaniQuotient tau) (𝓝[≠] 0)
      (𝓝 (shintaniQuotient tau 0)) :=
    (shintaniQuotient_differentiable tau htau).continuous.continuousAt.mono_left inf_le_left
  exact tendsto_nhds_unique hcontinuous hpunctured
private lemma shintaniQuotient_eq_one (tau : ℂ) (htau : 0 < tau.im) (z : ℂ) :
    shintaniQuotient tau z = 1 := by
  rw [apply_eq_apply_of_differentiable_of_periodic tau htau.ne'
    (shintaniQuotient_differentiable tau htau) (shintaniQuotient_periodic_one tau htau)
    (shintaniQuotient_periodic_tau tau htau) z 0, shintaniQuotient_zero tau htau]
theorem barnesDoubleGammaInv_mul_shintaniF2_eq (z tau : ℂ) (htau : 0 < tau.im) :
    barnesDoubleGammaInv z 1 tau * shintaniF2 z tau =
      barnesDoubleGammaInv (1 + tau - z) 1 tau *
        (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)) * shintaniF1 z tau *
          Complex.exp (shintaniDoubleSineProductPhase z tau)) := by
  have hmul := mul_removableQuotient
    (N := fun w => shintaniGammaSide w tau)
    (D := fun w => shintaniProductSide w tau)
    (Z := {w | shintaniProductSide w tau = 0})
    (fun w hw => hw)
    (fun w hw => gammaSide_eq_zero_of_productSide_eq_zero w tau htau hw)
    (fun _ hw => hw) z
  change shintaniProductSide z tau * shintaniQuotient tau z =
    shintaniGammaSide z tau at hmul
  rw [shintaniQuotient_eq_one tau htau z, mul_one] at hmul
  simpa only [shintaniGammaSide, shintaniProductSide] using hmul.symm
theorem shintaniDoubleSineGamma_eq_product (z tau : ℂ) (htau : 0 < tau.im)
    (hf₂ : shintaniF2 z tau ≠ 0) (hΓ : barnesDoubleGammaInv (1 + tau - z) 1 tau ≠ 0) :
    shintaniDoubleSineGamma z tau = shintaniDoubleSineProduct z tau := by
  unfold shintaniDoubleSineGamma barnesDoubleSineGamma shintaniDoubleSineProduct
  apply (div_eq_iff hΓ).2
  rw [show Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
        (shintaniF1 z tau / shintaniF2 z tau) *
        Complex.exp (shintaniDoubleSineProductPhase z tau) *
        barnesDoubleGammaInv (1 + tau - z) 1 tau =
      (barnesDoubleGammaInv (1 + tau - z) 1 tau *
        (Complex.sqrt I * Complex.exp (π * I / 12 * (tau + tau⁻¹)) *
          shintaniF1 z tau * Complex.exp (shintaniDoubleSineProductPhase z tau))) /
        shintaniF2 z tau by
      simp only [div_eq_mul_inv]
      ring]
  apply (eq_div_iff hf₂).2
  exact barnesDoubleGammaInv_mul_shintaniF2_eq z tau htau
theorem shintaniDoubleSineGamma_eq_product_of_forall_ne (z tau : ℂ)
    (htau : 0 < tau.im) (hz : ∀ m n : ℤ, z ≠ m + n * tau) :
    shintaniDoubleSineGamma z tau = shintaniDoubleSineProduct z tau := by
  have hlattice : ¬ IsPeriodLatticePoint tau z :=
    (not_isPeriodLatticePoint_iff tau z).mpr hz
  have hf₂ := shintaniF2_ne_zero_of_not_mem_lattice z tau htau hz
  have hD := shintaniProductSide_ne_zero z tau htau hlattice
  have hΓ : barnesDoubleGammaInv (1 + tau - z) 1 tau ≠ 0 :=
    fun h => hD ((shintaniProductSide_eq_zero_iff z tau).mpr (Or.inl h))
  exact shintaniDoubleSineGamma_eq_product z tau htau hf₂ hΓ
end SIC
end
end

section
noncomputable section
open Complex Real
open scoped Topology
open scoped MatrixGroups
namespace SIC
theorem tendsto_ofReal_add_I_div (τ : ℝ) :
    Filter.Tendsto (fun k : ℕ => (τ : ℂ) + I * (1 / ((k : ℂ) + 1))) Filter.atTop
      (nhds (τ : ℂ)) := by
  convert tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))) using 1
  all_goals simp
theorem im_ofReal_add_I_div_pos (τ : ℝ) (k : ℕ) : 0 < ((τ : ℂ) + I * (1 / ((k : ℂ) + 1))).im := by
  norm_num [Complex.div_im, Complex.normSq]
  positivity
noncomputable def sfJacobiCocycleUHP (M : (Matrix (Fin 2) (Fin 2) ℤ)) (z τ : ℂ) : ℂ := by
  classical
  let f := fun w => qPochhammer (w / fltDenominator M τ) (flt M τ) / qPochhammer w τ
  exact if qPochhammer z τ ≠ 0 then f z else toMeromorphicNFAt f z z
lemma sfJacobiCocycleUHP_eq_quotient (M : (Matrix (Fin 2) (Fin 2) ℤ)) (z τ : ℂ)
    (hden : qPochhammer z τ ≠ 0) :
    sfJacobiCocycleUHP M z τ =
      qPochhammer (z / fltDenominator M τ) (flt M τ) / qPochhammer z τ := by
  simp [sfJacobiCocycleUHP, hden]
private lemma meromorphicAt_sfJacobiQuotient (M : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im)
    (z : ℂ) : MeromorphicAt (fun w =>
      qPochhammer (w / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) / qPochhammer w τ) z := by
  have hnum := (qPochhammer_differentiable _ (flt_im_pos M hτ)).comp
    (show Differentiable ℂ (fun w => w / fltDenominator M τ) by fun_prop)
  exact (hnum.analyticAt z).meromorphicAt.div
    ((qPochhammer_differentiable τ hτ).analyticAt z).meromorphicAt
lemma sfJacobiCocycleUHP_eq_toMeromorphicNFAt (M : SL(2, ℤ)) (z τ : ℂ) (hτ : 0 < τ.im) :
    sfJacobiCocycleUHP M z τ = toMeromorphicNFAt (fun w =>
      qPochhammer (w / fltDenominator M τ) (flt M τ) / qPochhammer w τ) z z := by
  classical
  by_cases hden : qPochhammer z τ ≠ 0
  · rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hden]
    have hnum := (qPochhammer_differentiable _ (flt_im_pos M hτ)).comp
      (show Differentiable ℂ (fun w => w / fltDenominator M τ) by fun_prop)
    exact (congrFun (toMeromorphicNFAt_eq_self.mpr
      (((hnum.analyticAt z).div ((qPochhammer_differentiable τ hτ).analyticAt z)
        hden).meromorphicNFAt)) z).symm
  · simp [sfJacobiCocycleUHP, hden]
lemma sfJacobiCocycleUHP_eq_quotient_of_num_ne_zero (M : SL(2, ℤ)) (z τ : ℂ)
    (hτ : 0 < τ.im)
    (hnum : qPochhammer (z / fltDenominator M τ) (flt M τ) ≠ 0) :
    sfJacobiCocycleUHP M z τ =
      qPochhammer (z / fltDenominator M τ) (flt M τ) / qPochhammer z τ := by
  rw [sfJacobiCocycleUHP_eq_toMeromorphicNFAt M z τ hτ]
  have hn := (qPochhammer_differentiable _ (flt_im_pos M hτ)).comp
    (show Differentiable ℂ (fun w => w / fltDenominator M τ) by fun_prop)
  exact congrFun (toMeromorphicNFAt_eq_self.mpr (MeromorphicNFOn.div
    (hn.analyticAt z) ((qPochhammer_differentiable τ hτ).analyticAt z).meromorphicNFAt
    (Or.inr hnum))) z
lemma sfJacobiCocycleUHP_meromorphicNFAt (M : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) :
    MeromorphicNFAt (fun w => sfJacobiCocycleUHP M w τ) z := by
  let f := fun w => qPochhammer (w / fltDenominator M τ) (flt M τ) / qPochhammer w τ
  have hf : MeromorphicOn f Set.univ := fun w _ => meromorphicAt_sfJacobiQuotient M τ hτ w
  have heq : (fun w => sfJacobiCocycleUHP M w τ) = toMeromorphicNFOn f Set.univ := by
    funext w
    rw [sfJacobiCocycleUHP_eq_toMeromorphicNFAt M w τ hτ,
      toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ w)]
  rw [heq]
  exact meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
theorem sfJacobiCocycle_inv_mul_self (M : SL(2, ℤ)) (z τ : ℂ)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hA : qPochhammer (z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0)
    (hB : qPochhammer z τ ≠ 0) :
    sfJacobiCocycleUHP ((M⁻¹ : SL(2, ℤ)) :
          (Matrix (Fin 2) (Fin 2) ℤ))
        (z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
      sfJacobiCocycleUHP (M : (Matrix (Fin 2) (Fin 2) ℤ)) z τ = 1 := by
  have hflt := flt_inv_flt M τ hτ
  have hfltd := fltDenominator_inv_flt M τ hτ
  rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hA,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hB]
  rw [hflt, show z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = z from by
    rw [div_div, mul_comm, hfltd, div_one]]
  field_simp
theorem sfJacobiCocycle_mul_of_num_ne_zero (M M' : SL(2, ℤ)) (z τ : ℂ)
    (hτ : 0 < τ.im)
    (hnum : qPochhammer (z / fltDenominator (M * M' : SL(2, ℤ)) τ)
      (flt (M * M' : SL(2, ℤ)) τ) ≠ 0)
    (hmid : qPochhammer (z / fltDenominator M' τ) (flt M' τ) ≠ 0) :
    sfJacobiCocycleUHP (M * M' : SL(2, ℤ)) z τ =
      sfJacobiCocycleUHP M (z / fltDenominator M' τ) (flt M' τ) *
        sfJacobiCocycleUHP M' z τ := by
  have hden := fltDenominator_ne_zero_of_im_ne_zero M' hτ.ne'
  rw [sfJacobiCocycleUHP_eq_quotient_of_num_ne_zero _ _ _ hτ hnum,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hmid,
    sfJacobiCocycleUHP_eq_quotient_of_num_ne_zero _ _ _ hτ hmid]
  simp only [Matrix.SpecialLinearGroup.coe_mul, fltDenominator_mul _ _ _ hden,
    flt_mul _ _ _ hden, div_div]
  field_simp
theorem sfJacobiCocycle_T_zpow (k : ℤ) (z τ : ℂ) (hz : qPochhammer z τ ≠ 0) :
    sfJacobiCocycleUHP ((ModularGroup.T ^ k : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) z τ
      = 1 := by
  rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hz, fltDenominator_T_zpow, flt_T_zpow, div_one,
    qPochhammer_tau_add_intCast, div_self hz]
theorem sfJacobiCocycle_T_zpow_mul (k : ℤ) (N : SL(2, ℤ)) (z τ : ℂ) (hτ : 0 < τ.im) :
    sfJacobiCocycleUHP ((ModularGroup.T ^ k * N : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) z τ =
      sfJacobiCocycleUHP (N : (Matrix (Fin 2) (Fin 2) ℤ)) z τ := by
  have hden : fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_im_ne_zero N hτ.ne'
  simp only [sfJacobiCocycleUHP, Matrix.SpecialLinearGroup.coe_mul,
    fltDenominator_mul _ _ _ hden, fltDenominator_T_zpow, one_mul,
    flt_mul _ _ _ hden, flt_T_zpow, qPochhammer_tau_add_intCast]
noncomputable def sfPeriodProduct (r : Fin 2 → ℚ) (τ : ℂ) : ℂ :=
  qPochhammer (fracSymplecticFormRat r τ) τ
private lemma one_sub_pow_eq_prod_one_sub_mul (a : ℕ) (ha : 0 < a) (w : ℂ) :
    1 - w ^ a = ∏ i ∈ Finset.range a, (1 - w * Complex.exp (2 * π * I / a) ^ i) := by
  rcases eq_or_ne w 0 with hw | hw
  · simp [hw, zero_pow ha.ne']
  · set ζ : ℂ := Complex.exp (2 * π * I / a) with hζ_def
    have hζ : IsPrimitiveRoot ζ a := Complex.isPrimitiveRoot_exp a ha.ne'
    have hpoly := X_pow_sub_C_eq_prod (α := (1 : ℂ)) (a := (1 : ℂ)) hζ ha (one_pow a)
    have heval := congrArg (Polynomial.eval (1 / w)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, mul_one] at heval
    have hlhs : w ^ a * ((1 / w) ^ a - 1) = 1 - w ^ a := by
      rw [mul_sub, mul_one, one_div, ← mul_pow, mul_inv_cancel₀ hw, one_pow]
    have hrhs : w ^ a * ∏ i ∈ Finset.range a, (1 / w - ζ ^ i) =
        ∏ i ∈ Finset.range a, (1 - w * ζ ^ i) := by
      rw [show w ^ a = ∏ _i ∈ Finset.range a, w by rw [Finset.prod_const, Finset.card_range],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp
    rw [← hlhs, heval, hrhs]
private lemma tprod_finset_prod_comm {n : ℕ} (h : Fin n → ℕ → ℂ)
    (hfiber : ∀ i : Fin n, Multipliable (h i)) :
    ∏' m : ℕ, ∏ i : Fin n, h i m = ∏ i : Fin n, ∏' m : ℕ, h i m := by
  exact Multipliable.tprod_finsetProd (s := Finset.univ) (fun i _ => hfiber i)
private lemma tprod_one_sub_exp_mul_natCast_eq_prod (a : ℕ) (ha : 0 < a) (C τ : ℂ)
    (hτ : 0 < τ.im) :
    ∏' m : ℕ, (1 - Complex.exp (2 * π * I * (C + (a:ℂ) * m * τ))) =
    ∏ j : Fin a, qPochhammer ((C + j) / a) τ := by
  have step1 : ∀ m : ℕ, (1 - Complex.exp (2 * π * I * (C + (a:ℂ) * m * τ))) =
      1 - (Complex.exp (2 * π * I * (C / a + m * τ))) ^ a := by
    intro m
    congr 2
    rw [← Complex.exp_nat_mul]
    congr 1
    have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  have step2 : ∀ m : ℕ, (1 - (Complex.exp (2 * π * I * (C / a + m * τ))) ^ a) =
      ∏ j : Fin a, (1 - Complex.exp (2 * π * I * ((C + j) / a + m * τ))) := by
    intro m
    rw [one_sub_pow_eq_prod_one_sub_mul a ha]
    rw [← Fin.prod_univ_eq_prod_range (f := fun i => 1 -
      Complex.exp (2 * π * I * (C / a + m * τ)) * Complex.exp (2 * π * I / a) ^ i)]
    apply Finset.prod_congr rfl
    intro j _
    have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [step1, step2]
  exact tprod_finset_prod_comm
    (fun j m => 1 - Complex.exp (2 * π * I * ((C + j) / a + (m:ℂ) * τ)))
    (fun j => qPochhammer_multipliable ((C + j) / a) τ hτ)
theorem sfPeriodProduct_eq_prod_finRange (r : Fin 2 → ℚ) (d : ℕ) (hd : 0 < d) (τ' : ℂ)
    (hτ' : 0 < τ'.im) :
    sfPeriodProduct r τ' = ∏ ℓ : Fin d, ∏' m : ℕ,
      (1 - Complex.exp (2 * π * I * (fracSymplecticFormRat r τ' + ((m:ℂ) * d + (ℓ:ℂ)) * τ'))) := by
  have hd' : NeZero d := ⟨hd.ne'⟩
  unfold sfPeriodProduct qPochhammer
  set f : ℕ → ℂ := fun k => 1 - Complex.exp (2 * π * I * (fracSymplecticFormRat r τ' + (k:ℂ) * τ'))
    with hf_def
  set e : ℕ ≃ Fin d × ℕ := (Nat.divModEquiv d).trans (Equiv.prodComm ℕ (Fin d)) with he_def
  have he_symm : ∀ p : Fin d × ℕ, e.symm p = p.2 * d + (p.1 : ℕ) := by
    intro p
    simp [he_def, Nat.divModEquiv, Equiv.prodComm]
  have hmul : Multipliable f := qPochhammer_multipliable _ τ' hτ'
  have hjoint : Multipliable (fun p : Fin d × ℕ => f (e.symm p)) := by
    have hiff := (Equiv.multipliable_iff e.symm (f := f))
    exact hiff.mpr hmul
  have hfiber : ∀ ℓ : Fin d, Multipliable (fun m : ℕ => f (e.symm (ℓ, m))) := by
    intro ℓ
    have heq : (fun m : ℕ => f (e.symm (ℓ, m))) =
      fun m : ℕ => 1 - Complex.exp (2 * π * I *
        ((fracSymplecticFormRat r τ' + (ℓ:ℂ) * τ') + (m:ℂ) * ((d:ℂ) * τ'))) := by
      funext m
      simp only [hf_def, he_symm]
      congr 2
      push_cast
      ring
    rw [heq]
    have hdim : 0 < ((d:ℂ) * τ').im := by
      have h1 : ((d:ℂ) * τ').im = (d:ℝ) * τ'.im := by simp
      rw [h1]
      have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
      positivity
    exact qPochhammer_multipliable _ ((d:ℂ) * τ') hdim
  have hstep : ∏' k : ℕ, f k = ∏ ℓ : Fin d, ∏' m : ℕ, f (e.symm (ℓ, m)) := by
    rw [← Equiv.tprod_eq e.symm f, hjoint.tprod_prod' hfiber, tprod_fintype]
  rw [hstep]
  apply Finset.prod_congr rfl
  intro ℓ _
  apply tprod_congr
  intro m
  show f (e.symm (ℓ, m)) =
    1 - Complex.exp (2 * π * I * (fracSymplecticFormRat r τ' + ((m:ℂ) * d + (ℓ:ℂ)) * τ'))
  rw [hf_def, he_symm]
  push_cast
  ring_nf
private lemma tprod_raw_eq_prod_sfPeriodProduct (r : Fin 2 → ℚ) (a d : ℕ) (ha : 0 < a)
    (hd : 0 < d) (b : ℤ) (ℓ : Fin d) (τ : ℂ) (hτ : 0 < τ.im) :
    ∏' m : ℕ, (1 - Complex.exp (2 * π * I *
        (fracSymplecticFormRat r ((a * τ + b) / d) + ((m:ℂ) * d + (ℓ:ℂ)) * ((a * τ + b) / d)))) =
    ∏ j : Fin a, sfPeriodProduct
      (fun i => if i = 0 then ((d:ℚ) * (r 0 - j) - b * (ℓ + r 1)) / (a * d) else (ℓ + r 1) / d) τ
    := by
  have hdne : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set Cℓ : ℂ := (a : ℂ) * ((ℓ : ℂ) + (r 1 : ℂ)) / d * τ + (b : ℂ) * ((ℓ : ℂ) + (r 1 : ℂ)) / d
      - (r 0 : ℂ) with hCℓ_def
  have hexpand : ∀ m : ℕ, fracSymplecticFormRat r ((a * τ + b) / d) +
      ((m:ℂ) * d + (ℓ:ℂ)) * ((a * τ + b) / d) = (m:ℂ) * ((a:ℂ) * τ + b) + Cℓ := by
    intro m
    unfold fracSymplecticFormRat
    rw [hCℓ_def]
    field_simp
    ring
  have hkey : ∀ m : ℕ, (1 - Complex.exp (2 * π * I *
      (fracSymplecticFormRat r ((a * τ + b) / d) + ((m:ℂ) * d + (ℓ:ℂ)) * ((a * τ + b) / d)))) =
      1 - Complex.exp (2 * π * I * (Cℓ + (a:ℂ) * m * τ)) := by
    intro m
    rw [hexpand]
    rw [show (2:ℂ) * π * I * ((m:ℂ) * ((a:ℂ) * τ + b) + Cℓ) =
      2 * π * I * (Cℓ + (a:ℂ) * m * τ) + (((m:ℤ) * b : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hkey]
  rw [tprod_one_sub_exp_mul_natCast_eq_prod a ha Cℓ τ hτ]
  apply Finset.prod_congr rfl
  intro j _
  unfold sfPeriodProduct
  have hz : (Cℓ + j) / a = fracSymplecticFormRat
      (fun i => if i = 0 then ((d:ℚ) * (r 0 - j) - b * (ℓ + r 1)) / (a * d) else (ℓ + r 1) / d)
      τ := by
    unfold fracSymplecticFormRat
    simp only [ite_eq_right (one_ne_zero (α := Fin 2))]
    rw [hCℓ_def]
    push_cast
    field_simp
    ring
  rw [hz]
theorem sfPeriodProduct_eq_prod_upperTriangular (r : Fin 2 → ℚ) (a d : ℕ) (ha : 0 < a)
    (hd : 0 < d) (b : ℤ) (τ : ℂ) (hτ : 0 < τ.im) :
    sfPeriodProduct r (((a:ℂ) * τ + (b:ℂ)) / (d:ℂ)) =
      ∏ ℓ : Fin d, ∏ j : Fin a, sfPeriodProduct
        (fun i => if i = 0 then ((d:ℚ) * (r 0 - j) - b * (ℓ + r 1)) / (a * d) else (ℓ + r 1) / d)
        τ := by
  have hτ' : 0 < (((a:ℂ) * τ + (b:ℂ)) / (d:ℂ)).im := by
    rw [show ((d:ℂ)) = ((d:ℝ):ℂ) by norm_cast, Complex.div_ofReal_im]
    have h1 : ((a:ℂ) * τ + (b:ℂ)).im = (a:ℝ) * τ.im := by simp
    rw [h1]
    have haR : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
    have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
    positivity
  rw [sfPeriodProduct_eq_prod_finRange r d hd _ hτ']
  apply Finset.prod_congr rfl
  intro ℓ _
  exact tprod_raw_eq_prod_sfPeriodProduct r a d ha hd b ℓ τ hτ
theorem sfPeriodProduct_flt_div_sfPeriodProduct {r : Fin 2 → ℚ}
    {M : SL(2, ℤ)} (hM : M ∈ gammaSubgroup r) {τ : ℂ} (hτ : 0 < τ.im)
    (hprod : qPochhammer (fracSymplecticFormRat r τ) τ ≠ 0)
    (hfin : qPochhammerFin (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)))
      (fracSymplecticFormRat r τ / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    sfPeriodProduct r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) / sfPeriodProduct r τ =
      sfJacobiCocycleUHP (M : (Matrix (Fin 2) (Fin 2) ℤ))
          (fracSymplecticFormRat r τ) τ /
        qPochhammerFin (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)))
          (fracSymplecticFormRat r τ / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  have hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_im_ne_zero M hτ.ne'
  have hυ : 0 < (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := flt_im_pos M hτ
  obtain ⟨a, ha⟩ := ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 0
  obtain ⟨b, hb⟩ := ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 1
  have hn : nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) = -b := by
    have hq : nQP r (M : (Matrix (Fin 2) (Fin 2) ℤ)) = ((-b : ℤ) : ℚ) := by
      simp only [nQP, ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply] at hb ⊢
      push_cast
      linarith [hb]
    have hcast := nQPInt_cast_of_mem hM
    rw [hq] at hcast
    exact_mod_cast hcast
  have hshift : fracSymplecticFormRat r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      fracSymplecticFormRat r τ /
          fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
        (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
          flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ + (a : ℂ) := by
    have hcov := fracSymplecticFormRat_ratVecAction
      (M : (Matrix (Fin 2) (Fin 2) ℤ)) r τ hden
    rw [M.2] at hcov
    have hexp : fracSymplecticFormRat
        (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r)
          (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
        fracSymplecticFormRat r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) +
          (b : ℂ) * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ - (a : ℂ) := by
      have h0 : (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r 0 : ℚ) = r 0 + a := by
        linarith [ha]
      have h1 : (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r 1 : ℚ) = r 1 + b := by
        linarith [hb]
      simp only [fracSymplecticFormRat, h0, h1]
      push_cast
      ring
    rw [hexp] at hcov
    rw [hn]
    push_cast
    push_cast at hcov
    linear_combination hcov
  rw [sfPeriodProduct, sfPeriodProduct, hshift,
    qPochhammer_add_intCast_mul_add_intCast _ _ hυ _ a hfin,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hprod]
  ring
theorem not_isPeriodLatticePoint_fracSymplecticFormRat_div {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) (M : (Matrix (Fin 2) (Fin 2) ℤ)) {τ : ℂ} (hτ : τ.im ≠ 0)
    (hden : fltDenominator M τ ≠ 0) :
    ¬ IsPeriodLatticePoint (flt M τ) (fracSymplecticFormRat r τ / fltDenominator M τ) := by
  rintro ⟨m, n, h⟩
  rw [div_eq_iff hden] at h
  have hnum : fracSymplecticFormRat r τ =
      (m : ℂ) * fltDenominator M τ + (n : ℂ) * ((M 0 0 : ℂ) * τ + (M 0 1 : ℂ)) := by
    have hden' : ((M 1 0 : ℂ) * τ + (M 1 1 : ℂ)) ≠ 0 := hden
    have hflt : flt M τ * fltDenominator M τ = (M 0 0 : ℂ) * τ + (M 0 1 : ℂ) := by
      rw [flt, fltDenominator, div_mul_cancel₀ _ hden']
    rw [h, add_mul, mul_assoc, hflt]
  set A : ℝ := (r 1 : ℝ) - (m : ℝ) * (M 1 0 : ℝ) - (n : ℝ) * (M 0 0 : ℝ) with hA
  set B : ℝ := (r 0 : ℝ) + (m : ℝ) * (M 1 1 : ℝ) + (n : ℝ) * (M 0 1 : ℝ) with hB
  have hlin : (A : ℂ) * τ = (B : ℂ) := by
    rw [hA, hB, fracSymplecticFormRat, fltDenominator] at *
    push_cast
    linear_combination hnum
  have hA0 : A = 0 := by
    have him : A * τ.im = 0 := by
      have h := congrArg Complex.im hlin
      simpa [Complex.mul_im] using h
    exact (mul_eq_zero.mp him).resolve_right hτ
  have hB0 : B = 0 := by
    have := hlin
    rw [hA0] at this
    simpa using this.symm
  rw [hA] at hA0
  rw [hB] at hB0
  refine hr (isIntegralIndex_of_coords ⟨-(m * M 1 1 + n * M 0 1), ?_⟩
    ⟨m * M 1 0 + n * M 0 0, ?_⟩)
  · have : (r 0 : ℝ) = ((-(m * M 1 1 + n * M 0 1) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (r 1 : ℝ) = ((m * M 1 0 + n * M 0 0 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
theorem sfPeriodProduct_ne_zero {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) {τ : ℂ}
    (hτ : 0 < τ.im) : sfPeriodProduct r τ ≠ 0 := by
  unfold sfPeriodProduct
  apply qPochhammer_ne_zero_of_not_isPeriodLatticePoint hτ
  have hoff := not_isPeriodLatticePoint_fracSymplecticFormRat_div hr
    (1 : (Matrix (Fin 2) (Fin 2) ℤ)) hτ.ne' (by
      rw [fltDenominator_one]
      exact one_ne_zero)
  simpa only [flt_one, fltDenominator_one, div_one] using hoff
private lemma sfJacobiQuotient_S_shift (z τ : ℂ) (hτ : 0 < τ.im)
    (m₁ m₂ : ℤ) (hm₁ : qPochhammerFin m₁ z τ ≠ 0)
    (hm₂ : qPochhammerFin (-m₂) (z / τ) (-1 / τ) ≠ 0) :
    qPochhammer ((z + m₁ * τ + m₂) / τ) (-1 / τ) /
        qPochhammer (z + m₁ * τ + m₂) τ =
      qPochhammerFin m₁ z τ / qPochhammerFin (-m₂) (z / τ) (-1 / τ) *
        (qPochhammer (z / τ) (-1 / τ) / qPochhammer z τ) := by
  have hτne : τ ≠ 0 := fun h => by simp [h] at hτ
  have hτ' : 0 < (-1 / τ : ℂ).im := neg_one_div_im_pos τ hτ
  have hden := qPochhammer_add_intCast_mul_add_intCast z τ hτ m₁ m₂ hm₁
  have harg : (z + (m₁ : ℂ) * τ + (m₂ : ℂ)) / τ =
      z / τ + (-m₂ : ℂ) * (-1 / τ) + (m₁ : ℂ) := by
    field_simp
    ring
  rw [harg]
  have hnum :=
    qPochhammer_add_intCast_mul_add_intCast (z / τ) (-1 / τ) hτ' (-m₂) m₁ hm₂
  push_cast at hnum
  rw [hnum, hden]
  field_simp
private lemma sfJacobiCocycle_S_shift_eventually (z τ : ℂ) (hτ : 0 < τ.im)
    (m₁ m₂ : ℤ) (hm₁ : qPochhammerFin m₁ z τ ≠ 0)
    (hm₂ : qPochhammerFin (-m₂) (z / τ) (-1 / τ) ≠ 0) :
    (fun w => sfJacobiCocycleUHP ModularGroup.S (w + m₁ * τ + m₂) τ) =ᶠ[𝓝[≠] z]
      fun w => qPochhammerFin m₁ w τ / qPochhammerFin (-m₂) (w / τ) (-1 / τ) *
        sfJacobiCocycleUHP ModularGroup.S w τ := by
  have h₁ := (analyticAt_qPochhammerFin_of_ne_zero m₁ z τ hm₁).continuousAt
  have h₂ : ContinuousAt (fun w => qPochhammerFin (-m₂) (w / τ) (-1 / τ)) z :=
    ((analyticAt_qPochhammerFin_of_ne_zero (-m₂) (z / τ) (-1 / τ) hm₂).comp
      (f := fun w : ℂ => w / τ)
      (by fun_prop : AnalyticAt ℂ (fun w => w / τ) z)).continuousAt
  filter_upwards [eventually_qPochhammer_ne_zero τ z hτ,
    (h₁.eventually_ne hm₁).filter_mono nhdsWithin_le_nhds,
    (h₂.eventually_ne hm₂).filter_mono nhdsWithin_le_nhds] with w hw hw₁ hw₂
  have hshift : qPochhammer (w + m₁ * τ + m₂) τ ≠ 0 := by
    rw [qPochhammer_add_intCast_mul_add_intCast w τ hτ m₁ m₂ hw₁]
    exact mul_ne_zero (inv_ne_zero hw₁) hw
  rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hshift,
    sfJacobiCocycleUHP_eq_quotient _ _ _ hw]
  simpa [fltDenominator, flt] using
    sfJacobiQuotient_S_shift w τ hτ m₁ m₂ hw₁ hw₂
theorem sfJacobiCocycle_S_add_intCast_mul_add_intCast (z τ : ℂ) (hτ : 0 < τ.im)
    (m₁ m₂ : ℤ) (hm₁ : qPochhammerFin m₁ z τ ≠ 0)
    (hm₂ : qPochhammerFin (-m₂) (z / τ) (-1 / τ) ≠ 0) :
    sfJacobiCocycleUHP (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) (z + m₁ * τ + m₂) τ =
      qPochhammerFin m₁ z τ / qPochhammerFin (-m₂) (z / τ) (-1 / τ) *
        sfJacobiCocycleUHP (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) z τ := by
  have hleft : MeromorphicNFAt
      (fun w => sfJacobiCocycleUHP ModularGroup.S (w + m₁ * τ + m₂) τ) z :=
    (sfJacobiCocycleUHP_meromorphicNFAt ModularGroup.S τ hτ
      (z + m₁ * τ + m₂)).comp_analyticAt
        (g := fun w : ℂ => w + m₁ * τ + m₂) (by fun_prop)
  have hnum := analyticAt_qPochhammerFin_of_ne_zero m₁ z τ hm₁
  have hden : AnalyticAt ℂ (fun w => qPochhammerFin (-m₂) (w / τ) (-1 / τ)) z :=
    (analyticAt_qPochhammerFin_of_ne_zero (-m₂) (z / τ) (-1 / τ) hm₂).comp (f := fun w : ℂ => w / τ)
      (by fun_prop : AnalyticAt ℂ (fun w => w / τ) z)
  have hright : MeromorphicNFAt (fun w =>
      qPochhammerFin m₁ w τ / qPochhammerFin (-m₂) (w / τ) (-1 / τ) *
        sfJacobiCocycleUHP ModularGroup.S w τ) z :=
    (meromorphicNFAt_mul_iff_right (hnum.div hden hm₂) (div_ne_zero hm₁ hm₂)).mpr
      (sfJacobiCocycleUHP_meromorphicNFAt ModularGroup.S τ hτ z)
  exact ((hleft.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hright).mp
    (sfJacobiCocycle_S_shift_eventually z τ hτ m₁ m₂ hm₁ hm₂)).eq_of_nhds
end SIC
end
end

section
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
noncomputable def sigmaSComplexIntegralBase (z tau : ℂ) : ℂ :=
  Complex.exp (faddeevSExpArg z tau) /
    doubleSineComplexIntegral (z + 1) tau
lemma sigmaSComplexIntegralBase_ofReal (z tau : ℝ) :
    sigmaSComplexIntegralBase z tau = sigmaSBase z tau := by
  unfold sigmaSComplexIntegralBase
  rw [show (z : ℂ) + 1 = ((z + 1 : ℝ) : ℂ) by push_cast; rfl,
    doubleSineComplexIntegral_ofReal]
  rw [sigmaSBase_eq_exp_div]
  rfl
lemma sfJacobiCocycle_S_eq_shintani_products (z tau : ℂ) (htau : 0 < tau.im)
    (hden : qPochhammer z tau ≠ 0) :
    sfJacobiCocycleUHP
        (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) z tau =
      (1 - Complex.exp (2 * π * I * (z / tau))) *
          shintaniF2 z tau /
        shintaniF1 z tau := by
  have hinv := neg_one_div_im_pos tau htau
  have hsplit := qPochhammerFin_natCast_mul_qPochhammer_add
    1 (z / tau) (-1 / tau) hinv
  change qPochhammerFin 1 (z / tau) (-1 / tau) * _ = _ at hsplit
  rw [qPochhammerFin_one] at hsplit
  simp only [Nat.cast_one, one_mul] at hsplit
  rw [sfJacobiCocycleUHP_eq_quotient _ _ _ hden]
  unfold shintaniF1 shintaniF2
  simp only [fltDenominator, flt]
  norm_num
  rw [show z / tau + -1 / tau = (z - 1) / tau by ring] at hsplit
  rw [hsplit]
private lemma kopp_exp_div_eq_afk_exp_div (z tau S S₁ : ℂ) (htau : tau ≠ 0)
    (hS₁ : S₁ = S / (2 * Complex.sin (π * z / tau))) :
    Complex.exp (sigmaSKoppExpArg z tau) * (1 - Complex.exp (2 * π * I * (z / tau))) / S =
      Complex.exp (faddeevSExpArg z tau) / S₁ := by
  have hphase :
      Complex.exp (sigmaSKoppExpArg z tau) * (-I) *
          Complex.exp (π * I * (z / tau)) =
        Complex.exp (faddeevSExpArg z tau) := by
    rw [show -I = Complex.exp (-π / 2 * I) by
      rw [Complex.exp_neg_pi_div_two_mul_I], ← Complex.exp_add, ← Complex.exp_add,
      show sigmaSKoppExpArg z tau + -π / 2 * I + π * I * (z / tau) =
        sigmaSKoppExpArg z tau + π * I * (z / tau) + (-π / 2 * I) by ring,
      sigmaSKoppExpArg_add_shift z tau htau]
  have hnum := congrArg (fun w => 2 * Complex.sin (π * z / tau) * w) hphase
  rw [one_sub_exp_two_pi_I_eq, hS₁, div_div_eq_mul_div,
    show π * (z / tau) = π * z / tau by ring]
  convert congrArg (fun w => w / S) hnum using 1 <;> ring
lemma sfJacobiCocycle_S_eq_doubleSineProduct (z tau : ℂ)
    (htau : 0 < tau.im) (hlat : ¬ IsPeriodLatticePoint tau z) :
    sfJacobiCocycleUHP
        (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) z tau =
      Complex.exp (sigmaSKoppExpArg z tau) *
          (1 - Complex.exp (2 * π * I * (z / tau))) /
        shintaniDoubleSineProduct z tau := by
  have htau0 : tau ≠ 0 := fun hzero => by simp [hzero] at htau
  have hz := (not_isPeriodLatticePoint_iff tau z).mp hlat
  have hF1 := shintaniF1_ne_zero_of_not_mem_lattice z tau htau hz
  have hF2 := shintaniF2_ne_zero_of_not_mem_lattice z tau htau hz
  rw [sfJacobiCocycle_S_eq_shintani_products z tau htau
      (qPochhammer_ne_zero_of_not_isPeriodLatticePoint htau hlat),
    shintaniDoubleSineProduct_eq_exp_sigmaSKoppExpArg z tau htau0]
  field_simp [Complex.exp_ne_zero, hF1, hF2]
lemma sfJacobiCocycle_S_eq_doubleSineProduct_add_one (z tau : ℂ)
    (htau : 0 < tau.im) (hlat : ¬ IsPeriodLatticePoint tau z) :
    sfJacobiCocycleUHP
        (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) z tau =
      Complex.exp (faddeevSExpArg z tau) /
        shintaniDoubleSineProduct (z + 1) tau := by
  have htau0 : tau ≠ 0 := fun hzero => by simp [hzero] at htau
  rw [sfJacobiCocycle_S_eq_doubleSineProduct z tau htau hlat]
  exact kopp_exp_div_eq_afk_exp_div z tau _ _ htau0
    (shintaniDoubleSineProduct_add_one z tau htau)
theorem sfJacobiCocycle_S_eq_sigmaSComplexIntegralBase (z tau : ℂ)
    (htau : 0 < tau.im) (htauRe : 0 < tau.re) (hz : -1 < z.re) (hzUpper : z.re < tau.re)
    (hlat : ¬ IsPeriodLatticePoint tau z) :
    sfJacobiCocycleUHP
        (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) z tau =
      sigmaSComplexIntegralBase z tau := by
  have hlat1 : ¬ IsPeriodLatticePoint tau (z + 1) :=
    fun h => hlat ((isPeriodLatticePoint_add_one_iff tau z).mp h)
  rw [sfJacobiCocycle_S_eq_doubleSineProduct_add_one z tau htau hlat]
  unfold sigmaSComplexIntegralBase
  rw [← shintaniDoubleSineGamma_eq_product_of_forall_ne (z + 1) tau
    htau ((not_isPeriodLatticePoint_iff tau (z + 1)).mp hlat1),
    shintaniDoubleSineGamma_eq_integral (z + 1) tau htau htauRe
      (by simp only [add_re, one_re]; linarith) (by simp only [add_re, one_re]; linarith)]
theorem continuousAt_sigmaSComplexIntegralBase {z tau : ℂ} (htau : 0 < tau.re)
    (hz : -1 < z.re) (hzUpper : z.re < tau.re) :
    ContinuousAt (fun p : ℂ × ℂ => sigmaSComplexIntegralBase p.1 p.2) (z, tau) := by
  have htau0 : tau ≠ 0 := Complex.ne_zero_of_re_pos htau
  have hnum : ContinuousAt (fun p : ℂ × ℂ =>
      Complex.exp (faddeevSExpArg p.1 p.2)) (z, tau) :=
    (continuousAt_faddeevSExpArg htau0).cexp
  have hshift : ContinuousAt (fun p : ℂ × ℂ => (p.1 + 1, p.2)) (z, tau) := by fun_prop
  have houter : ContinuousAt (fun p : ℂ × ℂ => doubleSineComplexIntegral p.1 p.2)
      (z + 1, tau) :=
    continuousAt_doubleSineComplexIntegral htau
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hden : ContinuousAt (fun p : ℂ × ℂ => doubleSineComplexIntegral (p.1 + 1) p.2)
      (z, tau) :=
    ContinuousAt.comp (f := fun p : ℂ × ℂ => (p.1 + 1, p.2)) (x := (z, tau)) houter hshift
  exact hnum.div hden (doubleSineComplexIntegral_ne_zero _ _)
theorem tendsto_sigmaSComplexIntegralBase {ι : Type*} {l : Filter ι}
    (zSeq tauSeq : ι → ℂ) (z tau : ℝ) (htau : 0 < tau) (hz : -1 < z) (hzUpper : z < tau)
    (hzT : Filter.Tendsto zSeq l (nhds (z : ℂ)))
    (htauT : Filter.Tendsto tauSeq l (nhds (tau : ℂ))) :
    Filter.Tendsto (fun n => sigmaSComplexIntegralBase (zSeq n) (tauSeq n)) l
      (nhds (sigmaSBase z tau)) := by
  have hcont := continuousAt_sigmaSComplexIntegralBase (z := (z : ℂ)) (tau := (tau : ℂ))
    (by simpa using htau) (by simpa using hz) (by simpa using hzUpper)
  have h := hcont.tendsto.comp (hzT.prodMk_nhds htauT)
  rw [← sigmaSComplexIntegralBase_ofReal z tau]
  simpa [Function.comp_def] using h
private lemma eventually_mem_sigmaSChamber {ι : Type*} {l : Filter ι} {zSeq tauSeq : ι → ℂ}
    {z tau : ℝ} (htau : 0 < tau) (hz : -1 < z) (hzUpper : z < tau)
    (hzT : Filter.Tendsto zSeq l (nhds (z : ℂ)))
    (htauT : Filter.Tendsto tauSeq l (nhds (tau : ℂ))) :
    ∀ᶠ n in l, 0 < (tauSeq n).re ∧ -1 < (zSeq n).re ∧ (zSeq n).re < (tauSeq n).re := by
  have hre : Filter.Tendsto (fun n => (tauSeq n).re) l (nhds tau) := by
    simpa [Function.comp_def] using
      (Complex.continuous_re.continuousAt (x := (tau : ℂ))).tendsto.comp htauT
  have hzre : Filter.Tendsto (fun n => (zSeq n).re) l (nhds z) := by
    simpa [Function.comp_def] using
      (Complex.continuous_re.continuousAt (x := (z : ℂ))).tendsto.comp hzT
  filter_upwards [hre.eventually_const_lt htau, hzre.eventually_const_lt hz,
    (hre.sub hzre).eventually_const_lt (by linarith : (0 : ℝ) < tau - z)] with n h1 h2 h3
  exact ⟨h1, h2, by linarith⟩
theorem tendsto_sfJacobiCocycle_S {ι : Type*} {l : Filter ι}
    (zSeq tauSeq : ι → ℂ) (z tau : ℝ) (htau : 0 < tau) (hz : -1 < z) (hzUpper : z < tau)
    (hzT : Filter.Tendsto zSeq l (nhds (z : ℂ)))
    (htauT : Filter.Tendsto tauSeq l (nhds (tau : ℂ)))
    (him : ∀ᶠ n in l, 0 < (tauSeq n).im)
    (hlat : ∀ᶠ n in l, ¬ IsPeriodLatticePoint (tauSeq n) (zSeq n)) :
    Filter.Tendsto (fun n => sfJacobiCocycleUHP
        (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) (zSeq n) (tauSeq n)) l
      (nhds (sigmaSBase z tau)) := by
  apply (tendsto_sigmaSComplexIntegralBase zSeq tauSeq z tau htau hz hzUpper hzT htauT).congr'
  filter_upwards [him, hlat,
    eventually_mem_sigmaSChamber htau hz hzUpper hzT htauT] with n hn1 hn2 hn3
  exact (sfJacobiCocycle_S_eq_sigmaSComplexIntegralBase (zSeq n) (tauSeq n) hn1
    hn3.1 hn3.2.1 hn3.2.2 hn2).symm
theorem tendsto_sfJacobiCocycle_S_sigmaSHonest {ι : Type*} {l : Filter ι}
    (zSeq tauSeq : ι → ℂ) (z tau : ℝ) (htau : 0 < tau) (hlatReal : SigmaSLatticeFree tau z)
    (hzT : Filter.Tendsto zSeq l (nhds (z : ℂ)))
    (htauT : Filter.Tendsto tauSeq l (nhds (tau : ℂ)))
    (him : ∀ᶠ n in l, 0 < (tauSeq n).im)
    (hlat : ∀ᶠ n in l, ¬ IsPeriodLatticePoint (tauSeq n) (zSeq n)) :
    Filter.Tendsto (fun n => sfJacobiCocycleUHP
        (ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) (zSeq n) (tauSeq n)) l
      (nhds (sigmaSHonest z tau)) := by
  have htauC : (tau : ℂ) ≠ 0 := by exact_mod_cast htau.ne'
  set m : ℤ := sfShift z with hm
  set w : ℝ := z - (m : ℝ) with hw
  have hwlow : -1 < w := neg_one_lt_sub_sfShift z
  have hwup : w < tau := sub_sfShift_lt z tau htau
  have hlatw : SigmaSLatticeFree tau w := by
    have h := hlatReal.add 0 (-m)
    have he : z + ((0 : ℤ) : ℝ) * tau + ((-m : ℤ) : ℝ) = w := by rw [hw]; push_cast; ring
    rwa [he] at h
  have hwT : Filter.Tendsto (fun n => zSeq n - (m : ℂ)) l (nhds ((w : ℝ) : ℂ)) := by
    rw [hw]
    push_cast
    exact hzT.sub tendsto_const_nhds
  have hlatShift : ∀ᶠ n in l, ¬ IsPeriodLatticePoint (tauSeq n) (zSeq n - (m : ℂ)) := by
    filter_upwards [hlat] with n hn
    rintro ⟨p, q, hpq⟩
    exact hn ⟨p + m, q, by push_cast at hpq ⊢; linear_combination hpq⟩
  have hbase := tendsto_sfJacobiCocycle_S (fun n => zSeq n - (m : ℂ)) tauSeq w tau htau
    hwlow hwup hwT htauT him hlatShift
  have hF : qPochhammerFin (-m) ((w : ℂ) / (tau : ℂ)) (-1 / (tau : ℂ)) ≠ 0 := by
    rw [show ((w : ℂ) / (tau : ℂ)) = ((w / tau : ℝ) : ℂ) by push_cast; ring,
      show (-1 / (tau : ℂ)) = ((-1 / tau : ℝ) : ℂ) by push_cast; ring]
    refine qPochhammerFin_ne_zero_of_forall_ne_int _ _ _ fun k _ m' hkm => ?_
    refine hlatw m' k ?_
    field_simp at hkm
    linarith
  have hargT : Filter.Tendsto (fun n => (zSeq n - (m : ℂ)) / tauSeq n) l
      (nhds ((w : ℂ) / (tau : ℂ))) := hwT.div htauT htauC
  have hmodT : Filter.Tendsto (fun n => -1 / tauSeq n) l (nhds (-1 / (tau : ℂ))) :=
    tendsto_const_nhds.div htauT htauC
  have hFT : Filter.Tendsto
      (fun n => qPochhammerFin (-m) ((zSeq n - (m : ℂ)) / tauSeq n) (-1 / tauSeq n)) l
      (nhds (qPochhammerFin (-m) ((w : ℂ) / (tau : ℂ)) (-1 / (tau : ℂ)))) := by
    simpa only [Function.comp_def] using
      (continuousAt_qPochhammerFin (-m) hF).tendsto.comp (hargT.prodMk_nhds hmodT)
  have hlim := (tendsto_const_nhds (x := (1 : ℂ)) (f := l)).div hFT hF |>.mul hbase
  rw [sigmaSHonest, sigmaS, show qPochhammerFin (0 : ℤ) (w : ℂ) (tau : ℂ) = 1 by
    simp [qPochhammerFin]]
  refine hlim.congr' ?_
  filter_upwards [him, hFT.eventually_ne hF] with n hn hFn
  have hshift := sfJacobiCocycle_S_add_intCast_mul_add_intCast (zSeq n - (m : ℂ))
    (tauSeq n) hn 0 m (by simp [qPochhammerFin]) hFn
  rw [show (zSeq n - (m : ℂ)) + ((0 : ℤ) : ℂ) * tauSeq n + (m : ℂ) = zSeq n by push_cast; ring,
    show qPochhammerFin (0 : ℤ) (zSeq n - (m : ℂ)) (tauSeq n) = 1 by
      simp [qPochhammerFin]] at hshift
  simp only [Pi.div_apply]
  exact hshift.symm
end SIC
end
end
