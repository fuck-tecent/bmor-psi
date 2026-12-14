import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellin
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part015
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.FourierKloosterman

section
namespace DiAdditiveResearch.Signed
open DISoft Complex MeasureTheory Set
noncomputable section

/-- Multiplier that changes the horizontal phase from e(-yu) to e(+yu). -/
def flipPhase (y u : ℝ) : ℂ := Complex.exp (4 * Real.pi * I * y * u)

lemma flipPhase_norm (y u : ℝ) : ‖flipPhase y u‖ = 1 := by
  rw [flipPhase, Complex.norm_exp]
  simp

def oppIntegrand (s : ℂ) (ξ y u : ℝ) : ℂ := flipPhase y u * kint s ξ y u

def oppKernel (s : ℂ) (ξ : ℝ) : ℂ := ∫ p, oppIntegrand s ξ p.1 p.2 ∂μK

lemma flip_horizontal (y u : ℝ) :
    flipPhase y u * Complex.exp (-2 * Real.pi * I * y * u) =
    Complex.exp (2 * Real.pi * I * y * u) := by
  rw [flipPhase, ← Complex.exp_add]
  congr 1
  ring

theorem oppIntegrand_eq (s : ℂ) (ξ y u : ℝ) :
    oppIntegrand s ξ y u =
      (y:ℂ) * (Real.exp (-2*Real.pi*y):ℂ) * ((1+u^2:ℝ):ℂ)^(-s) *
      Complex.exp (2*Real.pi*I*y*u) * Complex.exp (-2*Real.pi*I*ξ/((y:ℂ)*(u+I))) := by
  unfold oppIntegrand kint
  rw [← flip_horizontal]
  ring

theorem opp_integrable {s : ℂ} (hs : 1/2 < s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Integrable (fun p : ℝ × ℝ => oppIntegrand s ξ p.1 p.2) μK := by
  apply (integrable_kint hs hξ).norm.mono'
  · exact ((by fun_prop : Measurable (fun p : ℝ × ℝ => Complex.exp (4*Real.pi*I*p.1*p.2))).mul
      (measurable_kint s ξ)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun p => by simp only [oppIntegrand, norm_mul, flipPhase_norm, one_mul]; exact le_rfl)

theorem oppKernel_zero {s : ℂ} (hs : 1/2 < s.re) : oppKernel s 0 = A s := by
  rw [← Kker_zero hs]
  unfold oppKernel Kker
  rw [integral_prod _ (opp_integrable hs le_rfl)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  calc
    _ = ∫ u : ℝ, kint s 0 y (-u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      change oppIntegrand s 0 y u = kint s 0 y (-u)
      rw [oppIntegrand_eq]
      simp only [kint, ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one, neg_sq, ofReal_neg]
      congr 2 <;> ring
    _ = _ := integral_neg_eq_self (fun u => kint s 0 y u) volume

/-- The signed kernel has the same first-order remainder estimate, uniformly
on the open half-plane Re(s) > 1/2. -/
theorem norm_oppKernel_sub_A {s : ℂ} (hs : 1/2 < s.re) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖oppKernel s ξ - A s‖ ≤ Real.pi * ξ := by
  rw [← oppKernel_zero hs]
  unfold oppKernel
  rw [← integral_sub (opp_integrable hs hξ) (opp_integrable hs le_rfl)]
  have hI : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2)⁻¹) μK :=
    Integrable.mul_prod (f := fun y : ℝ => Real.exp (-2 * Real.pi * y))
      (g := fun u : ℝ => (1 + u ^ 2)⁻¹)
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) 0) integrable_inv_one_add_sq
  refine (norm_integral_le_of_norm_le (hI.const_mul (2 * Real.pi * ξ))
    (ae_pos_fst.mono (fun p hp => ?_))).trans (le_of_eq ?_)
  · simp only [oppIntegrand, ← mul_sub, norm_mul, flipPhase_norm, one_mul]
    exact norm_kint_sub_le s hs.le hξ p.1 p.2 hp
  · rw [integral_const_mul, integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
        (fun y : ℝ => Real.exp (-2 * Real.pi * y)) (fun u : ℝ => (1 + u ^ 2)⁻¹),
        integral_exp_neg_two_pi, integral_univ_inv_one_add_sq]
    field_simp

end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Complex

/-- The zero-parameter main term removes enough of the opposite-sign kernel
for the remainder series to converge absolutely throughout Re(s) > 1/2. -/
theorem opposite_remainder_summable {m : ℕ} (hm : 0 < m) (n : ℤ)
    (t : ℝ) (ht : 0 ≤ t) {s : ℂ} (hs : 1/2 < s.re) :
    Summable (fun c : ℕ => ‖signedKl (c+1) m n * ((c+1:ℕ):ℂ)^(-2*s) *
      (oppKernel s (t/((c+1:ℕ):ℝ)^2) - DISoft.A s)‖) := by
  have shifted : (3:ℝ)/4 < (s+1).re := by simp; linarith
  refine Summable.of_nonneg_of_le (fun c => norm_nonneg _) ?_
    ((signed_zeta_absolutely_summable hm n shifted).mul_left (Real.pi*t))
  intro c
  let q := c+1
  have hq : 0 < (q:ℝ) := by dsimp [q]; positivity
  have hkernel := norm_oppKernel_sub_A (s:=s) (ξ:=t/(q:ℝ)^2) hs (by positivity)
  change ‖signedKl q m n * (q:ℂ)^(-2*s) * (oppKernel s (t/(q:ℝ)^2)-DISoft.A s)‖ ≤
    Real.pi*t * ‖signedKl q m n * (q:ℂ)^(-2*(s+1))‖
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hkernel (norm_nonneg _)).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos c),
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos c)]
  have he : (-2*(s+1)).re = (-2*s).re - 2 := by simp; ring
  rw [he,Real.rpow_sub hq,Real.rpow_two]
  ring

end DiAdditiveResearch.Signed
end

section
/- The change of variables follows FourierKloosterman at 053b45c8b, with the opposite Fourier phase. -/
namespace DiAdditiveResearch.Signed
open DISoft.SR MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal FourierTransform
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

theorem signed_measurable_prof (s : ℂ) (n : ℝ) (m C : ℝ) :
    StronglyMeasurable (fun y : ℝ => 𝓕 (fkProf s (m / (C * y))) (n * y)) := by
  have h : (fun y : ℝ => 𝓕 (fkProf s (m / (C * y))) (n * y)) = fun y => ∫ t : ℝ,
      (fun p : ℝ × ℝ => Complex.exp (((-2 * Real.pi * p.2 * (n * p.1) : ℝ) : ℂ) * Complex.I) •
        fkProf s (m / (C * p.1)) p.2) (y, t) := by
    funext y
    rw [Real.fourier_real_eq_integral_exp_smul]
  have hm : StronglyMeasurable (fun p : ℝ × ℝ =>
      Complex.exp (((-2 * Real.pi * p.2 * (n * p.1) : ℝ) : ℂ) * Complex.I) •
        fkProf s (m / (C * p.1)) p.2) := by
    refine Measurable.stronglyMeasurable ?_
    unfold fkProf
    fun_prop
  rw [h]
  exact StronglyMeasurable.integral_prod_right' (ν := volume) (f := fun p : ℝ × ℝ =>
      Complex.exp (((-2 * Real.pi * p.2 * (n * p.1) : ℝ) : ℂ) * Complex.I) •
        fkProf s (m / (C * p.1)) p.2) hm

theorem opposite_integral_y {s : ℂ} (hs : 1/2 < s.re) {n : ℕ} (hn : 1 ≤ n) (m C : ℝ) (hm : 0 ≤ m) (hC : 0 < C) :
    ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
      𝓕 (fkProf s (m / (C * y))) (-((n : ℝ) * y)) = (n : ℂ)⁻¹ ^ 2 * oppKernel s (m * n / C) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hsub := integral_comp_mul_left_Ioi (fun Y : ℝ => (n : ℂ)⁻¹ * ((Y : ℂ) *
    (Real.exp (-2 * Real.pi * Y) : ℂ) * 𝓕 (fkProf s (m * n / (C * Y))) (-Y))) 0 hn0
  simp only [mul_zero] at hsub
  have hpt : ∀ y : ℝ, (y : ℂ) * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
      𝓕 (fkProf s (m / (C * y))) (-((n : ℝ) * y)) = (n : ℂ)⁻¹ * ((((n : ℝ) * y : ℝ) : ℂ) *
        (Real.exp (-2 * Real.pi * ((n : ℝ) * y)) : ℂ) *
          𝓕 (fkProf s (m * n / (C * ((n : ℝ) * y)))) (-((n : ℝ) * y))) := by
    intro y
    have e1 : m * n / (C * (n * y)) = m / (C * y) := by
      rw [show C * (n * y) = (C * y) * n by ring, mul_div_mul_right _ _ hn0.ne']
    rw [e1, show -2 * Real.pi * ((n : ℝ) * y) = -2 * Real.pi * n * y by ring]
    push_cast
    field_simp
  simp_rw [hpt]
  rw [hsub, integral_const_mul, Complex.real_smul]
  have hK : ∫ Y in Set.Ioi (0 : ℝ), (Y : ℂ) * (Real.exp (-2 * Real.pi * Y) : ℂ) *
      𝓕 (fkProf s (m * n / (C * Y))) (-Y) = oppKernel s (m * n / C) := by
    unfold oppKernel
    rw [integral_prod _ (opp_integrable hs (show 0 ≤ m*n/C by positivity))]
    refine setIntegral_congr_fun measurableSet_Ioi (fun Y _ => ?_)
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [oppIntegrand_eq, fkProf, smul_eq_mul, Prod.fst, Prod.snd]
    have ea : Complex.exp (((-2 * Real.pi * u * (-Y) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * Y * u) := by
      congr 1; push_cast; ring
    have eb : Complex.exp (-2 * Real.pi * Complex.I * ((m * n / (C * Y) : ℝ) : ℂ) /
        ((u : ℂ) + Complex.I)) = Complex.exp (-2 * Real.pi * Complex.I * ((m * n / C : ℝ) : ℂ) /
          ((Y : ℂ) * ((u : ℂ) + Complex.I))) := by
      congr 1; push_cast; simp only [mul_div_assoc, div_div, mul_assoc]
    rw [ea, eb]
    ring
  rw [hK]
  push_cast
  ring


/-- The modulus series of the opposite-sign Poincare pairing, including its scale. -/
theorem opposite_pairing_kernel {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    ⟪toL2 (fun z => conj (poinc m s z)), PL2 n (s+2)⟫_ℂ =
      (n:ℂ)⁻¹^2 * ∑' c : ℕ, (signedKl (c+1) m (-(n:ℤ)) * ((c+1:ℕ):ℂ)^(-2*s)) *
        oppKernel s ((m:ℝ)*n/((c+1:ℕ):ℝ)^2) := by
  let z (c : ℕ) : ℂ := signedKl (c+1) m (-(n:ℤ)) * ((c+1:ℕ):ℂ)^(-2*s)
  let g (c : ℕ) (y : ℝ) : ℂ := z c * ((y:ℂ) * (Real.exp (-2*Real.pi*n*y):ℂ) *
    𝓕 (fkProf s (m / (((c+1:ℕ):ℝ)^2*y))) (-((n:ℝ)*y)))
  let w (y : ℝ) : ℝ := y * Real.exp (-2*Real.pi*n*y) * ∫ t : ℝ, (1+t^2)^(-s.re)
  have hw : IntegrableOn w (Set.Ioi 0) := (fk_integrableOn_y_exp_n hn).mul_const _
  have hz : Summable (fun c => ‖z c‖) := signed_zeta_absolutely_summable (m:=m) (by omega) _ (by linarith)
  have hbound (c : ℕ) (y : ℝ) (hy : 0 < y) : ‖g c y‖ ≤ ‖z c‖ * w y := by
    dsimp only [g,w]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hy,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (fk_norm_fourier_prof_le (s:=s) (by linarith) (by positivity) _) (by positivity)
  have hmeas (c : ℕ) : StronglyMeasurable (g c) := by
    have ha := signed_measurable_prof s (-(n:ℝ)) (m:ℝ) (((c+1:ℕ):ℝ)^2)
    simp only [neg_mul] at ha
    exact stronglyMeasurable_const.mul ((by fun_prop : Measurable (fun y : ℝ =>
      (y:ℂ)*(Real.exp (-2*Real.pi*n*y):ℂ))).stronglyMeasurable.mul ha)
  have hint (c : ℕ) : IntegrableOn (g c) (Set.Ioi 0) :=
    (hw.const_mul ‖z c‖).mono' (hmeas c).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => hbound c y hy))
  have hsum : Summable (fun c => ∫ y in Set.Ioi (0:ℝ), ‖g c y‖) := by
    refine Summable.of_nonneg_of_le (fun c => integral_nonneg fun y => norm_nonneg _) ?_
      (hz.mul_right (∫ y in Set.Ioi (0:ℝ), w y))
    intro c
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hw.const_mul _) ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => hbound c y hy))
  rw [opposite_pairing_rows hm hn hs]
  calc
    _ = ∫ y in Set.Ioi (0:ℝ), ∑' c, g c y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun c => ?_
      rw [signed_kcoef_eq]
      simp only [Int.cast_neg,Int.cast_natCast,neg_mul]
      dsimp [g,z]
      have hpow := fk_cpow_mul_cpow_one_sub hy s
      calc
        _ = (signedKl (c+1) m (-(n:ℤ)) * ((c+1:ℕ):ℂ)^(-2*s)) * (((y:ℂ)^s*(y:ℂ)^(1-s)) *
            (Real.exp (-2*Real.pi*n*y):ℂ) * 𝓕 (fkProf s (m/(((c+1:ℕ):ℝ)^2*y))) (-((n:ℝ)*y))) := by ring
        _ = _ := by rw [hpow]
    _ = ∑' c, ∫ y in Set.Ioi (0:ℝ), g c y := (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = _ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun c => ?_
      dsimp only [g,z]
      rw [integral_const_mul,opposite_integral_y (s:=s) (by linarith) hn (m:ℝ) (((c+1:ℕ):ℝ)^2) (by positivity) (by positivity)]
      ring

end DiAdditiveResearch.Signed
end
