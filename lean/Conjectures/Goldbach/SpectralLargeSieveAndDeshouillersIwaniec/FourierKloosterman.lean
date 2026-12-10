import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.FourierKloostermanA

/-!
# Unfolded inner products with Kloosterman sums (bilinear_norms Prop. A.2, Cor. A.5)

`inner_PL2_kloosterman`: the inner product of two Poincare vectors as a diagonal term plus a
Kloosterman series against the kernel `DISoft.Kker`. `aker_mul_Zkl`: the identity consumed by the
final assembly, with `DISoft.A = DISoft.Kker s 0`.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal FourierTransform
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## Bounds and measurability for the profile -/

theorem fk_norm_prof_le (s : ℂ) {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    ‖fkProf s μ t‖ ≤ (1 + t ^ 2) ^ (-s.re) := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hre := DISoft.phase_re μ 1 t one_ne_zero
  simp only [Complex.ofReal_one, one_mul] at hre
  unfold fkProf
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, Complex.norm_exp, hre]
  have h1 : Real.exp (-2 * Real.pi * μ / (1 + t ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * Real.pi * μ / (1 + t ^ 2) := by positivity
    have e : -2 * Real.pi * μ / (1 + t ^ 2) = -(2 * Real.pi * μ / (1 + t ^ 2)) := by ring
    linarith
  have h2 : 0 ≤ (1 + t ^ 2) ^ (-s.re) := Real.rpow_nonneg hpos.le _
  calc (1 + t ^ 2) ^ (-s.re) * Real.exp (-2 * Real.pi * μ / (1 + t ^ 2))
      ≤ (1 + t ^ 2) ^ (-s.re) * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

theorem fk_norm_fourier_prof_le {s : ℂ} (hs : 1 / 2 < s.re) {μ : ℝ} (hμ : 0 ≤ μ) (w : ℝ) :
    ‖𝓕 (fkProf s μ) w‖ ≤ ∫ t : ℝ, (1 + t ^ 2) ^ (-s.re) := by
  refine (Real.norm_fourier_le_integral_norm _ w).trans ?_
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
    (DISoft.integrable_one_add_sq_rpow hs)
    (Filter.Eventually.of_forall fun t => fk_norm_prof_le s hμ t)

theorem fk_stronglyMeasurable_fourier_prof (s : ℂ) (n : ℕ) (m C : ℝ) :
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

theorem fk_integrableOn_y_exp_n {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun y : ℝ => y * Real.exp (-2 * Real.pi * n * y)) (Set.Ioi 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < 2 * Real.pi * n := by positivity
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 2 * Real.pi * n)
    (by norm_num) one_pos hb
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]
  congr 2
  ring

theorem fk_cpow_mul_cpow_one_sub {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s * (y : ℂ) ^ (1 - s) = y := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [← Complex.cpow_add _ _ hy0, add_sub_cancel, Complex.cpow_one]

theorem fk_rearr {a b c E F : ℂ} (h : a * b = c) : a * E * (b * F) = c * E * F := by
  rw [← h]; ring

/-! ## The kernel after the substitution `y = Y / n` -/

theorem fk_integral_y_fourier_prof {s : ℂ} {n : ℕ} (hn : 1 ≤ n) (m C : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
      𝓕 (fkProf s (m / (C * y))) (n * y) = (n : ℂ)⁻¹ ^ 2 * DISoft.Kker s (m * n / C) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hsub := integral_comp_mul_left_Ioi (fun Y : ℝ => (n : ℂ)⁻¹ * ((Y : ℂ) *
    (Real.exp (-2 * Real.pi * Y) : ℂ) * 𝓕 (fkProf s (m * n / (C * Y))) Y)) 0 hn0
  simp only [mul_zero] at hsub
  have hpt : ∀ y : ℝ, (y : ℂ) * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
      𝓕 (fkProf s (m / (C * y))) (n * y) = (n : ℂ)⁻¹ * ((((n : ℝ) * y : ℝ) : ℂ) *
        (Real.exp (-2 * Real.pi * ((n : ℝ) * y)) : ℂ) *
          𝓕 (fkProf s (m * n / (C * ((n : ℝ) * y)))) ((n : ℝ) * y)) := by
    intro y
    have e1 : m * n / (C * (n * y)) = m / (C * y) := by
      rw [show C * (n * y) = (C * y) * n by ring, mul_div_mul_right _ _ hn0.ne']
    rw [e1, show -2 * Real.pi * ((n : ℝ) * y) = -2 * Real.pi * n * y by ring]
    push_cast
    field_simp
  simp_rw [hpt]
  rw [hsub, integral_const_mul, Complex.real_smul]
  have hK : ∫ Y in Set.Ioi (0 : ℝ), (Y : ℂ) * (Real.exp (-2 * Real.pi * Y) : ℂ) *
      𝓕 (fkProf s (m * n / (C * Y))) Y = DISoft.Kker s (m * n / C) := by
    unfold DISoft.Kker
    refine setIntegral_congr_fun measurableSet_Ioi (fun Y _ => ?_)
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [DISoft.kint, fkProf, smul_eq_mul]
    have ea : Complex.exp (((-2 * Real.pi * u * Y : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * Complex.I * Y * u) := by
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

/-! ## The terms of the unfolded inner product -/

/-- The `c`-th term of the unfolded inner product. -/
noncomputable def fkG (m n : ℕ) (s : ℂ) (c : ℕ) (y : ℝ) : ℂ :=
  (klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)) *
    ((y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
      ((y : ℂ) ^ (1 - s) * 𝓕 (fkProf s (m / (((c + 1 : ℕ) : ℝ) ^ 2 * y))) (n * y)))

theorem fk_aesm_gterm (m n : ℕ) (s : ℂ) (c : ℕ) :
    AEStronglyMeasurable (fkG m n s c) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have h1 : Measurable (fun y : ℝ => (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ)) := by
    fun_prop
  have h2 : Measurable (fun y : ℝ => (y : ℂ) ^ (1 - s)) := by fun_prop
  have h3 := fk_stronglyMeasurable_fourier_prof s n (m : ℝ) (((c + 1 : ℕ) : ℝ) ^ 2)
  exact (stronglyMeasurable_const.mul (h1.stronglyMeasurable.mul
    (h2.stronglyMeasurable.mul h3))).aestronglyMeasurable

theorem fk_gterm_eq {m n : ℕ} (s : ℂ) (c : ℕ) {y : ℝ} (hy : 0 < y) :
    fkG m n s c y = (klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)) *
      ((y : ℂ) * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
        𝓕 (fkProf s (m / (((c + 1 : ℕ) : ℝ) ^ 2 * y))) (n * y)) := by
  unfold fkG
  rw [fk_rearr (fk_cpow_mul_cpow_one_sub hy s)]

theorem fk_norm_gterm_le {m n : ℕ} {s : ℂ} (hs : 1 < s.re) (c : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖fkG m n s c y‖ ≤ ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) *
      (y * Real.exp (-2 * Real.pi * n * y) * ∫ t : ℝ, (1 + t ^ 2) ^ (-s.re)) := by
  rw [fk_gterm_eq s c hy, norm_mul]
  have hμ : 0 ≤ (m : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y) := by positivity
  have hF := fk_norm_fourier_prof_le (s := s) (by linarith) hμ (n * y)
  have hye : 0 ≤ y * Real.exp (-2 * Real.pi * n * y) := by positivity
  have hyn : ‖(y : ℂ) * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
      𝓕 (fkProf s (m / (((c + 1 : ℕ) : ℝ) ^ 2 * y))) (n * y)‖ ≤
      y * Real.exp (-2 * Real.pi * n * y) * ∫ t : ℝ, (1 + t ^ 2) ^ (-s.re) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hy, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hF hye
  exact mul_le_mul (norm_klT_cpow_le m n c s) hyn (norm_nonneg _) (by positivity)

theorem fk_integral_gterm {m n : ℕ} (hn : 1 ≤ n) (s : ℂ) (c : ℕ) :
    ∫ y in Set.Ioi (0 : ℝ), fkG m n s c y = (klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)) *
      ((n : ℂ)⁻¹ ^ 2 * DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => fk_gterm_eq (m := m) (n := n) s c hy),
    integral_const_mul, fk_integral_y_fourier_prof hn (m : ℝ) (((c + 1 : ℕ) : ℝ) ^ 2)]
  push_cast
  rfl

theorem fk_integrable_gterm {m n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) (c : ℕ) :
    Integrable (fkG m n s c) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hb : Integrable (fun y : ℝ => ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) *
      (y * Real.exp (-2 * Real.pi * n * y) * ∫ t : ℝ, (1 + t ^ 2) ^ (-s.re)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((fk_integrableOn_y_exp_n hn).mul_const _).const_mul _
  refine hb.mono' (fk_aesm_gterm m n s c) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy => fk_norm_gterm_le hs c hy

theorem fk_summable_integral_norm_gterm {m n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ => ∫ y in Set.Ioi (0 : ℝ), ‖fkG m n s c y‖) := by
  set K : ℝ := ∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-2 * Real.pi * n * y) *
    ∫ t : ℝ, (1 + t ^ 2) ^ (-s.re) with hKdef
  have hle : ∀ c : ℕ, ∫ y in Set.Ioi (0 : ℝ), ‖fkG m n s c y‖ ≤
      ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) * K := by
    intro c
    rw [hKdef, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) ?_ ?_
    · exact ((fk_integrableOn_y_exp_n hn).mul_const _).const_mul _
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy => fk_norm_gterm_le hs c hy
  exact Summable.of_nonneg_of_le (fun c => integral_nonneg fun y => norm_nonneg _) hle
    ((summable_shift_rpow (by linarith)).mul_right K)

theorem fk_integrable_tsum_gterm {m n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun y => ∑' c : ℕ, fkG m n s c y) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  set S : ℝ := ∑' c : ℕ, ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) with hSdef
  have hS : Summable (fun c : ℕ => ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re)) :=
    summable_shift_rpow (by linarith)
  have hb : Integrable (fun y : ℝ => S *
      (y * Real.exp (-2 * Real.pi * n * y) * ∫ t : ℝ, (1 + t ^ 2) ^ (-s.re)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((fk_integrableOn_y_exp_n hn).mul_const _).const_mul _
  refine hb.mono' (AEStronglyMeasurable.tsum fun c => fk_aesm_gterm m n s c) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  have hsum : Summable (fun c : ℕ => ‖fkG m n s c y‖) :=
    Summable.of_nonneg_of_le (fun c => norm_nonneg _) (fun c => fk_norm_gterm_le hs c hy')
      (hS.mul_right _)
  calc ‖∑' c : ℕ, fkG m n s c y‖ ≤ ∑' c : ℕ, ‖fkG m n s c y‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' c : ℕ, ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) *
          (y * Real.exp (-2 * Real.pi * n * y) * ∫ t : ℝ, (1 + t ^ 2) ^ (-s.re)) :=
        hsum.tsum_le_tsum (fun c => fk_norm_gterm_le hs c hy') (hS.mul_right _)
    _ = _ := by rw [tsum_mul_right]

/-! ## The diagonal term -/

theorem fk_diag_integral {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
        ((y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ))) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
        ((y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ)) =
        Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < 4 * Real.pi * n := by positivity
  have ha : 0 < (2 * s + 1).re := by simp; linarith
  have hpt : Set.EqOn (fun y : ℝ => (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
        ((y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ)))
      (fun y : ℝ => (y : ℂ) ^ ((2 * s + 1) - 1) *
        Complex.exp (-(((4 * Real.pi * n : ℝ) : ℂ) * (y : ℂ)))) (Set.Ioi 0) := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    have hE : ((Real.exp (-2 * Real.pi * n * y) : ℝ) : ℂ) *
        ((Real.exp (-2 * Real.pi * n * y) : ℝ) : ℂ) =
        Complex.exp (-(((4 * Real.pi * n : ℝ) : ℂ) * (y : ℂ))) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hY : (y : ℂ) ^ s * (y : ℂ) ^ s = (y : ℂ) ^ ((2 * s + 1) - 1) := by
      rw [← Complex.cpow_add _ _ hy0]
      congr 1
      ring
    calc (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
          ((y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ))
        = ((y : ℂ) ^ s * (y : ℂ) ^ s) * (((Real.exp (-2 * Real.pi * n * y) : ℝ) : ℂ) *
            ((Real.exp (-2 * Real.pi * n * y) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hY, hE]
  have hval := integral_cpow_mul_exp_neg_mul_Ioi ha hr
  have hval' : ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ ((2 * s + 1) - 1) *
      Complex.exp (-(((4 * Real.pi * n : ℝ) : ℂ) * (y : ℂ))) =
      Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1) := by
    rw [hval, DISoft.ofReal_one_div_cpow hr, mul_comm, show -(2 * s + 1) = -2 * s - 1 by ring]
    push_cast
    rfl
  have hne : Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1) ≠ 0 := by
    refine mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ha) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    have : (4 * (Real.pi : ℂ) * n) ≠ 0 := by
      have : ((4 * Real.pi * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      exact_mod_cast this
    exact this h.1
  have hint : IntegrableOn (fun y : ℝ => (y : ℂ) ^ ((2 * s + 1) - 1) *
      Complex.exp (-(((4 * Real.pi * n : ℝ) : ℂ) * (y : ℂ)))) (Set.Ioi 0) := by
    by_contra hni
    rw [integral_undef hni] at hval'
    exact hne hval'.symm
  refine ⟨hint.congr_fun hpt.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hval']

/-! ## Prop. A.2 -/

/-- The diagonal integrand. -/
noncomputable def fkD (m n : ℕ) (s : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
    (if m = n then (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0)

theorem fk_diag {m n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fkD m n s) (Set.Ioi 0) ∧ ∫ y in Set.Ioi (0 : ℝ), fkD m n s y =
      (if m = n then Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1) else 0) := by
  by_cases h : m = n
  · subst h
    have he : fkD m m s = fun y : ℝ => (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * m * y) : ℂ) *
        ((y : ℂ) ^ s * (Real.exp (-2 * Real.pi * m * y) : ℂ)) := by
      funext y
      rw [fkD, if_pos rfl]
    rw [he, if_pos rfl]
    exact fk_diag_integral hn hs
  · have he : fkD m n s = fun _ : ℝ => (0 : ℂ) := by
      funext y
      rw [fkD, if_neg h, mul_zero]
    rw [he, if_neg h]
    exact ⟨integrableOn_zero, by simp⟩

theorem fk_inner_PL2_eq_integral {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    ⟪PL2 n (conj s + 2), PL2 m s⟫_ℂ = ∫ y in Set.Ioi (0 : ℝ),
      (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) * fcoef n (poinc m s) y := by
  have hs2 : 1 < (conj s + 2).re := by simp; linarith
  obtain ⟨B, hB⟩ := poinc_bdd hm (σ₀ := s.re) (σ₁ := s.re) hs
  have h := inner_PL2_toL2 hn hs2 (stronglyMeasurable_poinc hm hs) (poinc_isModInv m s)
    (fun z => (hB s le_rfl le_rfl z).1)
  rw [show PL2 m s = toL2 (poinc m s) from rfl, h, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy0 : (0 : ℝ) < y := hy
  have harg : (y : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy0.le]; exact Real.pi_pos.ne
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  rw [show conj s + 2 - 2 = conj s by ring, Complex.cpow_conj _ _ harg, Complex.conj_conj,
    Complex.conj_ofReal]

/-- Prop. A.2 in Mathlib's inner-product convention. -/
theorem inner_PL2_kloosterman {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    ⟪PL2 n (conj s + 2), PL2 m s⟫_ℂ =
      (if m = n then Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1) else 0)
      + (n : ℂ)⁻¹ ^ 2 * ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
          * DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2) := by
  rw [fk_inner_PL2_eq_integral hm hn hs]
  have hpt : Set.EqOn (fun y : ℝ => (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) *
      fcoef n (poinc m s) y) (fun y => fkD m n s y + ∑' c : ℕ, fkG m n s c y) (Set.Ioi 0) := by
    intro y hy
    simp only [fkD]
    rw [fcoef_poinc hm hn hs hy, mul_add, ← tsum_mul_left]
    refine congrArg₂ (· + ·) rfl (tsum_congr fun c => ?_)
    unfold fkG
    ring
  have hD := fk_diag (m := m) hn hs
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hD.1 (fk_integrable_tsum_gterm hn hs),
    hD.2, ← integral_tsum_of_summable_integral_norm (fk_integrable_gterm hn hs)
      (fk_summable_integral_norm_gterm hn hs)]
  simp_rw [fk_integral_gterm hn s]
  rw [← tsum_mul_left]
  exact congrArg₂ (· + ·) rfl (tsum_congr fun c => by ring)

/-! ## Cor. A.5 -/

theorem summable_kloosterman_Kker {m n : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ => ‖klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
      * DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)‖) := by
  set KB : ℝ := (∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-2 * Real.pi * y)) *
    ∫ u : ℝ, (1 + u ^ 2) ^ (-s.re)
  have hle : ∀ c : ℕ, ‖klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
      * DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)‖ ≤
      ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) * KB := by
    intro c
    rw [norm_mul]
    exact mul_le_mul (norm_klT_cpow_le m n c s)
      (DISoft.norm_Kker_le (by linarith) (by positivity)) (norm_nonneg _) (by positivity)
  exact Summable.of_nonneg_of_le (fun c => norm_nonneg _) hle
    ((summable_shift_rpow (by linarith)).mul_right KB)

theorem summable_kloosterman_Kker_sub {m n : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ => ‖klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
      * (DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2) - DISoft.A s)‖) := by
  have h1 := summable_kloosterman_Kker (m := m) (n := n) hs
  have h2 := (summable_Zkl m n hs).norm.mul_right ‖DISoft.A s‖
  refine Summable.of_nonneg_of_le (fun c => norm_nonneg _) (fun c => ?_) (h1.add h2)
  rw [mul_sub]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul (klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)) (DISoft.A s)]

/-- Cor. A.5. -/
theorem aker_mul_Zkl {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    DISoft.A s * Zkl m n s = (n : ℂ) ^ 2 * ⟪PL2 n (conj s + 2), PL2 m s⟫_ℂ
      - (if m = n then (n : ℂ) ^ 2 * Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1)
          else 0)
      - ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
          * (DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2) - DISoft.A s) := by
  rw [inner_PL2_kloosterman hm hn hs]
  have hK := (summable_kloosterman_Kker (m := m) (n := n) hs).of_norm
  have hZ := summable_Zkl m n hs
  have hsub : ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
      * (DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2) - DISoft.A s) =
      (∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
        * DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)) -
      (∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)) * DISoft.A s := by
    rw [← tsum_mul_right, ← hK.tsum_sub (hZ.mul_right _)]
    exact tsum_congr fun c => by ring
  rw [hsub]
  unfold Zkl
  set S1 := ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
    * DISoft.Kker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)
  set S0 := ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn2 : (n : ℂ) ^ 2 * (n : ℂ)⁻¹ ^ 2 = 1 := by field_simp
  by_cases h : m = n
  · rw [if_pos h, if_pos h]
    linear_combination (-S1) * hn2
  · rw [if_neg h, if_neg h]
    linear_combination (-S1) * hn2

end DISoft.SR
