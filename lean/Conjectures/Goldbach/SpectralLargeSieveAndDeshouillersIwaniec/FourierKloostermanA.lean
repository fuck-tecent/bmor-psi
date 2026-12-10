import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Step0
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Unfolding
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.PoincareL2
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KloostermanSum
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellin

/-!
# Fourier coefficients of the level-one Poincare series (bilinear_norms Lemma A.1)

The library expansion `gamma0_poincare_seed_fourier_eq` at level one, identity matrix, is
integrated against `e(-n x)` over one period.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal FourierTransform
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## The Kloosterman coefficient -/

theorem cusp_primitive_coefficient_eq_klT (c : ℕ) [NeZero c] (m n : ℕ) :
    cusp_primitive_coefficient c 1 1 0 (m : ℤ) (n : ℤ) = klT m n c := by
  have hsub : ∀ a b : ZMod 1, a = b := fun a b =>
    @Subsingleton.elim _ (ZMod.subsingleton_iff.mpr rfl) a b
  rw [klT_eq_kl, DISoft.kl_comm, DISoft.kl_eq_sum_units]
  unfold cusp_primitive_coefficient
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (0 : ZMod 1) (fun j _ hj => absurd (hsub j 0) hj)
    (fun h => absurd (Finset.mem_univ _) h)]
  dsimp only
  rw [if_pos (hsub _ _), one_mul]
  unfold DISoft.klPsiZ
  refine (?_ : _ = DISoft.klPsi c ((m : ℤ) * ((((u⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ℤ) +
    (n : ℤ) * (((u : ZMod c).val : ℕ) : ℤ))).trans (DISoft.klPsi_congr_zmod ?_)
  · unfold cuspHorizontalPhase DISoft.klPsi
    congr 1
    simp only [ZMod.val_zero]
    push_cast
    ring
  · push_cast
    simp only [ZMod.natCast_zmod_val]
    ring

/-! ## The profile -/

/-- The profile `(1+t^2)^(-s) e(-μ/(t+i))`. -/
noncomputable def fkProf (s : ℂ) (μ : ℝ) (t : ℝ) : ℂ :=
  ((1 + t ^ 2 : ℝ) : ℂ) ^ (-s) *
    Complex.exp (-2 * Real.pi * Complex.I * μ / ((t : ℂ) + Complex.I))

theorem fk_dampedHorocycleProfile_eq (μ : ℝ) (s : ℂ) (t : ℝ) :
    dampedHorocycleProfile (2 * Real.pi * μ) (2 * Real.pi * μ) s t = fkProf s μ t := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have htI : (t : ℂ) + Complex.I ≠ 0 := DISoft.u_add_I_ne_zero t
  have h1 : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  have key : -2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) / ((t : ℂ) + Complex.I) =
      -(2 * Real.pi * μ) * (1 + Complex.I * t) / (1 + (t : ℂ) ^ 2) := by
    rw [div_eq_div_iff htI h1]
    linear_combination (2 * (Real.pi : ℂ) * μ * t) * Complex.I_sq
  unfold dampedHorocycleProfile horocycleLogAmplitude horocycleDenominator fkProf
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hpos.ne'), ← Complex.ofReal_log hpos.le,
    ← Complex.exp_add, key]
  congr 1
  push_cast
  ring

/-! ## Orthogonality on one period -/

theorem fk_integral_phase_mul_exp (k : ℤ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, cuspHorizontalPhase ((k : ℝ) * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x)) = if k = (n : ℤ) then 1 else 0 := by
  have hpt : ∀ x : ℝ, cuspHorizontalPhase ((k : ℝ) * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x)) =
      Complex.exp ((2 * Real.pi * Complex.I * ((k - n : ℤ) : ℂ)) * x) := by
    intro x
    unfold cuspHorizontalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  split_ifs with h
  · rw [h, sub_self]
    simp
  · have hj : ((k - n : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr h
    have hc : 2 * Real.pi * Complex.I * ((k - n : ℤ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) hj
      exact_mod_cast Real.pi_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((k - n : ℤ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, ← Complex.exp_int_mul_two_pi_mul_I (k - n)]
      congr 1
      ring
    simp only [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

theorem fk_norm_exp_neg_I (n : ℕ) (x : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * n * x))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem fk_continuous_phase (k : ℝ) : Continuous (fun x : ℝ => cuspHorizontalPhase (k * x)) := by
  unfold cuspHorizontalPhase
  fun_prop

/-! ## The coefficient of the library expansion -/

/-- The coefficient of the `(c+1, k)` term of the library expansion at height `y`. -/
noncomputable def fkCoef (m : ℕ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) : ℂ :=
  haveI : NeZero (i.1 + 1) := ⟨Nat.succ_ne_zero i.1⟩
  cusp_primitive_coefficient (i.1 + 1) 1 1 0 (m : ℤ) i.2 * ((i.1 + 1 : ℕ) : ℂ) ^ (-2 * s) *
    (y : ℂ) ^ (1 - s) *
    𝓕 (dampedHorocycleProfile (2 * Real.pi * m / (((i.1 + 1 : ℕ) : ℝ) ^ 2 * y))
      (2 * Real.pi * ((m : ℤ) : ℝ) / (((i.1 + 1 : ℕ) : ℝ) ^ 2 * y)) s)
      ((i.2 : ℝ) * y / ((1 : ℕ) : ℝ))

theorem fk_summand_eq (m : ℕ) (s : ℂ) (x y : ℝ) (i : ℕ × ℤ) :
    cuspPositiveSeriesSummand 1 1 0 (m : ℤ) (2 * Real.pi * m) x y i s =
      fkCoef m s y i * cuspHorizontalPhase ((i.2 : ℝ) * x / ((1 : ℕ) : ℝ)) := rfl

theorem fk_kcoef_eq (m n : ℕ) (s : ℂ) (y : ℝ) (c : ℕ) :
    fkCoef m s y (c, (n : ℤ)) = klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) * (y : ℂ) ^ (1 - s) *
      𝓕 (fkProf s (m / (((c + 1 : ℕ) : ℝ) ^ 2 * y))) (n * y) := by
  unfold fkCoef
  dsimp only
  rw [cusp_primitive_coefficient_eq_klT]
  have e1 : 2 * Real.pi * (m : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y) =
      2 * Real.pi * ((m : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y)) := by ring
  have e2 : 2 * Real.pi * (((m : ℤ)) : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y) =
      2 * Real.pi * ((m : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y)) := by push_cast; ring
  have e3 : (((n : ℤ)) : ℝ) * y / ((1 : ℕ) : ℝ) = (n : ℝ) * y := by push_cast; ring
  rw [e1, e2, e3, show dampedHorocycleProfile _ _ s = fkProf s _ from
    funext (fk_dampedHorocycleProfile_eq _ s)]

/-- The `(c+1, k)` term times `e(-n x)`. -/
noncomputable def fkTerm (m n : ℕ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) (x : ℝ) : ℂ :=
  fkCoef m s y i * (cuspHorizontalPhase ((i.2 : ℝ) * x / ((1 : ℕ) : ℝ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * n * x)))

theorem fk_continuous_kterm (m n : ℕ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) :
    Continuous (fkTerm m n s y i) := by
  unfold fkTerm cuspHorizontalPhase
  fun_prop

theorem fk_norm_kterm (m n : ℕ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) (x : ℝ) :
    ‖fkTerm m n s y i x‖ = ‖fkCoef m s y i‖ := by
  unfold fkTerm
  rw [norm_mul, norm_mul, cusp_horizontal_phase_norm, fk_norm_exp_neg_I, mul_one, mul_one]

theorem fk_integral_kterm (m n : ℕ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) :
    ∫ x in (0 : ℝ)..1, fkTerm m n s y i x = fkCoef m s y i * if i.2 = (n : ℤ) then 1 else 0 := by
  unfold fkTerm
  rw [intervalIntegral.integral_const_mul]
  congr 1
  simp only [Nat.cast_one, div_one]
  exact fk_integral_phase_mul_exp i.2 n

/-! ## Lemma A.1 -/

theorem fk_summable_norm_kcoef {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    Summable (fun i : ℕ × ℤ => ‖fkCoef m s y i‖) := by
  obtain ⟨a, ha, ha1, hay⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ y :=
    ⟨min y 1, lt_min hy one_pos, min_le_right _ _, min_le_left _ _⟩
  have hκ : 0 < 2 * Real.pi * (m : ℝ) := two_pi_m_pos hm
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨C, -, hC⟩ := cusp_fourier_term_band_majorant_above 1 1 0 (m : ℤ) hm0
    (κ := 2 * Real.pi * m) (σ := s.re) (K := ‖s‖) (a := a) hκ.le (by linarith) (norm_nonneg s) ha ha1
  have hb : ∀ i : ℕ × ℤ, ‖fkCoef m s y i‖ ≤
      C * (((i.1 + 1 : ℕ) : ℝ) ^ (-s.re - 1 / 4) * (1 + (i.2 : ℝ) ^ 2)⁻¹) * y ^ (1 - s.re) := by
    intro i
    haveI : NeZero (i.1 + 1) := ⟨Nat.succ_ne_zero i.1⟩
    have h := hC (i.1 + 1) i.2 0 y s hay le_rfl le_rfl
    have hk : cuspFourierTerm (i.1 + 1) 1 1 0 (m : ℤ) i.2 (2 * Real.pi * m) 0 y s =
        fkCoef m s y i * cuspHorizontalPhase ((i.2 : ℝ) * 0 / ((1 : ℕ) : ℝ)) := rfl
    rw [hk, norm_mul, cusp_horizontal_phase_norm, mul_one] at h
    exact h
  have hS := ((summable_cusp_positive_series_majorant (σ := s.re) (by linarith)).mul_left C).mul_right
    (y ^ (1 - s.re))
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb hS

theorem fcoef_poinc_kcoef {m n : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    fcoef n (poinc m s) y =
      (if m = n then (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0)
      + ∑' c : ℕ, fkCoef m s y (c, (n : ℤ)) := by
  obtain ⟨a, ha, ha1, hay⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ y :=
    ⟨min y 1, lt_min hy one_pos, min_le_right _ _, min_le_left _ _⟩
  have hκ : 0 < 2 * Real.pi * (m : ℝ) := two_pi_m_pos hm
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsumK := fk_summable_norm_kcoef hm hs hy
  -- the library expansion on the line of height y
  have hexp : ∀ x : ℝ, poinc m s (upperHalfPlaneAt (x, y)) =
      ((1 : ℕ) : ℂ)⁻¹ * (∑' i : ℕ × ℤ, fkCoef m s y i *
          cuspHorizontalPhase ((i.2 : ℝ) * x / ((1 : ℕ) : ℝ))) +
        1 * (((y : ℂ) ^ s * ((Real.exp (-(2 * Real.pi * (m : ℝ)) * y) : ℝ) : ℂ)) *
          cuspHorizontalPhase (((m : ℤ) : ℝ) * x)) := by
    intro x
    have hz : a ≤ (upperHalfPlaneAt (x, y)).im := by
      rw [upperHalfPlaneAt_im (p := (x, y)) hy]; exact hay
    have h := gamma0_poincare_seed_fourier_eq 1 1 (m : ℤ) hm0 hκ ha hs (upperHalfPlaneAt (x, y)) hz
    have e11 : (1 : SL2Z) 1 1 = 1 := by simp
    have e10 : (1 : SL2Z) 1 0 = 0 := by simp
    simp only [one_smul] at h
    rw [e11, e10, if_pos (dvd_zero _), xy_upperHalfPlaneAt (p := (x, y)) hy] at h
    have hp : poinc m s (upperHalfPlaneAt (x, y)) = ∑' r : CosetIdx,
        dampedPoincareSeed (m : ℤ) (2 * Real.pi * m) s (r.out⁻¹ • upperHalfPlaneAt (x, y)) := rfl
    rw [hp, h]
    unfold expandedCuspWeight dampedCuspZeroRow
    dsimp only
    rw [max_eq_right hay]
    simp only [fk_summand_eq]
  have hpt : ∀ x : ℝ, poinc m s (upperHalfPlaneAt (x, y)) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x)) =
      (∑' i : ℕ × ℤ, fkTerm m n s y i x) +
        ((y : ℂ) ^ s * ((Real.exp (-(2 * Real.pi * (m : ℝ)) * y) : ℝ) : ℂ)) *
          (cuspHorizontalPhase (((m : ℤ) : ℝ) * x) *
            Complex.exp (-(2 * Real.pi * Complex.I * n * x))) := by
    intro x
    rw [hexp x]
    unfold fkTerm
    simp only [Nat.cast_one, inv_one, one_mul, div_one, add_mul]
    rw [← tsum_mul_right]
    refine congrArg₂ (· + ·) (tsum_congr fun i => ?_) ?_
    · ring
    · ring
  have hInt1 : IntervalIntegrable (fun x => ∑' i : ℕ × ℤ, fkTerm m n s y i x) volume 0 1 :=
    (continuous_tsum (fun i => fk_continuous_kterm m n s y i) hsumK
      (fun i x => (fk_norm_kterm m n s y i x).le)).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun x : ℝ =>
      ((y : ℂ) ^ s * ((Real.exp (-(2 * Real.pi * (m : ℝ)) * y) : ℝ) : ℂ)) *
        (cuspHorizontalPhase (((m : ℤ) : ℝ) * x) *
          Complex.exp (-(2 * Real.pi * Complex.I * n * x)))) volume 0 1 :=
    (continuous_const.mul ((fk_continuous_phase _).mul (by fun_prop))).intervalIntegrable 0 1
  have hex : ∫ x in (0 : ℝ)..1, ∑' i : ℕ × ℤ, fkTerm m n s y i x =
      ∑' i : ℕ × ℤ, ∫ x in (0 : ℝ)..1, fkTerm m n s y i x := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine (integral_tsum_of_summable_integral_norm (fun i => ?_) ?_).symm
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((fk_continuous_kterm m n s y i).intervalIntegrable 0 1)
    · have hn1 : ∀ i : ℕ × ℤ, ∫ x in Set.Ioc (0 : ℝ) 1, ‖fkTerm m n s y i x‖ = ‖fkCoef m s y i‖ := by
        intro i
        simp_rw [fk_norm_kterm]
        simp
      simp_rw [hn1]
      exact hsumK
  have hinj : Function.Injective (fun c : ℕ => ((c, (n : ℤ)) : ℕ × ℤ)) :=
    fun a b h => (Prod.mk.inj h).1
  have hsupp : Function.support (fun i : ℕ × ℤ => fkCoef m s y i * if i.2 = (n : ℤ) then 1 else 0)
      ⊆ Set.range (fun c : ℕ => ((c, (n : ℤ)) : ℕ × ℤ)) := by
    intro i hi
    by_cases h2 : i.2 = (n : ℤ)
    · exact ⟨i.1, Prod.ext rfl h2.symm⟩
    · exact (hi (by simp [h2])).elim
  have hre : ∑' i : ℕ × ℤ, fkCoef m s y i * (if i.2 = (n : ℤ) then 1 else 0) =
      ∑' c : ℕ, fkCoef m s y (c, (n : ℤ)) := by
    rw [← hinj.tsum_eq hsupp]
    simp
  unfold fcoef
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_add hInt1 hInt2,
    intervalIntegral.integral_const_mul, fk_integral_phase_mul_exp, hex]
  simp_rw [fk_integral_kterm]
  rw [hre]
  have hcast : ((m : ℤ) = (n : ℤ)) ↔ m = n := Nat.cast_inj
  by_cases h : m = n
  · rw [if_pos (hcast.mpr h), if_pos h, mul_one, add_comm]
    subst h
    rw [show -(2 * Real.pi * (m : ℝ)) * y = -2 * Real.pi * m * y by ring]
  · rw [if_neg (fun h' => h (hcast.mp h')), if_neg h, mul_zero, add_zero, zero_add]

/-- Lemma A.1: the `n`-th Fourier coefficient of `P_m(., s)` at height `y`. -/
theorem fcoef_poinc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) {y : ℝ}
    (hy : 0 < y) :
    fcoef n (poinc m s) y =
      (if m = n then (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0)
      + ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) * (y : ℂ) ^ (1 - s) *
          𝓕 (fkProf s (m / (((c + 1 : ℕ) : ℝ) ^ 2 * y))) (n * y) := by
  have _hn := hn
  rw [fcoef_poinc_kcoef hm hs hy]
  simp only [fk_kcoef_eq]

/-- Lemma A.1 with the profile written out. -/
theorem fcoef_poinc' {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) {y : ℝ}
    (hy : 0 < y) :
    fcoef n (poinc m s) y =
      (if m = n then (y : ℂ) ^ s * (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0)
      + ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) * (y : ℂ) ^ (1 - s) *
          𝓕 (fun t : ℝ => ((1 + t ^ 2 : ℝ) : ℂ) ^ (-s) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m / (((c + 1 : ℕ) : ℝ) ^ 2 * y) : ℝ) : ℂ) /
              ((t : ℂ) + Complex.I))) (n * y) :=
  fcoef_poinc hm hn hs hy

end DISoft.SR
