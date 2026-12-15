import Conjectures.Goldbach.Anon16Fermat5p19.ArchLog
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace Fermat519.Mixed
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
open scoped Classical Real

variable {K : Type*} [Field K] [NumberField K]

lemma cpow_bump (s : ℂ) (x : ℝ) :
    (Real.exp x : ℂ) * (Real.exp x : ℂ) ^ (s-1) = Complex.exp (↑x * s) := by
  have h : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  have he := Complex.cpow_add (s-1) 1 h
  rw [sub_add_cancel, Complex.cpow_one] at he
  rw [mul_comm, ← he, Complex.cpow_def_of_ne_zero h, ← Complex.ofReal_log (Real.exp_pos x).le,
    Real.log_exp]

lemma gamma_exp {a : ℂ} (ha : 0 < a.re) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, Complex.exp (↑x * a - ↑r * ↑(Real.exp x))) =
      (1 / (r:ℂ)) ^ a * Complex.Gamma a := by
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr, ← integral_comp_exp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.real_smul, ← mul_assoc, cpow_bump, ← Complex.exp_add, sub_eq_add_neg]

def placeTerm (m : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (↑x * m * s - ↑(π * (m:ℝ)) * ((Real.exp x : ℂ)^2))

def placeGamma (m : ℕ) (s : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * ((1 / ↑(π * (m:ℝ))) ^ ((m:ℂ)*s/2) * Complex.Gamma ((m:ℂ)*s/2))

lemma hmre {m : ℕ} (hm : m ≠ 0) {s : ℂ} (hs : 0 < s.re) : 0 < ((m:ℂ)*s/2).re := by
  simp only [Complex.div_ofNat_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]
  positivity

theorem integral_placeTerm {m : ℕ} (hm : m ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    (∫ x : ℝ, placeTerm m s x) = placeGamma m s := by
  let a : ℂ := m*s/2
  let r : ℝ := π * (m:ℝ)
  have hr : 0 < r := mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
  let g : ℝ → ℂ := fun x => Complex.exp (↑x*a - ↑r * ↑(Real.exp x))
  have he : placeTerm m s = fun x => g (2*x) := by
    ext x : 1
    unfold placeTerm g a r
    rw [two_mul, Real.exp_add, Complex.ofReal_add, Complex.ofReal_mul (Real.exp x)]
    congr 1
    ring
  rw [he, Measure.integral_comp_mul_left, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  exact congrArg ((2:ℂ)⁻¹ * ·) (gamma_exp (hmre hm hs) hr)

lemma placeGamma_ne_zero {m : ℕ} (hm : m ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    placeGamma m s ≠ 0 := by
  have hr : (π * (m:ℝ)) ≠ 0 := mul_ne_zero Real.pi_pos.ne' (Nat.cast_ne_zero.mpr hm)
  exact mul_ne_zero (by norm_num) (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (.inl (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr hr))))
      (Complex.Gamma_ne_zero_of_re_pos (hmre hm hs)))

def gammaProd (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ v : InfinitePlace K, placeGamma v.mult s

lemma gammaProd_ne_zero (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    gammaProd K s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => placeGamma_ne_zero mult_ne_zero hs

def archProd (s : ℂ) (y : InfinitePlace K → ℝ) := ∏ v, placeTerm v.mult s (y v)

lemma integral_archProd (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    (∫ y : InfinitePlace K → ℝ, archProd s y) = gammaProd K s := by
  rw [show (∫ y : InfinitePlace K → ℝ, archProd s y) = ∏ v : InfinitePlace K,
      ∫ x : ℝ, placeTerm v.mult s x from integral_fintype_prod_volume_eq_prod
        (fun v : InfinitePlace K => placeTerm v.mult s)]
  exact Finset.prod_congr rfl (fun _ _ => integral_placeTerm mult_ne_zero hs)

end
end Fermat519.Mixed
