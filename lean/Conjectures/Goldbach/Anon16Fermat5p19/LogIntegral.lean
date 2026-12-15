import Conjectures.Goldbach.Anon16Fermat5p19.ArchShift
import Conjectures.Goldbach.Anon16Fermat5p19.LogIsom
import Conjectures.Goldbach.Anon16Fermat5p19.PlaceGamma

namespace Fermat519.Mixed
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical Real

variable {K : Type*} [Field K] [NumberField K]

lemma archProd_eq (s : ℂ) (y : InfinitePlace K → ℝ) :
    archProd s y = Complex.exp (↑(rad y)*s -
      (↑π:ℂ) * ↑(∑ v, (v.mult:ℝ) * (Real.exp (y v))^2)) := by
  unfold archProd placeTerm rad
  rw [← Complex.exp_sum, Finset.sum_sub_distrib, Complex.ofReal_sum,
    Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]

lemma archProd_κ (s : ℂ) (p : ℝ × logSpace K) :
    archProd s (κ K p) = Complex.exp (↑p.1*s) *
      Complex.exp (-(↑π:ℂ) * ↑(∑ v, (v.mult:ℝ) * (scal p.1 p.2 v)^2)) := by
  rw [archProd_eq, ← Complex.exp_add, neg_mul, ← sub_eq_add_neg]
  change Complex.exp (↑(rad (coordMap K p))*s - _) = _
  rw [rad_coordMap]
  rfl

def orbitKernel (I : Frac K) (s : ℂ) (z : K) (p : ℝ × logSpace K) : ℂ :=
  Complex.exp (↑p.1*s) * archTerm (scal (p.1 - Real.log (cNorm I)) p.2) z

lemma orbitKernel_eq (I : Frac K) (s : ℂ) {z : K} (hz : z ≠ 0) (p : ℝ × logSpace K) :
    orbitKernel I s z p = (↑(cNorm I / normA z):ℂ)^s *
      archProd s (κ K (p + (-Real.log (cNorm I / normA z),logShift z))) := by
  have hp := div_pos (cNorm_pos I) (normA_pos hz)
  rw [orbitKernel, archTerm, archProd_κ, Prod.fst_add, Prod.snd_add,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le, ← mul_assoc,
    ← Complex.exp_add (↑(Real.log (cNorm I / normA z))*s),
    Complex.ofReal_add, Complex.ofReal_neg, ← add_mul, add_comm p.2]
  dsimp only
  have h : ∀ v, scal (p.1 - Real.log (cNorm I)) p.2 v * v z =
      scal (p.1 + -Real.log (cNorm I / normA z)) (logShift z + p.2) v := by
    intro v
    rw [← scal_shift hz, Real.log_div (cNorm_pos I).ne' (normA_pos hz).ne']
    congr 2; ring
  simp_rw [h]
  rw [add_comm (p.1:ℂ), ← add_assoc, add_neg_cancel, zero_add]

theorem integral_orbitKernel (I : Frac K) {s : ℂ} (hs : 0 < s.re) {z : K} (hz : z ≠ 0) :
    (∫ p : ℝ × logSpace K, orbitKernel I s z p) =
      (↑(cNorm I / normA z):ℂ)^s * (logJac K:ℂ) * gammaProd K s := by
  have := logProdHaar K
  simp_rw [orbitKernel_eq I s hz]
  rw [integral_const_mul, integral_add_right_eq_self
    (fun p => archProd s (κ K p)) (-Real.log (cNorm I / normA z),logShift z),
    κ_integral, integral_archProd K hs, mul_assoc]

theorem integrable_orbitKernel (I : Frac K) {s : ℂ} (hs : 0 < s.re) {z : K} (hz : z ≠ 0) :
    Integrable (orbitKernel I s z) := by
  by_contra h
  have he := integral_undef h
  rw [integral_orbitKernel I hs hz] at he
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (.inl (Complex.ofReal_ne_zero.mpr (div_pos (cNorm_pos I) (normA_pos hz)).ne')))
    (Complex.ofReal_ne_zero.mpr (logJac_pos K).ne')) (gammaProd_ne_zero K hs) he

end
end Fermat519.Mixed
