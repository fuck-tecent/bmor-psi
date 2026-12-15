import Conjectures.Goldbach.Anon16Fermat5p19.MixedDiag
import Conjectures.Goldbach.Anon16Fermat5p19.MixedPoisson
import Conjectures.Goldbach.Anon16Fermat5p19.MixedNorm

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped nonZeroDivisors Classical ComplexConjugate Real
open Fermat519.Poisson
variable {K : Type*} [Field K] [NumberField K]

theorem arch_square (t : InfinitePlace K → ℝ) (x : mixedSpace K) :
    ‖embedEucl K (diag (scaleWeight t) x)‖^2 =
      ∑ v : InfinitePlace K, (v.mult:ℝ) * (t v * normAtPlace v x)^2 := by
  rw [embedEucl_sq, sum_eq_sum_add_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_real,scaleWeight_real,mult_isReal,normAtPlace_apply_of_isReal i.prop,
      Nat.cast_one,one_mul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_complex,scaleWeight_complex,mult_isComplex,normAtPlace_apply_of_isComplex i.prop,
      Nat.cast_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_pow,mul_assoc]

theorem dual_square (t : InfinitePlace K → ℝ) (x : mixedSpace K) :
    ‖embedEucl K (diag (scaleWeight t)⁻¹ (dualCoord x))‖^2 =
    ‖embedEucl K (diag (scaleWeight t⁻¹) x)‖^2 := by
  rw [embedEucl_sq,embedEucl_sq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_real,diag_real,Pi.inv_apply,scaleWeight_real,scaleWeight_real,Pi.inv_apply]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_complex,diag_complex,Pi.inv_apply,scaleWeight_complex,scaleWeight_complex,
        Pi.inv_apply]
    change ‖((↑((Real.sqrt 2 * t i.val)⁻¹) : ℂ) * (2 * conj (x.2 i)))‖^2 = _
    have hs : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      have hx := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
      calc
        _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [hx]
        _ = _ := inv_mul_cancel_left₀ (by positivity : Real.sqrt 2 ≠ 0) _
    rw [mul_inv,Complex.ofReal_mul,mul_mul_mul_comm,←Complex.ofReal_ofNat,← Complex.ofReal_mul,hs,
        Complex.ofReal_mul,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_conj,mul_assoc]

def archTerm (t : InfinitePlace K → ℝ) (z : K) : ℂ :=
  Complex.exp (-(↑π:ℂ) * ↑(∑ v : InfinitePlace K, (v.mult:ℝ) * (t v * v z)^2))

theorem gauss_arch (t : InfinitePlace K → ℝ) (z : K) :
    gauss (embedEucl K (diag (scaleWeight t) (mixedEmbedding K z))) = archTerm t z := by
  unfold gauss archTerm
  rw [←Complex.ofReal_pow,arch_square]
  simp only [normAtPlace_apply]

theorem gauss_dual (t : InfinitePlace K → ℝ) (z : K) :
    gauss (embedEucl K (diag (scaleWeight t)⁻¹ (dualCoord (mixedEmbedding K z)))) =
      archTerm t⁻¹ z := by
  rw [←gauss_arch]
  unfold gauss
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow,dual_square]

def idealTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : InfinitePlace K → ℝ) : ℂ :=
  ∑' z : (I : Submodule (𝓞 K) K), archTerm t z

theorem idealTheta_sum (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) :
    Summable (fun z : (I : Submodule (𝓞 K) K) => archTerm t z) := by
  have h := ideal_summable I (tilted (scaleWeight_pos ht))
  simp only [tilted_apply,gauss_arch] at h
  exact h

theorem idealTheta_inversion (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) :
    idealTheta I t = ↑((cNorm I * archFactor t)⁻¹ : ℝ) * idealTheta (dualI I) t⁻¹ := by
  have hh := scaleWeight_pos ht
  have h := ideal_poisson I (tilted hh) (tilted (t:=(scaleWeight t)⁻¹)
    (fun v => inv_pos.mpr (hh v))) (inv_pos.mpr (archFactor_pos hh))
     (tilted_vol hh) (tilted_dual hh)
  simp only [tilted_apply,gauss_arch,gauss_dual,archFactor,covolume_scaleWeight] at h
  exact h

end
end Fermat519.Mixed
