import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.ConcentratedMellinKernel

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

/-!
# The Laplace profile for the square-root weight

Specialize `ConcentratedKernel84.transform_eq` in
`AlpogeRouteRatiosSqrtConcentratedMellinKernel.lean` (b564aee40)
at s = 3/2 on the vertical line of real part one.
-/

open MeasureTheory ConcentratedKernel84

private lemma gamma_three_halves :
    Complex.Gamma ((3/2 : ℝ) : ℂ) = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
  rw [show ((3/2:ℝ):ℂ) = 1/2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_div,
      Complex.ofReal_cpow Real.pi_pos.le]
  push_cast
  ring

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ =>
      ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*(1-((2*Real.pi*b : ℝ) : ℂ)*Complex.I)^((-(3/2 : ℝ)) : ℂ)
    Continuous V ∧ ∀ b : ℝ,
      V b = ∫ u : ℝ in Set.Ioi (0 : ℝ),
        (Real.sqrt u*Real.exp (-u) : ℝ)*e (b*u)) := by
  intro e V
  let z (b : ℝ) := 1 - ((2*Real.pi*b : ℝ) : ℂ)*Complex.I
  have hz (b : ℝ) : 0 < (z b).re := by simp [z]
  constructor
  · have h : Continuous z := by unfold z; fun_prop
    exact continuous_const.mul (h.cpow continuous_const
      (fun b => Complex.mem_slitPlane_iff.mpr (Or.inl (hz b))))
  intro b
  have ht := transform_eq (s := ((3/2 : ℝ) : ℂ)) (by norm_num) (hz b)
  rw [gamma_three_halves, mul_comm, ← Complex.ofReal_neg] at ht
  refine ht.symm.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  have hs : (u : ℂ) ^ (((3/2 : ℝ) : ℂ) - 1) = (Real.sqrt u : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hu'.le]
    norm_num
  have hr : -z b * (u : ℂ) = ((-u : ℝ) : ℂ) + ((2*Real.pi*(b*u) : ℝ) : ℂ)*Complex.I := by
    unfold z
    push_cast
    ring
  rw [kernel, hs, hr, Complex.exp_add, ← Complex.ofReal_exp]
  simp only [e, Complex.ofReal_mul, mul_assoc]

end LaplaceMajorModelPackage
