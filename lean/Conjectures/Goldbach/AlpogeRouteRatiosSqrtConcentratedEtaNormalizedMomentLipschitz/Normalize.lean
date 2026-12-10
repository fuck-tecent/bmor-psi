import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaNormalizedMomentLipschitz.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay.Atom

namespace EtaMoment
open MeasureTheory Set AnchoredDecay
noncomputable section
def weight (N p θ u : ℝ) : ℂ := ((X N u)^p : ℝ) * Complex.exp (c θ*(X N u:ℂ))
def F (N p θ a η : ℝ) (z : ℝ → ℂ) (u : ℝ) :=
  (t η u:ℂ)*(z u+(bg a u:ℂ))*weight N p θ u
def J (N : ℝ) (j : ℕ) (θ a η : ℝ) (z : ℝ → ℂ) :=
  ∫ u in Ioi (0:ℝ), ((ZeroLaplace.gap η u:ℂ)*z u+(ZeroLaplace.density (1/2+a+η) (3+a) u:ℂ))*
    weight N (1+η+(j:ℝ)) θ u

theorem weight_norm {N : ℝ} (hN : 0<N) (p θ u : ℝ) : ‖weight N p θ u‖ = E N p u := by
  have h := atom_norm hN p 0 θ u
  rw [split_atom hN] at h
  simpa [weight] using h

theorem normalize {N : ℝ} (hN : 0<N) (j : ℕ) (θ a η : ℝ) (z : ℝ → ℂ) :
    ((N^η:ℝ):ℂ)*J N j θ a η z = ∫ u in Ioi (0:ℝ), F N (1+(j:ℝ)) θ a η z u := by
  unfold J
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  have hx := x_pos hN u
  have hNpow : N^η*(X N u)^η = Real.exp (η*u) := by
    rw [← Real.mul_rpow hN.le hx.le,show N*X N u=Real.exp u by unfold X;field_simp,← Real.exp_mul,mul_comm]
  have hW : N^η*(X N u)^(1+η+(j:ℝ)) = Real.exp (η*u)*(X N u)^(1+(j:ℝ)) := by
    rw [show 1+η+(j:ℝ) = η+(1+(j:ℝ)) by ring, Real.rpow_add hx,← mul_assoc,hNpow]
  have he : Real.exp (η*u)*ZeroLaplace.gap η u = t η u := by
    unfold ZeroLaplace.gap t
    rw [mul_sub,← Real.exp_add,← Real.exp_add,show η*u+ -η*u=0 by ring,Real.exp_zero]
    congr 2 <;> ring
  have hb : Real.exp (η*u)*ZeroLaplace.density (1/2+a+η) (3+a) u = t η u*bg a u := by
    unfold ZeroLaplace.density t bg den
    rw [← mul_div_assoc,mul_sub,← Real.exp_add,← Real.exp_add,← mul_div_assoc,sub_mul,one_mul,← Real.exp_add]
    congr 2 <;> congr 1 <;> ring
  have hWc := congrArg Complex.ofReal hW
  have hec := congrArg Complex.ofReal he
  have hbc := congrArg Complex.ofReal hb
  simp only [Complex.ofReal_mul] at hWc hec hbc
  unfold F weight
  linear_combination (norm := ring_nf)
    ((ZeroLaplace.gap η u:ℂ)*z u+(ZeroLaplace.density (1/2+a+η) (3+a) u:ℂ))*
      Complex.exp (c θ*(X N u:ℂ))*hWc +
    z u*(((X N u)^(1+(j:ℝ)):ℝ):ℂ)*Complex.exp (c θ*(X N u:ℂ))*hec +
    (((X N u)^(1+(j:ℝ)):ℝ):ℂ)*Complex.exp (c θ*(X N u:ℂ))*hbc
end
end EtaMoment
