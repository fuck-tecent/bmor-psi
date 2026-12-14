import Conjectures.Tfc.Tf022Part01.BubbleRadial
import Conjectures.Tfc.Tf022Part01.UnitBallVolume
import Conjectures.Tfc.Tf022Part01.KelvinCovariance
import Mathlib.MeasureTheory.Constructions.HaarToSphere
open TfcTf000 SmallSetInteraction MeasureTheory Set Real
namespace CriticalScale
theorem bubble_origin {N : ℕ} (hn : 1≤N) {α A : ℝ} (ha : 0<α) (han : α<N) (hA : 0<A) :
    densityPotential N α (fun x => (1+‖x‖^2/A^2)^(-((N:ℝ)+α)/2)) 0 =
    A^α*(Real.Gamma (((N:ℝ)-α)/2)/((2:ℝ)^α*Real.Gamma (((N:ℝ)+α)/2))) := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let g := fun x : ℝ => x^(α-(N:ℝ))*(1+x^2/A^2)^(-((N:ℝ)+α)/2)
  have hdim : Module.finrank ℝ (Space N)=N := by simp [Space]
  have hnat : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by exact_mod_cast Nat.cast_sub hn (R:=ℝ)
  have hvol := integral_fun_norm_addHaar (volume : Measure (Space N)) g
  rw [hdim,nsmul_eq_mul,smul_eq_mul,unit_volume_real hn] at hvol
  have hrad : (∫ x in Ioi (0:ℝ), x^(N-1) • g x) =
      A^α*(ProbabilityTheory.beta (α/2) ((N:ℝ)/2)/2) := by
    rw [←radial_beta ha hn' hA]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change x^(N-1)* (x^(α-(N:ℝ))*(1+x^2/A^2)^(-((N:ℝ)+α)/2)) = _
    rw [←mul_assoc,←Real.rpow_natCast x (N-1),hnat,←Real.rpow_add hx]
    congr 2 <;> ring
  rw [hrad] at hvol
  have hrewrite : densityPotential N α (fun x => (1+‖x‖^2/A^2)^(-((N:ℝ)+α)/2)) 0 =
      rieszConstant N α * ∫ x : Space N, g ‖x‖ := by
    unfold densityPotential lebesgue
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [rieszKernel_eq_norm_rpow han,zero_sub,norm_neg,g,mul_assoc]
  rw [hrewrite,hvol,rieszConstant,ProbabilityTheory.beta,Real.Gamma_add_one (by positivity : 0<(N:ℝ)/2).ne',
    show α/2+(N:ℝ)/2=((N:ℝ)+α)/2 by ring]
  have hπ := (Real.rpow_pos_of_pos Real.pi_pos ((N:ℝ)/2)).ne'
  have h2 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) α).ne'
  have hG := (Real.Gamma_pos_of_pos (by positivity : 0<(N:ℝ)/2)).ne'
  have hGa := (Real.Gamma_pos_of_pos (by positivity : 0<α/2)).ne'
  field_simp
  <;> ring
end CriticalScale
