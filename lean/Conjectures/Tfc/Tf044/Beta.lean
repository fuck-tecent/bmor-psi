import Conjectures.Tfc.Tf022Part01.BubbleRadial
import Conjectures.Tfc.Tf022Part01.UnitBallVolume
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open TfcTf000 MeasureTheory Set Real CriticalScale
namespace TF44

theorem beta {N : ℕ} {A b : ℝ} (hn : 1 ≤ N) (ha : 0 < A) (hb : 0 < b) :
    Integrable (fun y : Space N => (A + ‖y‖^2)^(-((N:ℝ)/2+b))) volume ∧
    (∫ y : Space N, (A + ‖y‖^2)^(-((N:ℝ)/2+b))) =
      Real.pi^((N:ℝ)/2)*Real.Gamma b/Real.Gamma ((N:ℝ)/2+b)*A^(-b) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let g := fun x : ℝ => (A + x^2)^(-((N:ℝ)/2+b))
  have hdim : Module.finrank ℝ (Space N)=N := by simp [Space]
  have hnat : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by exact_mod_cast Nat.cast_sub hn (R:=ℝ)
  have hvol := integral_fun_norm_addHaar (volume : Measure (Space N)) g
  rw [hdim,nsmul_eq_mul,smul_eq_mul,unit_volume_real hn] at hvol
  have hrad : (∫ x in Ioi (0:ℝ), x^(N-1) • g x) =
      A^(-b)*(ProbabilityTheory.beta ((N:ℝ)/2) b/2) := by
    have hr := radial_beta hn' (show 0 < 2*b by positivity) (Real.sqrt_pos.mpr ha)
    rw [Real.sq_sqrt ha.le,show 2*b/2=b by ring,
      show (2*b+(N:ℝ))/2=(N:ℝ)/2+b by ring] at hr
    have he : A^(-b) = A^(-((N:ℝ)/2+b)) * (Real.sqrt A)^(N:ℝ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul ha.le,←Real.rpow_add ha]
      congr 1
      ring
    rw [he,mul_assoc,←hr,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    dsimp only [g,smul_eq_mul]
    rw [←Real.rpow_natCast x (N-1),hnat,show A+x^2=A*(1+x^2/A) by field_simp,
      Real.mul_rpow ha.le (by positivity : 0 ≤ 1+x^2/A)]
    ring
  have hG := Real.Gamma_pos_of_pos (by positivity : 0<(N:ℝ)/2)
  have hGa := Real.Gamma_pos_of_pos (by positivity : 0<(N:ℝ)/2+b)
  have hGb := Real.Gamma_pos_of_pos hb
  rw [hrad,ProbabilityTheory.beta,Real.Gamma_add_one (by positivity : 0<(N:ℝ)/2).ne'] at hvol
  have heq : (∫ x : Space N, g ‖x‖) =
      Real.pi^((N:ℝ)/2)*Real.Gamma b/Real.Gamma ((N:ℝ)/2+b)*A^(-b) := by
    rw [hvol]
    field_simp
  refine ⟨?_,heq⟩
  by_contra hi
  have ho := (integral_undef hi).symm.trans heq
  exact (show 0 < Real.pi^((N:ℝ)/2)*Real.Gamma b/Real.Gamma ((N:ℝ)/2+b)*A^(-b) by
    positivity).ne ho

end TF44
