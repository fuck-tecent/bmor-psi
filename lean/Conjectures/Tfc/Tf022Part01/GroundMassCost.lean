import Conjectures.Tfc.Tf022Part01.CriticalMass
open TfcTf000 HardCap MeasureTheory
namespace CriticalScale
theorem ground_mass_cost {a : Parameters} {v : Profile a.N} (hg : IsGroundState a v) (hp : 1<a.p) (hq : 2≤a.q) :
    massL2 v+localLq a.q v=(2*a.p*a.N/a.alpha)*energy a v := by
  have ha := hg.isAdmissible.alpha_pos
  have hp0 : 0<a.p := by linarith
  have pp := hg.2.2.1.2.2
  rw [pohozaev_eq_localEnergy] at pp
  have id : interaction a v = (2*a.p*a.N/a.alpha)*energy a v := by
    rw [energy_eq_localEnergy,div_mul_eq_mul_div,eq_div_iff ha.ne']
    field_simp [hp0.ne'] at pp ⊢
    linear_combination -pp
  rw [←ground_moment_eq hg hp (by linarith),id]
theorem intermediate_moment {N : ℕ} {α p r q : ℝ} (hr2 : 2<r) (hrq : r<q)
    {v : Profile N} (hg : IsGroundState ⟨N,α,p,q⟩ v) : localLq r v ≤ massL2 v+localLq q v := by
  have hA := hg.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hq0 : 0<q := by linarith
  have hB := hg.isSolution.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hB' : Integrable (fun x => |v x|^q) (lebesgue N) := by simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hB
  have hA' : Integrable (fun x => |v x|^2) (lebesgue N) := hA
  unfold massL2 localLq absPow
  rw [←integral_add hA' hB']
  apply integral_mono_of_nonneg (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) (hA'.add hB')
  apply ae_of_all
  intro x
  change |v x|^r≤|v x|^2+|v x|^q
  rcases le_total |v x| 1 with hv|hv
  · have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (v x)) hv (by norm_num : (0:ℝ)≤2) hr2.le
    rw [Real.rpow_two] at hh
    exact hh.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le hv hrq.le).trans (le_add_of_nonneg_left (sq_nonneg _))
end CriticalScale
