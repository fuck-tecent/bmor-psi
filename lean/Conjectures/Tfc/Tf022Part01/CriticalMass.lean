import Conjectures.Tfc.Tf022Part01.FrozenScale
import Conjectures.Tfc.Tf022Part01.UniformMoments
import Conjectures.Tfc.Tf000.Covariance
open MeasureTheory Filter TfcTf000 HardCap
open scoped Topology
namespace CriticalScale
theorem scaled_moment {N : ℕ} (u : Profile N) (s : ℝ) {M l : ℝ} (hM : 0<M) (hl : 0<l) :
    localLq s (fun x => u (l • x)/M)=M^(-s)*l^(-(N:ℝ))*localLq s u := by
  have h : localLq s (fun x => u (l • x)/M)=M^(-s)*localLq s (dilate l⁻¹ u) := by
    unfold localLq
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    simp only [absPow,dilate,inv_inv,abs_div,abs_of_pos hM,Real.div_rpow (abs_nonneg _) hM.le,Real.rpow_neg hM.le]
    ring
  rw [h,localLq_dilate s u (inv_pos.mpr hl),Real.rpow_neg hl.le,Real.rpow_natCast,inv_pow]
  ring

theorem critical_moment_identity {N : ℕ} {α p r q M : ℝ} (ha : 0<α) (hn : 0<(N:ℝ))
    (hr : r=2*N*p/((N:ℝ)+α)) (hM : 0<M) (u : Profile N) :
    let l := M^((q-2*p)/α)
    localLq r (fun x => u (l • x)/M)=M^(-((N:ℝ)/α)*(q-r))*localLq r u := by
  intro l
  rw [scaled_moment u r hM (Real.rpow_pos_of_pos hM _)]
  congr 1
  rw [←Real.rpow_mul hM.le,←Real.rpow_add hM]
  congr 1; rw [hr]; field_simp [ha.ne',(add_pos hn ha).ne']; ring
theorem critical_moment_bound {N : ℕ} {α p r q : ℝ} (hn : 1≤N) (ha : 0<α) (hr : r=2*N*p/((N:ℝ)+α))
    (hr2 : 2<r) (hrq : r<q) (hp : 2<p) {v : Profile N} (hg : IsGroundState ⟨N,α,p,q⟩ v)
    {M : ℝ} (hM : 1≤M) :
    let l := M^((q-2*p)/α)
    localLq r (fun x => v (l • x)/M) ≤ momentBound N α p := by
  intro l
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hA := hg.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hq0 : 0<q := by linarith
  have hB := hg.isSolution.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hB' : Integrable (fun x => |v x|^q) (lebesgue N) := by simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using hB
  have hA' : Integrable (fun x => |v x|^2) (lebesgue N) := hA
  have hbound : localLq r v ≤ massL2 v+localLq q v := by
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
  have hpos := zero_lt_one.trans_le hM
  rw [critical_moment_identity ha hn0 hr hpos]
  have he : M^(-((N:ℝ)/α)*(q-r))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hM
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hn0.le ha.le)) (sub_nonneg.mpr hrq.le))
  exact (mul_le_of_le_one_left (localLq_nonneg r v) he).trans
    (hbound.trans (ground_uniform_moments (a:=⟨N,α,p,q⟩) hg (by linarith) (by change 2≤q; linarith)))
end CriticalScale
