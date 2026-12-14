import Conjectures.Tfc.Tf022Part01.KelvinCovariance
open EuclideanGeometry TfcTf000
namespace CriticalScale
noncomputable def orthogonalRadius {N : ℕ} (R : ℝ) (c : Space N) := Real.sqrt (R^2+‖c‖^2)
theorem normalized_shape_of_inversions {N : ℕ} {W : Profile N} (h0 : W 0=1)
    {m R : ℝ} (hR : 0<R) (hsym : ∀ c : Space N, c≠0 → W 0=kelvin m c (orthogonalRadius R c) W 0)
    (x : Space N) : W x=(1+‖x‖^2/R^2)^(-m/2) := by
  by_cases hx : x=0
  · simp [hx,h0]
  let t := R^2/‖x‖^2
  have hx0 := norm_pos_iff.mpr hx
  have ht : 0<t := div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hx0)
  let c := (-t) • x
  have hnorm : ‖c‖=t*‖x‖ := by simp only [c,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht]
  have hc : c≠0 := norm_pos_iff.mp (hnorm ▸ mul_pos ht hx0)
  let S := orthogonalRadius R c
  have hS : 0<S := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg _))
  have hsq : S^2=R^2+‖c‖^2 := Real.sq_sqrt (by positivity)
  have hd : 0<‖c‖ := norm_pos_iff.mpr hc
  have hcoef : (S/‖c‖)^2=1+‖x‖^2/R^2 := by
    rw [div_pow,hsq,hnorm]
    dsimp [t]
    field_simp [hR.ne',hx0.ne'] <;> ring
  have him : inversion c S (0:Space N)=x := by
    change (S/dist 0 c)^2 • ((0:Space N)-c)+c=x
    rw [dist_zero_left,zero_sub,hcoef,show -c=t • x by simp [c],smul_smul]
    change _ + (-t) • x=x
    rw [←add_smul]
    have H : (1+‖x‖^2/R^2)*t+(-t)=1 := by dsimp [t]; field_simp [hR.ne',hx0.ne']; ring
    rw [H,one_smul]
  have hh := hsym c hc
  change W 0=(S/dist 0 c)^m*W (inversion c S 0) at hh
  rw [h0,dist_zero_left,him] at hh
  have hbase := div_pos hS hd
  have hpower : (S/‖c‖)^m=(1+‖x‖^2/R^2)^(m/2) := by
    rw [←hcoef,←Real.rpow_two,←Real.rpow_mul hbase.le]
    congr 1; ring
  rw [hpower] at hh
  have hpos : 0<1+‖x‖^2/R^2 := by positivity
  rw [neg_div,Real.rpow_neg hpos.le,←one_div]
  apply (eq_div_iff (Real.rpow_pos_of_pos hpos _).ne').2
  simpa [mul_comm] using hh.symm
end CriticalScale
