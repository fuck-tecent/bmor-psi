import Conjectures.Tfc.Tf024.ScaledIntegral
import Conjectures.Tfc.Tf024.PositiveField
open MeasureTheory TfcTf000 SolutionRegularity
namespace HardCap
theorem potential_from_density_power {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    {d C : ℝ} (hd : a.alpha < d) (hdN : d < a.N) (hC : 0 ≤ C)
    (heu : ∀ᵐ y ∂lebesgue a.N, absPow a.p u y ≤ C*‖y‖^(-d))
    {x : Space a.N} (hx : x ≠ 0) :
    potential a u x ≤ (rieszConstant a.N a.alpha*C*massMajorant a.N ((a.N:ℝ)-a.alpha) d)*
      ‖x‖^(a.alpha-d) := by
  have ha := h.isAdmissible
  let k := (a.N:ℝ)-a.alpha
  have hk : 0<k := sub_pos.mpr ha.alpha_lt_N
  have hkN : k<a.N := sub_lt_self _ ha.alpha_pos
  have ht : (a.N:ℝ)<k+d := by dsimp [k]; linarith
  obtain ⟨hi,hb⟩ := scaled_row_integral ha.1 hk (ha.alpha_pos.trans hd) hkN hdN ht hx
  have hc := (rieszConstant_pos ha.alpha_pos ha.alpha_lt_N).le
  obtain ⟨s,hs,hI⟩ := exists_supercritical_power ha h.isSolution
  obtain ⟨_,_,rows⟩ := potential_bounded_of_supercritical_power ha h.isSolution.1 hs hI
  calc
    _ ≤ ∫ y, (rieszConstant a.N a.alpha*C)*powerRow k d x y ∂lebesgue a.N := by
      apply integral_mono_ae (rows x).1 (hi.const_mul _)
      filter_upwards [heu] with y hy
      rw [rieszKernel_eq_norm_rpow ha.alpha_lt_N]
      have he : a.alpha-(a.N:ℝ) = -k := by dsimp [k]; ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left hy (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))).trans_eq (by unfold powerRow; ring)
    _ ≤ (rieszConstant a.N a.alpha*C)*(‖x‖^((a.N:ℝ)-k-d)*massMajorant a.N k d) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (mul_nonneg hc hC)
    _ = _ := by
      have he : (a.N:ℝ)-k-d=a.alpha-d := by dsimp [k]; ring
      rw [he]; ring
end HardCap
