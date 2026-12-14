import Conjectures.Tfc.Tf004.SolutionRegularity
namespace HardCap
open TfcTf000 MeasureTheory SolutionRegularity
theorem field_pos {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (x : Space a.N) :
    0 < potential a u x := by
  have ha := h.isAdmissible
  obtain ⟨s,hs,hi⟩ := exists_supercritical_power ha h.isSolution
  obtain ⟨_,_,rows⟩ := potential_bounded_of_supercritical_power ha h.isSolution.1 hs hi
  letI : Nonempty (Fin a.N) := ⟨⟨0,ha.N_pos⟩⟩
  have nn (y : Space a.N) : 0 ≤ rieszKernel a.N a.alpha (x-y)*absPow a.p u y :=
    mul_nonneg (rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N _) (Real.rpow_nonneg (abs_nonneg _) _)
  refine lt_of_le_of_ne (integral_nonneg nn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nn) (rows x).1).1 he.symm
  apply h.isSolution.2.2.1
  have hne : ∀ᵐ y ∂lebesgue a.N, y ≠ x := by
    simpa only [lebesgue] using (volume : Measure (Space a.N)).ae_ne x
  filter_upwards [hz,hne] with y hy hxy
  change u y = 0
  by_contra hny
  apply (mul_pos (rieszKernel_pos_of_ne_zero ha.alpha_pos ha.alpha_lt_N (sub_ne_zero.mpr hxy.symm))
    (Real.rpow_pos_of_pos (abs_pos.mpr hny) a.p)).ne' hy
end HardCap
