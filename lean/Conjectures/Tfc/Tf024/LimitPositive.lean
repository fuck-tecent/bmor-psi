import Conjectures.Tfc.Tf024.LimitTail
open TfcTf000 MeasureTheory Filter PotentialRegularity SmallSetInteraction
open scoped Topology
namespace HardCap
theorem positive_limit_field {N : ℕ} (hn : 1≤N) {α p : ℝ} (ha : 0<α) (han : α<N) (hp : 0<p)
    {u : Profile N} (hu : Continuous u) (h0 : u 0=1) (hc : ∀ x, |u x|≤1)
    (hi : Integrable (absPow p u) (lebesgue N)) (x : Space N) :
    0<potential ⟨N,α,p,0⟩ u x := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hb : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x 2 → ‖absPow p u y‖≤1 := ae_of_all _ fun y _ => by
    rw [absPow,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (hc y) hp.le
  have row := (densityPotential_clipped_error hn ha han hi (by norm_num : (0:ℝ)<2) zero_le_one hb
    (δ:=1) zero_lt_one (by norm_num) (x:=x) (by norm_num)).1
  have hnn y : 0≤rieszKernel N α (x-y)*absPow p u y :=
    mul_nonneg (rieszKernel_nonneg ha han _) (Real.rpow_nonneg (abs_nonneg _) _)
  refine lt_of_le_of_ne (integral_nonneg hnn) ?_
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) row).1 h.symm
  have hne : ∀ᵐ y ∂lebesgue N, y≠x := volume.ae_ne x
  have he : u =ᵐ[(volume : Measure (Space N))] fun _ => 0 := by
    filter_upwards [hz,hne] with y hy hxy
    by_contra hny
    exact (mul_pos (rieszKernel_pos_of_ne_zero ha han (sub_ne_zero.mpr hxy.symm))
      (Real.rpow_pos_of_pos (abs_pos.mpr hny) p)).ne' hy
  have hbad := congrFun (Measure.eq_of_ae_eq he hu continuous_const) 0
  rw [h0] at hbad
  norm_num at hbad
end HardCap
