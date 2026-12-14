import Conjectures.Tfc.Tf024.ZeroSet
import Conjectures.Tfc.Tf024.PositiveField
open TfcTf000 MeasureTheory SolutionRegularity
open scoped ENNReal
namespace HardCap
theorem ground_positive {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (hp : a.p<2) :
    ∀ᵐ x ∂lebesgue a.N, 0<u x := by
  let μ := lebesgue a.N
  letI : SigmaFinite μ := by dsimp [μ,lebesgue]; infer_instance
  have sol := h.isSolution
  have hm := sol.1.1.aestronglyMeasurable
  let f := hm.mk u
  have hmeas : Measurable f := hm.stronglyMeasurable_mk.measurable
  let Z := {x | f x = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun hmeas measurable_const
  have nullZ : μ Z = 0 := by
    by_contra hn
    obtain ⟨S,hS,sub,hpos,hfin⟩ := Measure.exists_subset_measure_lt_top hZ (pos_iff_ne_zero.mpr hn)
    have zero : ∀ᵐ x ∂μ, x∈S → u x=0 := by
      filter_upwards [hm.ae_eq_mk] with x hx hxs
      exact hx.trans (sub hxs)
    have hj := zero_patch_integral h hp hS hfin.ne zero
    obtain ⟨s,hs,hi⟩ := exists_supercritical_power h.isAdmissible sol
    obtain ⟨C,_,bound⟩ := potential_bounded_of_supercritical_power h.isAdmissible sol.1 hs hi
    have hmV : AEStronglyMeasurable (potential a u) μ :=
      kernelPotential_meas (rieszKernel_measurable a.N a.alpha).aestronglyMeasurable
        (hm.aemeasurable.abs.pow_const a.p).aestronglyMeasurable
    have hiV : IntegrableOn (potential a u) S μ :=
      Measure.integrableOn_of_bounded hfin.ne hmV (ae_of_all _ (fun x => by
        simpa only [Real.norm_eq_abs] using (bound x).2))
    have hsup : Function.support (potential a u)=Set.univ :=
      Set.eq_univ_of_forall fun x => (field_pos h x).ne'
    have hstrict : 0<∫ x in S, potential a u x ∂μ := by
      apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (field_pos h x).le) hiV).2
      simpa only [hsup,Measure.restrict_apply_univ] using hpos
    exact hstrict.not_ge hj
  have haway : ∀ᵐ x ∂μ, x∉Z := by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using nullZ
  filter_upwards [haway,hm.ae_eq_mk,sol.2.1] with x hx he hnn
  exact lt_of_le_of_ne hnn (fun hz => hx (he.symm.trans hz.symm))
end HardCap
