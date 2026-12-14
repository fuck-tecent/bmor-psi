import Conjectures.Tfc.Tf024.ContinuousKernel
import Conjectures.Tfc.Tf024.ExponentPair
import Conjectures.Tfc.Tf024.AllPowers
namespace HardCap
open TfcTf000 MeasureTheory SolutionRegularity
theorem continuous_row_real {N : ℕ} {K f : Profile N} {t r : ℝ}
    (ht : 1<t) (hr : 1<r) (h : 1/t+1/r=1)
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Continuous (kernelPotential K f) := by
  have ht0 := zero_lt_one.trans ht
  have hr0 := zero_lt_one.trans hr
  haveI : Fact (1≤ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht.le⟩
  haveI : Fact (1≤ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr.le⟩
  haveI : ENNReal.HolderConjugate (ENNReal.ofReal t) (ENNReal.ofReal r) := by
    apply ENNReal.holderConjugate_iff.mpr
    rw [← ENNReal.ofReal_inv_of_pos ht0,← ENNReal.ofReal_inv_of_pos hr0,← ENNReal.ofReal_add (inv_nonneg.mpr ht0.le) (inv_nonneg.mpr hr0.le)]
    simpa [one_div] using congrArg ENNReal.ofReal h
  exact continuous_kernel_row ENNReal.ofReal_ne_top hK hf
theorem ground_continuous_potential {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : a.p<2) : Continuous (potential a u) := by
  have ha := h.isAdmissible
  have hn := ha.N_pos_real
  have hratio : 1+a.alpha/a.N<a.p := by
    simpa only [add_div,div_self hn.ne'] using ha.2.2.2.1
  obtain ⟨r,s,t,v,hr,hs,ht,hv,h1,h2,hnear,hfar,hlo,slo⟩ :=
    fixed_kernel_exponents hn ha.alpha_pos ha.alpha_lt_N hratio hp
  have kr := rieszNearKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans ht) hnear
  have ks := rieszFarKernel_memLp ha.1 ha.alpha_pos ha.alpha_lt_N (zero_lt_one.trans hv) hfar
  have dr := absPow_memLp h.isSolution.1.1.aestronglyMeasurable (zero_lt_one.trans hr) (all_powers h hlo)
  have ds := absPow_memLp h.isSolution.1.1.aestronglyMeasurable (zero_lt_one.trans hs) (all_powers h slo)
  have hc := (continuous_row_real ht hr h1 kr dr).add (continuous_row_real hv hs h2 ks ds)
  obtain ⟨_,_,br⟩ := convolution_rows_bounded ht hr h1 kr dr
  obtain ⟨_,_,bs⟩ := convolution_rows_bounded hv hs h2 ks ds
  exact hc.congr fun x => (potential_eq_split (br x).1 (bs x).1).symm
end HardCap
