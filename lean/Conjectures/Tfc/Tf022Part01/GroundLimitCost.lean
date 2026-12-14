import Conjectures.Tfc.Tf022Part01.CriticalEnergyCeiling
open TfcTf000 MeasureTheory Filter Topology Set HardCap
namespace CriticalScale
theorem ground_limit_cost {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N) (hp : 0<p) (hr2 : 2<r)
    (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    {W b : Profile N} (hc : Continuous b) (hb : ∀ x, 0<b x ∧ b x≤1)
    (hI : Integrable (absPow r b) (lebesgue N))
    (hrow : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N))
    (hE : ∀ x, W x=potential ⟨N,α,p,0⟩ b x) (hP : ∀ x, W x=b x^(r-p)) :
    e≤α/(2*N*p)*localLq r b := by
  refine energy_ceiling hn ha han hp hr2 hr hq hqr hg he hc.aestronglyMeasurable
    (fun x => by simpa only [abs_of_pos (hb x).1] using (hb x).2) hI ?_ hrow ?_
  · letI : (ae (lebesgue N)).NeBot := by unfold lebesgue; infer_instance
    have hpos x : 0<absPow r b x := Real.rpow_pos_of_pos (abs_pos.mpr (hb x).1.ne') _
    refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
    intro h
    have hh := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (hpos x).le) hI).mp h.symm
    obtain ⟨x,hx⟩ := hh.exists
    exact (hpos x).ne' hx
  · intro x
    rw [←hE,hP]
    change b x^(r-p)*|b x|^p=|b x|^r
    rw [abs_of_pos (hb x).1,←Real.rpow_add (hb x).1,sub_add_cancel]
end CriticalScale
