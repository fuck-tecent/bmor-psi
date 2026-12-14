import Conjectures.Tfc.Tf022Part01.CenterContinuity
import Conjectures.Tfc.Tf022Part01.ScaleField
open TfcTf000 MeasureTheory Filter Set Topology
namespace CriticalScale
theorem center_field_value {a : Parameters} {u : Profile a.N} (hg : IsGroundState a u)
    (hcenter : u 0=essSup u (lebesgue a.N))
    (hrad : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, u x=f ‖x‖) :
    let M := essSup u (lebesgue a.N)
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => u (l • x)/M
    ContinuousAt (potential a w) 0 → potential a w 0=M^(2-a.q)+1 := by
  intro M l w hV
  have hM : 0<M := (peak_ae_bound hg).2
  have hw : w 0=1 := by simp only [w,smul_zero,hcenter,M,div_self hM.ne']
  have huc := center_continuity hg hcenter hrad
  have hwc : ContinuousAt w 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.comp (g:=u) (by simpa only [smul_zero] using huc)
    exact (continuous_const_smul l).continuousAt
  have he := peak_scale_equation hg hM
  let E := {x : Space a.N | M^(2-a.q)*w x+(w x)^(a.q-1)=potential a w x*(w x)^(a.p-1)}
  have hd : Dense E := (volume : Measure (Space a.N)).dense_of_ae he
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (hd (0 : Space a.N))
  have hw1 : Tendsto (fun n => w (x n)) atTop (𝓝 1) := hw ▸ hwc.tendsto.comp ht
  have hv1 := hV.tendsto.comp ht
  have hq := hw1.rpow_const (p:=a.q-1) (Or.inl one_ne_zero)
  have hp := hw1.rpow_const (p:=a.p-1) (Or.inl one_ne_zero)
  have hleft := (hw1.const_mul (M^(2-a.q))).add hq
  have hright := hv1.mul hp
  have heq := tendsto_nhds_unique (hleft.congr (fun n => hx n)) hright
  simpa only [Real.one_rpow,mul_one] using heq.symm
end CriticalScale
