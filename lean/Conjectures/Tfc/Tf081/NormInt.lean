import Conjectures.Tfc.Tf081.NormBase

open MeasureTheory TF082Q TfcTf000
open TfcTf000.AlphaZero
/- Two-moment normalization, extending the argument of Tf080 to variable k. -/
namespace TF081
noncomputable section

lemma diffInt {a : Parameters} {u v : Profile a.N} (ha : a.IsAdmissible)
    (hu : AdmissibleFunction a u) (hv : AdmissibleFunction a v) :
    let h := fun x => absPow a.p u x - absPow a.p v x
    Integrable (fun z : Space a.N × Space a.N =>
      rieszKernel a.N a.alpha (z.1-z.2)*h z.1*h z.2)
      ((lebesgue a.N).prod (lebesgue a.N)) := by
  intro h
  let w := fun x => |u x| + |v x|
  have hw : AdmissibleFunction a w := by
    simpa only [AdmissibleFunction,w,Real.norm_eq_abs,Pi.add_def] using
      And.intro (hu.1.norm.add hv.1.norm) (hu.2.norm.add hv.2.norm)
  have hb (x : Space a.N) : |h x| ≤ absPow a.p w x := by
    have hu' := Real.rpow_nonneg (abs_nonneg (u x)) a.p
    have hv' := Real.rpow_nonneg (abs_nonneg (v x)) a.p
    simp only [h,w,absPow,abs_of_nonneg (add_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)))]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hv').trans (Real.rpow_le_rpow
      (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) ha.p_pos.le),
      (sub_le_self _ hu').trans (Real.rpow_le_rpow
      (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) ha.p_pos.le)⟩
  have hm : AEStronglyMeasurable h (lebesgue a.N) :=
    ((hu.1.aemeasurable.abs.pow_const a.p).sub
      (hv.1.aemeasurable.abs.pow_const a.p)).aestronglyMeasurable
  have hk : Measurable (fun z : Space a.N × Space a.N =>
      rieszKernel a.N a.alpha (z.1-z.2)) :=
    (rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)
  apply (hw.coulomb_integrable ha).mono' ((hk.aestronglyMeasurable.mul hm.comp_fst).mul hm.comp_snd)
  filter_upwards with z
  have hk' := rieszKernel_nonneg ha.2.1 ha.2.2.1 (z.1-z.2)
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hk',mul_comm _ |h z.1|,mul_assoc]
  exact mul_le_mul (hb z.1) (mul_le_mul_of_nonneg_left (hb z.2) hk')
    (mul_nonneg hk' (abs_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)

end
end TF081
