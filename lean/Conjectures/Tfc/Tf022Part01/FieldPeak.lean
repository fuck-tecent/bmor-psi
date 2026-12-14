import Conjectures.Tfc.Tf022Part01.ScaleField
import Conjectures.Tfc.Tf022Part01.CenteredBall
import Conjectures.Tfc.Tf022Part01.PointwiseCap
open TfcTf000 MeasureTheory Filter Set
namespace CriticalScale
theorem peak_field_floor {a : Parameters} {u : Profile a.N} (hg : IsGroundState a u) :
    let M := essSup u (lebesgue a.N)
    let l := M^((a.q-2*a.p)/a.alpha)
    ∃ x, 1/2 ≤ potential a (fun y => u (l • y)/M) x := by
  intro M l
  letI : (ae (lebesgue a.N)).NeBot := by unfold lebesgue; infer_instance
  obtain ⟨_,hM⟩ := peak_ae_bound hg
  have hM' : 0<M := hM
  have hl : 0<l := Real.rpow_pos_of_pos hM' _
  have hd := sub_pos.mpr hg.isAdmissible.q_gt_p
  let b := (1/2:ℝ)^((a.q-a.p)⁻¹)
  have hb0 : 0<b := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : b<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hd)
  have he : b^(a.q-a.p)=1/2 := Real.rpow_inv_rpow (by norm_num) hd.ne'
  have hpeak : ∃ y, M*b<u y ∧ u y+u y^(a.q-1)=potential a u y*u y^(a.p-1) := by
    by_contra! hbad
    have hx : ∀ᵐ y ∂lebesgue a.N, u y≤M*b := hg.isSolution.2.2.2.mono fun y hy =>
      le_of_not_gt fun hy' => hbad y hy' hy
    have hcb := isCoboundedUnder_le_of_eventually_le (ae (lebesgue a.N)) (x:=0) hg.isSolution.2.1
    have hle : M≤M*b := essSup_le_of_ae_le _ hx hcb
    nlinarith [mul_pos hM' (sub_pos.mpr hb1)]
  obtain ⟨y,hy,hy'⟩ := hpeak
  refine ⟨l⁻¹ • y,?_⟩
  rw [peak_scale_field a u hM' hg.isAdmissible.alpha_pos]
  change 1/2≤M^(a.p-a.q)*potential a u (l • (l⁻¹ • y))
  rw [smul_smul,mul_inv_cancel₀ hl.ne',one_smul]
  have h1 := Real.rpow_le_rpow (mul_nonneg hM'.le hb0.le) hy.le hd.le
  rw [Real.mul_rpow hM'.le hb0.le,he] at h1
  have h2 := HardCap.pow_sub_le_field ((mul_pos hM' hb0).trans hy) hy'
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hM'.le (a.p-a.q))
  rwa [←mul_assoc,←Real.rpow_add hM',show a.p-a.q+(a.q-a.p)=0 by ring,Real.rpow_zero,one_mul] at h3
end CriticalScale
