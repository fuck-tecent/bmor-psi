import Conjectures.Tfc.Tf022Part01.EdgeLimit
open TfcTf000 MeasureTheory Filter Set Topology
namespace CriticalScale
noncomputable def interiorError (M p q : ℝ) : ℝ :=
  M^(p-q)*(BoundaryScalar.jumpValue p q)^(2-p)
theorem error_tendsto {p r : ℝ} (hp : 2<p) (hpr : p<r)
    {q M : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hM : Tendsto M atTop atTop) :
    Tendsto (fun j => interiorError (M j) p (q j)) atTop (𝓝 0) := by
  have hr2 := hp.trans hpr
  have hr0 : 0<r := by linarith
  have hn : 0<r*(p-2)/(2*(r-p)) := div_pos (mul_pos hr0 (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpr))
  have hJ : Tendsto (fun j => BoundaryScalar.jumpValue p (q j)) atTop (𝓝 (BoundaryScalar.jumpValue p r)) := by
    unfold BoundaryScalar.jumpValue
    apply Filter.Tendsto.rpow _ _ (Or.inl hn.ne')
    · exact (hq.mul_const _).div ((hq.sub_const _).const_mul _) (mul_pos two_pos (sub_pos.mpr hpr)).ne'
    · exact tendsto_const_nhds.div (hq.sub_const _) (sub_pos.mpr hr2).ne'
  have hJ0 : 0<BoundaryScalar.jumpValue p r := Real.rpow_pos_of_pos hn _
  have hz := shrinking_power hM (hq.const_sub p) (sub_neg.mpr hpr)
  simpa only [interiorError,zero_mul] using hz.mul (hJ.rpow_const (p:=2-p) (Or.inl hJ0.ne'))
theorem interior_error_ae {a : Parameters} {v : Profile a.N} (hv : IsGroundState a v)
    (hp : 2<a.p) {R M : ℝ} (hM : 0<M)
    (hfloor : ∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q≤v x) :
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => v (l • x)/M
    ∀ᵐ x ∂lebesgue a.N, ‖x‖<R/l → 0≤potential a w x-(w x)^(a.q-a.p) ∧
      potential a w x-(w x)^(a.q-a.p) ≤ interiorError M a.p a.q := by
  intro l w
  have hl : 0<l := Real.rpow_pos_of_pos hM _
  have hqp := hv.isAdmissible.q_gt_p
  have hJ : 0<BoundaryScalar.jumpValue a.p a.q := Real.rpow_pos_of_pos
    (div_pos (mul_pos (by linarith) (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hqp))) _
  have hm := MeasureTheory.Measure.quasiMeasurePreserving_smul (volume : Measure (Space a.N)) hl.ne'
  filter_upwards [hm.ae hv.isSolution.2.2.2] with x hx
  intro hin
  let t := v (l • x)
  have hfloor' : BoundaryScalar.jumpValue a.p a.q≤t := hfloor _ (by
    rw [norm_smul,Real.norm_of_nonneg hl.le,mul_comm]; exact (lt_div_iff₀ hl).1 hin)
  have ht := hJ.trans_le hfloor'
  have eq : t+t^(a.q-1)=potential a v (l • x)*t^(a.p-1) := hx
  have hV : potential a v (l • x)=t^(2-a.p)+t^(a.q-a.p) := by
    apply (mul_left_inj' (Real.rpow_pos_of_pos ht (a.p-1)).ne').mp
    rw [←eq,add_mul,←Real.rpow_add ht,←Real.rpow_add ht]
    rw [show 2-a.p+(a.p-1)=1 by ring,show a.q-a.p+(a.p-1)=a.q-1 by ring]
    simp
  have hpow : (w x)^(a.q-a.p)=M^(a.p-a.q)*t^(a.q-a.p) := by
    change (t/M)^_=_
    rw [Real.div_rpow ht.le hM.le,div_eq_mul_inv,←Real.rpow_neg hM.le,neg_sub,mul_comm]
  have hdiff : potential a w x-(w x)^(a.q-a.p)=M^(a.p-a.q)*t^(2-a.p) := by
    rw [hpow,peak_scale_field a v hM hv.isAdmissible.alpha_pos,hV]; ring
  rw [hdiff]
  exact ⟨mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg ht.le _),
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hJ hfloor' (sub_nonpos.mpr hp.le)) (Real.rpow_nonneg hM.le _)⟩
end CriticalScale
