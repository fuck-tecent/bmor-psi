import Conjectures.Tfc.Tf022Part01.ScaleField
import Conjectures.Tfc.Tf001.FinalRadialJump
open TfcTf000 Filter
open scoped Topology
namespace CriticalScale
theorem edge_field_tends_zero {p r : ℝ} (hp : 2<p) (hpr : p<r)
    {q M : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 r)) (hM : Tendsto M atTop atTop) :
    Tendsto (fun j => (M j)^(p-q j)*BoundaryScalar.boundaryNonlinearity p (q j) (BoundaryScalar.jumpValue p (q j))) atTop (𝓝 0) := by
  have hr2 := hp.trans hpr
  have hr0 : 0<r := by linarith
  have hn : 0<r*(p-2)/(2*(r-p)) := div_pos (mul_pos hr0 (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpr))
  have hJ : Tendsto (fun j => BoundaryScalar.jumpValue p (q j)) atTop (𝓝 (BoundaryScalar.jumpValue p r)) := by
    unfold BoundaryScalar.jumpValue
    apply Filter.Tendsto.rpow _ _ (Or.inl hn.ne')
    · exact (hq.mul_const _).div ((hq.sub_const _).const_mul _) (mul_pos two_pos (sub_pos.mpr hpr)).ne'
    · exact tendsto_const_nhds.div (hq.sub_const _) (sub_pos.mpr hr2).ne'
  have hJ0 : 0<BoundaryScalar.jumpValue p r := Real.rpow_pos_of_pos hn _
  have he := (hJ.rpow_const (p:=2-p) (Or.inl hJ0.ne')).add (hJ.rpow (hq.sub_const p) (Or.inl hJ0.ne'))
  have hz := shrinking_power hM (hq.const_sub p) (sub_neg.mpr hpr)
  simpa only [zero_mul,BoundaryScalar.boundaryNonlinearity] using hz.mul he
end CriticalScale
