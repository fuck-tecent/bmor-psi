import Conjectures.Tfc.Tf022Part01.PrevUniformField
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem pow_sub_le_field {u V p q : ℝ} (hu : 0<u)
    (he : u+u^(q-1)=V*u^(p-1)) : u^(q-p) ≤ V := by
  have hmul : u^(q-p)*u^(p-1)=u^(q-1) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hu (p-1)) : u^(q-p) ≤ V)
  rw [hmul]
  linarith
theorem eventual_cap {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 1+α/N<p) (hp2 : p<2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, u j x≤1+ε := by
  obtain ⟨Q,C,hC⟩ := field_uniform hn ha han hp hp2
  intro ε hε
  have he : Tendsto (fun j => (1+ε)^(q j-p)) atTop atTop := by
    apply (tendsto_rpow_atTop_of_base_gt_one (1+ε) (by linarith : 1<1+ε)).comp
    exact tendsto_atTop.2 fun z => (hq.eventually_ge_atTop (z+p)).mono fun j hj => by linarith
  filter_upwards [hq.eventually_ge_atTop Q,hq.eventually_gt_atTop p,he.eventually_gt_atTop C] with j hj hqj hjC
  filter_upwards [(hg j).isSolution.2.2.2] with x hx
  by_contra! hgt
  have hpos : 0<u j x := by linarith
  have hb := (pow_sub_le_field hpos hx).trans ((le_abs_self _).trans (hC _ hj _ (hg j) x))
  have hh := Real.rpow_le_rpow (by linarith : 0≤1+ε) hgt.le (sub_nonneg.mpr hqj.le)
  linarith
end HardCap
