import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative.Layers
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalCumulative.Moments
open MeasureTheory Set
namespace SqrtCumulative
noncomputable section

theorem Herror {κ x : ℝ} (hx : 0 ≤ x)
    (hψ : ∀ y ∈ Icc 0 x, |Chebyshev.psi y-y| ≤ κ*Real.sqrt y) :
    |H x - M x| ≤ (3/2)*κ*x := by
  let r := Real.sqrt x
  have hr : 0 ≤ r := Real.sqrt_nonneg x
  have hr2 : r^2 = x := Real.sq_sqrt hx
  have hi : IntervalIntegrable (fun y => Chebyshev.psi (y^2)) volume 0 r := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hr]
    intro a ha b _ hab
    exact Chebyshev.psi_mono (pow_le_pow_left₀ ha.1 hab 2)
  have hs := layerPsi hx
  have hc : IntervalIntegrable (fun y : ℝ => y^2) volume 0 r :=
    (continuous_id.pow 2).intervalIntegrable 0 r
  have hid : H x-M x = r*(Chebyshev.psi x-x) - ∫ y in 0..r, Chebyshev.psi (y^2)-y^2 := by
    rw [intervalIntegral.integral_sub hi hc,show (∫ y in 0..r, Chebyshev.psi (y^2)) = _ from hs,
      integral_pow]
    change H x - (2/3)*x*r = r*(Chebyshev.psi x-x) -
      (r*Chebyshev.psi x-H x-(r^(2+1)-0^(2+1))/((2:ℝ)+1))
    rw [pow_succ r 2,hr2]; ring
  have hI : |∫ y in 0..r, Chebyshev.psi (y^2)-y^2| ≤ κ*x/2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (f:=fun y => Chebyshev.psi (y^2)-y^2)
      (μ:=volume) (g:=fun y => κ*y) hr (Filter.Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]
        simpa only [Real.sqrt_sq hy.1.le] using hψ (y^2)
          ⟨sq_nonneg _,(pow_le_pow_left₀ hy.1.le hy.2 2).trans_eq hr2⟩)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 r)
    rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,integral_id,hr2] at h
    exact h.trans_eq (by ring)
  have hB : |r*(Chebyshev.psi x-x)| ≤ κ*x := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hψ x ⟨hx,le_rfl⟩) hr).trans_eq (by
      change r*(κ*r)=κ*x; rw [← hr2]; ring)
  rw [hid]
  exact (abs_sub _ _).trans (by linarith only [hB,hI])

theorem H_integral_upper {t κ : ℝ} (ht : 0 ≤ t)
    (he : ∀ x ∈ Icc 0 t, |H x-M x| ≤ (3/2)*κ*x) :
    (∫ x in 0..t, H x) ≤ (4/15)*t^(5/2:ℝ) + (3/4)*κ*t^2 := by
  have hg : Continuous (fun x : ℝ => (3/2)*κ*x) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ:=volume) ht Hmono.intervalIntegrable
    ((contM.add hg).intervalIntegrable 0 t) (fun x hx => by
      change H x ≤ M x + (3/2)*κ*x
      linarith only [(le_abs_self (H x-M x)).trans (he x hx)])
  change (∫ x in 0..t, H x) ≤ ∫ x in 0..t, M x + (3/2)*κ*x at h
  rw [intervalIntegral.integral_add (contM.intervalIntegrable 0 t) (hg.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul,integral_id,main_integral ht] at h
  exact h.trans_eq (by ring)

theorem outer {t κ : ℝ} (ht : 0 ≤ t)
    (he : ∀ x ∈ Icc 0 t, |H x-M x| ≤ (3/2)*κ*x) :
    |(∑ i ∈ Finset.range (⌊t⌋₊+1), w i*M (t-i)) - Real.pi/24*t^3| ≤
      (2/5)*κ*t^(5/2:ℝ) := by
  let g := fun x : ℝ => Real.sqrt (t-x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have h := layerH g hg ht
  have hh (i : ℕ) (hi : i ∈ Finset.range (⌊t⌋₊+1)) : (∫ x in (i:ℝ)..t, g x) = M (t-i) := by
    dsimp [g]
    rw [intervalIntegral.integral_comp_sub_left Real.sqrt,sub_self,sqrt_integral (sub_nonneg.mpr ((mem_bound ht _).mp hi))]
  simp_rw [Finset.sum_congr rfl (fun i hi => congrArg (w i * ·) (hh i hi))] at h
  have hb : (∫ x in 0..t, g x * M x) = _ := beta_moment ht
  rw [← h,← hb,← intervalIntegral.integral_sub (f:=fun x => g x*H x) (g:=fun x => g x*M x)
    (Hmono.intervalIntegrable.continuousOn_mul hg.continuousOn) ((hg.mul contM).intervalIntegrable 0 t)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume)
    (f:=fun x => g x*H x-g x*M x) (g:=fun x => ((3/2)*κ)*(x*g x)) ht
    (Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (he x ⟨hx.1.le,hx.2⟩) (Real.sqrt_nonneg _)).trans_eq (by ring))
    (((continuous_id.mul hg).const_mul ((3/2)*κ)).intervalIntegrable 0 t)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,
    show (∫ x in 0..t, x*g x) = _ from outer_moment ht] at hint
  exact hint.trans_eq (by ring)

end
end SqrtCumulative

