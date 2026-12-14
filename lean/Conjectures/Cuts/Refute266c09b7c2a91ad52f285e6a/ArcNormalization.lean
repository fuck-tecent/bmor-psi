import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.PrimeWindowCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval
namespace SignedArcs

theorem normalized_principal_arc (W : ℝ → ℂ) (m : ℂ) {X : ℝ} (hX : 0<X)
    (c lo hi n : ℝ) :
    (∫ t in (c+lo/X)..(c+hi/X),
      (m*((X:ℂ)*W (X*(t-c))))^2 * e (-n*t)) =
    (X:ℂ)*m^2*e (-n*c) *
      (∫ v in lo..hi, W v^2 * e (-n*(v/X))) := by
  let f : ℝ → ℂ := fun v => W v^2*e (-n*(v/X))
  let K : ℂ := (X:ℂ)^2*m^2*e (-n*c)
  have he : (fun t => (m*((X:ℂ)*W (X*(t-c))))^2*e (-n*t)) =
      (fun t => K*f (X*(t-c))) := by
    funext t
    have hh : -n*t = -n*c + -n*((X*(t-c))/X) := by
      rw [mul_div_cancel_left₀ _ hX.ne']
      ring
    conv_lhs => rw [hh,e_add]
    unfold K f
    ring
  rw [he,intervalIntegral.integral_const_mul]
  have hch : (∫ t in (c+lo/X)..(c+hi/X), f (X*(t-c))) =
      X⁻¹ • (∫ v in lo..hi, f v) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t => f (X*t)) c]
    rw [show c+lo/X-c=lo/X by ring, show c+hi/X-c=hi/X by ring]
    rw [intervalIntegral.integral_comp_mul_left f hX.ne']
    have hc₁ : X*(lo/X)=lo := by rw [← mul_div_assoc,mul_div_cancel_left₀ _ hX.ne']
    have hc₂ : X*(hi/X)=hi := by rw [← mul_div_assoc,mul_div_cancel_left₀ _ hX.ne']
    rw [hc₁,hc₂]
  rw [hch]
  rw [Complex.real_smul]
  rw [← mul_assoc]
  unfold K f
  push_cast
  have hxc : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  field_simp [hxc]
  <;> ring

end SignedArcs
