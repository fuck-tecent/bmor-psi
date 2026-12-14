import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArcNormalization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval
namespace SignedArcs

theorem normalized_arc_approximation
    (S W : ℝ → ℂ) (hS : Continuous S) (hW : Continuous W)
    (m : ℂ) (X c n lo hi E C : ℝ) (hX : 0<X) (hlo : lo≤hi)
    (hE : 0≤E) (hC : 0≤C) (hm : ‖m‖≤1) (hc : ∀ v, ‖W v‖≤C)
    (happrox : ∀ t∈Set.Icc (c+lo/X) (c+hi/X),
      ‖S t-m*((X:ℂ)*W (X*(t-c)))‖≤E) :
    ‖(∫ t in (c+lo/X)..(c+hi/X), S t^2*e (-n*t)) -
      (X:ℂ)*m^2*e (-n*c)*(∫ v in lo..hi, W v^2*e (-n*(v/X)))‖ ≤
      E*(2*(X*C)+E)*((hi-lo)/X) := by
  rw [← normalized_principal_arc W m hX c lo hi n]
  let U : ℝ → ℂ := fun t => m*((X:ℂ)*W (X*(t-c)))
  have HU : Continuous U :=
    continuous_const.mul (continuous_const.mul (hW.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have HP : Continuous (fun t : ℝ => e (-n*t)) :=
    continuous_e.comp (continuous_const.mul continuous_id)
  have HS : IntervalIntegrable (fun t : ℝ => S t^2*e (-n*t)) volume
      (c+lo/X) (c+hi/X) := ((hS.pow 2).mul HP).intervalIntegrable _ _
  have HT : IntervalIntegrable (fun t : ℝ => U t^2*e (-n*t)) volume
      (c+lo/X) (c+hi/X) := ((HU.pow 2).mul HP).intervalIntegrable _ _
  change ‖(∫ t in (c+lo/X)..(c+hi/X), S t^2*e (-n*t)) -
    (∫ t in (c+lo/X)..(c+hi/X), U t^2*e (-n*t))‖ ≤ _
  rw [← intervalIntegral.integral_sub HS HT]
  have hwidth : c+lo/X≤c+hi/X := by gcongr
  have he : (c+hi/X)-(c+lo/X)=(hi-lo)/X := by rw [sub_div]; ring
  have H : ∀ t∈Set.uIoc (c+lo/X) (c+hi/X),
      ‖S t^2*e (-n*t)-U t^2*e (-n*t)‖≤E*(2*(X*C)+E) := by
    intro t ht
    rw [Set.uIoc_of_le hwidth] at ht
    have h := happrox t ⟨ht.1.le,ht.2⟩
    change ‖S t-U t‖≤E at h
    have hu : ‖U t‖≤X*C := by
      unfold U
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hX.le]
      exact (mul_le_of_le_one_left (by positivity) hm).trans
        (mul_le_mul_of_nonneg_left (hc _) hX.le)
    rw [← sub_mul,norm_mul,norm_e,mul_one,
      show S t^2-U t^2=(S t-U t)*((S t-U t)+2*U t) by ring,norm_mul]
    have htri := norm_add_le (S t-U t) (2*U t)
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by simp] at htri
    exact mul_le_mul h (by linarith only [htri,h,hu]) (norm_nonneg _) (by positivity)
  rw [← he, ← abs_of_nonneg (sub_nonneg.mpr hwidth)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const H

end SignedArcs
