import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.GBLinnikWeilDigammaBound
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtTruncatedZeroExterior.GBLinnikWeilDigammaEuler

open Complex Filter MeasureTheory
open scoped Topology Convolution
namespace GBLinnikWeilDigammaActual
open GBLinnikWeilDigammaBound GBLinnikWeilDigammaEuler

lemma coeff_sum (u : ℂ) (hu : 0 < u.re) :
    (∑' n : ℕ, coeff u n) = digamma u - digamma 1 := by
  have h : Summable (fun n => coeff u n) :=
    summable_norm_iff.mp (summable_coeff_norm u hu)
  have h₁ := (tendsto_euler_digamma hu).sub
      (tendsto_euler_digamma (z := 1) (by norm_num))
  have h₂ := h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique h₂
  apply h₁.congr
  intro n
  simp only [Function.comp_apply]
  rw [show Complex.log (n:ℂ) - (∑ j ∈ Finset.range (n+1), (u+(j:ℂ))⁻¹) -
        (Complex.log (n:ℂ) - (∑ j ∈ Finset.range (n+1), (1+(j:ℂ))⁻¹)) =
        (∑ j ∈ Finset.range (n+1), (1+(j:ℂ))⁻¹) -
        (∑ j ∈ Finset.range (n+1), (u+(j:ℂ))⁻¹) by abel,
      ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold coeff; rw [add_comm (1:ℂ), add_comm u]


end GBLinnikWeilDigammaActual
