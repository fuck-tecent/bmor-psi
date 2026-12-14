import Mathlib
open scoped NNReal
namespace HardCap
noncomputable def responseMap (a b : ℝ) : ℝ≥0 → ℝ≥0 := fun x => x^a+x^b
theorem response_strict {a b : ℝ} (ha : 0<a) (hb : 0<b) : StrictMono (responseMap a b) := by
  intro x y h
  exact add_lt_add (NNReal.rpow_lt_rpow h ha) (NNReal.rpow_lt_rpow h hb)
theorem response_onto {a b : ℝ} (ha : 0<a) (hb : 0<b) : Function.Surjective (responseMap a b) := by
  intro y
  let z := y^(a⁻¹)
  have hz : z^a = y := by rw [← NNReal.rpow_mul,inv_mul_cancel₀ ha.ne',NNReal.rpow_one]
  have hc : Continuous (responseMap a b) :=
    (NNReal.continuous_rpow_const ha.le).add (NNReal.continuous_rpow_const hb.le)
  have hlo : responseMap a b 0 ≤ y := by simp [responseMap, NNReal.zero_rpow ha.ne',NNReal.zero_rpow hb.ne']
  have hhi : y ≤ responseMap a b z := by unfold responseMap; rw [hz]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by positivity : 0≤z) hc.continuousOn ⟨hlo,hhi⟩
  exact ⟨x,hx⟩
noncomputable def responseIso {a b : ℝ} (ha : 0<a) (hb : 0<b) : ℝ≥0 ≃o ℝ≥0 :=
  (response_strict ha hb).orderIsoOfSurjective _ (response_onto ha hb)
end HardCap
