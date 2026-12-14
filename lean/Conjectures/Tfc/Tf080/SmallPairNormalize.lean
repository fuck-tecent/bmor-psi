import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness

/- SPDX-License-Identifier: Apache-2.0
Adapted from DotSpherical.normalized_null, Tf086SmoothTests.Upstream.Bubble
(kamyururi, Goldbach Proofs PR 10170, adapted by mili-ux).
Keep the scale explicit and allow a nonpositive quadratic form. -/
open MeasureTheory Tf086LocalProof TF086compact
namespace TF085

theorem pairNormalize {H V : ℝ → ℝ} (hH : MemLp H 2 volume)
    (hn : ¬ H =ᵐ[volume] fun _ => 0) (hE : Integrable (E H) ν)
    (hV : Integrable (fun t => V t * (H t)^2) volume)
    (hT : (∫ z, E H z ∂ν) + (∫ t, V t * (H t)^2) ≤ 0) :
    ∃ (h : ℝ → ℝ) (δ : ℝ), MemLp h 2 volume ∧ (∫ t, (h t)^2) = 1 ∧
      Integrable (E h) ν ∧ Integrable (fun t => V t * (h t)^2) volume ∧
      (∫ z, E h z ∂ν) + (∫ t, V t * (h t)^2) ≤ 0 ∧ 0 < δ ∧ ∀ t, H t = δ * h t := by
  let B := ∫ t, H t^2
  have hB : 0 < B := by
    apply lt_of_le_of_ne (integral_nonneg fun t => sq_nonneg _)
    intro hB'
    have hh' := (integral_eq_zero_iff_of_nonneg (f := fun t => H t^2)
      (fun _ => sq_nonneg _) hH.integrable_sq).mp hB'.symm
    exact hn (hh'.mono fun t ht => sq_eq_zero_iff.mp ht)
  let c := (Real.sqrt B)⁻¹
  have hnorm : c^2 * B = 1 := by
    rw [show c = (Real.sqrt B)⁻¹ by rfl,inv_pow,Real.sq_sqrt hB.le,inv_mul_cancel₀ hB.ne']
  let k := fun t => c * H t
  have hK : E k = fun z => c^2 * E H z := by
    funext z
    unfold E k
    ring
  have hv (t : ℝ) : V t * k t^2 = c^2 * (V t * H t^2) := by unfold k; ring
  refine ⟨k,Real.sqrt B,hH.const_mul _,?_,?_,?_,?_,Real.sqrt_pos.mpr hB,?_⟩
  · simp only [k,mul_pow,integral_const_mul]
    exact hnorm
  · rw [hK]
    exact hE.const_mul _
  · simp only [hv]
    exact hV.const_mul _
  · simp only [hv,hK,integral_const_mul,← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hT
  · intro t
    simp only [k,c,← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hB).ne',one_mul]
end TF085
