import Conjectures.Tfc.Route256.RecoverGround
import Conjectures.Tfc.Route251.Part4PhysicalBand
namespace GroundTilt
open TfcRoute251 Set MeasureTheory
theorem tp_closed {S : Set I} (hc : IsClosed S) (ha : ∀ x : X3, tpFun x ∈ S) (t : I) : t ∈ S := by
  have hclosed := isClosed_Icc.isClosedMap_subtype_val S hc
  have hs : Ioo (-1:ℝ) 1 ⊆ Subtype.val '' S := by
    intro y hy
    let r := 10 * Real.sqrt ((1-y)/(1+y))
    let x : X3 := PiLp.single 2 (0 : Fin 3) r
    refine ⟨tpFun x,ha x,?_⟩
    have hd : 0 < 1 + y := by linarith [hy.1]
    have hq : 0 ≤ (1-y)/(1+y) := div_nonneg (by linarith [hy.2]) hd.le
    have hnx : ‖x‖ = r := by
      dsimp only [x]
      rw [PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg]; positivity
    change (Route254Helpers.tpFun x).val = y
    rw [Route254Helpers.tpFun_val]
    change 2 * (1 + ‖x‖^2/100)⁻¹ - 1 = y
    rw [hnx]
    dsimp only [r]
    rw [mul_pow,Real.sq_sqrt hq]
    have den : 1 + 10 ^ 2 * ((1-y)/(1+y))/100 = 2/(1+y) := by field_simp; ring
    rw [den, inv_div]
    ring
  have ht : t.val ∈ closure (Ioo (-1:ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact t.property
  obtain ⟨s,h,hs⟩ := (closure_minimal hs hclosed) ht
  exact Subtype.ext hs ▸ h
end GroundTilt
