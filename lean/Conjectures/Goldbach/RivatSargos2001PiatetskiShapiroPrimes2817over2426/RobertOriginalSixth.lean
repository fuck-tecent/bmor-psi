import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertJacobian
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertRectangleCover
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertModeEdges
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertEndpointError

/-! The genuine two-dimensional cross-scale estimate for the maximal
stationary polynomial. -/
namespace RivatSargos2001
open MeasureTheory
noncomputable section

theorem rs_dual_cross_scale (S : Finset ℕ) (K : ℕ) {Δ N A : ℝ} (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1/2) (hN : 0 < N) (hK : ((2^K:ℕ):ℝ) ≤ A*(2*Δ*N)) :
    (∫ a : ℝ in Δ..2*Δ, ∫ g : ℝ in -(1/N^3)..1/N^3, rsCrossMax S K (rsDualX a) (rsDualY a g)) ≤
      16384*Δ^4*((1+2*Real.pi*(384*A^6))^6*(8*(K:ℝ)^6*
        (∫ y : ℝ in -(1/(2*Δ*N)^3)..1/(2*Δ*N)^3, rsProfile S (fun _ => 1) y))) := by
  have hj := rs_cross_max_pullback S K hΔ hN
  have hc := rs_cross_full_rectangle S K hΔ hΔ1 (show 0 < 2*Δ*N by positivity) hK
  apply hj.trans
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4096*Δ^6)).trans_eq ?_
  field_simp
  ring

end
end RivatSargos2001

/-! The pointwise sixth-power form of the critical large-α reduction, with
the two dyadic bands and uniform endpoint constants. -/
namespace RivatSargos2001
open Finset MeasureTheory
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)
noncomputable section

def rsAbelConstant : ℝ := 2+2*Real.pi*727040
def rsOriginalErrorConstant : ℝ := 11*rsTransformConstant+37*rsAbelConstant
def rsOriginalMainConstant : ℝ := 2*rsAbelConstant

def rsOriginalSixth (N a g : ℝ) := ‖∑ n ∈ rsBand N, eK (rsQuartic a g n)‖^6

theorem rs_original_pointwise_sixth {N Δ a g : ℝ} (hN : 48^2 ≤ N) (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1/2) (hM : 5 ≤ 2*Δ*N) (ha : a ∈ Set.Icc Δ (2*Δ)) (hg : |g| *N^3 ≤ 1)
    (hscale : 1 ≤ N*a^2) (K : ℕ) (hK : 4*(2*Δ*N)+34 ≤ ((2^K:ℕ):ℝ)) :
    rsOriginalSixth N a g ≤ 729*rsOriginalErrorConstant^6*(N^((1:ℝ)/4))^6 +
      729*rsOriginalMainConstant^6/Δ^3*
        (rsCrossMax (rsBand (2*Δ*N)) K (rsDualX a) (rsDualY a g)+
          rsCrossMax (rsBand (2*(2*Δ*N))) K (rsDualX a) (rsDualY a g)) := by
  let M := 2*Δ*N
  let U := N^((1:ℝ)/4)
  let P := rsPrefixMax (rsBand M) (rsDualWave a g) K
  let Q := rsPrefixMax (rsBand (2*M)) (rsDualWave a g) K
  have ha0 := hΔ.trans_le ha.1
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hpert := rs_critical_perturbation hN ha0 hg hscale
  have hb := rs_original_dual_prefix_bound hN1 ha0 hpert hg hscale
    (rs_stationary_modes_to_bands hN0 hΔ hM ha hg K hK)
  have hberr := rs_B_uniform_error hN1 ha0 (by linarith [ha.2]) hpert hscale
  have hD : 0 ≤ rsAbelConstant := by dsimp [rsAbelConstant]; positivity
  have hP : 0 ≤ P := rs_prefix_max_nonneg _ _ _
  have hQ : 0 ≤ Q := rs_prefix_max_nonneg _ _ _
  have hU : 0 < U := Real.rpow_pos_of_pos hN0 _
  have hinv := rs_invsqrt_le_quarter ha0 hN0 hscale
  have hsmall := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hΔ) (Real.sqrt_le_sqrt ha.1)
  let A := rsOriginalErrorConstant*U
  let B := rsOriginalMainConstant/Real.sqrt Δ
  have hA : 0 ≤ A := by dsimp [A,rsOriginalErrorConstant]; positivity [rs_transform_constant_nonneg]
  have hB : 0 ≤ B := by dsimp [B,rsOriginalMainConstant]; positivity
  have hnorm : ‖∑ n ∈ rsBand N, eK (rsQuartic a g n)‖ ≤ A+B*P+B*Q := by
    apply hb.trans
    have he := mul_le_mul_of_nonneg_left hberr rs_transform_constant_nonneg
    have he0 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 37*rsAbelConstant by positivity)
    have he1 := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (show 0 ≤ 2*rsAbelConstant by positivity) hP)
    have he2 := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (show 0 ≤ 2*rsAbelConstant by positivity) hQ)
    change rsTransformConstant*_+rsAbelConstant/Real.sqrt a*(37+2*P+2*Q) ≤ _
    dsimp only [A,B,rsOriginalErrorConstant,rsOriginalMainConstant]
    change _ ≤ (11*rsTransformConstant+37*rsAbelConstant)*U+
      2*rsAbelConstant/Real.sqrt Δ*P+2*rsAbelConstant/Real.sqrt Δ*Q
    change _ ≤ 11*U at hberr
    change _ ≤ rsTransformConstant*(11*U) at he
    change _ ≤ 37*rsAbelConstant*U at he0
    simp only [div_eq_mul_inv,one_mul] at he he0 he1 he2 ⊢
    linarith only [he,he0,he1,he2]
  have hp6 := rs_prefix_max_sixth (rsBand M) ha0.ne' g K
  have hq6 := rs_prefix_max_sixth (rsBand (2*M)) ha0.ne' g K
  have hs : (Real.sqrt Δ)^6 = Δ^3 := by
    rw [show 6=2*3 by decide,pow_mul,Real.sq_sqrt hΔ.le]
  apply (pow_le_pow_left₀ (norm_nonneg _) hnorm 6).trans
  apply (rs_sum3_sixth hA (mul_nonneg hB hP) (mul_nonneg hB hQ)).trans_eq
  dsimp only [A,B]
  rw [mul_pow,mul_pow,mul_pow,div_pow,hs]
  change P^6 = _ at hp6
  change Q^6 = _ at hq6
  rw [hp6,hq6]
  dsimp only [M,U]
  ring

end
end RivatSargos2001
