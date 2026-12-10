import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaNormalizedMomentLipschitz.Normalize
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroHeightIntervalStability

namespace EtaMoment
open MeasureTheory Set AnchoredDecay
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroHeightIntervalStabilityAux
noncomputable section

theorem bounds {N θ a k η ξ : ℝ} (j : ℕ) (hN : 0<N) (ha : 0≤a) (he : 0<η)
    (he' : η≤1/16) (hx : 0<ξ) (hx' : ξ≤1/16) (z : ℝ → ℂ) (hm : Measurable z) (hz : ∀ u, ‖z u‖≤k) :
    let A := fun v : ℝ => ((N^v:ℝ):ℂ)*J N j θ a v z
    ‖A η‖ ≤ (k+5/4)*(j.factorial:ℝ)/(84:ℝ)^(j+1) ∧
    ‖A η-A ξ‖ ≤ (((j+1:ℕ):ℝ)/(84*Real.exp 1))^(j+1)*(k+2)/4*|η-ξ| := by
  dsimp only
  rw [normalize hN,normalize hN]
  let p : ℝ := 1+(j:ℝ)
  let B := (p/(84*Real.exp 1))^p
  have hp : 0<p := by unfold p;positivity
  have hB : 0≤B := by unfold B;positivity
  have hk := (norm_nonneg (z 0)).trans (hz 0)
  have hE := moment hN hp
  have hAmp (v : ℝ) (hv : 0<v) (hv' : v≤1/16) :
      ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F N p θ a v z u‖ ≤ (k+5/4)*E N p u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    unfold F
    rw [norm_mul,weight_norm hN]
    exact mul_le_mul_of_nonneg_right (amp_point hu ha hv hv' (z u) (hz u)) (by unfold E; positivity [x_pos hN u])
  have hI (v : ℝ) (hv : 0<v) (hv' : v≤1/16) : IntegrableOn (F N p θ a v z) (Ioi 0) := by
    have hmeas : Measurable (F N p θ a v z) := by unfold F t bg den weight X;fun_prop
    exact (hE.1.const_mul (k+5/4)).mono' hmeas.aestronglyMeasurable (hAmp v hv hv')
  constructor
  · have h := norm_integral_le_of_norm_le (hE.1.const_mul (k+5/4)) (hAmp η he he')
    rw [integral_const_mul] at h
    have hc : mass p = (j.factorial:ℝ)/84^(j+1) := by
      unfold mass p
      rw [add_comm (1:ℝ), Real.Gamma_nat_eq_factorial,← Nat.cast_succ,Real.rpow_natCast]
    exact h.trans ((mul_le_mul_of_nonneg_left hE.2 (by positivity)).trans_eq (by rw [hc];ring))
  · rw [← integral_sub (hI η he he') (hI ξ hx hx')]
    let g := fun u : ℝ => (k+1)*(u*Real.exp (-2*u))+(1/2)*Real.exp (-2*u)
    have h1 := moment1 (a:=2) (by norm_num)
    have h0 := integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0
    have hg : IntegrableOn g (Ioi 0) := (h1.1.const_mul (k+1)).add (h0.const_mul (1/2:ℝ))
    have hg' : (∫ u in Ioi (0:ℝ), g u) = (k+2)/4 := by
      unfold g
      rw [integral_add (h1.1.const_mul _) (h0.const_mul _),integral_const_mul,integral_const_mul,h1.2,
        ZeroLaplace.real_int (by norm_num : (0:ℝ)<2)]
      ring
    have hP (u : ℝ) : ‖weight N p θ u‖ ≤ B := by
      rw [weight_norm hN];exact peak (x_pos hN u) hp
    have hdiff : ∀ᵐ u ∂volume.restrict (Ioi 0),
        ‖F N p θ a η z u-F N p θ a ξ z u‖ ≤ (B*|η-ξ|)*g u := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      have h := diff_point hu ha he' hx' (z u) (hz u)
      unfold F
      rw [← sub_mul,← sub_mul,norm_mul]
      exact (mul_le_mul h (hP u) (norm_nonneg _) (by positivity [show 0≤u from le_of_lt hu])).trans_eq (by unfold g;ring)
    have h := norm_integral_le_of_norm_le (hg.const_mul (B*|η-ξ|)) hdiff
    rw [integral_const_mul,hg'] at h
    have hBp : B = (((j+1:ℕ):ℝ)/(84*Real.exp 1))^(j+1) := by
      unfold B p;rw [add_comm (1:ℝ),← Nat.cast_succ,Real.rpow_natCast]
    exact h.trans_eq (by rw [hBp];ring)
end
end EtaMoment
