import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ExpEnvelope
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GaussianBounds
open scoped Topology
open Real Set MeasureTheory
namespace GouIntegratedEnvelope
noncomputable section

def rational (p:ℝ×ℝ) : ℝ := (1+p.1^2)⁻¹*(1+p.2^2)⁻¹
def tail (p:ℝ×ℝ) : ℝ := Real.exp (-(|p.1|+|p.2|)/2)

theorem rational_integrable : Integrable rational := integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq

theorem tail_integrable : Integrable tail := by
  convert GouExpEnvelope.pair_integrable (by norm_num : (0:ℝ)<1/2) using 1
  funext p
  unfold tail
  congr 1
  ring

theorem tail_scale {q:ℝ} (hq:1 ≤ q) {u v:ℝ} (ht:5*Real.log (2*q) ≤ |u|+|v|) :
    q^3*Real.exp (-(|u|+|v|)) ≤ q^(1/2:ℝ)*tail (u,v) := by
  have hqp:0<q:=by linarith
  have hl:Real.log q ≤ Real.log (2*q):=Real.log_le_log hqp (by linarith)
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hqp,Real.rpow_def_of_pos hqp,tail,← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  norm_num only [Nat.cast_ofNat]
  linarith

theorem central_scale {T:ℝ} (hT:0 ≤ T) {u v:ℝ} (hu:|u| ≤ T) (hv:|v| ≤ T) :
    (1+|u|)^3*(1+|v|)^3 ≤ (1+T)^10*rational (u,v) := by
  have hdu:1+u^2 ≤ (1+T)^2:=by nlinarith [sq_abs u,mul_self_le_mul_self (abs_nonneg u) hu]
  have hdv:1+v^2 ≤ (1+T)^2:=by nlinarith [sq_abs v,mul_self_le_mul_self (abs_nonneg v) hv]
  unfold rational
  rw [← mul_inv,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<(1+u^2)*(1+v^2))).mpr
  calc
    _ ≤ (1+T)^3*(1+T)^3*((1+T)^2*(1+T)^2) := by gcongr
    _ = _ := by ring

theorem integral_bound {C J ε:ℝ} (hC:0<C) (hJ:0<J) (hε:0<ε) :
    ∃K:ℝ,0<K ∧ ∀q r:ℝ,1 ≤ q → 1/2 ≤ r → ∀f:(ℝ×ℝ)→ℂ,
      (∀u v:ℝ,|u| ≤ 5*Real.log (2*q) → |v| ≤ 5*Real.log (2*q) →
        ‖f (u,v)‖ ≤ C*q^r*(1+|u|)^3*(1+|v|)^3) →
      (∀u v:ℝ,‖f (u,v)‖ ≤ J*q^3*Real.exp (-(|u|+|v|))) →
      (∫p,‖f p‖) ≤ K*q^(r+ε) := by
  obtain ⟨A,hA,hlog⟩:=GouGaussianBounds.logarithmic_power_bound 10 ε (by norm_num) hε
  let B:=C*5^10*A
  let g:ℝ×ℝ→ℝ:=fun p=>B*rational p+J*tail p
  have hB:0<B:=by dsimp [B]; positivity
  have hg:Integrable g:=(rational_integrable.const_mul B).add (tail_integrable.const_mul J)
  refine ⟨1+|∫p,g p|,by positivity,?_⟩
  intro q r hq hr f hc hj
  have hqp:0<q:=by linarith
  have hT:0 ≤ 5*Real.log (2*q):=by have hh:=Real.log_nonneg (show 1 ≤ 2*q by linarith); positivity
  have hb (p:ℝ×ℝ):‖f p‖ ≤ q^(r+ε)*g p:=by
    have hrat:0 ≤ rational p:=by unfold rational; positivity
    have htail:0 ≤ tail p:=by unfold tail; positivity
    by_cases hp:|p.1| ≤ 5*Real.log (2*q) ∧ |p.2| ≤ 5*Real.log (2*q)
    · have hlogs:(1+5*Real.log (2*q))^10 ≤ 5^10*(A*q^ε):=by
        have hl:=hlog q hq
        rw [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] at hl
        calc
          _ ≤ (5*(1+Real.log (2*q)))^10 := by gcongr; linarith
          _ = 5^10*(1+Real.log (2*q))^10 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
      calc
        _ ≤ C*q^r*((1+|p.1|)^3*(1+|p.2|)^3) := by simpa only [mul_assoc] using hc p.1 p.2 hp.1 hp.2
        _ ≤ C*q^r*((1+5*Real.log (2*q))^10*rational p) := mul_le_mul_of_nonneg_left (central_scale hT hp.1 hp.2) (by positivity)
        _ ≤ C*q^r*((5^10*(A*q^ε))*rational p) := by gcongr
        _ = q^(r+ε)*(B*rational p) := by rw [Real.rpow_add hqp]; dsimp [B]; ring
        _ ≤ _ := by
          dsimp [g]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_right (mul_nonneg hJ.le htail)
    · have ht:5*Real.log (2*q) ≤ |p.1|+|p.2|:=by
        push_neg at hp
        by_cases hu:|p.1| ≤ 5*Real.log (2*q)
        · have hv:=hp hu; linarith [abs_nonneg p.1]
        · linarith [abs_nonneg p.2]
      have hqr:q^(1/2:ℝ) ≤ q^(r+ε):=Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      calc
        _ ≤ J*(q^3*Real.exp (-(|p.1|+|p.2|))) := by simpa only [mul_assoc] using hj p.1 p.2
        _ ≤ J*(q^(1/2:ℝ)*tail p) := mul_le_mul_of_nonneg_left (tail_scale hq ht) hJ.le
        _ ≤ J*(q^(r+ε)*tail p) := by gcongr
        _ = q^(r+ε)*(J*tail p) := by ring
        _ ≤ _ := by
          dsimp [g]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_add_of_nonneg_left (mul_nonneg hB.le hrat)
  calc
    _ ≤ ∫p,q^(r+ε)*g p := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _=>norm_nonneg _) (hg.const_mul _) (Filter.Eventually.of_forall hb)
    _ = q^(r+ε)*(∫p,g p) := integral_const_mul _ _
    _ ≤ q^(r+ε)*(1+|∫p,g p|) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∫p,g p)]) (by positivity)
    _ = _ := by ring

end
end GouIntegratedEnvelope
