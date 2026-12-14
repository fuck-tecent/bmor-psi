import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part044

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
noncomputable section

theorem modulated_far_frequency {τ v M r : ℝ} (hτ : 0 < τ) (hcut : 8*τ ≤ 1/100)
    (hr : 1/4 ≤ r) (ht : 1 ≤ tpar r) (g : WinTest τ (8*τ))
    (hM : ∀ u ∈ Icc (Real.log τ) (Real.log (8*τ)), ∀ j ≤ 6, ‖iteratedDeriv j g.profile u‖ ≤ M) :
    Real.cosh (Real.pi*tpar r)*‖multOpp (modulateWindow g v).physical r‖*(tpar r)^4 ≤
      ((Real.pi/2)*Real.exp 200*(1+Real.log (2*τ⁻¹))*7*(2:ℝ)^6*(Nat.factorial 6:ℝ)*M*Real.log 8)*
      (1+8*|v*τ|)^6 := by
  have hτ1 : 1 ≤ τ⁻¹ := by rw [← one_div,le_div_iff₀ hτ]; linarith
  have hlog : 0 ≤ Real.log (2*τ⁻¹) := Real.log_nonneg (by linarith)
  have h1 := multiplier_six_derivatives hτ hcut hr ht (modulateWindow g v)
  have h2 := modulated_derivative_budget hτ hcut g hM (v:=v)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI
noncomputable section

/-- The widened resonant interval costs only a factor 32 in the soft envelope.
The assumptions are the directly measured real-frequency estimates, with the
cosh weight already included in V. -/
theorem real_resonance_to_envelope {t z A V : ℝ} (ht : 1/2 ≤ t) (hz : 1 ≤ z)
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hres : V*t ≤ A)
    (hoff : (4*t ≤ z ∨ 8*z ≤ t) → V*Real.sqrt t*(z+2*t)^2 ≤ A) :
    (t ≤ 8*z → V*(8*z) ≤ 32*A) ∧
    (8*z < t → V^2*t^5 ≤ (32*A)^2) := by
  have ht0 : 0 < t := by linarith
  have hz0 : 0 < z := by linarith
  have hs := Real.sq_sqrt ht0.le
  have hspos := Real.sqrt_pos.mpr ht0
  constructor
  · intro _
    by_cases h : 4*t ≤ z
    · have hs1 : 1/2 ≤ Real.sqrt t := (Real.le_sqrt_of_sq_le (by nlinarith))
      have hz1 : z ≤ (z+2*t)^2 := by
        calc z ≤ z*z := by nlinarith [mul_nonneg (sub_nonneg.mpr hz) hz0.le]
             _ ≤ (z+2*t)*(z+2*t) := by gcongr <;> linarith
             _ = _ := by ring
      have hprod := mul_le_mul hs1 hz1 hz0.le hspos.le
      have hmain := mul_le_mul_of_nonneg_left hprod hV
      have hbound := hoff (Or.inl h)
      nlinarith only [hmain,hbound,hA]
    · have hb := mul_le_mul_of_nonneg_left (show z ≤ 4*t by linarith) hV
      nlinarith only [hb,hres]
  · intro h
    have hb := hoff (Or.inr h.le)
    have ht2 : t^2 ≤ (z+2*t)^2 := by
      apply pow_le_pow_left₀ ht0.le; linarith
    have hp := mul_le_mul_of_nonneg_left ht2 (mul_nonneg hV hspos.le)
    have hc := hp.trans hb
    have hc2 := pow_le_pow_left₀ (show 0 ≤ V*Real.sqrt t*t^2 by positivity) hc 2
    have hid : (V*Real.sqrt t*t^2)^2 = V^2*t^5 := by
      rw [mul_pow,mul_pow,hs]; ring
    rw [hid] at hc2
    exact hc2.trans (pow_le_pow_left₀ hA (by linarith) _)
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
noncomputable section

set_option maxHeartbeats 1100000 in
def principalBudget (τ W : ℝ) := 2*Real.sqrt (2*Real.pi)*Real.exp (8*‖(((4*τ:ℝ):ℂ)^2)‖)*291312*W

set_option maxHeartbeats 1100000 in
theorem weighted_gamma_bound {t E M D d : ℝ} (ht : 0 < t) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hd : 0 < d)
    (hM : M ≤ (2*Real.sqrt (4*Real.pi*Real.exp (-(Real.pi*(2*t)))/(2*t))*E)*(D/d)) :
    (Real.cosh (Real.pi*t)*M)*Real.sqrt t*d ≤ 2*Real.sqrt (2*Real.pi)*E*D := by
  let G := Real.sqrt (4*Real.pi*Real.exp (-(Real.pi*(2*t)))/(2*t))
  let L := Real.cosh (Real.pi*t)
  have hg : L*G*Real.sqrt t ≤ Real.sqrt (2*Real.pi) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mp (gamma_cosh_envelope ht)
  have hm : M*d ≤ 2*G*E*D := (le_div_iff₀ hd).mp (hM.trans_eq (by dsimp [G]; ring))
  calc (L*M)*Real.sqrt t*d = (L*Real.sqrt t)*(M*d) := by ring
       _ ≤ (L*Real.sqrt t)*(2*G*E*D) := mul_le_mul_of_nonneg_left hm
             (mul_nonneg (Real.cosh_pos _).le (Real.sqrt_nonneg _))
       _ = (L*G*Real.sqrt t)*(2*E*D) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right hg (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1100000 in
theorem principal_multiplier_savings {τ r : ℝ} (hτ : 0 < τ) (hsmall : 8*τ < 1/4)
    (hr : 1/4 ≤ r) (ht : 1/2 ≤ tpar r) (g : WinTest τ (8*τ))
    (v : ℝ) (w w' w'' : ℝ → ℂ) {W : ℝ} (hwg : w = fun t => g.physical (τ*t)/(t:ℂ))
    (hw : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w' (w'' t) t) (hc : ContinuousOn w'' (Icc (1:ℝ) 8))
    (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w t‖ ≤ W ∧ ‖w' t‖ ≤ W ∧ ‖w'' t‖ ≤ W)
    (ha : w 1 = 0 ∧ w' 1 = 0) (hb : w 8 = 0 ∧ w' 8 = 0) :
    let t := tpar r
    let z := |v*τ|
    let V := Real.cosh (Real.pi*t)*‖multOpp (modulateWindow g v).physical r‖
    V*t ≤ principalBudget τ W ∧
      ((4*t ≤ z ∨ 8*z ≤ t) → V*Real.sqrt t*(z+2*t)^2 ≤ principalBudget τ W) := by
  let t := tpar r
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hW0 := (norm_nonneg _).trans (hW 1 (by norm_num)).1
  have h := multiplier_real_frequency hτ hsmall hr (by linarith) g v w w' w'' hwg hw hw' hc hW ha hb
  dsimp only at h ⊢
  have h1 := weighted_gamma_bound (t:=t) ht0 (Real.exp_pos _).le
    (mul_nonneg (by norm_num) hW0) (Real.sqrt_pos.mpr (mul_pos (by norm_num) ht0)) h.1
  have hV := mul_nonneg (Real.cosh_pos (Real.pi*t)).le (norm_nonneg (multOpp (modulateWindow g v).physical r))
  have hh : Real.sqrt t ≤ Real.sqrt (2*t) := Real.sqrt_le_sqrt (by linarith)
  constructor
  · calc _ = (Real.cosh (Real.pi*t)*‖multOpp (modulateWindow g v).physical r‖)*Real.sqrt t*Real.sqrt t := by
              linear_combination -(Real.cosh (Real.pi*t)*‖multOpp (modulateWindow g v).physical r‖)*(Real.mul_self_sqrt ht0.le)
           _ ≤ _ := (mul_le_mul_of_nonneg_left hh (mul_nonneg hV (Real.sqrt_nonneg _))).trans h1
           _ ≤ principalBudget τ W := by
              unfold principalBudget
              nlinarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg (2*Real.pi))
                    (Real.exp_pos (8*‖(((4*τ:ℝ):ℂ)^2)‖)).le) hW0]
  · intro hsep
    exact (weighted_gamma_bound ht0 (Real.exp_pos _).le (by positivity)
      (sq_pos_of_pos (by linarith [abs_nonneg (v*τ)]))
      (h.2 (hsep.imp (fun h => by linarith) (fun h => by linarith)))).trans_eq (by unfold principalBudget; ring)
end
end DiAdditiveResearch.Signed
end
