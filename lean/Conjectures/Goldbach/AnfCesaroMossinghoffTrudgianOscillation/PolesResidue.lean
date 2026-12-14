import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PolesCore
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.MellinDCore

/-!
# Reading zeta multiplicities from the Mellin transform

The same horizontal limit works on the critical line and to its right. At an
interior point the Mellin transform is continuous, so its residue must vanish.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace CesOsc.Poles

private theorem ofReal_right :
    Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

private theorem approach (w : ℂ) :
    Tendsto (fun h : ℝ => w + (h : ℂ)) (𝓝[>] 0) (𝓝[≠] w) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [add_zero] using (tendsto_const_nhds (x := w)).add ofReal_right
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : 0 < h := hh
    exact fun he => (Complex.ofReal_ne_zero.mpr hp.ne') (add_eq_left.mp he)

variable {M R : ℂ → ℂ}

theorem residue
    (he : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 →
      (M z + 1 / (z - 1) + R z) * riemannZeta z = -Complex.Gamma z * deriv riemannZeta z)
    {w : ℂ} (hw : 1 / 2 ≤ w.re) (hw' : w.re < 1) (hR : ContinuousAt R w) :
    Tendsto (fun h : ℝ => (h : ℂ) * M (w + h)) (𝓝[>] 0)
      (𝓝 (-Complex.Gamma w * (analyticOrderNatAt riemannZeta w : ℂ))) := by
  have hw1 : w ≠ 1 := by intro h; simp [h] at hw'
  have ha := approach w
  have hat := (tendsto_nhdsWithin_iff.mp ha).1
  have hlog := (log_residue (analyticOn_riemannZeta w hw1) (finite_order hw1)).comp ha
  have hgam := (MellinDCore.gamma_analytic (show 0 < w.re by linarith)).continuousAt.tendsto.comp hat
  have hc : ContinuousAt (fun z : ℂ => 1 / (z - 1) + R z) w :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hw1)).add hR
  have ht := (hgam.neg.mul hlog).sub (ofReal_right.mul (hc.tendsto.comp hat))
  rw [zero_mul, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ha.eventually (zeta_punctured hw1),
    hat.eventually (continuousAt_id.eventually_ne hw1)] with h hh hn hn1
  have hs : 1 / 2 < (w + (h : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact lt_of_le_of_lt hw (lt_add_of_pos_right _ hh)
  have heq := he (w + h) hs hn1
  have hdiv : M (w + h) + 1 / (w + h - 1) + R (w + h) =
      -Complex.Gamma (w + h) * logDeriv riemannZeta (w + h) := by
    rw [logDeriv_apply, ← mul_div_assoc]
    exact (eq_div_iff hn).mpr heq
  simp only [Function.comp_apply, add_sub_cancel_left]
  linear_combination -(h : ℂ) * hdiv

theorem rh (hM : ∀ w : ℂ, 1 / 2 < w.re → ContinuousAt M w)
    (hR : ∀ w : ℂ, 0 < w.re → ContinuousAt R w)
    (he : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 →
      (M z + 1 / (z - 1) + R z) * riemannZeta z = -Complex.Gamma z * deriv riemannZeta z) :
    RiemannHypothesis := by
  apply rh_of_nonzero
  intro w hw hw'
  have hw1 : w ≠ 1 := by intro h; simp [h] at hw'
  have hw0 : 0 < w.re := by linarith
  have hlim := residue he hw.le hw' (hR w hw0)
  have hzero := ofReal_right.mul ((hM w hw).tendsto.comp
    (tendsto_nhdsWithin_iff.mp (approach w)).1)
  rw [zero_mul] at hzero
  have hz := tendsto_nhds_unique hlim hzero
  have hmult : analyticOrderNatAt riemannZeta w = 0 := by
    exact_mod_cast (mul_eq_zero.mp hz).resolve_left
      (neg_ne_zero.mpr (Complex.Gamma_ne_zero_of_re_pos hw0))
  apply (analyticOn_riemannZeta w hw1).analyticOrderAt_eq_zero.mp
  rw [← Nat.cast_analyticOrderNatAt (finite_order hw1), hmult, Nat.cast_zero]

end CesOsc.Poles
