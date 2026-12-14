import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeDigits
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridMajors

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace NodeCert

theorem position_nonneg {l : ℤ} (hl : 0 ≤ l) : 0 ≤ position l := by unfold position posUnit; positivity

theorem position_pos {l : ℤ} (hl : 0 < l) : 0 < position l := by unfold position posUnit; positivity

theorem position_nat {l : ℤ} (hl : 0 ≤ l) : position l = (l.toNat:ℝ)/posUnit := by
  rw [position]; congr 1
  exact_mod_cast (Int.toNat_of_nonneg hl).symm

theorem one_over_tick {b : ℕ} (hb : 0 < b) : 1/(b:ℝ) ≤ tickValue (ceilDiv normUnit b) := by
  have H := ceilValue normUnit hb
  unfold tickValue
  apply (le_div_iff₀ (Nat.cast_pos.mpr normUnit_pos)).mpr
  convert H using 1; ring

theorem B2_tick : ‖Fit.B2vec‖ ≤ tickValue curvatureBoundTick := by
  apply Fit.B2vec_bound.trans
  have H := tick_ratio 1023081 normUnit (b := 1000000) (by decide)
  rw [show tickValue normUnit = 1 by norm_num [tickValue,normUnit],mul_one] at H
  exact H

theorem delta_tick_bound {h : ℤ} (hh : 0 ≤ h) : Fit.localError (Fit.eps*position h) ≤ tickValue (deltaTick h) := by
  have hh₀ := position_nonneg hh
  have hB : (0:ℕ) < (5000*posUnit)^3 := by decide
  let Q := quartUp (h.toNat^3) ((5000*posUnit)^3)
  have hp : (Fit.eps*position h)^3 ≤ tickValue Q^4 := by
    have H := tick_quart_pow (h.toNat^3) hB
    push_cast at H
    rw [position_nat hh]
    apply H.trans_eq' (by unfold Fit.eps; ring)
  have he := Mesh.rpow_from_power (show 0 ≤ Fit.eps*position h from mul_nonneg Fit.eps_pos.le hh₀)
    (tickValue_nonneg Q) 3 4 (by decide) hp
  simp only [Nat.cast_ofNat] at he
  rw [deltaTick,tickValue_add,tickValue_mul]
  change 1/500+20*(Fit.eps*position h)^(3/4:ℝ) ≤ _
  exact add_le_add (one_over_tick (b := 500) (by decide)) (mul_le_mul_of_nonneg_left he (by norm_num))

theorem gauge_tick_bound {x y d : ℝ} {t e dh : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (_hd : 0 ≤ d)
    (ht : x ≤ tickValue t) (he : y ≤ tickValue e) (hD : d ≤ tickValue dh) :
    Real.sqrt (x^2+d*y^2) ≤ tickValue (gaugeTick t e dh) := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨tickValue_nonneg _,?_⟩
  have h₁ := (sq_le_sq₀ hx (tickValue_nonneg t)).2 ht
  have h₂ := (sq_le_sq₀ hy (tickValue_nonneg e)).2 he
  have hsum := add_le_add h₁ (mul_le_mul hD h₂ (sq_nonneg y) (tickValue_nonneg dh))
  have hI := tick_sqrt_sq (t^2*normUnit+dh*e^2) (b := normUnit^3) (by exact pow_pos normUnit_pos _)
  apply hsum.trans
  apply hI.trans_eq'
  unfold tickValue
  push_cast
  field_simp

theorem smoothTick_bound (l : ℤ) (hl : 0 ≤ l) (raw curv proj : ℕ) :
    tickValue proj + (26834/1000000:ℝ)*tickValue raw + (position l)^2/2048 *tickValue curv ≤
      tickValue (smoothTick l raw curv proj) := by
  rw [smoothTick,tickValue_add,tickValue_add]
  apply add_le_add (add_le_add le_rfl (tick_ratio 26834 raw (b := 1000000) (by decide)))
  have H := tick_ratio (l.toNat^2) curv (b := posUnit^2*2048) (by decide)
  push_cast at H
  rw [position_nat hl]
  apply H.trans_eq'
  ring

theorem doubleCap_bound {s v : ℤ} (hs : 0 ≤ s) (hv : 0 ≤ v) (n : ℕ) :
    position s * position v * tickValue n ≤ tickValue (doubleCap s v n) := by
  have H := tick_ratio (s.toNat*v.toNat) n (b := posUnit^2) (by decide)
  push_cast at H
  rw [position_nat hs,position_nat hv]
  apply H.trans_eq'
  ring

theorem curvatureTick_bound {l : ℤ} (hl : 0 ≤ l) (p : ℕ) :
    tickValue p+(26834/1000000:ℝ)*tickValue curvatureBoundTick+
      Fit.variationNumber*Real.sqrt (position l/32) ≤ tickValue (curvatureTick l p) := by
  rw [curvatureTick,tickValue_add,tickValue_add,Fit.variationNumber_value]
  apply add_le_add (add_le_add le_rfl (tick_ratio _ _ (b := 1000000) (by decide)))
  have hS : Real.sqrt (position l/32) ≤ tickValue (sqrtUp l.toNat (32*posUnit)) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨tickValue_nonneg _,?_⟩
    rw [position_nat hl]
    have H := tick_sqrt_sq l.toNat (b := 32*posUnit) (by decide)
    push_cast at H
    apply H.trans_eq'
    ring
  exact (mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ) ≤ 64430/16384)).trans
    (tick_ratio _ _ (b := 16384) (by decide))

end NodeCert
end AquilaSpline
