import Mathlib
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.TwinPrimes.BlueBalancedSwitchLower

open Real Filter Finset TwinSwitch.Finish ChenCore

set_option maxRecDepth 4000 in
theorem Conjectures.TwinPrimes.BlueBalancedSwitchUpper : (by
  classical
  exact
    let C₂ : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then 1 - 1 / ((l.1 : ℝ) - 1)^2 else 1
    let M := fun X : ℕ => 2 * C₂ * (X : ℝ) / (Real.log (X : ℝ))^2
    let pairs := fun X : ℕ => ((Finset.range (X+1)).product (Finset.range (X+1))).filter fun rq =>
      let r := rq.1
      let q := rq.2
      r.Prime ∧ q.Prime ∧ r<q ∧ (r*q-2).Prime ∧
        X<2*(r*q) ∧ r*q≤X ∧ X^9≤r^20 ∧ r^100≤X^49
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, 3≤X₀ ∧ ∀ X≥X₀,
      (((pairs X).filter (fun rq => X^47 ≤ rq.1^100)).card : ℝ) ≤ ((71 : ℝ)/250+ε)*M X/2) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp
    (TwinSwitch.OrdinaryBand.half_count TwinSwitch.Sieve.rectUpper 80 (by decide))
  refine ⟨max X₀ 3, le_max_right _ _, ?_⟩
  intro X hX
  have hx : (1 : ℝ) < X := by
    exact_mod_cast (show 1 < X by omega)
  have hx' : (0 : ℝ) < X := by linarith
  have hs := scale_pos hx
  refine le_trans (hX₀ X (by omega) _ ?_) ?_
  · intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨_,hz⟩ := mem_filter.mp hz
    obtain ⟨hr,hq,_,hprime,hl,hu,_,ha⟩ := hz
    have hr' : (0 : ℝ) < z.1 := Nat.cast_pos.mpr hr.pos
    have h₁ := log_le_log (pow_pos hx' 47)
      (show (X : ℝ)^47 ≤ (z.1 : ℝ)^100 by exact_mod_cast hb)
    have h₂ := log_le_log (pow_pos hr' 100)
      (show (z.1 : ℝ)^100 ≤ (X : ℝ)^49 by exact_mod_cast ha)
    simp only [log_pow, Nat.cast_ofNat] at h₁ h₂
    simp only [Nat.cast_ofNat]
    exact ⟨hr,by linarith only [h₁],by linarith only [h₂],hq,hprime,hl,hu⟩
  · change 28241/100000 * scale X ≤ (71/250 + ε) * (2*twinConst*X/(log X)^2) / 2
    rw [show (71/250 + ε) * (2*twinConst*X/(log X)^2) / 2 =
      (71/250 + ε) * scale X by unfold scale; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) hs.le
