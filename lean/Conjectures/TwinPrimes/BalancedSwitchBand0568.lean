import Mathlib
import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.TwinPrimes.BlueBalancedSwitchLower

open Real Filter Finset TwinSwitch.Finish ChenCore

set_option maxRecDepth 4000 in
theorem Conjectures.TwinPrimes.BalancedSwitchBand0568 : (letI := Classical.propDecidable;
let C₂ : ℝ := ∏' ℓ : Nat.Primes, if 2 < ℓ.1 then 1 - 1 / ((ℓ.1 : ℝ) - 1)^2 else 1;
let M : ℕ → ℝ := fun X => 2 * C₂ * (X : ℝ) / (Real.log (X : ℝ))^2;
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
  (((((Finset.range (X + 1)).product (Finset.range (X + 1))).filter fun rq =>
    let r := rq.1; let q := rq.2;
    r.Prime ∧ q.Prime ∧ r < q ∧ (r * q - 2).Prime ∧
      X < 2 * (r * q) ∧ r * q ≤ X ∧ X^9 ≤ r^20 ∧ r^100 ≤ X^49).card : ℝ)
    ≤ ((71 : ℝ) / 125 + ε) * M X / 2)) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp
    ((TwinSwitch.OrdinaryBand.half_count TwinSwitch.Sieve.rectUpper 0 (by decide)).and
     (TwinSwitch.OrdinaryBand.half_count TwinSwitch.Sieve.rectUpper 80 (by decide)))
  refine ⟨max X₀ 3, le_max_right _ _, ?_⟩
  intro X hX
  have hx : (1 : ℝ) < X := by
    exact_mod_cast (show 1 < X by omega)
  have hx' : (0 : ℝ) < X := by linarith
  have hs := scale_pos hx
  obtain ⟨hlower,hupper⟩ := hX₀ X (by omega)
  let T := ((Finset.range (X+1)).product (Finset.range (X+1))).filter fun rq =>
    let r := rq.1
    let q := rq.2
    r.Prime ∧ q.Prime ∧ r < q ∧ (r*q-2).Prime ∧
      X < 2*(r*q) ∧ r*q ≤ X ∧ X^9 ≤ r^20 ∧ r^100 ≤ X^49
  let cut := fun z : ℕ × ℕ => z.1^100 < X^47
  have hL : ((T.filter cut).card : ℝ) ≤ 28241/100000 * scale X := by
    apply hlower
    intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨_,hz⟩ := mem_filter.mp hz
    obtain ⟨hr,hq,_,hprime,hl,hu,ha,_⟩ := hz
    have hr' : (0 : ℝ) < z.1 := Nat.cast_pos.mpr hr.pos
    have h₁ := log_le_log (pow_pos hx' 9)
      (show (X : ℝ)^9 ≤ (z.1 : ℝ)^20 by exact_mod_cast ha)
    have h₂ := log_lt_log (pow_pos hr' 100)
      (show (z.1 : ℝ)^100 < (X : ℝ)^47 by exact_mod_cast (show z.1^100 < X^47 from hb))
    simp only [log_pow, Nat.cast_ofNat] at h₁ h₂
    simp only [Nat.cast_zero, zero_div, add_zero]
    exact ⟨hr,by linarith only [h₁],by linarith only [h₂],hq,hprime,hl,hu⟩
  have hU : ((T.filter (fun z => ¬cut z)).card : ℝ) ≤ 28241/100000 * scale X := by
    apply hupper
    intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨_,hz⟩ := mem_filter.mp hz
    obtain ⟨hr,hq,_,hprime,hl,hu,_,ha⟩ := hz
    have hr' : (0 : ℝ) < z.1 := Nat.cast_pos.mpr hr.pos
    have hb' : X^47 ≤ z.1^100 := le_of_not_gt hb
    have h₁ := log_le_log (pow_pos hx' 47)
      (show (X : ℝ)^47 ≤ (z.1 : ℝ)^100 by exact_mod_cast hb')
    have h₂ := log_le_log (pow_pos hr' 100)
      (show (z.1 : ℝ)^100 ≤ (X : ℝ)^49 by exact_mod_cast ha)
    simp only [log_pow, Nat.cast_ofNat] at h₁ h₂
    simp only [Nat.cast_ofNat]
    exact ⟨hr,by linarith only [h₁],by linarith only [h₂],hq,hprime,hl,hu⟩
  have htotal := add_le_add hL hU
  rw [← Nat.cast_add, card_filter_add_card_filter_not] at htotal
  have hgoal : (T.card : ℝ) ≤ (71/125 + ε) * (2*twinConst*X/(log X)^2) / 2 := by
    rw [show (71/125 + ε) * (2*twinConst*X/(log X)^2) / 2 =
      (71/125 + ε) * scale X by unfold scale; ring]
    exact htotal.trans (by linarith only [hs, mul_pos hε hs])
  convert hgoal using 1
  · unfold T
    congr 2
    ext z
    simp only [mem_filter]
  · unfold twinConst
    congr 7
    funext l
    by_cases h : 2 < l.1 <;> simp [h]
