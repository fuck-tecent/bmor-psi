import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergDensity

open Filter Finset

namespace KcShiftTuple

private theorem eventual_pow_log (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^s ≤ X^ε := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (s : ℝ) hε).bound zero_lt_one,
    eventually_ge_atTop (1 : ℝ)] with X h hx
  simpa [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),abs_of_nonneg (pow_nonneg (Real.log_nonneg hx) s),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) ε)] using h

/-- The elementary choices of Selberg level and prime cutoffs give a power
saving in the remainder and cost at most one iterated logarithm in density. -/
theorem selberg_scales (s : ℕ) (hs : 1 ≤ s) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Q : ℝ in atTop,
      let L := Real.log Q
      let w := (Real.log L)^2
      ∃ z : ℝ, ∃ ξ : ℕ, 2 ≤ w ∧ (s : ℝ) ≤ w ∧ w ≤ z ∧ z ≤ Q/2 ∧
        1 < ξ ∧ 2*s*(Real.log z+Real.log 4+4) ≤ Real.log ξ ∧
        (Real.log w / Real.log z)^s ≤ A*(Real.log L)/L^s ∧
        (ξ : ℝ)^8 ≤ Q/L^s := by
  let δ := 1 / (200*(s : ℝ))
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/2 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hsd : (s : ℝ)*δ = 1/200 := by dsimp [δ]; field_simp
  let A := (2/δ)^s
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*(s : ℝ)*(Real.log 4+4)+2)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (max 2 (s : ℝ))),
    Real.tendsto_log_atTop.eventually (eventual_pow_log 2 (by norm_num : (0:ℝ)<1)),
    eventual_pow_log 1 hδ, eventual_pow_log s (by norm_num : (0:ℝ)<1/3),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventual_pow_log s (by norm_num : (0:ℝ)<1)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).eventually (eventually_ge_atTop 2)]
    with Q hQ hL hll hwL hLz hpow hlogpow hx
  let L := Real.log Q
  let ll := Real.log L
  let w := ll^2
  let z := Q^δ
  let ξ := ⌊Q^(1/12:ℝ)⌋₊
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hl4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  change 100*(s:ℝ)*(Real.log 4+4)+2 ≤ L at hL
  have hL0 : 0 < L := by nlinarith [mul_nonneg hs0.le (show 0 ≤ Real.log 4+4 by linarith)]
  change max 2 (s : ℝ) ≤ ll at hll
  have hll2 : 2 ≤ ll := (le_max_left _ _).trans hll
  have hsll : (s : ℝ) ≤ ll := (le_max_right _ _).trans hll
  have hllw : ll ≤ w := by dsimp [w]; nlinarith
  have hwz : w ≤ z := (by simpa [w,ll,L] using hwL : w ≤ L).trans (by simpa [z,L] using hLz)
  have hhalf : z ≤ Q/2 := calc
    z ≤ Q^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 hδ'
    _ ≤ Q/2 := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt hQ0.le,sq_nonneg (Real.sqrt Q-2)]
  have hprod : Q^(1/24:ℝ) * Q^(1/24:ℝ) = Q^(1/12:ℝ) := by rw [← Real.rpow_add hQ0]; norm_num
  change 2 ≤ Q^(1/24:ℝ) at hx
  have hξ : Q^(1/24:ℝ) ≤ (ξ : ℝ) := by
    have hf := Nat.lt_floor_add_one (Q^(1/12:ℝ))
    dsimp [ξ]; nlinarith [hprod,sq_nonneg (Q^(1/24:ℝ)-2)]
  have hξ2 : 2 ≤ ξ := by exact_mod_cast hx.trans hξ
  have hlogξ := Real.log_le_log (by positivity) hξ
  rw [Real.log_rpow hQ0] at hlogξ
  have hlogz : Real.log z = δ*L := Real.log_rpow hQ0 _
  refine ⟨z,ξ,hll2.trans hllw,hsll.trans hllw,hwz,hhalf,by omega,?_,?_,?_⟩
  · rw [hlogz]
    change (1/24 : ℝ)*L ≤ Real.log ξ at hlogξ
    have he : (s : ℝ)*δ*L = L/200 := by rw [hsd]; ring
    nlinarith only [hL,hL0,hlogξ,he]
  · rw [hlogz, show Real.log w = 2 * Real.log ll by simp [w,Real.log_pow]]
    change (2*Real.log ll/(δ*L))^s ≤ A*ll/L^s
    rw [show 2*Real.log ll/(δ*L) = (2/δ)*Real.log ll/L by ring,div_pow,mul_pow]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hL0.le _)
    exact mul_le_mul_of_nonneg_left (by simpa [ll,L] using hlogpow) (by positivity)
  · have hξup : (ξ : ℝ) ≤ Q^(1/12:ℝ) := Nat.floor_le (by positivity)
    have hξpow := pow_le_pow_left₀ (Nat.cast_nonneg ξ) hξup 8
    rw [le_div_iff₀ (pow_pos hL0 s)]
    calc _ ≤ (Q^(1/12:ℝ))^8 * Q^(1/3:ℝ) := mul_le_mul hξpow hpow (pow_nonneg hL0.le s) (by positivity)
         _ = Q := by
           rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le, ← Real.rpow_add hQ0]
           norm_num

end KcShiftTuple
