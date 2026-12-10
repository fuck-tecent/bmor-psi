import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.TwistedPrimes
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SevenBlocks

open Real Finset Filter KcThm26
noncomputable section
namespace GoldbachPowers113

/-- A (generous) logarithmic scale allowed by the fixed mark exponent. -/
theorem marked_prime_twists :
    ∀ᶠ N : ℕ in atTop, HypP N (869/200) sevenTwist ((91105/4)*Real.log (Real.log N)) := by
  obtain ⟨C,hC,h⟩ := Twist.prime_twist_interval
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow (r : ℝ) : ∀ᶠ n : ℕ in atTop, (Real.log (n:ℝ))^r ≤ n := by
    have hf := ((isLittleO_log_rpow_rpow_atTop r (show (0:ℝ)<1 by norm_num)).bound zero_lt_one)
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hf,eventually_ge_atTop 2] with n hn h2
    change ‖(Real.log (n:ℝ))^r‖ ≤ 1*‖(n:ℝ)^(1:ℝ)‖ at hn
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _), Real.norm_of_nonneg (Nat.cast_nonneg _)] using hn
  filter_upwards [hl.eventually_ge_atTop (max 100 (1024*C)),hpow (2*(91105/4)),hpow (869/200),
    eventually_ge_atTop 4] with N hL hp hqN hN
  let L := Real.log (N:ℝ)
  change max 100 (1024*C) ≤ L at hL
  have hL100 := (le_max_left ..).trans hL
  have hLC := (le_max_right ..).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hA : sevenTwist = 8747/25 := by norm_num [sevenTwist,majorTwist]
  have hAl : 1 ≤ L^sevenTwist := Real.one_le_rpow hL1 (by rw [hA]; norm_num)
  have hBexp (s : ℝ) : Real.exp (s*Real.log L) = L^s := by rw [Real.rpow_def_of_pos hLp,mul_comm]
  intro κ hk hkL _ χ hχ t ht P hlo hhi a b ha hb
  change (κ:ℝ) ≤ L^(869/200:ℝ) at hkL
  change |t| ≤ L^sevenTwist at ht
  change Real.exp ((91105/4)*Real.log L)/2 ≤ P at hlo
  change P ≤ Real.exp (2*((91105/4)*Real.log L)) at hhi
  rw [hBexp] at hlo
  rw [← mul_assoc,hBexp] at hhi
  have hx := hhi.trans hp
  have hlower : 100 ≤ L^(91105/4:ℝ) :=
    hL100.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1:ℝ) ≤ 91105/4 by norm_num))
  have hp0 : 0 < P := by linarith
  by_cases hab : a ≤ b
  swap
  · rw [Icc_eq_empty hab]; simpa using mul_nonneg hp0.le (Real.rpow_nonneg (Real.log_natCast_nonneg N) (-sevenTwist))
  have ha3 : 3 ≤ a := by exact_mod_cast (by linarith : (3:ℝ) ≤ a)
  have hbpos : (0:ℝ) < b := by exact_mod_cast (by omega : 0<b)
  have hkpos : (0:ℝ) < (N*κ:ℕ) := by exact_mod_cast (NeZero.pos (N*κ))
  have hla : 1 ≤ Real.log (a:ℝ) := by
    have h10 : Real.exp 1 ≤ a := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h10
  have hlg : Real.log (b:ℝ)-Real.log a ≤ 1 := by
    have hr : (b:ℝ) ≤ 2*a := by linarith
    have ha0 : (0:ℝ) < a := by positivity
    have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0<b)
    have hh := Real.log_le_log hb0 hr
    rw [Real.log_mul (by norm_num) ha0.ne'] at hh
    linarith only [hh,Real.log_two_lt_d9]
  have hbound := h χ t a b hχ ha3 hab hla
  have hfactor : 2+(|t|+1)*(Real.log b-Real.log a) ≤ 4*L^sevenTwist := by
    linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ |t|+1) hlg,ht,hAl]
  have hqn : (κ:ℝ) ≤ N := hkL.trans hqN
  have hlog : Real.log (2*((N*κ:ℕ):ℝ)*b) ≤ 4*L := by
    have harg : 2*((N*κ:ℕ):ℝ)*b ≤ (N:ℝ)^4 := by
      push_cast
      calc 2*(N*κ:ℝ)*b ≤ 2*((N:ℝ)*N)*(2*N) := by
             apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqn hNpos.le) (by norm_num)) (by linarith) (by positivity) (by positivity)
           _ ≤ (N:ℝ)^4 := by
             have h4 : (4:ℝ) ≤ N := by exact_mod_cast hN
             nlinarith only [mul_le_mul_of_nonneg_right h4 (pow_nonneg hNpos.le 3)]
    calc Real.log (2*((N*κ:ℕ):ℝ)*b) ≤ Real.log ((N:ℝ)^4) := Real.log_le_log (by positivity) harg
         _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hlog0 : 0 ≤ Real.log (2*((N*κ:ℕ):ℝ)*b) := Real.log_nonneg (by
    have hk1 : (1:ℝ) ≤ N*κ := by exact_mod_cast (by nlinarith : 1 ≤ N*κ)
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    push_cast; nlinarith only [one_le_mul_of_one_le_of_one_le hk1 hb1])
  have hsqrt : Real.sqrt b ≤ 2*Real.sqrt P := by
    have hbnn := Real.sqrt_nonneg (b:ℝ); have hpnn := Real.sqrt_nonneg P
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg b : 0 ≤ (b:ℝ)),Real.sq_sqrt hp0.le,hb,
      mul_self_le_mul_self hbnn (show Real.sqrt b ≤ Real.sqrt b by rfl),hp0,hbnn,hpnn,
      sq_nonneg (Real.sqrt b+2*Real.sqrt P)]
  have hbpow : L^(2*sevenTwist+3) ≤ Real.sqrt P := by
    apply (Real.le_sqrt (Real.rpow_nonneg hLp.le _) hp0.le).mpr
    have hbig : 2*L^(2*(2*sevenTwist+3)) ≤ L^(91105/4:ℝ) := by
      calc 2*L^(2*(2*sevenTwist+3)) ≤ L^1*L^(2*(2*sevenTwist+3)) := by rw [pow_one]; gcongr; linarith
           _ = L^(1+2*(2*sevenTwist+3)) := by rw [Real.rpow_add hLp,Real.rpow_one,pow_one]
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hA]; norm_num)
    rw [← Real.rpow_natCast,← Real.rpow_mul hLp.le]; push_cast
    rw [mul_comm (2*sevenTwist+3)]; linarith only [hbig,hlo]
  have hsave : (128*C)*L^(2*sevenTwist+2) ≤ Real.sqrt P := by
    calc (128*C)*L^(2*sevenTwist+2) ≤ L*L^(2*sevenTwist+2) := by gcongr; linarith
         _ = L^(2*sevenTwist+3) := by simpa [Real.rpow_add hLp] using (show L^(1+(2*sevenTwist+2)) = L^(2*sevenTwist+3) from congrArg (fun r:ℝ => L^r) (by ring))
         _ ≤ _ := hbpow
  change _ ≤ P*L^(-sevenTwist)
  apply hbound.trans
  calc _ ≤ (4*L^sevenTwist)*(C*(2*Real.sqrt P)*(4*L)^2) := by
         exact mul_le_mul hfactor (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC.le)
           (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
       _ = Real.sqrt P*((128*C)*L^(2*sevenTwist+2))*L^(-sevenTwist) := by
         rw [Real.rpow_add hLp,show 2*sevenTwist = sevenTwist+sevenTwist by ring,Real.rpow_add hLp,
           show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_neg hLp.le]
         field_simp <;> norm_num
       _ ≤ Real.sqrt P*Real.sqrt P*L^(-sevenTwist) := by gcongr
       _ = _ := by rw [Real.mul_self_sqrt hp0.le]

end GoldbachPowers113
