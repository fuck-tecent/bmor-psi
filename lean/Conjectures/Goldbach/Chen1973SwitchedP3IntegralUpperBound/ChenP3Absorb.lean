import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Sieve
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenTerminalGeometry

open Filter
namespace ChenP3Sieve

theorem absorb_errors (η K : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, let X := 2*N
      ∀ R : ℕ, (R:ℝ) ≤ 2*Real.sqrt (X:ℝ) →
        (R:ℝ)+1+(Nat.log 2 X:ℝ)+K*(X:ℝ)/(Real.log X)^8 ≤
          η*series N*(X:ℝ)/(Real.log X)^2 := by
  let c : ℝ := 2*(∏' p : Nat.Primes, ChenG3SwitchedUpper.c2Factor p)
  have hc : 0<c := mul_pos (by norm_num) ChenG3SwitchedUpper.c2_pos
  have hec : 0 < η*c := mul_pos hη hc
  have hnat : Tendsto (fun N:ℕ => ((2*N:ℕ):ℝ)) atTop atTop := by
    have hm : Tendsto (fun n:ℕ => 2*n) atTop atTop := tendsto_atTop_atTop.mpr
      fun b => ⟨b,fun n hn => by omega⟩
    exact tendsto_natCast_atTop_atTop.comp hm
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hy := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hnat
  have hpow := hnat.eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 2 (by norm_num : (0:ℝ)<1/4))
  filter_upwards [eventually_ge_atTop 1, hpow, hy.eventually_ge_atTop (10/(η*c)),
    hlog.eventually_ge_atTop (max 1 (2*|K|/(η*c)))] with N hN hpow hy hlog
  intro X R hR
  let L := Real.log (X:ℝ)
  let y := (X:ℝ)^(1/4:ℝ)
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by dsimp [X];omega)
  have hx0 : (0:ℝ) < X := zero_lt_one.trans_le hx
  have hL : 1 ≤ L := (le_max_left ..).trans hlog
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have hLp : L^2 ≤ y := by simpa [L,y, X] using hpow
  have hroot : Real.sqrt (X:ℝ) = y^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast y 2, ← Real.rpow_mul hx0.le]
    norm_num
  have hx4 : (X:ℝ) = y^4 := by
    rw [← Real.rpow_natCast y 4, ← Real.rpow_mul hx0.le]; norm_num
  have hsize : (R:ℝ)+1+(Nat.log 2 X:ℝ) ≤ 5*y^2 := by
    have hg := ChenMoving.nat_log_two_growth X (by exact_mod_cast hx)
    rw [hroot] at hR
    change _ ≤ 2*L at hg
    nlinarith only [hg,hR,hL,hLp,hY,mul_nonneg (sub_nonneg.mpr hL) hL0.le,
      mul_nonneg (sub_nonneg.mpr hY) (zero_le_one.trans hY)]
  have hy3 : 0 ≤ y^3 := by positivity
  have hybig : 10 ≤ η*c*y := by
    change 10/(η*c) ≤ y at hy
    have := (div_le_iff₀ hec).mp hy
    linarith only [this, mul_comm y (η*c)]
  have hnum : ((R:ℝ)+1+(Nat.log 2 X:ℝ))*L^2 ≤ (η*c/2)*X := calc
    _ ≤ (5*y^2)*y := mul_le_mul hsize hLp (sq_nonneg _) (by positivity)
    _ ≤ (η*c/2)*X := by rw [hx4]; nlinarith only [mul_le_mul_of_nonneg_right hybig hy3]
  have hK : 2*|K| ≤ η*c*L^6 := by
    have hh : 2*|K|/(η*c) ≤ L := (le_max_right ..).trans hlog
    have h1 := (div_le_iff₀ hec).mp hh
    have h6 : L ≤ L^6 := by simpa using pow_le_pow_right₀ hL (by decide : 1≤6)
    linarith only [h1,mul_le_mul_of_nonneg_left h6 hec.le,mul_comm L (η*c)]
  have hpart : K*(X:ℝ)/L^8 ≤ (η*c/2)*(X:ℝ)/L^2 := by
    rw [div_le_div_iff₀ (pow_pos hL0 8) (pow_pos hL0 2)]
    have h2 : K ≤ (η*c/2)*L^6 := by linarith only [hK,le_abs_self K]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx0.le (sq_nonneg L))
    linarith only [h3]
  have hs : (R:ℝ)+1+(Nat.log 2 X:ℝ) ≤ (η*c/2)*X/L^2 :=
    (le_div_iff₀ (pow_pos hL0 2)).mpr hnum
  change _ + K*(X:ℝ)/L^8 ≤ η*series N*X/L^2
  calc
    _ ≤ (η*c/2)*X/L^2 + (η*c/2)*X/L^2 := add_le_add hs hpart
    _ = η*c*X/L^2 := by ring
    _ ≤ _ := by gcongr; exact series_lower N

end ChenP3Sieve
