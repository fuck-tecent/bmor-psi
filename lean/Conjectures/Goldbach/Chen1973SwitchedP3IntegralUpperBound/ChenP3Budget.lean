import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Weight
open Finset Filter
namespace ChenP3Weight

theorem weighted_budget {X R : ℕ} {C : ℝ} (S : Finset ℕ) (rem : ℕ → ℝ)
    (hR : 1≤R) (hRX : R^2≤X) (hlog : 1≤Real.log (X:ℝ)) (hC:0≤C)
    (hp : ∀ d∈S, |rem d| ≤ (2*(X:ℝ))/(d.totient:ℝ))
    (hm : ∑ d∈S,(9:ℝ)^d.primeFactors.card/(d.totient:ℝ) ≤ (harmonic (R^2):ℝ)^16)
    (hu : ∑ d∈S,|rem d| ≤ C*(X:ℝ)/(Real.log (X:ℝ))^32) :
    ∑ d∈S,(3:ℝ)^d.primeFactors.card*|rem d| ≤ (512*(1+C))*(X:ℝ)/(Real.log (X:ℝ))^8 := by
  let L := Real.log (X:ℝ)
  let W := ∑ d∈S,(3:ℝ)^d.primeFactors.card * |rem d|
  have hl : 0<L := lt_of_lt_of_le zero_lt_one hlog
  have hrp : (0:ℝ)<(R^2:ℕ) := by exact_mod_cast (show 0<R^2 by positivity)
  have hH : (harmonic (R^2) : ℝ) ≤ 2*L := by
    have hle := Real.log_le_log hrp (by exact_mod_cast hRX : ((R^2:ℕ):ℝ)≤X)
    linarith [harmonic_le_one_add_log (R^2)]
  have hH0 : 0≤(harmonic (R^2):ℝ) := by rw [harmonic_eq_sum_Icc];push_cast;positivity
  have hpow := pow_le_pow_left₀ hH0 hH 16
  have hcs := weighted_square S rem (2*(X:ℝ)) ((harmonic (R^2):ℝ)^16) (by positivity) hp hm
  have ew : W^2 ≤ (2*(X:ℝ)*(2*L)^16) * (C*(X:ℝ)/L^32) :=
    hcs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hu
      (sum_nonneg (fun d _ => abs_nonneg (rem d))) (by positivity))
  have W0 : 0≤W := by dsimp [W]; positivity
  change W ≤ 512*(1+C)*X / L^8
  apply (le_div_iff₀ (pow_pos hl _)).mpr
  have q : (W*L^8)^2 ≤ 131072*C*(X:ℝ)^2 := by
    calc (W*L^8)^2 = W^2 * L^16 := by ring
         _ ≤ (2*(X:ℝ)*(2*L)^16)*(C*(X:ℝ)/L^32)*L^16 := mul_le_mul_of_nonneg_right ew (by positivity)
         _ = _ := by field_simp [hl.ne'];ring
  have coeff : 131072*C ≤ (512*(1+C))^2 := by nlinarith [sq_nonneg C]
  have q' : (W*L^8)^2 ≤ (512*(1+C)*(X:ℝ))^2 := by
    simpa only [mul_pow] using q.trans (mul_le_mul_of_nonneg_right coeff (sq_nonneg (X:ℝ)))
  nlinarith only [q',mul_nonneg W0 (pow_nonneg hl.le 8),show 0≤512*(1+C)*(X:ℝ) by positivity]

theorem primes_card_le_log {X : ℕ} (hx : 0<X) : X.primeFactors.card ≤ Nat.log 2 X := by
  have h : 2^X.primeFactors.card ≤ X := by
    calc _ = ∏ p ∈ X.primeFactors, 2 := by simp
         _ ≤ ∏ p ∈ X.primeFactors, p := Finset.prod_le_prod (fun i hi=>(Nat.prime_of_mem_primeFactors hi).two_le)
         _ ≤ X := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd X)
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h

end ChenP3Weight
