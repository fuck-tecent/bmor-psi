import Conjectures.Goldbach.Ogp14SecondUnion14.Density

open Finset Filter FiniteLevel Topology
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def baseAt (depth bound : ℕ) := ⌈(bound : ℝ) ^ ((4 * depth + 4 : ℝ)⁻¹)⌉₊

theorem base_growth (depth : ℕ) : Tendsto (baseAt depth) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by positivity : 0 < (4 * depth + 4 : ℝ)⁻¹)).comp
    tendsto_natCast_atTop_atTop)

lemma base_window (depth : ℕ) : ∀ᶠ bound : ℕ in atTop,
    bound ≤ (baseAt depth bound)^(4*depth+4) ∧
    (baseAt depth bound)^(4*depth+3) ≤ bound ∧
    Real.log (2 * bound) ≤ baseAt depth bound := by
  let deg := 4 * depth + 4
  have dp : 0 < deg := by unfold deg; omega
  let root := fun bound : ℕ => (bound : ℝ)^((deg : ℝ)⁻¹)
  have eq (bound) : root bound ^ deg = bound := Real.rpow_inv_natCast_pow (by positivity) dp.ne'
  have logsmall := (isLittleO_log_rpow_atTop (r := (deg : ℝ)⁻¹) (by positivity)).def
    (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop 2,(base_growth depth).eventually (eventually_ge_atTop (2^deg)),
    tendsto_natCast_atTop_atTop.eventually logsmall] with bound two big small
  have pos : (2 : ℝ) ≤ bound := by exact_mod_cast two
  have one : (1 : ℝ) ≤ bound := by linarith
  have large : 1 ≤ root bound := Real.one_le_rpow one (by positivity)
  have nonneg := zero_le_one.trans large
  have same : baseAt depth bound = ⌈root bound⌉₊ := by simp [baseAt,root,deg]
  have low : root bound ≤ (baseAt depth bound : ℝ) := same.symm ▸ Nat.le_ceil _
  have high : (baseAt depth bound : ℝ) ≤ 2 * root bound := by
    rw [same]; linarith [Nat.ceil_lt_add_one nonneg]
  have bigpow := pow_le_pow_left₀ (by positivity) high deg
  rw [mul_pow,eq] at bigpow
  have upper : baseAt depth bound ^ deg ≤ 2 ^ deg * bound := by exact_mod_cast bigpow
  refine ⟨?_,?_,?_⟩
  · have boundpow := pow_le_pow_left₀ nonneg low deg
    rw [eq] at boundpow
    exact_mod_cast boundpow
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ deg)
    refine le_trans ?_ upper
    rw [show deg = (4*depth+3)+1 from rfl, pow_succ' (baseAt depth bound) (4*depth+3)]
    exact Nat.mul_le_mul_right _ big
  · change ‖Real.log (bound : ℝ)‖ ≤ _ * ‖root bound‖ at small
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg one),Real.norm_eq_abs,abs_of_nonneg nonneg] at small
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) pos]

lemma small_power (depth : ℕ) {cost eps : ℝ} (hc : 0 < cost) (he : 0 < eps) :
    ∀ᶠ bound : ℕ in atTop,
      cost * (baseAt depth bound : ℝ)^(4*depth+3) ≤ eps * (primesTo bound).card := by
  let deg := 4 * depth + 4
  let power := 4 * depth + 3
  let constant := cost * 2^power
  have pos : 0 < constant := by unfold constant; positivity
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have small := (isLittleO_log_rpow_atTop (r := (deg : ℝ)⁻¹) (by unfold deg; positivity)).def
    (div_pos (mul_pos he logpos) pos)
  filter_upwards [eventually_ge_atTop 4,tendsto_natCast_atTop_atTop.eventually small] with bound hb hlog
  let root := (bound : ℝ)^((deg : ℝ)⁻¹)
  have hr : 0 ≤ root := by unfold root; positivity
  have hl : 0 < Real.log bound := Real.log_pos (by exact_mod_cast (show 1 < bound by omega))
  change ‖Real.log (bound : ℝ)‖ ≤ eps * Real.log 2 / constant * ‖root‖ at hlog
  rw [Real.norm_eq_abs,abs_of_pos hl,Real.norm_eq_abs,abs_of_nonneg hr,div_mul_eq_mul_div,
    le_div_iff₀ pos] at hlog
  have eq : root ^ deg = (bound : ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by unfold deg; omega)
  have high : (baseAt depth bound : ℝ) ≤ 2 * root := by
    have same : baseAt depth bound = ⌈root⌉₊ := by simp [baseAt,root,deg]
    have one : 1 ≤ root := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ bound by omega)) (by positivity)
    rw [same]; linarith [Nat.ceil_lt_add_one hr]
  rw [primes_count]
  calc
    _ ≤ cost * (2 * root)^power := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) high power) hc.le
    _ = constant * root^power := by rw [mul_pow,mul_assoc]
    _ ≤ eps * ((bound : ℝ) * Real.log 2 / Real.log bound) := by
      rw [← mul_div_assoc,le_div_iff₀ hl]
      calc
        _ = Real.log bound * constant * root^power := by ring
        _ ≤ eps * Real.log 2 * root * root^power := mul_le_mul_of_nonneg_right hlog (by positivity)
        _ = eps * (root^deg * Real.log 2) := by rw [show deg = power + 1 from rfl,pow_succ]; ring
        _ = _ := by rw [eq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Chebyshev.pi_ge_of_four_le hb) he.le

lemma scale_level {depth : ℕ} (hd : 25 ≤ depth) :
    ∀ᶠ bound : ℕ in atTop, scaleAt bound ^ 24 ≤ baseAt depth bound ^ depth := by
  filter_upwards [eventually_ge_atTop 1, base_window depth,
    (base_growth depth).eventually (eventually_ge_atTop (2^2400))] with bound hb win big
  obtain ⟨_,_,hs⟩ := scale_spec hb
  have hpow := pow_le_pow_left₀ (by positivity) hs 100
  rw [mul_pow,show ((bound : ℝ)^((100 : ℝ)⁻¹))^100 = bound by
    simpa using Real.rpow_inv_natCast_pow (x := (bound : ℝ)) (n := 100) (by positivity) (by decide)] at hpow
  have up : scaleAt bound ^ 100 ≤ 2^100 * bound := by exact_mod_cast hpow
  have pos : 0 < baseAt depth bound := lt_of_lt_of_le (by positivity) big
  apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (Nat.zero_le _)
  calc
    _ = (scaleAt bound ^ 100)^24 := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ (2^100 * baseAt depth bound^(4*depth+4))^24 :=
      Nat.pow_le_pow_left (up.trans (Nat.mul_le_mul_left _ win.1)) _
    _ = 2^2400 * baseAt depth bound^((4*depth+4)*24) := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ baseAt depth bound * baseAt depth bound^((4*depth+4)*24) := Nat.mul_le_mul_right _ big
    _ = baseAt depth bound^(1+(4*depth+4)*24) := by rw [pow_add,pow_one]
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right pos (by omega)

theorem cutoff_cost (depth : ℕ) {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ bound : ℕ in atTop,
      ((baseAt depth bound ^ depth : ℕ) : ℝ)^2 * errorScale bound ≤ eps * (primesTo bound).card := by
  filter_upwards [eventually_ge_atTop 3,base_window depth,small_power depth zero_lt_one he]
    with bound hb win small
  have sqrt : Real.sqrt bound ≤ (baseAt depth bound : ℝ)^(2*depth+2) := by
    apply (Real.sqrt_le_iff).mpr
    rw [← pow_mul,show (2*depth+2)*2 = 4*depth+4 by omega]
    exact ⟨by positivity,by exact_mod_cast win.1⟩
  have nonneg : 0 ≤ Real.log (2 * bound) := Real.log_nonneg (by
    have aux : (3 : ℝ) ≤ bound := by exact_mod_cast hb
    linarith)
  rw [one_mul] at small
  rw [Nat.cast_pow,errorScale]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul sqrt win.2.2 nonneg (by positivity))
    (by positivity)) (le_trans ?_ small)
  rw [← pow_mul,← pow_succ,← pow_add,show depth*2 + (2*depth+2+1) = 4*depth+3 by omega]

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
