import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

/-! Absorb the exponential sieve losses and the normalized counting error. -/
noncomputable section
open Filter Real
namespace ProbeSieve

theorem saving : ∀ᶠ N : ℕ in Filter.atTop, ∀ (k : ℕ) (r : ℝ), 1 ≤ k → k ≤ 6 →
    (97/100:ℝ) * Real.log (Real.log (N:ℝ)) ≤ r → r ≤ 25 * Real.log (Real.log (N:ℝ)) →
    (Real.exp (-(k:ℝ)*r) + Real.exp (2*(k:ℝ)*r - depth N * Real.log 2)) *
      Real.log (N:ℝ)^k + 1 ≤ Real.log (N:ℝ) ^ (1/4:ℝ) := by
  have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 100)] with N hL ht
  intro k r _hk hk hr hr'
  let t := Real.log (Real.log (N : ℝ))
  change 100 ≤ t at ht
  change 0 < Real.log (N : ℝ) at hL
  change 97 / 100 * t ≤ r at hr
  change r ≤ 25 * t at hr'
  have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk
  have ht' : 0 ≤ t := by linarith
  have hkt := mul_le_mul_of_nonneg_right hk' ht'
  have hd : 2000 * t ≤ (depth N : ℝ) := by
    unfold depth
    push_cast
    change 2000 * t ≤ 2 * (⌈1000*t⌉₊ : ℝ)
    linarith [Nat.le_ceil (1000*t)]
  have hd' : (depth N : ℝ) * log 2 ≥ 1000 * t := by
    have h2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (depth N) : 0 ≤ (depth N : ℝ))]
  have ha : exp (-(k:ℝ)*r + k*t) ≤ exp (t/5) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hb : exp (2*(k:ℝ)*r - depth N * log 2 + k*t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hg : 3 ≤ exp (t/20) := by linarith [Real.add_one_le_exp (t/20)]
  have he : 1 ≤ exp (t/5) := Real.one_le_exp (by linarith)
  have hpow : Real.log (N:ℝ)^k = exp ((k:ℝ)*t) := by
    rw [Real.exp_nat_mul, show exp t = Real.log (N:ℝ) from Real.exp_log hL]
  rw [hpow, add_mul, ← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hL,
    show log (log (N:ℝ)) * (1/4:ℝ) = t/5 + t/20 by change t * _ = _; ring, Real.exp_add (t/5) (t/20)]
  linarith [mul_le_mul_of_nonneg_left hg (Real.exp_pos (t/5)).le]

end ProbeSieve
