import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

noncomputable section
open Real Filter
namespace ProbeSieve

/-- The ceiling in the depth costs at most four extra powers of the cutoff. -/
theorem scale : ∀ᶠ N : ℕ in atTop, 1 ≤ cut N ∧ 10 ≤ (Real.log (N : ℝ)) ^ 2 ∧
    ∀ B : ℕ, N ≤ B ^ 2 →
      (cut N ^ (2 * depth N) + 12 * cut N) * Real.log (N : ℝ) ^ 6 ≤ B := by
  have hL : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hδ := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound
    (by norm_num : (0 : ℝ) < 1 / 10000)
  filter_upwards [eventually_ge_atTop 1, hL.eventually (eventually_ge_atTop 10),
    (tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1), hL.eventually hδ]
    with N hN h₁ h₂ h₃
  let L := log (N : ℝ)
  change 10 ≤ L at h₁
  change 1 ≤ log L at h₂
  change ‖log L‖ ≤ 1 / 10000 * ‖L ^ (1 / 100 : ℝ)‖ at h₃
  have hL₀ : 0 < L := by linarith
  have hlog : 0 < log L := by linarith
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at h₃
  let P := L ^ (99 / 100 : ℝ)
  have hp : 1 ≤ P := Real.one_le_rpow (by linarith) (by norm_num)
  have hlp : log L ≤ log L * P := le_mul_of_one_le_right hlog.le hp
  have hc : log L * P ≤ 1 / 10000 * L := by
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ P)).trans_eq ?_
    unfold P
    rw [mul_assoc, ← Real.rpow_add hL₀]
    norm_num
  have hd : ((2 * depth N : ℕ) : ℝ) ≤ 4004 * log L := by
    change ((2 * (2 * ⌈1000 * log L⌉₊) : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [h₂, Nat.ceil_lt_add_one (by positivity : 0 ≤ 1000 * log L)]
  change 1 ≤ exp P ∧ 10 ≤ L ^ 2 ∧ ∀ B : ℕ, N ≤ B ^ 2 →
    (exp P ^ (2 * depth N) + 12 * exp P) * L ^ 6 ≤ B
  refine ⟨Real.one_le_exp (by positivity), by nlinarith, ?_⟩
  intro B hB
  have hB₀ : 0 < B := Nat.pos_of_ne_zero (by intro h; subst B; simp at hB; omega)
  have hbound := Real.log_le_log (show 0 < (N : ℝ) by positivity)
    (show (N : ℝ) ≤ (B : ℝ) ^ 2 by exact_mod_cast hB)
  rw [Real.log_pow] at hbound
  change L ≤ _ at hbound
  push_cast at hbound
  let y := 4004 * log L * P
  have hcut : exp P ≤ exp y := Real.exp_le_exp.mpr
    (le_mul_of_one_le_left (by positivity) (by linarith only [h₂]))
  have hpow : exp P ^ (2 * depth N) ≤ exp y := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity))
  refine (mul_le_mul_of_nonneg_right (show exp P ^ (2 * depth N) + 12 * exp P ≤
    13 * exp y by linarith only [hcut, hpow]) (by positivity : 0 ≤ L ^ 6)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow]
  unfold y
  push_cast
  linarith only [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 13), h₂, hlp, hc, hbound]

end ProbeSieve
