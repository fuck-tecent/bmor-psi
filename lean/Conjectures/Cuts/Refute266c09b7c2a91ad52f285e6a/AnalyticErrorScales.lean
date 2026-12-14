import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.GrowthScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
namespace SignedArcs

theorem eventual_exp_dominates_mixed_cutoff (C a b k ε : ℝ)
    (hC : 0<C) (ha : 0<a) (hε : 0<ε) :
    ∀ᶠ L : ℝ in atTop,
      C*L^k*Real.exp (b*L^(1/5:ℝ)-a*Real.sqrt L)<ε := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/10)).eventually_ge_atTop
    (2*|b|/a)
  have hdecay := eventual_power_le_stretched_exp k (1/2) (a/2) (C/ε)
    (by norm_num) (by positivity) (by positivity)
  filter_upwards [ht,hdecay,eventually_gt_atTop (0:ℝ)] with L hL hpow hL0
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).1 hL)
    (Real.rpow_nonneg hL0.le (1/5:ℝ))
  have he : L^(3/10:ℝ)*L^(1/5:ℝ)=Real.sqrt L := by
    rw [← Real.rpow_add hL0,Real.sqrt_eq_rpow]
    norm_num
  have hc : b*L^(1/5:ℝ) ≤ a*Real.sqrt L/2 := by
    have hb := mul_le_mul_of_nonneg_right (le_abs_self b) (Real.rpow_nonneg hL0.le (1/5:ℝ))
    rw [mul_comm (L^(3/10:ℝ)) a,mul_assoc a,he] at h₁
    nlinarith only [h₁,hb]
  have hE : Real.exp (b*L^(1/5:ℝ)-a*Real.sqrt L) ≤ Real.exp (-(a/2)*Real.sqrt L) :=
    Real.exp_le_exp.mpr (by linarith only [hc])
  have hp : C*L^k < ε*Real.exp ((a/2)*Real.sqrt L) := by
    rw [Real.sqrt_eq_rpow]
    have hh : C*L^k/ε < Real.exp ((a/2)*L^(1/2:ℝ)) := by
      simpa only [← mul_div_right_comm] using hpow
    simpa only [mul_comm ε] using (div_lt_iff₀ hε).1 hh
  calc
    _ ≤ C*L^k*Real.exp (-(a/2)*Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ < (ε*Real.exp ((a/2)*Real.sqrt L))*Real.exp (-(a/2)*Real.sqrt L) :=
      mul_lt_mul_of_pos_right hp (Real.exp_pos _)
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      rw [show (a/2)*Real.sqrt L+(-(a/2))*Real.sqrt L=0 by ring,Real.exp_zero,mul_one]

theorem eventual_nat_floor_log_power_lower (B : ℕ) (hB : 0<B) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^B/2 ≤ (⌊(Real.log X)^B⌋₊ : ℝ) ∧
      (⌊(Real.log X)^B⌋₊ : ℝ) ≤ (Real.log X)^B := by
  have ht := (tendsto_pow_atTop (n:=B) hB.ne').comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop 2] with X hX
  change 2≤(Real.log X)^B at hX
  have hp : 0≤(Real.log X)^B := by linarith
  have h := Nat.lt_floor_add_one ((Real.log X)^B)
  exact ⟨by linarith only [hX,h],Nat.floor_le hp⟩

end SignedArcs
