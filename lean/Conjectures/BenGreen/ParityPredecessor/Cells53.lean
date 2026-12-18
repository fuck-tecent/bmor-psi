import Conjectures.BenGreen.ParityPredecessor.Weight53
import Conjectures.BenGreen.ParityPredecessor.Scale53
import Conjectures.BenGreen.ParityPredecessor.Budget53

open Filter Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace BG53

theorem cell_pos {H M : ℕ} (hH : 1 ≤ H) (hM : (H:ℝ)^((1:ℝ)/50) ≤ M) :
    1 ≤ M := by
  have hl := Real.one_le_rpow (by exact_mod_cast hH : (1:ℝ) ≤ H) (by norm_num : (0:ℝ) ≤ 1/50)
  exact_mod_cast hl.trans hM

theorem sq_cell {H M p : ℕ} (hp : p^100 ≤ H)
    (hM : (H:ℝ)^((1:ℝ)/50) ≤ M) : p^2 ≤ M := by
  have h : (p^2)^50 ≤ M^50 := by
    rw [← pow_mul]
    refine le_trans hp ?_
    have hr := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg H) _) hM 50
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H),
      show ((1:ℝ)/50)*((50:ℕ):ℝ) = 1 by norm_num, Real.rpow_one] at hr
    exact_mod_cast hr
  exact le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) (Nat.zero_le _) h

theorem prod_cells (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ a : Fin k → ℕ,
      (∀ i, (a i : ℝ) ≤ Real.exp ((Real.log (H:ℝ))^((1:ℝ)/2-(1/2)/8))) →
      ∏ i, a i < 2^(⌊2*Real.log (H:ℝ)⌋₊+1) := by
  filter_upwards [prod_small k] with H h
  intro a ha
  have hprod : (∏ i : Fin k, (a i : ℝ)) ≤
      ∏ _ : Fin k, Real.exp ((Real.log (H:ℝ))^((1:ℝ)/2-(1/2)/8)) := by
    gcongr with i _
    exact ha i
  rw [prod_const, card_fin, ← Real.exp_nat_mul] at hprod
  exact_mod_cast hprod.trans_lt h

theorem pool_lower :
    ∀ᶠ H : ℕ in atTop, 4 ≤ Real.exp ((Real.log (H:ℝ))^((1:ℝ)/2/8)) := by
  have tt : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/2/8)).comp tt)).eventually (eventually_ge_atTop 4)

end BG53
