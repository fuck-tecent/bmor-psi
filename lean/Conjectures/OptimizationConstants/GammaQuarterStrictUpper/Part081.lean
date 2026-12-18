import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part002
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part008
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part021
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part078
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part080

-- 来源单元：RS12.PsiData19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section





namespace RS12PsiInteger
open Chebyshev




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_491850_492350 : ∀ m : ℕ, 491850 < m → m ≤ 492350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_491850_492100 psi_range_492100_492350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_491600_492350 : ∀ m : ℕ, 491600 < m → m ≤ 492350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_491600_491850 psi_range_491850_492350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_490850_492350 : ∀ m : ℕ, 490850 < m → m ≤ 492350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_490850_491600 psi_range_491600_492350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_492600_493100 : ∀ m : ℕ, 492600 < m → m ≤ 493100 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_492600_492850 psi_range_492850_493100


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_492350_493100 : ∀ m : ℕ, 492350 < m → m ≤ 493100 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_492350_492600 psi_range_492600_493100


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_493350_493850 : ∀ m : ℕ, 493350 < m → m ≤ 493850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_493350_493600 psi_range_493600_493850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_493100_493850 : ∀ m : ℕ, 493100 < m → m ≤ 493850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_493100_493350 psi_range_493350_493850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_492350_493850 : ∀ m : ℕ, 492350 < m → m ≤ 493850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_492350_493100 psi_range_493100_493850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_490850_493850 : ∀ m : ℕ, 490850 < m → m ≤ 493850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_490850_492350 psi_range_492350_493850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_487850_493850 : ∀ m : ℕ, 487850 < m → m ≤ 493850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_487850_490850 psi_range_490850_493850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_494100_494600 : ∀ m : ℕ, 494100 < m → m ≤ 494600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_494100_494350 psi_range_494350_494600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_493850_494600 : ∀ m : ℕ, 493850 < m → m ≤ 494600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_493850_494100 psi_range_494100_494600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_494850_495350 : ∀ m : ℕ, 494850 < m → m ≤ 495350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_494850_495100 psi_range_495100_495350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_494600_495350 : ∀ m : ℕ, 494600 < m → m ≤ 495350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_494600_494850 psi_range_494850_495350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_493850_495350 : ∀ m : ℕ, 493850 < m → m ≤ 495350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_493850_494600 psi_range_494600_495350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_495600_496100 : ∀ m : ℕ, 495600 < m → m ≤ 496100 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_495600_495850 psi_range_495850_496100


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_495350_496100 : ∀ m : ℕ, 495350 < m → m ≤ 496100 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_495350_495600 psi_range_495600_496100


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_496350_496850 : ∀ m : ℕ, 496350 < m → m ≤ 496850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_496350_496600 psi_range_496600_496850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_496100_496850 : ∀ m : ℕ, 496100 < m → m ≤ 496850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_496100_496350 psi_range_496350_496850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_495350_496850 : ∀ m : ℕ, 495350 < m → m ≤ 496850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_495350_496100 psi_range_496100_496850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_493850_496850 : ∀ m : ℕ, 493850 < m → m ≤ 496850 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_493850_495350 psi_range_495350_496850


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_497100_497600 : ∀ m : ℕ, 497100 < m → m ≤ 497600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_497100_497350 psi_range_497350_497600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_496850_497600 : ∀ m : ℕ, 496850 < m → m ≤ 497600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_496850_497100 psi_range_497100_497600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_497850_498350 : ∀ m : ℕ, 497850 < m → m ≤ 498350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_497850_498100 psi_range_498100_498350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_497600_498350 : ∀ m : ℕ, 497600 < m → m ≤ 498350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_497600_497850 psi_range_497850_498350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_496850_498350 : ∀ m : ℕ, 496850 < m → m ≤ 498350 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_496850_497600 psi_range_497600_498350


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_498600_499100 : ∀ m : ℕ, 498600 < m → m ≤ 499100 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_498600_498850 psi_range_498850_499100


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_498350_499100 : ∀ m : ℕ, 498350 < m → m ≤ 499100 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_498350_498600 psi_range_498600_499100


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_499100_499600 : ∀ m : ℕ, 499100 < m → m ≤ 499600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_499100_499350 psi_range_499350_499600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_499600_500000 : ∀ m : ℕ, 499600 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_499600_499850 psi_range_499850_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_499100_500000 : ∀ m : ℕ, 499100 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_499100_499600 psi_range_499600_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_498350_500000 : ∀ m : ℕ, 498350 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_498350_499100 psi_range_499100_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_496850_500000 : ∀ m : ℕ, 496850 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_496850_498350 psi_range_498350_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_493850_500000 : ∀ m : ℕ, 493850 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_493850_496850 psi_range_496850_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_487850_500000 : ∀ m : ℕ, 487850 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_487850_493850 psi_range_493850_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_range_475600_500000 : ∀ m : ℕ, 475600 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_475600_487850 psi_range_487850_500000



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_certificate_19 :
    ψ (500000 : ℕ) ≤ (5793100 : ℝ) * 693148 / 8000000 ∧
      (∀ m : ℕ, 475600 < m → m ≤ 500000 → ψ (m : ℕ) ≤ 1.038829 * m) :=
  ⟨psi_prefix_500000, psi_range_475600_500000⟩

end RS12PsiInteger

end
end

-- 来源单元：RS12.PsiFinite
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

namespace RS12PsiInteger
open Chebyshev

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_600_50600 : ∀ m : ℕ, 600 < m → m ≤ 50600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_00.2 psi_certificate_01.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_75600_125600 : ∀ m : ℕ, 75600 < m → m ≤ 125600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_03.2 psi_certificate_04.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_50600_125600 : ∀ m : ℕ, 50600 < m → m ≤ 125600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_02.2 psi_range_75600_125600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_600_125600 : ∀ m : ℕ, 600 < m → m ≤ 125600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_600_50600 psi_range_50600_125600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_125600_175600 : ∀ m : ℕ, 125600 < m → m ≤ 175600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_05.2 psi_certificate_06.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_200600_250600 : ∀ m : ℕ, 200600 < m → m ≤ 250600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_08.2 psi_certificate_09.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_175600_250600 : ∀ m : ℕ, 175600 < m → m ≤ 250600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_07.2 psi_range_200600_250600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_125600_250600 : ∀ m : ℕ, 125600 < m → m ≤ 250600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_125600_175600 psi_range_175600_250600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_600_250600 : ∀ m : ℕ, 600 < m → m ≤ 250600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_600_125600 psi_range_125600_250600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_250600_300600 : ∀ m : ℕ, 250600 < m → m ≤ 300600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_10.2 psi_certificate_11.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_325600_375600 : ∀ m : ℕ, 325600 < m → m ≤ 375600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_13.2 psi_certificate_14.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_300600_375600 : ∀ m : ℕ, 300600 < m → m ≤ 375600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_12.2 psi_range_325600_375600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_250600_375600 : ∀ m : ℕ, 250600 < m → m ≤ 375600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_250600_300600 psi_range_300600_375600


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_375600_425600 : ∀ m : ℕ, 375600 < m → m ≤ 425600 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_15.2 psi_certificate_16.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_450600_500000 : ∀ m : ℕ, 450600 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_18.2 psi_certificate_19.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_425600_500000 : ∀ m : ℕ, 425600 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_certificate_17.2 psi_range_450600_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_375600_500000 : ∀ m : ℕ, 375600 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_375600_425600 psi_range_425600_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_250600_500000 : ∀ m : ℕ, 250600 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_250600_375600 psi_range_375600_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_range_600_500000 : ∀ m : ℕ, 600 < m → m ≤ 500000 →
    ψ (m : ℕ) ≤ 1.038829 * m := psiRange_join psi_range_600_250600 psi_range_250600_500000


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_finite_integer {m : ℕ} (hlo : 600 < m) (hhi : m ≤ 500000) :
    ψ (m : ℕ) ≤ 1.038829 * m :=
  psi_range_600_500000 m hlo hhi
end RS12PsiInteger

end
end

-- 来源单元：RS12.Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

namespace RS_prime


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c₀ : ℝ := 1.03883

end RS_prime

end
end

-- 来源单元：RS12.Small
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
open Chebyshev Real
namespace RS12Small


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem base_log : log ((2825908:ℝ)/1000000) < 1.03883 := by
  have step {q u : ℚ}
      (hc : (GammaMeasure.Scalar.logRat q).ok && decide ((GammaMeasure.Scalar.logRat q).hi < u)) :
      Real.log (q : ℝ) < (u : ℝ) := by
    obtain ⟨ok, hi⟩ := Bool.and_eq_true_iff.mp hc
    exact ((GammaMeasure.Scalar.logRat q).sound ok).2.trans_lt
      (by exact_mod_cast of_decide_eq_true hi)
  have h := step (q := 2825908 / 1000000) (u := 103883 / 100000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 20000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_lcm : ∀ n : Fin 601,
    Nat.lcmUpto n * 1000000^(n:ℕ) ≤ 2825908^(n:ℕ) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small {x : ℝ} (hx : 0 < x) (h600 : x ≤ 600) : ψ x < RS_prime.c₀ * x := by
  let n := ⌊x⌋₊
  have hn : n ≤ 600 := Nat.floor_le_of_le (by exact_mod_cast h600)
  have hfloor : (n:ℝ) ≤ x := Nat.floor_le hx.le
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  change log (Nat.lcmUpto n : ℝ) < 1.03883 * x
  rcases Nat.eq_zero_or_pos n with z|pos
  · have hzero : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]
    rw [z, hzero, Nat.cast_one, log_one]
    positivity
  have ord := small_lcm ⟨n,by omega⟩
  change Nat.lcmUpto n * 1000000^n ≤ 2825908^n at ord
  have b : (Nat.lcmUpto n : ℝ) ≤ ((2825908:ℝ)/1000000)^n := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast ord
  have lp : 0 < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have l := log_le_log lp b
  rw [log_pow] at l
  calc
    _ ≤ _ := l
    _ < n*1.03883 := mul_lt_mul_of_pos_left base_log (by exact_mod_cast pos)
    _ ≤ _ := by linarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sqrt_bridge {x : ℝ} (hx : 600 ≤ x)
    (h : |ψ x - x| ≤ 0.94 * sqrt x) : ψ x < RS_prime.c₀ * x := by
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hn := Real.sqrt_nonneg x
  have hl : 24 < sqrt x := by nlinarith
  have ha := le_abs_self (ψ x - x)
  dsimp [RS_prime.c₀]
  nlinarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem error_bridge {x ε : ℝ} (hx : 0 < x) (hε : ε < 0.03883)
    (h : |ψ x - x| ≤ ε * x) : ψ x < RS_prime.c₀ * x := by
  have := le_abs_self (ψ x - x)
  have := mul_lt_mul_of_pos_right hε hx
  dsimp [RS_prime.c₀]
  linarith
end RS12Small

end
end

-- 来源单元：RS12.FiniteBridge
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Real Chebyshev
namespace RS12Factorial


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_finite_of_integer_bounds {B : ℕ}
    (hcert : ∀ m : ℕ, 600 < m → m ≤ B → ψ (m : ℕ) ≤ 1.038829 * m)
    {x : ℝ} (hx : 0 < x) (hB : x ≤ B) : ψ x < RS_prime.c₀ * x := by
  by_cases hs : x ≤ 600
  · exact RS12Small.small hx hs
  have hl : 600 < x := lt_of_not_ge hs
  have hnpos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.le
  rw [Chebyshev.psi_eq_psi_coe_floor]
  by_cases hn : ⌊x⌋₊ ≤ 600
  · have h := RS12Small.small (x := (⌊x⌋₊ : ℝ))
      (by exact_mod_cast hnpos) (by exact_mod_cast hn)
    exact h.trans_le (mul_le_mul_of_nonneg_left hfloor (by norm_num [RS_prime.c₀]))
  · have hnb : ⌊x⌋₊ ≤ B := by
      have hh := Nat.floor_mono hB
      simpa only [Nat.floor_natCast] using hh
    have h := hcert ⌊x⌋₊ (by omega) hnb
    calc
      ψ (⌊x⌋₊ : ℝ) ≤ 1.038829 * ⌊x⌋₊ := h
      _ ≤ 1.038829 * x := mul_le_mul_of_nonneg_left hfloor (by norm_num)
      _ < RS_prime.c₀ * x := by dsimp [RS_prime.c₀]; nlinarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floor_div_sixty_lt {x : ℝ} (hx : 2 ≤ x) : ⌊x / 60⌋₊ < ⌊x⌋₊ := by
  have hf := Nat.lt_floor_add_one x
  have hp : 0 ≤ x / 60 := by positivity
  apply (Nat.floor_lt hp).mpr
  linarith

end RS12Factorial

end
end

-- 来源单元：RS12.Proof
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Real Chebyshev
namespace RS12Factorial


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem psi_finite {x : ℝ} (hx : 0 < x) (hcut : x ≤ 500000) :
    ψ x < RS_prime.c₀ * x := by
  exact psi_finite_of_integer_bounds (B := 500000)
    (fun _ hlo hhi => RS12PsiInteger.psi_finite_integer hlo hhi) hx hcut


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem psi_upper_all {x : ℝ} (hx : 0 < x) : ψ x < RS_prime.c₀ * x := by
  have h : ∀ n : ℕ, ∀ y : ℝ, ⌊y⌋₊ = n → 0 < y → ψ y < RS_prime.c₀ * y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hyn hy
      by_cases hfin : y ≤ 500000
      · exact psi_finite hy hfin
      have hlarge : 500000 ≤ y := (lt_of_not_ge hfin).le
      have hless : ⌊y / 60⌋₊ < n := by
        rw [← hyn]
        exact floor_div_sixty_lt (by linarith)
      have hrec := psi_factorial_recurrence hlarge
      have hi := ih _ hless (y / 60) rfl (by positivity)
      dsimp [RS_prime.c₀] at hi ⊢
      nlinarith
  exact h ⌊x⌋₊ x rfl hx

end RS12Factorial


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem RS_prime.theorem_12 {x : ℝ} (hx : 0 < x) : ψ x < RS_prime.c₀ * x :=
  RS12Factorial.psi_upper_all hx

end
end

-- 来源单元：GammaUniformPrime
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.UniformLaw
open Real

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rosserSchoenfeldPrimeEstimate : PrimeEstimate :=
  chart_lcm_of_psi (fun _ hx ↦ RS_prime.theorem_12 hx)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_effective_table_free
    (p : ℤ) (q : ℕ) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(909688988913294915201 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/4)| :=
  quarter_effective rosserSchoenfeldPrimeEstimate (diazAt_all quarterXi)
    (uniform_budgets false)
    p q pos high

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_effective_table_free
    (p : ℤ) (q : ℕ) (pos : 0 < q)
    (high : 1000000 ≤ rationalLogHeight p q) :
    exp (-(486668488680482058001 : ℝ) * rationalLogHeight p q) <
      |(p:ℝ)/q - Real.Gamma (1/3)| :=
  third_effective rosserSchoenfeldPrimeEstimate (diazAt_all thirdXi)
    (uniform_budgets true) p q pos high

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_exponent_table_free (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((909688988913294915201 : ℝ)+ε)) < |Real.Gamma (1/4)-(a:ℝ)/q| :=
  quarter_exponent rosserSchoenfeldPrimeEstimate (diazAt_all quarterXi)
    (uniform_budgets false) ε he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_exponent_table_free (ε : ℝ) (he : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q:ℝ)^(-((486668488680482058001 : ℝ)+ε)) < |Real.Gamma (1/3)-(a:ℝ)/q| :=
  third_exponent rosserSchoenfeldPrimeEstimate (diazAt_all thirdXi)
    (uniform_budgets true) ε he

end GammaMeasure.UniformLaw

end
end

-- 来源单元：GammaIrrationalityExponent
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Filter Set
open scoped ENNReal Topology




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : ∃ᶠ q : ℕ in atTop, ∃ a : ℤ, a.natAbs.Coprime q ∧
    |x - (a : ℝ) / q| < (q : ℝ) ^ (-t)), ENNReal.ofReal t


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem irrationalityExponent_le_of_eventual {x : ℝ} {J : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ q ≥ Q, ∀ a : ℤ, a.natAbs.Coprime q →
      (q : ℝ) ^ (-((J : ℝ) + ε)) < |x - (a : ℝ) / q|) :
    irrationalityExponent x ≤ J := by
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  have bound : t ≤ (J : ℝ) := by
    by_contra! hlt
    obtain ⟨Q, hQ⟩ := h (t - J) (sub_pos.mpr hlt)
    obtain ⟨q, hq, a, hred, happ⟩ := frequently_atTop.mp ht Q
    have hl := hQ q hq a hred
    rw [show (J : ℝ) + (t - J) = t by ring] at hl
    exact (lt_asymm hl happ)
  simpa using ENNReal.ofReal_le_ofReal bound


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eventually_separated (x : ℝ) (q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ a : ℤ, x ≠ a / (q : ℝ) → ε ≤ dist x (a / (q : ℝ)) := by
  let f : ℤ → ℝ := fun a ↦ (q : ℝ)⁻¹ * a
  have hf : IsClosedMap f :=
    (isClosedMap_smul₀ (q : ℝ)⁻¹).comp Int.isClosedEmbedding_coe_real.isClosedMap
  have hc := hf {a | f a ≠ x} (isClosed_discrete _)
  have hx : x ∉ f '' {a | f a ≠ x} := fun ⟨_, h, e⟩ ↦ h e
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hx)
  refine (ge_mem_nhds hδ).mono fun ε he a hax ↦ le_of_not_gt fun h ↦ ?_
  have eqn : f a = a / (q : ℝ) := by simp [f, div_eq_inv_mul]
  have hm : f a ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, eqn, dist_comm]
    exact h.trans_le he
  exact hball hm ⟨a, fun h ↦ hax (eqn ▸ h.symm), rfl⟩



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem frequently_reduced {s t x : ℝ} (hx : LiouvilleWith s x)
    (ht : 0 < t) (hts : t < s) :
    ∃ᶠ q : ℕ in atTop, ∃ a : ℤ, a.natAbs.Coprime q ∧ |x - (a : ℝ) / q| < (q : ℝ) ^ (-t) := by
  refine frequently_atTop.mpr fun Q ↦ ?_
  have hgap := (Set.finite_le_nat Q).eventually_all.mpr
    (fun q _ ↦ eventually_separated x q)
  have lim := (tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨hn, hg⟩, m, hne, hlt⟩ :=
    (((eventually_gt_atTop (0 : ℕ)).and (lim.eventually hgap)).and_frequently
      (hx.frequently_lt_rpow_neg hts)).exists
  let r : ℚ := (m : ℚ) / n
  have hr : (r : ℝ) = (m : ℝ) / n := by simp [r]
  have he : (r.num : ℝ) / r.den = (m : ℝ) / n := (Rat.cast_def r).symm.trans hr
  have hd : r.den ≤ n := by
    have hi : (0 : ℤ) < n := by exact_mod_cast hn
    have hdiv : (Rat.divInt m (n : ℤ)).den ≤ n := by
      exact_mod_cast Int.le_of_dvd hi (Rat.den_dvd m (n : ℤ))
    simpa [r, Rat.divInt_eq_div] using hdiv
  have hQ : Q ≤ r.den := by
    by_contra! h
    have gap := hg r.den h.le r.num (he ▸ hne)
    rw [Real.dist_eq, he] at gap
    exact hlt.not_ge gap
  refine ⟨r.den, hQ, r.num, r.reduced, he ▸ hlt.trans_le ?_⟩
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr r.pos)
    (by exact_mod_cast hd) (neg_nonpos.mpr ht.le)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem irrationalityExponent_eq_iSup_liouvilleWith (x : ℝ) :
    irrationalityExponent x = ⨆ (t : ℝ) (_ : LiouvilleWith t x), ENNReal.ofReal t := by
  apply le_antisymm
  · refine iSup_le fun t ↦ iSup_le fun h ↦ le_iSup₂_of_le t ?_ le_rfl
    have hne : ∀ᶠ q : ℕ in atTop, ∀ a : ℤ, a.natAbs.Coprime q → x ≠ a / (q : ℝ) := by
      by_cases hx : ∃ r : ℚ, (r : ℝ) = x
      · obtain ⟨r, rfl⟩ := hx
        refine (eventually_gt_atTop r.den).mono fun q hq a hred hcast ↦ ?_
        have e : r = (a : ℚ) / q := by exact_mod_cast hcast
        have hp : (0 : ℤ) < q := by exact_mod_cast r.pos.trans hq
        have hh := Rat.den_div_eq_of_coprime (a := a) (b := (q : ℤ)) hp (by simpa using hred)
        have hd : r.den = q := by exact_mod_cast e ▸ hh
        omega
      · exact .of_forall fun q a _ h ↦ hx ⟨(a : ℚ) / q, by simpa using h.symm⟩
    refine ⟨1, (((eventually_gt_atTop (0 : ℕ)).and hne).and_frequently h).mono ?_⟩
    rintro q ⟨⟨hq, hn⟩, a, hred, hlt⟩
    exact ⟨a, hn a hred, by rwa [one_div, ← Real.rpow_neg (Nat.cast_nonneg q)]⟩
  · refine iSup_le fun s ↦ iSup_le fun hs ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨t, ht, hl, hu⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hp : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt hl)
    have hts := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hu
    exact hl.not_ge (le_iSup₂_of_le t (frequently_reduced hs hp hts) le_rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem not_liouvilleWith_of_irrationalityExponent_le {x t : ℝ} {J : ℕ}
    (h : irrationalityExponent x ≤ J) (ht : (J : ℝ) < t) : ¬ LiouvilleWith t x := by
  intro hx
  rw [irrationalityExponent_eq_iSup_liouvilleWith] at h
  have hc := (le_iSup₂_of_le t hx le_rfl).trans h
  have hu : ENNReal.ofReal (J : ℝ) < ENNReal.ofReal t :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg J)).mpr ht
  exact hu.not_ge (by simpa using hc)

namespace UniformLaw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_irrationalityExponent_le :
    irrationalityExponent (Real.Gamma (1 / 4)) ≤ 909688988913294915201 := by
  exact irrationalityExponent_le_of_eventual (J := 909688988913294915201)
    (quarter_exponent_table_free)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_irrationalityExponent_le :
    irrationalityExponent (Real.Gamma (1 / 3)) ≤ 486668488680482058001 := by
  exact irrationalityExponent_le_of_eventual (J := 486668488680482058001)
    (third_exponent_table_free)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quarter_not_liouvilleWith
    {t : ℝ} (ht : 909688988913294915201 < t) : ¬ LiouvilleWith t (Real.Gamma (1 / 4)) :=
  not_liouvilleWith_of_irrationalityExponent_le (J := 909688988913294915201)
    (quarter_irrationalityExponent_le) ht

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem third_not_liouvilleWith
    {t : ℝ} (ht : 486668488680482058001 < t) : ¬ LiouvilleWith t (Real.Gamma (1 / 3)) :=
  not_liouvilleWith_of_irrationalityExponent_le (J := 486668488680482058001)
    (third_irrationalityExponent_le) ht

end UniformLaw
end GammaMeasure

end
end

