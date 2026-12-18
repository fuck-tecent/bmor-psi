import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part002
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part008B
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part009
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part010
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part011
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part012
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part013
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part014
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part015
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part016
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part017
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part018
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part019

-- 来源单元：RS12.FactorialData11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section




namespace RS12Factorial




set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_330330_330580_check : checkFixedBlock 330330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_330330_330580 : ∀ n : ℕ, 330330 ≤ n → n < 330580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_330330_330580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_330580_330830_check : checkFixedBlock 330580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_330580_330830 : ∀ n : ℕ, 330580 ≤ n → n < 330830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_330580_330830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_330830_331080_check : checkFixedBlock 330830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_330830_331080 : ∀ n : ℕ, 330830 ≤ n → n < 331080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_330830_331080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331080_331330_check : checkFixedBlock 331080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331080_331330 : ∀ n : ℕ, 331080 ≤ n → n < 331330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_331080_331330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331330_331580_check : checkFixedBlock 331330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331330_331580 : ∀ n : ℕ, 331330 ≤ n → n < 331580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_331330_331580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331580_331830_check : checkFixedBlock 331580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331580_331830 : ∀ n : ℕ, 331580 ≤ n → n < 331830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_331580_331830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331830_332080_check : checkFixedBlock 331830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_331830_332080 : ∀ n : ℕ, 331830 ≤ n → n < 332080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_331830_332080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332080_332330_check : checkFixedBlock 332080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332080_332330 : ∀ n : ℕ, 332080 ≤ n → n < 332330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_332080_332330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332330_332580_check : checkFixedBlock 332330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332330_332580 : ∀ n : ℕ, 332330 ≤ n → n < 332580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_332330_332580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332580_332830_check : checkFixedBlock 332580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332580_332830 : ∀ n : ℕ, 332580 ≤ n → n < 332830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_332580_332830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332830_333080_check : checkFixedBlock 332830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_332830_333080 : ∀ n : ℕ, 332830 ≤ n → n < 333080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_332830_333080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333080_333330_check : checkFixedBlock 333080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333080_333330 : ∀ n : ℕ, 333080 ≤ n → n < 333330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_333080_333330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333330_333580_check : checkFixedBlock 333330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333330_333580 : ∀ n : ℕ, 333330 ≤ n → n < 333580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_333330_333580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333580_333830_check : checkFixedBlock 333580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333580_333830 : ∀ n : ℕ, 333580 ≤ n → n < 333830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_333580_333830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333830_334080_check : checkFixedBlock 333830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_333830_334080 : ∀ n : ℕ, 333830 ≤ n → n < 334080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_333830_334080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334080_334330_check : checkFixedBlock 334080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334080_334330 : ∀ n : ℕ, 334080 ≤ n → n < 334330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_334080_334330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334330_334580_check : checkFixedBlock 334330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334330_334580 : ∀ n : ℕ, 334330 ≤ n → n < 334580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_334330_334580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334580_334830_check : checkFixedBlock 334580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334580_334830 : ∀ n : ℕ, 334580 ≤ n → n < 334830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_334580_334830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334830_335080_check : checkFixedBlock 334830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_334830_335080 : ∀ n : ℕ, 334830 ≤ n → n < 335080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_334830_335080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335080_335330_check : checkFixedBlock 335080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335080_335330 : ∀ n : ℕ, 335080 ≤ n → n < 335330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_335080_335330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335330_335580_check : checkFixedBlock 335330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335330_335580 : ∀ n : ℕ, 335330 ≤ n → n < 335580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_335330_335580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335580_335830_check : checkFixedBlock 335580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335580_335830 : ∀ n : ℕ, 335580 ≤ n → n < 335830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_335580_335830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335830_336080_check : checkFixedBlock 335830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_335830_336080 : ∀ n : ℕ, 335830 ≤ n → n < 336080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_335830_336080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336080_336330_check : checkFixedBlock 336080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336080_336330 : ∀ n : ℕ, 336080 ≤ n → n < 336330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_336080_336330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336330_336580_check : checkFixedBlock 336330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336330_336580 : ∀ n : ℕ, 336330 ≤ n → n < 336580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_336330_336580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336580_336830_check : checkFixedBlock 336580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336580_336830 : ∀ n : ℕ, 336580 ≤ n → n < 336830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_336580_336830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336830_337080_check : checkFixedBlock 336830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_336830_337080 : ∀ n : ℕ, 336830 ≤ n → n < 337080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_336830_337080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337080_337330_check : checkFixedBlock 337080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337080_337330 : ∀ n : ℕ, 337080 ≤ n → n < 337330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_337080_337330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337330_337580_check : checkFixedBlock 337330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337330_337580 : ∀ n : ℕ, 337330 ≤ n → n < 337580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_337330_337580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337580_337830_check : checkFixedBlock 337580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337580_337830 : ∀ n : ℕ, 337580 ≤ n → n < 337830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_337580_337830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337830_338080_check : checkFixedBlock 337830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_337830_338080 : ∀ n : ℕ, 337830 ≤ n → n < 338080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_337830_338080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338080_338330_check : checkFixedBlock 338080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338080_338330 : ∀ n : ℕ, 338080 ≤ n → n < 338330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_338080_338330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338330_338580_check : checkFixedBlock 338330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338330_338580 : ∀ n : ℕ, 338330 ≤ n → n < 338580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_338330_338580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338580_338830_check : checkFixedBlock 338580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338580_338830 : ∀ n : ℕ, 338580 ≤ n → n < 338830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_338580_338830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338830_339080_check : checkFixedBlock 338830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_338830_339080 : ∀ n : ℕ, 338830 ≤ n → n < 339080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_338830_339080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339080_339330_check : checkFixedBlock 339080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339080_339330 : ∀ n : ℕ, 339080 ≤ n → n < 339330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_339080_339330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339330_339580_check : checkFixedBlock 339330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339330_339580 : ∀ n : ℕ, 339330 ≤ n → n < 339580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_339330_339580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339580_339830_check : checkFixedBlock 339580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339580_339830 : ∀ n : ℕ, 339580 ≤ n → n < 339830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_339580_339830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339830_340080_check : checkFixedBlock 339830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_339830_340080 : ∀ n : ℕ, 339830 ≤ n → n < 340080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_339830_340080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340080_340330_check : checkFixedBlock 340080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340080_340330 : ∀ n : ℕ, 340080 ≤ n → n < 340330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_340080_340330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340330_340580_check : checkFixedBlock 340330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340330_340580 : ∀ n : ℕ, 340330 ≤ n → n < 340580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_340330_340580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340580_340830_check : checkFixedBlock 340580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340580_340830 : ∀ n : ℕ, 340580 ≤ n → n < 340830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_340580_340830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340830_341080_check : checkFixedBlock 340830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_340830_341080 : ∀ n : ℕ, 340830 ≤ n → n < 341080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_340830_341080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341080_341330_check : checkFixedBlock 341080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341080_341330 : ∀ n : ℕ, 341080 ≤ n → n < 341330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_341080_341330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341330_341580_check : checkFixedBlock 341330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341330_341580 : ∀ n : ℕ, 341330 ≤ n → n < 341580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_341330_341580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341580_341830_check : checkFixedBlock 341580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341580_341830 : ∀ n : ℕ, 341580 ≤ n → n < 341830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_341580_341830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341830_342080_check : checkFixedBlock 341830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_341830_342080 : ∀ n : ℕ, 341830 ≤ n → n < 342080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_341830_342080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342080_342330_check : checkFixedBlock 342080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342080_342330 : ∀ n : ℕ, 342080 ≤ n → n < 342330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_342080_342330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342330_342580_check : checkFixedBlock 342330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342330_342580 : ∀ n : ℕ, 342330 ≤ n → n < 342580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_342330_342580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342580_342830_check : checkFixedBlock 342580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342580_342830 : ∀ n : ℕ, 342580 ≤ n → n < 342830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_342580_342830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342830_343080_check : checkFixedBlock 342830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_342830_343080 : ∀ n : ℕ, 342830 ≤ n → n < 343080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_342830_343080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343080_343330_check : checkFixedBlock 343080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343080_343330 : ∀ n : ℕ, 343080 ≤ n → n < 343330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_343080_343330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343330_343580_check : checkFixedBlock 343330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343330_343580 : ∀ n : ℕ, 343330 ≤ n → n < 343580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_343330_343580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343580_343830_check : checkFixedBlock 343580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343580_343830 : ∀ n : ℕ, 343580 ≤ n → n < 343830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_343580_343830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343830_344080_check : checkFixedBlock 343830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_343830_344080 : ∀ n : ℕ, 343830 ≤ n → n < 344080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_343830_344080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344080_344330_check : checkFixedBlock 344080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344080_344330 : ∀ n : ℕ, 344080 ≤ n → n < 344330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_344080_344330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344330_344580_check : checkFixedBlock 344330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344330_344580 : ∀ n : ℕ, 344330 ≤ n → n < 344580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_344330_344580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344580_344830_check : checkFixedBlock 344580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344580_344830 : ∀ n : ℕ, 344580 ≤ n → n < 344830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_344580_344830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344830_345080_check : checkFixedBlock 344830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_344830_345080 : ∀ n : ℕ, 344830 ≤ n → n < 345080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_344830_345080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345080_345330_check : checkFixedBlock 345080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345080_345330 : ∀ n : ℕ, 345080 ≤ n → n < 345330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_345080_345330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345330_345580_check : checkFixedBlock 345330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345330_345580 : ∀ n : ℕ, 345330 ≤ n → n < 345580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_345330_345580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345580_345830_check : checkFixedBlock 345580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345580_345830 : ∀ n : ℕ, 345580 ≤ n → n < 345830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_345580_345830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345830_346080_check : checkFixedBlock 345830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_345830_346080 : ∀ n : ℕ, 345830 ≤ n → n < 346080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_345830_346080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346080_346330_check : checkFixedBlock 346080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346080_346330 : ∀ n : ℕ, 346080 ≤ n → n < 346330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_346080_346330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346330_346580_check : checkFixedBlock 346330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346330_346580 : ∀ n : ℕ, 346330 ≤ n → n < 346580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_346330_346580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346580_346830_check : checkFixedBlock 346580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346580_346830 : ∀ n : ℕ, 346580 ≤ n → n < 346830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_346580_346830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346830_347080_check : checkFixedBlock 346830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_346830_347080 : ∀ n : ℕ, 346830 ≤ n → n < 347080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_346830_347080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347080_347330_check : checkFixedBlock 347080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347080_347330 : ∀ n : ℕ, 347080 ≤ n → n < 347330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_347080_347330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347330_347580_check : checkFixedBlock 347330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347330_347580 : ∀ n : ℕ, 347330 ≤ n → n < 347580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_347330_347580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347580_347830_check : checkFixedBlock 347580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347580_347830 : ∀ n : ℕ, 347580 ≤ n → n < 347830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_347580_347830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347830_348080_check : checkFixedBlock 347830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_347830_348080 : ∀ n : ℕ, 347830 ≤ n → n < 348080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_347830_348080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348080_348330_check : checkFixedBlock 348080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348080_348330 : ∀ n : ℕ, 348080 ≤ n → n < 348330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_348080_348330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348330_348580_check : checkFixedBlock 348330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348330_348580 : ∀ n : ℕ, 348330 ≤ n → n < 348580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_348330_348580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348580_348830_check : checkFixedBlock 348580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348580_348830 : ∀ n : ℕ, 348580 ≤ n → n < 348830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_348580_348830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348830_349080_check : checkFixedBlock 348830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_348830_349080 : ∀ n : ℕ, 348830 ≤ n → n < 349080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_348830_349080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349080_349330_check : checkFixedBlock 349080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349080_349330 : ∀ n : ℕ, 349080 ≤ n → n < 349330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_349080_349330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349330_349580_check : checkFixedBlock 349330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349330_349580 : ∀ n : ℕ, 349330 ≤ n → n < 349580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_349330_349580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349580_349830_check : checkFixedBlock 349580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349580_349830 : ∀ n : ℕ, 349580 ≤ n → n < 349830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_349580_349830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349830_350080_check : checkFixedBlock 349830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_349830_350080 : ∀ n : ℕ, 349830 ≤ n → n < 350080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_349830_350080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350080_350330_check : checkFixedBlock 350080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350080_350330 : ∀ n : ℕ, 350080 ≤ n → n < 350330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_350080_350330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350330_350580_check : checkFixedBlock 350330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350330_350580 : ∀ n : ℕ, 350330 ≤ n → n < 350580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_350330_350580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350580_350830_check : checkFixedBlock 350580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350580_350830 : ∀ n : ℕ, 350580 ≤ n → n < 350830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_350580_350830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350830_351080_check : checkFixedBlock 350830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_350830_351080 : ∀ n : ℕ, 350830 ≤ n → n < 351080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_350830_351080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351080_351330_check : checkFixedBlock 351080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351080_351330 : ∀ n : ℕ, 351080 ≤ n → n < 351330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_351080_351330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351330_351580_check : checkFixedBlock 351330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351330_351580 : ∀ n : ℕ, 351330 ≤ n → n < 351580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_351330_351580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351580_351830_check : checkFixedBlock 351580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351580_351830 : ∀ n : ℕ, 351580 ≤ n → n < 351830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_351580_351830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351830_352080_check : checkFixedBlock 351830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_351830_352080 : ∀ n : ℕ, 351830 ≤ n → n < 352080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_351830_352080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352080_352330_check : checkFixedBlock 352080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352080_352330 : ∀ n : ℕ, 352080 ≤ n → n < 352330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_352080_352330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352330_352580_check : checkFixedBlock 352330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352330_352580 : ∀ n : ℕ, 352330 ≤ n → n < 352580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_352330_352580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352580_352830_check : checkFixedBlock 352580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352580_352830 : ∀ n : ℕ, 352580 ≤ n → n < 352830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_352580_352830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352830_353080_check : checkFixedBlock 352830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_352830_353080 : ∀ n : ℕ, 352830 ≤ n → n < 353080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_352830_353080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353080_353330_check : checkFixedBlock 353080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353080_353330 : ∀ n : ℕ, 353080 ≤ n → n < 353330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_353080_353330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353330_353580_check : checkFixedBlock 353330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353330_353580 : ∀ n : ℕ, 353330 ≤ n → n < 353580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_353330_353580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353580_353830_check : checkFixedBlock 353580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353580_353830 : ∀ n : ℕ, 353580 ≤ n → n < 353830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_353580_353830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353830_354080_check : checkFixedBlock 353830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_353830_354080 : ∀ n : ℕ, 353830 ≤ n → n < 354080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_353830_354080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354080_354330_check : checkFixedBlock 354080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354080_354330 : ∀ n : ℕ, 354080 ≤ n → n < 354330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_354080_354330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354330_354580_check : checkFixedBlock 354330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354330_354580 : ∀ n : ℕ, 354330 ≤ n → n < 354580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_354330_354580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354580_354830_check : checkFixedBlock 354580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354580_354830 : ∀ n : ℕ, 354580 ≤ n → n < 354830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_354580_354830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354830_355080_check : checkFixedBlock 354830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_354830_355080 : ∀ n : ℕ, 354830 ≤ n → n < 355080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_354830_355080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355080_355330_check : checkFixedBlock 355080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355080_355330 : ∀ n : ℕ, 355080 ≤ n → n < 355330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_355080_355330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355330_355580_check : checkFixedBlock 355330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355330_355580 : ∀ n : ℕ, 355330 ≤ n → n < 355580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_355330_355580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355580_355830_check : checkFixedBlock 355580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355580_355830 : ∀ n : ℕ, 355580 ≤ n → n < 355830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_355580_355830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355830_356080_check : checkFixedBlock 355830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_355830_356080 : ∀ n : ℕ, 355830 ≤ n → n < 356080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_355830_356080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356080_356330_check : checkFixedBlock 356080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356080_356330 : ∀ n : ℕ, 356080 ≤ n → n < 356330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_356080_356330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356330_356580_check : checkFixedBlock 356330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356330_356580 : ∀ n : ℕ, 356330 ≤ n → n < 356580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_356330_356580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356580_356830_check : checkFixedBlock 356580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356580_356830 : ∀ n : ℕ, 356580 ≤ n → n < 356830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_356580_356830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356830_357080_check : checkFixedBlock 356830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_356830_357080 : ∀ n : ℕ, 356830 ≤ n → n < 357080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_356830_357080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357080_357330_check : checkFixedBlock 357080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357080_357330 : ∀ n : ℕ, 357080 ≤ n → n < 357330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_357080_357330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357330_357580_check : checkFixedBlock 357330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357330_357580 : ∀ n : ℕ, 357330 ≤ n → n < 357580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_357330_357580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357580_357830_check : checkFixedBlock 357580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357580_357830 : ∀ n : ℕ, 357580 ≤ n → n < 357830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_357580_357830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357830_358080_check : checkFixedBlock 357830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_357830_358080 : ∀ n : ℕ, 357830 ≤ n → n < 358080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_357830_358080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358080_358330_check : checkFixedBlock 358080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358080_358330 : ∀ n : ℕ, 358080 ≤ n → n < 358330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_358080_358330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358330_358580_check : checkFixedBlock 358330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358330_358580 : ∀ n : ℕ, 358330 ≤ n → n < 358580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_358330_358580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358580_358830_check : checkFixedBlock 358580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358580_358830 : ∀ n : ℕ, 358580 ≤ n → n < 358830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_358580_358830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358830_359080_check : checkFixedBlock 358830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_358830_359080 : ∀ n : ℕ, 358830 ≤ n → n < 359080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_358830_359080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359080_359330_check : checkFixedBlock 359080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359080_359330 : ∀ n : ℕ, 359080 ≤ n → n < 359330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_359080_359330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359330_359580_check : checkFixedBlock 359330 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359330_359580 : ∀ n : ℕ, 359330 ≤ n → n < 359580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_359330_359580_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359580_359830_check : checkFixedBlock 359580 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359580_359830 : ∀ n : ℕ, 359580 ≤ n → n < 359830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_359580_359830_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359830_360080_check : checkFixedBlock 359830 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_359830_360080 : ∀ n : ℕ, 359830 ≤ n → n < 360080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_359830_360080_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_360080_360330_check : checkFixedBlock 360080 250 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_360080_360330 : ∀ n : ℕ, 360080 ≤ n → n < 360330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_360080_360330_check hlo hhi


set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_360330_360360_check : checkFixedBlock 360330 30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_block_360330_360360 : ∀ n : ℕ, 360330 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n := by
  intro n hlo hhi
  exact checkFixedBlock_sound factorial_block_360330_360360_check hlo hhi


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_330580_331080 : ∀ n : ℕ, 330580 ≤ n → n < 331080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_330580_330830 factorial_block_330830_331080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_330330_331080 : ∀ n : ℕ, 330330 ≤ n → n < 331080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_330330_330580 factorial_join_330580_331080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_331080_331580 : ∀ n : ℕ, 331080 ≤ n → n < 331580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_331080_331330 factorial_block_331330_331580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_331580_332080 : ∀ n : ℕ, 331580 ≤ n → n < 332080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_331580_331830 factorial_block_331830_332080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_331080_332080 : ∀ n : ℕ, 331080 ≤ n → n < 332080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_331080_331580 factorial_join_331580_332080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_330330_332080 : ∀ n : ℕ, 330330 ≤ n → n < 332080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_330330_331080 factorial_join_331080_332080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_332080_332580 : ∀ n : ℕ, 332080 ≤ n → n < 332580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_332080_332330 factorial_block_332330_332580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_332580_333080 : ∀ n : ℕ, 332580 ≤ n → n < 333080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_332580_332830 factorial_block_332830_333080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_332080_333080 : ∀ n : ℕ, 332080 ≤ n → n < 333080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_332080_332580 factorial_join_332580_333080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_333080_333580 : ∀ n : ℕ, 333080 ≤ n → n < 333580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_333080_333330 factorial_block_333330_333580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_333580_334080 : ∀ n : ℕ, 333580 ≤ n → n < 334080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_333580_333830 factorial_block_333830_334080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_333080_334080 : ∀ n : ℕ, 333080 ≤ n → n < 334080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_333080_333580 factorial_join_333580_334080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_332080_334080 : ∀ n : ℕ, 332080 ≤ n → n < 334080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_332080_333080 factorial_join_333080_334080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_330330_334080 : ∀ n : ℕ, 330330 ≤ n → n < 334080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_330330_332080 factorial_join_332080_334080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_334330_334830 : ∀ n : ℕ, 334330 ≤ n → n < 334830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_334330_334580 factorial_block_334580_334830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_334080_334830 : ∀ n : ℕ, 334080 ≤ n → n < 334830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_334080_334330 factorial_join_334330_334830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_334830_335330 : ∀ n : ℕ, 334830 ≤ n → n < 335330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_334830_335080 factorial_block_335080_335330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_335330_335830 : ∀ n : ℕ, 335330 ≤ n → n < 335830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_335330_335580 factorial_block_335580_335830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_334830_335830 : ∀ n : ℕ, 334830 ≤ n → n < 335830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_334830_335330 factorial_join_335330_335830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_334080_335830 : ∀ n : ℕ, 334080 ≤ n → n < 335830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_334080_334830 factorial_join_334830_335830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_335830_336330 : ∀ n : ℕ, 335830 ≤ n → n < 336330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_335830_336080 factorial_block_336080_336330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_336330_336830 : ∀ n : ℕ, 336330 ≤ n → n < 336830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_336330_336580 factorial_block_336580_336830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_335830_336830 : ∀ n : ℕ, 335830 ≤ n → n < 336830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_335830_336330 factorial_join_336330_336830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_336830_337330 : ∀ n : ℕ, 336830 ≤ n → n < 337330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_336830_337080 factorial_block_337080_337330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_337330_337830 : ∀ n : ℕ, 337330 ≤ n → n < 337830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_337330_337580 factorial_block_337580_337830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_336830_337830 : ∀ n : ℕ, 336830 ≤ n → n < 337830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_336830_337330 factorial_join_337330_337830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_335830_337830 : ∀ n : ℕ, 335830 ≤ n → n < 337830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_335830_336830 factorial_join_336830_337830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_334080_337830 : ∀ n : ℕ, 334080 ≤ n → n < 337830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_334080_335830 factorial_join_335830_337830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_330330_337830 : ∀ n : ℕ, 330330 ≤ n → n < 337830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_330330_334080 factorial_join_334080_337830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_338080_338580 : ∀ n : ℕ, 338080 ≤ n → n < 338580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_338080_338330 factorial_block_338330_338580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_337830_338580 : ∀ n : ℕ, 337830 ≤ n → n < 338580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_337830_338080 factorial_join_338080_338580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_338580_339080 : ∀ n : ℕ, 338580 ≤ n → n < 339080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_338580_338830 factorial_block_338830_339080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_339080_339580 : ∀ n : ℕ, 339080 ≤ n → n < 339580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_339080_339330 factorial_block_339330_339580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_338580_339580 : ∀ n : ℕ, 338580 ≤ n → n < 339580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_338580_339080 factorial_join_339080_339580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_337830_339580 : ∀ n : ℕ, 337830 ≤ n → n < 339580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_337830_338580 factorial_join_338580_339580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_339580_340080 : ∀ n : ℕ, 339580 ≤ n → n < 340080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_339580_339830 factorial_block_339830_340080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_340080_340580 : ∀ n : ℕ, 340080 ≤ n → n < 340580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_340080_340330 factorial_block_340330_340580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_339580_340580 : ∀ n : ℕ, 339580 ≤ n → n < 340580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_339580_340080 factorial_join_340080_340580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_340580_341080 : ∀ n : ℕ, 340580 ≤ n → n < 341080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_340580_340830 factorial_block_340830_341080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_341080_341580 : ∀ n : ℕ, 341080 ≤ n → n < 341580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_341080_341330 factorial_block_341330_341580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_340580_341580 : ∀ n : ℕ, 340580 ≤ n → n < 341580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_340580_341080 factorial_join_341080_341580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_339580_341580 : ∀ n : ℕ, 339580 ≤ n → n < 341580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_339580_340580 factorial_join_340580_341580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_337830_341580 : ∀ n : ℕ, 337830 ≤ n → n < 341580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_337830_339580 factorial_join_339580_341580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_341830_342330 : ∀ n : ℕ, 341830 ≤ n → n < 342330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_341830_342080 factorial_block_342080_342330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_341580_342330 : ∀ n : ℕ, 341580 ≤ n → n < 342330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_341580_341830 factorial_join_341830_342330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_342330_342830 : ∀ n : ℕ, 342330 ≤ n → n < 342830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_342330_342580 factorial_block_342580_342830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_342830_343330 : ∀ n : ℕ, 342830 ≤ n → n < 343330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_342830_343080 factorial_block_343080_343330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_342330_343330 : ∀ n : ℕ, 342330 ≤ n → n < 343330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_342330_342830 factorial_join_342830_343330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_341580_343330 : ∀ n : ℕ, 341580 ≤ n → n < 343330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_341580_342330 factorial_join_342330_343330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_343330_343830 : ∀ n : ℕ, 343330 ≤ n → n < 343830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_343330_343580 factorial_block_343580_343830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_343830_344330 : ∀ n : ℕ, 343830 ≤ n → n < 344330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_343830_344080 factorial_block_344080_344330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_343330_344330 : ∀ n : ℕ, 343330 ≤ n → n < 344330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_343330_343830 factorial_join_343830_344330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_344330_344830 : ∀ n : ℕ, 344330 ≤ n → n < 344830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_344330_344580 factorial_block_344580_344830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_344830_345330 : ∀ n : ℕ, 344830 ≤ n → n < 345330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_344830_345080 factorial_block_345080_345330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_344330_345330 : ∀ n : ℕ, 344330 ≤ n → n < 345330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_344330_344830 factorial_join_344830_345330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_343330_345330 : ∀ n : ℕ, 343330 ≤ n → n < 345330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_343330_344330 factorial_join_344330_345330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_341580_345330 : ∀ n : ℕ, 341580 ≤ n → n < 345330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_341580_343330 factorial_join_343330_345330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_337830_345330 : ∀ n : ℕ, 337830 ≤ n → n < 345330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_337830_341580 factorial_join_341580_345330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_330330_345330 : ∀ n : ℕ, 330330 ≤ n → n < 345330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_330330_337830 factorial_join_337830_345330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_345580_346080 : ∀ n : ℕ, 345580 ≤ n → n < 346080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_345580_345830 factorial_block_345830_346080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_345330_346080 : ∀ n : ℕ, 345330 ≤ n → n < 346080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_345330_345580 factorial_join_345580_346080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_346080_346580 : ∀ n : ℕ, 346080 ≤ n → n < 346580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_346080_346330 factorial_block_346330_346580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_346580_347080 : ∀ n : ℕ, 346580 ≤ n → n < 347080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_346580_346830 factorial_block_346830_347080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_346080_347080 : ∀ n : ℕ, 346080 ≤ n → n < 347080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_346080_346580 factorial_join_346580_347080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_345330_347080 : ∀ n : ℕ, 345330 ≤ n → n < 347080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_345330_346080 factorial_join_346080_347080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_347080_347580 : ∀ n : ℕ, 347080 ≤ n → n < 347580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_347080_347330 factorial_block_347330_347580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_347580_348080 : ∀ n : ℕ, 347580 ≤ n → n < 348080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_347580_347830 factorial_block_347830_348080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_347080_348080 : ∀ n : ℕ, 347080 ≤ n → n < 348080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_347080_347580 factorial_join_347580_348080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_348080_348580 : ∀ n : ℕ, 348080 ≤ n → n < 348580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_348080_348330 factorial_block_348330_348580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_348580_349080 : ∀ n : ℕ, 348580 ≤ n → n < 349080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_348580_348830 factorial_block_348830_349080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_348080_349080 : ∀ n : ℕ, 348080 ≤ n → n < 349080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_348080_348580 factorial_join_348580_349080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_347080_349080 : ∀ n : ℕ, 347080 ≤ n → n < 349080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_347080_348080 factorial_join_348080_349080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_345330_349080 : ∀ n : ℕ, 345330 ≤ n → n < 349080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_345330_347080 factorial_join_347080_349080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_349330_349830 : ∀ n : ℕ, 349330 ≤ n → n < 349830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_349330_349580 factorial_block_349580_349830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_349080_349830 : ∀ n : ℕ, 349080 ≤ n → n < 349830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_349080_349330 factorial_join_349330_349830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_349830_350330 : ∀ n : ℕ, 349830 ≤ n → n < 350330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_349830_350080 factorial_block_350080_350330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_350330_350830 : ∀ n : ℕ, 350330 ≤ n → n < 350830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_350330_350580 factorial_block_350580_350830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_349830_350830 : ∀ n : ℕ, 349830 ≤ n → n < 350830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_349830_350330 factorial_join_350330_350830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_349080_350830 : ∀ n : ℕ, 349080 ≤ n → n < 350830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_349080_349830 factorial_join_349830_350830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_350830_351330 : ∀ n : ℕ, 350830 ≤ n → n < 351330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_350830_351080 factorial_block_351080_351330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_351330_351830 : ∀ n : ℕ, 351330 ≤ n → n < 351830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_351330_351580 factorial_block_351580_351830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_350830_351830 : ∀ n : ℕ, 350830 ≤ n → n < 351830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_350830_351330 factorial_join_351330_351830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_351830_352330 : ∀ n : ℕ, 351830 ≤ n → n < 352330 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_351830_352080 factorial_block_352080_352330


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_352330_352830 : ∀ n : ℕ, 352330 ≤ n → n < 352830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_352330_352580 factorial_block_352580_352830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_351830_352830 : ∀ n : ℕ, 351830 ≤ n → n < 352830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_351830_352330 factorial_join_352330_352830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_350830_352830 : ∀ n : ℕ, 350830 ≤ n → n < 352830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_350830_351830 factorial_join_351830_352830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_349080_352830 : ∀ n : ℕ, 349080 ≤ n → n < 352830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_349080_350830 factorial_join_350830_352830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_345330_352830 : ∀ n : ℕ, 345330 ≤ n → n < 352830 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_345330_349080 factorial_join_349080_352830


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_353080_353580 : ∀ n : ℕ, 353080 ≤ n → n < 353580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_353080_353330 factorial_block_353330_353580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_352830_353580 : ∀ n : ℕ, 352830 ≤ n → n < 353580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_352830_353080 factorial_join_353080_353580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_353580_354080 : ∀ n : ℕ, 353580 ≤ n → n < 354080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_353580_353830 factorial_block_353830_354080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_354080_354580 : ∀ n : ℕ, 354080 ≤ n → n < 354580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_354080_354330 factorial_block_354330_354580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_353580_354580 : ∀ n : ℕ, 353580 ≤ n → n < 354580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_353580_354080 factorial_join_354080_354580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_352830_354580 : ∀ n : ℕ, 352830 ≤ n → n < 354580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_352830_353580 factorial_join_353580_354580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_354580_355080 : ∀ n : ℕ, 354580 ≤ n → n < 355080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_354580_354830 factorial_block_354830_355080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_355080_355580 : ∀ n : ℕ, 355080 ≤ n → n < 355580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_355080_355330 factorial_block_355330_355580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_354580_355580 : ∀ n : ℕ, 354580 ≤ n → n < 355580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_354580_355080 factorial_join_355080_355580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_355580_356080 : ∀ n : ℕ, 355580 ≤ n → n < 356080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_355580_355830 factorial_block_355830_356080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_356080_356580 : ∀ n : ℕ, 356080 ≤ n → n < 356580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_356080_356330 factorial_block_356330_356580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_355580_356580 : ∀ n : ℕ, 355580 ≤ n → n < 356580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_355580_356080 factorial_join_356080_356580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_354580_356580 : ∀ n : ℕ, 354580 ≤ n → n < 356580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_354580_355580 factorial_join_355580_356580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_352830_356580 : ∀ n : ℕ, 352830 ≤ n → n < 356580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_352830_354580 factorial_join_354580_356580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_356580_357080 : ∀ n : ℕ, 356580 ≤ n → n < 357080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_356580_356830 factorial_block_356830_357080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_357080_357580 : ∀ n : ℕ, 357080 ≤ n → n < 357580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_357080_357330 factorial_block_357330_357580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_356580_357580 : ∀ n : ℕ, 356580 ≤ n → n < 357580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_356580_357080 factorial_join_357080_357580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_357580_358080 : ∀ n : ℕ, 357580 ≤ n → n < 358080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_357580_357830 factorial_block_357830_358080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_358080_358580 : ∀ n : ℕ, 358080 ≤ n → n < 358580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_358080_358330 factorial_block_358330_358580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_357580_358580 : ∀ n : ℕ, 357580 ≤ n → n < 358580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_357580_358080 factorial_join_358080_358580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_356580_358580 : ∀ n : ℕ, 356580 ≤ n → n < 358580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_356580_357580 factorial_join_357580_358580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_358580_359080 : ∀ n : ℕ, 358580 ≤ n → n < 359080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_358580_358830 factorial_block_358830_359080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_359080_359580 : ∀ n : ℕ, 359080 ≤ n → n < 359580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_359080_359330 factorial_block_359330_359580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_358580_359580 : ∀ n : ℕ, 358580 ≤ n → n < 359580 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_358580_359080 factorial_join_359080_359580


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_359580_360080 : ∀ n : ℕ, 359580 ≤ n → n < 360080 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_359580_359830 factorial_block_359830_360080


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_360080_360360 : ∀ n : ℕ, 360080 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_block_360080_360330 factorial_block_360330_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_359580_360360 : ∀ n : ℕ, 359580 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_359580_360080 factorial_join_360080_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_358580_360360 : ∀ n : ℕ, 358580 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_358580_359580 factorial_join_359580_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_356580_360360 : ∀ n : ℕ, 356580 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_356580_358580 factorial_join_358580_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_352830_360360 : ∀ n : ℕ, 352830 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_352830_356580 factorial_join_356580_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_345330_360360 : ∀ n : ℕ, 345330 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_345330_352830 factorial_join_352830_360360



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factorial_certificate_11 : ∀ n : ℕ, 330330 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_330330_345330 factorial_join_345330_360360


end RS12Factorial

end
end

-- 来源单元：RS12.FactorialData
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section


namespace RS12Factorial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_30030_90090 : ∀ n : ℕ, 30030 ≤ n → n < 90090 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_01 factorial_certificate_02


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_0_90090 : ∀ n : ℕ, 0 ≤ n → n < 90090 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_00 factorial_join_30030_90090


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_120120_180180 : ∀ n : ℕ, 120120 ≤ n → n < 180180 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_04 factorial_certificate_05


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_90090_180180 : ∀ n : ℕ, 90090 ≤ n → n < 180180 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_03 factorial_join_120120_180180


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_0_180180 : ∀ n : ℕ, 0 ≤ n → n < 180180 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_0_90090 factorial_join_90090_180180


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_210210_270270 : ∀ n : ℕ, 210210 ≤ n → n < 270270 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_07 factorial_certificate_08


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_180180_270270 : ∀ n : ℕ, 180180 ≤ n → n < 270270 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_06 factorial_join_210210_270270


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_300300_360360 : ∀ n : ℕ, 300300 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_10 factorial_certificate_11


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_270270_360360 : ∀ n : ℕ, 270270 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_certificate_09 factorial_join_300300_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_180180_360360 : ∀ n : ℕ, 180180 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_180180_270270 factorial_join_270270_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorial_join_0_360360 : ∀ n : ℕ, 0 ≤ n → n < 360360 →
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
    floorBlock_join factorial_join_0_180180 factorial_join_180180_360360


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem factorial_period_bound {n : ℕ} (hn : n < 360360) :
    (if 0 < n ∧ n < 60 then (1000000 : ℤ) else 0) ≤
      floorNumerator factorialWeights n :=
  factorial_join_0_360360 n (Nat.zero_le n) hn

end RS12Factorial

end
end

-- 来源单元：RS12.FactorialBound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section

open Real Finsupp Finset Chebyshev
namespace RS12Factorial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def slope (cs : List (ℕ × ℤ)) : ℝ :=
  - (cs.map (fun dw => (dw.2 : ℝ) / 1000000 * log dw.1 / dw.1)).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def weightSum (cs : List (ℕ × ℤ)) : ℤ := (cs.map Prod.snd).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def weightAbsSum (cs : List (ℕ × ℤ)) : ℤ := (cs.map (fun dw => |dw.2|)).sum


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem weighted_T_term {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 0 < m)
    (hmx : (m : ℝ) ≤ x) (b : ℝ) :
    b * Chebyshev.T (x / m) ≤
      (b / m) * (x * log x - x) - (b * log m / m) * x + b + |b| * log x := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : 1 ≤ x / m := (one_le_div hmp).mpr hmx
  have hb := Chebyshev.U_bound.lemma_2 (x / m) hy
  have hlog : log (x / m) ≤ log x := Real.log_le_log (by positivity)
    (div_le_self (by linarith) (by exact_mod_cast hm))
  have herr : b * Chebyshev.e (x / m) ≤ |b| * log x := by
    calc
      _ ≤ |b * Chebyshev.e (x / m)| := le_abs_self _
      _ = |b| * |Chebyshev.e (x / m)| := abs_mul _ _
      _ ≤ |b| * log x := mul_le_mul_of_nonneg_left (hb.trans hlog) (abs_nonneg _)
  rw [Chebyshev.e] at herr
  rw [Real.log_div (by linarith : x ≠ 0) hmp.ne'] at herr
  linear_combination herr


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weighted_T_upper (cs : List (ℕ × ℤ)) {x : ℝ} (hx : 1 ≤ x)
    (hs : ∀ dw ∈ cs, 0 < dw.1 ∧ (dw.1 : ℝ) ≤ x)
    (hc : (cs.map (fun dw => (dw.2 : ℝ) / 1000000 / dw.1)).sum = 0) :
    (realWeights cs).sum (fun m b => b * Chebyshev.T (x / m)) ≤
      slope cs * x + (weightSum cs : ℝ) / 1000000 +
        ((weightAbsSum cs : ℝ) / 1000000) * log x := by
  rw [realWeights_sum]
  have hb := List.sum_le_sum (l := cs) (fun dw hd => weighted_T_term hx (hs dw hd).1
    (hs dw hd).2 ((dw.2 : ℝ) / 1000000))
  have heq : (cs.map (fun dw =>
      ((dw.2 : ℝ) / 1000000 / dw.1) * (x * log x - x) -
      ((dw.2 : ℝ) / 1000000 * log dw.1 / dw.1) * x +
      (dw.2 : ℝ) / 1000000 + |(dw.2 : ℝ) / 1000000| * log x)).sum =
      (cs.map (fun dw => (dw.2 : ℝ) / 1000000 / dw.1)).sum * (x * log x - x) +
      slope cs * x + (weightSum cs : ℝ) / 1000000 +
        ((weightAbsSum cs : ℝ) / 1000000) * log x := by
    clear hc hs hb
    induction cs with
    | nil => simp [slope, weightSum, weightAbsSum]
    | cons dw cs ih =>
      simp only [List.map_cons, List.sum_cons, slope, weightSum, weightAbsSum,
        Int.cast_add, Int.cast_abs] at *
      rw [ih]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      ring
  rw [heq, hc, zero_mul, zero_add] at hb
  exact hb

end RS12Factorial

end
end

-- 来源单元：RS12.KernelLogs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace RS12Factorial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem log_le_of_endpoint {q u : ℚ}
    (hc : (GammaMeasure.Scalar.logRat q).ok && decide ((GammaMeasure.Scalar.logRat q).hi ≤ u)) :
    Real.log (q : ℝ) ≤ (u : ℝ) := by
  obtain ⟨ok, hi⟩ := Bool.and_eq_true_iff.mp hc
  exact ((GammaMeasure.Scalar.logRat q).sound ok).2.trans (by exact_mod_cast of_decide_eq_true hi)



set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernel_log_two : Real.log 2 ≤ 0.693148 := by
  have h := log_le_of_endpoint (q := 2) (u := 693148/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernel_log_three : Real.log 3 ≤ 1.098613 := by
  have h := log_le_of_endpoint (q := 3) (u := 1098613/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernel_log_five : Real.log 5 ≤ 1.609438 := by
  have h := log_le_of_endpoint (q := 5) (u := 1609438/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernel_log_seven : Real.log 7 ≤ 1.945911 := by
  have h := log_le_of_endpoint (q := 7) (u := 1945911/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernel_log_eleven : Real.log 11 ≤ 2.397896 := by
  have h := log_le_of_endpoint (q := 11) (u := 2397896/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 0 in

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kernel_log_thirteen : Real.log 13 ≤ 2.564950 := by
  have h := log_le_of_endpoint (q := 13) (u := 2564950/1000000) (by decide +kernel)
  norm_num at h ⊢
  exact h

end RS12Factorial

end
end

