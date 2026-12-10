import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec3Lo0
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaTileLoStep1

noncomputable section

namespace M69c.Exec3Lo45

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec2 M847f.Exec3
open M69c.ThetaTileLoStep1

private theorem okLo04Step1 :
    walkStepCheckLoThetaStep1 true false 4558730 920 cpLo_4 cpLo_5 = true := by
  decide +kernel

private theorem okLo05Step1 :
    walkStepCheckLoThetaStep1 true false 5478155 920 cpLo_5 cpLo_6 = true := by
  decide +kernel

private theorem okLo06Odd :
    checkSingleOddBinLoThetaStep1 true false cpLo_6 = true := by
  decide +kernel

private theorem cpLo_4_valid : cpLo_4.Valid := by
  have h0 : cpLo_0.Valid := by
    have hi := initCpLo_valid cachedPowerData_valid
    rwa [cpLoEq_eq ok_cpLo_0] at hi
  have hl00 := walkStepCheckLo_sound (by decide) h0 (by decide)
    (fun _ => by decide) (fun h => by cases h)
    (fun _ => by decide) (fun h => by cases h) ok_lo00_box.down
  have hl01 := walkStepCheckLo_sound (by decide) hl00.1 (by decide)
    (fun h => by cases h) (fun _ => by decide)
    (fun _ => by decide) (fun h => by cases h) ok_lo01_box.down
  have hl02 := walkStepCheckLo_sound (by decide) hl01.1 (by decide)
    (fun h => by cases h) (fun _ => by decide)
    (fun _ => by decide) (fun h => by cases h) ok_lo02_box.down
  have hl03 := walkStepCheckLo_sound (by decide) hl02.1 (by decide)
    (fun h => by cases h) (fun _ => by decide)
    (fun _ => by decide) (fun h => by cases h) ok_lo03_box.down
  exact hl03.1

private theorem step1_45 :
    cpLo_6.Valid ∧
      ∀ j, jMin + 2 * 3638480 - 1 ≤ j → j < jMin + 2 * 5478155 → thetaGridIneqLoStep1 j := by
  have hl04 := walkStepCheckLoThetaStep1_sound (by decide) cpLo_4_valid (by decide) (by decide)
    (fun h => by cases h) (fun _ => by decide)
    (fun _ => by decide) (fun h => by cases h) okLo04Step1
  have hl05 := walkStepCheckLoThetaStep1_sound (by decide) hl04.1 (by decide) (by decide)
    (fun h => by cases h) (fun _ => by decide)
    (fun _ => by decide) (fun h => by cases h) okLo05Step1
  have hodd := checkSingleOddBinLoThetaStep1_sound hl05.1 (by decide) (by decide)
    ⟨(fun h => by cases h), (fun _ => by decide)⟩
    ⟨(fun _ => by decide), (fun h => by cases h)⟩ okLo06Odd
  have hr4 : cpLo_4.r = 3638480 := rfl
  have hr5 : cpLo_5.r = 4558730 := rfl
  have hr6 : cpLo_6.r = 5478155 := rfl
  rw [hr4] at hl04
  rw [hr5] at hl05
  rw [hr6] at hodd
  refine ⟨hl05.1, fun j hj1 hj2 => ?_⟩
  by_cases h4 : j < jMin + 2 * 4558730 - 1
  · exact hl04.2 j hj1 h4
  · by_cases h5 : j < jMin + 2 * 5478155 - 1
    · exact hl05.2 j (Nat.le_of_not_lt h4) h5
    · have hj_eq : j = jMin + 2 * 5478155 - 1 :=
        Nat.le_antisymm (Nat.le_pred_of_lt hj2) (Nat.le_of_not_lt h5)
      rw [hj_eq]
      exact hodd

theorem cpLo_6_valid : cpLo_6.Valid := step1_45.1

theorem theta_lower_grid_step1_4_6 :
    ∀ j, jMin + 2 * 3638480 - 1 ≤ j → j < jMin + 2 * 5478155 → thetaGridIneqLoStep1 j :=
  step1_45.2

end M69c.Exec3Lo45
