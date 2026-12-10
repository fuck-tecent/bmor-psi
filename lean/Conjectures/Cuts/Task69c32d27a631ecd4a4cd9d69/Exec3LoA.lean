import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaTileLo

noncomputable section

namespace M69c.Exec3LoA

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2 M847f.Exec3
open M69c.ThetaTileLo

set_option maxHeartbeats 0 in
def okLo06 : PLift (walkStepCheckLoTheta true false 6397596 920 cpLo_6 cpLo_7 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo07 : PLift (walkStepCheckLoTheta true false 7316160 920 cpLo_7 cpLo_8 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo08 : PLift (walkStepCheckLoTheta true false 8234085 920 cpLo_8 cpLo_9 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo09 : PLift (walkStepCheckLoTheta true false 9151539 920 cpLo_9 cpLo_10 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo10 : PLift (walkStepCheckLoTheta true false 10069841 920 cpLo_10 cpLo_11 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo11 : PLift (walkStepCheckLoTheta true false 10987601 920 cpLo_11 cpLo_12 = true) :=
  ⟨by decide +kernel⟩

theorem theta_lower_grid_6_12 (hcp6 : cpLo_6.Valid) :
    cpLo_12.Valid ∧ ∀ r, 5478155 ≤ r → r < 10987601 → thetaGridIneqLo r := by
  have hl06 := walkStepCheckLoTheta_sound (by decide) hcp6 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo06.down
  have hl07 := walkStepCheckLoTheta_sound (by decide) hl06.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo07.down
  have hl08 := walkStepCheckLoTheta_sound (by decide) hl07.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo08.down
  have hl09 := walkStepCheckLoTheta_sound (by decide) hl08.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo09.down
  have hl10 := walkStepCheckLoTheta_sound (by decide) hl09.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo10.down
  have hl11 := walkStepCheckLoTheta_sound (by decide) hl10.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo11.down
  refine ⟨hl11.1, fun r hrlo hrhi => ?_⟩
  by_cases h06 : r < 6397596
  · exact hl06.2 r (by dsimp [cpLo_6]; omega) h06
  by_cases h07 : r < 7316160
  · exact hl07.2 r (by dsimp [cpLo_7]; omega) h07
  by_cases h08 : r < 8234085
  · exact hl08.2 r (by dsimp [cpLo_8]; omega) h08
  by_cases h09 : r < 9151539
  · exact hl09.2 r (by dsimp [cpLo_9]; omega) h09
  by_cases h10 : r < 10069841
  · exact hl10.2 r (by dsimp [cpLo_10]; omega) h10
  exact hl11.2 r (by dsimp [cpLo_11]; omega) hrhi

end M69c.Exec3LoA
end
