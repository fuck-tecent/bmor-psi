import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.ThetaTileLo

noncomputable section

namespace M69c.Exec3LoB

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.Exec1 M847f.Exec2 M847f.Exec3
open M69c.ThetaTileLo

set_option maxHeartbeats 0 in
def okLo12 : PLift (walkStepCheckLoTheta true false 11904601 920 cpLo_12 cpLo_13 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo13 : PLift (walkStepCheckLoTheta true false 12820151 920 cpLo_13 cpLo_14 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo14 : PLift (walkStepCheckLoTheta true false 13734090 920 cpLo_14 cpLo_15 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo15 : PLift (walkStepCheckLoTheta true false 14648411 920 cpLo_15 cpLo_16 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo16 : PLift (walkStepCheckLoTheta true false 15562394 920 cpLo_16 cpLo_17 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo17 : PLift (walkStepCheckLoTheta true false 16474858 920 cpLo_17 cpLo_18 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def okLo18 : PLift (walkStepCheckLoTheta true false 17385692 920 cpLo_18 cpLo_19 = true) :=
  ⟨by decide +kernel⟩

theorem theta_lower_grid_12_19 (hcp12 : cpLo_12.Valid) :
    ∀ r, 10987601 ≤ r → r < 17385692 → thetaGridIneqLo r := by
  have hl12 := walkStepCheckLoTheta_sound (by decide) hcp12 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo12.down
  have hl13 := walkStepCheckLoTheta_sound (by decide) hl12.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo13.down
  have hl14 := walkStepCheckLoTheta_sound (by decide) hl13.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo14.down
  have hl15 := walkStepCheckLoTheta_sound (by decide) hl14.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo15.down
  have hl16 := walkStepCheckLoTheta_sound (by decide) hl15.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo16.down
  have hl17 := walkStepCheckLoTheta_sound (by decide) hl16.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo17.down
  have hl18 := walkStepCheckLoTheta_sound (by decide) hl17.1 (by decide)
    (fun h => by cases h) (fun _ => by decide) (fun _ => by decide) (fun h => by cases h) okLo18.down
  intro r hrlo hrhi
  by_cases h12 : r < 11904601
  · exact hl12.2 r (by dsimp [cpLo_12]; omega) h12
  by_cases h13 : r < 12820151
  · exact hl13.2 r (by dsimp [cpLo_13]; omega) h13
  by_cases h14 : r < 13734090
  · exact hl14.2 r (by dsimp [cpLo_14]; omega) h14
  by_cases h15 : r < 14648411
  · exact hl15.2 r (by dsimp [cpLo_15]; omega) h15
  by_cases h16 : r < 15562394
  · exact hl16.2 r (by dsimp [cpLo_16]; omega) h16
  by_cases h17 : r < 16474858
  · exact hl17.2 r (by dsimp [cpLo_17]; omega) h17
  exact hl18.2 r (by dsimp [cpLo_18]; omega) hrhi

end M69c.Exec3LoB
end
