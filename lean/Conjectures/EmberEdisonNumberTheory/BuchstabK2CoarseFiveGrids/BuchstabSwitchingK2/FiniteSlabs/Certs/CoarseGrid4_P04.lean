import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid4_P03

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid4 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open CoarseCertAbbr

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_12 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 1536 ⟨20197463744,2658⟩ ⟨16942311027,1991⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_12 : (sciIterMul cg4_expStep 128 ⟨20197463744,2658⟩, sciIterMul cg4_exp34Step 128 ⟨16942311027,1991⟩) = (⟨46139360797,2880⟩, ⟨99552851590,2157⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_13 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 1664 ⟨46139360797,2880⟩ ⟨99552851590,2157⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_13 : (sciIterMul cg4_expStep 128 ⟨46139360797,2880⟩, sciIterMul cg4_exp34Step 128 ⟨99552851590,2157⟩) = (⟨10540138314,3103⟩, ⟨58497156865,2324⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_14 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 1792 ⟨10540138314,3103⟩ ⟨58497156865,2324⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_14 : (sciIterMul cg4_expStep 128 ⟨10540138314,3103⟩, sciIterMul cg4_exp34Step 128 ⟨58497156865,2324⟩) = (⟨24078035275,3325⟩, ⟨34372871366,2491⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_15 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 1920 ⟨24078035275,3325⟩ ⟨34372871366,2491⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_15 : (sciIterMul cg4_expStep 128 ⟨24078035275,3325⟩, sciIterMul cg4_exp34Step 128 ⟨34372871366,2491⟩) = (⟨55004191164,3547⟩, ⟨20197465132,2658⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_16 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2048 ⟨55004191164,3547⟩ ⟨20197465132,2658⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_16 : (sciIterMul cg4_expStep 128 ⟨55004191164,3547⟩, sciIterMul cg4_exp34Step 128 ⟨20197465132,2658⟩) = (⟨12565232218,3770⟩, ⟨11868010484,2825⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_17 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2176 ⟨12565232218,3770⟩ ⟨11868010484,2825⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_17 : (sciIterMul cg4_expStep 128 ⟨12565232218,3770⟩, sciIterMul cg4_exp34Step 128 ⟨11868010484,2825⟩) = (⟨28704187331,3992⟩, ⟨69736311918,2991⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_18 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2304 ⟨28704187331,3992⟩ ⟨69736311918,2991⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_18 : (sciIterMul cg4_expStep 128 ⟨28704187331,3992⟩, sciIterMul cg4_exp34Step 128 ⟨69736311918,2991⟩) = (⟨65572235838,4214⟩, ⟨40976987720,3158⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_19 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2432 ⟨65572235838,4214⟩ ⟨40976987720,3158⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_19 : (sciIterMul cg4_expStep 128 ⟨65572235838,4214⟩, sciIterMul cg4_exp34Step 128 ⟨40976987720,3158⟩) = (⟨14979410714,4437⟩, ⟨24078037351,3325⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_20 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2560 ⟨14979410714,4437⟩ ⟨24078037351,3325⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_20 : (sciIterMul cg4_expStep 128 ⟨14979410714,4437⟩, sciIterMul cg4_exp34Step 128 ⟨24078037351,3325⟩) = (⟨34219169519,4659⟩, ⟨14148230872,3492⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_21 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2688 ⟨34219169519,4659⟩ ⟨14148230872,3492⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_21 : (sciIterMul cg4_expStep 128 ⟨34219169519,4659⟩, sciIterMul cg4_exp34Step 128 ⟨14148230872,3492⟩) = (⟨78170736098,4881⟩, ⟨83134864289,3658⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_22 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2816 ⟨78170736098,4881⟩ ⟨83134864289,3658⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_22 : (sciIterMul cg4_expStep 128 ⟨78170736098,4881⟩, sciIterMul cg4_exp34Step 128 ⟨83134864289,3658⟩) = (⟨17857429242,5104⟩, ⟨48849963825,3825⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_23 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 2944 ⟨17857429242,5104⟩ ⟨48849963825,3825⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_23 : (sciIterMul cg4_expStep 128 ⟨17857429242,5104⟩, sciIterMul cg4_exp34Step 128 ⟨48849963825,3825⟩) = (⟨40793754173,5326⟩, ⟨28704190305,3992⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_24 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 128 3072 ⟨40793754173,5326⟩ ⟨28704190305,3992⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_step_ok_24 : (sciIterMul cg4_expStep 128 ⟨40793754173,5326⟩, sciIterMul cg4_exp34Step 128 ⟨28704190305,3992⟩) = (⟨93189806695,5548⟩, ⟨16866553759,4159⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_ok_25 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 9 3200 ⟨93189806695,5548⟩ ⟨16866553759,4159⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_24 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 137 3072 ⟨40793754173,5326⟩ ⟨28704190305,3992⟩ = true := by
  have hst := cg4_step_ok_24
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_24 h1 h2 cg4_bins_ok_25

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_23 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 265 2944 ⟨17857429242,5104⟩ ⟨48849963825,3825⟩ = true := by
  have hst := cg4_step_ok_23
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_23 h1 h2 cg4_bins_chain_24

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_22 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 393 2816 ⟨78170736098,4881⟩ ⟨83134864289,3658⟩ = true := by
  have hst := cg4_step_ok_22
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_22 h1 h2 cg4_bins_chain_23

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_21 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 521 2688 ⟨34219169519,4659⟩ ⟨14148230872,3492⟩ = true := by
  have hst := cg4_step_ok_21
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_21 h1 h2 cg4_bins_chain_22

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_20 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 649 2560 ⟨14979410714,4437⟩ ⟨24078037351,3325⟩ = true := by
  have hst := cg4_step_ok_20
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_20 h1 h2 cg4_bins_chain_21

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_19 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 777 2432 ⟨65572235838,4214⟩ ⟨40976987720,3158⟩ = true := by
  have hst := cg4_step_ok_19
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_19 h1 h2 cg4_bins_chain_20

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_18 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 905 2304 ⟨28704187331,3992⟩ ⟨69736311918,2991⟩ = true := by
  have hst := cg4_step_ok_18
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_18 h1 h2 cg4_bins_chain_19

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_17 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1033 2176 ⟨12565232218,3770⟩ ⟨11868010484,2825⟩ = true := by
  have hst := cg4_step_ok_17
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_17 h1 h2 cg4_bins_chain_18

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_16 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1161 2048 ⟨55004191164,3547⟩ ⟨20197465132,2658⟩ = true := by
  have hst := cg4_step_ok_16
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_16 h1 h2 cg4_bins_chain_17

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_15 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1289 1920 ⟨24078035275,3325⟩ ⟨34372871366,2491⟩ = true := by
  have hst := cg4_step_ok_15
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_15 h1 h2 cg4_bins_chain_16

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_14 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1417 1792 ⟨10540138314,3103⟩ ⟨58497156865,2324⟩ = true := by
  have hst := cg4_step_ok_14
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_14 h1 h2 cg4_bins_chain_15

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_13 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1545 1664 ⟨46139360797,2880⟩ ⟨99552851590,2157⟩ = true := by
  have hst := cg4_step_ok_13
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_13 h1 h2 cg4_bins_chain_14

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_12 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1673 1536 ⟨20197463744,2658⟩ ⟨16942311027,1991⟩ = true := by
  have hst := cg4_step_ok_12
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_12 h1 h2 cg4_bins_chain_13

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_11 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1801 1408 ⟨88414216095,2435⟩ ⟨28833117125,1824⟩ = true := by
  have hst := cg4_step_ok_11
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_11 h1 h2 cg4_bins_chain_12

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_10 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 1929 1280 ⟨38703243675,2213⟩ ⟨49069376756,1657⟩ = true := by
  have hst := cg4_step_ok_10
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_10 h1 h2 cg4_bins_chain_11

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_09 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2057 1152 ⟨16942310152,1991⟩ ⟨83508270205,1490⟩ = true := by
  have hst := cg4_step_ok_09
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_09 h1 h2 cg4_bins_chain_10

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_08 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2185 1024 ⟨74164810492,1768⟩ ⟨14211778613,1324⟩ = true := by
  have hst := cg4_step_ok_08
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_08 h1 h2 cg4_bins_chain_09

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_07 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2313 896 ⟨32465579181,1546⟩ ⟨24186185491,1157⟩ = true := by
  have hst := cg4_step_ok_07
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_07 h1 h2 cg4_bins_chain_08

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_06 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2441 768 ⟨14211778124,1324⟩ ⟨41161038655,990⟩ = true := by
  have hst := cg4_step_ok_06
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_06 h1 h2 cg4_bins_chain_07

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_05 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2569 640 ⟨62211931074,1101⟩ ⟨70049537308,823⟩ = true := by
  have hst := cg4_step_ok_05
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_05 h1 h2 cg4_bins_chain_06

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_04 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2697 512 ⟨27233216947,879⟩ ⟨11921316460,657⟩ = true := by
  have hst := cg4_step_ok_04
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_04 h1 h2 cg4_bins_chain_05

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_03 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2825 384 ⟨11921316254,657⟩ ⟨20288183426,490⟩ = true := by
  have hst := cg4_step_ok_03
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_03 h1 h2 cg4_bins_chain_04

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_02 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 2953 256 ⟨52185454828,434⟩ ⟨34527259460,323⟩ = true := by
  have hst := cg4_step_ok_02
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_02 h1 h2 cg4_bins_chain_03

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_01 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 3081 128 ⟨22844135971,212⟩ ⟨58759900835,156⟩ = true := by
  have hst := cg4_step_ok_01
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_01 h1 h2 cg4_bins_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg4_bins_chain_00 : checkGridBinsRange cPrimes2980 coarseGrid_4 cg4_expStep cg4_exp34Step 3209 0 ⟨10000000000,(-10)⟩ ⟨10000000000,(-10)⟩ = true := by
  have hst := cg4_step_ok_00
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg4_bins_ok_00 h1 h2 cg4_bins_chain_01

set_option maxHeartbeats 1600000 in
private theorem cg4_m4_ok_00 : checkGridMass4Range coarseGrid_4 256 1 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_m4_ok_01 : checkGridMass4Range coarseGrid_4 256 257 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_m4_ok_02 : checkGridMass4Range coarseGrid_4 256 513 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_m4_ok_03 : checkGridMass4Range coarseGrid_4 34 769 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg4_m4_chain_02 : checkGridMass4Range coarseGrid_4 290 513 = true := checkGridMass4Range_add_eq rfl rfl cg4_m4_ok_02 cg4_m4_ok_03

set_option maxHeartbeats 1600000 in
private theorem cg4_m4_chain_01 : checkGridMass4Range coarseGrid_4 546 257 = true := checkGridMass4Range_add_eq rfl rfl cg4_m4_ok_01 cg4_m4_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg4_m4_chain_00 : checkGridMass4Range coarseGrid_4 802 1 = true := checkGridMass4Range_add_eq rfl rfl cg4_m4_ok_00 cg4_m4_chain_01

set_option maxHeartbeats 1600000 in
theorem coarseGrid_4_valid : checkSingleCoarseGrid cPrimes2980 coarseGrid_4 = true := by
  have hh := cg4_head_ok
  simp only [Bool.and_eq_true] at hh
  rcases hh with ⟨⟨⟨⟨hs, hhd⟩, hm0⟩, he1⟩, he2⟩
  exact checkSingleCoarseGrid_of_parts hs hhd hm0 (beq_iff_eq.mp he1).symm (beq_iff_eq.mp he2).symm rfl rfl cg4_bins_chain_00 cg4_m4_chain_00

end BuchstabSwitchingK2.FiniteSlabs
