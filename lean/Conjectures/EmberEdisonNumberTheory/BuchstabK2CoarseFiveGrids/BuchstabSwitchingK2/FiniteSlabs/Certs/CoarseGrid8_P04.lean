import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid8_P03

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid8 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open CoarseCertAbbr

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_03 : (sciIterMul cg8_expStep 128 ⟨14211777946,1324⟩, sciIterMul cg8_exp34Step 128 ⟨41161037333,990⟩) = (⟨74164809285,1768⟩, ⟨14211778002,1324⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_04 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 512 ⟨74164809285,1768⟩ ⟨14211778002,1324⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_04 : (sciIterMul cg8_expStep 128 ⟨74164809285,1768⟩, sciIterMul cg8_exp34Step 128 ⟨14211778002,1324⟩) = (⟨38703242882,2213⟩, ⟨49069374122,1657⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_05 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 640 ⟨38703242882,2213⟩ ⟨49069374122,1657⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_05 : (sciIterMul cg8_expStep 128 ⟨38703242882,2213⟩, sciIterMul cg8_exp34Step 128 ⟨49069374122,1657⟩) = (⟨20197463249,2658⟩, ⟨16942309940,1991⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_06 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 768 ⟨20197463249,2658⟩ ⟨16942309940,1991⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_06 : (sciIterMul cg8_expStep 128 ⟨20197463249,2658⟩, sciIterMul cg8_exp34Step 128 ⟨16942309940,1991⟩) = (⟨10540138016,3103⟩, ⟨58497152490,2324⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_07 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 896 ⟨10540138016,3103⟩ ⟨58497152490,2324⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_07 : (sciIterMul cg8_expStep 128 ⟨10540138016,3103⟩, sciIterMul cg8_exp34Step 128 ⟨58497152490,2324⟩) = (⟨55004189390,3547⟩, ⟨20197463408,2658⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_08 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1024 ⟨55004189390,3547⟩ ⟨20197463408,2658⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_08 : (sciIterMul cg8_expStep 128 ⟨55004189390,3547⟩, sciIterMul cg8_exp34Step 128 ⟨20197463408,2658⟩) = (⟨28704186288,3992⟩, ⟨69736305215,2991⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_09 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1152 ⟨28704186288,3992⟩ ⟨69736305215,2991⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_09 : (sciIterMul cg8_expStep 128 ⟨28704186288,3992⟩, sciIterMul cg8_exp34Step 128 ⟨69736305215,2991⟩) = (⟨14979410102,4437⟩, ⟨24078034787,3325⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_10 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1280 ⟨14979410102,4437⟩ ⟨24078034787,3325⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_10 : (sciIterMul cg8_expStep 128 ⟨14979410102,4437⟩, sciIterMul cg8_exp34Step 128 ⟨24078034787,3325⟩) = (⟨78170732596,4881⟩, ⟨83134854551,3658⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_11 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1408 ⟨78170732596,4881⟩ ⟨83134854551,3658⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_11 : (sciIterMul cg8_expStep 128 ⟨78170732596,4881⟩, sciIterMul cg8_exp34Step 128 ⟨83134854551,3658⟩) = (⟨40793752168,5326⟩, ⟨28704186628,3992⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_12 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1536 ⟨40793752168,5326⟩ ⟨28704186628,3992⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_12 : (sciIterMul cg8_expStep 128 ⟨40793752168,5326⟩, sciIterMul cg8_exp34Step 128 ⟨28704186628,3992⟩) = (⟨21288405015,5771⟩, ⟨99107688864,4325⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_13 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1664 ⟨21288405015,5771⟩ ⟨99107688864,4325⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_13 : (sciIterMul cg8_expStep 128 ⟨21288405015,5771⟩, sciIterMul cg8_exp34Step 128 ⟨99107688864,4325⟩) = (⟨11109450936,6216⟩, ⟨34219168515,4659⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_14 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1792 ⟨11109450936,6216⟩ ⟨34219168515,4659⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_14 : (sciIterMul cg8_expStep 128 ⟨11109450936,6216⟩, sciIterMul cg8_exp34Step 128 ⟨34219168515,4659⟩) = (⟨57975174735,6660⟩, ⟨11814940975,4993⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_15 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 1920 ⟨57975174735,6660⟩ ⟨11814940975,4993⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_15 : (sciIterMul cg8_expStep 128 ⟨57975174735,6660⟩, sciIterMul cg8_exp34Step 128 ⟨11814940975,4993⟩) = (⟨30254608499,7105⟩, ⟨40793752822,5326⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_16 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2048 ⟨30254608499,7105⟩ ⟨40793752822,5326⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_16 : (sciIterMul cg8_expStep 128 ⟨30254608499,7105⟩, sciIterMul cg8_exp34Step 128 ⟨40793752822,5326⟩) = (⟨15788504983,7550⟩, ⟨14084964732,5660⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_17 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2176 ⟨15788504983,7550⟩ ⟨14084964732,5660⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_17 : (sciIterMul cg8_expStep 128 ⟨15788504983,7550⟩, sciIterMul cg8_exp34Step 128 ⟨14084964732,5660⟩) = (⟨82393030987,7994⟩, ⟨48631522662,5993⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_18 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2304 ⟨82393030987,7994⟩ ⟨48631522662,5993⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_18 : (sciIterMul cg8_expStep 128 ⟨82393030987,7994⟩, sciIterMul cg8_exp34Step 128 ⟨48631522662,5993⟩) = (⟨42997177780,8439⟩, ⟨16791131834,6327⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_19 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2432 ⟨42997177780,8439⟩ ⟨16791131834,6327⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_19 : (sciIterMul cg8_expStep 128 ⟨42997177780,8439⟩, sciIterMul cg8_exp34Step 128 ⟨16791131834,6327⟩) = (⟨22438272691,8884⟩, ⟨57975175948,6660⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_20 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2560 ⟨22438272691,8884⟩ ⟨57975175948,6660⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_20 : (sciIterMul cg8_expStep 128 ⟨22438272691,8884⟩, sciIterMul cg8_exp34Step 128 ⟨57975175948,6660⟩) = (⟨11709514609,9329⟩, ⟨20017239213,6994⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_21 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2688 ⟨11709514609,9329⟩ ⟨20017239213,6994⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_21 : (sciIterMul cg8_expStep 128 ⟨11709514609,9329⟩, sciIterMul cg8_exp34Step 128 ⟨20017239213,6994⟩) = (⟨61106634306,9773⟩, ⟨69114040474,7327⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_22 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2816 ⟨61106634306,9773⟩ ⟨69114040474,7327⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_22 : (sciIterMul cg8_expStep 128 ⟨61106634306,9773⟩, sciIterMul cg8_exp34Step 128 ⟨69114040474,7327⟩) = (⟨31888774902,10218⟩, ⟨23863183835,7661⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_23 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 2944 ⟨31888774902,10218⟩ ⟨23863183835,7661⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_23 : (sciIterMul cg8_expStep 128 ⟨31888774902,10218⟩, sciIterMul cg8_exp34Step 128 ⟨23863183835,7661⟩) = (⟨16641302152,10663⟩, ⟨82393033115,7994⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_24 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 128 3072 ⟨16641302152,10663⟩ ⟨82393033115,7994⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_step_ok_24 : (sciIterMul cg8_expStep 128 ⟨16641302152,10663⟩, sciIterMul cg8_exp34Step 128 ⟨82393033115,7994⟩) = (⟨86843391787,11107⟩, ⟨28448056022,8328⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_ok_25 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 9 3200 ⟨86843391787,11107⟩ ⟨28448056022,8328⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_24 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 137 3072 ⟨16641302152,10663⟩ ⟨82393033115,7994⟩ = true := by
  have hst := cg8_step_ok_24
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_24 h1 h2 cg8_bins_ok_25

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_23 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 265 2944 ⟨31888774902,10218⟩ ⟨23863183835,7661⟩ = true := by
  have hst := cg8_step_ok_23
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_23 h1 h2 cg8_bins_chain_24

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_22 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 393 2816 ⟨61106634306,9773⟩ ⟨69114040474,7327⟩ = true := by
  have hst := cg8_step_ok_22
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_22 h1 h2 cg8_bins_chain_23

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_21 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 521 2688 ⟨11709514609,9329⟩ ⟨20017239213,6994⟩ = true := by
  have hst := cg8_step_ok_21
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_21 h1 h2 cg8_bins_chain_22

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_20 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 649 2560 ⟨22438272691,8884⟩ ⟨57975175948,6660⟩ = true := by
  have hst := cg8_step_ok_20
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_20 h1 h2 cg8_bins_chain_21

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_19 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 777 2432 ⟨42997177780,8439⟩ ⟨16791131834,6327⟩ = true := by
  have hst := cg8_step_ok_19
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_19 h1 h2 cg8_bins_chain_20

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_18 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 905 2304 ⟨82393030987,7994⟩ ⟨48631522662,5993⟩ = true := by
  have hst := cg8_step_ok_18
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_18 h1 h2 cg8_bins_chain_19

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_17 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1033 2176 ⟨15788504983,7550⟩ ⟨14084964732,5660⟩ = true := by
  have hst := cg8_step_ok_17
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_17 h1 h2 cg8_bins_chain_18

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_16 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1161 2048 ⟨30254608499,7105⟩ ⟨40793752822,5326⟩ = true := by
  have hst := cg8_step_ok_16
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_16 h1 h2 cg8_bins_chain_17

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_15 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1289 1920 ⟨57975174735,6660⟩ ⟨11814940975,4993⟩ = true := by
  have hst := cg8_step_ok_15
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_15 h1 h2 cg8_bins_chain_16

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_14 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1417 1792 ⟨11109450936,6216⟩ ⟨34219168515,4659⟩ = true := by
  have hst := cg8_step_ok_14
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_14 h1 h2 cg8_bins_chain_15

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_13 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1545 1664 ⟨21288405015,5771⟩ ⟨99107688864,4325⟩ = true := by
  have hst := cg8_step_ok_13
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_13 h1 h2 cg8_bins_chain_14

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_12 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1673 1536 ⟨40793752168,5326⟩ ⟨28704186628,3992⟩ = true := by
  have hst := cg8_step_ok_12
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_12 h1 h2 cg8_bins_chain_13

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_11 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1801 1408 ⟨78170732596,4881⟩ ⟨83134854551,3658⟩ = true := by
  have hst := cg8_step_ok_11
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_11 h1 h2 cg8_bins_chain_12

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_10 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 1929 1280 ⟨14979410102,4437⟩ ⟨24078034787,3325⟩ = true := by
  have hst := cg8_step_ok_10
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_10 h1 h2 cg8_bins_chain_11

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_09 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2057 1152 ⟨28704186288,3992⟩ ⟨69736305215,2991⟩ = true := by
  have hst := cg8_step_ok_09
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_09 h1 h2 cg8_bins_chain_10

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_08 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2185 1024 ⟨55004189390,3547⟩ ⟨20197463408,2658⟩ = true := by
  have hst := cg8_step_ok_08
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_08 h1 h2 cg8_bins_chain_09

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_07 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2313 896 ⟨10540138016,3103⟩ ⟨58497152490,2324⟩ = true := by
  have hst := cg8_step_ok_07
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_07 h1 h2 cg8_bins_chain_08

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_06 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2441 768 ⟨20197463249,2658⟩ ⟨16942309940,1991⟩ = true := by
  have hst := cg8_step_ok_06
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_06 h1 h2 cg8_bins_chain_07

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_05 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2569 640 ⟨38703242882,2213⟩ ⟨49069374122,1657⟩ = true := by
  have hst := cg8_step_ok_05
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_05 h1 h2 cg8_bins_chain_06

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_04 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2697 512 ⟨74164809285,1768⟩ ⟨14211778002,1324⟩ = true := by
  have hst := cg8_step_ok_04
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_04 h1 h2 cg8_bins_chain_05

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_03 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2825 384 ⟨14211777946,1324⟩ ⟨41161037333,990⟩ = true := by
  have hst := cg8_step_ok_03
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_03 h1 h2 cg8_bins_chain_04

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_02 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 2953 256 ⟨27233216717,879⟩ ⟨11921316204,657⟩ = true := by
  have hst := cg8_step_ok_02
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_02 h1 h2 cg8_bins_chain_03

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_01 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 3081 128 ⟨52185454588,434⟩ ⟨34527259094,323⟩ = true := by
  have hst := cg8_step_ok_01
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_01 h1 h2 cg8_bins_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg8_bins_chain_00 : checkGridBinsRange cPrimes2980 coarseGrid_8 cg8_expStep cg8_exp34Step 3209 0 ⟨10000000000,(-10)⟩ ⟨10000000000,(-10)⟩ = true := by
  have hst := cg8_step_ok_00
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg8_bins_ok_00 h1 h2 cg8_bins_chain_01

set_option maxHeartbeats 1600000 in
private theorem cg8_m4_ok_00 : checkGridMass4Range coarseGrid_8 256 1 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_m4_ok_01 : checkGridMass4Range coarseGrid_8 256 257 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_m4_ok_02 : checkGridMass4Range coarseGrid_8 256 513 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_m4_ok_03 : checkGridMass4Range coarseGrid_8 34 769 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg8_m4_chain_02 : checkGridMass4Range coarseGrid_8 290 513 = true := checkGridMass4Range_add_eq rfl rfl cg8_m4_ok_02 cg8_m4_ok_03

set_option maxHeartbeats 1600000 in
private theorem cg8_m4_chain_01 : checkGridMass4Range coarseGrid_8 546 257 = true := checkGridMass4Range_add_eq rfl rfl cg8_m4_ok_01 cg8_m4_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg8_m4_chain_00 : checkGridMass4Range coarseGrid_8 802 1 = true := checkGridMass4Range_add_eq rfl rfl cg8_m4_ok_00 cg8_m4_chain_01

set_option maxHeartbeats 1600000 in
theorem coarseGrid_8_valid : checkSingleCoarseGrid cPrimes2980 coarseGrid_8 = true := by
  have hh := cg8_head_ok
  simp only [Bool.and_eq_true] at hh
  rcases hh with ⟨⟨⟨⟨hs, hhd⟩, hm0⟩, he1⟩, he2⟩
  exact checkSingleCoarseGrid_of_parts hs hhd hm0 (beq_iff_eq.mp he1).symm (beq_iff_eq.mp he2).symm rfl rfl cg8_bins_chain_00 cg8_m4_chain_00

end BuchstabSwitchingK2.FiniteSlabs
