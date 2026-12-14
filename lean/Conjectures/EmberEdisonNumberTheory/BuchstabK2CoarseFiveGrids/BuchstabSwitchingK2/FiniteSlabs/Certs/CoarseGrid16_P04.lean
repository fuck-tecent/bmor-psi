import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid16_P03

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid16 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open CoarseCertAbbr

set_option maxHeartbeats 1600000 in
def cg16_m4_63 : ZTab := (zN 129034068 (zN 70671691 (zN 37105813 (zN 19029523 zE zE) (zN 12795930 zE zE)) (zN 25157268 (zN 15302244 zE zE) zE)) (zN 48661916 (zN 29985051 (zN 16963555 zE zE) zE) (zN 21668502 (zN 13937306 zE zE) zE)))

set_option maxHeartbeats 1600000 in
def cg16_m4_64 : ZTab := (zN 91324855 (zN 57637068 (zN 33167547 (zN 17937246 zE zE) zE) (zN 23282920 (zN 14587918 zE zE) zE)) (zN 42105343 (zN 27359819 (zN 16090130 zE zE) zE) (zN 20263453 (zN 13342251 zE zE) zE)))

set_option maxHeartbeats 1600000 in
def cg16_m4_65 : ZTab := (zN 106952910 (zN 63492297 (zN 35026325 (zN 18467248 zE zE) (zN 12539207 zE zE)) (zN 24183831 (zN 14936544 zE zE) zE)) (zN 45146824 (zN 28612345 (zN 16515301 zE zE) zE) (zN 20942438 (zN 13633289 zE zE) zE)))

set_option maxHeartbeats 1600000 in
def cg16_m4_66 : ZTab := (zN 79681716 (zN 52770589 (zN 31496108 (zN 17436818 zE zE) zE) (zN 22446720 (zN 14255191 zE zE) zE)) (zN 39447802 (zN 26212355 (zN 15686299 zE zE) zE) (zN 19627113 (zN 13063381 zE zE) zE)))

set_option maxHeartbeats 1600000 in
def cg16_m4_67 : ZTab := (zN 1823215627 (zN 1053605213 (zN 571584158 (zN 298529653 cg16_m4_51 cg16_m4_52) (zN 202027093 cg16_m4_53 cg16_m4_54)) (zN 392207150 (zN 240975536 cg16_m4_55 cg16_m4_56) (zN 173917447 cg16_m4_57 cg16_m4_58))) (zN 741079739 (zN 465200177 (zN 266682491 cg16_m4_59 cg16_m4_60) (zN 186921350 cg16_m4_61 cg16_m4_62)) (zN 339015536 (zN 219789087 cg16_m4_63 cg16_m4_64) (zN 162605229 cg16_m4_65 cg16_m4_66))))

set_option maxHeartbeats 1600000 in
def cg16_m4 : ZTab := (zN 0 (zN 16986404259 cg16_m4_16 cg16_m4_33) (zN 6931479916 cg16_m4_50 cg16_m4_67))

set_option maxHeartbeats 1600000 in
def coarseGrid_16 : CoarsePrimeGrid := ⟨16,3208,⟨607770484,331777,29931,154,⟨15301061592,27⟩,⟨89845196253,30⟩⟩,cg16_bins,cg16_m4⟩

set_option maxHeartbeats 1600000 in
def cg16_expStep : SciHi := ⟨88861105206,(-4)⟩

set_option maxHeartbeats 1600000 in
def cg16_exp34Step : SciHi := ⟨16275479142,(-5)⟩

set_option maxHeartbeats 1600000 in
private theorem cg16_head_ok : (coarseGrid_16.step == 2 || coarseGrid_16.step == 4 || coarseGrid_16.step == 8 || coarseGrid_16.step == 16 || coarseGrid_16.step == 32 || coarseGrid_16.step == 64) && (coarseGrid_16.head == computeOctaveHead cPrimes2980 coarseGrid_16.step) && (coarseGrid_16.mass4Tab.get 0 == 0) && (cg16_expStep == expSciHiRat (16 : Int) 1) && (cg16_exp34Step == expSciHiRat (48 : Int) 4) = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_00 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 0 ⟨10000000000,(-10)⟩ ⟨10000000000,(-10)⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_00 : (sciIterMul cg16_expStep 128 ⟨10000000000,(-10)⟩, sciIterMul cg16_exp34Step 128 ⟨10000000000,(-10)⟩) = (⟨27233216553,879⟩, ⟨11921316132,657⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_01 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 128 ⟨27233216553,879⟩ ⟨11921316132,657⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_01 : (sciIterMul cg16_expStep 128 ⟨27233216553,879⟩, sciIterMul cg16_exp34Step 128 ⟨11921316132,657⟩) = (⟨74164808386,1768⟩, ⟨14211777835,1324⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_02 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 256 ⟨74164808386,1768⟩ ⟨14211777835,1324⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_02 : (sciIterMul cg16_expStep 128 ⟨74164808386,1768⟩, sciIterMul cg16_exp34Step 128 ⟨14211777835,1324⟩) = (⟨20197462867,2658⟩, ⟨16942309629,1991⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_03 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 384 ⟨20197462867,2658⟩ ⟨16942309629,1991⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_03 : (sciIterMul cg16_expStep 128 ⟨20197462867,2658⟩, sciIterMul cg16_exp34Step 128 ⟨16942309629,1991⟩) = (⟨55004188022,3547⟩, ⟨20197462905,2658⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_04 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 512 ⟨55004188022,3547⟩ ⟨20197462905,2658⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_04 : (sciIterMul cg16_expStep 128 ⟨55004188022,3547⟩, sciIterMul cg16_exp34Step 128 ⟨20197462905,2658⟩) = (⟨14979409639,4437⟩, ⟨24078034040,3325⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_05 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 640 ⟨14979409639,4437⟩ ⟨24078034040,3325⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_05 : (sciIterMul cg16_expStep 128 ⟨14979409639,4437⟩, sciIterMul cg16_exp34Step 128 ⟨24078034040,3325⟩) = (⟨40793750652,5326⟩, ⟨28704185557,3992⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_06 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 768 ⟨40793750652,5326⟩ ⟨28704185557,3992⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_06 : (sciIterMul cg16_expStep 128 ⟨40793750652,5326⟩, sciIterMul cg16_exp34Step 128 ⟨28704185557,3992⟩) = (⟨11109450456,6216⟩, ⟨34219167031,4659⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_07 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 896 ⟨11109450456,6216⟩ ⟨34219167031,4659⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_07 : (sciIterMul cg16_expStep 128 ⟨11109450456,6216⟩, sciIterMul cg16_exp34Step 128 ⟨34219167031,4659⟩) = (⟨30254606998,7105⟩, ⟨40793750782,5326⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_08 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1024 ⟨30254606998,7105⟩ ⟨40793750782,5326⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_08 : (sciIterMul cg16_expStep 128 ⟨30254606998,7105⟩, sciIterMul cg16_exp34Step 128 ⟨40793750782,5326⟩) = (⟨82393026409,7994⟩, ⟨48631519927,5993⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_09 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1152 ⟨82393026409,7994⟩ ⟨48631519927,5993⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_09 : (sciIterMul cg16_expStep 128 ⟨82393026409,7994⟩, sciIterMul cg16_exp34Step 128 ⟨48631519927,5993⟩) = (⟨22438271311,8884⟩, ⟨57975172299,6660⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_10 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1280 ⟨22438271311,8884⟩ ⟨57975172299,6660⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_10 : (sciIterMul cg16_expStep 128 ⟨22438271311,8884⟩, sciIterMul cg16_exp34Step 128 ⟨57975172299,6660⟩) = (⟨61106630176,9773⟩, ⟨69114035674,7327⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_11 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1408 ⟨61106630176,9773⟩ ⟨69114035674,7327⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_11 : (sciIterMul cg16_expStep 128 ⟨61106630176,9773⟩, sciIterMul cg16_exp34Step 128 ⟨69114035674,7327⟩) = (⟨16641300927,10663⟩, ⟨82393026840,7994⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_12 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1536 ⟨16641300927,10663⟩ ⟨82393026840,7994⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_12 : (sciIterMul cg16_expStep 128 ⟨16641300927,10663⟩, sciIterMul cg16_exp34Step 128 ⟨82393026840,7994⟩) = (⟨45319615199,11552⟩, ⟨98223331985,8661⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_13 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1664 ⟨45319615199,11552⟩ ⟨98223331985,8661⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_13 : (sciIterMul cg16_expStep 128 ⟨45319615199,11552⟩, sciIterMul cg16_exp34Step 128 ⟨98223331985,8661⟩) = (⟨12341988950,12442⟩, ⟨11709513922,9329⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_14 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1792 ⟨12341988950,12442⟩ ⟨11709513922,9329⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_14 : (sciIterMul cg16_expStep 128 ⟨12341988950,12442⟩, sciIterMul cg16_exp34Step 128 ⟨11709513922,9329⟩) = (⟨33611205774,13331⟩, ⟨13959281720,9996⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_15 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 1920 ⟨33611205774,13331⟩ ⟨13959281720,9996⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_15 : (sciIterMul cg16_expStep 128 ⟨33611205774,13331⟩, sciIterMul cg16_exp34Step 128 ⟨13959281720,9996⟩) = (⟨91534124578,14220⟩, ⟨16641301040,10663⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_16 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2048 ⟨91534124578,14220⟩ ⟨16641301040,10663⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_16 : (sciIterMul cg16_expStep 128 ⟨91534124578,14220⟩, sciIterMul cg16_exp34Step 128 ⟨16641301040,10663⟩) = (⟨24927686366,15110⟩, ⟨19838621057,11330⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_17 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2176 ⟨24927686366,15110⟩ ⟨19838621057,11330⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_17 : (sciIterMul cg16_expStep 128 ⟨24927686366,15110⟩, sciIterMul cg16_exp34Step 128 ⟨19838621057,11330⟩) = (⟨67886108094,15999⟩, ⟨23650247317,11997⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_18 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2304 ⟨67886108094,15999⟩ ⟨23650247317,11997⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_18 : (sciIterMul cg16_expStep 128 ⟨67886108094,15999⟩, sciIterMul cg16_exp34Step 128 ⟨23650247317,11997⟩) = (⟨18487570828,16889⟩, ⟨28194207485,12664⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_19 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2432 ⟨18487570828,16889⟩ ⟨28194207485,12664⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_19 : (sciIterMul cg16_expStep 128 ⟨18487570828,16889⟩, sciIterMul cg16_exp34Step 128 ⟨28194207485,12664⟩) = (⟨50347601986,17778⟩, ⟨33611206050,13331⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_20 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2560 ⟨50347601986,17778⟩ ⟨33611206050,13331⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_20 : (sciIterMul cg16_expStep 128 ⟨50347601986,17778⟩, sciIterMul cg16_exp34Step 128 ⟨33611206050,13331⟩) = (⟨13711271481,18668⟩, ⟨40068981294,13998⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_21 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2688 ⟨13711271481,18668⟩ ⟨40068981294,13998⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_21 : (sciIterMul cg16_expStep 128 ⟨13711271481,18668⟩, sciIterMul cg16_exp34Step 128 ⟨40068981294,13998⟩) = (⟨37340202544,19557⟩, ⟨47767499300,14665⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_22 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2816 ⟨37340202544,19557⟩ ⟨47767499300,14665⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_22 : (sciIterMul cg16_expStep 128 ⟨37340202544,19557⟩, sciIterMul cg16_exp34Step 128 ⟨47767499300,14665⟩) = (⟨10168938220,20447⟩, ⟨56945145990,15332⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_23 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 2944 ⟨10168938220,20447⟩ ⟨56945145990,15332⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_23 : (sciIterMul cg16_expStep 128 ⟨10168938220,20447⟩, sciIterMul cg16_exp34Step 128 ⟨56945145990,15332⟩) = (⟨27693289664,21336⟩, ⟨67886108757,15999⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_24 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 128 3072 ⟨27693289664,21336⟩ ⟨67886108757,15999⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_step_ok_24 : (sciIterMul cg16_expStep 128 ⟨27693289664,21336⟩, sciIterMul cg16_exp34Step 128 ⟨67886108757,15999⟩) = (⟨75417735464,22225⟩, ⟨80929176342,16666⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_ok_25 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 9 3200 ⟨75417735464,22225⟩ ⟨80929176342,16666⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_24 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 137 3072 ⟨27693289664,21336⟩ ⟨67886108757,15999⟩ = true := by
  have hst := cg16_step_ok_24
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_24 h1 h2 cg16_bins_ok_25

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_23 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 265 2944 ⟨10168938220,20447⟩ ⟨56945145990,15332⟩ = true := by
  have hst := cg16_step_ok_23
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_23 h1 h2 cg16_bins_chain_24

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_22 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 393 2816 ⟨37340202544,19557⟩ ⟨47767499300,14665⟩ = true := by
  have hst := cg16_step_ok_22
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_22 h1 h2 cg16_bins_chain_23

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_21 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 521 2688 ⟨13711271481,18668⟩ ⟨40068981294,13998⟩ = true := by
  have hst := cg16_step_ok_21
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_21 h1 h2 cg16_bins_chain_22

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_20 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 649 2560 ⟨50347601986,17778⟩ ⟨33611206050,13331⟩ = true := by
  have hst := cg16_step_ok_20
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_20 h1 h2 cg16_bins_chain_21

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_19 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 777 2432 ⟨18487570828,16889⟩ ⟨28194207485,12664⟩ = true := by
  have hst := cg16_step_ok_19
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_19 h1 h2 cg16_bins_chain_20

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_18 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 905 2304 ⟨67886108094,15999⟩ ⟨23650247317,11997⟩ = true := by
  have hst := cg16_step_ok_18
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_18 h1 h2 cg16_bins_chain_19

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_17 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1033 2176 ⟨24927686366,15110⟩ ⟨19838621057,11330⟩ = true := by
  have hst := cg16_step_ok_17
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_17 h1 h2 cg16_bins_chain_18

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_16 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1161 2048 ⟨91534124578,14220⟩ ⟨16641301040,10663⟩ = true := by
  have hst := cg16_step_ok_16
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_16 h1 h2 cg16_bins_chain_17

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_15 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1289 1920 ⟨33611205774,13331⟩ ⟨13959281720,9996⟩ = true := by
  have hst := cg16_step_ok_15
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_15 h1 h2 cg16_bins_chain_16

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_14 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1417 1792 ⟨12341988950,12442⟩ ⟨11709513922,9329⟩ = true := by
  have hst := cg16_step_ok_14
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_14 h1 h2 cg16_bins_chain_15

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_13 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1545 1664 ⟨45319615199,11552⟩ ⟨98223331985,8661⟩ = true := by
  have hst := cg16_step_ok_13
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_13 h1 h2 cg16_bins_chain_14

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_12 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1673 1536 ⟨16641300927,10663⟩ ⟨82393026840,7994⟩ = true := by
  have hst := cg16_step_ok_12
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_12 h1 h2 cg16_bins_chain_13

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_11 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1801 1408 ⟨61106630176,9773⟩ ⟨69114035674,7327⟩ = true := by
  have hst := cg16_step_ok_11
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_11 h1 h2 cg16_bins_chain_12

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_10 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 1929 1280 ⟨22438271311,8884⟩ ⟨57975172299,6660⟩ = true := by
  have hst := cg16_step_ok_10
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_10 h1 h2 cg16_bins_chain_11

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_09 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2057 1152 ⟨82393026409,7994⟩ ⟨48631519927,5993⟩ = true := by
  have hst := cg16_step_ok_09
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_09 h1 h2 cg16_bins_chain_10

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_08 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2185 1024 ⟨30254606998,7105⟩ ⟨40793750782,5326⟩ = true := by
  have hst := cg16_step_ok_08
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_08 h1 h2 cg16_bins_chain_09

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_07 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2313 896 ⟨11109450456,6216⟩ ⟨34219167031,4659⟩ = true := by
  have hst := cg16_step_ok_07
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_07 h1 h2 cg16_bins_chain_08

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_06 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2441 768 ⟨40793750652,5326⟩ ⟨28704185557,3992⟩ = true := by
  have hst := cg16_step_ok_06
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_06 h1 h2 cg16_bins_chain_07

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_05 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2569 640 ⟨14979409639,4437⟩ ⟨24078034040,3325⟩ = true := by
  have hst := cg16_step_ok_05
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_05 h1 h2 cg16_bins_chain_06

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_04 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2697 512 ⟨55004188022,3547⟩ ⟨20197462905,2658⟩ = true := by
  have hst := cg16_step_ok_04
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_04 h1 h2 cg16_bins_chain_05

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_03 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2825 384 ⟨20197462867,2658⟩ ⟨16942309629,1991⟩ = true := by
  have hst := cg16_step_ok_03
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_03 h1 h2 cg16_bins_chain_04

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_02 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 2953 256 ⟨74164808386,1768⟩ ⟨14211777835,1324⟩ = true := by
  have hst := cg16_step_ok_02
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_02 h1 h2 cg16_bins_chain_03

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_01 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 3081 128 ⟨27233216553,879⟩ ⟨11921316132,657⟩ = true := by
  have hst := cg16_step_ok_01
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_01 h1 h2 cg16_bins_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg16_bins_chain_00 : checkGridBinsRange cPrimes2980 coarseGrid_16 cg16_expStep cg16_exp34Step 3209 0 ⟨10000000000,(-10)⟩ ⟨10000000000,(-10)⟩ = true := by
  have hst := cg16_step_ok_00
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg16_bins_ok_00 h1 h2 cg16_bins_chain_01

set_option maxHeartbeats 1600000 in
private theorem cg16_m4_ok_00 : checkGridMass4Range coarseGrid_16 256 1 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_m4_ok_01 : checkGridMass4Range coarseGrid_16 256 257 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_m4_ok_02 : checkGridMass4Range coarseGrid_16 256 513 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_m4_ok_03 : checkGridMass4Range coarseGrid_16 34 769 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg16_m4_chain_02 : checkGridMass4Range coarseGrid_16 290 513 = true := checkGridMass4Range_add_eq rfl rfl cg16_m4_ok_02 cg16_m4_ok_03

set_option maxHeartbeats 1600000 in
private theorem cg16_m4_chain_01 : checkGridMass4Range coarseGrid_16 546 257 = true := checkGridMass4Range_add_eq rfl rfl cg16_m4_ok_01 cg16_m4_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg16_m4_chain_00 : checkGridMass4Range coarseGrid_16 802 1 = true := checkGridMass4Range_add_eq rfl rfl cg16_m4_ok_00 cg16_m4_chain_01

set_option maxHeartbeats 1600000 in
theorem coarseGrid_16_valid : checkSingleCoarseGrid cPrimes2980 coarseGrid_16 = true := by
  have hh := cg16_head_ok
  simp only [Bool.and_eq_true] at hh
  rcases hh with ⟨⟨⟨⟨hs, hhd⟩, hm0⟩, he1⟩, he2⟩
  exact checkSingleCoarseGrid_of_parts hs hhd hm0 (beq_iff_eq.mp he1).symm (beq_iff_eq.mp he2).symm rfl rfl cg16_bins_chain_00 cg16_m4_chain_00

end BuchstabSwitchingK2.FiniteSlabs
