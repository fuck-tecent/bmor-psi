import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseBase
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseFiveGrids.BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid2_P03

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid2 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open CoarseCertAbbr

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_16 : (sciIterMul cg2_expStep 128 ⟨74164812177,1768⟩, sciIterMul cg2_exp34Step 128 ⟨14211778709,1324⟩) = (⟨11209474930,1880⟩, ⟨34449979174,1407⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_17 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 2176 ⟨11209474930,1880⟩ ⟨34449979174,1407⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_17 : (sciIterMul cg2_expStep 128 ⟨11209474930,1880⟩, sciIterMul cg2_exp34Step 128 ⟨34449979174,1407⟩) = (⟨16942310579,1991⟩, ⟨83508270841,1490⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_18 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 2304 ⟨16942310579,1991⟩ ⟨83508270841,1490⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_18 : (sciIterMul cg2_expStep 128 ⟨16942310579,1991⟩, sciIterMul cg2_exp34Step 128 ⟨83508270841,1490⟩) = (⟨25607077007,2102⟩, ⟨20242773624,1574⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_19 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 2432 ⟨25607077007,2102⟩ ⟨20242773624,1574⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_19 : (sciIterMul cg2_expStep 128 ⟨25607077007,2102⟩, sciIterMul cg2_exp34Step 128 ⟨20242773624,1574⟩) = (⟨38703244743,2213⟩, ⟨49069377188,1657⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_20 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 2560 ⟨38703244743,2213⟩ ⟨49069377188,1657⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_20 : (sciIterMul cg2_expStep 128 ⟨38703244743,2213⟩, sciIterMul cg2_exp34Step 128 ⟨49069377188,1657⟩) = (⟨58497155046,2324⟩, ⟨11894633719,1741⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_21 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 2688 ⟨58497155046,2324⟩ ⟨11894633719,1741⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_21 : (sciIterMul cg2_expStep 128 ⟨58497155046,2324⟩, sciIterMul cg2_exp34Step 128 ⟨11894633719,1741⟩) = (⟨88414218805,2435⟩, ⟨28833117398,1824⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_22 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 2816 ⟨88414218805,2435⟩ ⟨28833117398,1824⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_22 : (sciIterMul cg2_expStep 128 ⟨88414218805,2435⟩, sciIterMul cg2_exp34Step 128 ⟨28833117398,1824⟩) = (⟨13363169677,2547⟩, ⟨69892749832,1907⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_23 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 2944 ⟨13363169677,2547⟩ ⟨69892749832,1907⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_23 : (sciIterMul cg2_expStep 128 ⟨13363169677,2547⟩, sciIterMul cg2_exp34Step 128 ⟨69892749832,1907⟩) = (⟨20197464415,2658⟩, ⟨16942311206,1991⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_24 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 128 3072 ⟨20197464415,2658⟩ ⟨16942311206,1991⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_step_ok_24 : (sciIterMul cg2_expStep 128 ⟨20197464415,2658⟩, sciIterMul cg2_exp34Step 128 ⟨16942311206,1991⟩) = (⟨30527006594,2769⟩, ⟨41068910539,2074⟩) := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_ok_25 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 13 3200 ⟨30527006594,2769⟩ ⟨41068910539,2074⟩ = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_24 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 141 3072 ⟨20197464415,2658⟩ ⟨16942311206,1991⟩ = true := by
  have hst := cg2_step_ok_24
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_24 h1 h2 cg2_bins_ok_25

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_23 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 269 2944 ⟨13363169677,2547⟩ ⟨69892749832,1907⟩ = true := by
  have hst := cg2_step_ok_23
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_23 h1 h2 cg2_bins_chain_24

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_22 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 397 2816 ⟨88414218805,2435⟩ ⟨28833117398,1824⟩ = true := by
  have hst := cg2_step_ok_22
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_22 h1 h2 cg2_bins_chain_23

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_21 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 525 2688 ⟨58497155046,2324⟩ ⟨11894633719,1741⟩ = true := by
  have hst := cg2_step_ok_21
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_21 h1 h2 cg2_bins_chain_22

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_20 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 653 2560 ⟨38703244743,2213⟩ ⟨49069377188,1657⟩ = true := by
  have hst := cg2_step_ok_20
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_20 h1 h2 cg2_bins_chain_21

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_19 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 781 2432 ⟨25607077007,2102⟩ ⟨20242773624,1574⟩ = true := by
  have hst := cg2_step_ok_19
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_19 h1 h2 cg2_bins_chain_20

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_18 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 909 2304 ⟨16942310579,1991⟩ ⟨83508270841,1490⟩ = true := by
  have hst := cg2_step_ok_18
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_18 h1 h2 cg2_bins_chain_19

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_17 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1037 2176 ⟨11209474930,1880⟩ ⟨34449979174,1407⟩ = true := by
  have hst := cg2_step_ok_17
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_17 h1 h2 cg2_bins_chain_18

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_16 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1165 2048 ⟨74164812177,1768⟩ ⟨14211778709,1324⟩ = true := by
  have hst := cg2_step_ok_16
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_16 h1 h2 cg2_bins_chain_17

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_15 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1293 1920 ⟨49069375677,1657⟩ ⟨58628382024,1240⟩ = true := by
  have hst := cg2_step_ok_15
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_15 h1 h2 cg2_bins_chain_16

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_14 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1421 1792 ⟨32465579832,1546⟩ ⟨24186185625,1157⟩ = true := by
  have hst := cg2_step_ok_14
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_14 h1 h2 cg2_bins_chain_15

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_13 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1549 1664 ⟨21480075076,1435⟩ ⟨99776175819,1073⟩ = true := by
  have hst := cg2_step_ok_13
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_13 h1 h2 cg2_bins_chain_14

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_12 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1677 1536 ⟨14211778370,1324⟩ ⟨41161038853,990⟩ = true := by
  have hst := cg2_step_ok_12
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_12 h1 h2 cg2_bins_chain_13

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_11 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1805 1408 ⟨94028835422,1212⟩ ⟨16980317246,907⟩ = true := by
  have hst := cg2_step_ok_11
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_11 h1 h2 cg2_bins_chain_12

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_10 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 1933 1280 ⟨62211931970,1101⟩ ⟨70049537579,823⟩ = true := by
  have hst := cg2_step_ok_10
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_10 h1 h2 cg2_bins_chain_11

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_09 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2061 1152 ⟨41161038117,990⟩ ⟨28897797628,740⟩ = true := by
  have hst := cg2_step_ok_09
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_09 h1 h2 cg2_bins_chain_10

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_08 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2189 1024 ⟨27233217256,879⟩ ⟨11921316494,657⟩ = true := by
  have hst := cg2_step_ok_08
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_08 h1 h2 cg2_bins_chain_09

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_07 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2317 896 ⟨18018207412,768⟩ ⟨49179452634,573⟩ = true := by
  have hst := cg2_step_ok_07
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_07 h1 h2 cg2_bins_chain_08

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_06 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2445 768 ⟨11921316358,657⟩ ⟨20288183461,490⟩ = true := by
  have hst := cg2_step_ok_06
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_06 h1 h2 cg2_bins_chain_07

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_05 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2573 640 ⟨78874540888,545⟩ ⟨83695601755,406⟩ = true := by
  have hst := cg2_step_ok_05
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_05 h1 h2 cg2_bins_chain_06

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_04 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2701 512 ⟨52185455127,434⟩ ⟨34527259506,323⟩ = true := by
  have hst := cg2_step_ok_04
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_04 h1 h2 cg2_bins_chain_05

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_03 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2829 384 ⟨34527259320,323⟩ ⟨14243659449,240⟩ = true := by
  have hst := cg2_step_ok_03
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_03 h1 h2 cg2_bins_chain_04

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_02 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 2957 256 ⟨22844136038,212⟩ ⟨58759900865,156⟩ = true := by
  have hst := cg2_step_ok_02
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_02 h1 h2 cg2_bins_chain_03

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_01 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 3085 128 ⟨15114276707,101⟩ ⟨24240441597,73⟩ = true := by
  have hst := cg2_step_ok_01
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_01 h1 h2 cg2_bins_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg2_bins_chain_00 : checkGridBinsRange cPrimes2980 coarseGrid_2 cg2_expStep cg2_exp34Step 3213 0 ⟨10000000000,(-10)⟩ ⟨10000000000,(-10)⟩ = true := by
  have hst := cg2_step_ok_00
  have h1 := congrArg Prod.fst hst; have h2 := congrArg Prod.snd hst; dsimp only at h1 h2
  exact checkGridBinsRange_add_eq rfl rfl cg2_bins_ok_00 h1 h2 cg2_bins_chain_01

set_option maxHeartbeats 1600000 in
private theorem cg2_m4_ok_00 : checkGridMass4Range coarseGrid_2 256 1 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_m4_ok_01 : checkGridMass4Range coarseGrid_2 256 257 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_m4_ok_02 : checkGridMass4Range coarseGrid_2 256 513 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_m4_ok_03 : checkGridMass4Range coarseGrid_2 35 769 = true := by decide +kernel

set_option maxHeartbeats 1600000 in
private theorem cg2_m4_chain_02 : checkGridMass4Range coarseGrid_2 291 513 = true := checkGridMass4Range_add_eq rfl rfl cg2_m4_ok_02 cg2_m4_ok_03

set_option maxHeartbeats 1600000 in
private theorem cg2_m4_chain_01 : checkGridMass4Range coarseGrid_2 547 257 = true := checkGridMass4Range_add_eq rfl rfl cg2_m4_ok_01 cg2_m4_chain_02

set_option maxHeartbeats 1600000 in
private theorem cg2_m4_chain_00 : checkGridMass4Range coarseGrid_2 803 1 = true := checkGridMass4Range_add_eq rfl rfl cg2_m4_ok_00 cg2_m4_chain_01

set_option maxHeartbeats 1600000 in
theorem coarseGrid_2_valid : checkSingleCoarseGrid cPrimes2980 coarseGrid_2 = true := by
  have hh := cg2_head_ok
  simp only [Bool.and_eq_true] at hh
  rcases hh with ⟨⟨⟨⟨hs, hhd⟩, hm0⟩, he1⟩, he2⟩
  exact checkSingleCoarseGrid_of_parts hs hhd hm0 (beq_iff_eq.mp he1).symm (beq_iff_eq.mp he2).symm rfl rfl cg2_bins_chain_00 cg2_m4_chain_00

end BuchstabSwitchingK2.FiniteSlabs
