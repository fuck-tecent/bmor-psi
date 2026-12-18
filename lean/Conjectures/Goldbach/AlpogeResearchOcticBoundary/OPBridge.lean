import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD09
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD15
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD21
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD26
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD30
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD33
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD36
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD39
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD41
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD42
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD43
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD44
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD45
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD46
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPD47
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR05
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR11
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPS04
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV04
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV08
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV10
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV12
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV14
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV15
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV16

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

namespace Arithmetic.SubIffFamCondition
section Valuation
open Arithmetic.PadicValuationGraphs

theorem valuationConditionIff : MatrixLinearIndependentCondition := uniformPointsCard ackBoundThin unfoldOver singleIdentityFderiv

theorem sigmaAndRegCanon : OverMaxConditionCondition_2 := ringOfIntegersInProof valuationConditionIff sigmaAnd padicAlgCl_8 regCanon_2

theorem curvesInProof_6 : OverMaxConditionCondition := padicAlgCl_6 valuationConditionIff sigmaAnd padicAlgCl_8 regCanon_2
end Valuation

section FourTermEighthPowers
open Arithmetic.FourTermEighthPowers

theorem genSubmoduleSubmodule : PermCondition ∧ SubWordMatrixWordData :=
  have r := genSubmodule
  have c := choiceCondition r
  have t := arithmeticCarrier_2 r c
  have e := neZeroIffExists t (submoduleInProof_397 r c t) (submoduleInProof_372 r c t) subalgebraElim_2 primrecSucc_2 resolveLeft_2
  ⟨inlPrimrecSucc c t subalgebraElim_2 primrecSucc_2 resolveLeft_2 e (finiteTypeSubalgebra r c t) (submoduleInProof_516 r c t)
      (submoduleInProof_378 r c t) (haveIComapIdentity r c t),
    choiceCondition_2 c subalgebraElim_2 primrecSucc_2 resolveLeft_2 e (mvPolynomialNeAeval_4 r c t) charZeroCharZeroOfInjectiveAlgebra_28 (submoduleInProof_434 r c t)⟩
end FourTermEighthPowers

open Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers
theorem boundary_model : PadicAlgClCharZeroCondition :=
  h2InProof_2 FourTermSeventhPowers.padicAlgCl_7 (unfoldModel padicAlgClNatDegree) regCanon_2 sigmaAndRegCanon curvesInProof_6
    (padicAlgCl_5 specInProof_14 baseSubalgebra LevelSeven.gIdentityValue)
theorem boundary_box : ForAllDataBoxConditionCondition :=
  have c := FourTermEighthPowers.choiceCondition FourTermEighthPowers.genSubmodule
  arithmeticInProof_235 FourTermEighthPowers.genSubmodule c (FourTermEighthPowers.arithmeticCarrier_2 FourTermEighthPowers.genSubmodule c) FourTermEighthPowers.mulLeOne_8 genSubmoduleSubmodule.1
    genSubmoduleSubmodule.2 specInProof_14 indepConditionNormZero interCondition_3 oneInProof_2 haveIComapIdentity hBLevelSeven haveIComapIdentity_3
    rpowLtRpowOfExponentLtOneLtTwo algebraicClosureLt haveIComapIdentity_2 factorialIsAlgClosed
end Arithmetic.SubIffFamCondition
