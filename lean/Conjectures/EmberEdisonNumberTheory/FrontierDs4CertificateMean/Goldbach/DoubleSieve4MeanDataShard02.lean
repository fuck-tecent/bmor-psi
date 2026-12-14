import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4MeanDataCompute
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4MeanDataGrid
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4SignDataWords

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4MeanDataShard02 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk08 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85] 85 115 =
      1388142924971245796632499235 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85] 85 115 =
      8778232581122256856645156775 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85] 85 115 =
      2571767920740117358274824409 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85] 85 115 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk09 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85] 115 139 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [85] 115 139 =
      2437685932331294225123252561 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85] 115 139 =
      429981396612984868077601507 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [85] 115 139 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk10 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [86] 86 117 =
      1274481075410880035273387945 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [86] 86 117 =
      8786781490958487631868413256 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [86] 86 117 =
      2425091649795780214469818637 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [86] 86 117 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk11 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [86] 117 138 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [86] 117 138 =
      1905286074215416930306497572 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [86] 117 138 =
      333397301031149846518496842 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [86] 117 138 =
      0 := by
  decide +kernel

end Goldbach.DS4Mean
