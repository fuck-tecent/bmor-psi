import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieve4MeanDataCompute
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4MeanDataGrid
import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateTables.Goldbach.DoubleSieve4SignDataWords

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4MeanDataShard10 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk40 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 109 112 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 109 112 =
      2857350770913287707377507593 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 109 112 =
      501729176259742161756319899 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 109 112 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk41 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 112 117 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 112 117 =
      1773066443334611598856719991 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 112 117 =
      290968495861526845808281642 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 112 117 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk42 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 117 121 =
      0 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 2 [] 117 121 =
      139978643898404748703217130 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 117 121 =
      20693814832505638952381911 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 2 [] 117 121 =
      0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mchunk43 :
    mSum (boxP false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 83] 83 92 =
      2316823501656907883845277 ∧
    mSum (boxN false ds4GridRows tabM1 tabM2 tabM3 tabM4) 1 [83, 83] 83 92 =
      694035533879417932595773 ∧
    mSum (boxP true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 83] 83 92 =
      0 ∧
    mSum (boxN true ds4GridRows tabP1 tabP2 tabP3 tabP4) 1 [83, 83] 83 92 =
      4774983861888573913140217 := by
  decide +kernel

end Goldbach.DS4Mean
