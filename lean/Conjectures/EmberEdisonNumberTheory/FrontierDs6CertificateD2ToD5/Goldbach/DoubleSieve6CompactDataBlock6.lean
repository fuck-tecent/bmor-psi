import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6CompactDataBlock3
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225ChargeCheck

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactDataBlock6 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD2Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨25813551782418194325280000000, 0⟩, ⟨25813553706555890466140000000, 0⟩)
  | .score2 => (⟨174568994062455023879114120116, 0⟩, ⟨174569131253047197208969984922, 0⟩)
  | .score3 => (⟨25813551782418194325280000000, 0⟩, ⟨25813553706555890466140000000, 0⟩)
  | .score4 => (⟨24941755090529139290456890572, 0⟩, ⟨24941760173315901869867582536, 0⟩)
  | .residual1 => (⟨25813551782418194325280000000, 0⟩, ⟨25813553706555890466140000000, 0⟩)
  | .residual2 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨382163483455112994320820000000, 0⟩, ⟨382164048200245725728760000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD2Chunk001_checked : compactChargeCheck geometryD2Chunk001 priceD2Chunk001 = true := by decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD3Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 166037611758076343789680000000⟩, ⟨0, 166037301468687020953380000000⟩)
  | .score2 => (⟨0, 18912672897261162149586254226⟩, ⟨0, 18912637572573718996351932004⟩)
  | .score3 => (⟨26143746205786923800580000000, 0⟩, ⟨26143773810359968604680000000, 0⟩)
  | .score4 => (⟨28292527750378757830761777424, 0⟩, ⟨28292568020387965251591379378, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨18912638956944929111079596766, 0⟩, ⟨18912674281631560197214074482, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨5196699810666095033988, 0⟩, ⟨5196703890873227329338, 0⟩)
  | .rough => (⟨231393779349821138174560000000, 0⟩, ⟨231395199695457882310800000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD3Chunk001_checked : compactChargeCheck geometryD3Chunk001 priceD3Chunk001 = true := by decide +kernel

end Goldbach.DS6.Finite
