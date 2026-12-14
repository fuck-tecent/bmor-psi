import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data083
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data085
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data086
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data087
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data088

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data098 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs01 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs02 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs03 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs04 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs05 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs06 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs07 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs08 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs09 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs10 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs11 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs12 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs13 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs14 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs15 : sliceAll (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_pairs_all : sliceLedger (List.range w150D6Packet0472Packet.geometry.faces.length) w150D6Packet0472Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0472_pairs01, w150D6Packet0472_pairs02, w150D6Packet0472_pairs03, w150D6Packet0472_pairs04, w150D6Packet0472_pairs05, w150D6Packet0472_pairs06, w150D6Packet0472_pairs07, w150D6Packet0472_pairs08, w150D6Packet0472_pairs09, w150D6Packet0472_pairs10, w150D6Packet0472_pairs11, w150D6Packet0472_pairs12, w150D6Packet0472_pairs13, w150D6Packet0472_pairs14, w150D6Packet0472_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes01 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes02 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes03 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes04 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes05 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes06 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes07 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes08 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes09 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes10 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes11 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes12 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes13 : sliceAll w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_planes_all : sliceLedger w150D6Packet0472Packet.geometry.planes (fun G => G.check w150D6Packet0472Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0472_planes01, w150D6Packet0472_planes02, w150D6Packet0472_planes03, w150D6Packet0472_planes04, w150D6Packet0472_planes05, w150D6Packet0472_planes06, w150D6Packet0472_planes07, w150D6Packet0472_planes08, w150D6Packet0472_planes09, w150D6Packet0472_planes10, w150D6Packet0472_planes11, w150D6Packet0472_planes12, w150D6Packet0472_planes13] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_misc : w150D6Packet0472Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices01 : sliceAll w150D6Packet0472Packet.geometry.vertices (fastVertexTest w150D6Packet0472Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices02 : sliceAll w150D6Packet0472Packet.geometry.vertices (fastVertexTest w150D6Packet0472Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices03 : sliceAll w150D6Packet0472Packet.geometry.vertices (fastVertexTest w150D6Packet0472Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices04 : sliceAll w150D6Packet0472Packet.geometry.vertices (fastVertexTest w150D6Packet0472Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices05 : sliceAll w150D6Packet0472Packet.geometry.vertices (fastVertexTest w150D6Packet0472Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices06 : sliceAll w150D6Packet0472Packet.geometry.vertices (fastVertexTest w150D6Packet0472Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices_all : sliceLedger w150D6Packet0472Packet.geometry.vertices (fastVertexTest w150D6Packet0472Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0472_vertices01, w150D6Packet0472_vertices02, w150D6Packet0472_vertices03, w150D6Packet0472_vertices04, w150D6Packet0472_vertices05, w150D6Packet0472_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_vertices_all_standard : sliceLedger w150D6Packet0472Packet.geometry.vertices (w150D6Packet0472Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0472_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes01 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes02 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes03 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes04 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes05 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes06 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes07 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes08 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes09 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes10 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes11 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes12 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes13 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes14 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes15 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes16 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes17 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes18 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes19 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes20 : sliceAll (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0472_volumes_all : sliceLedger (List.finRange w150D6Packet0472Packet.masses.length) (w150D6Packet0472Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0472_volumes01, w150D6Packet0472_volumes02, w150D6Packet0472_volumes03, w150D6Packet0472_volumes04, w150D6Packet0472_volumes05, w150D6Packet0472_volumes06, w150D6Packet0472_volumes07, w150D6Packet0472_volumes08, w150D6Packet0472_volumes09, w150D6Packet0472_volumes10, w150D6Packet0472_volumes11, w150D6Packet0472_volumes12, w150D6Packet0472_volumes13, w150D6Packet0472_volumes14, w150D6Packet0472_volumes15, w150D6Packet0472_volumes16, w150D6Packet0472_volumes17, w150D6Packet0472_volumes18, w150D6Packet0472_volumes19, w150D6Packet0472_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs01 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs02 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs03 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs04 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs05 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs06 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs07 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs08 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs09 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs10 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs11 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs12 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs13 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs14 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs15 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs16 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 60 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs17 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 64 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs18 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 68 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs19 : sliceAll (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 72 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_pairs_all : sliceLedger (List.range w150D6Packet0485Packet.geometry.faces.length) w150D6Packet0485Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0485_pairs01, w150D6Packet0485_pairs02, w150D6Packet0485_pairs03, w150D6Packet0485_pairs04, w150D6Packet0485_pairs05, w150D6Packet0485_pairs06, w150D6Packet0485_pairs07, w150D6Packet0485_pairs08, w150D6Packet0485_pairs09, w150D6Packet0485_pairs10, w150D6Packet0485_pairs11, w150D6Packet0485_pairs12, w150D6Packet0485_pairs13, w150D6Packet0485_pairs14, w150D6Packet0485_pairs15, w150D6Packet0485_pairs16, w150D6Packet0485_pairs17, w150D6Packet0485_pairs18, w150D6Packet0485_pairs19] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes01 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes02 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes03 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes04 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes05 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes06 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes07 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes08 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes09 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes10 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes11 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes12 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes13 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes14 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes15 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes16 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes17 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes18 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes19 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes20 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes21 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes22 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes23 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes24 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes25 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes26 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes27 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 78 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes28 : sliceAll w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 81 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_planes_all : sliceLedger w150D6Packet0485Packet.geometry.planes (fun G => G.check w150D6Packet0485Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0485_planes01, w150D6Packet0485_planes02, w150D6Packet0485_planes03, w150D6Packet0485_planes04, w150D6Packet0485_planes05, w150D6Packet0485_planes06, w150D6Packet0485_planes07, w150D6Packet0485_planes08, w150D6Packet0485_planes09, w150D6Packet0485_planes10, w150D6Packet0485_planes11, w150D6Packet0485_planes12, w150D6Packet0485_planes13, w150D6Packet0485_planes14, w150D6Packet0485_planes15, w150D6Packet0485_planes16, w150D6Packet0485_planes17, w150D6Packet0485_planes18, w150D6Packet0485_planes19, w150D6Packet0485_planes20, w150D6Packet0485_planes21, w150D6Packet0485_planes22, w150D6Packet0485_planes23, w150D6Packet0485_planes24, w150D6Packet0485_planes25, w150D6Packet0485_planes26, w150D6Packet0485_planes27, w150D6Packet0485_planes28] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_misc : w150D6Packet0485Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices01 : sliceAll w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices02 : sliceAll w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices03 : sliceAll w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices04 : sliceAll w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices05 : sliceAll w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices06 : sliceAll w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices07 : sliceAll w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices_all : sliceLedger w150D6Packet0485Packet.geometry.vertices (fastVertexTest w150D6Packet0485Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0485_vertices01, w150D6Packet0485_vertices02, w150D6Packet0485_vertices03, w150D6Packet0485_vertices04, w150D6Packet0485_vertices05, w150D6Packet0485_vertices06, w150D6Packet0485_vertices07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_vertices_all_standard : sliceLedger w150D6Packet0485Packet.geometry.vertices (w150D6Packet0485Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0485_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes01 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes02 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes03 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes04 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes05 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes06 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes07 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes08 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes09 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes10 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes11 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes12 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes13 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes14 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes15 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes16 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes17 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes18 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes19 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes20 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes21 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes22 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes23 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes24 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes25 : sliceAll (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 72 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0485_volumes_all : sliceLedger (List.finRange w150D6Packet0485Packet.masses.length) (w150D6Packet0485Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0485_volumes01, w150D6Packet0485_volumes02, w150D6Packet0485_volumes03, w150D6Packet0485_volumes04, w150D6Packet0485_volumes05, w150D6Packet0485_volumes06, w150D6Packet0485_volumes07, w150D6Packet0485_volumes08, w150D6Packet0485_volumes09, w150D6Packet0485_volumes10, w150D6Packet0485_volumes11, w150D6Packet0485_volumes12, w150D6Packet0485_volumes13, w150D6Packet0485_volumes14, w150D6Packet0485_volumes15, w150D6Packet0485_volumes16, w150D6Packet0485_volumes17, w150D6Packet0485_volumes18, w150D6Packet0485_volumes19, w150D6Packet0485_volumes20, w150D6Packet0485_volumes21, w150D6Packet0485_volumes22, w150D6Packet0485_volumes23, w150D6Packet0485_volumes24, w150D6Packet0485_volumes25] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs01 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs02 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs03 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs04 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs05 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs06 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs07 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs08 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs09 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs10 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs11 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs12 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs13 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs14 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs15 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs16 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 60 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs17 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 64 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs18 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 68 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs19 : sliceAll (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_pairs_all : sliceLedger (List.range w150D6Packet0499Packet.geometry.faces.length) w150D6Packet0499Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0499_pairs01, w150D6Packet0499_pairs02, w150D6Packet0499_pairs03, w150D6Packet0499_pairs04, w150D6Packet0499_pairs05, w150D6Packet0499_pairs06, w150D6Packet0499_pairs07, w150D6Packet0499_pairs08, w150D6Packet0499_pairs09, w150D6Packet0499_pairs10, w150D6Packet0499_pairs11, w150D6Packet0499_pairs12, w150D6Packet0499_pairs13, w150D6Packet0499_pairs14, w150D6Packet0499_pairs15, w150D6Packet0499_pairs16, w150D6Packet0499_pairs17, w150D6Packet0499_pairs18, w150D6Packet0499_pairs19] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes01 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes02 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes03 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes04 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes05 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes06 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes07 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes08 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes09 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes10 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes11 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes12 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes13 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes14 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes15 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes16 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes17 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes18 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes19 : sliceAll w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_planes_all : sliceLedger w150D6Packet0499Packet.geometry.planes (fun G => G.check w150D6Packet0499Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0499_planes01, w150D6Packet0499_planes02, w150D6Packet0499_planes03, w150D6Packet0499_planes04, w150D6Packet0499_planes05, w150D6Packet0499_planes06, w150D6Packet0499_planes07, w150D6Packet0499_planes08, w150D6Packet0499_planes09, w150D6Packet0499_planes10, w150D6Packet0499_planes11, w150D6Packet0499_planes12, w150D6Packet0499_planes13, w150D6Packet0499_planes14, w150D6Packet0499_planes15, w150D6Packet0499_planes16, w150D6Packet0499_planes17, w150D6Packet0499_planes18, w150D6Packet0499_planes19] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_misc : w150D6Packet0499Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices01 : sliceAll w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices02 : sliceAll w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices03 : sliceAll w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices04 : sliceAll w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices05 : sliceAll w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices06 : sliceAll w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices07 : sliceAll w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices_all : sliceLedger w150D6Packet0499Packet.geometry.vertices (fastVertexTest w150D6Packet0499Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0499_vertices01, w150D6Packet0499_vertices02, w150D6Packet0499_vertices03, w150D6Packet0499_vertices04, w150D6Packet0499_vertices05, w150D6Packet0499_vertices06, w150D6Packet0499_vertices07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_vertices_all_standard : sliceLedger w150D6Packet0499Packet.geometry.vertices (w150D6Packet0499Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0499_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes01 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes02 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes03 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes04 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes05 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes06 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes07 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes08 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes09 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes10 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes11 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes12 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes13 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes14 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes15 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes16 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes17 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes18 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes19 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes20 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes21 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes22 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes23 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes24 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes25 : sliceAll (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0499_volumes_all : sliceLedger (List.finRange w150D6Packet0499Packet.masses.length) (w150D6Packet0499Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0499_volumes01, w150D6Packet0499_volumes02, w150D6Packet0499_volumes03, w150D6Packet0499_volumes04, w150D6Packet0499_volumes05, w150D6Packet0499_volumes06, w150D6Packet0499_volumes07, w150D6Packet0499_volumes08, w150D6Packet0499_volumes09, w150D6Packet0499_volumes10, w150D6Packet0499_volumes11, w150D6Packet0499_volumes12, w150D6Packet0499_volumes13, w150D6Packet0499_volumes14, w150D6Packet0499_volumes15, w150D6Packet0499_volumes16, w150D6Packet0499_volumes17, w150D6Packet0499_volumes18, w150D6Packet0499_volumes19, w150D6Packet0499_volumes20, w150D6Packet0499_volumes21, w150D6Packet0499_volumes22, w150D6Packet0499_volumes23, w150D6Packet0499_volumes24, w150D6Packet0499_volumes25] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs01 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs02 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs03 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs04 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs05 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs06 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs07 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs08 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs09 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs10 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs11 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs12 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs13 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs14 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs15 : sliceAll (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_pairs_all : sliceLedger (List.range w150D6Packet0504Packet.geometry.faces.length) w150D6Packet0504Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0504_pairs01, w150D6Packet0504_pairs02, w150D6Packet0504_pairs03, w150D6Packet0504_pairs04, w150D6Packet0504_pairs05, w150D6Packet0504_pairs06, w150D6Packet0504_pairs07, w150D6Packet0504_pairs08, w150D6Packet0504_pairs09, w150D6Packet0504_pairs10, w150D6Packet0504_pairs11, w150D6Packet0504_pairs12, w150D6Packet0504_pairs13, w150D6Packet0504_pairs14, w150D6Packet0504_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes01 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes02 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes03 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes04 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes05 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes06 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes07 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes08 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes09 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes10 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes11 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes12 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes13 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes14 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes15 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes16 : sliceAll w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_planes_all : sliceLedger w150D6Packet0504Packet.geometry.planes (fun G => G.check w150D6Packet0504Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0504_planes01, w150D6Packet0504_planes02, w150D6Packet0504_planes03, w150D6Packet0504_planes04, w150D6Packet0504_planes05, w150D6Packet0504_planes06, w150D6Packet0504_planes07, w150D6Packet0504_planes08, w150D6Packet0504_planes09, w150D6Packet0504_planes10, w150D6Packet0504_planes11, w150D6Packet0504_planes12, w150D6Packet0504_planes13, w150D6Packet0504_planes14, w150D6Packet0504_planes15, w150D6Packet0504_planes16] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_misc : w150D6Packet0504Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices01 : sliceAll w150D6Packet0504Packet.geometry.vertices (fastVertexTest w150D6Packet0504Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices02 : sliceAll w150D6Packet0504Packet.geometry.vertices (fastVertexTest w150D6Packet0504Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices03 : sliceAll w150D6Packet0504Packet.geometry.vertices (fastVertexTest w150D6Packet0504Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices04 : sliceAll w150D6Packet0504Packet.geometry.vertices (fastVertexTest w150D6Packet0504Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices05 : sliceAll w150D6Packet0504Packet.geometry.vertices (fastVertexTest w150D6Packet0504Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices06 : sliceAll w150D6Packet0504Packet.geometry.vertices (fastVertexTest w150D6Packet0504Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices_all : sliceLedger w150D6Packet0504Packet.geometry.vertices (fastVertexTest w150D6Packet0504Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0504_vertices01, w150D6Packet0504_vertices02, w150D6Packet0504_vertices03, w150D6Packet0504_vertices04, w150D6Packet0504_vertices05, w150D6Packet0504_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_vertices_all_standard : sliceLedger w150D6Packet0504Packet.geometry.vertices (w150D6Packet0504Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0504_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes01 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes02 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes03 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes04 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes05 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes06 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes07 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes08 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes09 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes10 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes11 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes12 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes13 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes14 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes15 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes16 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes17 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes18 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes19 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes20 : sliceAll (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0504_volumes_all : sliceLedger (List.finRange w150D6Packet0504Packet.masses.length) (w150D6Packet0504Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0504_volumes01, w150D6Packet0504_volumes02, w150D6Packet0504_volumes03, w150D6Packet0504_volumes04, w150D6Packet0504_volumes05, w150D6Packet0504_volumes06, w150D6Packet0504_volumes07, w150D6Packet0504_volumes08, w150D6Packet0504_volumes09, w150D6Packet0504_volumes10, w150D6Packet0504_volumes11, w150D6Packet0504_volumes12, w150D6Packet0504_volumes13, w150D6Packet0504_volumes14, w150D6Packet0504_volumes15, w150D6Packet0504_volumes16, w150D6Packet0504_volumes17, w150D6Packet0504_volumes18, w150D6Packet0504_volumes19, w150D6Packet0504_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs01 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs02 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs03 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs04 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs05 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs06 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs07 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs08 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs09 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs10 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs11 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs12 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs13 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs14 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs15 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs16 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 60 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs17 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 64 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs18 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 68 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs19 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 72 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs20 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 76 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs21 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 80 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs22 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 84 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs23 : sliceAll (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 88 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_pairs_all : sliceLedger (List.range w150D6Packet0505Packet.geometry.faces.length) w150D6Packet0505Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0505_pairs01, w150D6Packet0505_pairs02, w150D6Packet0505_pairs03, w150D6Packet0505_pairs04, w150D6Packet0505_pairs05, w150D6Packet0505_pairs06, w150D6Packet0505_pairs07, w150D6Packet0505_pairs08, w150D6Packet0505_pairs09, w150D6Packet0505_pairs10, w150D6Packet0505_pairs11, w150D6Packet0505_pairs12, w150D6Packet0505_pairs13, w150D6Packet0505_pairs14, w150D6Packet0505_pairs15, w150D6Packet0505_pairs16, w150D6Packet0505_pairs17, w150D6Packet0505_pairs18, w150D6Packet0505_pairs19, w150D6Packet0505_pairs20, w150D6Packet0505_pairs21, w150D6Packet0505_pairs22, w150D6Packet0505_pairs23] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes01 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes02 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes03 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes04 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes05 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes06 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes07 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes08 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes09 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes10 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes11 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes12 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes13 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes14 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes15 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes16 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes17 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes18 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes19 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes20 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes21 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes22 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes23 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes24 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes25 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes26 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes27 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 78 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes28 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 81 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes29 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 84 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes30 : sliceAll w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 87 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_planes_all : sliceLedger w150D6Packet0505Packet.geometry.planes (fun G => G.check w150D6Packet0505Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0505_planes01, w150D6Packet0505_planes02, w150D6Packet0505_planes03, w150D6Packet0505_planes04, w150D6Packet0505_planes05, w150D6Packet0505_planes06, w150D6Packet0505_planes07, w150D6Packet0505_planes08, w150D6Packet0505_planes09, w150D6Packet0505_planes10, w150D6Packet0505_planes11, w150D6Packet0505_planes12, w150D6Packet0505_planes13, w150D6Packet0505_planes14, w150D6Packet0505_planes15, w150D6Packet0505_planes16, w150D6Packet0505_planes17, w150D6Packet0505_planes18, w150D6Packet0505_planes19, w150D6Packet0505_planes20, w150D6Packet0505_planes21, w150D6Packet0505_planes22, w150D6Packet0505_planes23, w150D6Packet0505_planes24, w150D6Packet0505_planes25, w150D6Packet0505_planes26, w150D6Packet0505_planes27, w150D6Packet0505_planes28, w150D6Packet0505_planes29, w150D6Packet0505_planes30] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_misc : w150D6Packet0505Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices01 : sliceAll w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices02 : sliceAll w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices03 : sliceAll w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices04 : sliceAll w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices05 : sliceAll w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices06 : sliceAll w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices07 : sliceAll w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices_all : sliceLedger w150D6Packet0505Packet.geometry.vertices (fastVertexTest w150D6Packet0505Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0505_vertices01, w150D6Packet0505_vertices02, w150D6Packet0505_vertices03, w150D6Packet0505_vertices04, w150D6Packet0505_vertices05, w150D6Packet0505_vertices06, w150D6Packet0505_vertices07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_vertices_all_standard : sliceLedger w150D6Packet0505Packet.geometry.vertices (w150D6Packet0505Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0505_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes01 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes02 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes03 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes04 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes05 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes06 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes07 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes08 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes09 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes10 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes11 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes12 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes13 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes14 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes15 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes16 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes17 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes18 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes19 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes20 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes21 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes22 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes23 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes24 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes25 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes26 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes27 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 78 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes28 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 81 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes29 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 84 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes30 : sliceAll (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 87 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0505_volumes_all : sliceLedger (List.finRange w150D6Packet0505Packet.masses.length) (w150D6Packet0505Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0505_volumes01, w150D6Packet0505_volumes02, w150D6Packet0505_volumes03, w150D6Packet0505_volumes04, w150D6Packet0505_volumes05, w150D6Packet0505_volumes06, w150D6Packet0505_volumes07, w150D6Packet0505_volumes08, w150D6Packet0505_volumes09, w150D6Packet0505_volumes10, w150D6Packet0505_volumes11, w150D6Packet0505_volumes12, w150D6Packet0505_volumes13, w150D6Packet0505_volumes14, w150D6Packet0505_volumes15, w150D6Packet0505_volumes16, w150D6Packet0505_volumes17, w150D6Packet0505_volumes18, w150D6Packet0505_volumes19, w150D6Packet0505_volumes20, w150D6Packet0505_volumes21, w150D6Packet0505_volumes22, w150D6Packet0505_volumes23, w150D6Packet0505_volumes24, w150D6Packet0505_volumes25, w150D6Packet0505_volumes26, w150D6Packet0505_volumes27, w150D6Packet0505_volumes28, w150D6Packet0505_volumes29, w150D6Packet0505_volumes30] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs01 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs02 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs03 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs04 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs05 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs06 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs07 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs08 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs09 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs10 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs11 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs12 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs13 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs14 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs15 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs16 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 60 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs17 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 64 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs18 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 68 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs19 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 72 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs20 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 76 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs21 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 80 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs22 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 84 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs23 : sliceAll (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 88 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_pairs_all : sliceLedger (List.range w150D6Packet0508Packet.geometry.faces.length) w150D6Packet0508Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0508_pairs01, w150D6Packet0508_pairs02, w150D6Packet0508_pairs03, w150D6Packet0508_pairs04, w150D6Packet0508_pairs05, w150D6Packet0508_pairs06, w150D6Packet0508_pairs07, w150D6Packet0508_pairs08, w150D6Packet0508_pairs09, w150D6Packet0508_pairs10, w150D6Packet0508_pairs11, w150D6Packet0508_pairs12, w150D6Packet0508_pairs13, w150D6Packet0508_pairs14, w150D6Packet0508_pairs15, w150D6Packet0508_pairs16, w150D6Packet0508_pairs17, w150D6Packet0508_pairs18, w150D6Packet0508_pairs19, w150D6Packet0508_pairs20, w150D6Packet0508_pairs21, w150D6Packet0508_pairs22, w150D6Packet0508_pairs23] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes01 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes02 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes03 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes04 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes05 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes06 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes07 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes08 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes09 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes10 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes11 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes12 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes13 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes14 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes15 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes16 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes17 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes18 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes19 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes20 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes21 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes22 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes23 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes24 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes25 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes26 : sliceAll w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 75 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_planes_all : sliceLedger w150D6Packet0508Packet.geometry.planes (fun G => G.check w150D6Packet0508Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0508_planes01, w150D6Packet0508_planes02, w150D6Packet0508_planes03, w150D6Packet0508_planes04, w150D6Packet0508_planes05, w150D6Packet0508_planes06, w150D6Packet0508_planes07, w150D6Packet0508_planes08, w150D6Packet0508_planes09, w150D6Packet0508_planes10, w150D6Packet0508_planes11, w150D6Packet0508_planes12, w150D6Packet0508_planes13, w150D6Packet0508_planes14, w150D6Packet0508_planes15, w150D6Packet0508_planes16, w150D6Packet0508_planes17, w150D6Packet0508_planes18, w150D6Packet0508_planes19, w150D6Packet0508_planes20, w150D6Packet0508_planes21, w150D6Packet0508_planes22, w150D6Packet0508_planes23, w150D6Packet0508_planes24, w150D6Packet0508_planes25, w150D6Packet0508_planes26] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_misc : w150D6Packet0508Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices01 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices02 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices03 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices04 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices05 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices06 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices07 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices08 : sliceAll w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices_all : sliceLedger w150D6Packet0508Packet.geometry.vertices (fastVertexTest w150D6Packet0508Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0508_vertices01, w150D6Packet0508_vertices02, w150D6Packet0508_vertices03, w150D6Packet0508_vertices04, w150D6Packet0508_vertices05, w150D6Packet0508_vertices06, w150D6Packet0508_vertices07, w150D6Packet0508_vertices08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_vertices_all_standard : sliceLedger w150D6Packet0508Packet.geometry.vertices (w150D6Packet0508Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0508_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes01 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes02 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes03 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes04 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes05 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes06 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes07 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes08 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes09 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes10 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes11 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes12 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes13 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes14 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes15 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes16 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes17 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes18 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes19 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes20 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes21 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes22 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes23 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes24 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes25 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes26 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes27 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 78 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes28 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 81 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes29 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 84 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes30 : sliceAll (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 87 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0508_volumes_all : sliceLedger (List.finRange w150D6Packet0508Packet.masses.length) (w150D6Packet0508Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0508_volumes01, w150D6Packet0508_volumes02, w150D6Packet0508_volumes03, w150D6Packet0508_volumes04, w150D6Packet0508_volumes05, w150D6Packet0508_volumes06, w150D6Packet0508_volumes07, w150D6Packet0508_volumes08, w150D6Packet0508_volumes09, w150D6Packet0508_volumes10, w150D6Packet0508_volumes11, w150D6Packet0508_volumes12, w150D6Packet0508_volumes13, w150D6Packet0508_volumes14, w150D6Packet0508_volumes15, w150D6Packet0508_volumes16, w150D6Packet0508_volumes17, w150D6Packet0508_volumes18, w150D6Packet0508_volumes19, w150D6Packet0508_volumes20, w150D6Packet0508_volumes21, w150D6Packet0508_volumes22, w150D6Packet0508_volumes23, w150D6Packet0508_volumes24, w150D6Packet0508_volumes25, w150D6Packet0508_volumes26, w150D6Packet0508_volumes27, w150D6Packet0508_volumes28, w150D6Packet0508_volumes29, w150D6Packet0508_volumes30] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs01 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs02 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs03 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs04 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs05 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs06 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs07 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs08 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs09 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs10 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs11 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs12 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs13 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs14 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs15 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs16 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 60 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs17 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 64 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs18 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 68 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs19 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 72 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs20 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 76 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs21 : sliceAll (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 80 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_pairs_all : sliceLedger (List.range w150D6Packet0511Packet.geometry.faces.length) w150D6Packet0511Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0511_pairs01, w150D6Packet0511_pairs02, w150D6Packet0511_pairs03, w150D6Packet0511_pairs04, w150D6Packet0511_pairs05, w150D6Packet0511_pairs06, w150D6Packet0511_pairs07, w150D6Packet0511_pairs08, w150D6Packet0511_pairs09, w150D6Packet0511_pairs10, w150D6Packet0511_pairs11, w150D6Packet0511_pairs12, w150D6Packet0511_pairs13, w150D6Packet0511_pairs14, w150D6Packet0511_pairs15, w150D6Packet0511_pairs16, w150D6Packet0511_pairs17, w150D6Packet0511_pairs18, w150D6Packet0511_pairs19, w150D6Packet0511_pairs20, w150D6Packet0511_pairs21] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes01 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes02 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes03 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes04 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes05 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes06 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes07 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes08 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes09 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes10 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes11 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes12 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes13 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes14 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes15 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes16 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes17 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes18 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes19 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes20 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes21 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes22 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes23 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes24 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes25 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes26 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes27 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 78 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes28 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 81 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes29 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 84 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes30 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 87 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes31 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 90 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes32 : sliceAll w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 93 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_planes_all : sliceLedger w150D6Packet0511Packet.geometry.planes (fun G => G.check w150D6Packet0511Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0511_planes01, w150D6Packet0511_planes02, w150D6Packet0511_planes03, w150D6Packet0511_planes04, w150D6Packet0511_planes05, w150D6Packet0511_planes06, w150D6Packet0511_planes07, w150D6Packet0511_planes08, w150D6Packet0511_planes09, w150D6Packet0511_planes10, w150D6Packet0511_planes11, w150D6Packet0511_planes12, w150D6Packet0511_planes13, w150D6Packet0511_planes14, w150D6Packet0511_planes15, w150D6Packet0511_planes16, w150D6Packet0511_planes17, w150D6Packet0511_planes18, w150D6Packet0511_planes19, w150D6Packet0511_planes20, w150D6Packet0511_planes21, w150D6Packet0511_planes22, w150D6Packet0511_planes23, w150D6Packet0511_planes24, w150D6Packet0511_planes25, w150D6Packet0511_planes26, w150D6Packet0511_planes27, w150D6Packet0511_planes28, w150D6Packet0511_planes29, w150D6Packet0511_planes30, w150D6Packet0511_planes31, w150D6Packet0511_planes32] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_misc : w150D6Packet0511Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices01 : sliceAll w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices02 : sliceAll w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices03 : sliceAll w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices04 : sliceAll w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices05 : sliceAll w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices06 : sliceAll w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices07 : sliceAll w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices_all : sliceLedger w150D6Packet0511Packet.geometry.vertices (fastVertexTest w150D6Packet0511Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0511_vertices01, w150D6Packet0511_vertices02, w150D6Packet0511_vertices03, w150D6Packet0511_vertices04, w150D6Packet0511_vertices05, w150D6Packet0511_vertices06, w150D6Packet0511_vertices07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_vertices_all_standard : sliceLedger w150D6Packet0511Packet.geometry.vertices (w150D6Packet0511Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0511_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes01 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes02 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes03 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes04 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes05 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes06 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes07 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes08 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes09 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes10 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes11 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes12 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes13 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes14 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes15 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes16 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes17 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes18 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes19 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes20 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes21 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes22 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes23 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes24 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes25 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes26 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes27 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 78 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes28 : sliceAll (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 81 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0511_volumes_all : sliceLedger (List.finRange w150D6Packet0511Packet.masses.length) (w150D6Packet0511Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0511_volumes01, w150D6Packet0511_volumes02, w150D6Packet0511_volumes03, w150D6Packet0511_volumes04, w150D6Packet0511_volumes05, w150D6Packet0511_volumes06, w150D6Packet0511_volumes07, w150D6Packet0511_volumes08, w150D6Packet0511_volumes09, w150D6Packet0511_volumes10, w150D6Packet0511_volumes11, w150D6Packet0511_volumes12, w150D6Packet0511_volumes13, w150D6Packet0511_volumes14, w150D6Packet0511_volumes15, w150D6Packet0511_volumes16, w150D6Packet0511_volumes17, w150D6Packet0511_volumes18, w150D6Packet0511_volumes19, w150D6Packet0511_volumes20, w150D6Packet0511_volumes21, w150D6Packet0511_volumes22, w150D6Packet0511_volumes23, w150D6Packet0511_volumes24, w150D6Packet0511_volumes25, w150D6Packet0511_volumes26, w150D6Packet0511_volumes27, w150D6Packet0511_volumes28] <;> decide

end Goldbach.DS7.Finite
