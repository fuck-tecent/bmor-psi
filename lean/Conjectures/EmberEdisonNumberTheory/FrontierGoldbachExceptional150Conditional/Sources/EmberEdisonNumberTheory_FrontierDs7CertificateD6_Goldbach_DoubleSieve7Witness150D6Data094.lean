import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data052

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data094 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs01 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs02 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs03 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs04 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs05 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs06 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs07 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs08 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs09 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs10 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs11 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs12 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs13 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs14 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs15 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs16 : sliceAll (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 60 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_pairs_all : sliceLedger (List.range w150D6Packet0085Packet.geometry.faces.length) w150D6Packet0085Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0085_pairs01, w150D6Packet0085_pairs02, w150D6Packet0085_pairs03, w150D6Packet0085_pairs04, w150D6Packet0085_pairs05, w150D6Packet0085_pairs06, w150D6Packet0085_pairs07, w150D6Packet0085_pairs08, w150D6Packet0085_pairs09, w150D6Packet0085_pairs10, w150D6Packet0085_pairs11, w150D6Packet0085_pairs12, w150D6Packet0085_pairs13, w150D6Packet0085_pairs14, w150D6Packet0085_pairs15, w150D6Packet0085_pairs16] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes01 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes02 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes03 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes04 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes05 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes06 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes07 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes08 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes09 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes10 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes11 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes12 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes13 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes14 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes15 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes16 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes17 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes18 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes19 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes20 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes21 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes22 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes23 : sliceAll w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 66 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_planes_all : sliceLedger w150D6Packet0085Packet.geometry.planes (fun G => G.check w150D6Packet0085Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0085_planes01, w150D6Packet0085_planes02, w150D6Packet0085_planes03, w150D6Packet0085_planes04, w150D6Packet0085_planes05, w150D6Packet0085_planes06, w150D6Packet0085_planes07, w150D6Packet0085_planes08, w150D6Packet0085_planes09, w150D6Packet0085_planes10, w150D6Packet0085_planes11, w150D6Packet0085_planes12, w150D6Packet0085_planes13, w150D6Packet0085_planes14, w150D6Packet0085_planes15, w150D6Packet0085_planes16, w150D6Packet0085_planes17, w150D6Packet0085_planes18, w150D6Packet0085_planes19, w150D6Packet0085_planes20, w150D6Packet0085_planes21, w150D6Packet0085_planes22, w150D6Packet0085_planes23] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_misc : w150D6Packet0085Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices01 : sliceAll w150D6Packet0085Packet.geometry.vertices (fastVertexTest w150D6Packet0085Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices02 : sliceAll w150D6Packet0085Packet.geometry.vertices (fastVertexTest w150D6Packet0085Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices03 : sliceAll w150D6Packet0085Packet.geometry.vertices (fastVertexTest w150D6Packet0085Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices04 : sliceAll w150D6Packet0085Packet.geometry.vertices (fastVertexTest w150D6Packet0085Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices05 : sliceAll w150D6Packet0085Packet.geometry.vertices (fastVertexTest w150D6Packet0085Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices06 : sliceAll w150D6Packet0085Packet.geometry.vertices (fastVertexTest w150D6Packet0085Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices_all : sliceLedger w150D6Packet0085Packet.geometry.vertices (fastVertexTest w150D6Packet0085Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0085_vertices01, w150D6Packet0085_vertices02, w150D6Packet0085_vertices03, w150D6Packet0085_vertices04, w150D6Packet0085_vertices05, w150D6Packet0085_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_vertices_all_standard : sliceLedger w150D6Packet0085Packet.geometry.vertices (w150D6Packet0085Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0085_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes01 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes02 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes03 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes04 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes05 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes06 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes07 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes08 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes09 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes10 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes11 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes12 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes13 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes14 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes15 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes16 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes17 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes18 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes19 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes20 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes21 : sliceAll (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 60 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0085_volumes_all : sliceLedger (List.finRange w150D6Packet0085Packet.masses.length) (w150D6Packet0085Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0085_volumes01, w150D6Packet0085_volumes02, w150D6Packet0085_volumes03, w150D6Packet0085_volumes04, w150D6Packet0085_volumes05, w150D6Packet0085_volumes06, w150D6Packet0085_volumes07, w150D6Packet0085_volumes08, w150D6Packet0085_volumes09, w150D6Packet0085_volumes10, w150D6Packet0085_volumes11, w150D6Packet0085_volumes12, w150D6Packet0085_volumes13, w150D6Packet0085_volumes14, w150D6Packet0085_volumes15, w150D6Packet0085_volumes16, w150D6Packet0085_volumes17, w150D6Packet0085_volumes18, w150D6Packet0085_volumes19, w150D6Packet0085_volumes20, w150D6Packet0085_volumes21] <;> decide

end Goldbach.DS7.Finite
