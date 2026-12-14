import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data048
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data049

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data093 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs01 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs02 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs03 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs04 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs05 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs06 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs07 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs08 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs09 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs10 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs11 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs12 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs13 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs14 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs15 : sliceAll (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_pairs_all : sliceLedger (List.range w150D6Packet0042Packet.geometry.faces.length) w150D6Packet0042Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0042_pairs01, w150D6Packet0042_pairs02, w150D6Packet0042_pairs03, w150D6Packet0042_pairs04, w150D6Packet0042_pairs05, w150D6Packet0042_pairs06, w150D6Packet0042_pairs07, w150D6Packet0042_pairs08, w150D6Packet0042_pairs09, w150D6Packet0042_pairs10, w150D6Packet0042_pairs11, w150D6Packet0042_pairs12, w150D6Packet0042_pairs13, w150D6Packet0042_pairs14, w150D6Packet0042_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes01 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes02 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes03 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes04 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes05 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes06 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes07 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes08 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes09 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes10 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes11 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes12 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes13 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes14 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes15 : sliceAll w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 42 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_planes_all : sliceLedger w150D6Packet0042Packet.geometry.planes (fun G => G.check w150D6Packet0042Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0042_planes01, w150D6Packet0042_planes02, w150D6Packet0042_planes03, w150D6Packet0042_planes04, w150D6Packet0042_planes05, w150D6Packet0042_planes06, w150D6Packet0042_planes07, w150D6Packet0042_planes08, w150D6Packet0042_planes09, w150D6Packet0042_planes10, w150D6Packet0042_planes11, w150D6Packet0042_planes12, w150D6Packet0042_planes13, w150D6Packet0042_planes14, w150D6Packet0042_planes15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_misc : w150D6Packet0042Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices01 : sliceAll w150D6Packet0042Packet.geometry.vertices (fastVertexTest w150D6Packet0042Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices02 : sliceAll w150D6Packet0042Packet.geometry.vertices (fastVertexTest w150D6Packet0042Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices03 : sliceAll w150D6Packet0042Packet.geometry.vertices (fastVertexTest w150D6Packet0042Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices04 : sliceAll w150D6Packet0042Packet.geometry.vertices (fastVertexTest w150D6Packet0042Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices05 : sliceAll w150D6Packet0042Packet.geometry.vertices (fastVertexTest w150D6Packet0042Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices06 : sliceAll w150D6Packet0042Packet.geometry.vertices (fastVertexTest w150D6Packet0042Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices_all : sliceLedger w150D6Packet0042Packet.geometry.vertices (fastVertexTest w150D6Packet0042Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0042_vertices01, w150D6Packet0042_vertices02, w150D6Packet0042_vertices03, w150D6Packet0042_vertices04, w150D6Packet0042_vertices05, w150D6Packet0042_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_vertices_all_standard : sliceLedger w150D6Packet0042Packet.geometry.vertices (w150D6Packet0042Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0042_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes01 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes02 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes03 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes04 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes05 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes06 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes07 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes08 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes09 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes10 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes11 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes12 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes13 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes14 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes15 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes16 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes17 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes18 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes19 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes20 : sliceAll (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0042_volumes_all : sliceLedger (List.finRange w150D6Packet0042Packet.masses.length) (w150D6Packet0042Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0042_volumes01, w150D6Packet0042_volumes02, w150D6Packet0042_volumes03, w150D6Packet0042_volumes04, w150D6Packet0042_volumes05, w150D6Packet0042_volumes06, w150D6Packet0042_volumes07, w150D6Packet0042_volumes08, w150D6Packet0042_volumes09, w150D6Packet0042_volumes10, w150D6Packet0042_volumes11, w150D6Packet0042_volumes12, w150D6Packet0042_volumes13, w150D6Packet0042_volumes14, w150D6Packet0042_volumes15, w150D6Packet0042_volumes16, w150D6Packet0042_volumes17, w150D6Packet0042_volumes18, w150D6Packet0042_volumes19, w150D6Packet0042_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs01 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs02 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs03 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs04 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs05 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs06 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs07 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs08 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs09 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs10 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs11 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs12 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs13 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs14 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs15 : sliceAll (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_pairs_all : sliceLedger (List.range w150D6Packet0047Packet.geometry.faces.length) w150D6Packet0047Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0047_pairs01, w150D6Packet0047_pairs02, w150D6Packet0047_pairs03, w150D6Packet0047_pairs04, w150D6Packet0047_pairs05, w150D6Packet0047_pairs06, w150D6Packet0047_pairs07, w150D6Packet0047_pairs08, w150D6Packet0047_pairs09, w150D6Packet0047_pairs10, w150D6Packet0047_pairs11, w150D6Packet0047_pairs12, w150D6Packet0047_pairs13, w150D6Packet0047_pairs14, w150D6Packet0047_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes01 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes02 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes03 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes04 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes05 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes06 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes07 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes08 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes09 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes10 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes11 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes12 : sliceAll w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_planes_all : sliceLedger w150D6Packet0047Packet.geometry.planes (fun G => G.check w150D6Packet0047Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0047_planes01, w150D6Packet0047_planes02, w150D6Packet0047_planes03, w150D6Packet0047_planes04, w150D6Packet0047_planes05, w150D6Packet0047_planes06, w150D6Packet0047_planes07, w150D6Packet0047_planes08, w150D6Packet0047_planes09, w150D6Packet0047_planes10, w150D6Packet0047_planes11, w150D6Packet0047_planes12] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_misc : w150D6Packet0047Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices01 : sliceAll w150D6Packet0047Packet.geometry.vertices (fastVertexTest w150D6Packet0047Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices02 : sliceAll w150D6Packet0047Packet.geometry.vertices (fastVertexTest w150D6Packet0047Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices03 : sliceAll w150D6Packet0047Packet.geometry.vertices (fastVertexTest w150D6Packet0047Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices04 : sliceAll w150D6Packet0047Packet.geometry.vertices (fastVertexTest w150D6Packet0047Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices05 : sliceAll w150D6Packet0047Packet.geometry.vertices (fastVertexTest w150D6Packet0047Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices06 : sliceAll w150D6Packet0047Packet.geometry.vertices (fastVertexTest w150D6Packet0047Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices_all : sliceLedger w150D6Packet0047Packet.geometry.vertices (fastVertexTest w150D6Packet0047Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0047_vertices01, w150D6Packet0047_vertices02, w150D6Packet0047_vertices03, w150D6Packet0047_vertices04, w150D6Packet0047_vertices05, w150D6Packet0047_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_vertices_all_standard : sliceLedger w150D6Packet0047Packet.geometry.vertices (w150D6Packet0047Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0047_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes01 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes02 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes03 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes04 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes05 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes06 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes07 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes08 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes09 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes10 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes11 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes12 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes13 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes14 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes15 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes16 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes17 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes18 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes19 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes20 : sliceAll (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0047_volumes_all : sliceLedger (List.finRange w150D6Packet0047Packet.masses.length) (w150D6Packet0047Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0047_volumes01, w150D6Packet0047_volumes02, w150D6Packet0047_volumes03, w150D6Packet0047_volumes04, w150D6Packet0047_volumes05, w150D6Packet0047_volumes06, w150D6Packet0047_volumes07, w150D6Packet0047_volumes08, w150D6Packet0047_volumes09, w150D6Packet0047_volumes10, w150D6Packet0047_volumes11, w150D6Packet0047_volumes12, w150D6Packet0047_volumes13, w150D6Packet0047_volumes14, w150D6Packet0047_volumes15, w150D6Packet0047_volumes16, w150D6Packet0047_volumes17, w150D6Packet0047_volumes18, w150D6Packet0047_volumes19, w150D6Packet0047_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs01 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs02 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs03 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs04 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs05 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs06 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs07 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs08 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs09 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs10 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs11 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs12 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs13 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs14 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs15 : sliceAll (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_pairs_all : sliceLedger (List.range w150D6Packet0049Packet.geometry.faces.length) w150D6Packet0049Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0049_pairs01, w150D6Packet0049_pairs02, w150D6Packet0049_pairs03, w150D6Packet0049_pairs04, w150D6Packet0049_pairs05, w150D6Packet0049_pairs06, w150D6Packet0049_pairs07, w150D6Packet0049_pairs08, w150D6Packet0049_pairs09, w150D6Packet0049_pairs10, w150D6Packet0049_pairs11, w150D6Packet0049_pairs12, w150D6Packet0049_pairs13, w150D6Packet0049_pairs14, w150D6Packet0049_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes01 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes02 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes03 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes04 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes05 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes06 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes07 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes08 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes09 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes10 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes11 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes12 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes13 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes14 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes15 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes16 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes17 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes18 : sliceAll w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 51 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_planes_all : sliceLedger w150D6Packet0049Packet.geometry.planes (fun G => G.check w150D6Packet0049Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0049_planes01, w150D6Packet0049_planes02, w150D6Packet0049_planes03, w150D6Packet0049_planes04, w150D6Packet0049_planes05, w150D6Packet0049_planes06, w150D6Packet0049_planes07, w150D6Packet0049_planes08, w150D6Packet0049_planes09, w150D6Packet0049_planes10, w150D6Packet0049_planes11, w150D6Packet0049_planes12, w150D6Packet0049_planes13, w150D6Packet0049_planes14, w150D6Packet0049_planes15, w150D6Packet0049_planes16, w150D6Packet0049_planes17, w150D6Packet0049_planes18] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_misc : w150D6Packet0049Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices01 : sliceAll w150D6Packet0049Packet.geometry.vertices (fastVertexTest w150D6Packet0049Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices02 : sliceAll w150D6Packet0049Packet.geometry.vertices (fastVertexTest w150D6Packet0049Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices03 : sliceAll w150D6Packet0049Packet.geometry.vertices (fastVertexTest w150D6Packet0049Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices04 : sliceAll w150D6Packet0049Packet.geometry.vertices (fastVertexTest w150D6Packet0049Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices05 : sliceAll w150D6Packet0049Packet.geometry.vertices (fastVertexTest w150D6Packet0049Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices06 : sliceAll w150D6Packet0049Packet.geometry.vertices (fastVertexTest w150D6Packet0049Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices_all : sliceLedger w150D6Packet0049Packet.geometry.vertices (fastVertexTest w150D6Packet0049Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0049_vertices01, w150D6Packet0049_vertices02, w150D6Packet0049_vertices03, w150D6Packet0049_vertices04, w150D6Packet0049_vertices05, w150D6Packet0049_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_vertices_all_standard : sliceLedger w150D6Packet0049Packet.geometry.vertices (w150D6Packet0049Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0049_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes01 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes02 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes03 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes04 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes05 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes06 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes07 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes08 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes09 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes10 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes11 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes12 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes13 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes14 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes15 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes16 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes17 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes18 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes19 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes20 : sliceAll (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0049_volumes_all : sliceLedger (List.finRange w150D6Packet0049Packet.masses.length) (w150D6Packet0049Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0049_volumes01, w150D6Packet0049_volumes02, w150D6Packet0049_volumes03, w150D6Packet0049_volumes04, w150D6Packet0049_volumes05, w150D6Packet0049_volumes06, w150D6Packet0049_volumes07, w150D6Packet0049_volumes08, w150D6Packet0049_volumes09, w150D6Packet0049_volumes10, w150D6Packet0049_volumes11, w150D6Packet0049_volumes12, w150D6Packet0049_volumes13, w150D6Packet0049_volumes14, w150D6Packet0049_volumes15, w150D6Packet0049_volumes16, w150D6Packet0049_volumes17, w150D6Packet0049_volumes18, w150D6Packet0049_volumes19, w150D6Packet0049_volumes20] <;> decide

end Goldbach.DS7.Finite
