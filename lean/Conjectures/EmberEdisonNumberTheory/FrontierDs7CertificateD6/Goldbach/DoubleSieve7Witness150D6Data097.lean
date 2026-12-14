import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data072
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data073
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data074
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data075
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data077

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data097 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs01 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs02 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs03 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs04 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs05 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs06 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs07 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs08 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs09 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs10 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs11 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs12 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs13 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs14 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs15 : sliceAll (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_pairs_all : sliceLedger (List.range w150D6Packet0322Packet.geometry.faces.length) w150D6Packet0322Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0322_pairs01, w150D6Packet0322_pairs02, w150D6Packet0322_pairs03, w150D6Packet0322_pairs04, w150D6Packet0322_pairs05, w150D6Packet0322_pairs06, w150D6Packet0322_pairs07, w150D6Packet0322_pairs08, w150D6Packet0322_pairs09, w150D6Packet0322_pairs10, w150D6Packet0322_pairs11, w150D6Packet0322_pairs12, w150D6Packet0322_pairs13, w150D6Packet0322_pairs14, w150D6Packet0322_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes01 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes02 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes03 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes04 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes05 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes06 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes07 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes08 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes09 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes10 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes11 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes12 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes13 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes14 : sliceAll w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 39 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_planes_all : sliceLedger w150D6Packet0322Packet.geometry.planes (fun G => G.check w150D6Packet0322Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0322_planes01, w150D6Packet0322_planes02, w150D6Packet0322_planes03, w150D6Packet0322_planes04, w150D6Packet0322_planes05, w150D6Packet0322_planes06, w150D6Packet0322_planes07, w150D6Packet0322_planes08, w150D6Packet0322_planes09, w150D6Packet0322_planes10, w150D6Packet0322_planes11, w150D6Packet0322_planes12, w150D6Packet0322_planes13, w150D6Packet0322_planes14] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_misc : w150D6Packet0322Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices01 : sliceAll w150D6Packet0322Packet.geometry.vertices (fastVertexTest w150D6Packet0322Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices02 : sliceAll w150D6Packet0322Packet.geometry.vertices (fastVertexTest w150D6Packet0322Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices03 : sliceAll w150D6Packet0322Packet.geometry.vertices (fastVertexTest w150D6Packet0322Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices04 : sliceAll w150D6Packet0322Packet.geometry.vertices (fastVertexTest w150D6Packet0322Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices05 : sliceAll w150D6Packet0322Packet.geometry.vertices (fastVertexTest w150D6Packet0322Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices06 : sliceAll w150D6Packet0322Packet.geometry.vertices (fastVertexTest w150D6Packet0322Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices_all : sliceLedger w150D6Packet0322Packet.geometry.vertices (fastVertexTest w150D6Packet0322Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0322_vertices01, w150D6Packet0322_vertices02, w150D6Packet0322_vertices03, w150D6Packet0322_vertices04, w150D6Packet0322_vertices05, w150D6Packet0322_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_vertices_all_standard : sliceLedger w150D6Packet0322Packet.geometry.vertices (w150D6Packet0322Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0322_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes01 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes02 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes03 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes04 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes05 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes06 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes07 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes08 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes09 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes10 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes11 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes12 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes13 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes14 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes15 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes16 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes17 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes18 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes19 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes20 : sliceAll (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0322_volumes_all : sliceLedger (List.finRange w150D6Packet0322Packet.masses.length) (w150D6Packet0322Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0322_volumes01, w150D6Packet0322_volumes02, w150D6Packet0322_volumes03, w150D6Packet0322_volumes04, w150D6Packet0322_volumes05, w150D6Packet0322_volumes06, w150D6Packet0322_volumes07, w150D6Packet0322_volumes08, w150D6Packet0322_volumes09, w150D6Packet0322_volumes10, w150D6Packet0322_volumes11, w150D6Packet0322_volumes12, w150D6Packet0322_volumes13, w150D6Packet0322_volumes14, w150D6Packet0322_volumes15, w150D6Packet0322_volumes16, w150D6Packet0322_volumes17, w150D6Packet0322_volumes18, w150D6Packet0322_volumes19, w150D6Packet0322_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs01 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs02 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs03 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs04 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs05 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs06 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs07 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs08 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs09 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs10 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs11 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs12 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs13 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs14 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs15 : sliceAll (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_pairs_all : sliceLedger (List.range w150D6Packet0333Packet.geometry.faces.length) w150D6Packet0333Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0333_pairs01, w150D6Packet0333_pairs02, w150D6Packet0333_pairs03, w150D6Packet0333_pairs04, w150D6Packet0333_pairs05, w150D6Packet0333_pairs06, w150D6Packet0333_pairs07, w150D6Packet0333_pairs08, w150D6Packet0333_pairs09, w150D6Packet0333_pairs10, w150D6Packet0333_pairs11, w150D6Packet0333_pairs12, w150D6Packet0333_pairs13, w150D6Packet0333_pairs14, w150D6Packet0333_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes01 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes02 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes03 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes04 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes05 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes06 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes07 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes08 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes09 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes10 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes11 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes12 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes13 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes14 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes15 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes16 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes17 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes18 : sliceAll w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 51 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_planes_all : sliceLedger w150D6Packet0333Packet.geometry.planes (fun G => G.check w150D6Packet0333Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0333_planes01, w150D6Packet0333_planes02, w150D6Packet0333_planes03, w150D6Packet0333_planes04, w150D6Packet0333_planes05, w150D6Packet0333_planes06, w150D6Packet0333_planes07, w150D6Packet0333_planes08, w150D6Packet0333_planes09, w150D6Packet0333_planes10, w150D6Packet0333_planes11, w150D6Packet0333_planes12, w150D6Packet0333_planes13, w150D6Packet0333_planes14, w150D6Packet0333_planes15, w150D6Packet0333_planes16, w150D6Packet0333_planes17, w150D6Packet0333_planes18] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_misc : w150D6Packet0333Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices01 : sliceAll w150D6Packet0333Packet.geometry.vertices (fastVertexTest w150D6Packet0333Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices02 : sliceAll w150D6Packet0333Packet.geometry.vertices (fastVertexTest w150D6Packet0333Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices03 : sliceAll w150D6Packet0333Packet.geometry.vertices (fastVertexTest w150D6Packet0333Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices04 : sliceAll w150D6Packet0333Packet.geometry.vertices (fastVertexTest w150D6Packet0333Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices05 : sliceAll w150D6Packet0333Packet.geometry.vertices (fastVertexTest w150D6Packet0333Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices06 : sliceAll w150D6Packet0333Packet.geometry.vertices (fastVertexTest w150D6Packet0333Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices_all : sliceLedger w150D6Packet0333Packet.geometry.vertices (fastVertexTest w150D6Packet0333Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0333_vertices01, w150D6Packet0333_vertices02, w150D6Packet0333_vertices03, w150D6Packet0333_vertices04, w150D6Packet0333_vertices05, w150D6Packet0333_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_vertices_all_standard : sliceLedger w150D6Packet0333Packet.geometry.vertices (w150D6Packet0333Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0333_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes01 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes02 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes03 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes04 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes05 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes06 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes07 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes08 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes09 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes10 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes11 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes12 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes13 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes14 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes15 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes16 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes17 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes18 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes19 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes20 : sliceAll (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0333_volumes_all : sliceLedger (List.finRange w150D6Packet0333Packet.masses.length) (w150D6Packet0333Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0333_volumes01, w150D6Packet0333_volumes02, w150D6Packet0333_volumes03, w150D6Packet0333_volumes04, w150D6Packet0333_volumes05, w150D6Packet0333_volumes06, w150D6Packet0333_volumes07, w150D6Packet0333_volumes08, w150D6Packet0333_volumes09, w150D6Packet0333_volumes10, w150D6Packet0333_volumes11, w150D6Packet0333_volumes12, w150D6Packet0333_volumes13, w150D6Packet0333_volumes14, w150D6Packet0333_volumes15, w150D6Packet0333_volumes16, w150D6Packet0333_volumes17, w150D6Packet0333_volumes18, w150D6Packet0333_volumes19, w150D6Packet0333_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs01 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs02 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs03 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs04 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs05 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs06 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs07 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs08 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs09 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs10 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs11 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs12 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs13 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs14 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs15 : sliceAll (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_pairs_all : sliceLedger (List.range w150D6Packet0335Packet.geometry.faces.length) w150D6Packet0335Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0335_pairs01, w150D6Packet0335_pairs02, w150D6Packet0335_pairs03, w150D6Packet0335_pairs04, w150D6Packet0335_pairs05, w150D6Packet0335_pairs06, w150D6Packet0335_pairs07, w150D6Packet0335_pairs08, w150D6Packet0335_pairs09, w150D6Packet0335_pairs10, w150D6Packet0335_pairs11, w150D6Packet0335_pairs12, w150D6Packet0335_pairs13, w150D6Packet0335_pairs14, w150D6Packet0335_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes01 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes02 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes03 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes04 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes05 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes06 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes07 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes08 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes09 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes10 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes11 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes12 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes13 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes14 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes15 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes16 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes17 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes18 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes19 : sliceAll w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_planes_all : sliceLedger w150D6Packet0335Packet.geometry.planes (fun G => G.check w150D6Packet0335Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0335_planes01, w150D6Packet0335_planes02, w150D6Packet0335_planes03, w150D6Packet0335_planes04, w150D6Packet0335_planes05, w150D6Packet0335_planes06, w150D6Packet0335_planes07, w150D6Packet0335_planes08, w150D6Packet0335_planes09, w150D6Packet0335_planes10, w150D6Packet0335_planes11, w150D6Packet0335_planes12, w150D6Packet0335_planes13, w150D6Packet0335_planes14, w150D6Packet0335_planes15, w150D6Packet0335_planes16, w150D6Packet0335_planes17, w150D6Packet0335_planes18, w150D6Packet0335_planes19] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_misc : w150D6Packet0335Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices01 : sliceAll w150D6Packet0335Packet.geometry.vertices (fastVertexTest w150D6Packet0335Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices02 : sliceAll w150D6Packet0335Packet.geometry.vertices (fastVertexTest w150D6Packet0335Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices03 : sliceAll w150D6Packet0335Packet.geometry.vertices (fastVertexTest w150D6Packet0335Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices04 : sliceAll w150D6Packet0335Packet.geometry.vertices (fastVertexTest w150D6Packet0335Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices05 : sliceAll w150D6Packet0335Packet.geometry.vertices (fastVertexTest w150D6Packet0335Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices06 : sliceAll w150D6Packet0335Packet.geometry.vertices (fastVertexTest w150D6Packet0335Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices_all : sliceLedger w150D6Packet0335Packet.geometry.vertices (fastVertexTest w150D6Packet0335Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0335_vertices01, w150D6Packet0335_vertices02, w150D6Packet0335_vertices03, w150D6Packet0335_vertices04, w150D6Packet0335_vertices05, w150D6Packet0335_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_vertices_all_standard : sliceLedger w150D6Packet0335Packet.geometry.vertices (w150D6Packet0335Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0335_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes01 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes02 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes03 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes04 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes05 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes06 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes07 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes08 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes09 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes10 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes11 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes12 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes13 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes14 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes15 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes16 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes17 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes18 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes19 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes20 : sliceAll (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0335_volumes_all : sliceLedger (List.finRange w150D6Packet0335Packet.masses.length) (w150D6Packet0335Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0335_volumes01, w150D6Packet0335_volumes02, w150D6Packet0335_volumes03, w150D6Packet0335_volumes04, w150D6Packet0335_volumes05, w150D6Packet0335_volumes06, w150D6Packet0335_volumes07, w150D6Packet0335_volumes08, w150D6Packet0335_volumes09, w150D6Packet0335_volumes10, w150D6Packet0335_volumes11, w150D6Packet0335_volumes12, w150D6Packet0335_volumes13, w150D6Packet0335_volumes14, w150D6Packet0335_volumes15, w150D6Packet0335_volumes16, w150D6Packet0335_volumes17, w150D6Packet0335_volumes18, w150D6Packet0335_volumes19, w150D6Packet0335_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs01 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs02 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs03 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs04 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs05 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs06 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs07 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs08 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs09 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs10 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs11 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs12 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs13 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs14 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs15 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs16 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 60 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs17 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 64 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs18 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 68 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs19 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 72 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs20 : sliceAll (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 76 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_pairs_all : sliceLedger (List.range w150D6Packet0342Packet.geometry.faces.length) w150D6Packet0342Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0342_pairs01, w150D6Packet0342_pairs02, w150D6Packet0342_pairs03, w150D6Packet0342_pairs04, w150D6Packet0342_pairs05, w150D6Packet0342_pairs06, w150D6Packet0342_pairs07, w150D6Packet0342_pairs08, w150D6Packet0342_pairs09, w150D6Packet0342_pairs10, w150D6Packet0342_pairs11, w150D6Packet0342_pairs12, w150D6Packet0342_pairs13, w150D6Packet0342_pairs14, w150D6Packet0342_pairs15, w150D6Packet0342_pairs16, w150D6Packet0342_pairs17, w150D6Packet0342_pairs18, w150D6Packet0342_pairs19, w150D6Packet0342_pairs20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes01 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes02 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes03 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes04 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes05 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes06 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes07 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes08 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes09 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes10 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes11 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes12 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes13 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes14 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes15 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes16 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes17 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes18 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes19 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes20 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes21 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes22 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes23 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes24 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes25 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes26 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes27 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 78 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes28 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 81 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes29 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 84 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes30 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 87 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes31 : sliceAll w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 90 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_planes_all : sliceLedger w150D6Packet0342Packet.geometry.planes (fun G => G.check w150D6Packet0342Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0342_planes01, w150D6Packet0342_planes02, w150D6Packet0342_planes03, w150D6Packet0342_planes04, w150D6Packet0342_planes05, w150D6Packet0342_planes06, w150D6Packet0342_planes07, w150D6Packet0342_planes08, w150D6Packet0342_planes09, w150D6Packet0342_planes10, w150D6Packet0342_planes11, w150D6Packet0342_planes12, w150D6Packet0342_planes13, w150D6Packet0342_planes14, w150D6Packet0342_planes15, w150D6Packet0342_planes16, w150D6Packet0342_planes17, w150D6Packet0342_planes18, w150D6Packet0342_planes19, w150D6Packet0342_planes20, w150D6Packet0342_planes21, w150D6Packet0342_planes22, w150D6Packet0342_planes23, w150D6Packet0342_planes24, w150D6Packet0342_planes25, w150D6Packet0342_planes26, w150D6Packet0342_planes27, w150D6Packet0342_planes28, w150D6Packet0342_planes29, w150D6Packet0342_planes30, w150D6Packet0342_planes31] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_misc : w150D6Packet0342Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices01 : sliceAll w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices02 : sliceAll w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices03 : sliceAll w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices04 : sliceAll w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices05 : sliceAll w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices06 : sliceAll w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices07 : sliceAll w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices_all : sliceLedger w150D6Packet0342Packet.geometry.vertices (fastVertexTest w150D6Packet0342Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0342_vertices01, w150D6Packet0342_vertices02, w150D6Packet0342_vertices03, w150D6Packet0342_vertices04, w150D6Packet0342_vertices05, w150D6Packet0342_vertices06, w150D6Packet0342_vertices07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_vertices_all_standard : sliceLedger w150D6Packet0342Packet.geometry.vertices (w150D6Packet0342Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0342_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes01 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes02 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes03 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes04 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes05 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes06 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes07 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes08 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes09 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes10 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes11 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes12 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes13 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes14 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes15 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes16 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes17 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes18 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes19 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes20 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes21 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes22 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 63 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes23 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 66 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes24 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 69 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes25 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 72 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes26 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 75 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes27 : sliceAll (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 78 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0342_volumes_all : sliceLedger (List.finRange w150D6Packet0342Packet.masses.length) (w150D6Packet0342Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0342_volumes01, w150D6Packet0342_volumes02, w150D6Packet0342_volumes03, w150D6Packet0342_volumes04, w150D6Packet0342_volumes05, w150D6Packet0342_volumes06, w150D6Packet0342_volumes07, w150D6Packet0342_volumes08, w150D6Packet0342_volumes09, w150D6Packet0342_volumes10, w150D6Packet0342_volumes11, w150D6Packet0342_volumes12, w150D6Packet0342_volumes13, w150D6Packet0342_volumes14, w150D6Packet0342_volumes15, w150D6Packet0342_volumes16, w150D6Packet0342_volumes17, w150D6Packet0342_volumes18, w150D6Packet0342_volumes19, w150D6Packet0342_volumes20, w150D6Packet0342_volumes21, w150D6Packet0342_volumes22, w150D6Packet0342_volumes23, w150D6Packet0342_volumes24, w150D6Packet0342_volumes25, w150D6Packet0342_volumes26, w150D6Packet0342_volumes27] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs01 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs02 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs03 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs04 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs05 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs06 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs07 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs08 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs09 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs10 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs11 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs12 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs13 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs14 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs15 : sliceAll (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_pairs_all : sliceLedger (List.range w150D6Packet0363Packet.geometry.faces.length) w150D6Packet0363Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0363_pairs01, w150D6Packet0363_pairs02, w150D6Packet0363_pairs03, w150D6Packet0363_pairs04, w150D6Packet0363_pairs05, w150D6Packet0363_pairs06, w150D6Packet0363_pairs07, w150D6Packet0363_pairs08, w150D6Packet0363_pairs09, w150D6Packet0363_pairs10, w150D6Packet0363_pairs11, w150D6Packet0363_pairs12, w150D6Packet0363_pairs13, w150D6Packet0363_pairs14, w150D6Packet0363_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes01 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes02 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes03 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes04 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes05 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes06 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes07 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes08 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes09 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes10 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes11 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes12 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes13 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes14 : sliceAll w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_planes_all : sliceLedger w150D6Packet0363Packet.geometry.planes (fun G => G.check w150D6Packet0363Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0363_planes01, w150D6Packet0363_planes02, w150D6Packet0363_planes03, w150D6Packet0363_planes04, w150D6Packet0363_planes05, w150D6Packet0363_planes06, w150D6Packet0363_planes07, w150D6Packet0363_planes08, w150D6Packet0363_planes09, w150D6Packet0363_planes10, w150D6Packet0363_planes11, w150D6Packet0363_planes12, w150D6Packet0363_planes13, w150D6Packet0363_planes14] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_misc : w150D6Packet0363Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices01 : sliceAll w150D6Packet0363Packet.geometry.vertices (fastVertexTest w150D6Packet0363Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices02 : sliceAll w150D6Packet0363Packet.geometry.vertices (fastVertexTest w150D6Packet0363Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices03 : sliceAll w150D6Packet0363Packet.geometry.vertices (fastVertexTest w150D6Packet0363Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices04 : sliceAll w150D6Packet0363Packet.geometry.vertices (fastVertexTest w150D6Packet0363Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices05 : sliceAll w150D6Packet0363Packet.geometry.vertices (fastVertexTest w150D6Packet0363Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices06 : sliceAll w150D6Packet0363Packet.geometry.vertices (fastVertexTest w150D6Packet0363Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices_all : sliceLedger w150D6Packet0363Packet.geometry.vertices (fastVertexTest w150D6Packet0363Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0363_vertices01, w150D6Packet0363_vertices02, w150D6Packet0363_vertices03, w150D6Packet0363_vertices04, w150D6Packet0363_vertices05, w150D6Packet0363_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_vertices_all_standard : sliceLedger w150D6Packet0363Packet.geometry.vertices (w150D6Packet0363Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0363_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes01 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes02 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes03 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes04 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes05 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes06 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes07 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes08 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes09 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes10 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes11 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes12 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes13 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes14 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes15 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes16 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes17 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes18 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes19 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes20 : sliceAll (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0363_volumes_all : sliceLedger (List.finRange w150D6Packet0363Packet.masses.length) (w150D6Packet0363Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0363_volumes01, w150D6Packet0363_volumes02, w150D6Packet0363_volumes03, w150D6Packet0363_volumes04, w150D6Packet0363_volumes05, w150D6Packet0363_volumes06, w150D6Packet0363_volumes07, w150D6Packet0363_volumes08, w150D6Packet0363_volumes09, w150D6Packet0363_volumes10, w150D6Packet0363_volumes11, w150D6Packet0363_volumes12, w150D6Packet0363_volumes13, w150D6Packet0363_volumes14, w150D6Packet0363_volumes15, w150D6Packet0363_volumes16, w150D6Packet0363_volumes17, w150D6Packet0363_volumes18, w150D6Packet0363_volumes19, w150D6Packet0363_volumes20] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs01 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs02 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs03 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs04 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs05 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs06 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs07 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs08 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs09 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs10 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs11 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs12 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs13 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 48 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs14 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 52 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs15 : sliceAll (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 56 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_pairs_all : sliceLedger (List.range w150D6Packet0365Packet.geometry.faces.length) w150D6Packet0365Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0365_pairs01, w150D6Packet0365_pairs02, w150D6Packet0365_pairs03, w150D6Packet0365_pairs04, w150D6Packet0365_pairs05, w150D6Packet0365_pairs06, w150D6Packet0365_pairs07, w150D6Packet0365_pairs08, w150D6Packet0365_pairs09, w150D6Packet0365_pairs10, w150D6Packet0365_pairs11, w150D6Packet0365_pairs12, w150D6Packet0365_pairs13, w150D6Packet0365_pairs14, w150D6Packet0365_pairs15] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes01 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes02 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes03 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes04 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes05 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes06 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes07 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes08 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes09 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes10 : sliceAll w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_planes_all : sliceLedger w150D6Packet0365Packet.geometry.planes (fun G => G.check w150D6Packet0365Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0365_planes01, w150D6Packet0365_planes02, w150D6Packet0365_planes03, w150D6Packet0365_planes04, w150D6Packet0365_planes05, w150D6Packet0365_planes06, w150D6Packet0365_planes07, w150D6Packet0365_planes08, w150D6Packet0365_planes09, w150D6Packet0365_planes10] <;> decide

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_misc : w150D6Packet0365Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices01 : sliceAll w150D6Packet0365Packet.geometry.vertices (fastVertexTest w150D6Packet0365Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices02 : sliceAll w150D6Packet0365Packet.geometry.vertices (fastVertexTest w150D6Packet0365Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices03 : sliceAll w150D6Packet0365Packet.geometry.vertices (fastVertexTest w150D6Packet0365Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices04 : sliceAll w150D6Packet0365Packet.geometry.vertices (fastVertexTest w150D6Packet0365Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices05 : sliceAll w150D6Packet0365Packet.geometry.vertices (fastVertexTest w150D6Packet0365Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices06 : sliceAll w150D6Packet0365Packet.geometry.vertices (fastVertexTest w150D6Packet0365Packet witness150Geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices_all : sliceLedger w150D6Packet0365Packet.geometry.vertices (fastVertexTest w150D6Packet0365Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0365_vertices01, w150D6Packet0365_vertices02, w150D6Packet0365_vertices03, w150D6Packet0365_vertices04, w150D6Packet0365_vertices05, w150D6Packet0365_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_vertices_all_standard : sliceLedger w150D6Packet0365Packet.geometry.vertices (w150D6Packet0365Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0365_vertices_all

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes01 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes02 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes03 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes04 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes05 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes06 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes07 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes08 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes09 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes10 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes11 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes12 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes13 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes14 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes15 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes16 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes17 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes18 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes19 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes20 : sliceAll (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 57 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0365_volumes_all : sliceLedger (List.finRange w150D6Packet0365Packet.masses.length) (w150D6Packet0365Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0365_volumes01, w150D6Packet0365_volumes02, w150D6Packet0365_volumes03, w150D6Packet0365_volumes04, w150D6Packet0365_volumes05, w150D6Packet0365_volumes06, w150D6Packet0365_volumes07, w150D6Packet0365_volumes08, w150D6Packet0365_volumes09, w150D6Packet0365_volumes10, w150D6Packet0365_volumes11, w150D6Packet0365_volumes12, w150D6Packet0365_volumes13, w150D6Packet0365_volumes14, w150D6Packet0365_volumes15, w150D6Packet0365_volumes16, w150D6Packet0365_volumes17, w150D6Packet0365_volumes18, w150D6Packet0365_volumes19, w150D6Packet0365_volumes20] <;> decide

end Goldbach.DS7.Finite
