import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock10
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock11
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock12

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock21 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_misc : geometryD7Chunk051Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_vertices01 : sliceAll geometryD7Chunk051Packet.geometry.vertices (geometryD7Chunk051Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_vertices02 : sliceAll geometryD7Chunk051Packet.geometry.vertices (geometryD7Chunk051Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_vertices03 : sliceAll geometryD7Chunk051Packet.geometry.vertices (geometryD7Chunk051Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_vertices_all : sliceLedger geometryD7Chunk051Packet.geometry.vertices (geometryD7Chunk051Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk051_vertices01, geometryD7Chunk051_vertices02, geometryD7Chunk051_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_planes01 : sliceAll geometryD7Chunk051Packet.geometry.planes (fun G => G.check geometryD7Chunk051Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_planes02 : sliceAll geometryD7Chunk051Packet.geometry.planes (fun G => G.check geometryD7Chunk051Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_planes03 : sliceAll geometryD7Chunk051Packet.geometry.planes (fun G => G.check geometryD7Chunk051Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_planes04 : sliceAll geometryD7Chunk051Packet.geometry.planes (fun G => G.check geometryD7Chunk051Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_planes05 : sliceAll geometryD7Chunk051Packet.geometry.planes (fun G => G.check geometryD7Chunk051Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_planes_all : sliceLedger geometryD7Chunk051Packet.geometry.planes (fun G => G.check geometryD7Chunk051Packet.geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk051_planes01, geometryD7Chunk051_planes02, geometryD7Chunk051_planes03, geometryD7Chunk051_planes04, geometryD7Chunk051_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_pairs01 : sliceAll (List.range geometryD7Chunk051Packet.geometry.faces.length) geometryD7Chunk051Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_pairs02 : sliceAll (List.range geometryD7Chunk051Packet.geometry.faces.length) geometryD7Chunk051Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_pairs03 : sliceAll (List.range geometryD7Chunk051Packet.geometry.faces.length) geometryD7Chunk051Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_pairs04 : sliceAll (List.range geometryD7Chunk051Packet.geometry.faces.length) geometryD7Chunk051Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_pairs05 : sliceAll (List.range geometryD7Chunk051Packet.geometry.faces.length) geometryD7Chunk051Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_pairs06 : sliceAll (List.range geometryD7Chunk051Packet.geometry.faces.length) geometryD7Chunk051Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_pairs_all : sliceLedger (List.range geometryD7Chunk051Packet.geometry.faces.length) geometryD7Chunk051Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk051_pairs01, geometryD7Chunk051_pairs02, geometryD7Chunk051_pairs03, geometryD7Chunk051_pairs04, geometryD7Chunk051_pairs05, geometryD7Chunk051_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows01 : sliceAll (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows02 : sliceAll (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows03 : sliceAll (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows04 : sliceAll (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows05 : sliceAll (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows06 : sliceAll (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows07 : sliceAll (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk051_rows_all : sliceLedger (List.finRange geometryD7Chunk051Packet.masses.length) (geometryD7Chunk051Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk051_rows01, geometryD7Chunk051_rows02, geometryD7Chunk051_rows03, geometryD7Chunk051_rows04, geometryD7Chunk051_rows05, geometryD7Chunk051_rows06, geometryD7Chunk051_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_misc : geometryD7Chunk053Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_vertices01 : sliceAll geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_vertices02 : sliceAll geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_vertices03 : sliceAll geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_vertices_all : sliceLedger geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk053_vertices01, geometryD7Chunk053_vertices02, geometryD7Chunk053_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes01 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes02 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes03 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes04 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes05 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes06 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes07 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes08 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes09 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_planes_all : sliceLedger geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk053_planes01, geometryD7Chunk053_planes02, geometryD7Chunk053_planes03, geometryD7Chunk053_planes04, geometryD7Chunk053_planes05, geometryD7Chunk053_planes06, geometryD7Chunk053_planes07, geometryD7Chunk053_planes08, geometryD7Chunk053_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs01 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs02 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs03 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs04 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs05 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs06 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs07 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs08 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs09 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs10 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_pairs_all : sliceLedger (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk053_pairs01, geometryD7Chunk053_pairs02, geometryD7Chunk053_pairs03, geometryD7Chunk053_pairs04, geometryD7Chunk053_pairs05, geometryD7Chunk053_pairs06, geometryD7Chunk053_pairs07, geometryD7Chunk053_pairs08, geometryD7Chunk053_pairs09, geometryD7Chunk053_pairs10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows01 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows02 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows03 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows04 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows05 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows06 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows07 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows08 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows09 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows10 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows11 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows12 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows13 : sliceAll (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk053_rows_all : sliceLedger (List.finRange geometryD7Chunk053Packet.masses.length) (geometryD7Chunk053Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk053_rows01, geometryD7Chunk053_rows02, geometryD7Chunk053_rows03, geometryD7Chunk053_rows04, geometryD7Chunk053_rows05, geometryD7Chunk053_rows06, geometryD7Chunk053_rows07, geometryD7Chunk053_rows08, geometryD7Chunk053_rows09, geometryD7Chunk053_rows10, geometryD7Chunk053_rows11, geometryD7Chunk053_rows12, geometryD7Chunk053_rows13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_misc : geometryD7Chunk054Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_vertices01 : sliceAll geometryD7Chunk054Packet.geometry.vertices (geometryD7Chunk054Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_vertices02 : sliceAll geometryD7Chunk054Packet.geometry.vertices (geometryD7Chunk054Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_vertices03 : sliceAll geometryD7Chunk054Packet.geometry.vertices (geometryD7Chunk054Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_vertices_all : sliceLedger geometryD7Chunk054Packet.geometry.vertices (geometryD7Chunk054Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk054_vertices01, geometryD7Chunk054_vertices02, geometryD7Chunk054_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_planes01 : sliceAll geometryD7Chunk054Packet.geometry.planes (fun G => G.check geometryD7Chunk054Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_planes02 : sliceAll geometryD7Chunk054Packet.geometry.planes (fun G => G.check geometryD7Chunk054Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_planes03 : sliceAll geometryD7Chunk054Packet.geometry.planes (fun G => G.check geometryD7Chunk054Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_planes_all : sliceLedger geometryD7Chunk054Packet.geometry.planes (fun G => G.check geometryD7Chunk054Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk054_planes01, geometryD7Chunk054_planes02, geometryD7Chunk054_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_pairs01 : sliceAll (List.range geometryD7Chunk054Packet.geometry.faces.length) geometryD7Chunk054Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_pairs02 : sliceAll (List.range geometryD7Chunk054Packet.geometry.faces.length) geometryD7Chunk054Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_pairs03 : sliceAll (List.range geometryD7Chunk054Packet.geometry.faces.length) geometryD7Chunk054Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_pairs04 : sliceAll (List.range geometryD7Chunk054Packet.geometry.faces.length) geometryD7Chunk054Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_pairs_all : sliceLedger (List.range geometryD7Chunk054Packet.geometry.faces.length) geometryD7Chunk054Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk054_pairs01, geometryD7Chunk054_pairs02, geometryD7Chunk054_pairs03, geometryD7Chunk054_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_rows01 : sliceAll (List.finRange geometryD7Chunk054Packet.masses.length) (geometryD7Chunk054Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_rows02 : sliceAll (List.finRange geometryD7Chunk054Packet.masses.length) (geometryD7Chunk054Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_rows03 : sliceAll (List.finRange geometryD7Chunk054Packet.masses.length) (geometryD7Chunk054Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_rows04 : sliceAll (List.finRange geometryD7Chunk054Packet.masses.length) (geometryD7Chunk054Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_rows05 : sliceAll (List.finRange geometryD7Chunk054Packet.masses.length) (geometryD7Chunk054Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk054_rows_all : sliceLedger (List.finRange geometryD7Chunk054Packet.masses.length) (geometryD7Chunk054Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk054_rows01, geometryD7Chunk054_rows02, geometryD7Chunk054_rows03, geometryD7Chunk054_rows04, geometryD7Chunk054_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_misc : geometryD7Chunk057Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_vertices01 : sliceAll geometryD7Chunk057Packet.geometry.vertices (geometryD7Chunk057Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_vertices02 : sliceAll geometryD7Chunk057Packet.geometry.vertices (geometryD7Chunk057Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_vertices03 : sliceAll geometryD7Chunk057Packet.geometry.vertices (geometryD7Chunk057Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_vertices_all : sliceLedger geometryD7Chunk057Packet.geometry.vertices (geometryD7Chunk057Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk057_vertices01, geometryD7Chunk057_vertices02, geometryD7Chunk057_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_planes01 : sliceAll geometryD7Chunk057Packet.geometry.planes (fun G => G.check geometryD7Chunk057Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_planes02 : sliceAll geometryD7Chunk057Packet.geometry.planes (fun G => G.check geometryD7Chunk057Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_planes03 : sliceAll geometryD7Chunk057Packet.geometry.planes (fun G => G.check geometryD7Chunk057Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_planes_all : sliceLedger geometryD7Chunk057Packet.geometry.planes (fun G => G.check geometryD7Chunk057Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk057_planes01, geometryD7Chunk057_planes02, geometryD7Chunk057_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_pairs01 : sliceAll (List.range geometryD7Chunk057Packet.geometry.faces.length) geometryD7Chunk057Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_pairs02 : sliceAll (List.range geometryD7Chunk057Packet.geometry.faces.length) geometryD7Chunk057Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_pairs03 : sliceAll (List.range geometryD7Chunk057Packet.geometry.faces.length) geometryD7Chunk057Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_pairs_all : sliceLedger (List.range geometryD7Chunk057Packet.geometry.faces.length) geometryD7Chunk057Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk057_pairs01, geometryD7Chunk057_pairs02, geometryD7Chunk057_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_rows01 : sliceAll (List.finRange geometryD7Chunk057Packet.masses.length) (geometryD7Chunk057Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_rows02 : sliceAll (List.finRange geometryD7Chunk057Packet.masses.length) (geometryD7Chunk057Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_rows03 : sliceAll (List.finRange geometryD7Chunk057Packet.masses.length) (geometryD7Chunk057Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_rows04 : sliceAll (List.finRange geometryD7Chunk057Packet.masses.length) (geometryD7Chunk057Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk057_rows_all : sliceLedger (List.finRange geometryD7Chunk057Packet.masses.length) (geometryD7Chunk057Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk057_rows01, geometryD7Chunk057_rows02, geometryD7Chunk057_rows03, geometryD7Chunk057_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_misc : geometryD7Chunk059Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_vertices01 : sliceAll geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_vertices02 : sliceAll geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_vertices03 : sliceAll geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_vertices_all : sliceLedger geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk059_vertices01, geometryD7Chunk059_vertices02, geometryD7Chunk059_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_planes01 : sliceAll geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_planes02 : sliceAll geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_planes03 : sliceAll geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_planes_all : sliceLedger geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk059_planes01, geometryD7Chunk059_planes02, geometryD7Chunk059_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_pairs01 : sliceAll (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_pairs02 : sliceAll (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_pairs03 : sliceAll (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 10 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_pairs_all : sliceLedger (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 0 [5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk059_pairs01, geometryD7Chunk059_pairs02, geometryD7Chunk059_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_rows01 : sliceAll (List.finRange geometryD7Chunk059Packet.masses.length) (geometryD7Chunk059Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_rows02 : sliceAll (List.finRange geometryD7Chunk059Packet.masses.length) (geometryD7Chunk059Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_rows03 : sliceAll (List.finRange geometryD7Chunk059Packet.masses.length) (geometryD7Chunk059Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk059_rows_all : sliceLedger (List.finRange geometryD7Chunk059Packet.masses.length) (geometryD7Chunk059Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk059_rows01, geometryD7Chunk059_rows02, geometryD7Chunk059_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_misc : geometryD7Chunk060Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_vertices01 : sliceAll geometryD7Chunk060Packet.geometry.vertices (geometryD7Chunk060Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_vertices02 : sliceAll geometryD7Chunk060Packet.geometry.vertices (geometryD7Chunk060Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_vertices03 : sliceAll geometryD7Chunk060Packet.geometry.vertices (geometryD7Chunk060Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_vertices_all : sliceLedger geometryD7Chunk060Packet.geometry.vertices (geometryD7Chunk060Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk060_vertices01, geometryD7Chunk060_vertices02, geometryD7Chunk060_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_planes01 : sliceAll geometryD7Chunk060Packet.geometry.planes (fun G => G.check geometryD7Chunk060Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_planes02 : sliceAll geometryD7Chunk060Packet.geometry.planes (fun G => G.check geometryD7Chunk060Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_planes_all : sliceLedger geometryD7Chunk060Packet.geometry.planes (fun G => G.check geometryD7Chunk060Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk060_planes01, geometryD7Chunk060_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_pairs01 : sliceAll (List.range geometryD7Chunk060Packet.geometry.faces.length) geometryD7Chunk060Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_pairs02 : sliceAll (List.range geometryD7Chunk060Packet.geometry.faces.length) geometryD7Chunk060Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_pairs03 : sliceAll (List.range geometryD7Chunk060Packet.geometry.faces.length) geometryD7Chunk060Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_pairs_all : sliceLedger (List.range geometryD7Chunk060Packet.geometry.faces.length) geometryD7Chunk060Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk060_pairs01, geometryD7Chunk060_pairs02, geometryD7Chunk060_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_rows01 : sliceAll (List.finRange geometryD7Chunk060Packet.masses.length) (geometryD7Chunk060Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_rows02 : sliceAll (List.finRange geometryD7Chunk060Packet.masses.length) (geometryD7Chunk060Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_rows03 : sliceAll (List.finRange geometryD7Chunk060Packet.masses.length) (geometryD7Chunk060Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_rows04 : sliceAll (List.finRange geometryD7Chunk060Packet.masses.length) (geometryD7Chunk060Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk060_rows_all : sliceLedger (List.finRange geometryD7Chunk060Packet.masses.length) (geometryD7Chunk060Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk060_rows01, geometryD7Chunk060_rows02, geometryD7Chunk060_rows03, geometryD7Chunk060_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_misc : geometryD7Chunk056Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_vertices01 : sliceAll geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_vertices02 : sliceAll geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_vertices03 : sliceAll geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_vertices_all : sliceLedger geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk056_vertices01, geometryD7Chunk056_vertices02, geometryD7Chunk056_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_planes01 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_planes02 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_planes03 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_planes04 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_planes_all : sliceLedger geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk056_planes01, geometryD7Chunk056_planes02, geometryD7Chunk056_planes03, geometryD7Chunk056_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_pairs01 : sliceAll (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_pairs02 : sliceAll (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_pairs03 : sliceAll (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_pairs_all : sliceLedger (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk056_pairs01, geometryD7Chunk056_pairs02, geometryD7Chunk056_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_rows01 : sliceAll (List.finRange geometryD7Chunk056Packet.masses.length) (geometryD7Chunk056Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_rows02 : sliceAll (List.finRange geometryD7Chunk056Packet.masses.length) (geometryD7Chunk056Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_rows03 : sliceAll (List.finRange geometryD7Chunk056Packet.masses.length) (geometryD7Chunk056Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_rows04 : sliceAll (List.finRange geometryD7Chunk056Packet.masses.length) (geometryD7Chunk056Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk056_rows_all : sliceLedger (List.finRange geometryD7Chunk056Packet.masses.length) (geometryD7Chunk056Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk056_rows01, geometryD7Chunk056_rows02, geometryD7Chunk056_rows03, geometryD7Chunk056_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_misc : geometryD7Chunk063Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_vertices01 : sliceAll geometryD7Chunk063Packet.geometry.vertices (geometryD7Chunk063Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_vertices02 : sliceAll geometryD7Chunk063Packet.geometry.vertices (geometryD7Chunk063Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_vertices03 : sliceAll geometryD7Chunk063Packet.geometry.vertices (geometryD7Chunk063Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_vertices_all : sliceLedger geometryD7Chunk063Packet.geometry.vertices (geometryD7Chunk063Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk063_vertices01, geometryD7Chunk063_vertices02, geometryD7Chunk063_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_planes01 : sliceAll geometryD7Chunk063Packet.geometry.planes (fun G => G.check geometryD7Chunk063Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_planes02 : sliceAll geometryD7Chunk063Packet.geometry.planes (fun G => G.check geometryD7Chunk063Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_planes_all : sliceLedger geometryD7Chunk063Packet.geometry.planes (fun G => G.check geometryD7Chunk063Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk063_planes01, geometryD7Chunk063_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_pairs01 : sliceAll (List.range geometryD7Chunk063Packet.geometry.faces.length) geometryD7Chunk063Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_pairs02 : sliceAll (List.range geometryD7Chunk063Packet.geometry.faces.length) geometryD7Chunk063Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_pairs03 : sliceAll (List.range geometryD7Chunk063Packet.geometry.faces.length) geometryD7Chunk063Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_pairs_all : sliceLedger (List.range geometryD7Chunk063Packet.geometry.faces.length) geometryD7Chunk063Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk063_pairs01, geometryD7Chunk063_pairs02, geometryD7Chunk063_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_rows01 : sliceAll (List.finRange geometryD7Chunk063Packet.masses.length) (geometryD7Chunk063Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_rows02 : sliceAll (List.finRange geometryD7Chunk063Packet.masses.length) (geometryD7Chunk063Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_rows03 : sliceAll (List.finRange geometryD7Chunk063Packet.masses.length) (geometryD7Chunk063Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_rows04 : sliceAll (List.finRange geometryD7Chunk063Packet.masses.length) (geometryD7Chunk063Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk063_rows_all : sliceLedger (List.finRange geometryD7Chunk063Packet.masses.length) (geometryD7Chunk063Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk063_rows01, geometryD7Chunk063_rows02, geometryD7Chunk063_rows03, geometryD7Chunk063_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_misc : geometryD7Chunk064Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_vertices01 : sliceAll geometryD7Chunk064Packet.geometry.vertices (geometryD7Chunk064Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_vertices02 : sliceAll geometryD7Chunk064Packet.geometry.vertices (geometryD7Chunk064Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_vertices03 : sliceAll geometryD7Chunk064Packet.geometry.vertices (geometryD7Chunk064Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_vertices_all : sliceLedger geometryD7Chunk064Packet.geometry.vertices (geometryD7Chunk064Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk064_vertices01, geometryD7Chunk064_vertices02, geometryD7Chunk064_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_planes01 : sliceAll geometryD7Chunk064Packet.geometry.planes (fun G => G.check geometryD7Chunk064Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_planes02 : sliceAll geometryD7Chunk064Packet.geometry.planes (fun G => G.check geometryD7Chunk064Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_planes_all : sliceLedger geometryD7Chunk064Packet.geometry.planes (fun G => G.check geometryD7Chunk064Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk064_planes01, geometryD7Chunk064_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_pairs01 : sliceAll (List.range geometryD7Chunk064Packet.geometry.faces.length) geometryD7Chunk064Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_pairs02 : sliceAll (List.range geometryD7Chunk064Packet.geometry.faces.length) geometryD7Chunk064Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_pairs03 : sliceAll (List.range geometryD7Chunk064Packet.geometry.faces.length) geometryD7Chunk064Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_pairs_all : sliceLedger (List.range geometryD7Chunk064Packet.geometry.faces.length) geometryD7Chunk064Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk064_pairs01, geometryD7Chunk064_pairs02, geometryD7Chunk064_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_rows01 : sliceAll (List.finRange geometryD7Chunk064Packet.masses.length) (geometryD7Chunk064Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_rows02 : sliceAll (List.finRange geometryD7Chunk064Packet.masses.length) (geometryD7Chunk064Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_rows03 : sliceAll (List.finRange geometryD7Chunk064Packet.masses.length) (geometryD7Chunk064Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_rows04 : sliceAll (List.finRange geometryD7Chunk064Packet.masses.length) (geometryD7Chunk064Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk064_rows_all : sliceLedger (List.finRange geometryD7Chunk064Packet.masses.length) (geometryD7Chunk064Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk064_rows01, geometryD7Chunk064_rows02, geometryD7Chunk064_rows03, geometryD7Chunk064_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_misc : geometryD7Chunk069Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_vertices01 : sliceAll geometryD7Chunk069Packet.geometry.vertices (geometryD7Chunk069Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_vertices02 : sliceAll geometryD7Chunk069Packet.geometry.vertices (geometryD7Chunk069Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_vertices03 : sliceAll geometryD7Chunk069Packet.geometry.vertices (geometryD7Chunk069Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_vertices_all : sliceLedger geometryD7Chunk069Packet.geometry.vertices (geometryD7Chunk069Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk069_vertices01, geometryD7Chunk069_vertices02, geometryD7Chunk069_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_planes01 : sliceAll geometryD7Chunk069Packet.geometry.planes (fun G => G.check geometryD7Chunk069Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_planes02 : sliceAll geometryD7Chunk069Packet.geometry.planes (fun G => G.check geometryD7Chunk069Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_planes03 : sliceAll geometryD7Chunk069Packet.geometry.planes (fun G => G.check geometryD7Chunk069Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_planes04 : sliceAll geometryD7Chunk069Packet.geometry.planes (fun G => G.check geometryD7Chunk069Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_planes_all : sliceLedger geometryD7Chunk069Packet.geometry.planes (fun G => G.check geometryD7Chunk069Packet.geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk069_planes01, geometryD7Chunk069_planes02, geometryD7Chunk069_planes03, geometryD7Chunk069_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_pairs01 : sliceAll (List.range geometryD7Chunk069Packet.geometry.faces.length) geometryD7Chunk069Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_pairs02 : sliceAll (List.range geometryD7Chunk069Packet.geometry.faces.length) geometryD7Chunk069Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_pairs03 : sliceAll (List.range geometryD7Chunk069Packet.geometry.faces.length) geometryD7Chunk069Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_pairs04 : sliceAll (List.range geometryD7Chunk069Packet.geometry.faces.length) geometryD7Chunk069Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_pairs_all : sliceLedger (List.range geometryD7Chunk069Packet.geometry.faces.length) geometryD7Chunk069Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk069_pairs01, geometryD7Chunk069_pairs02, geometryD7Chunk069_pairs03, geometryD7Chunk069_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_rows01 : sliceAll (List.finRange geometryD7Chunk069Packet.masses.length) (geometryD7Chunk069Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_rows02 : sliceAll (List.finRange geometryD7Chunk069Packet.masses.length) (geometryD7Chunk069Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_rows03 : sliceAll (List.finRange geometryD7Chunk069Packet.masses.length) (geometryD7Chunk069Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_rows04 : sliceAll (List.finRange geometryD7Chunk069Packet.masses.length) (geometryD7Chunk069Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_rows05 : sliceAll (List.finRange geometryD7Chunk069Packet.masses.length) (geometryD7Chunk069Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk069_rows_all : sliceLedger (List.finRange geometryD7Chunk069Packet.masses.length) (geometryD7Chunk069Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk069_rows01, geometryD7Chunk069_rows02, geometryD7Chunk069_rows03, geometryD7Chunk069_rows04, geometryD7Chunk069_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_misc : geometryD7Chunk070Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_vertices01 : sliceAll geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_vertices02 : sliceAll geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_vertices03 : sliceAll geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_vertices_all : sliceLedger geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk070_vertices01, geometryD7Chunk070_vertices02, geometryD7Chunk070_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_planes01 : sliceAll geometryD7Chunk070Packet.geometry.planes (fun G => G.check geometryD7Chunk070Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_planes02 : sliceAll geometryD7Chunk070Packet.geometry.planes (fun G => G.check geometryD7Chunk070Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_planes_all : sliceLedger geometryD7Chunk070Packet.geometry.planes (fun G => G.check geometryD7Chunk070Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk070_planes01, geometryD7Chunk070_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_pairs01 : sliceAll (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_pairs02 : sliceAll (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_pairs03 : sliceAll (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_pairs_all : sliceLedger (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk070_pairs01, geometryD7Chunk070_pairs02, geometryD7Chunk070_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_rows01 : sliceAll (List.finRange geometryD7Chunk070Packet.masses.length) (geometryD7Chunk070Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_rows02 : sliceAll (List.finRange geometryD7Chunk070Packet.masses.length) (geometryD7Chunk070Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_rows03 : sliceAll (List.finRange geometryD7Chunk070Packet.masses.length) (geometryD7Chunk070Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_rows04 : sliceAll (List.finRange geometryD7Chunk070Packet.masses.length) (geometryD7Chunk070Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk070_rows_all : sliceLedger (List.finRange geometryD7Chunk070Packet.masses.length) (geometryD7Chunk070Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk070_rows01, geometryD7Chunk070_rows02, geometryD7Chunk070_rows03, geometryD7Chunk070_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_misc : geometryD7Chunk066Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_vertices01 : sliceAll geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_vertices02 : sliceAll geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_vertices03 : sliceAll geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_vertices_all : sliceLedger geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk066_vertices01, geometryD7Chunk066_vertices02, geometryD7Chunk066_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_planes01 : sliceAll geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_planes02 : sliceAll geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_planes03 : sliceAll geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_planes_all : sliceLedger geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk066_planes01, geometryD7Chunk066_planes02, geometryD7Chunk066_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_pairs01 : sliceAll (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_pairs02 : sliceAll (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_pairs03 : sliceAll (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_pairs_all : sliceLedger (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk066_pairs01, geometryD7Chunk066_pairs02, geometryD7Chunk066_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_rows01 : sliceAll (List.finRange geometryD7Chunk066Packet.masses.length) (geometryD7Chunk066Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_rows02 : sliceAll (List.finRange geometryD7Chunk066Packet.masses.length) (geometryD7Chunk066Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_rows03 : sliceAll (List.finRange geometryD7Chunk066Packet.masses.length) (geometryD7Chunk066Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_rows04 : sliceAll (List.finRange geometryD7Chunk066Packet.masses.length) (geometryD7Chunk066Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk066_rows_all : sliceLedger (List.finRange geometryD7Chunk066Packet.masses.length) (geometryD7Chunk066Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk066_rows01, geometryD7Chunk066_rows02, geometryD7Chunk066_rows03, geometryD7Chunk066_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_misc : geometryD7Chunk072Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_vertices01 : sliceAll geometryD7Chunk072Packet.geometry.vertices (geometryD7Chunk072Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_vertices02 : sliceAll geometryD7Chunk072Packet.geometry.vertices (geometryD7Chunk072Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_vertices03 : sliceAll geometryD7Chunk072Packet.geometry.vertices (geometryD7Chunk072Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_vertices_all : sliceLedger geometryD7Chunk072Packet.geometry.vertices (geometryD7Chunk072Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk072_vertices01, geometryD7Chunk072_vertices02, geometryD7Chunk072_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_planes01 : sliceAll geometryD7Chunk072Packet.geometry.planes (fun G => G.check geometryD7Chunk072Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_planes02 : sliceAll geometryD7Chunk072Packet.geometry.planes (fun G => G.check geometryD7Chunk072Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_planes_all : sliceLedger geometryD7Chunk072Packet.geometry.planes (fun G => G.check geometryD7Chunk072Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk072_planes01, geometryD7Chunk072_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_pairs01 : sliceAll (List.range geometryD7Chunk072Packet.geometry.faces.length) geometryD7Chunk072Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_pairs02 : sliceAll (List.range geometryD7Chunk072Packet.geometry.faces.length) geometryD7Chunk072Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_pairs03 : sliceAll (List.range geometryD7Chunk072Packet.geometry.faces.length) geometryD7Chunk072Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_pairs_all : sliceLedger (List.range geometryD7Chunk072Packet.geometry.faces.length) geometryD7Chunk072Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk072_pairs01, geometryD7Chunk072_pairs02, geometryD7Chunk072_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_rows01 : sliceAll (List.finRange geometryD7Chunk072Packet.masses.length) (geometryD7Chunk072Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_rows02 : sliceAll (List.finRange geometryD7Chunk072Packet.masses.length) (geometryD7Chunk072Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_rows03 : sliceAll (List.finRange geometryD7Chunk072Packet.masses.length) (geometryD7Chunk072Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_rows04 : sliceAll (List.finRange geometryD7Chunk072Packet.masses.length) (geometryD7Chunk072Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk072_rows_all : sliceLedger (List.finRange geometryD7Chunk072Packet.masses.length) (geometryD7Chunk072Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk072_rows01, geometryD7Chunk072_rows02, geometryD7Chunk072_rows03, geometryD7Chunk072_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_misc : geometryD7Chunk073Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_vertices01 : sliceAll geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_vertices02 : sliceAll geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_vertices03 : sliceAll geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_vertices_all : sliceLedger geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk073_vertices01, geometryD7Chunk073_vertices02, geometryD7Chunk073_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_planes01 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_planes02 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_planes03 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_planes04 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_planes_all : sliceLedger geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk073_planes01, geometryD7Chunk073_planes02, geometryD7Chunk073_planes03, geometryD7Chunk073_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_pairs01 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_pairs02 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_pairs03 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_pairs04 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_pairs_all : sliceLedger (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk073_pairs01, geometryD7Chunk073_pairs02, geometryD7Chunk073_pairs03, geometryD7Chunk073_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_rows01 : sliceAll (List.finRange geometryD7Chunk073Packet.masses.length) (geometryD7Chunk073Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_rows02 : sliceAll (List.finRange geometryD7Chunk073Packet.masses.length) (geometryD7Chunk073Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_rows03 : sliceAll (List.finRange geometryD7Chunk073Packet.masses.length) (geometryD7Chunk073Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_rows04 : sliceAll (List.finRange geometryD7Chunk073Packet.masses.length) (geometryD7Chunk073Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_rows05 : sliceAll (List.finRange geometryD7Chunk073Packet.masses.length) (geometryD7Chunk073Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk073_rows_all : sliceLedger (List.finRange geometryD7Chunk073Packet.masses.length) (geometryD7Chunk073Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk073_rows01, geometryD7Chunk073_rows02, geometryD7Chunk073_rows03, geometryD7Chunk073_rows04, geometryD7Chunk073_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_misc : geometryD7Chunk074Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_vertices01 : sliceAll geometryD7Chunk074Packet.geometry.vertices (geometryD7Chunk074Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_vertices02 : sliceAll geometryD7Chunk074Packet.geometry.vertices (geometryD7Chunk074Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_vertices03 : sliceAll geometryD7Chunk074Packet.geometry.vertices (geometryD7Chunk074Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_vertices_all : sliceLedger geometryD7Chunk074Packet.geometry.vertices (geometryD7Chunk074Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk074_vertices01, geometryD7Chunk074_vertices02, geometryD7Chunk074_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_planes01 : sliceAll geometryD7Chunk074Packet.geometry.planes (fun G => G.check geometryD7Chunk074Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_planes02 : sliceAll geometryD7Chunk074Packet.geometry.planes (fun G => G.check geometryD7Chunk074Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_planes_all : sliceLedger geometryD7Chunk074Packet.geometry.planes (fun G => G.check geometryD7Chunk074Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk074_planes01, geometryD7Chunk074_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_pairs01 : sliceAll (List.range geometryD7Chunk074Packet.geometry.faces.length) geometryD7Chunk074Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_pairs02 : sliceAll (List.range geometryD7Chunk074Packet.geometry.faces.length) geometryD7Chunk074Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_pairs03 : sliceAll (List.range geometryD7Chunk074Packet.geometry.faces.length) geometryD7Chunk074Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_pairs_all : sliceLedger (List.range geometryD7Chunk074Packet.geometry.faces.length) geometryD7Chunk074Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk074_pairs01, geometryD7Chunk074_pairs02, geometryD7Chunk074_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_rows01 : sliceAll (List.finRange geometryD7Chunk074Packet.masses.length) (geometryD7Chunk074Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_rows02 : sliceAll (List.finRange geometryD7Chunk074Packet.masses.length) (geometryD7Chunk074Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_rows03 : sliceAll (List.finRange geometryD7Chunk074Packet.masses.length) (geometryD7Chunk074Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_rows04 : sliceAll (List.finRange geometryD7Chunk074Packet.masses.length) (geometryD7Chunk074Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk074_rows_all : sliceLedger (List.finRange geometryD7Chunk074Packet.masses.length) (geometryD7Chunk074Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk074_rows01, geometryD7Chunk074_rows02, geometryD7Chunk074_rows03, geometryD7Chunk074_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_misc : geometryD7Chunk075Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_vertices01 : sliceAll geometryD7Chunk075Packet.geometry.vertices (geometryD7Chunk075Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_vertices02 : sliceAll geometryD7Chunk075Packet.geometry.vertices (geometryD7Chunk075Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_vertices03 : sliceAll geometryD7Chunk075Packet.geometry.vertices (geometryD7Chunk075Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_vertices_all : sliceLedger geometryD7Chunk075Packet.geometry.vertices (geometryD7Chunk075Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk075_vertices01, geometryD7Chunk075_vertices02, geometryD7Chunk075_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_planes01 : sliceAll geometryD7Chunk075Packet.geometry.planes (fun G => G.check geometryD7Chunk075Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_planes02 : sliceAll geometryD7Chunk075Packet.geometry.planes (fun G => G.check geometryD7Chunk075Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_planes03 : sliceAll geometryD7Chunk075Packet.geometry.planes (fun G => G.check geometryD7Chunk075Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_planes_all : sliceLedger geometryD7Chunk075Packet.geometry.planes (fun G => G.check geometryD7Chunk075Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk075_planes01, geometryD7Chunk075_planes02, geometryD7Chunk075_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_pairs01 : sliceAll (List.range geometryD7Chunk075Packet.geometry.faces.length) geometryD7Chunk075Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_pairs02 : sliceAll (List.range geometryD7Chunk075Packet.geometry.faces.length) geometryD7Chunk075Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_pairs03 : sliceAll (List.range geometryD7Chunk075Packet.geometry.faces.length) geometryD7Chunk075Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_pairs_all : sliceLedger (List.range geometryD7Chunk075Packet.geometry.faces.length) geometryD7Chunk075Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk075_pairs01, geometryD7Chunk075_pairs02, geometryD7Chunk075_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_rows01 : sliceAll (List.finRange geometryD7Chunk075Packet.masses.length) (geometryD7Chunk075Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_rows02 : sliceAll (List.finRange geometryD7Chunk075Packet.masses.length) (geometryD7Chunk075Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_rows03 : sliceAll (List.finRange geometryD7Chunk075Packet.masses.length) (geometryD7Chunk075Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_rows04 : sliceAll (List.finRange geometryD7Chunk075Packet.masses.length) (geometryD7Chunk075Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk075_rows_all : sliceLedger (List.finRange geometryD7Chunk075Packet.masses.length) (geometryD7Chunk075Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk075_rows01, geometryD7Chunk075_rows02, geometryD7Chunk075_rows03, geometryD7Chunk075_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_misc : geometryD7Chunk071Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_vertices01 : sliceAll geometryD7Chunk071Packet.geometry.vertices (geometryD7Chunk071Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_vertices02 : sliceAll geometryD7Chunk071Packet.geometry.vertices (geometryD7Chunk071Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_vertices03 : sliceAll geometryD7Chunk071Packet.geometry.vertices (geometryD7Chunk071Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_vertices_all : sliceLedger geometryD7Chunk071Packet.geometry.vertices (geometryD7Chunk071Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk071_vertices01, geometryD7Chunk071_vertices02, geometryD7Chunk071_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_planes01 : sliceAll geometryD7Chunk071Packet.geometry.planes (fun G => G.check geometryD7Chunk071Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_planes02 : sliceAll geometryD7Chunk071Packet.geometry.planes (fun G => G.check geometryD7Chunk071Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_planes_all : sliceLedger geometryD7Chunk071Packet.geometry.planes (fun G => G.check geometryD7Chunk071Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk071_planes01, geometryD7Chunk071_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_pairs01 : sliceAll (List.range geometryD7Chunk071Packet.geometry.faces.length) geometryD7Chunk071Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_pairs02 : sliceAll (List.range geometryD7Chunk071Packet.geometry.faces.length) geometryD7Chunk071Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_pairs03 : sliceAll (List.range geometryD7Chunk071Packet.geometry.faces.length) geometryD7Chunk071Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_pairs_all : sliceLedger (List.range geometryD7Chunk071Packet.geometry.faces.length) geometryD7Chunk071Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk071_pairs01, geometryD7Chunk071_pairs02, geometryD7Chunk071_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_rows01 : sliceAll (List.finRange geometryD7Chunk071Packet.masses.length) (geometryD7Chunk071Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_rows02 : sliceAll (List.finRange geometryD7Chunk071Packet.masses.length) (geometryD7Chunk071Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_rows03 : sliceAll (List.finRange geometryD7Chunk071Packet.masses.length) (geometryD7Chunk071Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_rows04 : sliceAll (List.finRange geometryD7Chunk071Packet.masses.length) (geometryD7Chunk071Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk071_rows_all : sliceLedger (List.finRange geometryD7Chunk071Packet.masses.length) (geometryD7Chunk071Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk071_rows01, geometryD7Chunk071_rows02, geometryD7Chunk071_rows03, geometryD7Chunk071_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_misc : geometryD7Chunk077Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_vertices01 : sliceAll geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_vertices02 : sliceAll geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_vertices03 : sliceAll geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_vertices_all : sliceLedger geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk077_vertices01, geometryD7Chunk077_vertices02, geometryD7Chunk077_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_planes01 : sliceAll geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_planes02 : sliceAll geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_planes03 : sliceAll geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_planes_all : sliceLedger geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk077_planes01, geometryD7Chunk077_planes02, geometryD7Chunk077_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_pairs01 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_pairs02 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_pairs03 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_pairs04 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_pairs_all : sliceLedger (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk077_pairs01, geometryD7Chunk077_pairs02, geometryD7Chunk077_pairs03, geometryD7Chunk077_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_rows01 : sliceAll (List.finRange geometryD7Chunk077Packet.masses.length) (geometryD7Chunk077Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_rows02 : sliceAll (List.finRange geometryD7Chunk077Packet.masses.length) (geometryD7Chunk077Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_rows03 : sliceAll (List.finRange geometryD7Chunk077Packet.masses.length) (geometryD7Chunk077Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_rows04 : sliceAll (List.finRange geometryD7Chunk077Packet.masses.length) (geometryD7Chunk077Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_rows05 : sliceAll (List.finRange geometryD7Chunk077Packet.masses.length) (geometryD7Chunk077Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk077_rows_all : sliceLedger (List.finRange geometryD7Chunk077Packet.masses.length) (geometryD7Chunk077Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk077_rows01, geometryD7Chunk077_rows02, geometryD7Chunk077_rows03, geometryD7Chunk077_rows04, geometryD7Chunk077_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_misc : geometryD7Chunk078Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_vertices01 : sliceAll geometryD7Chunk078Packet.geometry.vertices (geometryD7Chunk078Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_vertices02 : sliceAll geometryD7Chunk078Packet.geometry.vertices (geometryD7Chunk078Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_vertices03 : sliceAll geometryD7Chunk078Packet.geometry.vertices (geometryD7Chunk078Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_vertices_all : sliceLedger geometryD7Chunk078Packet.geometry.vertices (geometryD7Chunk078Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk078_vertices01, geometryD7Chunk078_vertices02, geometryD7Chunk078_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_planes01 : sliceAll geometryD7Chunk078Packet.geometry.planes (fun G => G.check geometryD7Chunk078Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_planes02 : sliceAll geometryD7Chunk078Packet.geometry.planes (fun G => G.check geometryD7Chunk078Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_planes03 : sliceAll geometryD7Chunk078Packet.geometry.planes (fun G => G.check geometryD7Chunk078Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_planes04 : sliceAll geometryD7Chunk078Packet.geometry.planes (fun G => G.check geometryD7Chunk078Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_planes_all : sliceLedger geometryD7Chunk078Packet.geometry.planes (fun G => G.check geometryD7Chunk078Packet.geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk078_planes01, geometryD7Chunk078_planes02, geometryD7Chunk078_planes03, geometryD7Chunk078_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_pairs01 : sliceAll (List.range geometryD7Chunk078Packet.geometry.faces.length) geometryD7Chunk078Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_pairs02 : sliceAll (List.range geometryD7Chunk078Packet.geometry.faces.length) geometryD7Chunk078Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_pairs03 : sliceAll (List.range geometryD7Chunk078Packet.geometry.faces.length) geometryD7Chunk078Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_pairs04 : sliceAll (List.range geometryD7Chunk078Packet.geometry.faces.length) geometryD7Chunk078Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_pairs_all : sliceLedger (List.range geometryD7Chunk078Packet.geometry.faces.length) geometryD7Chunk078Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk078_pairs01, geometryD7Chunk078_pairs02, geometryD7Chunk078_pairs03, geometryD7Chunk078_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_rows01 : sliceAll (List.finRange geometryD7Chunk078Packet.masses.length) (geometryD7Chunk078Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_rows02 : sliceAll (List.finRange geometryD7Chunk078Packet.masses.length) (geometryD7Chunk078Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_rows03 : sliceAll (List.finRange geometryD7Chunk078Packet.masses.length) (geometryD7Chunk078Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_rows04 : sliceAll (List.finRange geometryD7Chunk078Packet.masses.length) (geometryD7Chunk078Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_rows05 : sliceAll (List.finRange geometryD7Chunk078Packet.masses.length) (geometryD7Chunk078Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk078_rows_all : sliceLedger (List.finRange geometryD7Chunk078Packet.masses.length) (geometryD7Chunk078Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk078_rows01, geometryD7Chunk078_rows02, geometryD7Chunk078_rows03, geometryD7Chunk078_rows04, geometryD7Chunk078_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_misc : geometryD7Chunk079Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_vertices01 : sliceAll geometryD7Chunk079Packet.geometry.vertices (geometryD7Chunk079Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_vertices02 : sliceAll geometryD7Chunk079Packet.geometry.vertices (geometryD7Chunk079Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_vertices03 : sliceAll geometryD7Chunk079Packet.geometry.vertices (geometryD7Chunk079Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_vertices_all : sliceLedger geometryD7Chunk079Packet.geometry.vertices (geometryD7Chunk079Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk079_vertices01, geometryD7Chunk079_vertices02, geometryD7Chunk079_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_planes01 : sliceAll geometryD7Chunk079Packet.geometry.planes (fun G => G.check geometryD7Chunk079Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_planes02 : sliceAll geometryD7Chunk079Packet.geometry.planes (fun G => G.check geometryD7Chunk079Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_planes03 : sliceAll geometryD7Chunk079Packet.geometry.planes (fun G => G.check geometryD7Chunk079Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_planes_all : sliceLedger geometryD7Chunk079Packet.geometry.planes (fun G => G.check geometryD7Chunk079Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk079_planes01, geometryD7Chunk079_planes02, geometryD7Chunk079_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_pairs01 : sliceAll (List.range geometryD7Chunk079Packet.geometry.faces.length) geometryD7Chunk079Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_pairs02 : sliceAll (List.range geometryD7Chunk079Packet.geometry.faces.length) geometryD7Chunk079Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_pairs03 : sliceAll (List.range geometryD7Chunk079Packet.geometry.faces.length) geometryD7Chunk079Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_pairs_all : sliceLedger (List.range geometryD7Chunk079Packet.geometry.faces.length) geometryD7Chunk079Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk079_pairs01, geometryD7Chunk079_pairs02, geometryD7Chunk079_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_rows01 : sliceAll (List.finRange geometryD7Chunk079Packet.masses.length) (geometryD7Chunk079Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_rows02 : sliceAll (List.finRange geometryD7Chunk079Packet.masses.length) (geometryD7Chunk079Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_rows03 : sliceAll (List.finRange geometryD7Chunk079Packet.masses.length) (geometryD7Chunk079Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_rows04 : sliceAll (List.finRange geometryD7Chunk079Packet.masses.length) (geometryD7Chunk079Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk079_rows_all : sliceLedger (List.finRange geometryD7Chunk079Packet.masses.length) (geometryD7Chunk079Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk079_rows01, geometryD7Chunk079_rows02, geometryD7Chunk079_rows03, geometryD7Chunk079_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_misc : geometryD7Chunk076Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_vertices01 : sliceAll geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_vertices02 : sliceAll geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_vertices03 : sliceAll geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_vertices_all : sliceLedger geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk076_vertices01, geometryD7Chunk076_vertices02, geometryD7Chunk076_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_planes01 : sliceAll geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_planes02 : sliceAll geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_planes03 : sliceAll geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_planes_all : sliceLedger geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk076_planes01, geometryD7Chunk076_planes02, geometryD7Chunk076_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_pairs01 : sliceAll (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_pairs02 : sliceAll (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_pairs03 : sliceAll (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_pairs_all : sliceLedger (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk076_pairs01, geometryD7Chunk076_pairs02, geometryD7Chunk076_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_rows01 : sliceAll (List.finRange geometryD7Chunk076Packet.masses.length) (geometryD7Chunk076Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_rows02 : sliceAll (List.finRange geometryD7Chunk076Packet.masses.length) (geometryD7Chunk076Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_rows03 : sliceAll (List.finRange geometryD7Chunk076Packet.masses.length) (geometryD7Chunk076Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_rows04 : sliceAll (List.finRange geometryD7Chunk076Packet.masses.length) (geometryD7Chunk076Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk076_rows_all : sliceLedger (List.finRange geometryD7Chunk076Packet.masses.length) (geometryD7Chunk076Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk076_rows01, geometryD7Chunk076_rows02, geometryD7Chunk076_rows03, geometryD7Chunk076_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_misc : geometryD7Chunk083Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_vertices01 : sliceAll geometryD7Chunk083Packet.geometry.vertices (geometryD7Chunk083Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_vertices02 : sliceAll geometryD7Chunk083Packet.geometry.vertices (geometryD7Chunk083Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_vertices03 : sliceAll geometryD7Chunk083Packet.geometry.vertices (geometryD7Chunk083Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_vertices_all : sliceLedger geometryD7Chunk083Packet.geometry.vertices (geometryD7Chunk083Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk083_vertices01, geometryD7Chunk083_vertices02, geometryD7Chunk083_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_planes01 : sliceAll geometryD7Chunk083Packet.geometry.planes (fun G => G.check geometryD7Chunk083Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_planes02 : sliceAll geometryD7Chunk083Packet.geometry.planes (fun G => G.check geometryD7Chunk083Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_planes03 : sliceAll geometryD7Chunk083Packet.geometry.planes (fun G => G.check geometryD7Chunk083Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_planes04 : sliceAll geometryD7Chunk083Packet.geometry.planes (fun G => G.check geometryD7Chunk083Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_planes05 : sliceAll geometryD7Chunk083Packet.geometry.planes (fun G => G.check geometryD7Chunk083Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_planes06 : sliceAll geometryD7Chunk083Packet.geometry.planes (fun G => G.check geometryD7Chunk083Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_planes_all : sliceLedger geometryD7Chunk083Packet.geometry.planes (fun G => G.check geometryD7Chunk083Packet.geometry) 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk083_planes01, geometryD7Chunk083_planes02, geometryD7Chunk083_planes03, geometryD7Chunk083_planes04, geometryD7Chunk083_planes05, geometryD7Chunk083_planes06] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs01 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs02 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs03 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs04 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs05 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs06 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs07 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs08 : sliceAll (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 35 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_pairs_all : sliceLedger (List.range geometryD7Chunk083Packet.geometry.faces.length) geometryD7Chunk083Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk083_pairs01, geometryD7Chunk083_pairs02, geometryD7Chunk083_pairs03, geometryD7Chunk083_pairs04, geometryD7Chunk083_pairs05, geometryD7Chunk083_pairs06, geometryD7Chunk083_pairs07, geometryD7Chunk083_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows01 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows02 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows03 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows04 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows05 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows06 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows07 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows08 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows09 : sliceAll (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk083_rows_all : sliceLedger (List.finRange geometryD7Chunk083Packet.masses.length) (geometryD7Chunk083Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk083_rows01, geometryD7Chunk083_rows02, geometryD7Chunk083_rows03, geometryD7Chunk083_rows04, geometryD7Chunk083_rows05, geometryD7Chunk083_rows06, geometryD7Chunk083_rows07, geometryD7Chunk083_rows08, geometryD7Chunk083_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_misc : geometryD7Chunk081Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_vertices01 : sliceAll geometryD7Chunk081Packet.geometry.vertices (geometryD7Chunk081Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_vertices02 : sliceAll geometryD7Chunk081Packet.geometry.vertices (geometryD7Chunk081Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_vertices03 : sliceAll geometryD7Chunk081Packet.geometry.vertices (geometryD7Chunk081Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_vertices_all : sliceLedger geometryD7Chunk081Packet.geometry.vertices (geometryD7Chunk081Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk081_vertices01, geometryD7Chunk081_vertices02, geometryD7Chunk081_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_planes01 : sliceAll geometryD7Chunk081Packet.geometry.planes (fun G => G.check geometryD7Chunk081Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_planes02 : sliceAll geometryD7Chunk081Packet.geometry.planes (fun G => G.check geometryD7Chunk081Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_planes03 : sliceAll geometryD7Chunk081Packet.geometry.planes (fun G => G.check geometryD7Chunk081Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_planes_all : sliceLedger geometryD7Chunk081Packet.geometry.planes (fun G => G.check geometryD7Chunk081Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk081_planes01, geometryD7Chunk081_planes02, geometryD7Chunk081_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_pairs01 : sliceAll (List.range geometryD7Chunk081Packet.geometry.faces.length) geometryD7Chunk081Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_pairs02 : sliceAll (List.range geometryD7Chunk081Packet.geometry.faces.length) geometryD7Chunk081Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_pairs03 : sliceAll (List.range geometryD7Chunk081Packet.geometry.faces.length) geometryD7Chunk081Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_pairs_all : sliceLedger (List.range geometryD7Chunk081Packet.geometry.faces.length) geometryD7Chunk081Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk081_pairs01, geometryD7Chunk081_pairs02, geometryD7Chunk081_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_rows01 : sliceAll (List.finRange geometryD7Chunk081Packet.masses.length) (geometryD7Chunk081Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_rows02 : sliceAll (List.finRange geometryD7Chunk081Packet.masses.length) (geometryD7Chunk081Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_rows03 : sliceAll (List.finRange geometryD7Chunk081Packet.masses.length) (geometryD7Chunk081Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_rows04 : sliceAll (List.finRange geometryD7Chunk081Packet.masses.length) (geometryD7Chunk081Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk081_rows_all : sliceLedger (List.finRange geometryD7Chunk081Packet.masses.length) (geometryD7Chunk081Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk081_rows01, geometryD7Chunk081_rows02, geometryD7Chunk081_rows03, geometryD7Chunk081_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_misc : geometryD7Chunk084Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_vertices01 : sliceAll geometryD7Chunk084Packet.geometry.vertices (geometryD7Chunk084Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_vertices02 : sliceAll geometryD7Chunk084Packet.geometry.vertices (geometryD7Chunk084Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_vertices03 : sliceAll geometryD7Chunk084Packet.geometry.vertices (geometryD7Chunk084Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_vertices_all : sliceLedger geometryD7Chunk084Packet.geometry.vertices (geometryD7Chunk084Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk084_vertices01, geometryD7Chunk084_vertices02, geometryD7Chunk084_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes01 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes02 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes03 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes04 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes05 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes06 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes07 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes08 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes09 : sliceAll geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_planes_all : sliceLedger geometryD7Chunk084Packet.geometry.planes (fun G => G.check geometryD7Chunk084Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk084_planes01, geometryD7Chunk084_planes02, geometryD7Chunk084_planes03, geometryD7Chunk084_planes04, geometryD7Chunk084_planes05, geometryD7Chunk084_planes06, geometryD7Chunk084_planes07, geometryD7Chunk084_planes08, geometryD7Chunk084_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs01 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs02 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs03 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs04 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs05 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs06 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs07 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs08 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs09 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs10 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs11 : sliceAll (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 50 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_pairs_all : sliceLedger (List.range geometryD7Chunk084Packet.geometry.faces.length) geometryD7Chunk084Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk084_pairs01, geometryD7Chunk084_pairs02, geometryD7Chunk084_pairs03, geometryD7Chunk084_pairs04, geometryD7Chunk084_pairs05, geometryD7Chunk084_pairs06, geometryD7Chunk084_pairs07, geometryD7Chunk084_pairs08, geometryD7Chunk084_pairs09, geometryD7Chunk084_pairs10, geometryD7Chunk084_pairs11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows01 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows02 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows03 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows04 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows05 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows06 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows07 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows08 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows09 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows10 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows11 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows12 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows13 : sliceAll (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk084_rows_all : sliceLedger (List.finRange geometryD7Chunk084Packet.masses.length) (geometryD7Chunk084Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk084_rows01, geometryD7Chunk084_rows02, geometryD7Chunk084_rows03, geometryD7Chunk084_rows04, geometryD7Chunk084_rows05, geometryD7Chunk084_rows06, geometryD7Chunk084_rows07, geometryD7Chunk084_rows08, geometryD7Chunk084_rows09, geometryD7Chunk084_rows10, geometryD7Chunk084_rows11, geometryD7Chunk084_rows12, geometryD7Chunk084_rows13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_misc : geometryD7Chunk085Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_vertices01 : sliceAll geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_vertices02 : sliceAll geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_vertices03 : sliceAll geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_vertices_all : sliceLedger geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk085_vertices01, geometryD7Chunk085_vertices02, geometryD7Chunk085_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_planes01 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_planes02 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_planes03 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_planes04 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_planes05 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 16 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_planes_all : sliceLedger geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk085_planes01, geometryD7Chunk085_planes02, geometryD7Chunk085_planes03, geometryD7Chunk085_planes04, geometryD7Chunk085_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs01 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs02 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs03 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs04 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs05 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs06 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs07 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_pairs_all : sliceLedger (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk085_pairs01, geometryD7Chunk085_pairs02, geometryD7Chunk085_pairs03, geometryD7Chunk085_pairs04, geometryD7Chunk085_pairs05, geometryD7Chunk085_pairs06, geometryD7Chunk085_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows01 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows02 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows03 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows04 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows05 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows06 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows07 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows08 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows09 : sliceAll (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk085_rows_all : sliceLedger (List.finRange geometryD7Chunk085Packet.masses.length) (geometryD7Chunk085Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk085_rows01, geometryD7Chunk085_rows02, geometryD7Chunk085_rows03, geometryD7Chunk085_rows04, geometryD7Chunk085_rows05, geometryD7Chunk085_rows06, geometryD7Chunk085_rows07, geometryD7Chunk085_rows08, geometryD7Chunk085_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_misc : geometryD7Chunk087Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_vertices01 : sliceAll geometryD7Chunk087Packet.geometry.vertices (geometryD7Chunk087Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_vertices02 : sliceAll geometryD7Chunk087Packet.geometry.vertices (geometryD7Chunk087Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_vertices03 : sliceAll geometryD7Chunk087Packet.geometry.vertices (geometryD7Chunk087Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_vertices_all : sliceLedger geometryD7Chunk087Packet.geometry.vertices (geometryD7Chunk087Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk087_vertices01, geometryD7Chunk087_vertices02, geometryD7Chunk087_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_planes01 : sliceAll geometryD7Chunk087Packet.geometry.planes (fun G => G.check geometryD7Chunk087Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_planes02 : sliceAll geometryD7Chunk087Packet.geometry.planes (fun G => G.check geometryD7Chunk087Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_planes03 : sliceAll geometryD7Chunk087Packet.geometry.planes (fun G => G.check geometryD7Chunk087Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_planes04 : sliceAll geometryD7Chunk087Packet.geometry.planes (fun G => G.check geometryD7Chunk087Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_planes05 : sliceAll geometryD7Chunk087Packet.geometry.planes (fun G => G.check geometryD7Chunk087Packet.geometry) 16 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_planes_all : sliceLedger geometryD7Chunk087Packet.geometry.planes (fun G => G.check geometryD7Chunk087Packet.geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk087_planes01, geometryD7Chunk087_planes02, geometryD7Chunk087_planes03, geometryD7Chunk087_planes04, geometryD7Chunk087_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_pairs01 : sliceAll (List.range geometryD7Chunk087Packet.geometry.faces.length) geometryD7Chunk087Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_pairs02 : sliceAll (List.range geometryD7Chunk087Packet.geometry.faces.length) geometryD7Chunk087Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_pairs03 : sliceAll (List.range geometryD7Chunk087Packet.geometry.faces.length) geometryD7Chunk087Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_pairs04 : sliceAll (List.range geometryD7Chunk087Packet.geometry.faces.length) geometryD7Chunk087Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_pairs_all : sliceLedger (List.range geometryD7Chunk087Packet.geometry.faces.length) geometryD7Chunk087Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk087_pairs01, geometryD7Chunk087_pairs02, geometryD7Chunk087_pairs03, geometryD7Chunk087_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_rows01 : sliceAll (List.finRange geometryD7Chunk087Packet.masses.length) (geometryD7Chunk087Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_rows02 : sliceAll (List.finRange geometryD7Chunk087Packet.masses.length) (geometryD7Chunk087Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_rows03 : sliceAll (List.finRange geometryD7Chunk087Packet.masses.length) (geometryD7Chunk087Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_rows04 : sliceAll (List.finRange geometryD7Chunk087Packet.masses.length) (geometryD7Chunk087Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_rows05 : sliceAll (List.finRange geometryD7Chunk087Packet.masses.length) (geometryD7Chunk087Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk087_rows_all : sliceLedger (List.finRange geometryD7Chunk087Packet.masses.length) (geometryD7Chunk087Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk087_rows01, geometryD7Chunk087_rows02, geometryD7Chunk087_rows03, geometryD7Chunk087_rows04, geometryD7Chunk087_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_misc : geometryD7Chunk088Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_vertices01 : sliceAll geometryD7Chunk088Packet.geometry.vertices (geometryD7Chunk088Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_vertices02 : sliceAll geometryD7Chunk088Packet.geometry.vertices (geometryD7Chunk088Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_vertices03 : sliceAll geometryD7Chunk088Packet.geometry.vertices (geometryD7Chunk088Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_vertices_all : sliceLedger geometryD7Chunk088Packet.geometry.vertices (geometryD7Chunk088Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk088_vertices01, geometryD7Chunk088_vertices02, geometryD7Chunk088_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_planes01 : sliceAll geometryD7Chunk088Packet.geometry.planes (fun G => G.check geometryD7Chunk088Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_planes02 : sliceAll geometryD7Chunk088Packet.geometry.planes (fun G => G.check geometryD7Chunk088Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_planes_all : sliceLedger geometryD7Chunk088Packet.geometry.planes (fun G => G.check geometryD7Chunk088Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk088_planes01, geometryD7Chunk088_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_pairs01 : sliceAll (List.range geometryD7Chunk088Packet.geometry.faces.length) geometryD7Chunk088Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_pairs02 : sliceAll (List.range geometryD7Chunk088Packet.geometry.faces.length) geometryD7Chunk088Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_pairs03 : sliceAll (List.range geometryD7Chunk088Packet.geometry.faces.length) geometryD7Chunk088Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_pairs_all : sliceLedger (List.range geometryD7Chunk088Packet.geometry.faces.length) geometryD7Chunk088Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk088_pairs01, geometryD7Chunk088_pairs02, geometryD7Chunk088_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_rows01 : sliceAll (List.finRange geometryD7Chunk088Packet.masses.length) (geometryD7Chunk088Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_rows02 : sliceAll (List.finRange geometryD7Chunk088Packet.masses.length) (geometryD7Chunk088Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_rows03 : sliceAll (List.finRange geometryD7Chunk088Packet.masses.length) (geometryD7Chunk088Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_rows04 : sliceAll (List.finRange geometryD7Chunk088Packet.masses.length) (geometryD7Chunk088Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk088_rows_all : sliceLedger (List.finRange geometryD7Chunk088Packet.masses.length) (geometryD7Chunk088Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk088_rows01, geometryD7Chunk088_rows02, geometryD7Chunk088_rows03, geometryD7Chunk088_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_misc : geometryD7Chunk089Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_vertices01 : sliceAll geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_vertices02 : sliceAll geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_vertices03 : sliceAll geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_vertices_all : sliceLedger geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk089_vertices01, geometryD7Chunk089_vertices02, geometryD7Chunk089_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_planes01 : sliceAll geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_planes02 : sliceAll geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_planes03 : sliceAll geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_planes_all : sliceLedger geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk089_planes01, geometryD7Chunk089_planes02, geometryD7Chunk089_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_pairs01 : sliceAll (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_pairs02 : sliceAll (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_pairs03 : sliceAll (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_pairs_all : sliceLedger (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk089_pairs01, geometryD7Chunk089_pairs02, geometryD7Chunk089_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_rows01 : sliceAll (List.finRange geometryD7Chunk089Packet.masses.length) (geometryD7Chunk089Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_rows02 : sliceAll (List.finRange geometryD7Chunk089Packet.masses.length) (geometryD7Chunk089Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_rows03 : sliceAll (List.finRange geometryD7Chunk089Packet.masses.length) (geometryD7Chunk089Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_rows04 : sliceAll (List.finRange geometryD7Chunk089Packet.masses.length) (geometryD7Chunk089Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk089_rows_all : sliceLedger (List.finRange geometryD7Chunk089Packet.masses.length) (geometryD7Chunk089Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk089_rows01, geometryD7Chunk089_rows02, geometryD7Chunk089_rows03, geometryD7Chunk089_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_misc : geometryD7Chunk097Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_vertices01 : sliceAll geometryD7Chunk097Packet.geometry.vertices (geometryD7Chunk097Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_vertices02 : sliceAll geometryD7Chunk097Packet.geometry.vertices (geometryD7Chunk097Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_vertices03 : sliceAll geometryD7Chunk097Packet.geometry.vertices (geometryD7Chunk097Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_vertices_all : sliceLedger geometryD7Chunk097Packet.geometry.vertices (geometryD7Chunk097Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk097_vertices01, geometryD7Chunk097_vertices02, geometryD7Chunk097_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_planes01 : sliceAll geometryD7Chunk097Packet.geometry.planes (fun G => G.check geometryD7Chunk097Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_planes02 : sliceAll geometryD7Chunk097Packet.geometry.planes (fun G => G.check geometryD7Chunk097Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_planes_all : sliceLedger geometryD7Chunk097Packet.geometry.planes (fun G => G.check geometryD7Chunk097Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk097_planes01, geometryD7Chunk097_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_pairs01 : sliceAll (List.range geometryD7Chunk097Packet.geometry.faces.length) geometryD7Chunk097Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_pairs02 : sliceAll (List.range geometryD7Chunk097Packet.geometry.faces.length) geometryD7Chunk097Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_pairs03 : sliceAll (List.range geometryD7Chunk097Packet.geometry.faces.length) geometryD7Chunk097Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_pairs_all : sliceLedger (List.range geometryD7Chunk097Packet.geometry.faces.length) geometryD7Chunk097Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk097_pairs01, geometryD7Chunk097_pairs02, geometryD7Chunk097_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_rows01 : sliceAll (List.finRange geometryD7Chunk097Packet.masses.length) (geometryD7Chunk097Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_rows02 : sliceAll (List.finRange geometryD7Chunk097Packet.masses.length) (geometryD7Chunk097Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_rows03 : sliceAll (List.finRange geometryD7Chunk097Packet.masses.length) (geometryD7Chunk097Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_rows04 : sliceAll (List.finRange geometryD7Chunk097Packet.masses.length) (geometryD7Chunk097Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk097_rows_all : sliceLedger (List.finRange geometryD7Chunk097Packet.masses.length) (geometryD7Chunk097Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk097_rows01, geometryD7Chunk097_rows02, geometryD7Chunk097_rows03, geometryD7Chunk097_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_misc : geometryD7Chunk100Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_vertices01 : sliceAll geometryD7Chunk100Packet.geometry.vertices (geometryD7Chunk100Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_vertices02 : sliceAll geometryD7Chunk100Packet.geometry.vertices (geometryD7Chunk100Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_vertices03 : sliceAll geometryD7Chunk100Packet.geometry.vertices (geometryD7Chunk100Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_vertices_all : sliceLedger geometryD7Chunk100Packet.geometry.vertices (geometryD7Chunk100Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk100_vertices01, geometryD7Chunk100_vertices02, geometryD7Chunk100_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_planes01 : sliceAll geometryD7Chunk100Packet.geometry.planes (fun G => G.check geometryD7Chunk100Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_planes02 : sliceAll geometryD7Chunk100Packet.geometry.planes (fun G => G.check geometryD7Chunk100Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_planes03 : sliceAll geometryD7Chunk100Packet.geometry.planes (fun G => G.check geometryD7Chunk100Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_planes04 : sliceAll geometryD7Chunk100Packet.geometry.planes (fun G => G.check geometryD7Chunk100Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_planes_all : sliceLedger geometryD7Chunk100Packet.geometry.planes (fun G => G.check geometryD7Chunk100Packet.geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk100_planes01, geometryD7Chunk100_planes02, geometryD7Chunk100_planes03, geometryD7Chunk100_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_pairs01 : sliceAll (List.range geometryD7Chunk100Packet.geometry.faces.length) geometryD7Chunk100Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_pairs02 : sliceAll (List.range geometryD7Chunk100Packet.geometry.faces.length) geometryD7Chunk100Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_pairs03 : sliceAll (List.range geometryD7Chunk100Packet.geometry.faces.length) geometryD7Chunk100Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_pairs04 : sliceAll (List.range geometryD7Chunk100Packet.geometry.faces.length) geometryD7Chunk100Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_pairs_all : sliceLedger (List.range geometryD7Chunk100Packet.geometry.faces.length) geometryD7Chunk100Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk100_pairs01, geometryD7Chunk100_pairs02, geometryD7Chunk100_pairs03, geometryD7Chunk100_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_rows01 : sliceAll (List.finRange geometryD7Chunk100Packet.masses.length) (geometryD7Chunk100Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_rows02 : sliceAll (List.finRange geometryD7Chunk100Packet.masses.length) (geometryD7Chunk100Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_rows03 : sliceAll (List.finRange geometryD7Chunk100Packet.masses.length) (geometryD7Chunk100Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_rows04 : sliceAll (List.finRange geometryD7Chunk100Packet.masses.length) (geometryD7Chunk100Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_rows05 : sliceAll (List.finRange geometryD7Chunk100Packet.masses.length) (geometryD7Chunk100Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk100_rows_all : sliceLedger (List.finRange geometryD7Chunk100Packet.masses.length) (geometryD7Chunk100Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk100_rows01, geometryD7Chunk100_rows02, geometryD7Chunk100_rows03, geometryD7Chunk100_rows04, geometryD7Chunk100_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_misc : geometryD7Chunk102Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_vertices01 : sliceAll geometryD7Chunk102Packet.geometry.vertices (geometryD7Chunk102Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_vertices02 : sliceAll geometryD7Chunk102Packet.geometry.vertices (geometryD7Chunk102Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_vertices03 : sliceAll geometryD7Chunk102Packet.geometry.vertices (geometryD7Chunk102Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_vertices_all : sliceLedger geometryD7Chunk102Packet.geometry.vertices (geometryD7Chunk102Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk102_vertices01, geometryD7Chunk102_vertices02, geometryD7Chunk102_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_planes01 : sliceAll geometryD7Chunk102Packet.geometry.planes (fun G => G.check geometryD7Chunk102Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_planes02 : sliceAll geometryD7Chunk102Packet.geometry.planes (fun G => G.check geometryD7Chunk102Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_planes_all : sliceLedger geometryD7Chunk102Packet.geometry.planes (fun G => G.check geometryD7Chunk102Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk102_planes01, geometryD7Chunk102_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_pairs01 : sliceAll (List.range geometryD7Chunk102Packet.geometry.faces.length) geometryD7Chunk102Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_pairs02 : sliceAll (List.range geometryD7Chunk102Packet.geometry.faces.length) geometryD7Chunk102Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_pairs03 : sliceAll (List.range geometryD7Chunk102Packet.geometry.faces.length) geometryD7Chunk102Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_pairs_all : sliceLedger (List.range geometryD7Chunk102Packet.geometry.faces.length) geometryD7Chunk102Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk102_pairs01, geometryD7Chunk102_pairs02, geometryD7Chunk102_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_rows01 : sliceAll (List.finRange geometryD7Chunk102Packet.masses.length) (geometryD7Chunk102Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_rows02 : sliceAll (List.finRange geometryD7Chunk102Packet.masses.length) (geometryD7Chunk102Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_rows03 : sliceAll (List.finRange geometryD7Chunk102Packet.masses.length) (geometryD7Chunk102Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_rows04 : sliceAll (List.finRange geometryD7Chunk102Packet.masses.length) (geometryD7Chunk102Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk102_rows_all : sliceLedger (List.finRange geometryD7Chunk102Packet.masses.length) (geometryD7Chunk102Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk102_rows01, geometryD7Chunk102_rows02, geometryD7Chunk102_rows03, geometryD7Chunk102_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_misc : geometryD7Chunk104Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_vertices01 : sliceAll geometryD7Chunk104Packet.geometry.vertices (geometryD7Chunk104Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_vertices02 : sliceAll geometryD7Chunk104Packet.geometry.vertices (geometryD7Chunk104Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_vertices03 : sliceAll geometryD7Chunk104Packet.geometry.vertices (geometryD7Chunk104Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_vertices_all : sliceLedger geometryD7Chunk104Packet.geometry.vertices (geometryD7Chunk104Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk104_vertices01, geometryD7Chunk104_vertices02, geometryD7Chunk104_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_planes01 : sliceAll geometryD7Chunk104Packet.geometry.planes (fun G => G.check geometryD7Chunk104Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_planes02 : sliceAll geometryD7Chunk104Packet.geometry.planes (fun G => G.check geometryD7Chunk104Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_planes03 : sliceAll geometryD7Chunk104Packet.geometry.planes (fun G => G.check geometryD7Chunk104Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_planes_all : sliceLedger geometryD7Chunk104Packet.geometry.planes (fun G => G.check geometryD7Chunk104Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk104_planes01, geometryD7Chunk104_planes02, geometryD7Chunk104_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_pairs01 : sliceAll (List.range geometryD7Chunk104Packet.geometry.faces.length) geometryD7Chunk104Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_pairs02 : sliceAll (List.range geometryD7Chunk104Packet.geometry.faces.length) geometryD7Chunk104Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_pairs03 : sliceAll (List.range geometryD7Chunk104Packet.geometry.faces.length) geometryD7Chunk104Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_pairs04 : sliceAll (List.range geometryD7Chunk104Packet.geometry.faces.length) geometryD7Chunk104Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_pairs_all : sliceLedger (List.range geometryD7Chunk104Packet.geometry.faces.length) geometryD7Chunk104Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk104_pairs01, geometryD7Chunk104_pairs02, geometryD7Chunk104_pairs03, geometryD7Chunk104_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_rows01 : sliceAll (List.finRange geometryD7Chunk104Packet.masses.length) (geometryD7Chunk104Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_rows02 : sliceAll (List.finRange geometryD7Chunk104Packet.masses.length) (geometryD7Chunk104Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_rows03 : sliceAll (List.finRange geometryD7Chunk104Packet.masses.length) (geometryD7Chunk104Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_rows04 : sliceAll (List.finRange geometryD7Chunk104Packet.masses.length) (geometryD7Chunk104Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_rows05 : sliceAll (List.finRange geometryD7Chunk104Packet.masses.length) (geometryD7Chunk104Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk104_rows_all : sliceLedger (List.finRange geometryD7Chunk104Packet.masses.length) (geometryD7Chunk104Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk104_rows01, geometryD7Chunk104_rows02, geometryD7Chunk104_rows03, geometryD7Chunk104_rows04, geometryD7Chunk104_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_misc : geometryD7Chunk117Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_vertices01 : sliceAll geometryD7Chunk117Packet.geometry.vertices (geometryD7Chunk117Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_vertices02 : sliceAll geometryD7Chunk117Packet.geometry.vertices (geometryD7Chunk117Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_vertices03 : sliceAll geometryD7Chunk117Packet.geometry.vertices (geometryD7Chunk117Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_vertices_all : sliceLedger geometryD7Chunk117Packet.geometry.vertices (geometryD7Chunk117Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk117_vertices01, geometryD7Chunk117_vertices02, geometryD7Chunk117_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_planes01 : sliceAll geometryD7Chunk117Packet.geometry.planes (fun G => G.check geometryD7Chunk117Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_planes02 : sliceAll geometryD7Chunk117Packet.geometry.planes (fun G => G.check geometryD7Chunk117Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_planes03 : sliceAll geometryD7Chunk117Packet.geometry.planes (fun G => G.check geometryD7Chunk117Packet.geometry) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_planes_all : sliceLedger geometryD7Chunk117Packet.geometry.planes (fun G => G.check geometryD7Chunk117Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk117_planes01, geometryD7Chunk117_planes02, geometryD7Chunk117_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_pairs01 : sliceAll (List.range geometryD7Chunk117Packet.geometry.faces.length) geometryD7Chunk117Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_pairs02 : sliceAll (List.range geometryD7Chunk117Packet.geometry.faces.length) geometryD7Chunk117Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_pairs03 : sliceAll (List.range geometryD7Chunk117Packet.geometry.faces.length) geometryD7Chunk117Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_pairs_all : sliceLedger (List.range geometryD7Chunk117Packet.geometry.faces.length) geometryD7Chunk117Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk117_pairs01, geometryD7Chunk117_pairs02, geometryD7Chunk117_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_rows01 : sliceAll (List.finRange geometryD7Chunk117Packet.masses.length) (geometryD7Chunk117Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_rows02 : sliceAll (List.finRange geometryD7Chunk117Packet.masses.length) (geometryD7Chunk117Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_rows03 : sliceAll (List.finRange geometryD7Chunk117Packet.masses.length) (geometryD7Chunk117Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_rows04 : sliceAll (List.finRange geometryD7Chunk117Packet.masses.length) (geometryD7Chunk117Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk117_rows_all : sliceLedger (List.finRange geometryD7Chunk117Packet.masses.length) (geometryD7Chunk117Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk117_rows01, geometryD7Chunk117_rows02, geometryD7Chunk117_rows03, geometryD7Chunk117_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_misc : geometryD7Chunk118Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_vertices01 : sliceAll geometryD7Chunk118Packet.geometry.vertices (geometryD7Chunk118Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_vertices02 : sliceAll geometryD7Chunk118Packet.geometry.vertices (geometryD7Chunk118Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_vertices03 : sliceAll geometryD7Chunk118Packet.geometry.vertices (geometryD7Chunk118Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_vertices_all : sliceLedger geometryD7Chunk118Packet.geometry.vertices (geometryD7Chunk118Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk118_vertices01, geometryD7Chunk118_vertices02, geometryD7Chunk118_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_planes01 : sliceAll geometryD7Chunk118Packet.geometry.planes (fun G => G.check geometryD7Chunk118Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_planes02 : sliceAll geometryD7Chunk118Packet.geometry.planes (fun G => G.check geometryD7Chunk118Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_planes03 : sliceAll geometryD7Chunk118Packet.geometry.planes (fun G => G.check geometryD7Chunk118Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_planes_all : sliceLedger geometryD7Chunk118Packet.geometry.planes (fun G => G.check geometryD7Chunk118Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk118_planes01, geometryD7Chunk118_planes02, geometryD7Chunk118_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_pairs01 : sliceAll (List.range geometryD7Chunk118Packet.geometry.faces.length) geometryD7Chunk118Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_pairs02 : sliceAll (List.range geometryD7Chunk118Packet.geometry.faces.length) geometryD7Chunk118Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_pairs03 : sliceAll (List.range geometryD7Chunk118Packet.geometry.faces.length) geometryD7Chunk118Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_pairs04 : sliceAll (List.range geometryD7Chunk118Packet.geometry.faces.length) geometryD7Chunk118Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_pairs_all : sliceLedger (List.range geometryD7Chunk118Packet.geometry.faces.length) geometryD7Chunk118Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk118_pairs01, geometryD7Chunk118_pairs02, geometryD7Chunk118_pairs03, geometryD7Chunk118_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_rows01 : sliceAll (List.finRange geometryD7Chunk118Packet.masses.length) (geometryD7Chunk118Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_rows02 : sliceAll (List.finRange geometryD7Chunk118Packet.masses.length) (geometryD7Chunk118Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_rows03 : sliceAll (List.finRange geometryD7Chunk118Packet.masses.length) (geometryD7Chunk118Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_rows04 : sliceAll (List.finRange geometryD7Chunk118Packet.masses.length) (geometryD7Chunk118Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_rows05 : sliceAll (List.finRange geometryD7Chunk118Packet.masses.length) (geometryD7Chunk118Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk118_rows_all : sliceLedger (List.finRange geometryD7Chunk118Packet.masses.length) (geometryD7Chunk118Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk118_rows01, geometryD7Chunk118_rows02, geometryD7Chunk118_rows03, geometryD7Chunk118_rows04, geometryD7Chunk118_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_misc : geometryD7Chunk116Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_vertices01 : sliceAll geometryD7Chunk116Packet.geometry.vertices (geometryD7Chunk116Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_vertices02 : sliceAll geometryD7Chunk116Packet.geometry.vertices (geometryD7Chunk116Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_vertices03 : sliceAll geometryD7Chunk116Packet.geometry.vertices (geometryD7Chunk116Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_vertices_all : sliceLedger geometryD7Chunk116Packet.geometry.vertices (geometryD7Chunk116Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk116_vertices01, geometryD7Chunk116_vertices02, geometryD7Chunk116_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_planes01 : sliceAll geometryD7Chunk116Packet.geometry.planes (fun G => G.check geometryD7Chunk116Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_planes02 : sliceAll geometryD7Chunk116Packet.geometry.planes (fun G => G.check geometryD7Chunk116Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_planes03 : sliceAll geometryD7Chunk116Packet.geometry.planes (fun G => G.check geometryD7Chunk116Packet.geometry) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_planes_all : sliceLedger geometryD7Chunk116Packet.geometry.planes (fun G => G.check geometryD7Chunk116Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk116_planes01, geometryD7Chunk116_planes02, geometryD7Chunk116_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_pairs01 : sliceAll (List.range geometryD7Chunk116Packet.geometry.faces.length) geometryD7Chunk116Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_pairs02 : sliceAll (List.range geometryD7Chunk116Packet.geometry.faces.length) geometryD7Chunk116Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_pairs03 : sliceAll (List.range geometryD7Chunk116Packet.geometry.faces.length) geometryD7Chunk116Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_pairs_all : sliceLedger (List.range geometryD7Chunk116Packet.geometry.faces.length) geometryD7Chunk116Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk116_pairs01, geometryD7Chunk116_pairs02, geometryD7Chunk116_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_rows01 : sliceAll (List.finRange geometryD7Chunk116Packet.masses.length) (geometryD7Chunk116Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_rows02 : sliceAll (List.finRange geometryD7Chunk116Packet.masses.length) (geometryD7Chunk116Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_rows03 : sliceAll (List.finRange geometryD7Chunk116Packet.masses.length) (geometryD7Chunk116Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_rows04 : sliceAll (List.finRange geometryD7Chunk116Packet.masses.length) (geometryD7Chunk116Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk116_rows_all : sliceLedger (List.finRange geometryD7Chunk116Packet.masses.length) (geometryD7Chunk116Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk116_rows01, geometryD7Chunk116_rows02, geometryD7Chunk116_rows03, geometryD7Chunk116_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_misc : geometryD7Chunk124Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_vertices01 : sliceAll geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_vertices02 : sliceAll geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_vertices03 : sliceAll geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_vertices_all : sliceLedger geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk124_vertices01, geometryD7Chunk124_vertices02, geometryD7Chunk124_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_planes01 : sliceAll geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_planes02 : sliceAll geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_planes03 : sliceAll geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_planes_all : sliceLedger geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk124_planes01, geometryD7Chunk124_planes02, geometryD7Chunk124_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_pairs01 : sliceAll (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_pairs02 : sliceAll (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_pairs03 : sliceAll (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 10 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_pairs_all : sliceLedger (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 0 [5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk124_pairs01, geometryD7Chunk124_pairs02, geometryD7Chunk124_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_rows01 : sliceAll (List.finRange geometryD7Chunk124Packet.masses.length) (geometryD7Chunk124Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_rows02 : sliceAll (List.finRange geometryD7Chunk124Packet.masses.length) (geometryD7Chunk124Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_rows03 : sliceAll (List.finRange geometryD7Chunk124Packet.masses.length) (geometryD7Chunk124Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk124_rows_all : sliceLedger (List.finRange geometryD7Chunk124Packet.masses.length) (geometryD7Chunk124Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk124_rows01, geometryD7Chunk124_rows02, geometryD7Chunk124_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_misc : geometryD7Chunk121Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_vertices01 : sliceAll geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_vertices02 : sliceAll geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_vertices03 : sliceAll geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_vertices_all : sliceLedger geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk121_vertices01, geometryD7Chunk121_vertices02, geometryD7Chunk121_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_planes01 : sliceAll geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_planes02 : sliceAll geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_planes03 : sliceAll geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_planes_all : sliceLedger geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk121_planes01, geometryD7Chunk121_planes02, geometryD7Chunk121_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_pairs01 : sliceAll (List.range geometryD7Chunk121Packet.geometry.faces.length) geometryD7Chunk121Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_pairs02 : sliceAll (List.range geometryD7Chunk121Packet.geometry.faces.length) geometryD7Chunk121Packet.pairTests 5 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_pairs_all : sliceLedger (List.range geometryD7Chunk121Packet.geometry.faces.length) geometryD7Chunk121Packet.pairTests 0 [5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk121_pairs01, geometryD7Chunk121_pairs02] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_rows01 : sliceAll (List.finRange geometryD7Chunk121Packet.masses.length) (geometryD7Chunk121Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_rows02 : sliceAll (List.finRange geometryD7Chunk121Packet.masses.length) (geometryD7Chunk121Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_rows03 : sliceAll (List.finRange geometryD7Chunk121Packet.masses.length) (geometryD7Chunk121Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk121_rows_all : sliceLedger (List.finRange geometryD7Chunk121Packet.masses.length) (geometryD7Chunk121Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk121_rows01, geometryD7Chunk121_rows02, geometryD7Chunk121_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_misc : geometryD7Chunk127Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_vertices01 : sliceAll geometryD7Chunk127Packet.geometry.vertices (geometryD7Chunk127Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_vertices02 : sliceAll geometryD7Chunk127Packet.geometry.vertices (geometryD7Chunk127Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_vertices03 : sliceAll geometryD7Chunk127Packet.geometry.vertices (geometryD7Chunk127Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_vertices_all : sliceLedger geometryD7Chunk127Packet.geometry.vertices (geometryD7Chunk127Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk127_vertices01, geometryD7Chunk127_vertices02, geometryD7Chunk127_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_planes01 : sliceAll geometryD7Chunk127Packet.geometry.planes (fun G => G.check geometryD7Chunk127Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_planes02 : sliceAll geometryD7Chunk127Packet.geometry.planes (fun G => G.check geometryD7Chunk127Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_planes03 : sliceAll geometryD7Chunk127Packet.geometry.planes (fun G => G.check geometryD7Chunk127Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_planes04 : sliceAll geometryD7Chunk127Packet.geometry.planes (fun G => G.check geometryD7Chunk127Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_planes05 : sliceAll geometryD7Chunk127Packet.geometry.planes (fun G => G.check geometryD7Chunk127Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_planes06 : sliceAll geometryD7Chunk127Packet.geometry.planes (fun G => G.check geometryD7Chunk127Packet.geometry) 20 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_planes_all : sliceLedger geometryD7Chunk127Packet.geometry.planes (fun G => G.check geometryD7Chunk127Packet.geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk127_planes01, geometryD7Chunk127_planes02, geometryD7Chunk127_planes03, geometryD7Chunk127_planes04, geometryD7Chunk127_planes05, geometryD7Chunk127_planes06] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_pairs01 : sliceAll (List.range geometryD7Chunk127Packet.geometry.faces.length) geometryD7Chunk127Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_pairs02 : sliceAll (List.range geometryD7Chunk127Packet.geometry.faces.length) geometryD7Chunk127Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_pairs03 : sliceAll (List.range geometryD7Chunk127Packet.geometry.faces.length) geometryD7Chunk127Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_pairs04 : sliceAll (List.range geometryD7Chunk127Packet.geometry.faces.length) geometryD7Chunk127Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_pairs05 : sliceAll (List.range geometryD7Chunk127Packet.geometry.faces.length) geometryD7Chunk127Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_pairs06 : sliceAll (List.range geometryD7Chunk127Packet.geometry.faces.length) geometryD7Chunk127Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_pairs_all : sliceLedger (List.range geometryD7Chunk127Packet.geometry.faces.length) geometryD7Chunk127Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk127_pairs01, geometryD7Chunk127_pairs02, geometryD7Chunk127_pairs03, geometryD7Chunk127_pairs04, geometryD7Chunk127_pairs05, geometryD7Chunk127_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows01 : sliceAll (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows02 : sliceAll (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows03 : sliceAll (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows04 : sliceAll (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows05 : sliceAll (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows06 : sliceAll (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows07 : sliceAll (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk127_rows_all : sliceLedger (List.finRange geometryD7Chunk127Packet.masses.length) (geometryD7Chunk127Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk127_rows01, geometryD7Chunk127_rows02, geometryD7Chunk127_rows03, geometryD7Chunk127_rows04, geometryD7Chunk127_rows05, geometryD7Chunk127_rows06, geometryD7Chunk127_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_misc : geometryD7Chunk128Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_vertices01 : sliceAll geometryD7Chunk128Packet.geometry.vertices (geometryD7Chunk128Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_vertices02 : sliceAll geometryD7Chunk128Packet.geometry.vertices (geometryD7Chunk128Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_vertices_all : sliceLedger geometryD7Chunk128Packet.geometry.vertices (geometryD7Chunk128Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk128_vertices01, geometryD7Chunk128_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_planes01 : sliceAll geometryD7Chunk128Packet.geometry.planes (fun G => G.check geometryD7Chunk128Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_planes02 : sliceAll geometryD7Chunk128Packet.geometry.planes (fun G => G.check geometryD7Chunk128Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_planes_all : sliceLedger geometryD7Chunk128Packet.geometry.planes (fun G => G.check geometryD7Chunk128Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk128_planes01, geometryD7Chunk128_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_pairs01 : sliceAll (List.range geometryD7Chunk128Packet.geometry.faces.length) geometryD7Chunk128Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_pairs02 : sliceAll (List.range geometryD7Chunk128Packet.geometry.faces.length) geometryD7Chunk128Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_pairs03 : sliceAll (List.range geometryD7Chunk128Packet.geometry.faces.length) geometryD7Chunk128Packet.pairTests 10 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_pairs_all : sliceLedger (List.range geometryD7Chunk128Packet.geometry.faces.length) geometryD7Chunk128Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk128_pairs01, geometryD7Chunk128_pairs02, geometryD7Chunk128_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_rows01 : sliceAll (List.finRange geometryD7Chunk128Packet.masses.length) (geometryD7Chunk128Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_rows02 : sliceAll (List.finRange geometryD7Chunk128Packet.masses.length) (geometryD7Chunk128Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_rows03 : sliceAll (List.finRange geometryD7Chunk128Packet.masses.length) (geometryD7Chunk128Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk128_rows_all : sliceLedger (List.finRange geometryD7Chunk128Packet.masses.length) (geometryD7Chunk128Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk128_rows01, geometryD7Chunk128_rows02, geometryD7Chunk128_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_misc : geometryD7Chunk132Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_vertices01 : sliceAll geometryD7Chunk132Packet.geometry.vertices (geometryD7Chunk132Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_vertices02 : sliceAll geometryD7Chunk132Packet.geometry.vertices (geometryD7Chunk132Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_vertices03 : sliceAll geometryD7Chunk132Packet.geometry.vertices (geometryD7Chunk132Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_vertices_all : sliceLedger geometryD7Chunk132Packet.geometry.vertices (geometryD7Chunk132Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk132_vertices01, geometryD7Chunk132_vertices02, geometryD7Chunk132_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_planes01 : sliceAll geometryD7Chunk132Packet.geometry.planes (fun G => G.check geometryD7Chunk132Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_planes02 : sliceAll geometryD7Chunk132Packet.geometry.planes (fun G => G.check geometryD7Chunk132Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_planes03 : sliceAll geometryD7Chunk132Packet.geometry.planes (fun G => G.check geometryD7Chunk132Packet.geometry) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_planes_all : sliceLedger geometryD7Chunk132Packet.geometry.planes (fun G => G.check geometryD7Chunk132Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk132_planes01, geometryD7Chunk132_planes02, geometryD7Chunk132_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_pairs01 : sliceAll (List.range geometryD7Chunk132Packet.geometry.faces.length) geometryD7Chunk132Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_pairs02 : sliceAll (List.range geometryD7Chunk132Packet.geometry.faces.length) geometryD7Chunk132Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_pairs03 : sliceAll (List.range geometryD7Chunk132Packet.geometry.faces.length) geometryD7Chunk132Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_pairs_all : sliceLedger (List.range geometryD7Chunk132Packet.geometry.faces.length) geometryD7Chunk132Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk132_pairs01, geometryD7Chunk132_pairs02, geometryD7Chunk132_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_rows01 : sliceAll (List.finRange geometryD7Chunk132Packet.masses.length) (geometryD7Chunk132Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_rows02 : sliceAll (List.finRange geometryD7Chunk132Packet.masses.length) (geometryD7Chunk132Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_rows03 : sliceAll (List.finRange geometryD7Chunk132Packet.masses.length) (geometryD7Chunk132Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_rows04 : sliceAll (List.finRange geometryD7Chunk132Packet.masses.length) (geometryD7Chunk132Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk132_rows_all : sliceLedger (List.finRange geometryD7Chunk132Packet.masses.length) (geometryD7Chunk132Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk132_rows01, geometryD7Chunk132_rows02, geometryD7Chunk132_rows03, geometryD7Chunk132_rows04] <;> decide

end Goldbach.DS6.Finite
