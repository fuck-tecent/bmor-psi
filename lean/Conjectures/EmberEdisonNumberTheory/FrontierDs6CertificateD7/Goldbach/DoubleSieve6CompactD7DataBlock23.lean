import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock14
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock15
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock9
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6Data225SampleChecks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock16
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock17

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock23 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_misc : geometryD7Chunk172Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_vertices01 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_vertices02 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_vertices03 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_vertices04 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_vertices_all : sliceLedger geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 0 [7, 7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk172_vertices01, geometryD7Chunk172_vertices02, geometryD7Chunk172_vertices03, geometryD7Chunk172_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes01 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes02 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes03 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes04 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes05 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes06 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes07 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes08 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes09 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes10 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes11 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes12 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes13 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes14 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes15 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes16 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes17 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes18 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 68 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_planes_all : sliceLedger geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk172_planes01, geometryD7Chunk172_planes02, geometryD7Chunk172_planes03, geometryD7Chunk172_planes04, geometryD7Chunk172_planes05, geometryD7Chunk172_planes06, geometryD7Chunk172_planes07, geometryD7Chunk172_planes08, geometryD7Chunk172_planes09, geometryD7Chunk172_planes10, geometryD7Chunk172_planes11, geometryD7Chunk172_planes12, geometryD7Chunk172_planes13, geometryD7Chunk172_planes14, geometryD7Chunk172_planes15, geometryD7Chunk172_planes16, geometryD7Chunk172_planes17, geometryD7Chunk172_planes18] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs01 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs02 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs03 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs04 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs05 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs06 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs07 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs08 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs09 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs10 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs11 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs12 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs13 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 60 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs14 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 65 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_pairs_all : sliceLedger (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk172_pairs01, geometryD7Chunk172_pairs02, geometryD7Chunk172_pairs03, geometryD7Chunk172_pairs04, geometryD7Chunk172_pairs05, geometryD7Chunk172_pairs06, geometryD7Chunk172_pairs07, geometryD7Chunk172_pairs08, geometryD7Chunk172_pairs09, geometryD7Chunk172_pairs10, geometryD7Chunk172_pairs11, geometryD7Chunk172_pairs12, geometryD7Chunk172_pairs13, geometryD7Chunk172_pairs14] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows01 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows02 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows03 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows04 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows05 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows06 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows07 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows08 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows09 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows10 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows11 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows12 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows13 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows14 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows15 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows16 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows17 : sliceAll (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 64 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk172_rows_all : sliceLedger (List.finRange geometryD7Chunk172Packet.masses.length) (geometryD7Chunk172Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk172_rows01, geometryD7Chunk172_rows02, geometryD7Chunk172_rows03, geometryD7Chunk172_rows04, geometryD7Chunk172_rows05, geometryD7Chunk172_rows06, geometryD7Chunk172_rows07, geometryD7Chunk172_rows08, geometryD7Chunk172_rows09, geometryD7Chunk172_rows10, geometryD7Chunk172_rows11, geometryD7Chunk172_rows12, geometryD7Chunk172_rows13, geometryD7Chunk172_rows14, geometryD7Chunk172_rows15, geometryD7Chunk172_rows16, geometryD7Chunk172_rows17] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_misc : geometryD7Chunk171Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_vertices01 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_vertices02 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_vertices03 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_vertices04 : sliceAll geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_vertices_all : sliceLedger geometryD7Chunk171Packet.geometry.vertices (geometryD7Chunk171Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk171_vertices01, geometryD7Chunk171_vertices02, geometryD7Chunk171_vertices03, geometryD7Chunk171_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes01 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes02 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes03 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes04 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes05 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes06 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes07 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes08 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes09 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes10 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes11 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes12 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes13 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes14 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes15 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes16 : sliceAll geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 60 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_planes_all : sliceLedger geometryD7Chunk171Packet.geometry.planes (fun G => G.check geometryD7Chunk171Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk171_planes01, geometryD7Chunk171_planes02, geometryD7Chunk171_planes03, geometryD7Chunk171_planes04, geometryD7Chunk171_planes05, geometryD7Chunk171_planes06, geometryD7Chunk171_planes07, geometryD7Chunk171_planes08, geometryD7Chunk171_planes09, geometryD7Chunk171_planes10, geometryD7Chunk171_planes11, geometryD7Chunk171_planes12, geometryD7Chunk171_planes13, geometryD7Chunk171_planes14, geometryD7Chunk171_planes15, geometryD7Chunk171_planes16] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs01 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs02 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs03 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs04 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs05 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs06 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs07 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs08 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs09 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs10 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs11 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs12 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs13 : sliceAll (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 60 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_pairs_all : sliceLedger (List.range geometryD7Chunk171Packet.geometry.faces.length) geometryD7Chunk171Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk171_pairs01, geometryD7Chunk171_pairs02, geometryD7Chunk171_pairs03, geometryD7Chunk171_pairs04, geometryD7Chunk171_pairs05, geometryD7Chunk171_pairs06, geometryD7Chunk171_pairs07, geometryD7Chunk171_pairs08, geometryD7Chunk171_pairs09, geometryD7Chunk171_pairs10, geometryD7Chunk171_pairs11, geometryD7Chunk171_pairs12, geometryD7Chunk171_pairs13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows01 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows02 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows03 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows04 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows05 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows06 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows07 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows08 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows09 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows10 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows11 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows12 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows13 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows14 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows15 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows16 : sliceAll (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk171_rows_all : sliceLedger (List.finRange geometryD7Chunk171Packet.masses.length) (geometryD7Chunk171Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk171_rows01, geometryD7Chunk171_rows02, geometryD7Chunk171_rows03, geometryD7Chunk171_rows04, geometryD7Chunk171_rows05, geometryD7Chunk171_rows06, geometryD7Chunk171_rows07, geometryD7Chunk171_rows08, geometryD7Chunk171_rows09, geometryD7Chunk171_rows10, geometryD7Chunk171_rows11, geometryD7Chunk171_rows12, geometryD7Chunk171_rows13, geometryD7Chunk171_rows14, geometryD7Chunk171_rows15, geometryD7Chunk171_rows16] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_misc : geometryD7Chunk173Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_vertices01 : sliceAll geometryD7Chunk173Packet.geometry.vertices (geometryD7Chunk173Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_vertices02 : sliceAll geometryD7Chunk173Packet.geometry.vertices (geometryD7Chunk173Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_vertices03 : sliceAll geometryD7Chunk173Packet.geometry.vertices (geometryD7Chunk173Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_vertices_all : sliceLedger geometryD7Chunk173Packet.geometry.vertices (geometryD7Chunk173Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk173_vertices01, geometryD7Chunk173_vertices02, geometryD7Chunk173_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes01 : sliceAll geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes02 : sliceAll geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes03 : sliceAll geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes04 : sliceAll geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes05 : sliceAll geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes06 : sliceAll geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes07 : sliceAll geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_planes_all : sliceLedger geometryD7Chunk173Packet.geometry.planes (fun G => G.check geometryD7Chunk173Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk173_planes01, geometryD7Chunk173_planes02, geometryD7Chunk173_planes03, geometryD7Chunk173_planes04, geometryD7Chunk173_planes05, geometryD7Chunk173_planes06, geometryD7Chunk173_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs01 : sliceAll (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs02 : sliceAll (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs03 : sliceAll (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs04 : sliceAll (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs05 : sliceAll (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs06 : sliceAll (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs07 : sliceAll (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 30 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_pairs_all : sliceLedger (List.range geometryD7Chunk173Packet.geometry.faces.length) geometryD7Chunk173Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk173_pairs01, geometryD7Chunk173_pairs02, geometryD7Chunk173_pairs03, geometryD7Chunk173_pairs04, geometryD7Chunk173_pairs05, geometryD7Chunk173_pairs06, geometryD7Chunk173_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows01 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows02 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows03 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows04 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows05 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows06 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows07 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows08 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows09 : sliceAll (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk173_rows_all : sliceLedger (List.finRange geometryD7Chunk173Packet.masses.length) (geometryD7Chunk173Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk173_rows01, geometryD7Chunk173_rows02, geometryD7Chunk173_rows03, geometryD7Chunk173_rows04, geometryD7Chunk173_rows05, geometryD7Chunk173_rows06, geometryD7Chunk173_rows07, geometryD7Chunk173_rows08, geometryD7Chunk173_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_misc : geometryD7Chunk175Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_vertices01 : sliceAll geometryD7Chunk175Packet.geometry.vertices (geometryD7Chunk175Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_vertices02 : sliceAll geometryD7Chunk175Packet.geometry.vertices (geometryD7Chunk175Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_vertices03 : sliceAll geometryD7Chunk175Packet.geometry.vertices (geometryD7Chunk175Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_vertices_all : sliceLedger geometryD7Chunk175Packet.geometry.vertices (geometryD7Chunk175Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk175_vertices01, geometryD7Chunk175_vertices02, geometryD7Chunk175_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes01 : sliceAll geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes02 : sliceAll geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes03 : sliceAll geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes04 : sliceAll geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes05 : sliceAll geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes06 : sliceAll geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes07 : sliceAll geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_planes_all : sliceLedger geometryD7Chunk175Packet.geometry.planes (fun G => G.check geometryD7Chunk175Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk175_planes01, geometryD7Chunk175_planes02, geometryD7Chunk175_planes03, geometryD7Chunk175_planes04, geometryD7Chunk175_planes05, geometryD7Chunk175_planes06, geometryD7Chunk175_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_pairs01 : sliceAll (List.range geometryD7Chunk175Packet.geometry.faces.length) geometryD7Chunk175Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_pairs02 : sliceAll (List.range geometryD7Chunk175Packet.geometry.faces.length) geometryD7Chunk175Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_pairs03 : sliceAll (List.range geometryD7Chunk175Packet.geometry.faces.length) geometryD7Chunk175Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_pairs04 : sliceAll (List.range geometryD7Chunk175Packet.geometry.faces.length) geometryD7Chunk175Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_pairs05 : sliceAll (List.range geometryD7Chunk175Packet.geometry.faces.length) geometryD7Chunk175Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_pairs06 : sliceAll (List.range geometryD7Chunk175Packet.geometry.faces.length) geometryD7Chunk175Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_pairs_all : sliceLedger (List.range geometryD7Chunk175Packet.geometry.faces.length) geometryD7Chunk175Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk175_pairs01, geometryD7Chunk175_pairs02, geometryD7Chunk175_pairs03, geometryD7Chunk175_pairs04, geometryD7Chunk175_pairs05, geometryD7Chunk175_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows01 : sliceAll (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows02 : sliceAll (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows03 : sliceAll (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows04 : sliceAll (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows05 : sliceAll (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows06 : sliceAll (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows07 : sliceAll (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk175_rows_all : sliceLedger (List.finRange geometryD7Chunk175Packet.masses.length) (geometryD7Chunk175Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk175_rows01, geometryD7Chunk175_rows02, geometryD7Chunk175_rows03, geometryD7Chunk175_rows04, geometryD7Chunk175_rows05, geometryD7Chunk175_rows06, geometryD7Chunk175_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_misc : geometryD7Chunk179Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_vertices01 : sliceAll geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_vertices02 : sliceAll geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_vertices03 : sliceAll geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_vertices_all : sliceLedger geometryD7Chunk179Packet.geometry.vertices (geometryD7Chunk179Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk179_vertices01, geometryD7Chunk179_vertices02, geometryD7Chunk179_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes01 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes02 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes03 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes04 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes05 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes06 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes07 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes08 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes09 : sliceAll geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 32 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_planes_all : sliceLedger geometryD7Chunk179Packet.geometry.planes (fun G => G.check geometryD7Chunk179Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk179_planes01, geometryD7Chunk179_planes02, geometryD7Chunk179_planes03, geometryD7Chunk179_planes04, geometryD7Chunk179_planes05, geometryD7Chunk179_planes06, geometryD7Chunk179_planes07, geometryD7Chunk179_planes08, geometryD7Chunk179_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs01 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs02 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs03 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs04 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs05 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs06 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs07 : sliceAll (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 30 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_pairs_all : sliceLedger (List.range geometryD7Chunk179Packet.geometry.faces.length) geometryD7Chunk179Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk179_pairs01, geometryD7Chunk179_pairs02, geometryD7Chunk179_pairs03, geometryD7Chunk179_pairs04, geometryD7Chunk179_pairs05, geometryD7Chunk179_pairs06, geometryD7Chunk179_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows01 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows02 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows03 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows04 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows05 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows06 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows07 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows08 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows09 : sliceAll (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk179_rows_all : sliceLedger (List.finRange geometryD7Chunk179Packet.masses.length) (geometryD7Chunk179Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk179_rows01, geometryD7Chunk179_rows02, geometryD7Chunk179_rows03, geometryD7Chunk179_rows04, geometryD7Chunk179_rows05, geometryD7Chunk179_rows06, geometryD7Chunk179_rows07, geometryD7Chunk179_rows08, geometryD7Chunk179_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_misc : geometryD7Chunk180Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_vertices01 : sliceAll geometryD7Chunk180Packet.geometry.vertices (geometryD7Chunk180Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_vertices02 : sliceAll geometryD7Chunk180Packet.geometry.vertices (geometryD7Chunk180Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_vertices03 : sliceAll geometryD7Chunk180Packet.geometry.vertices (geometryD7Chunk180Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_vertices_all : sliceLedger geometryD7Chunk180Packet.geometry.vertices (geometryD7Chunk180Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk180_vertices01, geometryD7Chunk180_vertices02, geometryD7Chunk180_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes01 : sliceAll geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes02 : sliceAll geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes03 : sliceAll geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes04 : sliceAll geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes05 : sliceAll geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes06 : sliceAll geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes07 : sliceAll geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_planes_all : sliceLedger geometryD7Chunk180Packet.geometry.planes (fun G => G.check geometryD7Chunk180Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk180_planes01, geometryD7Chunk180_planes02, geometryD7Chunk180_planes03, geometryD7Chunk180_planes04, geometryD7Chunk180_planes05, geometryD7Chunk180_planes06, geometryD7Chunk180_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs01 : sliceAll (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs02 : sliceAll (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs03 : sliceAll (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs04 : sliceAll (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs05 : sliceAll (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs06 : sliceAll (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs07 : sliceAll (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 30 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_pairs_all : sliceLedger (List.range geometryD7Chunk180Packet.geometry.faces.length) geometryD7Chunk180Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk180_pairs01, geometryD7Chunk180_pairs02, geometryD7Chunk180_pairs03, geometryD7Chunk180_pairs04, geometryD7Chunk180_pairs05, geometryD7Chunk180_pairs06, geometryD7Chunk180_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows01 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows02 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows03 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows04 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows05 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows06 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows07 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows08 : sliceAll (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk180_rows_all : sliceLedger (List.finRange geometryD7Chunk180Packet.masses.length) (geometryD7Chunk180Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk180_rows01, geometryD7Chunk180_rows02, geometryD7Chunk180_rows03, geometryD7Chunk180_rows04, geometryD7Chunk180_rows05, geometryD7Chunk180_rows06, geometryD7Chunk180_rows07, geometryD7Chunk180_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_misc : geometryD7Chunk176Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_vertices01 : sliceAll geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_vertices02 : sliceAll geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_vertices03 : sliceAll geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_vertices_all : sliceLedger geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_vertices01, geometryD7Chunk176_vertices02, geometryD7Chunk176_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes01 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes02 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes03 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes04 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes05 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes06 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes07 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes08 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes09 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes10 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes11 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_planes_all : sliceLedger geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_planes01, geometryD7Chunk176_planes02, geometryD7Chunk176_planes03, geometryD7Chunk176_planes04, geometryD7Chunk176_planes05, geometryD7Chunk176_planes06, geometryD7Chunk176_planes07, geometryD7Chunk176_planes08, geometryD7Chunk176_planes09, geometryD7Chunk176_planes10, geometryD7Chunk176_planes11] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs01 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs02 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs03 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs04 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs05 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs06 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs07 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs08 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 35 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_pairs_all : sliceLedger (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_pairs01, geometryD7Chunk176_pairs02, geometryD7Chunk176_pairs03, geometryD7Chunk176_pairs04, geometryD7Chunk176_pairs05, geometryD7Chunk176_pairs06, geometryD7Chunk176_pairs07, geometryD7Chunk176_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows01 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows02 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows03 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows04 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows05 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows06 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows07 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows08 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows09 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows10 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk176_rows_all : sliceLedger (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_rows01, geometryD7Chunk176_rows02, geometryD7Chunk176_rows03, geometryD7Chunk176_rows04, geometryD7Chunk176_rows05, geometryD7Chunk176_rows06, geometryD7Chunk176_rows07, geometryD7Chunk176_rows08, geometryD7Chunk176_rows09, geometryD7Chunk176_rows10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_misc : geometryD7Chunk184Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_vertices01 : sliceAll geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_vertices02 : sliceAll geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_vertices03 : sliceAll geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_vertices_all : sliceLedger geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk184_vertices01, geometryD7Chunk184_vertices02, geometryD7Chunk184_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_planes01 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_planes02 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_planes03 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_planes04 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_planes05 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 16 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_planes_all : sliceLedger geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk184_planes01, geometryD7Chunk184_planes02, geometryD7Chunk184_planes03, geometryD7Chunk184_planes04, geometryD7Chunk184_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_pairs01 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_pairs02 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_pairs03 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_pairs04 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 15 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_pairs_all : sliceLedger (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 0 [5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk184_pairs01, geometryD7Chunk184_pairs02, geometryD7Chunk184_pairs03, geometryD7Chunk184_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_rows01 : sliceAll (List.finRange geometryD7Chunk184Packet.masses.length) (geometryD7Chunk184Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_rows02 : sliceAll (List.finRange geometryD7Chunk184Packet.masses.length) (geometryD7Chunk184Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_rows03 : sliceAll (List.finRange geometryD7Chunk184Packet.masses.length) (geometryD7Chunk184Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_rows04 : sliceAll (List.finRange geometryD7Chunk184Packet.masses.length) (geometryD7Chunk184Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_rows05 : sliceAll (List.finRange geometryD7Chunk184Packet.masses.length) (geometryD7Chunk184Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk184_rows_all : sliceLedger (List.finRange geometryD7Chunk184Packet.masses.length) (geometryD7Chunk184Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk184_rows01, geometryD7Chunk184_rows02, geometryD7Chunk184_rows03, geometryD7Chunk184_rows04, geometryD7Chunk184_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_misc : geometryD7Chunk185Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_vertices01 : sliceAll geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_vertices02 : sliceAll geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_vertices03 : sliceAll geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_vertices_all : sliceLedger geometryD7Chunk185Packet.geometry.vertices (geometryD7Chunk185Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk185_vertices01, geometryD7Chunk185_vertices02, geometryD7Chunk185_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes01 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes02 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes03 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes04 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes05 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes06 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes07 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes08 : sliceAll geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_planes_all : sliceLedger geometryD7Chunk185Packet.geometry.planes (fun G => G.check geometryD7Chunk185Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk185_planes01, geometryD7Chunk185_planes02, geometryD7Chunk185_planes03, geometryD7Chunk185_planes04, geometryD7Chunk185_planes05, geometryD7Chunk185_planes06, geometryD7Chunk185_planes07, geometryD7Chunk185_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs01 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs02 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs03 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs04 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs05 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs06 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs07 : sliceAll (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 30 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_pairs_all : sliceLedger (List.range geometryD7Chunk185Packet.geometry.faces.length) geometryD7Chunk185Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk185_pairs01, geometryD7Chunk185_pairs02, geometryD7Chunk185_pairs03, geometryD7Chunk185_pairs04, geometryD7Chunk185_pairs05, geometryD7Chunk185_pairs06, geometryD7Chunk185_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows01 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows02 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows03 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows04 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows05 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows06 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows07 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows08 : sliceAll (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk185_rows_all : sliceLedger (List.finRange geometryD7Chunk185Packet.masses.length) (geometryD7Chunk185Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk185_rows01, geometryD7Chunk185_rows02, geometryD7Chunk185_rows03, geometryD7Chunk185_rows04, geometryD7Chunk185_rows05, geometryD7Chunk185_rows06, geometryD7Chunk185_rows07, geometryD7Chunk185_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_misc : geometryD7Chunk188Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_vertices01 : sliceAll geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_vertices02 : sliceAll geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_vertices03 : sliceAll geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_vertices_all : sliceLedger geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_vertices01, geometryD7Chunk188_vertices02, geometryD7Chunk188_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_planes01 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_planes02 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_planes03 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_planes04 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_planes05 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_planes_all : sliceLedger geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_planes01, geometryD7Chunk188_planes02, geometryD7Chunk188_planes03, geometryD7Chunk188_planes04, geometryD7Chunk188_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_pairs01 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_pairs02 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_pairs03 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_pairs04 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 15 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_pairs_all : sliceLedger (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 0 [5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_pairs01, geometryD7Chunk188_pairs02, geometryD7Chunk188_pairs03, geometryD7Chunk188_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_rows01 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_rows02 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_rows03 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_rows04 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_rows05 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk188_rows_all : sliceLedger (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_rows01, geometryD7Chunk188_rows02, geometryD7Chunk188_rows03, geometryD7Chunk188_rows04, geometryD7Chunk188_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_misc : geometryD7Chunk186Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_vertices01 : sliceAll geometryD7Chunk186Packet.geometry.vertices (geometryD7Chunk186Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_vertices02 : sliceAll geometryD7Chunk186Packet.geometry.vertices (geometryD7Chunk186Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_vertices03 : sliceAll geometryD7Chunk186Packet.geometry.vertices (geometryD7Chunk186Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_vertices_all : sliceLedger geometryD7Chunk186Packet.geometry.vertices (geometryD7Chunk186Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk186_vertices01, geometryD7Chunk186_vertices02, geometryD7Chunk186_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_planes01 : sliceAll geometryD7Chunk186Packet.geometry.planes (fun G => G.check geometryD7Chunk186Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_planes02 : sliceAll geometryD7Chunk186Packet.geometry.planes (fun G => G.check geometryD7Chunk186Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_planes03 : sliceAll geometryD7Chunk186Packet.geometry.planes (fun G => G.check geometryD7Chunk186Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_planes04 : sliceAll geometryD7Chunk186Packet.geometry.planes (fun G => G.check geometryD7Chunk186Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_planes05 : sliceAll geometryD7Chunk186Packet.geometry.planes (fun G => G.check geometryD7Chunk186Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_planes06 : sliceAll geometryD7Chunk186Packet.geometry.planes (fun G => G.check geometryD7Chunk186Packet.geometry) 20 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_planes_all : sliceLedger geometryD7Chunk186Packet.geometry.planes (fun G => G.check geometryD7Chunk186Packet.geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk186_planes01, geometryD7Chunk186_planes02, geometryD7Chunk186_planes03, geometryD7Chunk186_planes04, geometryD7Chunk186_planes05, geometryD7Chunk186_planes06] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_pairs01 : sliceAll (List.range geometryD7Chunk186Packet.geometry.faces.length) geometryD7Chunk186Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_pairs02 : sliceAll (List.range geometryD7Chunk186Packet.geometry.faces.length) geometryD7Chunk186Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_pairs03 : sliceAll (List.range geometryD7Chunk186Packet.geometry.faces.length) geometryD7Chunk186Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_pairs04 : sliceAll (List.range geometryD7Chunk186Packet.geometry.faces.length) geometryD7Chunk186Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_pairs05 : sliceAll (List.range geometryD7Chunk186Packet.geometry.faces.length) geometryD7Chunk186Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_pairs06 : sliceAll (List.range geometryD7Chunk186Packet.geometry.faces.length) geometryD7Chunk186Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_pairs_all : sliceLedger (List.range geometryD7Chunk186Packet.geometry.faces.length) geometryD7Chunk186Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk186_pairs01, geometryD7Chunk186_pairs02, geometryD7Chunk186_pairs03, geometryD7Chunk186_pairs04, geometryD7Chunk186_pairs05, geometryD7Chunk186_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows01 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows02 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows03 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows04 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows05 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows06 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows07 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows08 : sliceAll (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk186_rows_all : sliceLedger (List.finRange geometryD7Chunk186Packet.masses.length) (geometryD7Chunk186Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk186_rows01, geometryD7Chunk186_rows02, geometryD7Chunk186_rows03, geometryD7Chunk186_rows04, geometryD7Chunk186_rows05, geometryD7Chunk186_rows06, geometryD7Chunk186_rows07, geometryD7Chunk186_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_misc : geometryD7Chunk189Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_vertices01 : sliceAll geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_vertices02 : sliceAll geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_vertices03 : sliceAll geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_vertices_all : sliceLedger geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk189_vertices01, geometryD7Chunk189_vertices02, geometryD7Chunk189_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_planes01 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_planes02 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_planes03 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_planes04 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_planes05 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_planes_all : sliceLedger geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk189_planes01, geometryD7Chunk189_planes02, geometryD7Chunk189_planes03, geometryD7Chunk189_planes04, geometryD7Chunk189_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_pairs01 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_pairs02 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_pairs03 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_pairs04 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_pairs05 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_pairs06 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_pairs_all : sliceLedger (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk189_pairs01, geometryD7Chunk189_pairs02, geometryD7Chunk189_pairs03, geometryD7Chunk189_pairs04, geometryD7Chunk189_pairs05, geometryD7Chunk189_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows01 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows02 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows03 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows04 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows05 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows06 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows07 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows08 : sliceAll (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk189_rows_all : sliceLedger (List.finRange geometryD7Chunk189Packet.masses.length) (geometryD7Chunk189Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk189_rows01, geometryD7Chunk189_rows02, geometryD7Chunk189_rows03, geometryD7Chunk189_rows04, geometryD7Chunk189_rows05, geometryD7Chunk189_rows06, geometryD7Chunk189_rows07, geometryD7Chunk189_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_misc : geometryD7Chunk190Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_vertices01 : sliceAll geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_vertices02 : sliceAll geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_vertices03 : sliceAll geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_vertices_all : sliceLedger geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk190_vertices01, geometryD7Chunk190_vertices02, geometryD7Chunk190_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes01 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes02 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes03 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes04 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes05 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes06 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes07 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_planes_all : sliceLedger geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk190_planes01, geometryD7Chunk190_planes02, geometryD7Chunk190_planes03, geometryD7Chunk190_planes04, geometryD7Chunk190_planes05, geometryD7Chunk190_planes06, geometryD7Chunk190_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_pairs01 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_pairs02 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_pairs03 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_pairs04 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_pairs05 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_pairs_all : sliceLedger (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 0 [5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk190_pairs01, geometryD7Chunk190_pairs02, geometryD7Chunk190_pairs03, geometryD7Chunk190_pairs04, geometryD7Chunk190_pairs05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows01 : sliceAll (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows02 : sliceAll (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows03 : sliceAll (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows04 : sliceAll (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows05 : sliceAll (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows06 : sliceAll (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows07 : sliceAll (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk190_rows_all : sliceLedger (List.finRange geometryD7Chunk190Packet.masses.length) (geometryD7Chunk190Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk190_rows01, geometryD7Chunk190_rows02, geometryD7Chunk190_rows03, geometryD7Chunk190_rows04, geometryD7Chunk190_rows05, geometryD7Chunk190_rows06, geometryD7Chunk190_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_misc : geometryD7Chunk192Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_vertices01 : sliceAll geometryD7Chunk192Packet.geometry.vertices (geometryD7Chunk192Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_vertices02 : sliceAll geometryD7Chunk192Packet.geometry.vertices (geometryD7Chunk192Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_vertices03 : sliceAll geometryD7Chunk192Packet.geometry.vertices (geometryD7Chunk192Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_vertices_all : sliceLedger geometryD7Chunk192Packet.geometry.vertices (geometryD7Chunk192Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk192_vertices01, geometryD7Chunk192_vertices02, geometryD7Chunk192_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_planes01 : sliceAll geometryD7Chunk192Packet.geometry.planes (fun G => G.check geometryD7Chunk192Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_planes02 : sliceAll geometryD7Chunk192Packet.geometry.planes (fun G => G.check geometryD7Chunk192Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_planes03 : sliceAll geometryD7Chunk192Packet.geometry.planes (fun G => G.check geometryD7Chunk192Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_planes04 : sliceAll geometryD7Chunk192Packet.geometry.planes (fun G => G.check geometryD7Chunk192Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_planes05 : sliceAll geometryD7Chunk192Packet.geometry.planes (fun G => G.check geometryD7Chunk192Packet.geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_planes_all : sliceLedger geometryD7Chunk192Packet.geometry.planes (fun G => G.check geometryD7Chunk192Packet.geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk192_planes01, geometryD7Chunk192_planes02, geometryD7Chunk192_planes03, geometryD7Chunk192_planes04, geometryD7Chunk192_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_pairs01 : sliceAll (List.range geometryD7Chunk192Packet.geometry.faces.length) geometryD7Chunk192Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_pairs02 : sliceAll (List.range geometryD7Chunk192Packet.geometry.faces.length) geometryD7Chunk192Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_pairs03 : sliceAll (List.range geometryD7Chunk192Packet.geometry.faces.length) geometryD7Chunk192Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_pairs04 : sliceAll (List.range geometryD7Chunk192Packet.geometry.faces.length) geometryD7Chunk192Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_pairs_all : sliceLedger (List.range geometryD7Chunk192Packet.geometry.faces.length) geometryD7Chunk192Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk192_pairs01, geometryD7Chunk192_pairs02, geometryD7Chunk192_pairs03, geometryD7Chunk192_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_rows01 : sliceAll (List.finRange geometryD7Chunk192Packet.masses.length) (geometryD7Chunk192Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_rows02 : sliceAll (List.finRange geometryD7Chunk192Packet.masses.length) (geometryD7Chunk192Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_rows03 : sliceAll (List.finRange geometryD7Chunk192Packet.masses.length) (geometryD7Chunk192Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_rows04 : sliceAll (List.finRange geometryD7Chunk192Packet.masses.length) (geometryD7Chunk192Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_rows05 : sliceAll (List.finRange geometryD7Chunk192Packet.masses.length) (geometryD7Chunk192Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk192_rows_all : sliceLedger (List.finRange geometryD7Chunk192Packet.masses.length) (geometryD7Chunk192Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk192_rows01, geometryD7Chunk192_rows02, geometryD7Chunk192_rows03, geometryD7Chunk192_rows04, geometryD7Chunk192_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_misc : geometryD7Chunk194Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_vertices01 : sliceAll geometryD7Chunk194Packet.geometry.vertices (geometryD7Chunk194Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_vertices02 : sliceAll geometryD7Chunk194Packet.geometry.vertices (geometryD7Chunk194Packet.vertexTest compactGrid) 7 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_vertices_all : sliceLedger geometryD7Chunk194Packet.geometry.vertices (geometryD7Chunk194Packet.vertexTest compactGrid) 0 [7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk194_vertices01, geometryD7Chunk194_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_planes01 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_planes02 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_planes03 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_planes04 : sliceAll geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_planes_all : sliceLedger geometryD7Chunk194Packet.geometry.planes (fun G => G.check geometryD7Chunk194Packet.geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk194_planes01, geometryD7Chunk194_planes02, geometryD7Chunk194_planes03, geometryD7Chunk194_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_pairs01 : sliceAll (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_pairs02 : sliceAll (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_pairs03 : sliceAll (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 10 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_pairs_all : sliceLedger (List.range geometryD7Chunk194Packet.geometry.faces.length) geometryD7Chunk194Packet.pairTests 0 [5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk194_pairs01, geometryD7Chunk194_pairs02, geometryD7Chunk194_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_rows01 : sliceAll (List.finRange geometryD7Chunk194Packet.masses.length) (geometryD7Chunk194Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_rows02 : sliceAll (List.finRange geometryD7Chunk194Packet.masses.length) (geometryD7Chunk194Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_rows03 : sliceAll (List.finRange geometryD7Chunk194Packet.masses.length) (geometryD7Chunk194Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk194_rows_all : sliceLedger (List.finRange geometryD7Chunk194Packet.masses.length) (geometryD7Chunk194Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk194_rows01, geometryD7Chunk194_rows02, geometryD7Chunk194_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_misc : geometryD7Chunk195Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_vertices01 : sliceAll geometryD7Chunk195Packet.geometry.vertices (geometryD7Chunk195Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_vertices02 : sliceAll geometryD7Chunk195Packet.geometry.vertices (geometryD7Chunk195Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_vertices_all : sliceLedger geometryD7Chunk195Packet.geometry.vertices (geometryD7Chunk195Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk195_vertices01, geometryD7Chunk195_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_planes01 : sliceAll geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_planes02 : sliceAll geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_planes03 : sliceAll geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_planes_all : sliceLedger geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk195_planes01, geometryD7Chunk195_planes02, geometryD7Chunk195_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_pairs01 : sliceAll (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_pairs02 : sliceAll (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_pairs03 : sliceAll (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 10 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_pairs_all : sliceLedger (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk195_pairs01, geometryD7Chunk195_pairs02, geometryD7Chunk195_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_rows01 : sliceAll (List.finRange geometryD7Chunk195Packet.masses.length) (geometryD7Chunk195Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_rows02 : sliceAll (List.finRange geometryD7Chunk195Packet.masses.length) (geometryD7Chunk195Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_rows03 : sliceAll (List.finRange geometryD7Chunk195Packet.masses.length) (geometryD7Chunk195Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk195_rows_all : sliceLedger (List.finRange geometryD7Chunk195Packet.masses.length) (geometryD7Chunk195Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk195_rows01, geometryD7Chunk195_rows02, geometryD7Chunk195_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_misc : geometryD7Chunk200Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_vertices01 : sliceAll geometryD7Chunk200Packet.geometry.vertices (geometryD7Chunk200Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_vertices02 : sliceAll geometryD7Chunk200Packet.geometry.vertices (geometryD7Chunk200Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_vertices03 : sliceAll geometryD7Chunk200Packet.geometry.vertices (geometryD7Chunk200Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_vertices_all : sliceLedger geometryD7Chunk200Packet.geometry.vertices (geometryD7Chunk200Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk200_vertices01, geometryD7Chunk200_vertices02, geometryD7Chunk200_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_planes01 : sliceAll geometryD7Chunk200Packet.geometry.planes (fun G => G.check geometryD7Chunk200Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_planes02 : sliceAll geometryD7Chunk200Packet.geometry.planes (fun G => G.check geometryD7Chunk200Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_planes03 : sliceAll geometryD7Chunk200Packet.geometry.planes (fun G => G.check geometryD7Chunk200Packet.geometry) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_planes_all : sliceLedger geometryD7Chunk200Packet.geometry.planes (fun G => G.check geometryD7Chunk200Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk200_planes01, geometryD7Chunk200_planes02, geometryD7Chunk200_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_pairs01 : sliceAll (List.range geometryD7Chunk200Packet.geometry.faces.length) geometryD7Chunk200Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_pairs02 : sliceAll (List.range geometryD7Chunk200Packet.geometry.faces.length) geometryD7Chunk200Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_pairs03 : sliceAll (List.range geometryD7Chunk200Packet.geometry.faces.length) geometryD7Chunk200Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_pairs_all : sliceLedger (List.range geometryD7Chunk200Packet.geometry.faces.length) geometryD7Chunk200Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk200_pairs01, geometryD7Chunk200_pairs02, geometryD7Chunk200_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_rows01 : sliceAll (List.finRange geometryD7Chunk200Packet.masses.length) (geometryD7Chunk200Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_rows02 : sliceAll (List.finRange geometryD7Chunk200Packet.masses.length) (geometryD7Chunk200Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_rows03 : sliceAll (List.finRange geometryD7Chunk200Packet.masses.length) (geometryD7Chunk200Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_rows04 : sliceAll (List.finRange geometryD7Chunk200Packet.masses.length) (geometryD7Chunk200Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk200_rows_all : sliceLedger (List.finRange geometryD7Chunk200Packet.masses.length) (geometryD7Chunk200Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk200_rows01, geometryD7Chunk200_rows02, geometryD7Chunk200_rows03, geometryD7Chunk200_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_misc : geometryD7Chunk196Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_vertices01 : sliceAll geometryD7Chunk196Packet.geometry.vertices (geometryD7Chunk196Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_vertices02 : sliceAll geometryD7Chunk196Packet.geometry.vertices (geometryD7Chunk196Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_vertices03 : sliceAll geometryD7Chunk196Packet.geometry.vertices (geometryD7Chunk196Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_vertices_all : sliceLedger geometryD7Chunk196Packet.geometry.vertices (geometryD7Chunk196Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk196_vertices01, geometryD7Chunk196_vertices02, geometryD7Chunk196_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_planes01 : sliceAll geometryD7Chunk196Packet.geometry.planes (fun G => G.check geometryD7Chunk196Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_planes02 : sliceAll geometryD7Chunk196Packet.geometry.planes (fun G => G.check geometryD7Chunk196Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_planes03 : sliceAll geometryD7Chunk196Packet.geometry.planes (fun G => G.check geometryD7Chunk196Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_planes04 : sliceAll geometryD7Chunk196Packet.geometry.planes (fun G => G.check geometryD7Chunk196Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_planes05 : sliceAll geometryD7Chunk196Packet.geometry.planes (fun G => G.check geometryD7Chunk196Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_planes_all : sliceLedger geometryD7Chunk196Packet.geometry.planes (fun G => G.check geometryD7Chunk196Packet.geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk196_planes01, geometryD7Chunk196_planes02, geometryD7Chunk196_planes03, geometryD7Chunk196_planes04, geometryD7Chunk196_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_pairs01 : sliceAll (List.range geometryD7Chunk196Packet.geometry.faces.length) geometryD7Chunk196Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_pairs02 : sliceAll (List.range geometryD7Chunk196Packet.geometry.faces.length) geometryD7Chunk196Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_pairs03 : sliceAll (List.range geometryD7Chunk196Packet.geometry.faces.length) geometryD7Chunk196Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_pairs04 : sliceAll (List.range geometryD7Chunk196Packet.geometry.faces.length) geometryD7Chunk196Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_pairs_all : sliceLedger (List.range geometryD7Chunk196Packet.geometry.faces.length) geometryD7Chunk196Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk196_pairs01, geometryD7Chunk196_pairs02, geometryD7Chunk196_pairs03, geometryD7Chunk196_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_rows01 : sliceAll (List.finRange geometryD7Chunk196Packet.masses.length) (geometryD7Chunk196Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_rows02 : sliceAll (List.finRange geometryD7Chunk196Packet.masses.length) (geometryD7Chunk196Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_rows03 : sliceAll (List.finRange geometryD7Chunk196Packet.masses.length) (geometryD7Chunk196Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_rows04 : sliceAll (List.finRange geometryD7Chunk196Packet.masses.length) (geometryD7Chunk196Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_rows05 : sliceAll (List.finRange geometryD7Chunk196Packet.masses.length) (geometryD7Chunk196Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk196_rows_all : sliceLedger (List.finRange geometryD7Chunk196Packet.masses.length) (geometryD7Chunk196Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk196_rows01, geometryD7Chunk196_rows02, geometryD7Chunk196_rows03, geometryD7Chunk196_rows04, geometryD7Chunk196_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_misc : geometryD7Chunk202Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_vertices01 : sliceAll geometryD7Chunk202Packet.geometry.vertices (geometryD7Chunk202Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_vertices02 : sliceAll geometryD7Chunk202Packet.geometry.vertices (geometryD7Chunk202Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_vertices03 : sliceAll geometryD7Chunk202Packet.geometry.vertices (geometryD7Chunk202Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_vertices_all : sliceLedger geometryD7Chunk202Packet.geometry.vertices (geometryD7Chunk202Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk202_vertices01, geometryD7Chunk202_vertices02, geometryD7Chunk202_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_planes01 : sliceAll geometryD7Chunk202Packet.geometry.planes (fun G => G.check geometryD7Chunk202Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_planes02 : sliceAll geometryD7Chunk202Packet.geometry.planes (fun G => G.check geometryD7Chunk202Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_planes03 : sliceAll geometryD7Chunk202Packet.geometry.planes (fun G => G.check geometryD7Chunk202Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_planes04 : sliceAll geometryD7Chunk202Packet.geometry.planes (fun G => G.check geometryD7Chunk202Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_planes_all : sliceLedger geometryD7Chunk202Packet.geometry.planes (fun G => G.check geometryD7Chunk202Packet.geometry) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk202_planes01, geometryD7Chunk202_planes02, geometryD7Chunk202_planes03, geometryD7Chunk202_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_pairs01 : sliceAll (List.range geometryD7Chunk202Packet.geometry.faces.length) geometryD7Chunk202Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_pairs02 : sliceAll (List.range geometryD7Chunk202Packet.geometry.faces.length) geometryD7Chunk202Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_pairs03 : sliceAll (List.range geometryD7Chunk202Packet.geometry.faces.length) geometryD7Chunk202Packet.pairTests 10 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_pairs_all : sliceLedger (List.range geometryD7Chunk202Packet.geometry.faces.length) geometryD7Chunk202Packet.pairTests 0 [5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk202_pairs01, geometryD7Chunk202_pairs02, geometryD7Chunk202_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_rows01 : sliceAll (List.finRange geometryD7Chunk202Packet.masses.length) (geometryD7Chunk202Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_rows02 : sliceAll (List.finRange geometryD7Chunk202Packet.masses.length) (geometryD7Chunk202Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_rows03 : sliceAll (List.finRange geometryD7Chunk202Packet.masses.length) (geometryD7Chunk202Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_rows04 : sliceAll (List.finRange geometryD7Chunk202Packet.masses.length) (geometryD7Chunk202Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk202_rows_all : sliceLedger (List.finRange geometryD7Chunk202Packet.masses.length) (geometryD7Chunk202Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk202_rows01, geometryD7Chunk202_rows02, geometryD7Chunk202_rows03, geometryD7Chunk202_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk001 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 324636931811960000000⟩, ⟨0, 324636896772440000000⟩)
  | .score2 => (⟨0, 592777011716094597740⟩, ⟨0, 592776947720850675020⟩)
  | .score3 => (⟨15086032011270000000, 0⟩, ⟨15086033653230000000, 0⟩)
  | .score4 => (⟨860283239113546650912, 0⟩, ⟨860283332015128239696, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨592776947720850675020, 0⟩, ⟨592777011716094597740, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨17237580306040000000, 0⟩, ⟨17237582167480000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk001_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk001 compactSamplesD7Chunk001_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk002 compactSamplesD7Chunk002_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk001_ledger : (compactLinkedCheck geometryD7Chunk001 priceD7Chunk001_scores priceD7Chunk001 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk001) 9330821018910720000000000000000 975248582246400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk001_checked : compactChargeCheck geometryD7Chunk001 priceD7Chunk001 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk001_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk001_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk001) 9330821018910720000000000000000 975248582246400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk001_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk002 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 418628192753040000000⟩, ⟨0, 418628141812200000000⟩)
  | .score2 => (⟨0, 856943028058050006630⟩, ⟨0, 856942923435316342140⟩)
  | .score3 => (⟨108689713285050000000, 0⟩, ⟨108689726844120000000, 0⟩)
  | .score4 => (⟨1418709656847231904152, 0⟩, ⟨1418709830638064281930, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨856942923435316342140, 0⟩, ⟨856943028058050006630, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨28177387976280000000, 0⟩, ⟨28177391427260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk002_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk003 compactSamplesD7Chunk003_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk004 compactSamplesD7Chunk004_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk002_ledger : (compactLinkedCheck geometryD7Chunk002 priceD7Chunk002_scores priceD7Chunk002 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk002) 9330821018910720000000000000000 1592906017669120) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk002_checked : compactChargeCheck geometryD7Chunk002 priceD7Chunk002 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk002_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk002_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk002) 9330821018910720000000000000000 1592906017669120 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk002_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk003 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 604705196491760000000⟩, ⟨0, 604705149897800000000⟩)
  | .score2 => (⟨0, 1348322538579645276830⟩, ⟨0, 1348322437560236298440⟩)
  | .score3 => (⟨263530898009850000000, 0⟩, ⟨263530915546080000000, 0⟩)
  | .score4 => (⟨2418617232300711862732, 0⟩, ⟨2418617409060130376098, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1348322437560236298440, 0⟩, ⟨1348322538579645276830, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨47803984028880000000, 0⟩, ⟨47803987527660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk003_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk005 compactSamplesD7Chunk005_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk006 compactSamplesD7Chunk006_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk003_ledger : (compactLinkedCheck geometryD7Chunk003 priceD7Chunk003_scores priceD7Chunk003 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk003) 9330821018910720000000000000000 2698187744215040) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk003_checked : compactChargeCheck geometryD7Chunk003 priceD7Chunk003 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk003_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk003_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk003) 9330821018910720000000000000000 2698187744215040 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk003_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk004 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 663781876256320000000⟩, ⟨0, 663781816780240000000⟩)
  | .score2 => (⟨0, 1631880573455607821440⟩, ⟨0, 1631880433001065250560⟩)
  | .score3 => (⟨435687606451620000000, 0⟩, ⟨435687639930960000000, 0⟩)
  | .score4 => (⟨3162462269598983257224, 0⟩, ⟨3162462533689998006560, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1631880433001065250560, 0⟩, ⟨1631880573455607821440, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨62234931269120000000, 0⟩, ⟨62234936474880000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk004_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk007 compactSamplesD7Chunk007_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk008 compactSamplesD7Chunk008_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk004_ledger : (compactLinkedCheck geometryD7Chunk004 priceD7Chunk004_scores priceD7Chunk004 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk004) 9330821018910720000000000000000 3510894896087040) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk004_checked : compactChargeCheck geometryD7Chunk004 priceD7Chunk004 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk004_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk004_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk004) 9330821018910720000000000000000 3510894896087040 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk004_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk005 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 674499916527560000000⟩, ⟨0, 674499847565400000000⟩)
  | .score2 => (⟨0, 1885272954405439246190⟩, ⟨0, 1885272772349138224020⟩)
  | .score3 => (⟨661656528386550000000, 0⟩, ⟨661656585720030000000, 0⟩)
  | .score4 => (⟨3972497029259437283256, 0⟩, ⟨3972497399654582396846, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1885272772349138224020, 0⟩, ⟨1885272954405439246190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨77835427604040000000, 0⟩, ⟨77835434874380000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk005_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk009 compactSamplesD7Chunk009_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk010 compactSamplesD7Chunk010_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk005_ledger : (compactLinkedCheck geometryD7Chunk005 priceD7Chunk005_scores priceD7Chunk005 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk005) 9330821018910720000000000000000 4388618620108800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk005_checked : compactChargeCheck geometryD7Chunk005 priceD7Chunk005 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk005_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk005_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk005) 9330821018910720000000000000000 4388618620108800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk005_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk006 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 468012871498680000000⟩, ⟨0, 468012854663040000000⟩)
  | .score2 => (⟨0, 1681379181039967903890⟩, ⟨0, 1681379120556386533920⟩)
  | .score3 => (⟨819022495660320000000, 0⟩, ⟨819022525122690000000, 0⟩)
  | .score4 => (⟨4004109196162290813472, 0⟩, ⟨4004109340200515993874, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1681379120556386533920, 0⟩, ⟨1681379181039967903890, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨78002142443840000000, 0⟩, ⟨78002145249780000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk006_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk011 compactSamplesD7Chunk011_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk006_ledger : (compactLinkedCheck geometryD7Chunk006 priceD7Chunk006_scores priceD7Chunk006 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk006) 9330821018910720000000000000000 4388618620108800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk006_checked : compactChargeCheck geometryD7Chunk006 priceD7Chunk006 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk006_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk006_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk006) 9330821018910720000000000000000 4388618620108800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk006_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk007 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 344723781965280000000⟩, ⟨0, 344723720232800000000⟩)
  | .score2 => (⟨0, 1015019806829267785830⟩, ⟨0, 1015019625061449019550⟩)
  | .score3 => (⟨387814185261900000000, 0⟩, ⟨387814254710940000000, 0⟩)
  | .score4 => (⟨2202401114548344542010, 0⟩, ⟨2202401508950222846226, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1015019625061449019550, 0⟩, ⟨1015019806829267785830, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨43090465029100000000, 0⟩, ⟨43090472745660000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk007_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk012 compactSamplesD7Chunk012_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk007_ledger : (compactLinkedCheck geometryD7Chunk007 priceD7Chunk007_scores priceD7Chunk007 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk007) 9330821018910720000000000000000 2429416945342800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk007_checked : compactChargeCheck geometryD7Chunk007 priceD7Chunk007 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk007_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk007_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk007) 9330821018910720000000000000000 2429416945342800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk007_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk008 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 518276899867080000000⟩, ⟨0, 518276795738400000000⟩)
  | .score2 => (⟨0, 1861957314678047704590⟩, ⟨0, 1861956940586210998200⟩)
  | .score3 => (⟨906984392542200000000, 0⟩, ⟨906984574767390000000, 0⟩)
  | .score4 => (⟨4434145052421224904120, 0⟩, ⟨4434145943299757444494, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1861956940586210998200, 0⟩, ⟨1861957314678047704590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨86379465956400000000, 0⟩, ⟨86379483311180000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk008_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk013 compactSamplesD7Chunk013_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk008_ledger : (compactLinkedCheck geometryD7Chunk008 priceD7Chunk008_scores priceD7Chunk008 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk008) 9330821018910720000000000000000 4858833890685600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk008_checked : compactChargeCheck geometryD7Chunk008 priceD7Chunk008 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk008_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk008_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk008) 9330821018910720000000000000000 4858833890685600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk008_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk009 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 519078722809760000000⟩, ⟨0, 519078660692240000000⟩)
  | .score2 => (⟨0, 2537717544345440893220⟩, ⟨0, 2537717240659866069530⟩)
  | .score3 => (⟨1557235982076720000000, 0⟩, ⟨1557236168429280000000, 0⟩)
  | .score4 => (⟨6690345877349460204230, 0⟩, ⟨6690346677975117381020, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2537717240659866069530, 0⟩, ⟨2537717544345440893220, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨129769665173060000000, 0⟩, ⟨129769680702440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk009_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk014 compactSamplesD7Chunk014_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk009_ledger : (compactLinkedCheck geometryD7Chunk009 priceD7Chunk009_scores priceD7Chunk009 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk009) 9330821018910720000000000000000 7288250836028400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk009_checked : compactChargeCheck geometryD7Chunk009 priceD7Chunk009 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk009_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk009_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk009) 9330821018910720000000000000000 7288250836028400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk009_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk010 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 346459523490880000000⟩, ⟨0, 346459477593200000000⟩)
  | .score2 => (⟨0, 3041143830425040064720⟩, ⟨0, 3041143427545520528300⟩)
  | .score3 => (⟨2338601473754100000000, 0⟩, ⟨2338601783563440000000, 0⟩)
  | .score4 => (⟨8969449174142032349820, 0⟩, ⟨8969450362381738854288, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3041143427545520528300, 0⟩, ⟨3041143830425040064720, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨173229738796600000000, 0⟩, ⟨173229761745440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk010_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk015 compactSamplesD7Chunk015_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk010_ledger : (compactLinkedCheck geometryD7Chunk010 priceD7Chunk010_scores priceD7Chunk010 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk010) 9330821018910720000000000000000 9717667781371200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk010_checked : compactChargeCheck geometryD7Chunk010 priceD7Chunk010 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk010_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk010_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk010) 9330821018910720000000000000000 9717667781371200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk010_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk011 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 3778988900960296920960⟩, ⟨0, 3778988329810882544580⟩)
  | .score3 => (⟨3644025645197400000000, 0⟩, ⟨3644026195948800000000, 0⟩)
  | .score4 => (⟨12632619783040385567084, 0⟩, ⟨12632621692311534727808, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3778988329810882544580, 0⟩, ⟨3778988900960296920960, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨242935043013160000000, 0⟩, ⟨242935079729920000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk011_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk016 compactSamplesD7Chunk016_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk011_ledger : (compactLinkedCheck geometryD7Chunk011 priceD7Chunk011_scores priceD7Chunk011 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk011) 9330821018910720000000000000000 13609957600083600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk011_checked : compactChargeCheck geometryD7Chunk011 priceD7Chunk011 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk011_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk011_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk011) 9330821018910720000000000000000 13609957600083600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk011_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk012 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 590806450951720000000⟩, ⟨0, 590806300046160000000⟩)
  | .score2 => (⟨0, 1437305293991373267310⟩, ⟨0, 1437304925212906298250⟩)
  | .score3 => (⟨373162071662880000000, 0⟩, ⟨373162168575510000000, 0⟩)
  | .score4 => (⟨2764079207713298001974, 0⟩, ⟨2764079919264113772446, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1437304925212906298250, 0⟩, ⟨1437305293991373267310, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨54417786446500000000, 0⟩, ⟨54417800452620000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk012_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk017 compactSamplesD7Chunk017_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk018 compactSamplesD7Chunk018_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk012_ledger : (compactLinkedCheck geometryD7Chunk012 priceD7Chunk012_scores priceD7Chunk012 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk012) 9330821018910720000000000000000 3072033034076160) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk012_checked : compactChargeCheck geometryD7Chunk012 priceD7Chunk012 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk012_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk012_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk012) 9330821018910720000000000000000 3072033034076160 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk012_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk013 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 809937036876640000000⟩, ⟨0, 809936917420320000000⟩)
  | .score2 => (⟨0, 2384814096746006973790⟩, ⟨0, 2384813745013584685770⟩)
  | .score3 => (⟨911179032097860000000, 0⟩, ⟨911179166486220000000, 0⟩)
  | .score4 => (⟨5174595958861540839294, 0⟩, ⟨5174596722054546908538, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2384813745013584685770, 0⟩, ⟨2384814096746006973790, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨101242114677540000000, 0⟩, ⟨101242129609580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk013_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk019 compactSamplesD7Chunk019_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk020 compactSamplesD7Chunk020_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk013_ledger : (compactLinkedCheck geometryD7Chunk013 priceD7Chunk013_scores priceD7Chunk013 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk013) 9330821018910720000000000000000 5705204206141440) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk013_checked : compactChargeCheck geometryD7Chunk013 priceD7Chunk013 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk013_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk013_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk013) 9330821018910720000000000000000 5705204206141440 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk013_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk181 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨692311435147920000000, 0⟩, ⟨692312155213000000000, 0⟩)
  | .score2 => (⟨0, 1010994616153763767000⟩, ⟨0, 1010993564631103535280⟩)
  | .score3 => (⟨2076934305443760000000, 0⟩, ⟨2076936465639000000000, 0⟩)
  | .score4 => (⟨8868963027356183961648, 0⟩, ⟨8868972251861583682200, 0⟩)
  | .residual1 => (⟨692311435147920000000, 0⟩, ⟨692312155213000000000, 0⟩)
  | .residual2 => (⟨1010993564631103535280, 0⟩, ⟨1010994616153763767000, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨197803267185120000000, 0⟩, ⟨197803472918000000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk181_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk200 compactSamplesD7Chunk200_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk181_ledger : (compactLinkedCheck geometryD7Chunk181 priceD7Chunk181_scores priceD7Chunk181 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk181) 9330821018910720000000000000000 11024091779135400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk181_checked : compactChargeCheck geometryD7Chunk181 priceD7Chunk181 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk181_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk181_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk181) 9330821018910720000000000000000 11024091779135400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk181_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk182 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨821612172683610000000, 0⟩, ⟨821613062965530000000, 0⟩)
  | .score2 => (⟨0, 464750134668539937990⟩, ⟨0, 464749631075473002630⟩)
  | .score3 => (⟨1717916361065730000000, 0⟩, ⟨1717918222564290000000, 0⟩)
  | .score4 => (⟨6735025170385138960074, 0⟩, ⟨6735032468318810456202, 0⟩)
  | .residual1 => (⟨821612172683610000000, 0⟩, ⟨821613062965530000000, 0⟩)
  | .residual2 => (⟨464749631075473002630, 0⟩, ⟨464750134668539937990, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨149384031397020000000, 0⟩, ⟨149384193266460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk182_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk201 compactSamplesD7Chunk201_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk182_ledger : (compactLinkedCheck geometryD7Chunk182 priceD7Chunk182_scores priceD7Chunk182 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk182) 9330821018910720000000000000000 8324643101670000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk182_checked : compactChargeCheck geometryD7Chunk182 priceD7Chunk182 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk182_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk182_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk182) 9330821018910720000000000000000 8324643101670000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk182_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk183 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨678402879037800000000, 0⟩, ⟨678403546263300000000, 0⟩)
  | .score2 => (⟨0, 100503811983493778860⟩, ⟨0, 100503713135681776760⟩)
  | .score3 => (⟨1130671465063000000000, 0⟩, ⟨1130672577105500000000, 0⟩)
  | .score4 => (⟨4100567714287311355480, 0⟩, ⟨4100571747293992178780, 0⟩)
  | .residual1 => (⟨678402879037800000000, 0⟩, ⟨678403546263300000000, 0⟩)
  | .residual2 => (⟨100503713135681776760, 0⟩, ⟨100503811983493778860, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨90453717205040000000, 0⟩, ⟨90453806168440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk183_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk202 compactSamplesD7Chunk202_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk183_ledger : (compactLinkedCheck geometryD7Chunk183 priceD7Chunk183_scores priceD7Chunk183 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk183) 9330821018910720000000000000000 5040045274856760) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk183_checked : compactChargeCheck geometryD7Chunk183 priceD7Chunk183 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk183_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk183_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk183) 9330821018910720000000000000000 5040045274856760 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk183_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk187 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 984472871067600000000⟩, ⟨0, 984472748013200000000⟩)
  | .score2 => (⟨0, 2187716583358574459880⟩, ⟨0, 2187716309904465721160⟩)
  | .score3 => (⟨984472748013200000000, 0⟩, ⟨984472871067600000000, 0⟩)
  | .score4 => (⟨8681719713241132968120, 0⟩, ⟨8681720798414706779160, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2187716309904465721160, 0⟩, ⟨2187716583358574459880, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨196894549602640000000, 0⟩, ⟨196894574213520000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk187_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk206 compactSamplesD7Chunk206_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk187_ledger : (compactLinkedCheck geometryD7Chunk187 priceD7Chunk187_scores priceD7Chunk187 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk187) 9330821018910720000000000000000 10930349720661840) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk187_checked : compactChargeCheck geometryD7Chunk187 priceD7Chunk187 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk187_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk187_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk187) 9330821018910720000000000000000 10930349720661840 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk187_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk191 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 997060251872580000000⟩, ⟨0, 997059958865220000000⟩)
  | .score2 => (⟨0, 3028107380575966936590⟩, ⟨0, 3028106490702212855310⟩)
  | .score3 => (⟨1994119917730440000000, 0⟩, ⟨1994120503745160000000, 0⟩)
  | .score4 => (⟨14736965389269990500662, 0⟩, ⟨14736969720041961361718, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3028106490702212855310, 0⟩, ⟨3028107380575966936590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨332353319621740000000, 0⟩, ⟨332353417290860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk191_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk210 compactSamplesD7Chunk210_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk191_ledger : (compactLinkedCheck geometryD7Chunk191 priceD7Chunk191_scores priceD7Chunk191 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk191) 9330821018910720000000000000000 18443546603710200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk191_checked : compactChargeCheck geometryD7Chunk191 priceD7Chunk191 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk191_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk191_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk191) 9330821018910720000000000000000 18443546603710200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk191_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk193 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 677312522054220000000⟩, ⟨0, 677312433737800000000⟩)
  | .score2 => (⟨0, 4816441478111157194430⟩, ⟨0, 4816440850083688875700⟩)
  | .score3 => (⟨4741187036164600000000, 0⟩, ⟨4741187654379540000000, 0⟩)
  | .score4 => (⟨30200871791210152944380, 0⟩, ⟨30200875729175476804362, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4816440850083688875700, 0⟩, ⟨4816441478111157194430, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨677312433737800000000, 0⟩, ⟨677312522054220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk193_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk212 compactSamplesD7Chunk212_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk193_ledger : (compactLinkedCheck geometryD7Chunk193 priceD7Chunk193_scores priceD7Chunk193 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk193) 9330821018910720000000000000000 37565984415241800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk193_checked : compactChargeCheck geometryD7Chunk193 priceD7Chunk193 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk193_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk193_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk193) 9330821018910720000000000000000 37565984415241800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk193_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk197 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨490856890066500000000, 0⟩, ⟨490856940323320000000, 0⟩)
  | .score2 => (⟨0, 2508822098256632953580⟩, ⟨0, 2508821841388673582250⟩)
  | .score3 => (⟨3926855120532000000000, 0⟩, ⟨3926855522586560000000, 0⟩)
  | .score4 => (⟨22008694151894760977850, 0⟩, ⟨22008696405274519540428, 0⟩)
  | .residual1 => (⟨490856890066500000000, 0⟩, ⟨490856940323320000000, 0⟩)
  | .residual2 => (⟨2508821841388673582250, 0⟩, ⟨2508822098256632953580, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨490856890066500000000, 0⟩, ⟨490856940323320000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk197_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk216 compactSamplesD7Chunk216_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk197_ledger : (compactLinkedCheck geometryD7Chunk197 priceD7Chunk197_scores priceD7Chunk197 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk197) 9330821018910720000000000000000 27220783843927800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk197_checked : compactChargeCheck geometryD7Chunk197 priceD7Chunk197 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk197_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk197_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk197) 9330821018910720000000000000000 27220783843927800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk197_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk198 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1113671014133520000000, 0⟩, ⟨1113671246217780000000, 0⟩)
  | .score2 => (⟨0, 1154916617657078591190⟩, ⟨0, 1154916376977461979960⟩)
  | .score3 => (⟨3341013042400560000000, 0⟩, ⟨3341013738653340000000, 0⟩)
  | .score4 => (⟨16736733820817270739208, 0⟩, ⟨16736737308680772909562, 0⟩)
  | .residual1 => (⟨1113671014133520000000, 0⟩, ⟨1113671246217780000000, 0⟩)
  | .residual2 => (⟨1154916376977461979960, 0⟩, ⟨1154916617657078591190, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨371223671377840000000, 0⟩, ⟨371223748739260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk198_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk217 compactSamplesD7Chunk217_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk198_ledger : (compactLinkedCheck geometryD7Chunk198 priceD7Chunk198_scores priceD7Chunk198 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk198) 9330821018910720000000000000000 20585310684901200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk198_checked : compactChargeCheck geometryD7Chunk198 priceD7Chunk198 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk198_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk198_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk198) 9330821018910720000000000000000 20585310684901200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk198_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk199 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1125948589813300000000, 0⟩, ⟨1125948698307300000000, 0⟩)
  | .score2 => (⟨0, 250209783471156005490⟩, ⟨0, 250209759361478283290⟩)
  | .score3 => (⟨2251897179626600000000, 0⟩, ⟨2251897396614600000000, 0⟩)
  | .score4 => (⟨10208598558464744663170, 0⟩, ⟨10208599542143486323770, 0⟩)
  | .residual1 => (⟨1125948589813300000000, 0⟩, ⟨1125948698307300000000, 0⟩)
  | .residual2 => (⟨250209759361478283290, 0⟩, ⟨250209783471156005490, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨225189717962660000000, 0⟩, ⟨225189739661460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk199_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk218 compactSamplesD7Chunk218_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk199_ledger : (compactLinkedCheck geometryD7Chunk199 priceD7Chunk199_scores priceD7Chunk199 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk199) 9330821018910720000000000000000 12486964652505000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk199_checked : compactChargeCheck geometryD7Chunk199 priceD7Chunk199 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk199_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk199_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk199) 9330821018910720000000000000000 12486964652505000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk199_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk201 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1518801650268770000000⟩, ⟨0, 1518801431659260000000⟩)
  | .score2 => (⟨0, 3085817224981993455430⟩, ⟨0, 3085816780823277020340⟩)
  | .score3 => (⟨1952744697847620000000, 0⟩, ⟨1952744978916990000000, 0⟩)
  | .score4 => (⟨19349216541751844834556, 0⟩, ⟨19349219326791850001762, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3085816780823277020340, 0⟩, ⟨3085817224981993455430, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨433943266188360000000, 0⟩, ⟨433943328648220000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk201_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk220 compactSamplesD7Chunk220_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk201_ledger : (compactLinkedCheck geometryD7Chunk201 priceD7Chunk201_scores priceD7Chunk201 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk201) 9330821018910720000000000000000 23969955236439800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk201_checked : compactChargeCheck geometryD7Chunk201 priceD7Chunk201 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk201_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk201_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk201) 9330821018910720000000000000000 23969955236439800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk201_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk203 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1478684294200110000000⟩, ⟨0, 1478684130733500000000⟩)
  | .score2 => (⟨0, 5038475271689396347810⟩, ⟨0, 5038474714692561078500⟩)
  | .score3 => (⟨5421841812689500000000, 0⟩, ⟨5421842412067070000000, 0⟩)
  | .score4 => (⟨44200128984186554228100, 0⟩, ⟨44200133870453402188146, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5038474714692561078500, 0⟩, ⟨5038475271689396347810, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨985789420489000000000, 0⟩, ⟨985789529466740000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk203_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk222 compactSamplesD7Chunk222_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk203_ledger : (compactLinkedCheck geometryD7Chunk203 priceD7Chunk203_scores priceD7Chunk203 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk203) 9330821018910720000000000000000 54441567687855600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk203_checked : compactChargeCheck geometryD7Chunk203 priceD7Chunk203 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk203_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk203_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk203) 9330821018910720000000000000000 54441567687855600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk203_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk204 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨372738940769820000000, 0⟩, ⟨372739018736580000000, 0⟩)
  | .score2 => (⟨0, 2319261567989991651540⟩, ⟨0, 2319261082864204011660⟩)
  | .score3 => (⟨4845606230007660000000, 0⟩, ⟨4845607243575540000000, 0⟩)
  | .score4 => (⟨33610100418236700686868, 0⟩, ⟨33610107448547586564492, 0⟩)
  | .residual1 => (⟨372738940769820000000, 0⟩, ⟨372739018736580000000, 0⟩)
  | .residual2 => (⟨2319261082864204011660, 0⟩, ⟨2319261567989991651540, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨745477881539640000000, 0⟩, ⟨745478037473160000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk204_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk223 compactSamplesD7Chunk223_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk204_ledger : (compactLinkedCheck geometryD7Chunk204 priceD7Chunk204_scores priceD7Chunk204 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk204) 9330821018910720000000000000000 41170621369802400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk204_checked : compactChargeCheck geometryD7Chunk204 priceD7Chunk204 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk204_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk204_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk204) 9330821018910720000000000000000 41170621369802400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk204_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk205 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨1130419833402350000000, 0⟩, ⟨1130419970832350000000, 0⟩)
  | .score2 => (⟨0, 502406790928653798110⟩, ⟨0, 502406729848907280110⟩)
  | .score3 => (⟨3391259500207050000000, 0⟩, ⟨3391259912497050000000, 0⟩)
  | .score4 => (⟨20498275651545868645030, 0⟩, ⟨20498278143609383059030, 0⟩)
  | .residual1 => (⟨1130419833402350000000, 0⟩, ⟨1130419970832350000000, 0⟩)
  | .residual2 => (⟨502406729848907280110, 0⟩, ⟨502406790928653798110, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨452167933360940000000, 0⟩, ⟨452167988332940000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk205_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk224 compactSamplesD7Chunk224_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk205_ledger : (compactLinkedCheck geometryD7Chunk205 priceD7Chunk205_scores priceD7Chunk205 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk205) 9330821018910720000000000000000 24973929305010000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk205_checked : compactChargeCheck geometryD7Chunk205 priceD7Chunk205 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk205_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk205_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk205) 9330821018910720000000000000000 24973929305010000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk205_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk206 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 2626211851309720000000⟩, ⟨0, 2626211511704840000000⟩)
  | .score2 => (⟨0, 4085212380493351702590⟩, ⟨0, 4085211852219876902730⟩)
  | .score3 => (⟨5252423023409680000000, 0⟩, ⟨5252423702619440000000, 0⟩)
  | .score4 => (⟨59201778358353187342054, 0⟩, ⟨59201786013948612755282, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨4085211852219876902730, 0⟩, ⟨4085212380493351702590, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1313105755852420000000, 0⟩, ⟨1313105925654860000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk206_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk225 compactSamplesD7Chunk225_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk206_ledger : (compactLinkedCheck geometryD7Chunk206 priceD7Chunk206_scores priceD7Chunk206 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk206) 9330821018910720000000000000000 72274884466428000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk206_checked : compactChargeCheck geometryD7Chunk206 priceD7Chunk206 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk206_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk206_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk206) 9330821018910720000000000000000 72274884466428000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk206_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk207 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score2 => (⟨0, 884371769929212526640⟩, ⟨0, 884371666554285978810⟩)
  | .score3 => (⟨3979689015203700000000, 0⟩, ⟨3979689480392800000000, 0⟩)
  | .score4 => (⟨36082506707062953140130, 0⟩, ⟨36082510924776637972720, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨884371666554285978810, 0⟩, ⟨884371769929212526640, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨795937803040740000000, 0⟩, ⟨795937896078560000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk207_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk226 compactSamplesD7Chunk226_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk207_ledger : (compactLinkedCheck geometryD7Chunk207 priceD7Chunk207_scores priceD7Chunk207 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk207) 9330821018910720000000000000000 43817524818404400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk207_checked : compactChargeCheck geometryD7Chunk207 priceD7Chunk207 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk207_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk207_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk207) 9330821018910720000000000000000 43817524818404400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk207_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk208 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 3202741538818550000000⟩, ⟨0, 3202740987751000000000⟩)
  | .score2 => (⟨0, 1423434776640517290230⟩, ⟨0, 1423434531722622592600⟩)
  | .score3 => (⟨3202740987751000000000, 0⟩, ⟨3202741538818550000000, 0⟩)
  | .score4 => (⟨58076358594866643279800, 0⟩, ⟨58076368587556269507790, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1423434531722622592600, 0⟩, ⟨1423434776640517290230, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨1281096395100400000000, 0⟩, ⟨1281096615527420000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk208_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk227 compactSamplesD7Chunk227_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk208_ledger : (compactLinkedCheck geometryD7Chunk208 priceD7Chunk208_scores priceD7Chunk208 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk208) 9330821018910720000000000000000 70334336778720840) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk208_checked : compactChargeCheck geometryD7Chunk208 priceD7Chunk208 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk208_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk208_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk208) 9330821018910720000000000000000 70334336778720840 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk208_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk209 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 26341937598464800000000⟩, ⟨0, 26341910713934800000000⟩)
  | .score2 => (⟨0, 5853739617649725860240⟩, ⟨0, 5853733643334519371240⟩)
  | .score3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score4 => (⟨238833277268966592048520, 0⟩, ⟨238833521021991096045520, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨5853733643334519371240, 0⟩, ⟨5853739617649725860240, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨5268382142786960000000, 0⟩, ⟨5268387519692960000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk209_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk228 compactSamplesD7Chunk228_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk209_ledger : (compactLinkedCheck geometryD7Chunk209 priceD7Chunk209_scores priceD7Chunk209 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk209) 9330821018910720000000000000000 284731803153990360) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk209_checked : compactChargeCheck geometryD7Chunk209 priceD7Chunk209 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk209_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk209_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk209) 9330821018910720000000000000000 284731803153990360 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk209_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk210 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 255198416861040000000⟩, ⟨0, 255198400819320000000⟩)
  | .score2 => (⟨0, 290362168948533031512⟩, ⟨0, 290362150715244522456⟩)
  | .score3 => (⟨40837531385453911680, 0⟩, ⟨40837533917993719800, 0⟩)
  | .score4 => (⟨642300724626085331532, 0⟩, ⟨642300764862941565384, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨290362150715244522456, 0⟩, ⟨290362168948533031512, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨18374916529920000000, 0⟩, ⟨18374917681200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk210_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk229 compactSamplesD7Chunk229_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk230 compactSamplesD7Chunk230_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk210_ledger : (compactLinkedCheck geometryD7Chunk210 priceD7Chunk210_scores priceD7Chunk210 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk210) 9330821018910720000000000000000 1018336811732100) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk210_checked : compactChargeCheck geometryD7Chunk210 priceD7Chunk210 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk210_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk210_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk210) 9330821018910720000000000000000 1018336811732100 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk210_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk211 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 471862239631860000000⟩, ⟨0, 471862110474040000000⟩)
  | .score2 => (⟨0, 581486617805688304038⟩, ⟨0, 581486458641556048932⟩)
  | .score3 => (⟨157287363008587417060, 0⟩, ⟨157287406061192126790, 0⟩)
  | .score4 => (⟨1514826916303788722804, 0⟩, ⟨1514827330941323384286, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨581486458641556048932, 0⟩, ⟨581486617805688304038, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨42896555497640000000, 0⟩, ⟨42896567239260000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk211_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk231 compactSamplesD7Chunk231_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk232 compactSamplesD7Chunk232_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk211_ledger : (compactLinkedCheck geometryD7Chunk211 priceD7Chunk211_scores priceD7Chunk211 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk211) 9330821018910720000000000000000 2376119227374900) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk211_checked : compactChargeCheck geometryD7Chunk211 priceD7Chunk211 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk211_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk211_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk211) 9330821018910720000000000000000 2376119227374900 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk211_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk212 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 846028924036360000000⟩, ⟨0, 846028620294960000000⟩)
  | .score2 => (⟨0, 1209774795506868070908⟩, ⟨0, 1209774361171528492968⟩)
  | .score3 => (⟨588532065778567376040, 0⟩, ⟨588532277076894106300, 0⟩)
  | .score4 => (⟨3942474864236731324296, 0⟩, ⟨3942476279678623413356, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1209774361171528492968, 0⟩, ⟨1209774795506868070908, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨110350515743760000000, 0⟩, ⟨110350555362200000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk212_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk233 compactSamplesD7Chunk233_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk234 compactSamplesD7Chunk234_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk212_ledger : (compactLinkedCheck geometryD7Chunk212 priceD7Chunk212_scores priceD7Chunk212 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk212) 9330821018910720000000000000000 6110020870392600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk212_checked : compactChargeCheck geometryD7Chunk212 priceD7Chunk212 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk212_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk212_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk212) 9330821018910720000000000000000 6110020870392600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk212_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk213 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 553005122547660000000⟩, ⟨0, 553004985268700000000⟩)
  | .score2 => (⟨0, 798781622511587352838⟩, ⟨0, 798781419053346874970⟩)
  | .score3 => (⟨399386536783941665930, 0⟩, ⟨399386645401758443070, 0⟩)
  | .score4 => (⟨2635783340408962449930, 0⟩, ⟨2635784032625384418826, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨798781419053346874970, 0⟩, ⟨798781622511587352838, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨73733350004420000000, 0⟩, ⟨73733369341580000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk213_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk235 compactSamplesD7Chunk235_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk236 compactSamplesD7Chunk236_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk213_ledger : (compactLinkedCheck geometryD7Chunk213 priceD7Chunk213_scores priceD7Chunk213 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk213) 9330821018910720000000000000000 4073347246928400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk213_checked : compactChargeCheck geometryD7Chunk213 priceD7Chunk213 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk213_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk213_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk213) 9330821018910720000000000000000 4073347246928400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk213_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk014 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 936375450439360000000⟩, ⟨0, 936375411039320000000⟩)
  | .score2 => (⟨0, 3971376093824319216730⟩, ⟨0, 3971375926739031825560⟩)
  | .score3 => (⟨2224327033007310000000, 0⟩, ⟨2224327126582380000000, 0⟩)
  | .score4 => (⟨10041532777277590878436, 0⟩, ⟨10041533199733406189758, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨3971375926739031825560, 0⟩, ⟨3971376093824319216730, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨195107239419120000000, 0⟩, ⟨195107247627460000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk014_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk021 compactSamplesD7Chunk021_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk022 compactSamplesD7Chunk022_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk014_ledger : (compactLinkedCheck geometryD7Chunk014 priceD7Chunk014_scores priceD7Chunk014 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk014) 9330821018910720000000000000000 10971546550272000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk014_checked : compactChargeCheck geometryD7Chunk014 priceD7Chunk014 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk014_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk014_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk014) 9330821018910720000000000000000 10971546550272000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk014_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk015 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 386816641906200000000⟩, ⟨0, 386816549058840000000⟩)
  | .score2 => (⟨0, 1389674276474918393850⟩, ⟨0, 1389673942912258848570⟩)
  | .score3 => (⟨676928960852970000000, 0⟩, ⟨676929123335850000000, 0⟩)
  | .score4 => (⟨3309429828437957407162, 0⟩, ⟨3309430622798548812410, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1389673942912258848570, 0⟩, ⟨1389674276474918393850, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨64469424843140000000, 0⟩, ⟨64469440317700000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk015_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk023 compactSamplesD7Chunk023_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk015_ledger : (compactLinkedCheck geometryD7Chunk015 priceD7Chunk015_scores priceD7Chunk015 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk015) 9330821018910720000000000000000 3631068652604400) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk015_checked : compactChargeCheck geometryD7Chunk015 priceD7Chunk015 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk015_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk015_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk015) 9330821018910720000000000000000 3631068652604400 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk015_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk214 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 1105734186405340000000⟩, ⟨0, 1105733775975040000000⟩)
  | .score2 => (⟨0, 2334305941465446356642⟩, ⟨0, 2334305060710075948372⟩)
  | .score3 => (⟨2150000270035206536380, 0⟩, ⟨2150001094295921151970, 0⟩)
  | .score4 => (⟨10677564927405377202744, 0⟩, ⟨10677568995637162624954, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨2334305060710075948372, 0⟩, ⟨2334305941465446356642, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨294858240781720000000, 0⟩, ⟨294858353088180000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk214_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk237 compactSamplesD7Chunk237_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk238 compactSamplesD7Chunk238_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk214_ledger : (compactLinkedCheck geometryD7Chunk214 priceD7Chunk214_scores priceD7Chunk214 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk214) 9330821018910720000000000000000 16293388987713600) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk214_checked : compactChargeCheck geometryD7Chunk214 priceD7Chunk214 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk214_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk214_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk214) 9330821018910720000000000000000 16293388987713600 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk214_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk215 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 491207882799860000000⟩, ⟨0, 491207750704640000000⟩)
  | .score2 => (⟨0, 709519154222856684818⟩, ⟨0, 709518958531310738512⟩)
  | .score3 => (⟨354755524605254347760, 0⟩, ⟨354755628967624582730, 0⟩)
  | .score4 => (⟨2341238298575625354464, 0⟩, ⟨2341238964037458555366, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨709518958531310738512, 0⟩, ⟨709519154222856684818, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨65493753913440000000, 0⟩, ⟨65493772503620000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk215_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk239 compactSamplesD7Chunk239_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk240 compactSamplesD7Chunk240_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk215_ledger : (compactLinkedCheck geometryD7Chunk215 priceD7Chunk215_scores priceD7Chunk215 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk215) 9330821018910720000000000000000 3620753108380800) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk215_checked : compactChargeCheck geometryD7Chunk215 priceD7Chunk215 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk215_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk215_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk215) 9330821018910720000000000000000 3620753108380800 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk215_ledger).2

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk216 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 663414304910720000000⟩, ⟨0, 663414118518100000000⟩)
  | .score2 => (⟨0, 1130171299235748903456⟩, ⟨0, 1130170970817172085650⟩)
  | .score3 => (⟨794294628586308333610, 0⟩, ⟨794294871708942218720, 0⟩)
  | .score4 => (⟨4423077937964484535830, 0⟩, ⟨4423079260526273325952, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1130170970817172085650, 0⟩, ⟨1130171299235748903456, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨122836549998340000000, 0⟩, ⟨122836586687680000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk216_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk241 compactSamplesD7Chunk241_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk242 compactSamplesD7Chunk242_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk216_ledger : (compactLinkedCheck geometryD7Chunk216 priceD7Chunk216_scores priceD7Chunk216 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk216) 9330821018910720000000000000000 6788912078214000) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk216_checked : compactChargeCheck geometryD7Chunk216 priceD7Chunk216 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk216_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk216_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk216) 9330821018910720000000000000000 6788912078214000 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk216_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk217 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 812129082934080000000⟩, ⟨0, 812128820188680000000⟩)
  | .score2 => (⟨0, 1739086014924750132444⟩, ⟨0, 1739085454337331567504⟩)
  | .score3 => (⟨1624225140218303868600, 0⟩, ⟨1624225661934291994260, 0⟩)
  | .score4 => (⟨8022863561023450742628, 0⟩, ⟨8022866141572778514888, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1739085454337331567504, 0⟩, ⟨1739086014924750132444, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨221486136788400000000, 0⟩, ⟨221486208034440000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk217_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk243 compactSamplesD7Chunk243_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk244 compactSamplesD7Chunk244_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk217_ledger : (compactLinkedCheck geometryD7Chunk217 priceD7Chunk217_scores priceD7Chunk217 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk217) 9330821018910720000000000000000 12220041740785200) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk217_checked : compactChargeCheck geometryD7Chunk217 priceD7Chunk217 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk217_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk217_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk217) 9330821018910720000000000000000 12220041740785200 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk217_ledger).2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk218 : CompactComponent → DS5Score.Lanes × DS5Score.Lanes
  | .score1 => (⟨0, 645083002867780000000⟩, ⟨0, 645082817579900000000⟩)
  | .score2 => (⟨0, 1474171380369080518994⟩, ⟨0, 1474170933580753254150⟩)
  | .score3 => (⟨1460266534649576196590, 0⟩, ⟨1460266996911259440730, 0⟩)
  | .score4 => (⟨7053357690397681062370, 0⟩, ⟨7053359887703270134798, 0⟩)
  | .residual1 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual2 => (⟨1474170933580753254150, 0⟩, ⟨1474171380369080518994, 0⟩)
  | .residual3 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual4 => (⟨0, 0⟩, ⟨0, 0⟩)
  | .rough => (⟨194488142820460000000, 0⟩, ⟨194488203355620000000, 0⟩)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def priceD7Chunk218_scores : List (CompactVerifiedSample 7) := [
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk245 compactSamplesD7Chunk245_checked ⟨0, by decide⟩,
  CompactVerifiedSample.fromChunk compactSamplesD7Chunk246 compactSamplesD7Chunk246_checked ⟨0, by decide⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk218_ledger : (compactLinkedCheck geometryD7Chunk218 priceD7Chunk218_scores priceD7Chunk218 &&
    volumeSumCheck (packetsToGeometry geometryD7Chunk218) 9330821018910720000000000000000 10749110790505500) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk218_checked : compactChargeCheck geometryD7Chunk218 priceD7Chunk218 = true :=
  compactLinkedCheck_sound (Bool.and_eq_true_iff.mp priceD7Chunk218_ledger).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem priceD7Chunk218_volume : volumeSumCheck (packetsToGeometry geometryD7Chunk218) 9330821018910720000000000000000 10749110790505500 = true :=
  (Bool.and_eq_true_iff.mp priceD7Chunk218_ledger).2

end Goldbach.DS6.Finite
