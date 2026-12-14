import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersChunks
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock12
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD7.Goldbach.DoubleSieve6CompactD7DataBlock13

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD7DataBlock22 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_misc : geometryD7Chunk131Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_vertices01 : sliceAll geometryD7Chunk131Packet.geometry.vertices (geometryD7Chunk131Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_vertices02 : sliceAll geometryD7Chunk131Packet.geometry.vertices (geometryD7Chunk131Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_vertices03 : sliceAll geometryD7Chunk131Packet.geometry.vertices (geometryD7Chunk131Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_vertices_all : sliceLedger geometryD7Chunk131Packet.geometry.vertices (geometryD7Chunk131Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk131_vertices01, geometryD7Chunk131_vertices02, geometryD7Chunk131_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes01 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes02 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes03 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes04 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes05 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes06 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes07 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes08 : sliceAll geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_planes_all : sliceLedger geometryD7Chunk131Packet.geometry.planes (fun G => G.check geometryD7Chunk131Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk131_planes01, geometryD7Chunk131_planes02, geometryD7Chunk131_planes03, geometryD7Chunk131_planes04, geometryD7Chunk131_planes05, geometryD7Chunk131_planes06, geometryD7Chunk131_planes07, geometryD7Chunk131_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs01 : sliceAll (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs02 : sliceAll (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs03 : sliceAll (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs04 : sliceAll (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs05 : sliceAll (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs06 : sliceAll (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs07 : sliceAll (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 30 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_pairs_all : sliceLedger (List.range geometryD7Chunk131Packet.geometry.faces.length) geometryD7Chunk131Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk131_pairs01, geometryD7Chunk131_pairs02, geometryD7Chunk131_pairs03, geometryD7Chunk131_pairs04, geometryD7Chunk131_pairs05, geometryD7Chunk131_pairs06, geometryD7Chunk131_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows01 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows02 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows03 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows04 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows05 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows06 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows07 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows08 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows09 : sliceAll (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk131_rows_all : sliceLedger (List.finRange geometryD7Chunk131Packet.masses.length) (geometryD7Chunk131Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk131_rows01, geometryD7Chunk131_rows02, geometryD7Chunk131_rows03, geometryD7Chunk131_rows04, geometryD7Chunk131_rows05, geometryD7Chunk131_rows06, geometryD7Chunk131_rows07, geometryD7Chunk131_rows08, geometryD7Chunk131_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_misc : geometryD7Chunk133Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_vertices01 : sliceAll geometryD7Chunk133Packet.geometry.vertices (geometryD7Chunk133Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_vertices02 : sliceAll geometryD7Chunk133Packet.geometry.vertices (geometryD7Chunk133Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_vertices03 : sliceAll geometryD7Chunk133Packet.geometry.vertices (geometryD7Chunk133Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_vertices_all : sliceLedger geometryD7Chunk133Packet.geometry.vertices (geometryD7Chunk133Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk133_vertices01, geometryD7Chunk133_vertices02, geometryD7Chunk133_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_planes01 : sliceAll geometryD7Chunk133Packet.geometry.planes (fun G => G.check geometryD7Chunk133Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_planes02 : sliceAll geometryD7Chunk133Packet.geometry.planes (fun G => G.check geometryD7Chunk133Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_planes03 : sliceAll geometryD7Chunk133Packet.geometry.planes (fun G => G.check geometryD7Chunk133Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_planes_all : sliceLedger geometryD7Chunk133Packet.geometry.planes (fun G => G.check geometryD7Chunk133Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk133_planes01, geometryD7Chunk133_planes02, geometryD7Chunk133_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_pairs01 : sliceAll (List.range geometryD7Chunk133Packet.geometry.faces.length) geometryD7Chunk133Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_pairs02 : sliceAll (List.range geometryD7Chunk133Packet.geometry.faces.length) geometryD7Chunk133Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_pairs03 : sliceAll (List.range geometryD7Chunk133Packet.geometry.faces.length) geometryD7Chunk133Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_pairs_all : sliceLedger (List.range geometryD7Chunk133Packet.geometry.faces.length) geometryD7Chunk133Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk133_pairs01, geometryD7Chunk133_pairs02, geometryD7Chunk133_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_rows01 : sliceAll (List.finRange geometryD7Chunk133Packet.masses.length) (geometryD7Chunk133Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_rows02 : sliceAll (List.finRange geometryD7Chunk133Packet.masses.length) (geometryD7Chunk133Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_rows03 : sliceAll (List.finRange geometryD7Chunk133Packet.masses.length) (geometryD7Chunk133Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_rows04 : sliceAll (List.finRange geometryD7Chunk133Packet.masses.length) (geometryD7Chunk133Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk133_rows_all : sliceLedger (List.finRange geometryD7Chunk133Packet.masses.length) (geometryD7Chunk133Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk133_rows01, geometryD7Chunk133_rows02, geometryD7Chunk133_rows03, geometryD7Chunk133_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_misc : geometryD7Chunk134Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_vertices01 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_vertices02 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_vertices03 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_vertices04 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 21 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_vertices_all : sliceLedger geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 0 [7, 7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk134_vertices01, geometryD7Chunk134_vertices02, geometryD7Chunk134_vertices03, geometryD7Chunk134_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes01 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes02 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes03 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes04 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes05 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes06 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes07 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes08 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes09 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes10 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes11 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes12 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 44 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_planes_all : sliceLedger geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk134_planes01, geometryD7Chunk134_planes02, geometryD7Chunk134_planes03, geometryD7Chunk134_planes04, geometryD7Chunk134_planes05, geometryD7Chunk134_planes06, geometryD7Chunk134_planes07, geometryD7Chunk134_planes08, geometryD7Chunk134_planes09, geometryD7Chunk134_planes10, geometryD7Chunk134_planes11, geometryD7Chunk134_planes12] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs01 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs02 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs03 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs04 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs05 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs06 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs07 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs08 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs09 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs10 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs11 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 50 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_pairs_all : sliceLedger (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk134_pairs01, geometryD7Chunk134_pairs02, geometryD7Chunk134_pairs03, geometryD7Chunk134_pairs04, geometryD7Chunk134_pairs05, geometryD7Chunk134_pairs06, geometryD7Chunk134_pairs07, geometryD7Chunk134_pairs08, geometryD7Chunk134_pairs09, geometryD7Chunk134_pairs10, geometryD7Chunk134_pairs11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows01 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows02 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows03 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows04 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows05 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows06 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows07 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows08 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows09 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows10 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows11 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows12 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows13 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows14 : sliceAll (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk134_rows_all : sliceLedger (List.finRange geometryD7Chunk134Packet.masses.length) (geometryD7Chunk134Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk134_rows01, geometryD7Chunk134_rows02, geometryD7Chunk134_rows03, geometryD7Chunk134_rows04, geometryD7Chunk134_rows05, geometryD7Chunk134_rows06, geometryD7Chunk134_rows07, geometryD7Chunk134_rows08, geometryD7Chunk134_rows09, geometryD7Chunk134_rows10, geometryD7Chunk134_rows11, geometryD7Chunk134_rows12, geometryD7Chunk134_rows13, geometryD7Chunk134_rows14] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_misc : geometryD7Chunk135Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_vertices01 : sliceAll geometryD7Chunk135Packet.geometry.vertices (geometryD7Chunk135Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_vertices02 : sliceAll geometryD7Chunk135Packet.geometry.vertices (geometryD7Chunk135Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_vertices03 : sliceAll geometryD7Chunk135Packet.geometry.vertices (geometryD7Chunk135Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_vertices_all : sliceLedger geometryD7Chunk135Packet.geometry.vertices (geometryD7Chunk135Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk135_vertices01, geometryD7Chunk135_vertices02, geometryD7Chunk135_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes01 : sliceAll geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes02 : sliceAll geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes03 : sliceAll geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes04 : sliceAll geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes05 : sliceAll geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes06 : sliceAll geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes07 : sliceAll geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_planes_all : sliceLedger geometryD7Chunk135Packet.geometry.planes (fun G => G.check geometryD7Chunk135Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk135_planes01, geometryD7Chunk135_planes02, geometryD7Chunk135_planes03, geometryD7Chunk135_planes04, geometryD7Chunk135_planes05, geometryD7Chunk135_planes06, geometryD7Chunk135_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_pairs01 : sliceAll (List.range geometryD7Chunk135Packet.geometry.faces.length) geometryD7Chunk135Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_pairs02 : sliceAll (List.range geometryD7Chunk135Packet.geometry.faces.length) geometryD7Chunk135Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_pairs03 : sliceAll (List.range geometryD7Chunk135Packet.geometry.faces.length) geometryD7Chunk135Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_pairs04 : sliceAll (List.range geometryD7Chunk135Packet.geometry.faces.length) geometryD7Chunk135Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_pairs05 : sliceAll (List.range geometryD7Chunk135Packet.geometry.faces.length) geometryD7Chunk135Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_pairs06 : sliceAll (List.range geometryD7Chunk135Packet.geometry.faces.length) geometryD7Chunk135Packet.pairTests 25 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_pairs_all : sliceLedger (List.range geometryD7Chunk135Packet.geometry.faces.length) geometryD7Chunk135Packet.pairTests 0 [5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk135_pairs01, geometryD7Chunk135_pairs02, geometryD7Chunk135_pairs03, geometryD7Chunk135_pairs04, geometryD7Chunk135_pairs05, geometryD7Chunk135_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows01 : sliceAll (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows02 : sliceAll (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows03 : sliceAll (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows04 : sliceAll (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows05 : sliceAll (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows06 : sliceAll (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows07 : sliceAll (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk135_rows_all : sliceLedger (List.finRange geometryD7Chunk135Packet.masses.length) (geometryD7Chunk135Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk135_rows01, geometryD7Chunk135_rows02, geometryD7Chunk135_rows03, geometryD7Chunk135_rows04, geometryD7Chunk135_rows05, geometryD7Chunk135_rows06, geometryD7Chunk135_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_misc : geometryD7Chunk137Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_vertices01 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_vertices02 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_vertices03 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_vertices04 : sliceAll geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_vertices_all : sliceLedger geometryD7Chunk137Packet.geometry.vertices (geometryD7Chunk137Packet.vertexTest compactGrid) 0 [7, 7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk137_vertices01, geometryD7Chunk137_vertices02, geometryD7Chunk137_vertices03, geometryD7Chunk137_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes01 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes02 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes03 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes04 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes05 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes06 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes07 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes08 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes09 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes10 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes11 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes12 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes13 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes14 : sliceAll geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 52 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_planes_all : sliceLedger geometryD7Chunk137Packet.geometry.planes (fun G => G.check geometryD7Chunk137Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk137_planes01, geometryD7Chunk137_planes02, geometryD7Chunk137_planes03, geometryD7Chunk137_planes04, geometryD7Chunk137_planes05, geometryD7Chunk137_planes06, geometryD7Chunk137_planes07, geometryD7Chunk137_planes08, geometryD7Chunk137_planes09, geometryD7Chunk137_planes10, geometryD7Chunk137_planes11, geometryD7Chunk137_planes12, geometryD7Chunk137_planes13, geometryD7Chunk137_planes14] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs01 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs02 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs03 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs04 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs05 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs06 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs07 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs08 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs09 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs10 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs11 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs12 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs13 : sliceAll (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 60 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_pairs_all : sliceLedger (List.range geometryD7Chunk137Packet.geometry.faces.length) geometryD7Chunk137Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk137_pairs01, geometryD7Chunk137_pairs02, geometryD7Chunk137_pairs03, geometryD7Chunk137_pairs04, geometryD7Chunk137_pairs05, geometryD7Chunk137_pairs06, geometryD7Chunk137_pairs07, geometryD7Chunk137_pairs08, geometryD7Chunk137_pairs09, geometryD7Chunk137_pairs10, geometryD7Chunk137_pairs11, geometryD7Chunk137_pairs12, geometryD7Chunk137_pairs13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows01 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows02 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows03 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows04 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows05 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows06 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows07 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows08 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows09 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows10 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows11 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows12 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows13 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows14 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows15 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows16 : sliceAll (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk137_rows_all : sliceLedger (List.finRange geometryD7Chunk137Packet.masses.length) (geometryD7Chunk137Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk137_rows01, geometryD7Chunk137_rows02, geometryD7Chunk137_rows03, geometryD7Chunk137_rows04, geometryD7Chunk137_rows05, geometryD7Chunk137_rows06, geometryD7Chunk137_rows07, geometryD7Chunk137_rows08, geometryD7Chunk137_rows09, geometryD7Chunk137_rows10, geometryD7Chunk137_rows11, geometryD7Chunk137_rows12, geometryD7Chunk137_rows13, geometryD7Chunk137_rows14, geometryD7Chunk137_rows15, geometryD7Chunk137_rows16] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_misc : geometryD7Chunk138Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_vertices01 : sliceAll geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_vertices02 : sliceAll geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_vertices03 : sliceAll geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_vertices_all : sliceLedger geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk138_vertices01, geometryD7Chunk138_vertices02, geometryD7Chunk138_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes01 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes02 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes03 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes04 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes05 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes06 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes07 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes08 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_planes_all : sliceLedger geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk138_planes01, geometryD7Chunk138_planes02, geometryD7Chunk138_planes03, geometryD7Chunk138_planes04, geometryD7Chunk138_planes05, geometryD7Chunk138_planes06, geometryD7Chunk138_planes07, geometryD7Chunk138_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs01 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs02 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs03 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs04 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs05 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs06 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs07 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs08 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs09 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 40 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_pairs_all : sliceLedger (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk138_pairs01, geometryD7Chunk138_pairs02, geometryD7Chunk138_pairs03, geometryD7Chunk138_pairs04, geometryD7Chunk138_pairs05, geometryD7Chunk138_pairs06, geometryD7Chunk138_pairs07, geometryD7Chunk138_pairs08, geometryD7Chunk138_pairs09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows01 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows02 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows03 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows04 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows05 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows06 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows07 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows08 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows09 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows10 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows11 : sliceAll (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk138_rows_all : sliceLedger (List.finRange geometryD7Chunk138Packet.masses.length) (geometryD7Chunk138Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk138_rows01, geometryD7Chunk138_rows02, geometryD7Chunk138_rows03, geometryD7Chunk138_rows04, geometryD7Chunk138_rows05, geometryD7Chunk138_rows06, geometryD7Chunk138_rows07, geometryD7Chunk138_rows08, geometryD7Chunk138_rows09, geometryD7Chunk138_rows10, geometryD7Chunk138_rows11] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_misc : geometryD7Chunk139Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_vertices01 : sliceAll geometryD7Chunk139Packet.geometry.vertices (geometryD7Chunk139Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_vertices02 : sliceAll geometryD7Chunk139Packet.geometry.vertices (geometryD7Chunk139Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_vertices03 : sliceAll geometryD7Chunk139Packet.geometry.vertices (geometryD7Chunk139Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_vertices_all : sliceLedger geometryD7Chunk139Packet.geometry.vertices (geometryD7Chunk139Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk139_vertices01, geometryD7Chunk139_vertices02, geometryD7Chunk139_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_planes01 : sliceAll geometryD7Chunk139Packet.geometry.planes (fun G => G.check geometryD7Chunk139Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_planes02 : sliceAll geometryD7Chunk139Packet.geometry.planes (fun G => G.check geometryD7Chunk139Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_planes03 : sliceAll geometryD7Chunk139Packet.geometry.planes (fun G => G.check geometryD7Chunk139Packet.geometry) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_planes_all : sliceLedger geometryD7Chunk139Packet.geometry.planes (fun G => G.check geometryD7Chunk139Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk139_planes01, geometryD7Chunk139_planes02, geometryD7Chunk139_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_pairs01 : sliceAll (List.range geometryD7Chunk139Packet.geometry.faces.length) geometryD7Chunk139Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_pairs02 : sliceAll (List.range geometryD7Chunk139Packet.geometry.faces.length) geometryD7Chunk139Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_pairs03 : sliceAll (List.range geometryD7Chunk139Packet.geometry.faces.length) geometryD7Chunk139Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_pairs_all : sliceLedger (List.range geometryD7Chunk139Packet.geometry.faces.length) geometryD7Chunk139Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk139_pairs01, geometryD7Chunk139_pairs02, geometryD7Chunk139_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_rows01 : sliceAll (List.finRange geometryD7Chunk139Packet.masses.length) (geometryD7Chunk139Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_rows02 : sliceAll (List.finRange geometryD7Chunk139Packet.masses.length) (geometryD7Chunk139Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_rows03 : sliceAll (List.finRange geometryD7Chunk139Packet.masses.length) (geometryD7Chunk139Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_rows04 : sliceAll (List.finRange geometryD7Chunk139Packet.masses.length) (geometryD7Chunk139Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk139_rows_all : sliceLedger (List.finRange geometryD7Chunk139Packet.masses.length) (geometryD7Chunk139Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk139_rows01, geometryD7Chunk139_rows02, geometryD7Chunk139_rows03, geometryD7Chunk139_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_misc : geometryD7Chunk136Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_vertices01 : sliceAll geometryD7Chunk136Packet.geometry.vertices (geometryD7Chunk136Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_vertices02 : sliceAll geometryD7Chunk136Packet.geometry.vertices (geometryD7Chunk136Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_vertices_all : sliceLedger geometryD7Chunk136Packet.geometry.vertices (geometryD7Chunk136Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk136_vertices01, geometryD7Chunk136_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_planes01 : sliceAll geometryD7Chunk136Packet.geometry.planes (fun G => G.check geometryD7Chunk136Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_planes02 : sliceAll geometryD7Chunk136Packet.geometry.planes (fun G => G.check geometryD7Chunk136Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_planes_all : sliceLedger geometryD7Chunk136Packet.geometry.planes (fun G => G.check geometryD7Chunk136Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk136_planes01, geometryD7Chunk136_planes02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_pairs01 : sliceAll (List.range geometryD7Chunk136Packet.geometry.faces.length) geometryD7Chunk136Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_pairs02 : sliceAll (List.range geometryD7Chunk136Packet.geometry.faces.length) geometryD7Chunk136Packet.pairTests 5 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_pairs_all : sliceLedger (List.range geometryD7Chunk136Packet.geometry.faces.length) geometryD7Chunk136Packet.pairTests 0 [5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk136_pairs01, geometryD7Chunk136_pairs02] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_rows01 : sliceAll (List.finRange geometryD7Chunk136Packet.masses.length) (geometryD7Chunk136Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_rows02 : sliceAll (List.finRange geometryD7Chunk136Packet.masses.length) (geometryD7Chunk136Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk136_rows_all : sliceLedger (List.finRange geometryD7Chunk136Packet.masses.length) (geometryD7Chunk136Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk136_rows01, geometryD7Chunk136_rows02] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_misc : geometryD7Chunk142Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_vertices01 : sliceAll geometryD7Chunk142Packet.geometry.vertices (geometryD7Chunk142Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_vertices02 : sliceAll geometryD7Chunk142Packet.geometry.vertices (geometryD7Chunk142Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_vertices03 : sliceAll geometryD7Chunk142Packet.geometry.vertices (geometryD7Chunk142Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_vertices_all : sliceLedger geometryD7Chunk142Packet.geometry.vertices (geometryD7Chunk142Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk142_vertices01, geometryD7Chunk142_vertices02, geometryD7Chunk142_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_planes01 : sliceAll geometryD7Chunk142Packet.geometry.planes (fun G => G.check geometryD7Chunk142Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_planes02 : sliceAll geometryD7Chunk142Packet.geometry.planes (fun G => G.check geometryD7Chunk142Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_planes03 : sliceAll geometryD7Chunk142Packet.geometry.planes (fun G => G.check geometryD7Chunk142Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_planes04 : sliceAll geometryD7Chunk142Packet.geometry.planes (fun G => G.check geometryD7Chunk142Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_planes_all : sliceLedger geometryD7Chunk142Packet.geometry.planes (fun G => G.check geometryD7Chunk142Packet.geometry) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk142_planes01, geometryD7Chunk142_planes02, geometryD7Chunk142_planes03, geometryD7Chunk142_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_pairs01 : sliceAll (List.range geometryD7Chunk142Packet.geometry.faces.length) geometryD7Chunk142Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_pairs02 : sliceAll (List.range geometryD7Chunk142Packet.geometry.faces.length) geometryD7Chunk142Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_pairs03 : sliceAll (List.range geometryD7Chunk142Packet.geometry.faces.length) geometryD7Chunk142Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_pairs04 : sliceAll (List.range geometryD7Chunk142Packet.geometry.faces.length) geometryD7Chunk142Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_pairs_all : sliceLedger (List.range geometryD7Chunk142Packet.geometry.faces.length) geometryD7Chunk142Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk142_pairs01, geometryD7Chunk142_pairs02, geometryD7Chunk142_pairs03, geometryD7Chunk142_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_rows01 : sliceAll (List.finRange geometryD7Chunk142Packet.masses.length) (geometryD7Chunk142Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_rows02 : sliceAll (List.finRange geometryD7Chunk142Packet.masses.length) (geometryD7Chunk142Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_rows03 : sliceAll (List.finRange geometryD7Chunk142Packet.masses.length) (geometryD7Chunk142Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_rows04 : sliceAll (List.finRange geometryD7Chunk142Packet.masses.length) (geometryD7Chunk142Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_rows05 : sliceAll (List.finRange geometryD7Chunk142Packet.masses.length) (geometryD7Chunk142Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk142_rows_all : sliceLedger (List.finRange geometryD7Chunk142Packet.masses.length) (geometryD7Chunk142Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk142_rows01, geometryD7Chunk142_rows02, geometryD7Chunk142_rows03, geometryD7Chunk142_rows04, geometryD7Chunk142_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_misc : geometryD7Chunk144Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_vertices01 : sliceAll geometryD7Chunk144Packet.geometry.vertices (geometryD7Chunk144Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_vertices02 : sliceAll geometryD7Chunk144Packet.geometry.vertices (geometryD7Chunk144Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_vertices03 : sliceAll geometryD7Chunk144Packet.geometry.vertices (geometryD7Chunk144Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_vertices_all : sliceLedger geometryD7Chunk144Packet.geometry.vertices (geometryD7Chunk144Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk144_vertices01, geometryD7Chunk144_vertices02, geometryD7Chunk144_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_planes01 : sliceAll geometryD7Chunk144Packet.geometry.planes (fun G => G.check geometryD7Chunk144Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_planes02 : sliceAll geometryD7Chunk144Packet.geometry.planes (fun G => G.check geometryD7Chunk144Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_planes03 : sliceAll geometryD7Chunk144Packet.geometry.planes (fun G => G.check geometryD7Chunk144Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_planes04 : sliceAll geometryD7Chunk144Packet.geometry.planes (fun G => G.check geometryD7Chunk144Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_planes05 : sliceAll geometryD7Chunk144Packet.geometry.planes (fun G => G.check geometryD7Chunk144Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_planes_all : sliceLedger geometryD7Chunk144Packet.geometry.planes (fun G => G.check geometryD7Chunk144Packet.geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk144_planes01, geometryD7Chunk144_planes02, geometryD7Chunk144_planes03, geometryD7Chunk144_planes04, geometryD7Chunk144_planes05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_pairs01 : sliceAll (List.range geometryD7Chunk144Packet.geometry.faces.length) geometryD7Chunk144Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_pairs02 : sliceAll (List.range geometryD7Chunk144Packet.geometry.faces.length) geometryD7Chunk144Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_pairs03 : sliceAll (List.range geometryD7Chunk144Packet.geometry.faces.length) geometryD7Chunk144Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_pairs04 : sliceAll (List.range geometryD7Chunk144Packet.geometry.faces.length) geometryD7Chunk144Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_pairs05 : sliceAll (List.range geometryD7Chunk144Packet.geometry.faces.length) geometryD7Chunk144Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_pairs06 : sliceAll (List.range geometryD7Chunk144Packet.geometry.faces.length) geometryD7Chunk144Packet.pairTests 25 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_pairs_all : sliceLedger (List.range geometryD7Chunk144Packet.geometry.faces.length) geometryD7Chunk144Packet.pairTests 0 [5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk144_pairs01, geometryD7Chunk144_pairs02, geometryD7Chunk144_pairs03, geometryD7Chunk144_pairs04, geometryD7Chunk144_pairs05, geometryD7Chunk144_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows01 : sliceAll (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows02 : sliceAll (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows03 : sliceAll (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows04 : sliceAll (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows05 : sliceAll (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows06 : sliceAll (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows07 : sliceAll (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk144_rows_all : sliceLedger (List.finRange geometryD7Chunk144Packet.masses.length) (geometryD7Chunk144Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk144_rows01, geometryD7Chunk144_rows02, geometryD7Chunk144_rows03, geometryD7Chunk144_rows04, geometryD7Chunk144_rows05, geometryD7Chunk144_rows06, geometryD7Chunk144_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_misc : geometryD7Chunk145Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_vertices01 : sliceAll geometryD7Chunk145Packet.geometry.vertices (geometryD7Chunk145Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_vertices02 : sliceAll geometryD7Chunk145Packet.geometry.vertices (geometryD7Chunk145Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_vertices03 : sliceAll geometryD7Chunk145Packet.geometry.vertices (geometryD7Chunk145Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_vertices_all : sliceLedger geometryD7Chunk145Packet.geometry.vertices (geometryD7Chunk145Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk145_vertices01, geometryD7Chunk145_vertices02, geometryD7Chunk145_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_planes01 : sliceAll geometryD7Chunk145Packet.geometry.planes (fun G => G.check geometryD7Chunk145Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_planes02 : sliceAll geometryD7Chunk145Packet.geometry.planes (fun G => G.check geometryD7Chunk145Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_planes03 : sliceAll geometryD7Chunk145Packet.geometry.planes (fun G => G.check geometryD7Chunk145Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_planes_all : sliceLedger geometryD7Chunk145Packet.geometry.planes (fun G => G.check geometryD7Chunk145Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk145_planes01, geometryD7Chunk145_planes02, geometryD7Chunk145_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_pairs01 : sliceAll (List.range geometryD7Chunk145Packet.geometry.faces.length) geometryD7Chunk145Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_pairs02 : sliceAll (List.range geometryD7Chunk145Packet.geometry.faces.length) geometryD7Chunk145Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_pairs03 : sliceAll (List.range geometryD7Chunk145Packet.geometry.faces.length) geometryD7Chunk145Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_pairs04 : sliceAll (List.range geometryD7Chunk145Packet.geometry.faces.length) geometryD7Chunk145Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_pairs_all : sliceLedger (List.range geometryD7Chunk145Packet.geometry.faces.length) geometryD7Chunk145Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk145_pairs01, geometryD7Chunk145_pairs02, geometryD7Chunk145_pairs03, geometryD7Chunk145_pairs04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_rows01 : sliceAll (List.finRange geometryD7Chunk145Packet.masses.length) (geometryD7Chunk145Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_rows02 : sliceAll (List.finRange geometryD7Chunk145Packet.masses.length) (geometryD7Chunk145Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_rows03 : sliceAll (List.finRange geometryD7Chunk145Packet.masses.length) (geometryD7Chunk145Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_rows04 : sliceAll (List.finRange geometryD7Chunk145Packet.masses.length) (geometryD7Chunk145Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_rows05 : sliceAll (List.finRange geometryD7Chunk145Packet.masses.length) (geometryD7Chunk145Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk145_rows_all : sliceLedger (List.finRange geometryD7Chunk145Packet.masses.length) (geometryD7Chunk145Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk145_rows01, geometryD7Chunk145_rows02, geometryD7Chunk145_rows03, geometryD7Chunk145_rows04, geometryD7Chunk145_rows05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_misc : geometryD7Chunk141Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_vertices01 : sliceAll geometryD7Chunk141Packet.geometry.vertices (geometryD7Chunk141Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_vertices02 : sliceAll geometryD7Chunk141Packet.geometry.vertices (geometryD7Chunk141Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_vertices03 : sliceAll geometryD7Chunk141Packet.geometry.vertices (geometryD7Chunk141Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_vertices_all : sliceLedger geometryD7Chunk141Packet.geometry.vertices (geometryD7Chunk141Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk141_vertices01, geometryD7Chunk141_vertices02, geometryD7Chunk141_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes01 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes02 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes03 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes04 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes05 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes06 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes07 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes08 : sliceAll geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_planes_all : sliceLedger geometryD7Chunk141Packet.geometry.planes (fun G => G.check geometryD7Chunk141Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk141_planes01, geometryD7Chunk141_planes02, geometryD7Chunk141_planes03, geometryD7Chunk141_planes04, geometryD7Chunk141_planes05, geometryD7Chunk141_planes06, geometryD7Chunk141_planes07, geometryD7Chunk141_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs01 : sliceAll (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs02 : sliceAll (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs03 : sliceAll (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs04 : sliceAll (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs05 : sliceAll (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs06 : sliceAll (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs07 : sliceAll (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 30 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_pairs_all : sliceLedger (List.range geometryD7Chunk141Packet.geometry.faces.length) geometryD7Chunk141Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk141_pairs01, geometryD7Chunk141_pairs02, geometryD7Chunk141_pairs03, geometryD7Chunk141_pairs04, geometryD7Chunk141_pairs05, geometryD7Chunk141_pairs06, geometryD7Chunk141_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows01 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows02 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows03 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows04 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows05 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows06 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows07 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows08 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows09 : sliceAll (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk141_rows_all : sliceLedger (List.finRange geometryD7Chunk141Packet.masses.length) (geometryD7Chunk141Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk141_rows01, geometryD7Chunk141_rows02, geometryD7Chunk141_rows03, geometryD7Chunk141_rows04, geometryD7Chunk141_rows05, geometryD7Chunk141_rows06, geometryD7Chunk141_rows07, geometryD7Chunk141_rows08, geometryD7Chunk141_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_misc : geometryD7Chunk152Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_vertices01 : sliceAll geometryD7Chunk152Packet.geometry.vertices (geometryD7Chunk152Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_vertices02 : sliceAll geometryD7Chunk152Packet.geometry.vertices (geometryD7Chunk152Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_vertices_all : sliceLedger geometryD7Chunk152Packet.geometry.vertices (geometryD7Chunk152Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk152_vertices01, geometryD7Chunk152_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_planes01 : sliceAll geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_planes02 : sliceAll geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_planes03 : sliceAll geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_planes_all : sliceLedger geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk152_planes01, geometryD7Chunk152_planes02, geometryD7Chunk152_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_pairs01 : sliceAll (List.range geometryD7Chunk152Packet.geometry.faces.length) geometryD7Chunk152Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_pairs02 : sliceAll (List.range geometryD7Chunk152Packet.geometry.faces.length) geometryD7Chunk152Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_pairs_all : sliceLedger (List.range geometryD7Chunk152Packet.geometry.faces.length) geometryD7Chunk152Packet.pairTests 0 [5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk152_pairs01, geometryD7Chunk152_pairs02] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_rows01 : sliceAll (List.finRange geometryD7Chunk152Packet.masses.length) (geometryD7Chunk152Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_rows02 : sliceAll (List.finRange geometryD7Chunk152Packet.masses.length) (geometryD7Chunk152Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_rows03 : sliceAll (List.finRange geometryD7Chunk152Packet.masses.length) (geometryD7Chunk152Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk152_rows_all : sliceLedger (List.finRange geometryD7Chunk152Packet.masses.length) (geometryD7Chunk152Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk152_rows01, geometryD7Chunk152_rows02, geometryD7Chunk152_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_misc : geometryD7Chunk154Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_vertices01 : sliceAll geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_vertices02 : sliceAll geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_vertices03 : sliceAll geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_vertices_all : sliceLedger geometryD7Chunk154Packet.geometry.vertices (geometryD7Chunk154Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk154_vertices01, geometryD7Chunk154_vertices02, geometryD7Chunk154_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes01 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes02 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes03 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes04 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes05 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes06 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes07 : sliceAll geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 24 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_planes_all : sliceLedger geometryD7Chunk154Packet.geometry.planes (fun G => G.check geometryD7Chunk154Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk154_planes01, geometryD7Chunk154_planes02, geometryD7Chunk154_planes03, geometryD7Chunk154_planes04, geometryD7Chunk154_planes05, geometryD7Chunk154_planes06, geometryD7Chunk154_planes07] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_pairs01 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_pairs02 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_pairs03 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_pairs04 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_pairs05 : sliceAll (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 20 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_pairs_all : sliceLedger (List.range geometryD7Chunk154Packet.geometry.faces.length) geometryD7Chunk154Packet.pairTests 0 [5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk154_pairs01, geometryD7Chunk154_pairs02, geometryD7Chunk154_pairs03, geometryD7Chunk154_pairs04, geometryD7Chunk154_pairs05] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_rows01 : sliceAll (List.finRange geometryD7Chunk154Packet.masses.length) (geometryD7Chunk154Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_rows02 : sliceAll (List.finRange geometryD7Chunk154Packet.masses.length) (geometryD7Chunk154Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_rows03 : sliceAll (List.finRange geometryD7Chunk154Packet.masses.length) (geometryD7Chunk154Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_rows04 : sliceAll (List.finRange geometryD7Chunk154Packet.masses.length) (geometryD7Chunk154Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_rows05 : sliceAll (List.finRange geometryD7Chunk154Packet.masses.length) (geometryD7Chunk154Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_rows06 : sliceAll (List.finRange geometryD7Chunk154Packet.masses.length) (geometryD7Chunk154Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk154_rows_all : sliceLedger (List.finRange geometryD7Chunk154Packet.masses.length) (geometryD7Chunk154Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk154_rows01, geometryD7Chunk154_rows02, geometryD7Chunk154_rows03, geometryD7Chunk154_rows04, geometryD7Chunk154_rows05, geometryD7Chunk154_rows06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_misc : geometryD7Chunk155Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_vertices01 : sliceAll geometryD7Chunk155Packet.geometry.vertices (geometryD7Chunk155Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_vertices02 : sliceAll geometryD7Chunk155Packet.geometry.vertices (geometryD7Chunk155Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_vertices_all : sliceLedger geometryD7Chunk155Packet.geometry.vertices (geometryD7Chunk155Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk155_vertices01, geometryD7Chunk155_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_planes01 : sliceAll geometryD7Chunk155Packet.geometry.planes (fun G => G.check geometryD7Chunk155Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_planes02 : sliceAll geometryD7Chunk155Packet.geometry.planes (fun G => G.check geometryD7Chunk155Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_planes03 : sliceAll geometryD7Chunk155Packet.geometry.planes (fun G => G.check geometryD7Chunk155Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_planes_all : sliceLedger geometryD7Chunk155Packet.geometry.planes (fun G => G.check geometryD7Chunk155Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk155_planes01, geometryD7Chunk155_planes02, geometryD7Chunk155_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_pairs01 : sliceAll (List.range geometryD7Chunk155Packet.geometry.faces.length) geometryD7Chunk155Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_pairs02 : sliceAll (List.range geometryD7Chunk155Packet.geometry.faces.length) geometryD7Chunk155Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_pairs_all : sliceLedger (List.range geometryD7Chunk155Packet.geometry.faces.length) geometryD7Chunk155Packet.pairTests 0 [5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk155_pairs01, geometryD7Chunk155_pairs02] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_rows01 : sliceAll (List.finRange geometryD7Chunk155Packet.masses.length) (geometryD7Chunk155Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_rows02 : sliceAll (List.finRange geometryD7Chunk155Packet.masses.length) (geometryD7Chunk155Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_rows03 : sliceAll (List.finRange geometryD7Chunk155Packet.masses.length) (geometryD7Chunk155Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk155_rows_all : sliceLedger (List.finRange geometryD7Chunk155Packet.masses.length) (geometryD7Chunk155Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk155_rows01, geometryD7Chunk155_rows02, geometryD7Chunk155_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_misc : geometryD7Chunk156Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_vertices01 : sliceAll geometryD7Chunk156Packet.geometry.vertices (geometryD7Chunk156Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_vertices02 : sliceAll geometryD7Chunk156Packet.geometry.vertices (geometryD7Chunk156Packet.vertexTest compactGrid) 7 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_vertices_all : sliceLedger geometryD7Chunk156Packet.geometry.vertices (geometryD7Chunk156Packet.vertexTest compactGrid) 0 [7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_vertices01, geometryD7Chunk156_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_planes01 : sliceAll geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_planes02 : sliceAll geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_planes03 : sliceAll geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_planes_all : sliceLedger geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_planes01, geometryD7Chunk156_planes02, geometryD7Chunk156_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_pairs01 : sliceAll (List.range geometryD7Chunk156Packet.geometry.faces.length) geometryD7Chunk156Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_pairs02 : sliceAll (List.range geometryD7Chunk156Packet.geometry.faces.length) geometryD7Chunk156Packet.pairTests 5 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_pairs_all : sliceLedger (List.range geometryD7Chunk156Packet.geometry.faces.length) geometryD7Chunk156Packet.pairTests 0 [5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_pairs01, geometryD7Chunk156_pairs02] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_rows01 : sliceAll (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_rows02 : sliceAll (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_rows03 : sliceAll (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk156_rows_all : sliceLedger (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_rows01, geometryD7Chunk156_rows02, geometryD7Chunk156_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_misc : geometryD7Chunk158Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_vertices01 : sliceAll geometryD7Chunk158Packet.geometry.vertices (geometryD7Chunk158Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_vertices02 : sliceAll geometryD7Chunk158Packet.geometry.vertices (geometryD7Chunk158Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_vertices03 : sliceAll geometryD7Chunk158Packet.geometry.vertices (geometryD7Chunk158Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_vertices_all : sliceLedger geometryD7Chunk158Packet.geometry.vertices (geometryD7Chunk158Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk158_vertices01, geometryD7Chunk158_vertices02, geometryD7Chunk158_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes01 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes02 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes03 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes04 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes05 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes06 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes07 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes08 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes09 : sliceAll geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 32 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_planes_all : sliceLedger geometryD7Chunk158Packet.geometry.planes (fun G => G.check geometryD7Chunk158Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk158_planes01, geometryD7Chunk158_planes02, geometryD7Chunk158_planes03, geometryD7Chunk158_planes04, geometryD7Chunk158_planes05, geometryD7Chunk158_planes06, geometryD7Chunk158_planes07, geometryD7Chunk158_planes08, geometryD7Chunk158_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs01 : sliceAll (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs02 : sliceAll (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs03 : sliceAll (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs04 : sliceAll (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs05 : sliceAll (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs06 : sliceAll (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs07 : sliceAll (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 30 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_pairs_all : sliceLedger (List.range geometryD7Chunk158Packet.geometry.faces.length) geometryD7Chunk158Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk158_pairs01, geometryD7Chunk158_pairs02, geometryD7Chunk158_pairs03, geometryD7Chunk158_pairs04, geometryD7Chunk158_pairs05, geometryD7Chunk158_pairs06, geometryD7Chunk158_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows01 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows02 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows03 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows04 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows05 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows06 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows07 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows08 : sliceAll (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk158_rows_all : sliceLedger (List.finRange geometryD7Chunk158Packet.masses.length) (geometryD7Chunk158Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk158_rows01, geometryD7Chunk158_rows02, geometryD7Chunk158_rows03, geometryD7Chunk158_rows04, geometryD7Chunk158_rows05, geometryD7Chunk158_rows06, geometryD7Chunk158_rows07, geometryD7Chunk158_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_misc : geometryD7Chunk159Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_vertices01 : sliceAll geometryD7Chunk159Packet.geometry.vertices (geometryD7Chunk159Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_vertices02 : sliceAll geometryD7Chunk159Packet.geometry.vertices (geometryD7Chunk159Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_vertices_all : sliceLedger geometryD7Chunk159Packet.geometry.vertices (geometryD7Chunk159Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk159_vertices01, geometryD7Chunk159_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_planes01 : sliceAll geometryD7Chunk159Packet.geometry.planes (fun G => G.check geometryD7Chunk159Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_planes02 : sliceAll geometryD7Chunk159Packet.geometry.planes (fun G => G.check geometryD7Chunk159Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_planes03 : sliceAll geometryD7Chunk159Packet.geometry.planes (fun G => G.check geometryD7Chunk159Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_planes04 : sliceAll geometryD7Chunk159Packet.geometry.planes (fun G => G.check geometryD7Chunk159Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_planes_all : sliceLedger geometryD7Chunk159Packet.geometry.planes (fun G => G.check geometryD7Chunk159Packet.geometry) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk159_planes01, geometryD7Chunk159_planes02, geometryD7Chunk159_planes03, geometryD7Chunk159_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_pairs01 : sliceAll (List.range geometryD7Chunk159Packet.geometry.faces.length) geometryD7Chunk159Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_pairs02 : sliceAll (List.range geometryD7Chunk159Packet.geometry.faces.length) geometryD7Chunk159Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_pairs03 : sliceAll (List.range geometryD7Chunk159Packet.geometry.faces.length) geometryD7Chunk159Packet.pairTests 10 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_pairs_all : sliceLedger (List.range geometryD7Chunk159Packet.geometry.faces.length) geometryD7Chunk159Packet.pairTests 0 [5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk159_pairs01, geometryD7Chunk159_pairs02, geometryD7Chunk159_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_rows01 : sliceAll (List.finRange geometryD7Chunk159Packet.masses.length) (geometryD7Chunk159Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_rows02 : sliceAll (List.finRange geometryD7Chunk159Packet.masses.length) (geometryD7Chunk159Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_rows03 : sliceAll (List.finRange geometryD7Chunk159Packet.masses.length) (geometryD7Chunk159Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_rows04 : sliceAll (List.finRange geometryD7Chunk159Packet.masses.length) (geometryD7Chunk159Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk159_rows_all : sliceLedger (List.finRange geometryD7Chunk159Packet.masses.length) (geometryD7Chunk159Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk159_rows01, geometryD7Chunk159_rows02, geometryD7Chunk159_rows03, geometryD7Chunk159_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_misc : geometryD7Chunk160Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_vertices01 : sliceAll geometryD7Chunk160Packet.geometry.vertices (geometryD7Chunk160Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_vertices02 : sliceAll geometryD7Chunk160Packet.geometry.vertices (geometryD7Chunk160Packet.vertexTest compactGrid) 7 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_vertices_all : sliceLedger geometryD7Chunk160Packet.geometry.vertices (geometryD7Chunk160Packet.vertexTest compactGrid) 0 [7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk160_vertices01, geometryD7Chunk160_vertices02] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_planes01 : sliceAll geometryD7Chunk160Packet.geometry.planes (fun G => G.check geometryD7Chunk160Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_planes02 : sliceAll geometryD7Chunk160Packet.geometry.planes (fun G => G.check geometryD7Chunk160Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_planes03 : sliceAll geometryD7Chunk160Packet.geometry.planes (fun G => G.check geometryD7Chunk160Packet.geometry) 8 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_planes_all : sliceLedger geometryD7Chunk160Packet.geometry.planes (fun G => G.check geometryD7Chunk160Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk160_planes01, geometryD7Chunk160_planes02, geometryD7Chunk160_planes03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_pairs01 : sliceAll (List.range geometryD7Chunk160Packet.geometry.faces.length) geometryD7Chunk160Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_pairs02 : sliceAll (List.range geometryD7Chunk160Packet.geometry.faces.length) geometryD7Chunk160Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_pairs_all : sliceLedger (List.range geometryD7Chunk160Packet.geometry.faces.length) geometryD7Chunk160Packet.pairTests 0 [5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk160_pairs01, geometryD7Chunk160_pairs02] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_rows01 : sliceAll (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_rows02 : sliceAll (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_rows03 : sliceAll (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk160_rows_all : sliceLedger (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk160_rows01, geometryD7Chunk160_rows02, geometryD7Chunk160_rows03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_misc : geometryD7Chunk162Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_vertices01 : sliceAll geometryD7Chunk162Packet.geometry.vertices (geometryD7Chunk162Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_vertices02 : sliceAll geometryD7Chunk162Packet.geometry.vertices (geometryD7Chunk162Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_vertices03 : sliceAll geometryD7Chunk162Packet.geometry.vertices (geometryD7Chunk162Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_vertices_all : sliceLedger geometryD7Chunk162Packet.geometry.vertices (geometryD7Chunk162Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk162_vertices01, geometryD7Chunk162_vertices02, geometryD7Chunk162_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes01 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes02 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes03 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes04 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes05 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes06 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes07 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes08 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes09 : sliceAll geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 32 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_planes_all : sliceLedger geometryD7Chunk162Packet.geometry.planes (fun G => G.check geometryD7Chunk162Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk162_planes01, geometryD7Chunk162_planes02, geometryD7Chunk162_planes03, geometryD7Chunk162_planes04, geometryD7Chunk162_planes05, geometryD7Chunk162_planes06, geometryD7Chunk162_planes07, geometryD7Chunk162_planes08, geometryD7Chunk162_planes09] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_pairs01 : sliceAll (List.range geometryD7Chunk162Packet.geometry.faces.length) geometryD7Chunk162Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_pairs02 : sliceAll (List.range geometryD7Chunk162Packet.geometry.faces.length) geometryD7Chunk162Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_pairs03 : sliceAll (List.range geometryD7Chunk162Packet.geometry.faces.length) geometryD7Chunk162Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_pairs04 : sliceAll (List.range geometryD7Chunk162Packet.geometry.faces.length) geometryD7Chunk162Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_pairs05 : sliceAll (List.range geometryD7Chunk162Packet.geometry.faces.length) geometryD7Chunk162Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_pairs06 : sliceAll (List.range geometryD7Chunk162Packet.geometry.faces.length) geometryD7Chunk162Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_pairs_all : sliceLedger (List.range geometryD7Chunk162Packet.geometry.faces.length) geometryD7Chunk162Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk162_pairs01, geometryD7Chunk162_pairs02, geometryD7Chunk162_pairs03, geometryD7Chunk162_pairs04, geometryD7Chunk162_pairs05, geometryD7Chunk162_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows01 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows02 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows03 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows04 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows05 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows06 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows07 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows08 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk162_rows_all : sliceLedger (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk162_rows01, geometryD7Chunk162_rows02, geometryD7Chunk162_rows03, geometryD7Chunk162_rows04, geometryD7Chunk162_rows05, geometryD7Chunk162_rows06, geometryD7Chunk162_rows07, geometryD7Chunk162_rows08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_misc : geometryD7Chunk163Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_vertices01 : sliceAll geometryD7Chunk163Packet.geometry.vertices (geometryD7Chunk163Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_vertices02 : sliceAll geometryD7Chunk163Packet.geometry.vertices (geometryD7Chunk163Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_vertices03 : sliceAll geometryD7Chunk163Packet.geometry.vertices (geometryD7Chunk163Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_vertices_all : sliceLedger geometryD7Chunk163Packet.geometry.vertices (geometryD7Chunk163Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk163_vertices01, geometryD7Chunk163_vertices02, geometryD7Chunk163_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes01 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes02 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes03 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes04 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes05 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes06 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes07 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes08 : sliceAll geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_planes_all : sliceLedger geometryD7Chunk163Packet.geometry.planes (fun G => G.check geometryD7Chunk163Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk163_planes01, geometryD7Chunk163_planes02, geometryD7Chunk163_planes03, geometryD7Chunk163_planes04, geometryD7Chunk163_planes05, geometryD7Chunk163_planes06, geometryD7Chunk163_planes07, geometryD7Chunk163_planes08] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_pairs01 : sliceAll (List.range geometryD7Chunk163Packet.geometry.faces.length) geometryD7Chunk163Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_pairs02 : sliceAll (List.range geometryD7Chunk163Packet.geometry.faces.length) geometryD7Chunk163Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_pairs03 : sliceAll (List.range geometryD7Chunk163Packet.geometry.faces.length) geometryD7Chunk163Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_pairs04 : sliceAll (List.range geometryD7Chunk163Packet.geometry.faces.length) geometryD7Chunk163Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_pairs05 : sliceAll (List.range geometryD7Chunk163Packet.geometry.faces.length) geometryD7Chunk163Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_pairs06 : sliceAll (List.range geometryD7Chunk163Packet.geometry.faces.length) geometryD7Chunk163Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_pairs_all : sliceLedger (List.range geometryD7Chunk163Packet.geometry.faces.length) geometryD7Chunk163Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk163_pairs01, geometryD7Chunk163_pairs02, geometryD7Chunk163_pairs03, geometryD7Chunk163_pairs04, geometryD7Chunk163_pairs05, geometryD7Chunk163_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows01 : sliceAll (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows02 : sliceAll (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows03 : sliceAll (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows04 : sliceAll (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows05 : sliceAll (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows06 : sliceAll (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows07 : sliceAll (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk163_rows_all : sliceLedger (List.finRange geometryD7Chunk163Packet.masses.length) (geometryD7Chunk163Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk163_rows01, geometryD7Chunk163_rows02, geometryD7Chunk163_rows03, geometryD7Chunk163_rows04, geometryD7Chunk163_rows05, geometryD7Chunk163_rows06, geometryD7Chunk163_rows07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_misc : geometryD7Chunk165Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_vertices01 : sliceAll geometryD7Chunk165Packet.geometry.vertices (geometryD7Chunk165Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_vertices02 : sliceAll geometryD7Chunk165Packet.geometry.vertices (geometryD7Chunk165Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_vertices03 : sliceAll geometryD7Chunk165Packet.geometry.vertices (geometryD7Chunk165Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_vertices_all : sliceLedger geometryD7Chunk165Packet.geometry.vertices (geometryD7Chunk165Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk165_vertices01, geometryD7Chunk165_vertices02, geometryD7Chunk165_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes01 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes02 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes03 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes04 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes05 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes06 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes07 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes08 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes09 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes10 : sliceAll geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_planes_all : sliceLedger geometryD7Chunk165Packet.geometry.planes (fun G => G.check geometryD7Chunk165Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk165_planes01, geometryD7Chunk165_planes02, geometryD7Chunk165_planes03, geometryD7Chunk165_planes04, geometryD7Chunk165_planes05, geometryD7Chunk165_planes06, geometryD7Chunk165_planes07, geometryD7Chunk165_planes08, geometryD7Chunk165_planes09, geometryD7Chunk165_planes10] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs01 : sliceAll (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs02 : sliceAll (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs03 : sliceAll (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs04 : sliceAll (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs05 : sliceAll (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs06 : sliceAll (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs07 : sliceAll (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 30 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_pairs_all : sliceLedger (List.range geometryD7Chunk165Packet.geometry.faces.length) geometryD7Chunk165Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk165_pairs01, geometryD7Chunk165_pairs02, geometryD7Chunk165_pairs03, geometryD7Chunk165_pairs04, geometryD7Chunk165_pairs05, geometryD7Chunk165_pairs06, geometryD7Chunk165_pairs07] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows01 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows02 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows03 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows04 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows05 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows06 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows07 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows08 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows09 : sliceAll (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk165_rows_all : sliceLedger (List.finRange geometryD7Chunk165Packet.masses.length) (geometryD7Chunk165Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk165_rows01, geometryD7Chunk165_rows02, geometryD7Chunk165_rows03, geometryD7Chunk165_rows04, geometryD7Chunk165_rows05, geometryD7Chunk165_rows06, geometryD7Chunk165_rows07, geometryD7Chunk165_rows08, geometryD7Chunk165_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_misc : geometryD7Chunk161Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_vertices01 : sliceAll geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_vertices02 : sliceAll geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_vertices03 : sliceAll geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_vertices_all : sliceLedger geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk161_vertices01, geometryD7Chunk161_vertices02, geometryD7Chunk161_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes01 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes02 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes03 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes04 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes05 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes06 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes07 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes08 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes09 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes10 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes11 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 40 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_planes_all : sliceLedger geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk161_planes01, geometryD7Chunk161_planes02, geometryD7Chunk161_planes03, geometryD7Chunk161_planes04, geometryD7Chunk161_planes05, geometryD7Chunk161_planes06, geometryD7Chunk161_planes07, geometryD7Chunk161_planes08, geometryD7Chunk161_planes09, geometryD7Chunk161_planes10, geometryD7Chunk161_planes11] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs01 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs02 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs03 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs04 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs05 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs06 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs07 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs08 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_pairs_all : sliceLedger (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk161_pairs01, geometryD7Chunk161_pairs02, geometryD7Chunk161_pairs03, geometryD7Chunk161_pairs04, geometryD7Chunk161_pairs05, geometryD7Chunk161_pairs06, geometryD7Chunk161_pairs07, geometryD7Chunk161_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows01 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows02 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows03 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows04 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows05 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows06 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows07 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows08 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows09 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows10 : sliceAll (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk161_rows_all : sliceLedger (List.finRange geometryD7Chunk161Packet.masses.length) (geometryD7Chunk161Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk161_rows01, geometryD7Chunk161_rows02, geometryD7Chunk161_rows03, geometryD7Chunk161_rows04, geometryD7Chunk161_rows05, geometryD7Chunk161_rows06, geometryD7Chunk161_rows07, geometryD7Chunk161_rows08, geometryD7Chunk161_rows09, geometryD7Chunk161_rows10] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_misc : geometryD7Chunk167Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_vertices01 : sliceAll geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_vertices02 : sliceAll geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_vertices03 : sliceAll geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_vertices_all : sliceLedger geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk167_vertices01, geometryD7Chunk167_vertices02, geometryD7Chunk167_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_planes01 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_planes02 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_planes03 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_planes04 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_planes_all : sliceLedger geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk167_planes01, geometryD7Chunk167_planes02, geometryD7Chunk167_planes03, geometryD7Chunk167_planes04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_pairs01 : sliceAll (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_pairs02 : sliceAll (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_pairs03 : sliceAll (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 10 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_pairs_all : sliceLedger (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 0 [5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk167_pairs01, geometryD7Chunk167_pairs02, geometryD7Chunk167_pairs03] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_rows01 : sliceAll (List.finRange geometryD7Chunk167Packet.masses.length) (geometryD7Chunk167Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_rows02 : sliceAll (List.finRange geometryD7Chunk167Packet.masses.length) (geometryD7Chunk167Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_rows03 : sliceAll (List.finRange geometryD7Chunk167Packet.masses.length) (geometryD7Chunk167Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_rows04 : sliceAll (List.finRange geometryD7Chunk167Packet.masses.length) (geometryD7Chunk167Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk167_rows_all : sliceLedger (List.finRange geometryD7Chunk167Packet.masses.length) (geometryD7Chunk167Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk167_rows01, geometryD7Chunk167_rows02, geometryD7Chunk167_rows03, geometryD7Chunk167_rows04] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_misc : geometryD7Chunk168Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_vertices01 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_vertices02 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_vertices03 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_vertices04 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 21 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_vertices05 : sliceAll geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 28 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_vertices_all : sliceLedger geometryD7Chunk168Packet.geometry.vertices (geometryD7Chunk168Packet.vertexTest compactGrid) 0 [7, 7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk168_vertices01, geometryD7Chunk168_vertices02, geometryD7Chunk168_vertices03, geometryD7Chunk168_vertices04, geometryD7Chunk168_vertices05] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes01 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes02 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes03 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes04 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes05 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes06 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes07 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes08 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes09 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes10 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes11 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes12 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes13 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes14 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes15 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes16 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes17 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes18 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 68 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes19 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 72 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes20 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 76 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes21 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 80 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes22 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 84 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes23 : sliceAll geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 88 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_planes_all : sliceLedger geometryD7Chunk168Packet.geometry.planes (fun G => G.check geometryD7Chunk168Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk168_planes01, geometryD7Chunk168_planes02, geometryD7Chunk168_planes03, geometryD7Chunk168_planes04, geometryD7Chunk168_planes05, geometryD7Chunk168_planes06, geometryD7Chunk168_planes07, geometryD7Chunk168_planes08, geometryD7Chunk168_planes09, geometryD7Chunk168_planes10, geometryD7Chunk168_planes11, geometryD7Chunk168_planes12, geometryD7Chunk168_planes13, geometryD7Chunk168_planes14, geometryD7Chunk168_planes15, geometryD7Chunk168_planes16, geometryD7Chunk168_planes17, geometryD7Chunk168_planes18, geometryD7Chunk168_planes19, geometryD7Chunk168_planes20, geometryD7Chunk168_planes21, geometryD7Chunk168_planes22, geometryD7Chunk168_planes23] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs01 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs02 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs03 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs04 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs05 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs06 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs07 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs08 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs09 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs10 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs11 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs12 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs13 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 60 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs14 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 65 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs15 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 70 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs16 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 75 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs17 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 80 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs18 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 85 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs19 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 90 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs20 : sliceAll (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 95 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_pairs_all : sliceLedger (List.range geometryD7Chunk168Packet.geometry.faces.length) geometryD7Chunk168Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk168_pairs01, geometryD7Chunk168_pairs02, geometryD7Chunk168_pairs03, geometryD7Chunk168_pairs04, geometryD7Chunk168_pairs05, geometryD7Chunk168_pairs06, geometryD7Chunk168_pairs07, geometryD7Chunk168_pairs08, geometryD7Chunk168_pairs09, geometryD7Chunk168_pairs10, geometryD7Chunk168_pairs11, geometryD7Chunk168_pairs12, geometryD7Chunk168_pairs13, geometryD7Chunk168_pairs14, geometryD7Chunk168_pairs15, geometryD7Chunk168_pairs16, geometryD7Chunk168_pairs17, geometryD7Chunk168_pairs18, geometryD7Chunk168_pairs19, geometryD7Chunk168_pairs20] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows01 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows02 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows03 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows04 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows05 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows06 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows07 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows08 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows09 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows10 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows11 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows12 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows13 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows14 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows15 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows16 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows17 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 64 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows18 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 68 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows19 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 72 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows20 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 76 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows21 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 80 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows22 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 84 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows23 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 88 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows24 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 92 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows25 : sliceAll (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 96 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk168_rows_all : sliceLedger (List.finRange geometryD7Chunk168Packet.masses.length) (geometryD7Chunk168Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk168_rows01, geometryD7Chunk168_rows02, geometryD7Chunk168_rows03, geometryD7Chunk168_rows04, geometryD7Chunk168_rows05, geometryD7Chunk168_rows06, geometryD7Chunk168_rows07, geometryD7Chunk168_rows08, geometryD7Chunk168_rows09, geometryD7Chunk168_rows10, geometryD7Chunk168_rows11, geometryD7Chunk168_rows12, geometryD7Chunk168_rows13, geometryD7Chunk168_rows14, geometryD7Chunk168_rows15, geometryD7Chunk168_rows16, geometryD7Chunk168_rows17, geometryD7Chunk168_rows18, geometryD7Chunk168_rows19, geometryD7Chunk168_rows20, geometryD7Chunk168_rows21, geometryD7Chunk168_rows22, geometryD7Chunk168_rows23, geometryD7Chunk168_rows24, geometryD7Chunk168_rows25] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_misc : geometryD7Chunk169Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_vertices01 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_vertices02 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_vertices03 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_vertices04 : sliceAll geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 21 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_vertices_all : sliceLedger geometryD7Chunk169Packet.geometry.vertices (geometryD7Chunk169Packet.vertexTest compactGrid) 0 [7, 7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk169_vertices01, geometryD7Chunk169_vertices02, geometryD7Chunk169_vertices03, geometryD7Chunk169_vertices04] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes01 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes02 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes03 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes04 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes05 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes06 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes07 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes08 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes09 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes10 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes11 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes12 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes13 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes14 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes15 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes16 : sliceAll geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 60 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_planes_all : sliceLedger geometryD7Chunk169Packet.geometry.planes (fun G => G.check geometryD7Chunk169Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk169_planes01, geometryD7Chunk169_planes02, geometryD7Chunk169_planes03, geometryD7Chunk169_planes04, geometryD7Chunk169_planes05, geometryD7Chunk169_planes06, geometryD7Chunk169_planes07, geometryD7Chunk169_planes08, geometryD7Chunk169_planes09, geometryD7Chunk169_planes10, geometryD7Chunk169_planes11, geometryD7Chunk169_planes12, geometryD7Chunk169_planes13, geometryD7Chunk169_planes14, geometryD7Chunk169_planes15, geometryD7Chunk169_planes16] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs01 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs02 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs03 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs04 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs05 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs06 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs07 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs08 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 35 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs09 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 40 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs10 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 45 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs11 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 50 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs12 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 55 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs13 : sliceAll (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_pairs_all : sliceLedger (List.range geometryD7Chunk169Packet.geometry.faces.length) geometryD7Chunk169Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk169_pairs01, geometryD7Chunk169_pairs02, geometryD7Chunk169_pairs03, geometryD7Chunk169_pairs04, geometryD7Chunk169_pairs05, geometryD7Chunk169_pairs06, geometryD7Chunk169_pairs07, geometryD7Chunk169_pairs08, geometryD7Chunk169_pairs09, geometryD7Chunk169_pairs10, geometryD7Chunk169_pairs11, geometryD7Chunk169_pairs12, geometryD7Chunk169_pairs13] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows01 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows02 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows03 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows04 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows05 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows06 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows07 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows08 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows09 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows10 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows11 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows12 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows13 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows14 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows15 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows16 : sliceAll (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk169_rows_all : sliceLedger (List.finRange geometryD7Chunk169Packet.masses.length) (geometryD7Chunk169Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk169_rows01, geometryD7Chunk169_rows02, geometryD7Chunk169_rows03, geometryD7Chunk169_rows04, geometryD7Chunk169_rows05, geometryD7Chunk169_rows06, geometryD7Chunk169_rows07, geometryD7Chunk169_rows08, geometryD7Chunk169_rows09, geometryD7Chunk169_rows10, geometryD7Chunk169_rows11, geometryD7Chunk169_rows12, geometryD7Chunk169_rows13, geometryD7Chunk169_rows14, geometryD7Chunk169_rows15, geometryD7Chunk169_rows16] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_misc : geometryD7Chunk166Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_vertices01 : sliceAll geometryD7Chunk166Packet.geometry.vertices (geometryD7Chunk166Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_vertices02 : sliceAll geometryD7Chunk166Packet.geometry.vertices (geometryD7Chunk166Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_vertices03 : sliceAll geometryD7Chunk166Packet.geometry.vertices (geometryD7Chunk166Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_vertices_all : sliceLedger geometryD7Chunk166Packet.geometry.vertices (geometryD7Chunk166Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk166_vertices01, geometryD7Chunk166_vertices02, geometryD7Chunk166_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes01 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes02 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes03 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes04 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes05 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes06 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes07 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes08 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes09 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes10 : sliceAll geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 36 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_planes_all : sliceLedger geometryD7Chunk166Packet.geometry.planes (fun G => G.check geometryD7Chunk166Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk166_planes01, geometryD7Chunk166_planes02, geometryD7Chunk166_planes03, geometryD7Chunk166_planes04, geometryD7Chunk166_planes05, geometryD7Chunk166_planes06, geometryD7Chunk166_planes07, geometryD7Chunk166_planes08, geometryD7Chunk166_planes09, geometryD7Chunk166_planes10] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs01 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs02 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs03 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs04 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs05 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs06 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 25 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs07 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 30 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs08 : sliceAll (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 35 1 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_pairs_all : sliceLedger (List.range geometryD7Chunk166Packet.geometry.faces.length) geometryD7Chunk166Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk166_pairs01, geometryD7Chunk166_pairs02, geometryD7Chunk166_pairs03, geometryD7Chunk166_pairs04, geometryD7Chunk166_pairs05, geometryD7Chunk166_pairs06, geometryD7Chunk166_pairs07, geometryD7Chunk166_pairs08] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows01 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows02 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows03 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows04 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows05 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows06 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows07 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows08 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows09 : sliceAll (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk166_rows_all : sliceLedger (List.finRange geometryD7Chunk166Packet.masses.length) (geometryD7Chunk166Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk166_rows01, geometryD7Chunk166_rows02, geometryD7Chunk166_rows03, geometryD7Chunk166_rows04, geometryD7Chunk166_rows05, geometryD7Chunk166_rows06, geometryD7Chunk166_rows07, geometryD7Chunk166_rows08, geometryD7Chunk166_rows09] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_misc : geometryD7Chunk170Packet.miscTest compactGrid = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_vertices01 : sliceAll geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_vertices02 : sliceAll geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_vertices03 : sliceAll geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_vertices_all : sliceLedger geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk170_vertices01, geometryD7Chunk170_vertices02, geometryD7Chunk170_vertices03] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_planes01 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_planes02 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_planes03 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_planes04 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_planes05 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_planes06 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 20 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_planes_all : sliceLedger geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk170_planes01, geometryD7Chunk170_planes02, geometryD7Chunk170_planes03, geometryD7Chunk170_planes04, geometryD7Chunk170_planes05, geometryD7Chunk170_planes06] <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_pairs01 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 0 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_pairs02 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 5 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_pairs03 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 10 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_pairs04 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 15 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_pairs05 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 20 5 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_pairs06 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 25 2 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_pairs_all : sliceLedger (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk170_pairs01, geometryD7Chunk170_pairs02, geometryD7Chunk170_pairs03, geometryD7Chunk170_pairs04, geometryD7Chunk170_pairs05, geometryD7Chunk170_pairs06] <;> decide

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows01 : sliceAll (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows02 : sliceAll (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows03 : sliceAll (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows04 : sliceAll (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows05 : sliceAll (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows06 : sliceAll (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows07 : sliceAll (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD7Chunk170_rows_all : sliceLedger (List.finRange geometryD7Chunk170Packet.masses.length) (geometryD7Chunk170Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk170_rows01, geometryD7Chunk170_rows02, geometryD7Chunk170_rows03, geometryD7Chunk170_rows04, geometryD7Chunk170_rows05, geometryD7Chunk170_rows06, geometryD7Chunk170_rows07] <;> decide

end Goldbach.DS6.Finite
