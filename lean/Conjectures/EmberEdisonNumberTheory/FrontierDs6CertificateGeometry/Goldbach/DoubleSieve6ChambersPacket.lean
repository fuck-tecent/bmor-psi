import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersCheck
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersLocal
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6MassBoxes
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6MassMatch

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6ChambersPacket (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

structure VerifiedMassRow (n : ℕ) where
  row : MassRow
  checked : row.check (n+1) = true

def VerifiedMassRow.fromChunk {n : ℕ} (rows : List MassRow)
    (h : rows.all (MassRow.check (n+1)) = true) (i : Fin rows.length) : VerifiedMassRow n :=
  ⟨rows[i.val], List.all_eq_true.mp h _ (List.getElem_mem _)⟩

structure ChamberPacket (n : ℕ) where
  geometry : ChamberCode n
  assignment : List (List ℕ)
  masses : List (VerifiedMassRow n)
  signature : ℕ

def ChamberPacket.groupIndex {n : ℕ} (C : ChamberPacket n) (i j : ℕ) : ℕ :=
  (C.assignment.getD i []).getD (j-i-1) 0

def Point.signatureNumber {k : ℕ} (p : Point k) (g : Grid) : ℕ :=
  (p.signature g).foldl (fun x b => 2*x + if b then 1 else 0) 0

def ChamberPacket.check {n : ℕ} (C : ChamberPacket n) (g : Grid) (orders : List ℕ) : Bool :=
  C.geometry.vertexCheck g && C.geometry.planes.all (·.check C.geometry) &&
    C.geometry.coverCheck C.groupIndex && decide (C.masses.length = C.geometry.faces.length) &&
    decide (C.signature = C.geometry.sample.signatureNumber g) &&
    (List.finRange C.masses.length).all fun i =>
      let row := C.masses[i.val].row
      row.input.shapeCheck (n+1) && row.input.volumeCheck n &&
        row.input.matchCheck (C.geometry.simplex i.val) g && decide (row.order ∈ orders)

end Goldbach.DS6.Finite
