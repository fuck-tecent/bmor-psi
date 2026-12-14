import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD2ToD5.Goldbach.DoubleSieve6ChambersLedger

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7FinitePageAssembly (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite
private theorem packetVolume_append {n unit a b : ℕ} {A B : List (ChamberPacket n)}
    (ha : volumeSumCheck (packetsToGeometry A) unit a = true)
    (hb : volumeSumCheck (packetsToGeometry B) unit b = true) :
    volumeSumCheck (packetsToGeometry (A ++ B)) unit (a + b) = true := by
  simp only [volumeSumCheck, packetsToGeometry, List.flatMap_append, List.all_append,
    List.map_append, List.sum_append, Bool.and_eq_true, decide_eq_true_eq] at ha hb ⊢
  exact ⟨⟨ha.1.1, ha.1.2, hb.1.2⟩, congrArg₂ Nat.add (of_decide_eq_true ha.2) (of_decide_eq_true hb.2)⟩

theorem packetChecks_append {n : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    {g : DS6.Grid} {orders : List ℕ}
    (hA : (A.flatMap Prod.fst).all (fun C => C.check g orders) = true)
    (hB : (B.flatMap Prod.fst).all (fun C => C.check g orders) = true) :
    ((A ++ B).flatMap Prod.fst).all (fun C => C.check g orders) = true := by
  simp only [List.flatMap_append, List.all_append, hA, hB, Bool.and_self]

theorem packetSignatures_append {n : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    {a b : List ℕ} (hA : (A.flatMap Prod.fst).map ChamberPacket.signature = a)
    (hB : (B.flatMap Prod.fst).map ChamberPacket.signature = b) :
    ((A ++ B).flatMap Prod.fst).map ChamberPacket.signature = a ++ b := by
  rw [List.flatMap_append, List.map_append, hA, hB]

theorem packetVolumes_append {n unit : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    (hA : A.all (fun p => volumeSumCheck (packetsToGeometry p.1) unit p.2) = true)
    (hB : B.all (fun p => volumeSumCheck (packetsToGeometry p.1) unit p.2) = true) :
    (A ++ B).all (fun p => volumeSumCheck (packetsToGeometry p.1) unit p.2) = true := by
  simp only [List.all_append, hA, hB, Bool.and_self]

theorem packetVolumeTotals_append {n unit a b : ℕ} {A B : List (List (ChamberPacket n) × ℕ)}
    (hA : volumeSumCheck (packetsToGeometry (A.flatMap Prod.fst)) unit a = true)
    (hB : volumeSumCheck (packetsToGeometry (B.flatMap Prod.fst)) unit b = true) :
    volumeSumCheck (packetsToGeometry ((A ++ B).flatMap Prod.fst)) unit (a + b) = true := by
  rw [List.flatMap_append]
  exact packetVolume_append hA hB

end Goldbach.DS7.Finite
