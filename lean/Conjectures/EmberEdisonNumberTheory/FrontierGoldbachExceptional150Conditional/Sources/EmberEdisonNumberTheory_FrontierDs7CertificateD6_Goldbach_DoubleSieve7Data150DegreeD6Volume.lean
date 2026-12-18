import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7CertificateD6_Goldbach_DoubleSieve7Data150DegreeD6Packets
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Data150DegreeD6Volume (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough002 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002).flatMap Prod.fst))
      32651735040000000000000 82144137036600 = true := by
  exact packetVolumeTotals_append (A := w150D6Group001) (B := w150D6Group002)
    (unit := 32651735040000000000000) (a := 18541736280800) (b := 63602400755800)
    w150D6Group001_volume w150D6Group002_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough003 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002 ++ w150D6Group003).flatMap Prod.fst))
      32651735040000000000000 134342677166760 = true := by
  exact packetVolumeTotals_append (A := (w150D6Group001 ++ w150D6Group002)) (B := w150D6Group003)
    (unit := 32651735040000000000000) (a := 82144137036600) (b := 52198540130160)
    w150D6VolumeThrough002 w150D6Group003_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough004 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004).flatMap Prod.fst))
      32651735040000000000000 157813557182640 = true := by
  exact packetVolumeTotals_append (A := (w150D6Group001 ++ w150D6Group002 ++ w150D6Group003)) (B := w150D6Group004)
    (unit := 32651735040000000000000) (a := 134342677166760) (b := 23470880015880)
    w150D6VolumeThrough003 w150D6Group004_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough005 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005).flatMap Prod.fst))
      32651735040000000000000 170916128465040 = true := by
  exact packetVolumeTotals_append (A := (w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004)) (B := w150D6Group005)
    (unit := 32651735040000000000000) (a := 157813557182640) (b := 13102571282400)
    w150D6VolumeThrough004 w150D6Group005_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough006 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006).flatMap Prod.fst))
      32651735040000000000000 183605505600960 = true := by
  exact packetVolumeTotals_append (A := (w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005)) (B := w150D6Group006)
    (unit := 32651735040000000000000) (a := 170916128465040) (b := 12689377135920)
    w150D6VolumeThrough005 w150D6Group006_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough007 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007).flatMap Prod.fst))
      32651735040000000000000 278404921462440 = true := by
  exact packetVolumeTotals_append (A := (w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006)) (B := w150D6Group007)
    (unit := 32651735040000000000000) (a := 183605505600960) (b := 94799415861480)
    w150D6VolumeThrough006 w150D6Group007_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough008 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007 ++ w150D6Group008).flatMap Prod.fst))
      32651735040000000000000 290225898455040 = true := by
  exact packetVolumeTotals_append (A := (w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007)) (B := w150D6Group008)
    (unit := 32651735040000000000000) (a := 278404921462440) (b := 11820976992600)
    w150D6VolumeThrough007 w150D6Group008_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem w150D6VolumeThrough009 :
    volumeSumCheck (packetsToGeometry ((w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007 ++ w150D6Group008 ++ w150D6Group009).flatMap Prod.fst))
      32651735040000000000000 300918390128640 = true := by
  exact packetVolumeTotals_append (A := (w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007 ++ w150D6Group008)) (B := w150D6Group009)
    (unit := 32651735040000000000000) (a := 290225898455040) (b := 10692491673600)
    w150D6VolumeThrough008 w150D6Group009_volume

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packets_volume :
    volumeSumCheck (packetsToGeometry w150D6Packets) 32651735040000000000000 300918390128640 = true :=
  w150D6VolumeThrough009

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packets_root : (300918390128640 : ℝ) / 32651735040000000000000 =
    (1 - (6 : ℝ) * (small150.exponent : ℝ))^5 / (Nat.factorial 6 * Nat.factorial 5 : ℕ) := by
  norm_num [small150, Nat.factorial]

end Goldbach.DS7.Finite
