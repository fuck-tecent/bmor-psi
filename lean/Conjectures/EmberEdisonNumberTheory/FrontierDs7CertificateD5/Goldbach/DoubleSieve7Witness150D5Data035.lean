import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data019
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data020

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data035 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0221 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6228, 7992, 8096, 10100, 10784], 12⟩, [⟨![578, 660, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 5, 4, 8], ![0, 7, 5, 8, 9], ![0, 7, 10, 3, 4], ![0, 7, 10, 4, 8], ![0, 11, 7, 2, 5], ![0, 11, 7, 5, 9], ![0, 11, 1, 2, 5]], [
      ⟨⟨![⟨165, 0⟩, ⟨220, 0⟩, ⟨159, 0⟩, ⟨159, 0⟩], ⟨473028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 220⟩, ⟨6, 0⟩, ⟨0, 159⟩], ⟨0, 361488⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨27528, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩], ⟨146928, 0⟩⟩, [3, 4, 7, 9], [5, 6, 8, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨36, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨95856, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨165, 0⟩, ⟨0, 6⟩], ⟨143124, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [5, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨15, by decide⟩],
    14134775043854944198601277641290897644559381181404693055497160099805265920⟩,
  ⟨⟨⟨![4156, 5996, 6076, 8082, 8090], 9⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 1, 2]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨6744, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 15540⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨13512, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 2, 3, 3, 3], [1, 2, 3, 3, 3], [2, 3, 3, 3], [4, 4, 4], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨22, by decide⟩],
    14134775043854944198601277641290897644559381181404674166031246213410455552⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0221_fast : w150D5Packet0221.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0221_checked : w150D5Packet0221.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0221_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0221_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0221) 96745881600000000 6226944 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0222 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7132, 9296, 9440, 11876, 12656], 14⟩, [⟨![582, 660, 672, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 2, 7, 4, 5], ![0, 2, 3, 7, 4], ![0, 2, 3, 8, 7], ![0, 9, 1, 4, 5], ![0, 9, 1, 6, 5], ![0, 9, 7, 4, 5], ![0, 9, 10, 1, 4], ![0, 9, 10, 7, 4], ![0, 9, 10, 11, 7], ![0, 12, 1, 3, 4], ![0, 12, 3, 7, 4], ![0, 12, 3, 8, 7], ![0, 12, 13, 8, 7], ![0, 12, 13, 11, 7], ![0, 12, 10, 1, 4], ![0, 12, 10, 7, 4], ![0, 12, 10, 11, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨9456, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [0, 1, 2, 12], [6, 7, 8, 9, 10, 11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 41676⟩⟩, [0, 1, 2], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [3, 6, 7, 8, 9, 10, 11], [4, 5, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨42132, 0⟩⟩, [3, 4, 5, 13, 14], [6, 7, 8, 9, 10, 11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [3, 4, 5, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [4, 13], [5, 14]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨165, 0⟩, ⟨171, 0⟩], ⟨413916, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 57⟩], ⟨0, 150072⟩⟩, [6, 7, 9, 17], [8, 10, 18]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 116916⟩⟩, [6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 153216⟩⟩, [9, 17], [11, 19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [10, 13, 14, 18], [11, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 54216⟩⟩, [12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨32700, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 5, 5, 5, 5, 5, 5, 5, 5], [10, 12, 5, 5, 5, 5, 5, 5, 5, 5], [13, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 14, 14, 3, 3, 3], [8, 13, 13, 6, 6, 6], [13, 13, 6, 6, 6], [15, 16, 16, 16], [16, 16, 16], [10, 12], [13], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨5, by decide⟩],
    14134775043854944198601277641290549195415654140418106559899149969156734976⟩,
  ⟨⟨⟨![3688, 5300, 5392, 7164, 7256], 8⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨9, by decide⟩],
    14134775043854944198601277641290549195415654150321626874182192168316174336⟩,
  ⟨⟨⟨![3688, 5320, 5400, 7184, 7208], 8⟩, [⟨![456, 672, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 2688⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 660⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨13, by decide⟩],
    14134775043854944198601277641290549195415654140418087670433236082761924608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0222_fast : w150D5Packet0222.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0222_checked : w150D5Packet0222.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0222_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0222_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0222) 96745881600000000 18640896 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0223 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4132, 5968, 6072, 8088, 8140], 9⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4488, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨19, by decide⟩],
    14134775043854944198601277641290549195415654150321607984716278281921363968⟩,
  ⟨⟨⟨![7052, 9352, 9440, 11844, 12712], 14⟩, [⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 2, 5], ![0, 7, 6, 5, 4], ![0, 7, 9, 10, 11], ![0, 7, 8, 11, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 10, 11], ![0, 12, 13, 3, 4], ![0, 12, 13, 11, 4], ![0, 12, 2, 3, 4], ![0, 12, 2, 5, 4], ![0, 12, 8, 2, 5], ![0, 12, 8, 11, 4], ![0, 12, 8, 5, 4], ![0, 12, 8, 10, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 11, 12, 13], [1, 14, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [0, 1, 2, 13, 14], [3, 4, 5, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2], [11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4032⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨51, 0⟩, ⟨68, 0⟩, ⟨17, 0⟩], ⟨103932, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨35388, 0⟩⟩, [3, 4, 5], [11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨2597, 0⟩, ⟨0, 4⟩], ⟨1862580, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨6, 0⟩, ⟨155, 0⟩, ⟨2, 0⟩], ⟨114228, 0⟩⟩, [6], [8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 98⟩, ⟨55, 0⟩], ⟨4716, 0⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨0, 108852⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨143124, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨114, 0⟩, ⟨110, 0⟩, ⟨2907, 0⟩, ⟨0, 0⟩], ⟨2091036, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨32700, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12996, 0⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨15684, 0⟩⟩, [11, 12], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨57, 0⟩, ⟨0, 2⟩], ⟨38076, 0⟩⟩, [13, 14], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 165⟩, ⟨6, 0⟩], ⟨0, 108852⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨165, 0⟩, ⟨0, 6⟩], ⟨143124, 0⟩⟩, [16], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨3135, 0⟩, ⟨0, 114⟩], ⟨2091036, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 11, 11, 11, 11, 11, 11, 11, 11], [15, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11], [16, 17, 17, 18, 0, 0, 0], [17, 17, 18, 0, 0, 0], [0, 2, 19, 19, 19], [2, 19, 19, 19], [20, 20, 20], [21, 22], [23], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨38, by decide⟩],
    14134775043854944198601277641290549195415654140418106855045929248602718208⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0223_fast : w150D5Packet0223.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0223_checked : w150D5Packet0223.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0223_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0223_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0223) 96745881600000000 17719296 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0224 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3668, 5320, 5392, 7144, 7276], 8⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1800, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨42, by decide⟩],
    14134775043854944198601277641290549195415654150321627169328971447762157568⟩,
  ⟨⟨⟨![6848, 9328, 9440, 11510, 13274], 14⟩, [⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 5, 4, 6], ![0, 1, 5, 6, 8], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 7], ![0, 9, 10, 3, 7], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 11, 4, 6], ![0, 9, 1, 7, 6], ![0, 9, 1, 6, 8], ![0, 9, 11, 6, 8], ![0, 9, 11, 12, 8], ![0, 9, 11, 12, 13], ![0, 9, 12, 1, 8], ![0, 9, 10, 7, 6], ![0, 9, 10, 11, 6]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨82152, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨36048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨93576, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨85, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨139680, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨4, 0⟩], ⟨48840, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨26880, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨25308, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38304, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 21480⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨159, 0⟩, ⟨0, 0⟩], ⟨112908, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨48468, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147840, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨2601, 0⟩, ⟨4, 0⟩], ⟨1876476, 0⟩⟩, [12, 13, 18], [14, 15, 16, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨71232, 0⟩⟩, [12, 13], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12996⟩⟩, [12, 13], [18, 19]⟩,
      ⟨⟨![⟨306, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩, ⟨110, 0⟩], ⟨7385784, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨935, 0⟩, ⟨2601, 0⟩, ⟨4, 0⟩], ⟨2436252, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35388⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 55⟩, ⟨0, 153⟩, ⟨0, 6⟩], ⟨0, 147840⟩⟩, [14, 15, 16], [18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨143124, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 935⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 779268⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 14, 14, 14, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 16, 17, 18, 18], [16, 16, 16, 17, 18, 18], [19, 20, 21, 22, 22], [23, 21, 22, 22], [21, 22, 22], [24, 24], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨8, by decide⟩],
    14134775043854944198601277641290374970843790619924813607246924183278452736⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0224_fast : w150D5Packet0224.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0224_checked : w150D5Packet0224.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0224_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0224_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0224) 96745881600000000 143603712 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0225 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5512, 7960, 8088, 10084, 11556], 12⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 9, 4, 5], ![0, 10, 9, 11, 5], ![0, 10, 3, 4, 5], ![0, 10, 3, 5, 6]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨67668, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 39648⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨44412, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨35772, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨24552, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨39648, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 32⟩, ⟨2, 0⟩], ⟨0, 9720⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨888, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨106, 0⟩, ⟨4, 0⟩], ⟨56040, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [4, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨20, by decide⟩],
    14134775043854944198601277641290374970843790629828333921529966382437892096⟩,
  ⟨⟨⟨![3668, 5300, 5392, 6308, 8132], 8⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨558, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 102⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨24, by decide⟩],
    14134775043854944198601277641290287858557858869581687297630463849775759360⟩,
  ⟨⟨⟨![3668, 5300, 5392, 7210, 7230], 8⟩, [⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 3828⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4488⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨28, by decide⟩],
    14134775043854944198601265949277450548192308520842946254452121034461020160⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0225_fast : w150D5Packet0225.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0225_checked : w150D5Packet0225.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0225_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0225_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0225) 96745881600000000 12506112 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0226 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5112, 5328, 5980, 6148, 6232], 8⟩, [⟨![660, 660, 760, 760, 760], 1⟩, ⟨![660, 672, 756, 756, 756], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 747, 747, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 25620⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 24300⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 24300⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨32, by decide⟩],
    14134775043854942629325867178647600878346170715466749766627391124208091136⟩,
  ⟨⟨⟨![5112, 5328, 5868, 6036, 6456], 8⟩, [⟨![660, 660, 747, 747, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 16848⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 16848⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 15528⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨36, by decide⟩],
    14134775043854942629325867178646903980058716633493576775431370862911029248⟩,
  ⟨⟨⟨![7584, 7992, 8436, 9096, 10092], 12⟩, [⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 3], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 3], ![0, 10, 11, 2, 3], ![0, 10, 11, 9, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 708⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 16⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 14916⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 13344⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 65⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨19764, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨32244, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 2, 2, 8, 8], [2, 2, 8, 8], [6, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨2, by decide⟩],
    14134775043854942629325867178646903980058716638445336932572891962440417280⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0226_fast : w150D5Packet0226.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0226_checked : w150D5Packet0226.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0226_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0226_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0226) 96745881600000000 1771932672 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0227 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9652, 10656, 11330, 11866, 14096], 16⟩, [⟨![456, 672, 786, 786, 900], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![660, 660, 676, 704, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 5, 7], ![0, 1, 2, 8, 7], ![0, 1, 2, 5, 7], ![0, 9, 10, 1, 3], ![0, 9, 10, 11, 3], ![0, 9, 1, 2, 8], ![0, 9, 1, 2, 3], ![0, 9, 12, 10, 1], ![0, 9, 12, 1, 8], ![0, 9, 11, 3, 4], ![0, 9, 11, 13, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 14, 13, 4], ![0, 9, 14, 5, 4], ![0, 9, 2, 8, 7], ![0, 9, 2, 5, 7], ![0, 9, 14, 5, 7], ![0, 9, 14, 15, 7], ![0, 9, 12, 8, 7], ![0, 9, 12, 15, 7]], [
      ⟨⟨![⟨1430, 0⟩, ⟨15015, 0⟩, ⟨1482, 0⟩, ⟨0, 660⟩], ⟨11388252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨1155, 0⟩, ⟨114, 0⟩, ⟨110, 0⟩], ⟨1002384, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 1155⟩, ⟨741, 0⟩, ⟨0, 1155⟩], ⟨0, 1151724⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 16596⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 57⟩, ⟨0, 55⟩], ⟨0, 150072⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 56412⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 11⟩], ⟨0, 1572⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 315⟩, ⟨0, 0⟩, ⟨0, 68⟩], ⟨0, 278808⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨240, 0⟩, ⟨2520, 0⟩, ⟨0, 741⟩, ⟨1285, 0⟩], ⟨2230464, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2255⟩, ⟨0, 2255⟩, ⟨0, 2337⟩, ⟨0, 2145⟩], ⟨0, 6066492⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨82, 0⟩, ⟨861, 0⟩, ⟨0, 0⟩, ⟨78, 0⟩], ⟨677292, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 55⟩], ⟨0, 11004⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨32244, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨11880, 0⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 1155⟩, ⟨0, 78⟩, ⟨0, 0⟩], ⟨0, 887628⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 147⟩, ⟨2, 0⟩, ⟨0, 16⟩], ⟨0, 116172⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨336, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨260820, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 110⟩, ⟨0, 171⟩, ⟨0, 165⟩], ⟨0, 413256⟩⟩, [12, 14, 15], [13, 16, 17]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2255, 0⟩, ⟨2337, 0⟩, ⟨2145, 0⟩], ⟨6066492, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨22836, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨825, 0⟩, ⟨114, 0⟩, ⟨0, 0⟩], ⟨694164, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨2585, 0⟩, ⟨2475, 0⟩, ⟨2679, 0⟩, ⟨2475, 0⟩], ⟨6893004, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨170, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨13548, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 68⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 146388⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 238⟩, ⟨34, 0⟩, ⟨0, 272⟩], ⟨0, 394884⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 85⟩, ⟨17, 0⟩, ⟨0, 85⟩], ⟨0, 124248⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨0, 4704⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 22140⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [16, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [17, 18, 18, 19, 19, 20, 20, 20, 20, 20, 20], [18, 18, 19, 19, 20, 20, 20, 20, 20, 20], [21, 17, 17, 20, 20, 20, 20, 20, 20], [17, 17, 20, 20, 20, 20, 20, 20], [22, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20], [23, 24, 24, 25, 25], [24, 24, 25, 25], [26, 27, 27], [27, 27], [28], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨11, by decide⟩],
    14134775043854942629325867178646903980058716638445412490436613478717325312⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0227_fast : w150D5Packet0227.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0227_checked : w150D5Packet0227.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0227_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0227_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0227) 96745881600000000 1685846016 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0228 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7050, 7968, 8472, 8862, 10848], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 6, 3, 5], ![0, 1, 6, 8, 5], ![0, 9, 1, 2, 4], ![0, 9, 1, 7, 4], ![0, 9, 10, 1, 2], ![0, 10, 11, 8, 5], ![0, 10, 1, 2, 5], ![0, 10, 1, 8, 5]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨11880, 0⟩⟩, [0, 1, 6], [2, 3, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨32244, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩, ⟨4, 0⟩], ⟨14196, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨87864, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨123, 0⟩, ⟨68, 0⟩, ⟨170, 0⟩, ⟨68, 0⟩], ⟨288852, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2585, 0⟩, ⟨1973, 0⟩, ⟨2585, 0⟩], ⟨6347988, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34020, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨55, 0⟩], ⟨11004, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2255⟩, ⟨0, 0⟩, ⟨0, 2009⟩, ⟨0, 2585⟩], ⟨0, 4666224⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2255, 0⟩, ⟨2009, 0⟩, ⟨2585, 0⟩], ⟨6154524, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 0, 0, 3, 3, 3, 4, 4, 4], [0, 0, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [1, 7, 8, 8, 8], [7, 8, 8, 8], [8, 8, 8], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0160 w150MassD5Chunk0160_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨9, by decide⟩],
    14134775043854942629325867178646555530914989597458825994838603348068794368⟩,
  ⟨⟨⟨![7470, 8688, 9228, 9606, 11808], 13⟩, [⟨![456, 672, 780, 780, 912], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 6, 3, 5], ![0, 1, 6, 7, 5], ![0, 1, 6, 3, 4], ![0, 1, 6, 8, 4], ![0, 9, 6, 3, 4], ![0, 9, 6, 8, 4], ![0, 9, 10, 8, 4], ![0, 9, 6, 3, 5], ![0, 9, 6, 7, 5], ![0, 9, 11, 7, 5], ![0, 12, 1, 2, 5], ![0, 12, 1, 7, 5], ![0, 12, 11, 7, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 1824⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨55, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨38328, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨11880, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 33816⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 29⟩, ⟨0, 26⟩], ⟨0, 54756⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨2585, 0⟩, ⟨0, 306⟩, ⟨306, 0⟩], ⟨1726176, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨1824, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨68, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨47520, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨74484, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 34⟩], ⟨0, 16908⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 51636⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨26064, 0⟩⟩, [6, 7, 8], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨611, 0⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨255684, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 689⟩, ⟨0, 0⟩, ⟨0, 764⟩, ⟨0, 611⟩], ⟨0, 1386684⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨42900, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨39696, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 108144⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5], [9, 10, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12], [11, 11, 11, 12, 12, 12], [13, 14, 15, 15, 15], [14, 15, 15, 15], [15, 15, 15], [16, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0161 w150MassD5Chunk0161_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨10, by decide⟩],
    14134775043854942629325867178646555530914989597458826289985382627514777600⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0228_fast : w150D5Packet0228.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0228_checked : w150D5Packet0228.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0228_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0228_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0228) 96745881600000000 495756288 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0229 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10560, 13328, 13972, 14782, 19358], 20⟩, [⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![456, 672, 729, 729, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 672, 780, 780, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 7, 8], ![0, 1, 9, 4, 5], ![0, 1, 9, 10, 5], ![0, 1, 9, 3, 4], ![0, 1, 9, 8, 3], ![0, 1, 9, 6, 8], ![0, 11, 2, 3, 4], ![0, 11, 2, 4, 5], ![0, 11, 12, 2, 5], ![0, 11, 12, 13, 5], ![0, 11, 14, 4, 5], ![0, 11, 14, 13, 5], ![0, 15, 1, 2, 5], ![0, 15, 1, 10, 5], ![0, 15, 12, 2, 5], ![0, 15, 12, 13, 5], ![0, 15, 16, 10, 5], ![0, 15, 16, 13, 5], ![0, 15, 1, 2, 3], ![0, 15, 1, 8, 3], ![0, 15, 1, 7, 8], ![0, 15, 11, 2, 3], ![0, 15, 11, 12, 2], ![0, 15, 17, 8, 3], ![0, 15, 17, 11, 3], ![0, 15, 11, 12, 13], ![0, 15, 11, 14, 13], ![0, 15, 17, 11, 14], ![0, 15, 17, 18, 14], ![0, 15, 16, 14, 13], ![0, 15, 16, 18, 14], ![0, 15, 16, 19, 18]], [
      ⟨⟨![⟨159, 0⟩, ⟨161, 0⟩, ⟨165, 0⟩, ⟨153, 0⟩], ⟨412494, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 47⟩], ⟨0, 129858⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 34⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 121578⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 3127⟩, ⟨0, 3009⟩, ⟨0, 3213⟩, ⟨0, 3009⟩], ⟨0, 7985022⟩⟩, [0, 1], [5, 6, 7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨133002, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩], ⟨142230, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7098, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2590, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨8280, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 59⟩], ⟨0, 80850⟩⟩, [2], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨1003, 0⟩, ⟨204, 0⟩, ⟨0, 0⟩], ⟨810096, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 59⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 47760⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 118⟩, ⟨0, 1003⟩, ⟨0, 204⟩, ⟨0, 0⟩], ⟨0, 865728⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 3127⟩, ⟨0, 3009⟩, ⟨0, 612⟩, ⟨0, 0⟩], ⟨0, 3861672⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨0, 177⟩, ⟨0, 118⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 176232⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨212, 0⟩, ⟨2006, 0⟩, ⟨2907, 0⟩, ⟨204, 0⟩], ⟨3570180, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨424, 0⟩, ⟨3213, 0⟩, ⟨5916, 0⟩, ⟨510, 0⟩], ⟨6752556, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨1003, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨871476, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨108, 0⟩, ⟨2, 0⟩], ⟨111540, 0⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 22812⟩⟩, [8, 9, 10, 11, 12, 13], [20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨241836, 0⟩⟩, [8, 9, 10, 11, 12, 13], [27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 324⟩, ⟨0, 6⟩], ⟨0, 192156⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨102, 0⟩, ⟨2805, 0⟩, ⟨102, 0⟩], ⟨2069064, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨935, 0⟩, ⟨102, 0⟩, ⟨0, 102⟩], ⟨566940, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨104, 0⟩], ⟨172920, 0⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨1045, 0⟩, ⟨114, 0⟩, ⟨106, 0⟩], ⟨912780, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨0, 36300⟩⟩, [14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨104, 0⟩], ⟨147840, 0⟩⟩, [14, 15, 16, 17, 18, 19], [27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨495, 0⟩, ⟨54, 0⟩, ⟨1, 0⟩], ⟨369930, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 935⟩, ⟨0, 102⟩, ⟨102, 0⟩], ⟨0, 624396⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨0, 41772⟩⟩, [20], [22]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨51204, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩, ⟨165, 0⟩], ⟨286962, 0⟩⟩, [20, 21, 22], [25, 26]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨48468, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26], [27, 28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 110⟩, ⟨0, 12⟩, ⟨12, 0⟩], ⟨0, 147840⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨3025, 0⟩, ⟨330, 0⟩, ⟨0, 282⟩], ⟨2056116, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2585⟩, ⟨0, 282⟩, ⟨330, 0⟩], ⟨0, 1668372⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨282, 0⟩, ⟨2585, 0⟩, ⟨282, 0⟩, ⟨0, 24⟩], ⟨2037480, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨431, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩, ⟨816, 0⟩], ⟨1535184, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨2915, 0⟩, ⟨5610, 0⟩, ⟨612, 0⟩, ⟨5610, 0⟩], ⟨9922332, 0⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨801612, 0⟩⟩, [27, 28], [31, 32, 33]⟩,
      ⟨⟨![⟨318, 0⟩, ⟨2915, 0⟩, ⟨318, 0⟩, ⟨612, 0⟩], ⟨2799888, 0⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨41016, 0⟩⟩, [29, 30], [31, 32, 33]⟩,
      ⟨⟨![⟨2756, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩, ⟨5304, 0⟩], ⟨7517496, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩, ⟨1768, 0⟩], ⟨2111088, 0⟩⟩, [31], [33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨104, 0⟩], ⟨122760, 0⟩⟩, [32], [33]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [10, 11, 11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [11, 11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [12, 13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [14, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [15, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20], [16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20], [17, 21, 21, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20], [21, 21, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20], [22, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20], [18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20], [23, 24, 24, 25, 25, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27], [24, 24, 25, 25, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27], [25, 28, 28, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27], [28, 28, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27], [24, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27], [26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27], [29, 30, 31, 31, 32, 32, 33, 33, 33, 33, 33, 33, 33], [34, 31, 31, 32, 32, 33, 33, 33, 33, 33, 33, 33], [31, 31, 32, 32, 33, 33, 33, 33, 33, 33, 33], [35, 36, 36, 33, 33, 33, 33, 33, 33, 33], [36, 36, 33, 33, 33, 33, 33, 33, 33], [37, 33, 33, 33, 33, 33, 33, 33], [33, 33, 33, 33, 33, 33, 33], [38, 39, 39, 40, 40, 40], [39, 39, 40, 40, 40], [41, 42, 42, 42], [42, 42, 42], [43, 44], [45], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0162 w150MassD5Chunk0162_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0163 w150MassD5Chunk0163_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨6, by decide⟩],
    14134775043854942629325867178646381306343126076965533042186377562190512128⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0229_fast : w150D5Packet0229.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0229_checked : w150D5Packet0229.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0229_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0229_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0229) 96745881600000000 3518075904 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0230 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7328, 7992, 8132, 8172, 11576], 12⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 3], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 3], ![0, 10, 11, 6, 4], ![0, 10, 11, 8, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨70272, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 44412⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨3396, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35136, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨107892, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 660⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨3396, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 34⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 59556⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨107892, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨18, by decide⟩],
    14134775043854942629325867178646381306343126076965533060615107237390581760⟩,
  ⟨⟨⟨![7264, 9988, 10280, 10756, 15712], 15⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![456, 672, 729, 729, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 3, 6, 4], ![0, 7, 10, 8, 3], ![0, 7, 10, 8, 11], ![0, 7, 8, 9, 12], ![0, 7, 8, 12, 11], ![0, 13, 9, 5, 4], ![0, 13, 1, 5, 4], ![0, 13, 1, 6, 4], ![0, 13, 7, 9, 4], ![0, 13, 7, 6, 4], ![0, 13, 7, 9, 12], ![0, 13, 7, 12, 11], ![0, 13, 7, 10, 11], ![0, 13, 14, 10, 11]], [
      ⟨⟨![⟨51, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨31776, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨39948, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨71724, 0⟩⟩, [0, 1, 2], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨18624, 0⟩⟩, [0, 1, 2], [16, 17, 18]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨0, 117⟩, ⟨165, 0⟩], ⟨165684, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 3396⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨660, 0⟩⟩, [3, 4, 8], [6, 7, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [3, 4, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨59, 0⟩, ⟨0, 43⟩, ⟨59, 0⟩], ⟨50700, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨15480, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [16, 17, 18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨1572, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨90516, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 177⟩, ⟨0, 118⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 176232⟩⟩, [10, 13], [11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨885, 0⟩, ⟨86, 0⟩, ⟨0, 118⟩], ⟨560580, 0⟩⟩, [10], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨59, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 31776⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨3009, 0⟩, ⟨2891, 0⟩, ⟨494, 0⟩, ⟨0, 118⟩], ⟨3556524, 0⟩⟩, [11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨118, 0⟩, ⟨1003, 0⟩, ⟨204, 0⟩, ⟨0, 0⟩], ⟨865728, 0⟩⟩, [13], [15]⟩,
      ⟨⟨![⟨3127, 0⟩, ⟨3009, 0⟩, ⟨612, 0⟩, ⟨0, 0⟩], ⟨3861672, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨1003, 0⟩, ⟨204, 0⟩, ⟨0, 0⟩], ⟨810096, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1007, 0⟩, ⟨208, 0⟩, ⟨4, 0⟩], ⟨820440, 0⟩⟩, [16, 17], [18]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [5, 6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10], [11, 11, 12, 12, 9, 9, 9, 9, 9, 9, 10, 10, 10], [8, 13, 13, 9, 9, 9, 9, 9, 9, 10, 10, 10], [13, 13, 9, 9, 9, 9, 9, 9, 10, 10, 10], [7, 9, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 9, 10, 10, 10], [14, 14, 15, 15, 15, 16, 16, 16], [17, 18, 18, 18, 16, 16, 16], [18, 18, 18, 16, 16, 16], [14, 19, 16, 16, 16], [20, 16, 16, 16], [16, 16, 16], [21, 22], [22], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0164 w150MassD5Chunk0164_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨5, by decide⟩],
    14134775043854942629325867178646294194057194316718886418286875029528379392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0230_fast : w150D5Packet0230.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0230_checked : w150D5Packet0230.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0230_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0230_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0230) 96745881600000000 805079040 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0231 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3664, 5296, 5424, 5896, 8520], 8⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨92712, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨59052, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨24576, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨9, by decide⟩],
    14134775043854942629325867178646294194057194326622406732569917228687818752⟩,
  ⟨⟨⟨![7052, 9320, 9484, 9540, 15004], 14⟩, [⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 6, 7, 1], ![0, 5, 7, 1, 4], ![0, 5, 7, 9, 4], ![0, 5, 7, 10, 8], ![0, 5, 7, 9, 10], ![0, 11, 5, 10, 8], ![0, 11, 5, 6, 8], ![0, 11, 12, 5, 6], ![0, 13, 1, 2, 3], ![0, 13, 5, 1, 3], ![0, 13, 5, 6, 1], ![0, 13, 12, 5, 6]], [
      ⟨⟨![⟨8, 0⟩, ⟨63, 0⟩, ⟨63, 0⟩, ⟨55, 0⟩], ⟨125940, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨61, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [0], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [0], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨63, 0⟩, ⟨71, 0⟩, ⟨47, 0⟩], ⟨125940, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨189, 0⟩, ⟨165, 0⟩], ⟨372540, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨424, 0⟩, ⟨3229, 0⟩, ⟨3229, 0⟩, ⟨2821, 0⟩], ⟨6464316, 0⟩⟩, [1], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3396⟩⟩, [1, 2, 3, 4, 5, 6, 7, 12, 13], [8, 9, 10, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 123300⟩⟩, [1, 2, 3, 4, 5, 6, 7], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [2, 8, 9, 10], [3, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 660⟩⟩, [2, 3, 6], [4, 5, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨0, 117⟩, ⟨165, 0⟩], ⟨165684, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 53⟩], ⟨0, 5172⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 74124⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨660, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [11], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨660, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 7], [8, 9, 9, 10, 10, 6, 6, 6, 7, 7, 7, 7], [9, 9, 10, 10, 6, 6, 6, 7, 7, 7, 7], [11, 12, 12, 6, 6, 6, 7, 7, 7, 7], [12, 12, 6, 6, 6, 7, 7, 7, 7], [9, 6, 6, 6, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7], [13, 14, 8, 8, 8, 8], [14, 8, 8, 8, 8], [8, 8, 8, 8], [15, 15, 16], [17, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨24, by decide⟩],
    14134775043854942629325867178646294194057194316718886436715604704728449024⟩,
  ⟨⟨⟨![2296, 3308, 3388, 3436, 5572], 5⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨25, by decide⟩],
    14134775043854942629325867178646294194057194326622406750998646903887888384⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0231_fast : w150D5Packet0231.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0231_checked : w150D5Packet0231.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0231_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0231_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0231) 96745881600000000 24557568 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0232 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4596, 6664, 6770, 6790, 11180], 10⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 6, 1, 3, 4], ![0, 6, 1, 4, 5], ![0, 6, 7, 1, 5], ![0, 6, 7, 8, 1], ![0, 6, 9, 7, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4284, 0⟩⟩, [0, 1], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨14196, 0⟩⟩, [3], [6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨8112, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨4056, 0⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [3, 3, 3, 3], [4, 4, 5], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨32, by decide⟩],
    14134775043854942629325867178646250637914228436595563124189392686093959168⟩,
  ⟨⟨⟨![3208, 4636, 4740, 4780, 7836], 7⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 2, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨35, by decide⟩],
    14134775043854942629325867178646250637914228446499083438472434885253398528⟩,
  ⟨⟨⟨![3660, 5292, 5418, 5430, 9000], 8⟩, [⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4], ![0, 5, 6, 7, 1]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨39, by decide⟩],
    14134775043854942629325867178646250637914228446499234554199884514876981248⟩,
  ⟨⟨⟨![2284, 3304, 3382, 3386, 5644], 5⟩, [⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨40, by decide⟩],
    14134775043854942629325867178646228859842745506437572898225008881711448064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0232_fast : w150D5Packet0232.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0232_checked : w150D5Packet0232.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0232_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0232_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0232) 96745881600000000 783360 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0233 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7196, 7992, 8384, 9678, 9950], 12⟩, [⟨![660, 660, 676, 802, 802], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 2, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 5, 2, 4], ![0, 7, 5, 6, 4], ![0, 8, 3, 11, 9], ![0, 8, 3, 9, 4], ![0, 8, 2, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 19056⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5046⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 43752⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨61, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩], ⟨57900, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 67800⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨20718, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨12120, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨2633, 0⟩, ⟨0, 0⟩, ⟨0, 234⟩], ⟨1581792, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨330, 0⟩, ⟨2915, 0⟩, ⟨282, 0⟩, ⟨330, 0⟩], ⟨2596992, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [3, 7, 7, 7], [7, 7, 7], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨5, by decide⟩],
    14134775043854942629325843794620706685612025379488013472044577467519729664⟩,
  ⟨⟨⟨![6228, 7992, 8552, 9872, 10556], 12⟩, [⟨![578, 660, 676, 786, 900], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 6, 2, 5], ![0, 7, 8, 6, 2], ![0, 7, 8, 9, 2], ![0, 8, 1, 2, 3], ![0, 8, 1, 6, 2], ![0, 8, 9, 2, 3], ![0, 8, 9, 10, 3], ![0, 8, 11, 1, 3], ![0, 8, 11, 10, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨31584, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 110⟩, ⟨6, 0⟩, ⟨0, 165⟩], ⟨0, 293604⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 27528⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 146928⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨1155, 0⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨816888, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 1155⟩, ⟨4, 0⟩, ⟨0, 106⟩], ⟨0, 906492⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 220⟩, ⟨0, 159⟩, ⟨0, 159⟩], ⟨0, 473028⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨0, 32244⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨17, by decide⟩],
    14134775043854942629325843794620706685612025379488089029908298983796637696⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0233_fast : w150D5Packet0233.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0233_checked : w150D5Packet0233.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0233_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0233_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0233) 96745881600000000 3223231488 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0234 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7132, 9980, 10918, 12816, 13154], 15⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 7], ![0, 1, 4, 8, 7], ![0, 1, 4, 5, 8], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 6], ![0, 9, 10, 3, 6], ![0, 9, 11, 2, 3], ![0, 9, 1, 6, 7], ![0, 9, 1, 8, 7], ![0, 9, 12, 8, 7], ![0, 9, 12, 6, 7], ![0, 9, 12, 10, 6], ![0, 9, 12, 13, 10], ![0, 12, 3, 6, 7], ![0, 12, 3, 4, 7], ![0, 12, 10, 3, 6], ![0, 12, 14, 3, 4], ![0, 12, 14, 10, 3], ![0, 12, 14, 13, 10]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 57⟩, ⟨0, 0⟩], ⟨23508, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15024⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 41016⟩⟩, [0, 1, 6, 7, 8, 9], [4, 5, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨87246, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨1155, 0⟩, ⟨0, 6384⟩, ⟨0, 6270⟩], ⟨0, 9119724⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 1155⟩, ⟨0, 224⟩, ⟨0, 220⟩], ⟨0, 1175304⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1155⟩, ⟨0, 1155⟩, ⟨0, 224⟩, ⟨0, 220⟩], ⟨0, 1651824⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1155, 0⟩, ⟨224, 0⟩, ⟨220, 0⟩], ⟨1125144, 0⟩⟩, [6, 7], [9]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 56⟩, ⟨0, 55⟩], ⟨0, 149286⟩⟩, [6, 7, 8, 9], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨1155, 0⟩, ⟨224, 0⟩, ⟨220, 0⟩], ⟨1225464, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨159, 0⟩, ⟨330, 0⟩], ⟨552984, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨141, 0⟩, ⟨330, 0⟩], ⟨354696, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 61⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 88608⟩⟩, [10, 11], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 15540⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 330⟩, ⟨0, 275⟩, ⟨0, 177⟩, ⟨0, 330⟩], ⟨0, 751272⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3465⟩, ⟨0, 2420⟩, ⟨0, 558⟩, ⟨0, 660⟩], ⟨0, 4176168⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 177⟩, ⟨0, 122⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 200472⟩⟩, [13], [15]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 110⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 157272⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 330⟩, ⟨0, 275⟩, ⟨0, 336⟩, ⟨0, 330⟩], ⟨0, 858756⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨110, 0⟩], ⟨236532, 0⟩⟩, [16, 17, 19], [18, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [16, 17], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨0, 220⟩, ⟨0, 224⟩, ⟨0, 220⟩], ⟨0, 622224⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4276, 0⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩, ⟨110, 0⟩], ⟨232476, 0⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 10, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [9, 10, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [12, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [13, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 17, 17, 16, 16, 16, 16, 16, 16], [18, 19, 16, 16, 16, 16, 16, 16], [20, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [21, 22, 23, 23, 23], [22, 23, 23, 23], [24, 24, 24], [22, 25], [26], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨12, by decide⟩],
    14134775043854942629325843794620706685612025379488070140442385097401827328⟩,
  ⟨⟨⟨![5854, 7964, 8450, 10076, 10856], 12⟩, [⟨![578, 660, 676, 786, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 3], ![0, 5, 6, 1, 3], ![0, 5, 6, 7, 3], ![0, 5, 8, 2, 3], ![0, 5, 8, 9, 2], ![0, 5, 8, 7, 3], ![0, 10, 2, 3, 4], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 2], ![0, 10, 8, 7, 3], ![0, 10, 9, 2, 4], ![0, 10, 9, 11, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [0, 7], [1, 2, 3, 4, 5, 6, 8, 9, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨57, 0⟩], ⟨188604, 0⟩⟩, [0, 1], [4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [1, 4, 8], [2, 3, 6, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨61, 0⟩, ⟨61, 0⟩], ⟨120972, 0⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨31332, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩, ⟨61, 0⟩], ⟨157272, 0⟩⟩, [2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩], ⟨150072, 0⟩⟩, [4, 7, 8], [5, 9, 11, 12]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 153216⟩⟩, [5, 9], [6, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨116916, 0⟩⟩, [8, 9, 10], [11, 12]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨165, 0⟩, ⟨171, 0⟩], ⟨413916, 0⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 3, 3, 3, 3, 3, 3], [4, 5, 5, 5, 3, 3, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3, 3, 3], [7, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 0, 0, 6, 6], [6, 2, 8, 8], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨25, by decide⟩],
    14134775043854942629325843794620358236468298338501502534310288853148106752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0234_fast : w150D5Packet0234.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0234_checked : w150D5Packet0234.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0234_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0234_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0234) 96745881600000000 1229641728 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0235 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2296, 3308, 3388, 4464, 4544], 5⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨26, by decide⟩],
    14134775043854942629325843794620358236468298348405022848593331052307546112⟩,
  ⟨⟨⟨![5512, 7960, 8568, 10328, 10832], 12⟩, [⟨![456, 660, 786, 798, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 7, 1, 2, 5], ![0, 7, 1, 5, 6], ![0, 7, 8, 1, 6], ![0, 9, 5, 4, 6], ![0, 9, 7, 5, 6], ![0, 9, 7, 8, 6], ![0, 9, 10, 5, 4], ![0, 9, 10, 7, 5], ![0, 9, 10, 11, 4]], [
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 27276⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨4, 0⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 38496⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨64524, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 23124⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 110⟩], ⟨0, 139728⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨157272, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 82404⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨55, 0⟩], ⟨146928, 0⟩⟩, [6, 9], [7, 8, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 31788⟩⟩, [6], [9, 10, 11]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨159, 0⟩, ⟨165, 0⟩], ⟨404484, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 107484⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 44328⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 143784⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8], [9, 10, 10, 10], [10, 10, 10], [7, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨38, by decide⟩],
    14134775043854942629325843794620358236468298338501483644844374966753296384⟩,
  ⟨⟨⟨![3664, 5296, 5424, 7176, 7240], 8⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4944, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4488, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨42, by decide⟩],
    14134775043854942629325843794620358236468298348405003959127417165912735744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0235_fast : w150D5Packet0235.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0235_checked : w150D5Packet0235.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0235_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0235_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0235) 96745881600000000 18247680 = true := by decide +kernel

end Goldbach.DS7.Finite
