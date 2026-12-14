import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data011
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD5.Goldbach.DoubleSieve7Witness150D5Data012

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data024 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0035 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6568, 6884, 7102, 8088, 14558], 12⟩, [⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨1716, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨0, 10⟩], ⟨3432, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 23⟩], ⟨0, 17796⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 19⟩], ⟨0, 12768⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 11400⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨12996, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 1, 1], [8, 8, 1, 1], [1, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨17, by decide⟩],
    14134775254479536951368324269226004639672741805527807971514450375652409344⟩,
  ⟨⟨⟨![6444, 6988, 7028, 8088, 14652], 12⟩, [⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 2⟩, ⟨0, 25⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 25⟩], ⟨0, 18024⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5748⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨5, 0⟩], ⟨0, 1716⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨12, 0⟩], ⟨0, 2088⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 23⟩, ⟨3, 0⟩, ⟨0, 18⟩], ⟨0, 32400⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨29, by decide⟩],
    14134775254479536951368324269226004639672741805527808561809697784404639744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0035_fast : w150D5Packet0035.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0035_checked : w150D5Packet0035.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0035_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0035_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0035) 96745881600000000 22872576 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0036 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4464, 4484, 4504, 5392, 9956], 8⟩, [⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨33, by decide⟩],
    14134775254479536951368324269226004639672741805527808598694178732569001984⟩,
  ⟨⟨⟨![6812, 7212, 8012, 9440, 18924], 14⟩, [⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![524, 524, 524, 676, 1352], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![1574, 1574, 1574, 2028, 4050], 3⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨0, 34⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 51⟩], ⟨0, 87924⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨53652, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 51⟩], ⟨0, 87924⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨100, 0⟩, ⟨103, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨229500, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9700⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨114750, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26826, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨24, 0⟩], ⟨14550, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 1, 1], [8, 8, 1, 1], [1, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨45, by decide⟩],
    14134775254479536951368324269225999195157477993971762538464637794419474432⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0036_fast : w150D5Packet0036.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0036_checked : w150D5Packet0036.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0036_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0036_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0036) 96745881600000000 30823424 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0037 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6772, 7166, 7954, 9440, 19068], 14⟩, [⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![456, 456, 644, 676, 1368], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![524, 524, 524, 676, 1352], 1⟩, ⟨![456, 550, 550, 676, 1368], 1⟩, ⟨![1556, 1556, 1556, 2028, 4104], 3⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 6, 4], ![0, 11, 8, 9, 4], ![0, 11, 8, 3, 4], ![0, 11, 2, 3, 4]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 108360⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 456⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36120⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10968, 0⟩⟩, [3, 9], [4, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨456, 0⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨25152, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [4, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨9, by decide⟩],
    14134775254479536951368324269225999195157478013778803167030722192788684800⟩,
  ⟨⟨⟨![5488, 6104, 7304, 8088, 16216], 12⟩, [⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![456, 559, 559, 676, 1350], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 10, 8, 3], ![0, 7, 10, 5, 3], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨102, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨229500, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨183900, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4260⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 99⟩], ⟨0, 62460⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 51⟩], ⟨0, 87924⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨51, 0⟩], ⟨72420, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨39060, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨84660, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨240, 0⟩⟩, [5, 6, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨50, 0⟩], ⟨72660, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨21, by decide⟩],
    14134775254479536951368324269225999195157477360146462424349937046067871744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0037_fast : w150D5Packet0037.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0037_checked : w150D5Packet0037.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0037_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0037_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0037) 96745881600000000 106304512 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0038 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3660, 3668, 5272, 5392, 10808], 8⟩, [⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6492⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 1992⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 1992⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨25, by decide⟩],
    14134775254479536951368324269225999195157467218941660598514725072442228736⟩,
  ⟨⟨⟨![4812, 5002, 5382, 6744, 14060], 10⟩, [⟨![456, 456, 456, 672, 1560], 1⟩, ⟨![456, 456, 456, 676, 1556], 1⟩, ⟨![456, 456, 644, 676, 1368], 1⟩, ⟨![456, 550, 550, 676, 1368], 1⟩, ⟨![1556, 1556, 1556, 2028, 4104], 3⟩, ⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 47⟩], ⟨0, 30216⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 30216⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 30216⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨0, by decide⟩],
    14134775254479536951368324269225996472898542646271095460033862738642993152⟩,
  ⟨⟨⟨![3179, 3245, 3278, 3864, 4434], 5⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![638, 638, 638, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨1, by decide⟩],
    14134775254479536951368277501174296060031071889651755912793142283122769920⟩,
  ⟨⟨⟨![5016, 5160, 5232, 6144, 7248], 8⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![634, 634, 634, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![638, 638, 638, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩], ⟨31140, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨5, by decide⟩],
    14134775254479536951368277501173947610887344848665169417195132152474238976⟩,
  ⟨⟨⟨![3118, 3196, 3235, 3852, 4599], 5⟩, [⟨![634, 634, 634, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨6, by decide⟩],
    14134775254479536951368277501173773386315481328171876169396127087149973504⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0038_fast : w150D5Packet0038.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0038_checked : w150D5Packet0038.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0038_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0038_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0038) 96745881600000000 661130336 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0039 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3066, 3144, 3261, 3852, 4677], 5⟩, [⟨![582, 582, 660, 786, 990], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨7, by decide⟩],
    14134775254479536951368277501173773386315481328171951727259848603426881536⟩,
  ⟨⟨⟨![4599, 5046, 5202, 6132, 7821], 8⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 60840⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩], ⟨0, 47478⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 9⟩, ⟨0, 13⟩], ⟨0, 33618⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨11, by decide⟩],
    14134775254479536951368277501173773386315481328171952022406627882872864768⟩,
  ⟨⟨⟨![8492, 8751, 9032, 10188, 13937], 14⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![621, 621, 621, 786, 951], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![1910, 1910, 1910, 2028, 3042], 3⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 9, 6, 5, 4], ![0, 9, 7, 5, 4], ![0, 9, 7, 8, 4], ![0, 9, 10, 6, 4], ![0, 9, 10, 8, 4], ![0, 9, 10, 11, 8]], [
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨13860, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩], ⟨0, 98964⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨0, 33⟩, ⟨0, 78⟩], ⟨0, 147108⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 18⟩], ⟨0, 33948⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨63, 0⟩], ⟨42588, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨67, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [6], [9, 10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨22, 0⟩, ⟨0, 18⟩], ⟨0, 12168⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 39⟩], ⟨0, 26364⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 67⟩, ⟨67, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨0, 9⟩], ⟨0, 6084⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [0, 4, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7], [8, 9, 9, 9], [9, 9, 9], [10, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨23, by decide⟩],
    14134775254479536951368277501173773386315481328171952040835357558072934400⟩,
  ⟨⟨⟨![2319, 3144, 3222, 3852, 5463], 5⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨24, by decide⟩],
    14134775254479536951368277501173686274032155867462894952439644771160424448⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0039_fast : w150D5Packet0039.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0039_checked : w150D5Packet0039.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0039_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0039_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0039) 96745881600000000 4103000000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0040 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2397, 3066, 3144, 3852, 5541], 5⟩, [⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨25, by decide⟩],
    14134775254479536951368277501173686274032155867462894970868374446360494080⟩,
  ⟨⟨⟨![2397, 3105, 3261, 3852, 5385], 5⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨26, by decide⟩],
    14134775254479536951368277501173686274032145726258093126604432797534781440⟩,
  ⟨⟨⟨![4668, 5220, 5745, 6918, 9849], 9⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 6, 2, 3, 4], ![0, 6, 5, 2, 4], ![0, 6, 7, 5, 2], ![0, 6, 7, 8, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 29292⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 42⟩, ⟨0, 34⟩], ⟨0, 54444⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 49164⟩⟩, [2], [4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 34⟩], ⟨0, 32004⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5280⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0025 w150MassD5Chunk0025_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨2, by decide⟩],
    14134775254479536951368277501173686274032145726258093145033162472734851072⟩,
  ⟨⟨⟨![2634, 3183, 3261, 3774, 5148], 5⟩, [⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨3, by decide⟩],
    14134775254479536951368277501173686274029549567925305398507125350210732032⟩,
  ⟨⟨⟨![4017, 5046, 5202, 6132, 8403], 8⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 31512⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28368⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 28368⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨7, by decide⟩],
    14134775254479536951368277501173686274029549577828825712790167549370171392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0040_fast : w150D5Packet0040.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0040_checked : w150D5Packet0040.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0040_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0040_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0040) 96745881600000000 4749316416 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0041 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10969, 11760, 12139, 13372, 20160], 19⟩, [⟨![1910, 1910, 1910, 2028, 3042], 3⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![1808, 1808, 1808, 2028, 3348], 3⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 8, 7], ![0, 5, 9, 8, 7], ![0, 10, 1, 3, 4], ![0, 10, 6, 3, 4], ![0, 10, 6, 7, 4], ![0, 10, 6, 8, 7], ![0, 10, 11, 8, 7], ![0, 10, 11, 12, 8], ![0, 10, 13, 6, 8], ![0, 10, 13, 12, 8], ![0, 14, 9, 8, 7], ![0, 14, 11, 8, 7], ![0, 14, 11, 12, 8]], [
      ⟨⟨![⟨0, 118⟩, ⟨0, 283⟩, ⟨0, 283⟩, ⟨0, 165⟩], ⟨0, 547020⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 35⟩, ⟨83, 0⟩, ⟨0, 35⟩], ⟨6900, 0⟩⟩, [0], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 118⟩, ⟨0, 271⟩, ⟨0, 271⟩, ⟨0, 271⟩], ⟨0, 603396⟩⟩, [0], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 26⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 89⟩, ⟨0, 89⟩, ⟨0, 72⟩], ⟨0, 186192⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨40, 0⟩, ⟨0, 0⟩], ⟨34380, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [1, 2, 3, 4, 5, 7, 8, 9, 12], [10, 11, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 43⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 55⟩, ⟨0, 38⟩, ⟨0, 38⟩], ⟨0, 98268⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 64⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 47⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 77580⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 71⟩, ⟨39, 0⟩, ⟨0, 55⟩], ⟨0, 67740⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 67⟩, ⟨35, 0⟩, ⟨0, 67⟩], ⟨0, 75852⟩⟩, [6], [10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 51⟩, ⟨83, 0⟩, ⟨0, 35⟩], ⟨6900, 0⟩⟩, [6], [12, 13]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 188⟩, ⟨0, 35⟩], ⟨0, 187920⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 191⟩, ⟨95, 0⟩, ⟨0, 165⟩], ⟨0, 203220⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 243⟩, ⟨131, 0⟩, ⟨0, 209⟩], ⟨0, 248244⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 2⟩, ⟨20, 0⟩, ⟨0, 0⟩], ⟨17190, 0⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 199⟩, ⟨175, 0⟩, ⟨0, 165⟩], ⟨0, 134460⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [10, 15], [11, 16]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨0, 16⟩, ⟨188, 0⟩, ⟨35, 0⟩], ⟨187920, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [14], [15, 16]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [7, 8, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [10, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [11, 11, 11, 12, 12, 13, 13, 14, 14, 14], [15, 16, 6, 6, 17, 17, 14, 14, 14], [18, 6, 6, 17, 17, 14, 14, 14], [6, 6, 17, 17, 14, 14, 14], [19, 20, 20, 14, 14, 14], [20, 20, 14, 14, 14], [6, 14, 14, 14], [14, 14, 14], [21, 21], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0026 w150MassD5Chunk0026_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨1, by decide⟩],
    14134775254479536951368277501173686274029549567925305416935855025410801664⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0041_fast : w150D5Packet0041.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0041_checked : w150D5Packet0041.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0041_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0041_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0041) 96745881600000000 5668831104 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0042 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8675, 9548, 10112, 12036, 17229], 16⟩, [⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 10, 9], ![0, 7, 11, 10, 9], ![0, 12, 1, 9, 4], ![0, 12, 8, 9, 4], ![0, 12, 8, 3, 4], ![0, 12, 8, 10, 9], ![0, 12, 1, 3, 4], ![0, 12, 1, 5, 3], ![0, 12, 13, 1, 9], ![0, 12, 13, 10, 9], ![0, 12, 1, 5, 6], ![0, 12, 13, 14, 1], ![0, 12, 13, 14, 15], ![0, 12, 14, 1, 6]], [
      ⟨⟨![⟨0, 715⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨883, 0⟩], ⟨230484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 4428⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨8, 0⟩, ⟨0, 47⟩], ⟨0, 59016⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 77604⟩⟩, [0, 1, 2], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 715⟩, ⟨168, 0⟩, ⟨0, 272⟩, ⟨883, 0⟩], ⟨230484, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩, ⟨0, 30⟩], ⟨0, 23580⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 72⟩], ⟨0, 56592⟩⟩, [3], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 50940⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 71316⟩⟩, [3, 4, 5, 6, 7], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩], ⟨23580, 0⟩⟩, [4, 9], [5, 10]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 23580⟩⟩, [4, 9], [6, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 34⟩, ⟨0, 30⟩], ⟨0, 23580⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 38⟩], ⟨0, 29868⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨799, 0⟩, ⟨611, 0⟩, ⟨120, 0⟩, ⟨0, 0⟩], ⟨865980, 0⟩⟩, [8, 14], [9, 10, 11, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨611, 0⟩, ⟨52, 0⟩, ⟨799, 0⟩], ⟨1003272, 0⟩⟩, [8], [12, 13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [8], [14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 57732⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨8076, 0⟩⟩, [9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨0, 799⟩, ⟨0, 136⟩, ⟨0, 188⟩], ⟨0, 1129212⟩⟩, [9, 10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 611⟩, ⟨0, 0⟩, ⟨0, 52⟩, ⟨799, 0⟩], ⟨252756, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨0, 799⟩, ⟨0, 84⟩, ⟨0, 799⟩], ⟨0, 1234200⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 747⟩, ⟨0, 851⟩, ⟨0, 136⟩, ⟨0, 136⟩], ⟨0, 1088340⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 1039⟩, ⟨0, 168⟩, ⟨0, 136⟩], ⟨0, 1319268⟩⟩, [16], [19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 28866⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨42228, 0⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [12, 11, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [13, 13, 13, 14, 14, 15, 15, 16, 16, 16, 16], [9, 10, 17, 17, 18, 18, 16, 16, 16, 16], [12, 17, 17, 18, 18, 16, 16, 16, 16], [17, 17, 18, 18, 16, 16, 16, 16], [19, 20, 20, 16, 16, 16, 16], [20, 20, 16, 16, 16, 16], [13, 16, 16, 16, 16], [16, 16, 16, 16], [21, 21, 22], [23, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨21, by decide⟩],
    14134775254479536951368277501173686274029549577828825731218897224570241024⟩,
  ⟨⟨⟨![3816, 4860, 5028, 6120, 8976], 8⟩, [⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨36600, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨36600, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨38172, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨25, by decide⟩],
    14134775254479536951368277501173642717889189987339571658342162427726004224⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0042_fast : w150D5Packet0042.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0042_checked : w150D5Packet0042.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0042_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0042_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0042) 96745881600000000 6951134880 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0043 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6168, 6888, 7584, 9096, 13464], 12⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 15⟩], ⟨0, 35940⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 34368⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 47448⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 34⟩], ⟨0, 29364⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨34368, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩], ⟨79176, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 40908⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4968⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨8, by decide⟩],
    14134775254479536951368277501173642717889179846134769832506950454100361216⟩,
  ⟨⟨⟨![6170, 6702, 6968, 7460, 12300], 11⟩, [⟨![1808, 1808, 1808, 2028, 3348], 3⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨81360, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨81360, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨14, by decide⟩],
    14134775254479536951368277501173642717886583687801982104409643006776311808⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0043_fast : w150D5Packet0043.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0043_checked : w150D5Packet0043.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0043_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0043_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0043) 96745881600000000 1510445056 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0044 : List (ChamberPacket 4) := [
  ⟨⟨⟨![11492, 12516, 13028, 14984, 23580], 21⟩, [⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![1796, 1796, 1796, 2028, 3384], 3⟩, ⟨![562, 562, 562, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 3, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 11, 12], ![0, 9, 10, 13, 12], ![0, 9, 14, 10, 13], ![0, 15, 1, 11, 12], ![0, 15, 1, 8, 12], ![0, 15, 10, 11, 12], ![0, 15, 10, 13, 12], ![0, 15, 1, 8, 7], ![0, 15, 1, 6, 7], ![0, 15, 16, 8, 12], ![0, 15, 16, 13, 12], ![0, 15, 16, 8, 7], ![0, 17, 14, 10, 13], ![0, 17, 15, 10, 13], ![0, 17, 15, 16, 13], ![0, 17, 6, 5, 4], ![0, 17, 6, 7, 4], ![0, 17, 18, 5, 4], ![0, 17, 15, 6, 7], ![0, 17, 15, 16, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 52⟩, ⟨0, 60⟩], ⟨0, 91308⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 26724⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨71316, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨57732, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨55972, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6540⟩⟩, [0, 1, 2, 3, 4, 5], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 13⟩, ⟨68, 0⟩, ⟨0, 0⟩], ⟨57732, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨68, 0⟩, ⟨68, 0⟩], ⟨111180, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 50940⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 133476⟩⟩, [6, 7, 8], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩], ⟨0, 45624⟩⟩, [6, 7, 8], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 1880⟩, ⟨0, 2068⟩, ⟨0, 1107⟩, ⟨0, 1175⟩], ⟨0, 3784680⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨0, 59⟩, ⟨0, 47⟩], ⟨36072, 0⟩⟩, [9, 10, 15], [11, 12, 16]⟩,
      ⟨⟨![⟨0, 376⟩, ⟨0, 376⟩, ⟨0, 259⟩, ⟨0, 235⟩], ⟨0, 756936⟩⟩, [9, 10, 15], [13, 14, 17]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 46⟩, ⟨0, 46⟩], ⟨0, 114264⟩⟩, [9, 10], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 68072⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 47⟩], ⟨0, 120144⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16, 17], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 188⟩, ⟨0, 2287⟩, ⟨0, 2115⟩], ⟨0, 3063240⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 52072⟩⟩, [11, 12, 16], [13, 14, 17]⟩,
      ⟨⟨![⟨0, 2115⟩, ⟨0, 2209⟩, ⟨184, 0⟩, ⟨0, 0⟩], ⟨0, 2343240⟩⟩, [11, 12], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 6392⟩, ⟨0, 5922⟩, ⟨0, 4873⟩, ⟨0, 3995⟩], ⟨0, 12867912⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨2397, 0⟩, ⟨1927, 0⟩, ⟨368, 0⟩, ⟨0, 0⟩], ⟨2655672, 0⟩⟩, [13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 506⟩, ⟨0, 506⟩, ⟨0, 473⟩, ⟨0, 441⟩], ⟨0, 1187136⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 131904⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 495⟩, ⟨0, 517⟩, ⟨0, 473⟩, ⟨0, 441⟩], ⟨0, 1187136⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨925, 0⟩, ⟨10, 0⟩, ⟨1870, 0⟩, ⟨833, 0⟩], ⟨2242368, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 220⟩, ⟨0, 98⟩], ⟨0, 263808⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨925, 0⟩, ⟨925, 0⟩, ⟨955, 0⟩, ⟨833, 0⟩], ⟨2242368, 0⟩⟩, [21, 22], [24, 25]⟩,
      ⟨⟨![⟨2585, 0⟩, ⟨2585, 0⟩, ⟨2915, 0⟩, ⟨2401, 0⟩], ⟨6463296, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨935, 0⟩, ⟨915, 0⟩, ⟨955, 0⟩, ⟨833, 0⟩], ⟨2242368, 0⟩⟩, [24], [25]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [1, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13], [10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13], [11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13], [14, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19], [15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19], [20, 21, 21, 22, 22, 22, 18, 18, 18, 19, 19, 19, 19, 19], [21, 21, 22, 22, 22, 18, 18, 18, 19, 19, 19, 19, 19], [23, 24, 24, 24, 18, 18, 18, 19, 19, 19, 19, 19], [24, 24, 24, 18, 18, 18, 19, 19, 19, 19, 19], [15, 16, 18, 18, 18, 19, 19, 19, 19, 19], [21, 18, 18, 18, 19, 19, 19, 19, 19], [18, 18, 18, 19, 19, 19, 19, 19], [25, 25, 26, 26, 26, 26, 26], [27, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26], [28, 29, 30, 30], [29, 30, 30], [31, 31], [32], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨10, by decide⟩],
    14134775254479536951368277501173642717886583697705502418692685205935751168⟩,
  ⟨⟨⟨![4180, 4258, 4621, 6210, 9531], 8⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨20, 0⟩, ⟨51, 0⟩, ⟨31, 0⟩, ⟨20, 0⟩], ⟨70596, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 11004⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨14, by decide⟩],
    14134775254479536951368277501173620939817707681103210116481987542912073728⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0044_fast : w150D5Packet0044.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0044_checked : w150D5Packet0044.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0044_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0044_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0044) 96745881600000000 1514405792 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0045 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2526, 2544, 3027, 3912, 5991], 5⟩, [⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨15, by decide⟩],
    14134775254479536951368277501173620939817707681103361232209437172535656448⟩,
  ⟨⟨⟨![7845, 9183, 9687, 12162, 18723], 16⟩, [⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 579, 579, 786, 1200], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 10, 3], ![0, 7, 2, 10, 3], ![0, 8, 6, 3, 4], ![0, 8, 9, 6, 4], ![0, 8, 9, 11, 6], ![0, 8, 12, 6, 3], ![0, 8, 12, 10, 3], ![0, 8, 12, 11, 6], ![0, 13, 1, 2, 3], ![0, 13, 1, 6, 3], ![0, 13, 12, 6, 3], ![0, 13, 12, 10, 3], ![0, 13, 12, 11, 6], ![0, 13, 2, 10, 3], ![0, 13, 14, 1, 2], ![0, 13, 14, 12, 10], ![0, 13, 14, 15, 1], ![0, 13, 14, 2, 10]], [
      ⟨⟨![⟨0, 133⟩, ⟨0, 24⟩, ⟨0, 214⟩, ⟨0, 0⟩], ⟨0, 207018⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨133, 0⟩, ⟨24, 0⟩, ⟨214, 0⟩, ⟨133, 0⟩], ⟨311556, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 19⟩], ⟨0, 32208⟩⟩, [0, 1, 2, 15, 16], [3, 4, 5, 6, 7, 8, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨15, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨59148, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨17, 0⟩], ⟨17922, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 34⟩], ⟨0, 35844⟩⟩, [3, 4], [8]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨19, 0⟩, ⟨0, 5⟩], ⟨2400, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨20928, 0⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [5, 9, 12], [6, 10, 11, 14]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨3192, 0⟩⟩, [5, 12], [7, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩], ⟨15612, 0⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩], ⟨7752, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨10, 0⟩, ⟨228, 0⟩, ⟨0, 85⟩], ⟨101448, 0⟩⟩, [9], [12, 13, 14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 142⟩, ⟨0, 85⟩, ⟨323, 0⟩, ⟨0, 85⟩], ⟨14808, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨238, 0⟩, ⟨105, 0⟩, ⟨133, 0⟩, ⟨0, 85⟩], ⟨188088, 0⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨133, 0⟩], ⟨15816, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 53172⟩⟩, [15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [15, 16], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨184, 0⟩, ⟨85, 0⟩, ⟨85, 0⟩, ⟨75, 0⟩], ⟨247404, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 50028⟩⟩, [17], [19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨15096, 0⟩⟩, [17, 18, 19, 22], [20, 24]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [17, 18, 19], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 187⟩, ⟨0, 85⟩, ⟨0, 85⟩, ⟨0, 75⟩], ⟨0, 248772⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨5, 0⟩], ⟨20928, 0⟩⟩, [20], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 50688⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨42936, 0⟩⟩, [21], [23]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47496⟩⟩, [21], [24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 24072⟩⟩, [23], [24]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 11, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [10, 9, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [18, 19, 19, 19, 2, 20, 20, 20, 20], [19, 19, 19, 2, 20, 20, 20, 20], [21, 22, 23, 24, 24, 24, 24], [25, 23, 24, 24, 24, 24], [23, 24, 24, 24, 24], [26, 26, 26, 26], [27, 28, 29], [30, 23], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨9, by decide⟩],
    14134775254479536951368277501173620939817707047277910002367286794560471040⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0045_fast : w150D5Packet0045.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0045_checked : w150D5Packet0045.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0045_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0045_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0045) 96745881600000000 4742388000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0046 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5271, 6111, 6867, 8280, 13071], 11⟩, [⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 1, 7, 3, 6], ![0, 1, 7, 8, 6], ![0, 1, 7, 5, 3], ![0, 9, 3, 6, 4], ![0, 10, 1, 7, 8]], [
      ⟨⟨![⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨39432, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 27⟩], ⟨0, 39480⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 10⟩], ⟨0, 48⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 7⟩], ⟨0, 23760⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 27⟩], ⟨0, 48600⟩⟩, [0, 1, 2, 3, 4, 5], [7]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨24, 0⟩, ⟨7, 0⟩], ⟨39384, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 27⟩], ⟨0, 42216⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨27, 0⟩], ⟨39480, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨27, 0⟩], ⟨40848, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 7⟩], ⟨6372, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 4], [1, 2, 2, 2, 3, 4], [5, 5, 5, 3, 4], [6, 7, 3, 4], [8, 3, 4], [3, 4], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨17, by decide⟩],
    14134775254479536951368277501173620939817707047278061118094736424184053760⟩,
  ⟨⟨⟨![3760, 4970, 5082, 5500, 9488], 8⟩, [⟨![456, 634, 634, 676, 1200], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 4428⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 4428⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9228⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨21, by decide⟩],
    14134775254479536951368277501173620939817707047278061708389983832936284160⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0046_fast : w150D5Packet0046.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0046_checked : w150D5Packet0046.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0046_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0046_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0046) 96745881600000000 2026072896 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0047 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8277, 9009, 9945, 11910, 18459], 16⟩, [⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 8, 3], ![0, 5, 6, 9, 7], ![0, 10, 1, 2, 3], ![0, 10, 5, 2, 3], ![0, 10, 5, 8, 3], ![0, 10, 11, 12, 13], ![0, 10, 14, 1, 2], ![0, 10, 14, 5, 2], ![0, 10, 14, 12, 13], ![0, 10, 14, 13, 1], ![0, 15, 1, 2, 4], ![0, 15, 5, 2, 4], ![0, 15, 5, 7, 4], ![0, 15, 5, 9, 7], ![0, 15, 14, 1, 2], ![0, 15, 14, 5, 2], ![0, 15, 14, 12, 13], ![0, 15, 14, 13, 1], ![0, 15, 13, 1, 4], ![0, 15, 13, 7, 4]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 8400⟩⟩, [0, 6, 10, 14, 18], [1, 2, 3, 4, 5, 7, 8, 11, 15, 16, 17, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨16464, 0⟩⟩, [0, 14], [6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨19, 0⟩, ⟨0, 5⟩, ⟨19, 0⟩], ⟨18816, 0⟩⟩, [0], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 80⟩, ⟨0, 90⟩, ⟨17, 0⟩, ⟨0, 85⟩], ⟨0, 142800⟩⟩, [1, 7], [2, 3, 4, 8]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 85⟩, ⟨17, 0⟩, ⟨0, 75⟩], ⟨0, 134940⟩⟩, [1, 15], [5, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [1, 2, 3, 4, 5, 15, 16, 17], [6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 4⟩, ⟨19, 0⟩], ⟨29736, 0⟩⟩, [1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨10, 0⟩], ⟨5880, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨17, 0⟩, ⟨0, 10⟩], ⟨3360, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 252⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨19608, 0⟩⟩, [6, 10, 18], [9, 12, 20]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨23, 0⟩, ⟨5, 0⟩, ⟨17, 0⟩], ⟨34104, 0⟩⟩, [6], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [7, 8, 11, 19], [9, 12, 20]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [7, 8], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 81408⟩⟩, [9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩, ⟨17, 0⟩], ⟨34104, 0⟩⟩, [10, 18], [13, 21]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [11, 19], [13, 21]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [12, 20], [13, 21]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 5⟩, ⟨19, 0⟩], ⟨18816, 0⟩⟩, [14], [22, 23]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 85⟩, ⟨14, 0⟩, ⟨0, 75⟩], ⟨0, 136920⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩, ⟨19, 0⟩], ⟨29736, 0⟩⟩, [15, 16, 17], [22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 26592⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 27342⟩⟩, [18, 19, 20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 45⟩, ⟨133, 0⟩], ⟨22512, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 11, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [3, 14, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [16, 16, 16, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 11, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 18, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 0, 0, 1, 1, 1, 1, 20, 20], [21, 4, 5, 5, 5, 5, 22, 22], [23, 5, 5, 5, 5, 22, 22], [5, 5, 5, 5, 22, 22], [0, 11, 17, 24, 24], [14, 18, 24, 24], [19, 24, 24], [24, 24], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨16, by decide⟩],
    14134775254479536951368277501173620939817696906073108176532074820934828032⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0047_fast : w150D5Packet0047.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0047_checked : w150D5Packet0047.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0047_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0047_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0047) 96745881600000000 6115038624 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0048 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9053, 10037, 11503, 12960, 21247], 18⟩, [⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 3, 7, 8, 9], ![0, 3, 7, 10, 11], ![0, 3, 7, 9, 11], ![0, 3, 7, 12, 10], ![0, 3, 4, 9, 11], ![0, 13, 2, 3, 4], ![0, 13, 2, 5, 4], ![0, 13, 3, 8, 9], ![0, 13, 3, 4, 9], ![0, 13, 14, 5, 4], ![0, 13, 14, 4, 9], ![0, 15, 6, 3, 4], ![0, 15, 3, 10, 11], ![0, 15, 3, 12, 10], ![0, 15, 3, 4, 11], ![0, 15, 16, 10, 11], ![0, 17, 7, 12, 10], ![0, 17, 15, 12, 10], ![0, 17, 15, 16, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11460⟩⟩, [0, 8, 10, 11], [1, 9, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨57600, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨42372, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15228, 0⟩⟩, [0, 1, 2], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨89, 0⟩], ⟨125724, 0⟩⟩, [0, 1, 2], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 8⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 19044⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 70⟩, ⟨0, 40⟩, ⟨0, 51⟩, ⟨0, 25⟩], ⟨0, 109080⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 15084⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 12⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [3, 4, 5], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 6660⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 50940⟩⟩, [3, 4, 5, 6, 7], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 15084⟩⟩, [3, 4, 5, 6, 7], [19, 20, 21]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨40, 0⟩, ⟨9, 0⟩, ⟨25, 0⟩], ⟨81360, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 26⟩], ⟨0, 46980⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 28056⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 35712⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨0, 40944⟩⟩, [8, 9, 10, 11, 12, 13], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 34⟩, ⟨0, 255⟩], ⟨0, 194820⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨14196, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨598, 0⟩, ⟨323, 0⟩, ⟨275, 0⟩, ⟨513, 0⟩], ⟨1018260, 0⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨337, 0⟩, ⟨0, 323⟩, ⟨14, 0⟩, ⟨133, 0⟩], ⟨106596, 0⟩⟩, [14], [18]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨38, 0⟩], ⟨91248, 0⟩⟩, [14, 15, 16, 17, 18], [19, 20, 21]⟩,
      ⟨⟨![⟨598, 0⟩, ⟨323, 0⟩, ⟨655, 0⟩, ⟨513, 0⟩], ⟨1269060, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 598⟩, ⟨0, 323⟩, ⟨0, 541⟩, ⟨0, 513⟩], ⟨0, 1193820⟩⟩, [15], [17]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 323⟩, ⟨0, 105⟩, ⟨0, 133⟩], ⟨0, 356580⟩⟩, [15, 16, 17], [18]⟩,
      ⟨⟨![⟨0, 598⟩, ⟨0, 323⟩, ⟨0, 598⟩, ⟨0, 513⟩], ⟨0, 1231440⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 7⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [6, 7, 8, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [13, 8, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [8, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [14, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [0, 15, 15, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18], [15, 15, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18], [19, 0, 0, 17, 17, 17, 17, 17, 18, 18, 18], [0, 0, 17, 17, 17, 17, 17, 18, 18, 18], [20, 17, 17, 17, 17, 17, 18, 18, 18], [17, 17, 17, 17, 17, 18, 18, 18], [21, 21, 21, 22, 23, 23, 23], [24, 25, 26, 23, 23, 23], [27, 26, 23, 23, 23], [26, 23, 23, 23], [23, 23, 23], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨16, by decide⟩],
    14134775254479536951368277501173620939817696906073259292259524450558410752⟩,
  ⟨⟨⟨![4292, 5588, 5776, 6108, 10636], 9⟩, [⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11460⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 25968⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨22, by decide⟩],
    14134775254479536951368277501173620939817696906073259882554771859310641152⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0048_fast : w150D5Packet0048.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0048_checked : w150D5Packet0048.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0048_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0048_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0048) 96745881600000000 5453068896 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0049 : List (ChamberPacket 4) := [
  ⟨⟨⟨![12560, 13532, 14018, 16110, 26580], 23⟩, [⟨![1796, 1796, 1796, 2028, 3384], 3⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![562, 562, 562, 786, 1128], 1⟩, ⟨![1724, 1724, 1724, 2028, 3600], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 7, 5, 4], ![0, 1, 7, 8, 9], ![0, 1, 7, 9, 6], ![0, 1, 7, 6, 4], ![0, 1, 10, 8, 9], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 12, 3, 4], ![0, 11, 12, 13, 4], ![0, 11, 14, 5, 4], ![0, 11, 14, 13, 4], ![0, 15, 1, 2, 5], ![0, 15, 1, 7, 5], ![0, 15, 11, 2, 5], ![0, 15, 11, 14, 5], ![0, 15, 16, 7, 5], ![0, 15, 16, 14, 5], ![0, 17, 10, 8, 9], ![0, 18, 6, 3, 4], ![0, 18, 12, 3, 4], ![0, 18, 12, 13, 4]], [
      ⟨⟨![⟨322, 0⟩, ⟨0, 288⟩, ⟨1037, 0⟩, ⟨0, 0⟩], ⟨641172, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨29, 0⟩, ⟨0, 61⟩, ⟨305, 0⟩], ⟨204384, 0⟩⟩, [0, 1, 3], [2, 6]⟩,
      ⟨⟨![⟨163, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨1037, 0⟩], ⟨823140, 0⟩⟩, [0, 1], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨61, 0⟩], ⟨59196, 0⟩⟩, [0, 1, 3], [4, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 61⟩], ⟨0, 48420⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨91596, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨165, 0⟩, ⟨0, 0⟩, ⟨122, 0⟩], ⟨280032, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [20]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 61⟩, ⟨0, 61⟩], ⟨0, 86136⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [21, 22, 23]⟩,
      ⟨⟨![⟨485, 0⟩, ⟨0, 247⟩, ⟨1037, 0⟩, ⟨1037, 0⟩], ⟨1464312, 0⟩⟩, [2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨365, 0⟩, ⟨365, 0⟩, ⟨305, 0⟩, ⟨549, 0⟩], ⟨990744, 0⟩⟩, [2], [7]⟩,
      ⟨⟨![⟨163, 0⟩, ⟨163, 0⟩, ⟨0, 122⟩, ⟨1037, 0⟩], ⟨823140, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨945, 0⟩, ⟨1860, 0⟩, ⟨0, 0⟩, ⟨1037, 0⟩], ⟨2380272, 0⟩⟩, [3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 945⟩, ⟨0, 945⟩, ⟨0, 915⟩, ⟨0, 1037⟩], ⟨0, 2380272⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 365⟩, ⟨0, 365⟩, ⟨0, 305⟩, ⟨0, 549⟩], ⟨0, 990744⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨0, 485⟩, ⟨0, 485⟩, ⟨0, 305⟩, ⟨0, 1037⟩], ⟨0, 1464312⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨322, 0⟩, ⟨0, 228⟩, ⟨935, 0⟩, ⟨322, 0⟩], ⟨833700, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 92⟩, ⟨0, 92⟩, ⟨0, 110⟩, ⟨0, 917⟩], ⟨0, 795900⟩⟩, [8, 9, 12], [10, 11, 13]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨0, 404⟩, ⟨0, 0⟩, ⟨0, 2989⟩], ⟨0, 2372580⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩], ⟨119100, 0⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨6972, 0⟩⟩, [8, 9, 10, 11, 12, 13], [20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 55⟩, ⟨0, 1⟩], ⟨0, 34800⟩⟩, [8, 9, 10, 11, 12, 13], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 21⟩], ⟨0, 14196⟩⟩, [10, 22], [11, 23]⟩,
      ⟨⟨![⟨874, 0⟩, ⟨0, 776⟩, ⟨2695, 0⟩, ⟨49, 0⟩], ⟨1705200, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨42024, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 6972⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨41, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨91596, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 165⟩, ⟨92, 0⟩], ⟨0, 36588⟩⟩, [14, 15, 16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 50⟩, ⟨0, 23⟩], ⟨0, 73020⟩⟩, [14, 15, 16, 17, 18, 19], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨43, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩], ⟨119100, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 91⟩], ⟨0, 160296⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 21⟩], ⟨0, 14196⟩⟩, [21], [22, 23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [8, 8, 8, 8, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [3, 10, 1, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [12, 13, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [14, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [15, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [21, 22, 22, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [22, 22, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [16, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [23, 24, 24, 25, 25, 26, 27, 27, 27], [24, 24, 25, 25, 26, 27, 27, 27], [28, 29, 29, 26, 27, 27, 27], [29, 29, 26, 27, 27, 27], [24, 26, 27, 27, 27], [26, 27, 27, 27], [30, 30, 30], [31, 31], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨19, by decide⟩],
    14134775254479536951368277501173620939815100757643840762717809572770217984⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0049_fast : w150D5Packet0049.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0049_checked : w150D5Packet0049.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0049_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0049_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0049) 96745881600000000 3287909376 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Packet0050 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6296, 7128, 7576, 8144, 14056], 12⟩, [⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 35400⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨28200, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨66000, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11460, 0⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 765⟩, ⟨0, 705⟩, ⟨0, 98⟩, ⟨0, 735⟩], ⟨0, 1381800⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 255⟩, ⟨0, 235⟩, ⟨0, 34⟩, ⟨0, 255⟩], ⟨0, 468240⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11460⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 30⟩], ⟨0, 77604⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨3, by decide⟩],
    14134775254479536951368277501173620939815100757643991878445259202393800704⟩,
  ⟨⟨⟨![3904, 5040, 5056, 5424, 9376], 8⟩, [⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨28200, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨11460, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨7, by decide⟩],
    14134775254479536951368277501173620939815100757643992468740506611146031104⟩,
  ⟨⟨⟨![5684, 5864, 6176, 8432, 13444], 11⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 786, 1242], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 6, 1, 4], ![0, 5, 6, 8, 1], ![0, 9, 5, 8, 1], ![0, 9, 5, 7, 8], ![0, 9, 10, 8, 1]], [
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 21⟩], ⟨10932, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨597, 0⟩, ⟨597, 0⟩, ⟨744, 0⟩, ⟨380, 0⟩], ⟨1341324, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨10, 0⟩], ⟨35298, 0⟩⟩, [1], [3, 4]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨51, 0⟩, ⟨31, 0⟩, ⟨20, 0⟩], ⟨70596, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 10⟩], ⟨0, 35298⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩], ⟨35298, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 17⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨51, 0⟩, ⟨31, 0⟩, ⟨34, 0⟩], ⟨81600, 0⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1], [2, 3, 3, 4, 4, 4], [5, 5, 4, 4, 4], [6, 4, 4, 4], [4, 4, 4], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨15, by decide⟩],
    14134775254479536951368277501173610050781966211072379288494549726329307136⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0050_fast : w150D5Packet0050.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0050_checked : w150D5Packet0050.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0050_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Packet0050_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0050) 96745881600000000 1096064448 = true := by decide +kernel

end Goldbach.DS7.Finite
