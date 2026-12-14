import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD4.Goldbach.DoubleSieve7Data150MassD4Part001
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD4.Goldbach.DoubleSieve7Data150MassD4Part002

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D4Data005 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0013 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3834, 3918, 6732, 7116], 6⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![660, 660, 1128, 1152], 1⟩, ⟨![636, 636, 1128, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![642, 642, 1116, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 5784⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨4464, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨72, by decide⟩],
    22835961041601075520889125967479160441184256000⟩,
  ⟨⟨⟨![4578, 5046, 8976, 10200], 8⟩, [⟨![642, 642, 1116, 1200], 1⟩, ⟨![567, 567, 1116, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![561, 561, 1128, 1350], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![636, 636, 1128, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨33, 0⟩], ⟨36828, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨28, 0⟩, ⟨3, 0⟩], ⟨23250, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨27, 0⟩], ⟨32700, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 27⟩], ⟨0, 32700⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨2064, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 58⟩, ⟨0, 33⟩], ⟨0, 79200⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨78, by decide⟩],
    22835961041601075520889125377183350082478604288⟩,
  ⟨⟨⟨![3036, 3636, 6744, 8184], 6⟩, [⟨![456, 648, 1128, 1368], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 20088⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨81, by decide⟩],
    22835961041601075520889125082035585640614133760⟩,
  ⟨⟨⟨![4092, 4884, 8976, 10848], 8⟩, [⟨![567, 567, 1116, 1350], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![561, 561, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨38556, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5616, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨31, 0⟩], ⟨32328, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨87, by decide⟩],
    22835961041601075520889125082035444903125778432⟩,
  ⟨⟨⟨![2934, 3330, 6732, 8604], 6⟩, [⟨![456, 456, 1116, 1572], 1⟩, ⟨![456, 456, 1128, 1560], 1⟩, ⟨![456, 648, 1128, 1368], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 558, 1116, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 16944⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨8472, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨1, by decide⟩],
    22835961041601075520889124934461633050937720832⟩,
  ⟨⟨⟨![2400, 2580, 4680, 4740], 4⟩, [⟨![540, 660, 1200, 1200], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨2, by decide⟩],
    22835961041601075481275044710346991635824443392⟩,
  ⟨⟨⟨![3768, 3876, 6864, 7092], 6⟩, [⟨![660, 660, 1128, 1152], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![636, 636, 1128, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 5640⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨5, by decide⟩],
    22835961041601075481275044710346991644412280832⟩,
  ⟨⟨⟨![1884, 2520, 4740, 5256], 4⟩, [⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨6, by decide⟩],
    22835961041601075481275044120051322014607147008⟩,
  ⟨⟨⟨![3981, 4755, 9408, 10656], 8⟩, [⟨![456, 594, 1200, 1350], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![558, 558, 1200, 1284], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 2, 3], ![0, 7, 5, 6], ![0, 7, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 24⟩, ⟨0, 23⟩], ⟨0, 41400⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 10⟩, ⟨0, 11⟩], ⟨0, 18684⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30042⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 10⟩, ⟨0, 10⟩], ⟨0, 17484⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨33234, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [3, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨11, by decide⟩],
    22835961041601075481275044120051322023194984448⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0013_checked : w150D4Packet0013.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0013_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0013) 1679616000000 18384408 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0014 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3168, 3840, 7080, 7512], 6⟩, [⟨![540, 660, 1200, 1200], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 2⟩, ⟨0, 7⟩], ⟨0, 7020⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 7⟩], ⟨0, 2400⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨14, by decide⟩],
    22835961041601075481275044120051181277118791680⟩,
  ⟨⟨⟨![6015, 6813, 12660, 14112], 11⟩, [⟨![636, 636, 1128, 1200], 1⟩, ⟨![558, 558, 1200, 1284], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![561, 561, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 2, 4, 3], ![0, 2, 5, 4], ![0, 6, 1, 3], ![0, 6, 4, 3], ![0, 6, 1, 7], ![0, 8, 5, 4], ![0, 8, 6, 4], ![0, 8, 9, 6], ![0, 10, 6, 7], ![0, 10, 9, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2400, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 13⟩], ⟨0, 22296⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨780, 0⟩⟩, [0], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 37⟩], ⟨0, 57000⟩⟩, [0], [9, 10]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨29, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 16⟩, ⟨0, 13⟩], ⟨0, 26748⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1620⟩⟩, [1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 31⟩, ⟨0, 31⟩], ⟨0, 58500⟩⟩, [1, 2], [9, 10]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨170, 0⟩, ⟨130, 0⟩], ⟨271932, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 61⟩, ⟨0, 347⟩, ⟨0, 442⟩], ⟨0, 758064⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨10812, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 26⟩], ⟨0, 30600⟩⟩, [3, 4, 5, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 89⟩, ⟨0, 557⟩, ⟨0, 442⟩], ⟨0, 909432⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 15936⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 27⟩], ⟨0, 33000⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 29⟩, ⟨0, 4⟩], ⟨0, 25500⟩⟩, [6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 34⟩], ⟨0, 38352⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3], [4, 5, 5, 5, 6, 6, 6, 7, 7], [5, 5, 5, 6, 6, 6, 7, 7], [8, 9, 10, 10, 10, 11, 11], [12, 10, 10, 10, 11, 11], [10, 10, 10, 11, 11], [13, 14, 15, 15], [11, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨25, by decide⟩],
    22835961041601075481275044120051181285706629120⟩,
  ⟨⟨⟨![4989, 5847, 11580, 13584], 10⟩, [⟨![456, 594, 1200, 1350], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 648, 1128, 1368], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨0, 193⟩, ⟨0, 204⟩, ⟨0, 187⟩], ⟨0, 433584⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12834⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩], ⟨0, 25800⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 11⟩], ⟨0, 27900⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨12, 0⟩, ⟨0, 23⟩], ⟨0, 25944⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 20⟩, ⟨0, 23⟩], ⟨0, 51336⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 7800⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 68⟩, ⟨0, 51⟩], ⟨0, 128952⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 20⟩, ⟨0, 15⟩], ⟨0, 41736⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨34, by decide⟩],
    22835961041601075481275043824903416843842158592⟩,
  ⟨⟨⟨![3051, 3657, 6780, 8112], 6⟩, [⟨![561, 561, 1128, 1350], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩, ⟨![558, 558, 1134, 1350], 1⟩, ⟨![558, 558, 1128, 1356], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨38148, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨37, by decide⟩],
    22835961041601075481275043824903276106353803264⟩,
  ⟨⟨⟨![2892, 3204, 6984, 8520], 6⟩, [⟨![456, 456, 1128, 1560], 1⟩, ⟨![456, 456, 1200, 1488], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 648, 1128, 1368], 1⟩, ⟨![552, 552, 1128, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩], ⟨0, 2904⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨2904, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨40, by decide⟩],
    22835961041601075481275043677329464254165745664⟩,
  ⟨⟨⟨![2898, 3534, 7428, 7740], 6⟩, [⟨![456, 660, 1242, 1242], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 456, 1344, 1344], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨10, 0⟩], ⟨7800, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 5⟩, ⟨0, 10⟩], ⟨0, 21192⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨43, by decide⟩],
    22835961041601075461468003491485237616221159424⟩,
  ⟨⟨⟨![3981, 4347, 9924, 10548], 8⟩, [⟨![456, 456, 1338, 1350], 1⟩, ⟨![558, 558, 1200, 1284], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 456, 1344, 1344], 1⟩, ⟨![456, 600, 1200, 1344], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![456, 594, 1200, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 6, 1, 3], ![0, 6, 7, 5], ![0, 6, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨33, 0⟩, ⟨34, 0⟩], ⟨60084, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 34⟩], ⟨0, 66468⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 3192⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 24⟩], ⟨0, 42600⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 23⟩, ⟨0, 34⟩], ⟨0, 76500⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 31500⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], ⟨54000, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨49, by decide⟩],
    22835961041601075461468003491485237624808996864⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0014_checked : w150D4Packet0014.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0014_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0014) 1679616000000 62528112 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0015 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3126, 3738, 7284, 7452], 6⟩, [⟨![540, 660, 1200, 1200], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 660, 1242, 1242], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 5⟩, ⟨2, 0⟩, ⟨7, 0⟩], ⟨7020, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨2, 0⟩, ⟨0, 10⟩], ⟨0, 13380⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨52, by decide⟩],
    22835961041601075461468003491485096878732804096⟩,
  ⟨⟨⟨![2232, 2316, 4842, 5010], 4⟩, [⟨![558, 558, 1200, 1284], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨53, by decide⟩],
    22835961041601075461468003491485096887320641536⟩,
  ⟨⟨⟨![2865, 3123, 7458, 8154], 6⟩, [⟨![456, 456, 1338, 1350], 1⟩, ⟨![456, 456, 1320, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![456, 594, 1200, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨20, 0⟩], ⟨47736, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨23, 0⟩, ⟨20, 0⟩], ⟨45000, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨56, by decide⟩],
    22835961041601075461468003196337332445456171008⟩,
  ⟨⟨⟨![1884, 2004, 4920, 5592], 4⟩, [⟨![456, 456, 1200, 1488], 1⟩, ⟨![456, 456, 1320, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨57, by decide⟩],
    22835961041601075461468003048763379855779758080⟩,
  ⟨⟨⟨![3897, 3984, 4008, 9711], 6⟩, [⟨![660, 660, 660, 1620], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![660, 672, 672, 1596], 1⟩, ⟨![660, 660, 672, 1608], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨7, 0⟩], ⟨9900, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨2640, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨60, by decide⟩],
    22835960701318718661927300708870792055275651072⟩,
  ⟨⟨⟨![3663, 3984, 4008, 9945], 6⟩, [⟨![651, 660, 660, 1629], 1⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20424, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨23, 0⟩], ⟨7884, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨63, by decide⟩],
    22835960701318718661927300671977303907856547840⟩,
  ⟨⟨⟨![3321, 3984, 4008, 10287], 6⟩, [⟨![594, 660, 660, 1686], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20196, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨23, 0⟩], ⟨7656, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨66, by decide⟩],
    22835960701318718661927300653530559834146996224⟩,
  ⟨⟨⟨![3051, 3984, 4008, 10557], 6⟩, [⟨![537, 660, 660, 1743], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨14688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨15, 0⟩], ⟨7428, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨69, by decide⟩],
    22835960701318718661927300644307187797292220416⟩,
  ⟨⟨⟨![2880, 3984, 4008, 10728], 6⟩, [⟨![504, 660, 660, 1776], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1824, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨72, by decide⟩],
    22835960701318718661927300639695501778864832512⟩,
  ⟨⟨⟨![2316, 3312, 3336, 9036], 5⟩, [⟨![456, 660, 660, 1824], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![456, 660, 672, 1812], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨74, by decide⟩],
    22835960701318718661927300637389658770154455040⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0015_checked : w150D4Packet0015.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0015_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0015) 1679616000000 14001336 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0016 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5164, 5328, 5392, 12916], 8⟩, [⟨![660, 672, 672, 1596], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![660, 660, 676, 1604], 1⟩, ⟨![660, 672, 676, 1592], 1⟩, ⟨![660, 660, 672, 1608], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨30192, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨4, 0⟩], ⟨624, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨37, 0⟩, ⟨111, 0⟩], ⟨107376, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨19440, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨80, by decide⟩],
    22835960701318713591324899795953186068462829568⟩,
  ⟨⟨⟨![4820, 5328, 5392, 13260], 8⟩, [⟨![627, 672, 672, 1629], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨46188, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨4, 0⟩], ⟨0, 4884⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨61, 0⟩], ⟨58956, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨86, by decide⟩],
    22835960701318713591324899759059697921043726336⟩,
  ⟨⟨⟨![4364, 5328, 5392, 13716], 8⟩, [⟨![570, 672, 672, 1686], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45960, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨4, 0⟩], ⟨0, 5112⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨61, 0⟩], ⟨58728, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨92, by decide⟩],
    22835960701318713591324899740612953847334174720⟩,
  ⟨⟨⟨![4004, 5328, 5392, 14076], 8⟩, [⟨![513, 672, 672, 1743], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29604, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨4, 0⟩], ⟨36, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨37, 0⟩], ⟨36996, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨98, by decide⟩],
    22835960701318713591324899731389581810479398912⟩,
  ⟨⟨⟨![4236, 5996, 6068, 16100], 9⟩, [⟨![456, 672, 676, 1796], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 1, 2], ![0, 7, 5, 2], ![0, 7, 6, 8], ![0, 7, 5, 6]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1804, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨16908, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 1356⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨3840, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨5184, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 8⟩, ⟨0, 18⟩], ⟨0, 18912⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨106, by decide⟩],
    22835960701318713591324899726777895792052011008⟩,
  ⟨⟨⟨![2756, 3980, 4044, 10820], 6⟩, [⟨![456, 660, 672, 1812], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨109, by decide⟩],
    22835960701318713591324899724472052783341633536⟩,
  ⟨⟨⟨![3792, 3996, 4548, 9264], 6⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![660, 660, 708, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨112, by decide⟩],
    22835960701318711056023699413281359369693298688⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0016_checked : w150D4Packet0016.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0016_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0016) 1679616000000 1879200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0017 : List (ChamberPacket 3) := [
  ⟨⟨⟨![6088, 6660, 7252, 16000], 10⟩, [⟨![660, 660, 676, 1604], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![660, 672, 676, 1592], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![660, 660, 708, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 6, 3], ![0, 9, 7, 6], ![0, 9, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩], ⟨0, 32244⟩⟩, [0, 2, 3, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨37, 0⟩, ⟨12, 0⟩], ⟨40452, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨27, 0⟩], ⟨47292, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1996, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨147, 0⟩], ⟨171972, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1336, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 5⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨13344, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨1265, 0⟩, ⟨156, 0⟩], ⟨1085556, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩], ⟨98964, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 0, 0, 6, 6], [7, 0, 0, 6, 6], [0, 0, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨118, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨121, by decide⟩],
    22835960701318711056023699339494383075056418816⟩,
  ⟨⟨⟨![4364, 5328, 5848, 13260], 8⟩, [⟨![635, 660, 676, 1629], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩], ⟨0, 32244⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨20424, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨167, 0⟩], ⟨255342, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [2, 0, 0], [0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨5, by decide⟩],
    22835960701318711056023699302600894927637315584⟩,
  ⟨⟨⟨![4466, 5988, 6532, 15414], 9⟩, [⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 4, 3], ![0, 7, 6, 3], ![0, 5, 7, 6], ![0, 5, 7, 8]], [
      ⟨⟨![⟨12, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 29508⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨17508, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩], ⟨34770, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1902, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩], ⟨91818, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 6⟩], ⟨0, 41016⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨1265, 0⟩, ⟨244, 0⟩], ⟨1127004, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨109326, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨61, 0⟩], ⟨73026, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨13, by decide⟩],
    22835960701318711056023699284154150853927763968⟩,
  ⟨⟨⟨![3818, 5328, 5578, 14076], 8⟩, [⟨![456, 660, 741, 1743], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨1932, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨32, 0⟩], ⟨96252, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨14688, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 4⟩], ⟨0, 14688⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨65, 0⟩, ⟨12, 0⟩], ⟨51792, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 20⟩, ⟨0, 20⟩], ⟨0, 52188⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨19, by decide⟩],
    22835960701318711056023699274930778817072988160⟩,
  ⟨⟨⟨![3708, 5324, 5468, 14300], 8⟩, [⟨![456, 672, 676, 1796], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1804, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩], ⟨12876, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨24, by decide⟩],
    22835960701318711056023699270319092798645600256⟩,
  ⟨⟨⟨![1832, 2648, 2712, 7208], 4⟩, [⟨![456, 660, 676, 1808], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨25, by decide⟩],
    22835960701318711056023699268013249789935222784⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0017_checked : w150D4Packet0017.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0017_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0017) 1679616000000 8167392 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0018 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4716, 5328, 6744, 12012], 8⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 900, 1380], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨2, 0⟩], ⟨0, 10968⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨32, 0⟩], ⟨50232, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨39264, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11880, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨31, by decide⟩],
    22835960701318709788373099185051957872990093312⟩,
  ⟨⟨⟨![4482, 5988, 7542, 14388], 9⟩, [⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![456, 672, 843, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 4, 3], ![0, 7, 6, 3], ![0, 5, 7, 6], ![0, 5, 7, 8]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 10716⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨17964, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨38, 0⟩, ⟨23, 0⟩], ⟨63108, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2016, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 14340⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1356, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨437, 0⟩, ⟨84, 0⟩], ⟨398676, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨40104, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨27564, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨39, by decide⟩],
    22835960701318709788373099111264981578353213440⟩,
  ⟨⟨⟨![3330, 4656, 5640, 11574], 7⟩, [⟨![456, 660, 855, 1629], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![456, 672, 843, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 5, 1]], [
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨29088, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨20424, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨18600, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨43, by decide⟩],
    22835960701318709788373099074371493430934110208⟩,
  ⟨⟨⟨![1836, 2652, 3156, 6756], 4⟩, [⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨44, by decide⟩],
    22835960701318709788373099055924749357224558592⟩,
  ⟨⟨⟨![2628, 2676, 3636, 5460], 4⟩, [⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨45, by decide⟩],
    22835960701318709154547799218511209697136082944⟩,
  ⟨⟨⟨![3336, 4008, 5448, 8808], 6⟩, [⟨![456, 672, 912, 1560], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![648, 672, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15960⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27384, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨48, by decide⟩],
    22835960701318709154547799070937257107459670016⟩,
  ⟨⟨⟨![3360, 3984, 5424, 8832], 6⟩, [⟨![660, 660, 900, 1380], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27180, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15960⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨51, by decide⟩],
    22835960701318709154547799070937257124638490624⟩,
  ⟨⟨⟨![1836, 2652, 3612, 6300], 4⟩, [⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨52, by decide⟩],
    22835960701318709154547798997150280830001610752⟩,
  ⟨⟨⟨![3780, 3996, 5904, 7920], 6⟩, [⟨![660, 660, 1014, 1266], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![660, 660, 930, 1350], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 1⟩], ⟨0, 6954⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨55, by decide⟩],
    22835960701318708837635149456601764227435266048⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0018_checked : w150D4Packet0018.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0018_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0018) 1679616000000 12856320 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0019 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3630, 4008, 5778, 8184], 6⟩, [⟨![648, 672, 912, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨24696, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 13248⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨58, by decide⟩],
    22835960701318708837635149161453859322960281600⟩,
  ⟨⟨⟨![4896, 5328, 7728, 10848], 8⟩, [⟨![660, 660, 930, 1350], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 3, 4], ![0, 7, 6, 4]], [
      ⟨⟨![⟨28, 0⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨83760, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨25050, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 37590⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨1, 0⟩], ⟨0, 3690⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨64, by decide⟩],
    22835960701318708837635149161453859048082440192⟩,
  ⟨⟨⟨![4236, 5328, 7704, 11532], 8⟩, [⟨![456, 660, 912, 1572], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![456, 672, 912, 1560], 1⟩, ⟨![456, 672, 1014, 1458], 1⟩, ⟨![456, 660, 1014, 1470], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 9396⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨16, 0⟩, ⟨0, 1⟩], ⟨9192, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 204⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 5928⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8988⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨70, by decide⟩],
    22835960701318708837635149013879906733283868672⟩,
  ⟨⟨⟨![3876, 3996, 6612, 7116], 6⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4416⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 3300⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨73, by decide⟩],
    22835960701318708679178825018368899399053017088⟩,
  ⟨⟨⟨![5952, 6660, 10668, 12720], 10⟩, [⟨![660, 660, 1014, 1266], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 6, 3], ![0, 9, 7, 6], ![0, 9, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 9192⟩⟩, [0, 2, 3, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨8, 0⟩, ⟨1, 0⟩], ⟨6954, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨31, 0⟩], ⟨53874, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2334, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨33, 0⟩], ⟨44682, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1674, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨2, 0⟩], ⟨0, 2592⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨19332, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨459, 0⟩, ⟨12, 0⟩], ⟨337548, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨6, 0⟩], ⟨28524, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 3300⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 0, 0, 6, 6], [7, 0, 0, 6, 6], [0, 0, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨82, by decide⟩],
    22835960701318708679178824428073089040347365376⟩,
  ⟨⟨⟨![3030, 4008, 6378, 8184], 6⟩, [⟨![456, 672, 1104, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨25608, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨85, by decide⟩],
    22835960701318708679178824132925184135872380928⟩,
  ⟨⟨⟨![4104, 5328, 8520, 10848], 8⟩, [⟨![576, 660, 1014, 1350], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 7, 1, 2], ![0, 7, 6, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨9192, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩], ⟨30072, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩], ⟨39264, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 9192⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨3, by decide⟩],
    22835960701318708679178824132925183860994539520⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0019_checked : w150D4Packet0019.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0019_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0019) 1679616000000 14232672 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0020 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2928, 3996, 6276, 8400], 6⟩, [⟨![456, 660, 1014, 1470], 1⟩, ⟨![456, 672, 1014, 1458], 1⟩, ⟨![456, 672, 1104, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![456, 660, 1116, 1368], 1⟩, ⟨![558, 660, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6960⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨8988, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨6, by decide⟩],
    22835960701318708679178823985351231546195968000⟩,
  ⟨⟨⟨![5088, 5328, 8976, 9408], 8⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![660, 660, 1128, 1152], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4416, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨5784, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 6240⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 3960⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨12, by decide⟩],
    22835960701318708599950662504104553009416044544⟩,
  ⟨⟨⟨![5214, 6666, 11226, 12894], 10⟩, [⟨![456, 672, 1128, 1344], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![624, 660, 1116, 1200], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 2, 5], ![0, 6, 1, 4], ![0, 6, 7, 4], ![0, 6, 1, 5], ![0, 6, 8, 5], ![0, 6, 7, 9], ![0, 6, 8, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4296, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2928, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3840, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3384, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2256, 0⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [1, 3, 4, 7], [2, 5, 6, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨27, 0⟩], ⟨32040, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩], ⟨10320, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨27, 0⟩, ⟨1, 0⟩], ⟨20184, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨15792, 0⟩⟩, [5, 6], [7, 8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4], [5, 2, 2, 3, 3, 4, 4], [2, 2, 3, 3, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨21, by decide⟩],
    22835960701318708599950661913808742650710392832⟩,
  ⟨⟨⟨![3678, 5322, 8970, 10830], 8⟩, [⟨![456, 660, 1116, 1368], 1⟩, ⟨![474, 660, 1116, 1350], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 660, 1128, 1356], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 4, 2], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨204, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨26, by decide⟩],
    22835960701318708599950661618660837471357566976⟩,
  ⟨⟨⟨![4248, 4668, 8070, 8214], 7⟩, [⟨![660, 672, 1134, 1134], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![540, 660, 1200, 1200], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 2, 3], ![0, 5, 6, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 10⟩], ⟨0, 14040⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨10, 0⟩, ⟨10, 0⟩], ⟨17400, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨9, 0⟩, ⟨0, 2⟩], ⟨2460, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨65, 0⟩, ⟨10, 0⟩], ⟨54360, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨31, by decide⟩],
    22835960701318708560336581246972384204056231936⟩,
  ⟨⟨⟨![3792, 3984, 6792, 7032], 6⟩, [⟨![660, 660, 1128, 1152], 1⟩, ⟨![612, 660, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨9600, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨3960, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨34, by decide⟩],
    22835960701318708560336581246972384212644069376⟩,
  ⟨⟨⟨![4092, 5328, 9336, 10044], 8⟩, [⟨![456, 660, 1200, 1284], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![540, 660, 1200, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 2], ![0, 7, 6, 4]], [
      ⟨⟨![⟨5, 0⟩, ⟨72, 0⟩, ⟨12, 0⟩], ⟨64200, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨24600, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2856⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 6⟩, ⟨1, 0⟩], ⟨0, 2304⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨40, by decide⟩],
    22835960701318708560336580656676573845350580224⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0020_checked : w150D4Packet0020.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0020_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0020) 1679616000000 7296480 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0021 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4098, 5310, 9054, 10338], 8⟩, [⟨![612, 660, 1128, 1200], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 5, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 10320⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23856⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 27⟩, ⟨0, 27⟩], ⟨0, 49500⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 26⟩, ⟨0, 13⟩], ⟨0, 32436⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 47100⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨45, by decide⟩],
    22835960701318708560336580656676573853938417664⟩,
  ⟨⟨⟨![1830, 2646, 4518, 5406], 4⟩, [⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨46, by decide⟩],
    22835960701318708560336580361528668674585591808⟩,
  ⟨⟨⟨![2892, 3996, 7278, 7434], 6⟩, [⟨![456, 660, 1242, 1242], 1⟩, ⟨![456, 672, 1236, 1236], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩, ⟨![540, 660, 1200, 1200], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 7104⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩], ⟨7560, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨49, by decide⟩],
    22835960701318708540529540028110489446964592640⟩,
  ⟨⟨⟨![3849, 4040, 4048, 9663], 6⟩, [⟨![660, 672, 672, 1596], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![660, 676, 676, 1588], 1⟩, ⟨![660, 672, 676, 1592], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨30192, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨2640, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨52, by decide⟩],
    22835960531177530130855668064265882352578723840⟩,
  ⟨⟨⟨![3567, 4040, 4048, 9945], 6⟩, [⟨![627, 672, 672, 1629], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨46188, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨61, 0⟩], ⟨7884, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨55, by decide⟩],
    22835960531177530130855668027372394205159620608⟩,
  ⟨⟨⟨![3225, 4040, 4048, 10287], 6⟩, [⟨![570, 672, 672, 1686], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45960, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨61, 0⟩], ⟨7656, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨58, by decide⟩],
    22835960531177530130855668008925650131450068992⟩,
  ⟨⟨⟨![2955, 4040, 4048, 10557], 6⟩, [⟨![513, 672, 672, 1743], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29604, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 29⟩, ⟨37, 0⟩], ⟨7428, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨61, by decide⟩],
    22835960531177530130855667999702278094595293184⟩,
  ⟨⟨⟨![2796, 4040, 4048, 10716], 6⟩, [⟨![456, 672, 672, 1800], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 676, 676, 1792], 1⟩, ⟨![456, 672, 676, 1796], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨2232, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨5, 0⟩], ⟨0, 456⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨64, by decide⟩],
    22835960531177530130855667995090592076167905280⟩,
  ⟨⟨⟨![3776, 4044, 4532, 9248], 6⟩, [⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![660, 676, 786, 1478], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨67, by decide⟩],
    22835960531177527595554467681594055653809192960⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0021_checked : w150D4Packet0021.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0021_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0021) 1679616000000 1710240 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0022 : List (ChamberPacket 3) := [
  ⟨⟨⟨![6040, 6740, 7236, 15984], 10⟩, [⟨![660, 676, 676, 1588], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![660, 672, 676, 1592], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 5, 6], ![0, 7, 8, 5], ![0, 9, 4, 2], ![0, 9, 5, 2], ![0, 9, 8, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [0, 2, 3], [1, 6, 7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨151, 0⟩], ⟨249036, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2012, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 37⟩, ⟨4, 0⟩], ⟨0, 19668⟩⟩, [0, 1], [6, 7, 8]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨3355, 0⟩, ⟨302, 0⟩], ⟨2617332, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩], ⟨105252, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨147, 0⟩], ⟨171972, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1336, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨13344, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [4, 5, 5, 0, 0, 0], [5, 5, 0, 0, 0], [6, 7, 7, 7], [7, 7, 7], [8, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨76, by decide⟩],
    22835960531177527595554467607807079359172313088⟩,
  ⟨⟨⟨![4760, 6068, 6630, 14942], 9⟩, [⟨![456, 676, 786, 1682], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![456, 676, 782, 1686], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 2, 3], ![0, 7, 5, 3], ![0, 7, 6, 8], ![0, 7, 5, 6]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 53⟩], ⟨0, 66738⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩], ⟨103918, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨167, 0⟩], ⟨181422, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35608, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨57, 0⟩, ⟨4, 0⟩], ⟨43500, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨0, 2915⟩, ⟨326, 0⟩], ⟨0, 1613984⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨163, 0⟩], ⟨252638, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 220⟩, ⟨0, 3135⟩, ⟨0, 326⟩], ⟨0, 2475816⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨84, by decide⟩],
    22835960531177527595554467570913591211753209856⟩,
  ⟨⟨⟨![3966, 5392, 5726, 13716], 8⟩, [⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 676, 725, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![456, 676, 782, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 1, 4], ![0, 7, 5, 4]], [
      ⟨⟨![⟨440, 0⟩, ⟨3233, 0⟩, ⟨212, 0⟩], ⟨2539848, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨53, 0⟩], ⟨165738, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨61, 0⟩, ⟨4, 0⟩], ⟨45960, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 220⟩, ⟨2915, 0⟩, ⟨0, 106⟩], ⟨1775244, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨119778, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨90, by decide⟩],
    22835960531177527595554467552466847138043658240⟩,
  ⟨⟨⟨![3786, 5392, 5546, 14076], 8⟩, [⟨![456, 676, 725, 1743], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 3836⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨16, 0⟩], ⟨67068, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 29⟩, ⟨4, 0⟩], ⟨0, 14880⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨29, 0⟩, ⟨0, 4⟩], ⟨14880, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨4, 0⟩], ⟨0, 30224⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 20⟩, ⟨0, 20⟩], ⟨0, 52188⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨96, by decide⟩],
    22835960531177527595554467543243475101188882432⟩,
  ⟨⟨⟨![2772, 4044, 4092, 10692], 6⟩, [⟨![456, 676, 676, 1792], 1⟩, ⟨![456, 672, 676, 1796], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 3836⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨99, by decide⟩],
    22835960531177527595554467538631789082761494528⟩,
  ⟨⟨⟨![2636, 2700, 3596, 5468], 4⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨100, by decide⟩],
    22835960531177526327903867600938606729603579904⟩,
  ⟨⟨⟨![3344, 4048, 5392, 8816], 6⟩, [⟨![456, 676, 900, 1568], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![656, 676, 900, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34932⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨80832, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨103, by decide⟩],
    22835960531177526327903867453364654139927166976⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0022_checked : w150D4Packet0022.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0022_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0022) 1679616000000 2680608 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0023 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4688, 5392, 6736, 11984], 8⟩, [⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![660, 676, 786, 1478], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 2, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34932, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 62112⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨116472, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨109, by decide⟩],
    22835960531177526327903867453364654157105987584⟩,
  ⟨⟨⟨![3982, 5392, 6622, 12804], 8⟩, [⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 672, 843, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨33792, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨61, 0⟩, ⟨4, 0⟩], ⟨46416, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3156, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨3355, 0⟩, ⟨220, 0⟩], ⟨2500896, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 57⟩, ⟨0, 2⟩], ⟨0, 40104⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨115, by decide⟩],
    22835960531177526327903867379577677862469107712⟩,
  ⟨⟨⟨![2846, 4044, 4826, 9884], 6⟩, [⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 676, 786, 1682], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩, ⟨![456, 672, 843, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨4, 0⟩], ⟨0, 30648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 33792⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨118, by decide⟩],
    22835960531177526327903867342684189715050004480⟩,
  ⟨⟨⟨![4588, 4720, 6348, 9544], 7⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 2, 3], ![0, 5, 6, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 5580⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1560, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7608, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩], ⟨13692, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨121, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨123, by decide⟩],
    22835960531177525694078567486823905981251977216⟩,
  ⟨⟨⟨![4432, 5392, 7248, 11728], 8⟩, [⟨![456, 672, 900, 1572], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![456, 676, 900, 1568], 1⟩, ⟨![456, 676, 912, 1556], 1⟩, ⟨![456, 672, 912, 1560], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨50, 0⟩, ⟨0, 1⟩], ⟨32244, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨16, 0⟩], ⟨13272, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 40932⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 31128⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨3, by decide⟩],
    22835960531177525694078567339249953391575564288⟩,
  ⟨⟨⟨![3764, 4044, 5888, 7904], 6⟩, [⟨![660, 672, 1014, 1254], 1⟩, ⟨![660, 676, 1014, 1250], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 1⟩], ⟨0, 18474⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 0⟩], ⟨0, 17460⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨6, by decide⟩],
    22835960531177525377165917724914460511551160320⟩,
  ⟨⟨⟨![4816, 5392, 7704, 10888], 8⟩, [⟨![648, 672, 912, 1368], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32448⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 24696⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨43, 0⟩], ⟨106536, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨12, by decide⟩],
    22835960531177525377165917429766555607076175872⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0023_checked : w150D4Packet0023.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0023_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0023) 1679616000000 4539840 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0024 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4880, 5392, 7712, 10816], 8⟩, [⟨![660, 672, 918, 1350], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35592⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨26166, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 114090⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 24⟩, ⟨1, 0⟩], ⟨0, 15210⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨18, by decide⟩],
    22835960531177525377165917429766555332198334464⟩,
  ⟨⟨⟨![4204, 5392, 7704, 11500], 8⟩, [⟨![456, 672, 912, 1560], 1⟩, ⟨![648, 672, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![456, 676, 912, 1556], 1⟩, ⟨![456, 676, 1014, 1454], 1⟩, ⟨![456, 672, 1014, 1458], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32448⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨47, 0⟩, ⟨0, 1⟩], ⟨30216, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨15, 0⟩], ⟨0, 5496⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 15960⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27984⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨24, by decide⟩],
    22835960531177525377165917282192603017399762944⟩,
  ⟨⟨⟨![3860, 4044, 6596, 7100], 6⟩, [⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 676, 1116, 1148], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 10512⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 9396⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨27, by decide⟩],
    22835960531177525218709593286681595683168911360⟩,
  ⟨⟨⟨![5904, 6740, 10652, 12704], 10⟩, [⟨![660, 672, 1014, 1254], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩, ⟨![660, 676, 1014, 1250], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 6, 3], ![0, 9, 7, 6], ![0, 9, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32244⟩⟩, [0, 2, 3, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨25, 0⟩, ⟨1, 0⟩], ⟨18474, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨33, 0⟩], ⟨56106, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2346, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨101, 0⟩], ⟨136074, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1674, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 25⟩, ⟨2, 0⟩], ⟨0, 13452⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨60024, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨1309, 0⟩, ⟨16, 0⟩], ⟨918312, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨8, 0⟩], ⟨30756, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 9396⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 0, 0, 6, 6], [7, 0, 0, 6, 6], [0, 0, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨36, by decide⟩],
    22835960531177525218709592696385785324463259648⟩,
  ⟨⟨⟨![4028, 5392, 8492, 10888], 8⟩, [⟨![456, 672, 1104, 1368], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 676, 1100, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 25608⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨32448, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨110184, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨42, by decide⟩],
    22835960531177525218709592401237880419988275200⟩,
  ⟨⟨⟨![4072, 5392, 8520, 10816], 8⟩, [⟨![564, 672, 1014, 1350], 1⟩, ⟨![456, 672, 1116, 1356], 1⟩, ⟨![558, 672, 1014, 1356], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨34, 0⟩, ⟨51, 0⟩, ⟨36, 0⟩], ⟨89952, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨18, 0⟩], ⟨27840, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨52, 0⟩], ⟨115764, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32244⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨48, by decide⟩],
    22835960531177525218709592401237880145110433792⟩,
  ⟨⟨⟨![2912, 4044, 6260, 8384], 6⟩, [⟨![456, 672, 1014, 1458], 1⟩, ⟨![456, 676, 1014, 1454], 1⟩, ⟨![456, 676, 1100, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 672, 1104, 1368], 1⟩, ⟨![546, 672, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 25956⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨27984, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨51, by decide⟩],
    22835960531177525218709592253663927830311862272⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0024_checked : w150D4Packet0024.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0024_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0024) 1679616000000 5095488 = true := by decide +kernel

end Goldbach.DS7.Finite
