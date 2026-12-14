import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD4.Goldbach.DoubleSieve7Data150MassD4Part002

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D4Data006 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0025 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3776, 4048, 6760, 7016], 6⟩, [⟨![660, 676, 1128, 1136], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 26400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 16260⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨54, by decide⟩],
    22835960531177525139481430772417249284944101376⟩,
  ⟨⟨⟨![5060, 5392, 8968, 9380], 8⟩, [⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![660, 676, 1116, 1148], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 10740⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨228, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨18060, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 10512⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 228⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨60, by decide⟩],
    22835960531177525139481430772417249293531938816⟩,
  ⟨⟨⟨![3164, 4048, 6760, 7628], 6⟩, [⟨![456, 676, 1128, 1340], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![456, 676, 1124, 1344], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 36⟩, ⟨0, 36⟩], ⟨0, 65400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩], ⟨41064, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨63, by decide⟩],
    22835960531177525139481430182121438926238449664⟩,
  ⟨⟨⟨![5164, 6740, 11208, 12888], 10⟩, [⟨![612, 672, 1116, 1200], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![456, 676, 1124, 1344], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![456, 676, 1118, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 9, 7], ![0, 8, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨23, 0⟩, ⟨0, 13⟩], ⟨336, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨228, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23856⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 27⟩, ⟨0, 27⟩], ⟨0, 49500⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 19⟩], ⟨0, 22488⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 79⟩], ⟨0, 93300⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 26820⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 77⟩, ⟨0, 2⟩], ⟨0, 55200⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 76⟩], ⟨0, 86100⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 26⟩], ⟨0, 20892⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 47100⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨77, 0⟩, ⟨52, 0⟩], ⟨111000, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨72, by decide⟩],
    22835960531177525139481430182121438934826287104⟩,
  ⟨⟨⟨![2744, 4044, 6704, 8108], 6⟩, [⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![456, 676, 1118, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 240⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨75, by decide⟩],
    22835960531177525139481429886973533755473461248⟩,
  ⟨⟨⟨![4888, 5392, 9178, 9342], 8⟩, [⟨![660, 672, 1134, 1134], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![660, 676, 1132, 1132], 1⟩, ⟨![660, 676, 1128, 1136], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 15696⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨35, 0⟩, ⟨2, 0⟩], ⟨27108, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 10⟩], ⟨0, 10008⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨8, 0⟩, ⟨16, 0⟩], ⟨22860, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4284⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 11412⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨81, by decide⟩],
    22835960531177525099867349515285080488172126208⟩,
  ⟨⟨⟨![4072, 5392, 9312, 10024], 8⟩, [⟨![456, 672, 1128, 1344], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![456, 676, 1128, 1340], 1⟩, ⟨![456, 676, 1200, 1268], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨35, 0⟩, ⟨1, 0⟩], ⟨24192, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨35, 0⟩, ⟨0, 1⟩], ⟨21936, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10968, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 18⟩, ⟨1, 0⟩], ⟨0, 10968⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 10968⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨87, by decide⟩],
    22835960531177525099867348924989270129466474496⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0025_checked : w150D4Packet0025.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0025_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0025) 1679616000000 1821120 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0026 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2876, 4044, 7270, 7410], 6⟩, [⟨![456, 672, 1236, 1236], 1⟩, ⟨![456, 676, 1234, 1234], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![456, 676, 1200, 1268], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 7284⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨15024, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨90, by decide⟩],
    22835960531177525080060308296423185731080486912⟩,
  ⟨⟨⟨![3662, 4284, 4520, 9134], 6⟩, [⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 786, 1478], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![660, 684, 684, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 42588⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 6288⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨93, by decide⟩],
    22835960446106935865319851815750403795867140096⟩,
  ⟨⟨⟨![5498, 7094, 7387, 16021], 10⟩, [⟨![660, 676, 676, 1588], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![912, 1515, 1515, 3258], 2⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![660, 684, 684, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 2, 3], ![0, 5, 6, 7], ![0, 5, 8, 6], ![0, 5, 3, 4], ![0, 5, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨53, 0⟩], ⟨0, 38532⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨163, 0⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨383388, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2012, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨151, 0⟩], ⟨249036, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨105252, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨105252, 0⟩⟩, [2], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 105252⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨53, 0⟩, ⟨151, 0⟩], ⟨210504, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 2, 2, 3, 3], [1, 2, 2, 3, 3], [4, 4, 5, 5], [6, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨0, by decide⟩],
    22835960446106935865319851741963427501230260224⟩,
  ⟨⟨⟨![4426, 6353, 6736, 14885], 9⟩, [⟨![456, 676, 786, 1682], 1⟩, ⟨![456, 676, 782, 1686], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![456, 729, 729, 1686], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![912, 1515, 1515, 3258], 2⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 6]], [
      ⟨⟨![⟨55, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩], ⟨105270, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨5830, 0⟩, ⟨9291, 0⟩, ⟨8639, 0⟩], ⟨15729450, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨57, 0⟩, ⟨163, 0⟩], ⟨216810, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 163⟩], ⟨0, 178278⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨5, by decide⟩],
    22835960446106935865319851705069939353811156992⟩,
  ⟨⟨⟨![3347, 4834, 4989, 12030], 7⟩, [⟨![456, 676, 782, 1686], 1⟩, ⟨![456, 676, 725, 1743], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![912, 1401, 1401, 3486], 2⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![456, 729, 729, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨106, 0⟩, ⟨163, 0⟩, ⟨49, 0⟩], ⟨196842, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨163, 0⟩, ⟨49, 0⟩], ⟨170850, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨8, by decide⟩],
    22835960446106935865319851686623195280101605376⟩,
  ⟨⟨⟨![3257, 4789, 4854, 12300], 7⟩, [⟨![456, 676, 725, 1743], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![456, 684, 684, 1776], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![912, 1401, 1401, 3486], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨82, 0⟩, ⟨16, 0⟩], ⟨89376, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨41, 0⟩, ⟨8, 0⟩], ⟨37164, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨11, by decide⟩],
    22835960446106935865319851677399823243246829568⟩,
  ⟨⟨⟨![1840, 2712, 2728, 7120], 4⟩, [⟨![456, 676, 676, 1792], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![456, 684, 684, 1776], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨12, by decide⟩],
    22835960446106935865319851672788137224819441664⟩,
  ⟨⟨⟨![2544, 3048, 3504, 5304], 4⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨13, by decide⟩],
    22835960446106934597669252030242860051014352896⟩,
  ⟨⟨⟨![5066, 5862, 6986, 10886], 8⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨124332, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2236, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 880⟩, ⟨0, 912⟩, ⟨0, 1045⟩], ⟨0, 2137812⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨48, 0⟩, ⟨55, 0⟩], ⟨118248, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨18, by decide⟩],
    22835960446106934597669251735094954871661527040⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0026_checked : w150D4Packet0026.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0026_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0026) 1679616000000 53496528 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0027 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4346, 5848, 6964, 11642], 8⟩, [⟨![456, 676, 900, 1568], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![456, 786, 900, 1458], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 43872⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨80832, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨39264, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 9⟩, ⟨11, 0⟩], ⟨8832, 0⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨24, by decide⟩],
    22835960446106934597669251587521002281985114112⟩,
  ⟨⟨⟨![3458, 4276, 4936, 8930], 6⟩, [⟨![660, 676, 786, 1478], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨185424, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 116472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨27, by decide⟩],
    22835960446106934597669251587521002299163934720⟩,
  ⟨⟨⟨![2899, 4219, 4879, 9603], 6⟩, [⟨![456, 786, 786, 1572], 1⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨110, 0⟩, ⟨53, 0⟩, ⟨110, 0⟩], ⟨178278, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨110, 0⟩], ⟨152286, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨30, by decide⟩],
    22835960446106934597669251513734026004527054848⟩,
  ⟨⟨⟨![1877, 2757, 3197, 6569], 4⟩, [⟨![456, 676, 786, 1682], 1⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨31, by decide⟩],
    22835960446106934597669251476840537857107951616⟩,
  ⟨⟨⟨![3756, 4512, 5436, 7896], 6⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 9⟩], ⟨0, 9546⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨8760, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨34, by decide⟩],
    22835960446106933963843951916128159302662750208⟩,
  ⟨⟨⟨![6136, 7216, 9060, 13588], 10⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 9, 6], ![0, 8, 7, 6], ![0, 9, 2, 3], ![0, 9, 6, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨55, 0⟩], ⟨45444, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7608, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2236, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨124332, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨63, 0⟩, ⟨0, 0⟩], ⟨78888, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1336, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩], ⟨7116, 0⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 55⟩], ⟨0, 45444⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨54, 0⟩, ⟨0, 0⟩], ⟨72804, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨8760, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 48⟩, ⟨0, 55⟩], ⟨0, 118248⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨96, 0⟩, ⟨275, 0⟩], ⟨384996, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨43, by decide⟩],
    22835960446106933963843951620980254123309924352⟩,
  ⟨⟨⟨![4204, 5848, 7248, 11500], 8⟩, [⟨![456, 676, 900, 1568], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![456, 786, 900, 1458], 1⟩, ⟨![456, 786, 912, 1446], 1⟩, ⟨![456, 676, 912, 1556], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨55, 0⟩], ⟨45444, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨9, 0⟩, ⟨0, 11⟩], ⟨0, 8832⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨47, 0⟩], ⟨38904, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 10788⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 1284⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨49, by decide⟩],
    22835960446106933963843951473406301533633511424⟩,
  ⟨⟨⟨![2580, 3084, 3996, 4740], 4⟩, [⟨![660, 786, 1014, 1140], 1⟩, ⟨![660, 786, 954, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨50, by decide⟩],
    22835960446106933646931302449366619012314759168⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0027_checked : w150D4Packet0027.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0027_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0027) 1679616000000 94194960 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0028 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4356, 6066, 7800, 10578], 8⟩, [⟨![456, 786, 1014, 1344], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![456, 780, 1014, 1350], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 5, 4, 3]], [
      ⟨⟨![⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 36⟩], ⟨0, 58074⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 18⟩], ⟨0, 39822⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 37338⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 23976⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨306, 0⟩, ⟨289, 0⟩, ⟨288, 0⟩], ⟨658722, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨136, 0⟩, ⟨144, 0⟩], ⟨322680, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨56, by decide⟩],
    22835960446106933646931301859070808928486948864⟩,
  ⟨⟨⟨![6236, 7254, 9776, 12734], 10⟩, [⟨![660, 676, 1014, 1250], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![660, 786, 954, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 2], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 9, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 90906⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨126546, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨51, 0⟩, ⟨76, 0⟩], ⟨161700, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 1⟩], ⟨0, 36150⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨102, 0⟩, ⟨187, 0⟩], ⟨331170, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨22470, 0⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 21⟩, ⟨0, 11⟩], ⟨0, 32610⟩⟩, [2, 3], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2350⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35136⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 1, 2, 3, 3], [1, 1, 2, 3, 3], [4, 5, 6, 6], [5, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨63, by decide⟩],
    22835960446106933646931301859070808653609107456⟩,
  ⟨⟨⟨![6532, 8746, 11628, 16294], 12⟩, [⟨![552, 786, 912, 1350], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![456, 780, 1014, 1350], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 762, 1014, 1368], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩, ⟨![456, 786, 990, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 6, 7], ![0, 8, 9, 7], ![0, 8, 5, 7], ![0, 10, 1, 3], ![0, 10, 6, 3], ![0, 10, 6, 7], ![0, 10, 11, 9], ![0, 10, 9, 7]], [
      ⟨⟨![⟨935, 0⟩, ⟨918, 0⟩, ⟨917, 0⟩], ⟨2073972, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 8472⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 16680⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 54⟩, ⟨0, 55⟩], ⟨0, 122964⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 6⟩, ⟨0, 7⟩], ⟨0, 14964⟩⟩, [0, 1], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 884⟩, ⟨0, 867⟩, ⟨0, 883⟩], ⟨0, 1974726⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 340⟩, ⟨0, 289⟩, ⟨0, 337⟩], ⟨0, 722178⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 23976⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 90246⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 20⟩], ⟨0, 40986⟩⟩, [2, 3, 4], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 884⟩, ⟨0, 731⟩, ⟨0, 875⟩], ⟨0, 1860534⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨6642, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 7368⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 34344⟩⟩, [5, 6], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2805⟩, ⟨0, 2346⟩, ⟨0, 2365⟩], ⟨0, 5549196⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 46⟩, ⟨0, 55⟩], ⟨0, 116676⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 782⟩, ⟨0, 1100⟩], ⟨0, 2133972⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 782⟩, ⟨0, 1064⟩], ⟨0, 2101140⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨715, 0⟩, ⟨598, 0⟩, ⟨880, 0⟩], ⟨1667268, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 4], [1, 1, 1, 2, 2, 3, 3, 4, 4, 4], [5, 6, 7, 7, 8, 8, 9, 9, 9], [10, 7, 7, 8, 8, 9, 9, 9], [7, 7, 8, 8, 9, 9, 9], [11, 12, 12, 13, 13, 13], [12, 12, 13, 13, 13], [14, 15, 15, 15], [15, 15, 15], [16, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨75, by decide⟩],
    22835960446106933646931301563922903749134123008⟩,
  ⟨⟨⟨![3656, 4060, 5780, 8104], 6⟩, [⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![660, 678, 912, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 50⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79614⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35136, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨78, by decide⟩],
    22835960446106933646931301563922903474256281600⟩,
  ⟨⟨⟨![4000, 5824, 7680, 11296], 8⟩, [⟨![456, 676, 912, 1556], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 762, 1014, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 786, 990, 1368], 1⟩, ⟨![456, 786, 912, 1446], 1⟩, ⟨![456, 676, 1014, 1454], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 5, 3], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 55⟩], ⟨0, 15684⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 43⟩], ⟨0, 4740⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨39, 0⟩, ⟨0, 55⟩], ⟨0, 48876⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨43, 0⟩], ⟨0, 18516⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 39⟩, ⟨55, 0⟩], ⟨23796, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩], ⟨15684, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨83, by decide⟩],
    22835960446106933646931301416348951159457710080⟩,
  ⟨⟨⟨![2562, 3066, 4347, 4425], 4⟩, [⟨![660, 786, 1077, 1077], 1⟩, ⟨![660, 708, 1116, 1116], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨84, by decide⟩],
    22835960446106933488474980962612805969007149056⟩,
  ⟨⟨⟨![3792, 4548, 6528, 6732], 6⟩, [⟨![660, 708, 1116, 1116], 1⟩, ⟨![660, 786, 1026, 1128], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1]], [
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨33708, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨35028, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨1, by decide⟩],
    22835960446106933488474978601429564534050324480⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0028_checked : w150D4Packet0028.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0028_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0028) 1679616000000 84054024 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0029 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4908, 5994, 8634, 9264], 8⟩, [⟨![660, 786, 1026, 1128], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 6, 1, 3], ![0, 6, 7, 1], ![0, 6, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8400⟩⟩, [0, 3], [1, 2, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨16464, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩], ⟨3360, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨29232, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨19608, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1812⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨7, by decide⟩],
    22835960446106933488474977420837943816639021056⟩,
  ⟨⟨⟨![5108, 5694, 8570, 9428], 8⟩, [⟨![660, 676, 1116, 1148], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 5, 4, 3]], [
      ⟨⟨![⟨0, 34⟩, ⟨0, 255⟩, ⟨0, 275⟩], ⟨0, 501720⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 95856⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28200⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 25⟩], ⟨0, 96036⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 25⟩], ⟨0, 62376⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨255, 0⟩, ⟨125, 0⟩], ⟨334320, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨153, 0⟩, ⟨75, 0⟩], ⟨193728, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨13, by decide⟩],
    22835960446106933488474977420837943825226858496⟩,
  ⟨⟨⟨![1926, 3042, 4260, 5172], 4⟩, [⟨![456, 786, 1116, 1242], 1⟩, ⟨![456, 786, 1014, 1344], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![456, 684, 1116, 1344], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨14, by decide⟩],
    22835960446106933488474976830542133732811210752⟩,
  ⟨⟨⟨![2940, 4392, 6288, 7980], 6⟩, [⟨![456, 780, 1014, 1350], 1⟩, ⟨![456, 786, 1014, 1344], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![456, 684, 1116, 1344], 1⟩, ⟨![456, 678, 1116, 1350], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 29028⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30042⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨17, by decide⟩],
    22835960446106933488474976830542133741399048192⟩,
  ⟨⟨⟨![3168, 4512, 6492, 7428], 6⟩, [⟨![498, 786, 1116, 1200], 1⟩, ⟨![456, 786, 1116, 1242], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![456, 684, 1116, 1344], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 7⟩, ⟨10, 0⟩], ⟨14124, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 7⟩, ⟨17, 0⟩], ⟨21936, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨20, by decide⟩],
    22835960446106933488474976830542133457933369344⟩,
  ⟨⟨⟨![6834, 8402, 12728, 15236], 12⟩, [⟨![660, 676, 1014, 1250], 1⟩, ⟨![456, 678, 1116, 1350], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![456, 684, 1116, 1344], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 1, 3], ![0, 7, 6, 3], ![0, 7, 8, 1], ![0, 9, 5, 6], ![0, 9, 7, 6], ![0, 9, 10, 7], ![0, 11, 1, 4], ![0, 11, 8, 1]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 109⟩], ⟨0, 181302⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨106, 0⟩], ⟨178260, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [4, 5, 6]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨51, 0⟩, ⟨76, 0⟩], ⟨161700, 0⟩⟩, [0, 1], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 1⟩], ⟨0, 36150⟩⟩, [0, 1], [10, 11]⟩,
      ⟨⟨![⟨187, 0⟩, ⟨102, 0⟩, ⟨366, 0⟩], ⟨563496, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 30420⟩⟩, [2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨17400, 0⟩⟩, [2, 3], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 42750⟩⟩, [2, 3], [10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨969, 0⟩, ⟨26, 0⟩], ⟨715068, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 3876⟩, ⟨0, 26⟩], ⟨0, 2680200⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨26, 0⟩], ⟨94500, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 101⟩], ⟨0, 170550⟩⟩, [4, 5, 6], [10, 11]⟩,
      ⟨⟨![⟨0, 204⟩, ⟨0, 4029⟩, ⟨0, 104⟩], ⟨0, 2963700⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩], ⟨21360, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨13344, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2350⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨60024, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨1, 0⟩], ⟨0, 33462⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4], [1, 1, 2, 2, 2, 3, 3, 3, 4, 4], [5, 6, 6, 6, 7, 7, 7, 8, 8], [6, 6, 6, 7, 7, 7, 8, 8], [9, 10, 11, 11, 11, 12, 12], [13, 11, 11, 11, 12, 12], [11, 11, 11, 12, 12], [14, 15, 16, 16], [17, 16, 16], [16, 16], [18], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨32, by decide⟩],
    22835960446106933488474976830542133466521206784⟩,
  ⟨⟨⟨![3938, 5602, 8402, 10858], 8⟩, [⟨![456, 780, 1014, 1350], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![456, 678, 1116, 1350], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![456, 676, 1100, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 762, 1014, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 5, 6, 7]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 52⟩], ⟨0, 115764⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 52⟩], ⟨0, 116220⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 17⟩, ⟨0, 20⟩], ⟨0, 42660⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 2236⟩, ⟨0, 2193⟩, ⟨0, 2652⟩], ⟨0, 5419284⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 43⟩, ⟨0, 52⟩], ⟨0, 109980⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨37, by decide⟩],
    22835960446106933488474976535394228562046222336⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0029_checked : w150D4Packet0029.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0029_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0029) 1679616000000 74202000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0030 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3046, 4060, 6390, 8104], 6⟩, [⟨![560, 676, 1014, 1350], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![456, 678, 1116, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨52, 0⟩], ⟨115764, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨52, 0⟩], ⟨81288, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨40, by decide⟩],
    22835960446106933488474976535394228287168380928⟩,
  ⟨⟨⟨![1910, 2790, 4142, 5558], 4⟩, [⟨![456, 676, 1014, 1454], 1⟩, ⟨![456, 676, 1100, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 762, 1014, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨41, by decide⟩],
    22835960446106933488474976387820275972369809408⟩,
  ⟨⟨⟨![3690, 4446, 6720, 6744], 6⟩, [⟨![660, 708, 1116, 1116], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![660, 684, 1128, 1128], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 33708⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 52680⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨44, by decide⟩],
    22835960446106933409246816087165218144413351936⟩,
  ⟨⟨⟨![7208, 8596, 13468, 13928], 12⟩, [⟨![660, 676, 1128, 1136], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![660, 684, 1128, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 1, 2, 5], ![0, 6, 4, 3], ![0, 6, 7, 4], ![0, 8, 1, 5], ![0, 8, 9, 1], ![0, 10, 1, 4], ![0, 10, 7, 4], ![0, 10, 9, 1], ![0, 11, 10, 9], ![0, 11, 8, 9]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 9⟩, ⟨0, 825⟩], ⟨0, 900384⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨66096, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 26400⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨87, 0⟩, ⟨55, 0⟩], ⟨157152, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 13⟩], ⟨0, 10656⟩⟩, [0, 1, 2], [7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2464, 0⟩⟩, [0, 1, 2], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨15, 0⟩, ⟨151, 0⟩], ⟨179808, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11460, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨100572, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4284, 0⟩⟩, [3, 4], [7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6072, 0⟩⟩, [3, 4], [10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 275⟩], ⟨0, 239424⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 55⟩], ⟨0, 66096⟩⟩, [5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨132816, 0⟩⟩, [5, 6], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 15⟩, ⟨0, 25⟩], ⟨0, 36360⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨9, 0⟩, ⟨15, 0⟩], ⟨26304, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨9648, 0⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨7668, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨15600, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5], [6, 2, 2, 3, 3, 4, 4, 4, 5, 5], [2, 2, 3, 3, 4, 4, 4, 5, 5], [7, 8, 8, 9, 9, 9, 10, 10], [8, 8, 9, 9, 9, 10, 10], [11, 12, 12, 12, 13, 13], [12, 12, 12, 13, 13], [14, 15, 16, 16], [17, 16, 16], [16, 16], [18], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨56, by decide⟩],
    22835960446106933409246814906573597427002048512⟩,
  ⟨⟨⟨![3788, 4072, 6712, 7028], 6⟩, [⟨![660, 676, 1116, 1148], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨28200, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11460, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨59, by decide⟩],
    22835960446106933409246814906573597435589885952⟩,
  ⟨⟨⟨![5060, 7216, 11224, 12500], 10⟩, [⟨![456, 786, 1116, 1242], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩, ⟨![456, 684, 1116, 1344], 1⟩, ⟨![456, 676, 1124, 1344], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![456, 676, 1128, 1340], 1⟩, ⟨![456, 786, 1128, 1230], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 5, 6, 7], ![0, 5, 6, 4], ![0, 8, 4, 3], ![0, 8, 6, 4], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨17, 0⟩, ⟨24, 0⟩, ⟨330, 0⟩], ⟨394896, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨53400, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨64524, 0⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨22776, 0⟩⟩, [0, 1, 2], [3, 7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 76⟩, ⟨0, 55⟩], ⟨0, 146196⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨5, 0⟩], ⟨3096, 0⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 55⟩], ⟨0, 66096⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨216, 0⟩, ⟨1980, 0⟩], ⟨2404536, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨66096, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨56064, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [3, 2, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨68, by decide⟩],
    22835960446106933409246814316277787068296396800⟩,
  ⟨⟨⟨![4090, 5426, 8946, 10338], 8⟩, [⟨![608, 676, 1116, 1200], 1⟩, ⟨![600, 684, 1116, 1200], 1⟩, ⟨![456, 684, 1116, 1344], 1⟩, ⟨![456, 676, 1124, 1344], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![456, 678, 1116, 1350], 1⟩, ⟨![456, 676, 1118, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 6, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩], ⟨22488, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34656⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 79⟩, ⟨0, 79⟩], ⟨0, 144000⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 76⟩, ⟨0, 19⟩], ⟨0, 73188⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 76⟩, ⟨0, 76⟩], ⟨0, 136800⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨73, by decide⟩],
    22835960446106933409246814316277787076884234240⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0030_checked : w150D4Packet0030.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0030_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0030) 1679616000000 11757744 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0031 : List (ChamberPacket 3) := [
  ⟨⟨⟨![1826, 2706, 4466, 5402], 4⟩, [⟨![456, 676, 1116, 1352], 1⟩, ⟨![456, 678, 1116, 1350], 1⟩, ⟨![456, 676, 1118, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨74, by decide⟩],
    22835960446106933409246814021129881897531408384⟩,
  ⟨⟨⟨![5512, 7276, 11509, 11703], 10⟩, [⟨![660, 676, 1132, 1132], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![456, 744, 1200, 1200], 1⟩, ⟨![456, 786, 1158, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![456, 786, 1179, 1179], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩, ⟨![660, 684, 1128, 1128], 1⟩, ⟨![660, 676, 1128, 1136], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 5, 4], ![0, 6, 2, 3], ![0, 6, 3, 4], ![0, 6, 7, 4], ![0, 8, 5, 4], ![0, 8, 7, 4], ![0, 8, 9, 5]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 76⟩, ⟨0, 110⟩], ⟨0, 212196⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 53⟩, ⟨0, 70⟩], ⟨0, 138168⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨89, 0⟩, ⟨55, 0⟩], ⟨158724, 0⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 16776⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 91⟩, ⟨0, 110⟩], ⟨0, 222336⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 57072⟩⟩, [3], [6, 7, 8]⟩,
      ⟨⟨![⟨935, 0⟩, ⟨1499, 0⟩, ⟨550, 0⟩], ⟨2253024, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 55⟩], ⟨0, 63612⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨29, 0⟩, ⟨58, 0⟩], ⟨96480, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 16⟩], ⟨0, 22860⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4, 4], [5, 2, 3, 3, 4, 4, 4], [2, 3, 3, 4, 4, 4], [6, 6, 7, 7, 7], [8, 9, 9, 9], [9, 9, 9], [10, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨83, by decide⟩],
    22835960446106933369632733649441428630230073344⟩,
  ⟨⟨⟨![3886, 5806, 9270, 9838], 8⟩, [⟨![456, 676, 1128, 1340], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![456, 786, 1158, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![456, 744, 1200, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![456, 786, 1128, 1230], 1⟩, ⟨![456, 676, 1200, 1268], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 1, 5, 3], ![0, 6, 2, 3], ![0, 7, 1, 4]], [
      ⟨⟨![⟨0, 198⟩, ⟨0, 51⟩, ⟨187, 0⟩], ⟨86172, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨198, 0⟩, ⟨0, 54⟩, ⟨0, 187⟩], ⟨0, 157152⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 15396⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨17, 0⟩], ⟨0, 1200⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 10968⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 36⟩, ⟨55, 0⟩], ⟨37704, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨88, by decide⟩],
    22835960446106933369632733059145618271524421632⟩,
  ⟨⟨⟨![1892, 2772, 4834, 4902], 4⟩, [⟨![456, 676, 1234, 1234], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![456, 744, 1200, 1200], 1⟩, ⟨![456, 676, 1200, 1268], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨89, by decide⟩],
    22835960446106933349825692430579533873138434048⟩,
  ⟨⟨⟨![2580, 3510, 3570, 4740], 4⟩, [⟨![660, 900, 900, 1140], 1⟩, ⟨![660, 870, 870, 1200], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![660, 840, 900, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨90, by decide⟩],
    22835960403571638732551944687616844480748978176⟩,
  ⟨⟨⟨![5832, 8454, 8766, 12948], 10⟩, [⟨![456, 900, 900, 1344], 1⟩, ⟨![456, 897, 897, 1350], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩, ⟨![456, 894, 900, 1350], 1⟩, ⟨![660, 795, 795, 1350], 1⟩, ⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 870, 870, 1200], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![660, 840, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 1, 2, 5], ![0, 6, 2, 3], ![0, 7, 8, 9], ![0, 6, 2, 5], ![0, 6, 7, 5], ![0, 6, 7, 9]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 18⟩, ⟨18, 0⟩], ⟨0, 8664⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨34, 0⟩, ⟨0, 34⟩], ⟨1368, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩], ⟨41964, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2256, 0⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨77160, 0⟩⟩, [0, 1, 2], [5, 6, 7]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨34, 0⟩, ⟨0, 34⟩], ⟨15960, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨43, 0⟩, ⟨19, 0⟩], ⟨64464, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨39264, 0⟩⟩, [3], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32880⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨665, 0⟩, ⟨1190, 0⟩, ⟨102, 0⟩], ⟨1466040, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨69864, 0⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨95, 0⟩, ⟨170, 0⟩, ⟨476, 0⟩], ⟨624720, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4], [5, 2, 3, 4, 4, 4], [2, 3, 4, 4, 4], [6, 7, 7, 7], [8, 8, 8], [9, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨7, by decide⟩],
    22835960403571638732551944097321034122043326464⟩,
  ⟨⟨⟨![4914, 7494, 7770, 12222], 9⟩, [⟨![456, 897, 897, 1350], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![456, 888, 888, 1368], 1⟩, ⟨![456, 876, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩, ⟨![456, 894, 900, 1350], 1⟩, ⟨![660, 795, 795, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 7, 3, 4], ![0, 7, 6, 4], ![0, 5, 8, 1]], [
      ⟨⟨![⟨74, 0⟩, ⟨17, 0⟩, ⟨119, 0⟩], ⟨155736, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨31, 0⟩, ⟨37, 0⟩], ⟨77868, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7632, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨77868, 0⟩⟩, [0, 1], [6]⟩,
      ⟨⟨![⟨592, 0⟩, ⟨499, 0⟩, ⟨703, 0⟩], ⟨1348146, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨37, 0⟩], ⟨34086, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨68, 0⟩, ⟨0, 0⟩], ⟨77868, 0⟩⟩, [2, 3], [6]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨11706, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 68⟩], ⟨0, 60540⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 1, 2, 2, 3], [1, 1, 2, 2, 3], [4, 5, 5, 6], [5, 5, 6], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨14, by decide⟩],
    22835960403571638732551943802173128942690500608⟩,
  ⟨⟨⟨![3030, 4908, 5160, 8502], 6⟩, [⟨![456, 786, 786, 1572], 1⟩, ⟨![456, 786, 900, 1458], 1⟩, ⟨![456, 876, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![456, 888, 888, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 15⟩], ⟨11808, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 15⟩], ⟨3144, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨17, by decide⟩],
    22835960403571638732551943654599176353014087680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0031_checked : w150D4Packet0031.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0031_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0031) 1679616000000 73120584 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0032 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3768, 5376, 5448, 7008], 6⟩, [⟨![660, 900, 912, 1128], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![660, 900, 900, 1140], 1⟩, ⟨![660, 888, 912, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 3840⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨20, by decide⟩],
    22835960403571638098726644573502143723809538048⟩,
  ⟨⟨⟨![3840, 5244, 5436, 7080], 6⟩, [⟨![660, 840, 900, 1200], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![660, 900, 900, 1140], 1⟩, ⟨![600, 900, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 4⟩], ⟨0, 2760⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨5160, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨23, by decide⟩],
    22835960403571638098726644573502143732397375488⟩,
  ⟨⟨⟨![3156, 5376, 5448, 7620], 6⟩, [⟨![456, 900, 912, 1332], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![456, 900, 900, 1344], 1⟩, ⟨![456, 888, 912, 1344], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 22200⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨11256, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨26, by decide⟩],
    22835960403571638098726643983206333365103886336⟩,
  ⟨⟨⟨![6780, 10164, 10872, 15384], 12⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![456, 900, 900, 1344], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![456, 888, 912, 1344], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![456, 882, 912, 1350], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![660, 840, 900, 1200], 1⟩, ⟨![456, 894, 900, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 2], ![0, 5, 7, 3], ![0, 5, 8, 7], ![0, 9, 4, 2], ![0, 9, 6, 2], ![0, 10, 11, 8], ![0, 10, 8, 7], ![0, 10, 1, 3], ![0, 10, 7, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨34, 0⟩, ⟨0, 194⟩], ⟨0, 135336⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨13728, 0⟩⟩, [0, 1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩], ⟨29400, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 71550⟩⟩, [0, 1], [8, 9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 69864⟩⟩, [0, 1], [10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨19080, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 35⟩, ⟨0, 0⟩], ⟨0, 38730⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨0, 3408⟩⟩, [2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 9⟩], ⟨0, 9546⟩⟩, [2, 3, 4, 5], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15960⟩⟩, [2, 3, 4, 5], [10, 11]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 53784⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1446⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18642⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨5160, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2346⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 85704⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨17, 0⟩, ⟨81, 0⟩], ⟨92202, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34602, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 34⟩, ⟨0, 17⟩], ⟨0, 53904⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4], [1, 1, 1, 1, 2, 2, 3, 3, 4, 4], [5, 6, 7, 8, 8, 9, 9, 10, 10], [11, 12, 8, 8, 9, 9, 10, 10], [13, 8, 8, 9, 9, 10, 10], [8, 8, 9, 9, 10, 10], [14, 15, 15, 16, 16], [15, 15, 16, 16], [17, 18, 18], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨38, by decide⟩],
    22835960403571638098726643983206333373691723776⟩,
  ⟨⟨⟨![4020, 6660, 7248, 10872], 8⟩, [⟨![456, 894, 900, 1350], 1⟩, ⟨![456, 876, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 864, 912, 1368], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![456, 882, 912, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨10788, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨7200, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨12606, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨16, 0⟩, ⟨40, 0⟩], ⟨56232, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 9⟩], ⟨0, 8994⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨44, by decide⟩],
    22835960403571638098726643688058428194338897920⟩,
  ⟨⟨⟨![2904, 4884, 5436, 8376], 6⟩, [⟨![456, 786, 900, 1458], 1⟩, ⟨![456, 786, 912, 1446], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 864, 912, 1368], 1⟩, ⟨![456, 876, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 9216⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 10788⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨47, by decide⟩],
    22835960403571638098726643540484475604662484992⟩,
  ⟨⟨⟨![2550, 3510, 3966, 4374], 4⟩, [⟨![660, 900, 1014, 1026], 1⟩, ⟨![660, 900, 924, 1116], 1⟩, ⟨![660, 810, 1014, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨48, by decide⟩],
    22835960403571637781813998058219655227124023296⟩,
  ⟨⟨⟨![3768, 5208, 5892, 6732], 6⟩, [⟨![660, 900, 924, 1116], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![660, 798, 1014, 1128], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![660, 810, 1014, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨39108, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨40908, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨51, by decide⟩],
    22835960403571637781813995697036413792167198720⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0032_checked : w150D4Packet0032.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0032_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0032) 1679616000000 16413840 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0033 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4710, 7032, 7662, 9396], 8⟩, [⟨![588, 900, 912, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![660, 900, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 2, 3], ![0, 7, 5, 6], ![0, 7, 6, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨32628, 0⟩⟩, [0, 2], [1, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩], ⟨12372, 0⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨14556, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨9972, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 12⟩], ⟨0, 26244⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [0, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨56, by decide⟩],
    22835960403571637781813994516444793349633736704⟩,
  ⟨⟨⟨![2520, 3432, 3708, 4740], 4⟩, [⟨![660, 828, 912, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![600, 828, 972, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨57, by decide⟩],
    22835960403571637781813994516444793358221574144⟩,
  ⟨⟨⟨![4956, 6714, 7866, 9264], 8⟩, [⟨![660, 798, 1014, 1128], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 6, 1, 3], ![0, 6, 7, 1], ![0, 6, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8400⟩⟩, [0, 3], [1, 2, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨21936, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 5520⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨27456, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34104, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨63, by decide⟩],
    22835960403571637781813994516444793074755895296⟩,
  ⟨⟨⟨![3840, 4902, 5778, 7080], 6⟩, [⟨![660, 786, 954, 1200], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨10, 0⟩, ⟨7, 0⟩, ⟨17, 0⟩], ⟨28320, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨12480, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨66, by decide⟩],
    22835960403571637781813994516444793083343732736⟩,
  ⟨⟨⟨![5214, 8604, 9690, 12492], 10⟩, [⟨![456, 900, 912, 1332], 1⟩, ⟨![456, 786, 1014, 1344], 1⟩, ⟨![456, 888, 912, 1344], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![456, 900, 1014, 1230], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 5, 4], ![0, 6, 1, 5], ![0, 6, 7, 8], ![0, 6, 8, 5], ![0, 8, 5, 4], ![0, 9, 3, 4], ![0, 9, 8, 4], ![0, 9, 7, 8]], [
      ⟨⟨![⟨17, 0⟩, ⟨204, 0⟩, ⟨228, 0⟩], ⟨399288, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨33084, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨32628, 0⟩⟩, [0, 1, 2, 7], [3, 4, 5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩], ⟨32172, 0⟩⟩, [0, 1, 2], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨22200, 0⟩⟩, [0, 1, 2], [7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨204, 0⟩, ⟨228, 0⟩], ⟨394728, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩], ⟨30264, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨23964, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 5⟩], ⟨18492, 0⟩⟩, [3, 4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 20772⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨17, 0⟩, ⟨6, 0⟩], ⟨23508, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨9972, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨12, 0⟩], ⟨26244, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 4, 4, 4], [5, 2, 2, 2, 3, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4], [6, 7, 8, 9, 9, 9], [10, 8, 9, 9, 9], [8, 9, 9, 9], [11, 11, 11], [12, 2], [13], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨76, by decide⟩],
    22835960403571637781813993926148982990928084992⟩,
  ⟨⟨⟨![5454, 8244, 9480, 12822], 10⟩, [⟨![552, 786, 912, 1350], 1⟩, ⟨![456, 786, 1014, 1344], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![456, 888, 912, 1344], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![456, 882, 912, 1350], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 1, 5, 4], ![0, 6, 4, 3], ![0, 7, 2, 3], ![0, 7, 6, 3], ![0, 8, 1, 5], ![0, 8, 9, 1]], [
      ⟨⟨![⟨0, 119⟩, ⟨296, 0⟩, ⟨0, 112⟩], ⟨64824, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨18, 0⟩, ⟨0, 16⟩], ⟨0, 9828⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 4200⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 18⟩, ⟨0, 1⟩], ⟨0, 5676⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 36552⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 16⟩], ⟨0, 17688⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 18⟩, ⟨7, 0⟩], ⟨0, 3900⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 49800⟩⟩, [3], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨10, 0⟩, ⟨0, 7⟩], ⟨1476, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 16680⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 37338⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4], [5, 2, 3, 3, 4, 4], [2, 3, 3, 4, 4], [6, 6, 7, 7], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨84, by decide⟩],
    22835960403571637781813993926148982999515922432⟩,
  ⟨⟨⟨![2316, 3228, 4014, 4842], 4⟩, [⟨![558, 828, 1014, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![600, 828, 972, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨85, by decide⟩],
    22835960403571637781813993926148982716050243584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0033_checked : w150D4Packet0033.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0033_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0033) 1679616000000 71370720 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0034 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3738, 4800, 5778, 7284], 6⟩, [⟨![660, 786, 954, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![660, 828, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 10⟩, ⟨0, 7⟩, ⟨0, 17⟩], ⟨0, 28320⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨12480, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨88, by decide⟩],
    22835960403571637781813993926148982724638081024⟩,
  ⟨⟨⟨![2910, 4890, 5646, 8154], 6⟩, [⟨![552, 786, 912, 1350], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 864, 912, 1368], 1⟩, ⟨![456, 786, 990, 1368], 1⟩, ⟨![456, 882, 912, 1350], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨34344, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩], ⟨31986, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨2, by decide⟩],
    22835960403571637781813993631001077820163096576⟩,
  ⟨⟨⟨![1902, 3222, 3726, 5550], 4⟩, [⟨![456, 786, 912, 1446], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 864, 912, 1368], 1⟩, ⟨![456, 786, 990, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨3, by decide⟩],
    22835960403571637781813993483427125230486683648⟩,
  ⟨⟨⟨![4920, 6768, 8409, 8703], 8⟩, [⟨![660, 786, 1077, 1077], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![660, 810, 1014, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩, ⟨![660, 900, 1014, 1026], 1⟩, ⟨![660, 900, 1020, 1020], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 1, 5, 3], ![0, 6, 2, 3], ![0, 7, 5, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 8⟩], ⟨0, 27762⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨36, 0⟩, ⟨38, 0⟩], ⟨81762, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨8, 0⟩], ⟨38982, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨51, 0⟩, ⟨38, 0⟩], ⟨106092, 0⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨51, 0⟩, ⟨38, 0⟩], ⟨93552, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨38, 0⟩], ⟨57432, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 42780⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 3, 3], [4, 2, 3, 3], [2, 3, 3], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨9, by decide⟩],
    22835960403571637623357673029690980040036122624⟩,
  ⟨⟨⟨![5844, 8352, 10584, 11220], 10⟩, [⟨![582, 786, 1116, 1116], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![660, 786, 1026, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![660, 798, 1014, 1128], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩, ⟨![660, 810, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 2, 4], ![0, 6, 1, 5], ![0, 6, 7, 5], ![0, 8, 2, 4], ![0, 8, 9, 4], ![0, 9, 4, 5], ![0, 9, 7, 5]], [
      ⟨⟨![⟨323, 0⟩, ⟨357, 0⟩, ⟨285, 0⟩], ⟨786648, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨285, 0⟩, ⟨315, 0⟩, ⟨247, 0⟩], ⟨689112, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨21, 0⟩, ⟨19, 0⟩], ⟨48768, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33456, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [0, 1, 2, 3], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 17⟩], ⟨0, 46536⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨840, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34566⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3270, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 24402⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨255, 0⟩, ⟨289, 0⟩, ⟨263, 0⟩], ⟨669072, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4], [5, 2, 2, 3, 3, 4, 4], [2, 2, 3, 3, 4, 4], [4, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨18, by decide⟩],
    22835960403571637623357670668507738605079298048⟩,
  ⟨⟨⟨![2970, 5256, 6318, 7056], 6⟩, [⟨![456, 900, 1044, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨20028, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 20772⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨21, by decide⟩],
    22835960403571637623357669487916118162545836032⟩,
  ⟨⟨⟨![5676, 8184, 10560, 11580], 10⟩, [⟨![660, 786, 1014, 1140], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![660, 786, 1026, 1128], 1⟩, ⟨![660, 798, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 2], ![0, 7, 1, 2], ![0, 7, 6, 2], ![0, 8, 1, 4], ![0, 8, 7, 1], ![0, 8, 9, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨17, 0⟩, ⟨0, 5⟩], ⟨12912, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 7⟩], ⟨0, 25080⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨45168, 0⟩⟩, [0, 1], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨7, 0⟩], ⟨0, 6264⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨27, 0⟩], ⟨51960, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2460, 0⟩⟩, [2, 3], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 119⟩, ⟨0, 323⟩, ⟨0, 105⟩], ⟨0, 438888⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39792, 0⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 39264⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨25902, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1446, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 6], [5, 5, 6, 6, 6], [7, 8, 8, 8], [8, 8, 8], [9, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨30, by decide⟩],
    22835960403571637623357669487916117887667994624⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0034_checked : w150D4Packet0034.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0034_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0034) 1679616000000 55934712 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0035 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3882, 6714, 8346, 9858], 8⟩, [⟨![456, 786, 1014, 1344], 1⟩, ⟨![456, 786, 1116, 1242], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![456, 900, 1044, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![456, 900, 1014, 1230], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 5, 6]], [
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10170, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨0, 7⟩], ⟨3072, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨17, 0⟩, ⟨0, 19⟩], ⟨0, 14568⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 85⟩, ⟨323, 0⟩], ⟨276672, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨5, 0⟩, ⟨0, 19⟩], ⟨0, 24000⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨35, by decide⟩],
    22835960403571637623357668897620307803840184320⟩,
  ⟨⟨⟨![3126, 4800, 6390, 7284], 6⟩, [⟨![600, 786, 1014, 1200], 1⟩, ⟨![456, 786, 1116, 1242], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 24⟩], ⟨0, 47898⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨34536, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨38, by decide⟩],
    22835960403571637623357668897620307528962342912⟩,
  ⟨⟨⟨![3546, 5946, 7842, 7866], 7⟩, [⟨![456, 900, 1122, 1122], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![456, 888, 1128, 1128], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 1, 3], ![0, 5, 6, 1]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 23964⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩], ⟨46182, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 19⟩], ⟨0, 20418⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨27564, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨43, by decide⟩],
    22835960403571637544129508154243392215442325504⟩,
  ⟨⟨⟨![3936, 6576, 8976, 9312], 8⟩, [⟨![456, 900, 1116, 1128], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![456, 888, 1128, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 4668⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨19, 0⟩], ⟨36168, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨9168, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨0, 95⟩], ⟨0, 91056⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨23004, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨17832, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨49, by decide⟩],
    22835960403571637544129506973651771498031022080⟩,
  ⟨⟨⟨![2808, 4788, 6732, 7272], 6⟩, [⟨![456, 786, 1116, 1242], 1⟩, ⟨![456, 786, 1128, 1230], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩], ⟨0, 3096⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨4668, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨52, by decide⟩],
    22835960403571637544129506383355961139325370368⟩,
  ⟨⟨⟨![2868, 4848, 6849, 7035], 6⟩, [⟨![456, 786, 1179, 1179], 1⟩, ⟨![456, 786, 1158, 1200], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![456, 888, 1128, 1128], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩], ⟨32904, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨5, 0⟩, ⟨10, 0⟩], ⟨23472, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨55, by decide⟩],
    22835960403571637504515425716519602701259046912⟩,
  ⟨⟨⟨![1854, 3174, 4542, 4830], 4⟩, [⟨![456, 786, 1128, 1230], 1⟩, ⟨![456, 786, 1158, 1200], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨56, by decide⟩],
    22835960403571637504515425126223792342553395200⟩,
  ⟨⟨⟨![2628, 3630, 3642, 4500], 4⟩, [⟨![660, 912, 912, 1116], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![660, 906, 906, 1128], 1⟩, ⟨![648, 912, 912, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨57, by decide⟩],
    22835960382303990166167991787632851476735328256⟩,
  ⟨⟨⟨![4392, 6330, 6354, 8124], 7⟩, [⟨![660, 900, 900, 1140], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![648, 912, 912, 1128], 1⟩, ⟨![660, 906, 906, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 2], ![0, 4, 2, 3], ![0, 4, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨6960, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2460, 0⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 6960⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1560, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨61, by decide⟩],
    22835960382303990166167990607041230759324024832⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0035_checked : w150D4Packet0035.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0035_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0035) 1679616000000 23491944 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0036 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3132, 5424, 5448, 7596], 6⟩, [⟨![456, 900, 900, 1344], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![456, 912, 912, 1320], 1⟩, ⟨![456, 900, 912, 1332], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨11, 0⟩], ⟨8544, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨0, 456⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨64, by decide⟩],
    22835960382303990166167990016745420400618373120⟩,
  ⟨⟨⟨![3768, 5436, 5892, 6504], 6⟩, [⟨![660, 912, 1014, 1014], 1⟩, ⟨![660, 900, 1014, 1026], 1⟩, ⟨![660, 900, 924, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![660, 912, 912, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨10332, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 12360⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨67, by decide⟩],
    22835960382303989849255344091758742262638510080⟩,
  ⟨⟨⟨![3630, 5448, 5778, 6744], 6⟩, [⟨![648, 912, 912, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![660, 912, 912, 1116], 1⟩, ⟨![660, 900, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨24696, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 17328⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨70, by decide⟩],
    22835960382303989849255341730575501102559526912⟩,
  ⟨⟨⟨![3666, 5424, 5790, 6720], 6⟩, [⟨![660, 900, 924, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![660, 912, 912, 1116], 1⟩, ⟨![660, 900, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 25608⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40908⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨73, by decide⟩],
    22835960382303989849255341730575500827681685504⟩,
  ⟨⟨⟨![4536, 7248, 7704, 9312], 8⟩, [⟨![660, 900, 912, 1128], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![648, 912, 912, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 3, 4], ![0, 7, 6, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨119, 0⟩, ⟨29, 0⟩], ⟨144768, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨7872, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨29, 0⟩], ⟨52968, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 29⟩], ⟨0, 52968⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 13476⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨79, by decide⟩],
    22835960382303989849255340549983880385148223488⟩,
  ⟨⟨⟨![3948, 7248, 7704, 9900], 8⟩, [⟨![456, 912, 912, 1320], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![456, 900, 1014, 1230], 1⟩, ⟨![456, 912, 1014, 1218], 1⟩, ⟨![456, 900, 912, 1332], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨17328, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨3, 0⟩], ⟨0, 20520⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 11⟩, ⟨0, 1⟩], ⟨0, 11400⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨51, 0⟩, ⟨6, 0⟩], ⟨36480, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 17328⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨0, 3192⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨85, by decide⟩],
    22835960382303989849255339959688070026442571776⟩,
  ⟨⟨⟨![4032, 6336, 7308, 7524], 7⟩, [⟨![660, 900, 1020, 1020], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩, ⟨![660, 912, 1014, 1014], 1⟩, ⟨![660, 900, 1014, 1026], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 2, 3], ![0, 5, 6, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 137⟩, ⟨15, 0⟩], ⟨0, 108660⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨9780, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 13740⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 42780⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨90, by decide⟩],
    22835960382303989690799019063230067075550609408⟩,
  ⟨⟨⟨![3030, 5448, 6378, 6744], 6⟩, [⟨![456, 912, 1104, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨25608, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 16416⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨93, by decide⟩],
    22835960382303989690799016702046825915471626240⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0036_checked : w150D4Packet0036.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0036_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0036) 1679616000000 11827296 = true := by decide +kernel

end Goldbach.DS7.Finite
