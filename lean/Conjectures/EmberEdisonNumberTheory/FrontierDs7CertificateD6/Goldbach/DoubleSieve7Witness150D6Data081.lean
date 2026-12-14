import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data039

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data081 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0424 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5106, 5122, 6070, 6134, 6776, 6792], 10⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨89160, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719201030233328395026652374149868014015703154688⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0424_fast : w150D6Packet0424.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0424_checked : w150D6Packet0424.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0424_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0424_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0424) 32651735040000000000000 858931200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0425 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5636, 5652, 6660, 6676, 7452, 7524], 11⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5]], [
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 49⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 37116⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 89568⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 146484⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 2, 3], [4, 1, 2, 3], [1, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719959255570078433519707063086150580126412177408⟩,
  ⟨⟨⟨![3340, 3348, 3360, 3368, 4064, 4120], 6⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719959429794649648003093039480496018879695290368⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0425_fast : w150D6Packet0425.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0425_checked : w150D6Packet0425.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0425_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0425_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0425) 32651735040000000000000 903168000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0426 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3336, 3368, 3376, 3384, 4064, 4072], 6⟩, [⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312486046539920159961796452956402820664912117885829120⟩,
  ⟨⟨⟨![3344, 3360, 3368, 3384, 4064, 4080], 6⟩, [⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488969543194821767632860287382627003283296160317440⟩,
  ⟨⟨⟨![3348, 3356, 3364, 3396, 4064, 4072], 6⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488968829570975414653078214564670807210915056844800⟩,
  ⟨⟨⟨![3348, 3356, 3368, 3376, 4064, 4088], 6⟩, [⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488969587796312164691571269253607089777025765867520⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0426_fast : w150D6Packet0426.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0426_checked : w150D6Packet0426.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0426_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0426_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0426) 32651735040000000000000 25804800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0427 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3348, 3356, 3360, 3368, 4064, 4104], 6⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488969587970536735906054655230001435215779048980480⟩,
  ⟨⟨⟨![2770, 3093, 3195, 3246, 4546, 4750], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097082823110347882081155754614222918520299057624121344⟩,
  ⟨⟨⟨![2821, 3042, 3144, 3195, 4648, 4750], 6⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504024369833403225238848585279887327937573314134802432⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0427_fast : w150D6Packet0427.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0427_checked : w150D6Packet0427.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0427_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0427_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0427) 32651735040000000000000 138013786800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0428 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3733, 4039, 4141, 4549, 5914, 6424], 8⟩, [⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 1, 6, 7, 3, 5], ![0, 1, 6, 2, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085746113622543886992161945202724858670235898609664⟩,
  ⟨⟨⟨![3328, 3481, 3583, 3889, 5281, 5638], 7⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3828, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292836677887044684992610867134275944492409290752⟩,
  ⟨⟨⟨![2787, 2889, 2991, 3603, 4512, 4818], 6⟩, [⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085745399998697534012379872384768662597854795137024⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0428_fast : w150D6Packet0428.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0428_checked : w150D6Packet0428.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0428_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0428_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0428) 32651735040000000000000 2691196957800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0429 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2838, 2889, 2991, 3501, 4563, 4818], 6⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292123054040691705210538049178079872111305818112⟩,
  ⟨⟨⟨![4291, 4495, 4750, 5005, 6547, 7312], 9⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1014, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085746158224034284050872927073704945163965504159744⟩,
  ⟨⟨⟨![4342, 4444, 4699, 4954, 6649, 7312], 9⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1014, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292881279377441743703592738114362438222014840832⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0429_fast : w150D6Packet0429.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0429_checked : w150D6Packet0429.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0429_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0429_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0429) 32651735040000000000000 3829780286100 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0430 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2821, 2974, 3110, 3535, 4342, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020998544737053363906871294572174110506012666494976⟩,
  ⟨⟨⟨![2821, 2872, 3008, 3637, 4444, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020997831113207010927089221754217914433631563022336⟩,
  ⟨⟨⟨![4342, 4444, 4784, 5107, 6445, 7278], 9⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020998589338543760965582276443154196999742272045056⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0430_fast : w150D6Packet0430.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0430_checked : w150D6Packet0430.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0430_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0430_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0430) 32651735040000000000000 2794704533100 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0431 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6707, 7081, 7336, 7795, 9859, 11622], 14⟩, [⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 3], ![0, 9, 2, 3, 4, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 3, 4], ![0, 9, 6, 7, 8, 3], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 7, 3, 4], ![0, 9, 10, 7, 8, 3], ![0, 9, 10, 11, 2, 3], ![0, 9, 10, 11, 8, 3], ![0, 9, 10, 11, 2, 12]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 149802⟩⟩, [0], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [2, 6, 9], [3, 7, 10]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 110⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩], ⟨0, 17508⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 110⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 102⟩], ⟨0, 40224⟩⟩, [4], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 8484⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨7572, 0⟩⟩, [8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 102⟩], ⟨0, 40224⟩⟩, [8], [11, 12, 13]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 8484⟩⟩, [9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 13408⟩⟩, [11], [13]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 2828⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 2, 7, 7, 7, 7, 7, 7], [4, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [8, 8, 9, 9, 9], [4, 10, 10, 10], [10, 10, 10], [8, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085746158398258855265356313050099290602718787272704⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0431_fast : w150D6Packet0431.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0431_checked : w150D6Packet0431.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0431_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0431_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0431) 32651735040000000000000 3787159519800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0432 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6809, 6979, 7234, 7693, 9961, 11724], 14⟩, [⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 3], ![0, 1, 6, 7, 3, 4], ![0, 9, 2, 3, 4, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 8, 3], ![0, 9, 6, 7, 3, 4], ![0, 9, 10, 11, 2, 3], ![0, 9, 10, 11, 8, 3], ![0, 9, 10, 11, 2, 12], ![0, 9, 10, 7, 8, 3], ![0, 9, 10, 7, 3, 4], ![0, 9, 10, 2, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨29406, 0⟩⟩, [0], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨81120, 0⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [2, 6, 11], [3, 7, 12]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 224⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨51, 0⟩], ⟨0, 196716⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 47⟩, ⟨118, 0⟩, ⟨118, 0⟩, ⟨0, 102⟩], ⟨58812, 0⟩⟩, [4], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨53, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨81120, 0⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨51, 0⟩], ⟨0, 85176⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 34⟩], ⟨19604, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 55⟩, ⟨0, 59⟩, ⟨51, 0⟩], ⟨0, 81120⟩⟩, [8, 9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 8⟩, ⟨0, 118⟩, ⟨102, 0⟩], ⟨0, 58812⟩⟩, [8, 9, 10], [13]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 17⟩], ⟨27040, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨85176, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 2, 7, 7, 7, 7, 7, 7], [4, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [8, 9, 10, 10, 11], [12, 10, 10, 11], [10, 10, 11], [4, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292881453602012958186978714508707876975297953792⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0432_fast : w150D6Packet0432.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0432_checked : w150D6Packet0432.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0432_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0432_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0432) 32651735040000000000000 2997660563100 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0433 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6319, 6523, 6880, 7339, 9039, 10700], 13⟩, [⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 4], ![0, 8, 2, 3, 4, 5], ![0, 8, 3, 6, 4, 5], ![0, 8, 3, 6, 7, 4], ![0, 8, 9, 2, 3, 4], ![0, 8, 9, 10, 2, 3], ![0, 8, 9, 10, 2, 11], ![0, 8, 9, 3, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 51⟩], ⟨0, 156090⟩⟩, [0], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 51⟩], ⟨0, 104376⟩⟩, [1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩], ⟨100320, 0⟩⟩, [3, 6], [4, 5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 59⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 69630⟩⟩, [3], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 59⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 139260⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46420⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨57, 0⟩, ⟨57, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5], [2, 6, 6, 6, 6], [6, 6, 6, 6], [7, 7, 4], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020998589512768332180065662419548542438495555158016⟩,
  ⟨⟨⟨![2872, 3025, 3059, 3586, 4240, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620910051479454072464733151182508408370718834688⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0433_fast : w150D6Packet0433.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0433_checked : w150D6Packet0433.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0433_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0433_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0433) 32651735040000000000000 1926052724700 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0434 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2872, 2923, 2957, 3688, 4342, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620196427633101092682660333226312335989615362048⟩,
  ⟨⟨⟨![2923, 3025, 3110, 3535, 4189, 4818], 6⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620954652969851131175715022162594902100324384768⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0434_fast : w150D6Packet0434.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0434_checked : w150D6Packet0434.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0434_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0434_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0434) 32651735040000000000000 414030301200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0435 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6918, 7200, 7341, 8070, 9597, 11274], 14⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 1, 2], ![0, 6, 7, 8, 9, 2], ![0, 6, 7, 8, 10, 9], ![0, 6, 11, 7, 1, 2], ![0, 6, 11, 7, 9, 2], ![0, 6, 11, 12, 9, 2], ![0, 13, 7, 8, 1, 2], ![0, 13, 7, 8, 9, 2], ![0, 13, 7, 8, 10, 9], ![0, 13, 1, 2, 4, 5], ![0, 13, 8, 1, 2, 5]], [
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 111576⟩⟩, [0], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨109038, 0⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 147768⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨109038, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 47⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 139260⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨49, 0⟩, ⟨57, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨47, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨139260, 0⟩⟩, [7, 8, 9], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46420⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 51⟩], ⟨0, 100320⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [5, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4], [6, 7, 4, 4, 4, 4, 4], [7, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [8, 8, 9, 10], [11, 9, 10], [9, 10], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0754 w150MassD6Chunk0754_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620954827194422345659100998556940340853607497728⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0435_fast : w150D6Packet0435.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0435_checked : w150D6Packet0435.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0435_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0435_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0435) 32651735040000000000000 928038108600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0436 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6525, 6901, 7089, 7163, 8846, 10276], 13⟩, [⟨![1069, 1069, 1069, 1069, 1352, 1572], 2⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 2, 9, 3], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 5], ![0, 10, 1, 8, 9, 3], ![0, 10, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 109038⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨0, 0⟩], ⟨218076, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨143514, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨109038, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 86⟩, ⟨0, 157⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 287028⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨86, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨0, 0⟩], ⟨218076, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 55⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0755 w150MassD6Chunk0755_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320828181813550941093496954201055439514677249814892921797220577721712640⟩,
  ⟨⟨⟨![2787, 3025, 3127, 3178, 4682, 4801], 6⟩, [⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822882831500950964975687535759038334046558216985247744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0436_fast : w150D6Packet0436.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0436_checked : w150D6Packet0436.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0436_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0436_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0436) 32651735040000000000000 134242200000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0437 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3243, 3413, 3515, 3872, 5366, 5791], 7⟩, [⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 228⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885754504225626781523943090018140384929395259736064⟩,
  ⟨⟨⟨![2787, 2838, 2940, 3501, 4614, 4920], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885753790601780428544161017200184188857014156263424⟩,
  ⟨⟨⟨![3699, 3818, 4073, 4379, 6050, 6781], 8⟩, [⟨![456, 456, 507, 507, 786, 888], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 2, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0756 w150MassD6Chunk0756_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885754548827117178582654071889120471423124865286144⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0437_fast : w150D6Packet0437.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0437_checked : w150D6Packet0437.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0437_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0437_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0437) 32651735040000000000000 4968363614400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0438Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10229, 10646, 11046, 11846, 15954, 19479], 22⟩, [⟨![456, 456, 456, 656, 676, 900], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 507, 507, 786, 888], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩, ⟨![506, 506, 506, 506, 676, 900], 1⟩, ⟨![1368, 1568, 1568, 1568, 2028, 2700], 3⟩, ⟨![456, 456, 556, 556, 676, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 5], ![0, 2, 9, 3, 4, 5], ![0, 2, 9, 10, 4, 5], ![0, 2, 9, 10, 11, 5], ![0, 12, 2, 9, 10, 11], ![0, 12, 13, 2, 10, 11], ![0, 12, 13, 14, 2, 11], ![0, 12, 13, 14, 15, 11], ![0, 16, 6, 2, 4, 5], ![0, 16, 6, 7, 2, 5], ![0, 16, 6, 7, 8, 5], ![0, 16, 2, 10, 4, 5], ![0, 16, 2, 10, 11, 5], ![0, 16, 17, 6, 4, 5], ![0, 16, 17, 6, 8, 5], ![0, 16, 17, 10, 4, 5], ![0, 16, 17, 10, 11, 5], ![0, 16, 17, 18, 6, 4], ![0, 16, 17, 18, 10, 4], ![0, 16, 17, 18, 13, 10], ![0, 16, 17, 13, 10, 11], ![0, 16, 17, 13, 15, 11], ![0, 16, 13, 2, 10, 11], ![0, 16, 13, 14, 2, 11], ![0, 16, 13, 14, 15, 11]], [
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨15684, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 4284⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [0, 1, 2, 3, 11, 12, 13, 16, 17, 20], [7, 8, 9, 10, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 101400⟩⟩, [0, 1, 2, 3], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨15684, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11492⟩⟩, [2, 12], [3, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 49⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 94284⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 94284⟩⟩, [4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩], ⟨0, 90000⟩⟩, [4, 5, 6], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 94284⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩], ⟨0, 15720⟩⟩, [7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [9, 26], [10, 27]⟩,
      ⟨⟨![⟨2856, 0⟩, ⟨2864, 0⟩, ⟨2695, 0⟩, ⟨2805, 0⟩, ⟨0, 102⟩], ⟨5608368, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 56⟩, ⟨0, 53⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [11, 12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 103224⟩⟩, [11, 12, 13], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨56, 0⟩, ⟨0, 165⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 112⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩], ⟨0, 141072⟩⟩, [14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 165⟩, ⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 109968⟩⟩, [14, 15], [25, 26, 27]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨1007, 0⟩, ⟨931, 0⟩, ⟨969, 0⟩, ⟨0, 51⟩], ⟨1926780, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 59⟩, ⟨0, 55⟩, ⟨0, 57⟩, ⟨3, 0⟩], ⟨0, 113340⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 103224⟩⟩, [16, 17], [20, 21, 22]⟩,
      ⟨⟨![⟨44, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩], ⟨35784, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨59, 0⟩, ⟨0, 173⟩, ⟨0, 57⟩, ⟨3, 0⟩], ⟨0, 113340⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 59⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩], ⟨0, 141072⟩⟩, [18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 220⟩, ⟨0, 110⟩, ⟨0, 47⟩], ⟨0, 254412⟩⟩, [18, 19], [23, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 3372⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨33, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩], ⟨35784, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 144444⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨44, 0⟩, ⟨0, 264⟩, ⟨0, 110⟩, ⟨0, 47⟩], ⟨0, 254412⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨88, 0⟩, ⟨0, 583⟩, ⟨0, 165⟩, ⟨6, 0⟩], ⟨0, 329904⟩⟩, [25], [26, 27]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 2, 2], [5, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 2, 2], [15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 2, 2], [17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19], [18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19], [20, 21, 21, 22, 22, 22, 2, 2, 23, 23, 23], [21, 21, 22, 22, 22, 2, 2, 23, 23, 23], [24, 25, 25, 25, 26, 26, 23, 23, 23], [25, 25, 25, 26, 26, 23, 23, 23], [27, 2, 28, 28, 23, 23, 23], [29, 28, 28, 23, 23, 23], [28, 28, 23, 23, 23], [30, 23, 23, 23], [23, 23, 23], [31, 31], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0757 w150MassD6Chunk0757_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0758 w150MassD6Chunk0758_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0759 w150MassD6Chunk0759_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0760 w150MassD6Chunk0760_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0761 w150MassD6Chunk0761_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488998822885754549001341749797137457865514816861878148399104⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_misc : w150D6Packet0438Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_vertices01 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_vertices02 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_vertices03 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_vertices04 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_vertices05 : sliceAll w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_vertices_all : sliceLedger w150D6Packet0438Packet.geometry.vertices (fastVertexTest w150D6Packet0438Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_vertices01, w150D6Packet0438_vertices02, w150D6Packet0438_vertices03, w150D6Packet0438_vertices04, w150D6Packet0438_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_vertices_all_standard : sliceLedger w150D6Packet0438Packet.geometry.vertices (w150D6Packet0438Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0438_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes01 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes02 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes03 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes04 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes05 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes06 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes07 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes08 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes09 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes10 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes11 : sliceAll w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 30 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_planes_all : sliceLedger w150D6Packet0438Packet.geometry.planes (fun G => G.check w150D6Packet0438Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_planes01, w150D6Packet0438_planes02, w150D6Packet0438_planes03, w150D6Packet0438_planes04, w150D6Packet0438_planes05, w150D6Packet0438_planes06, w150D6Packet0438_planes07, w150D6Packet0438_planes08, w150D6Packet0438_planes09, w150D6Packet0438_planes10, w150D6Packet0438_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs01 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs02 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs03 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs04 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs05 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs06 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs07 : sliceAll (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_pairs_all : sliceLedger (List.range w150D6Packet0438Packet.geometry.faces.length) w150D6Packet0438Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_pairs01, w150D6Packet0438_pairs02, w150D6Packet0438_pairs03, w150D6Packet0438_pairs04, w150D6Packet0438_pairs05, w150D6Packet0438_pairs06, w150D6Packet0438_pairs07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes01 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes02 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes03 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes04 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes05 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes06 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes07 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes08 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes09 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes10 : sliceAll (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volumes_all : sliceLedger (List.finRange w150D6Packet0438Packet.masses.length) (w150D6Packet0438Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0438_volumes01, w150D6Packet0438_volumes02, w150D6Packet0438_volumes03, w150D6Packet0438_volumes04, w150D6Packet0438_volumes05, w150D6Packet0438_volumes06, w150D6Packet0438_volumes07, w150D6Packet0438_volumes08, w150D6Packet0438_volumes09, w150D6Packet0438_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0438 : List (ChamberPacket 5) := [w150D6Packet0438Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_checked : w150D6Packet0438.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0438_misc w150D6Packet0438_vertices_all_standard w150D6Packet0438_planes_all w150D6Packet0438_pairs_all w150D6Packet0438_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0438_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0438) 32651735040000000000000 6933478850400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0439 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2770, 2923, 3161, 3637, 4291, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949076340401356625177570474394550160243669984083968⟩,
  ⟨⟨⟨![2770, 2821, 3059, 3739, 4393, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949075626777510272197788401576593964171288880611328⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0439_fast : w150D6Packet0439.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0439_checked : w150D6Packet0439.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0439_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0439_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0439) 32651735040000000000000 1656121204800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0440 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7021, 7315, 8231, 8895, 10332, 12206], 15⟩, [⟨![456, 456, 613, 613, 676, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 7, 1, 2, 3], ![0, 6, 8, 9, 10, 11], ![0, 6, 8, 9, 2, 3], ![0, 6, 8, 9, 10, 2], ![0, 6, 8, 7, 2, 3], ![0, 12, 2, 3, 4, 5], ![0, 12, 6, 2, 3, 5], ![0, 12, 13, 6, 10, 2], ![0, 12, 13, 6, 10, 11], ![0, 12, 13, 14, 6, 11], ![0, 12, 6, 9, 2, 3], ![0, 12, 6, 9, 10, 2], ![0, 12, 6, 9, 10, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 157⟩], ⟨0, 282600⟩⟩, [0], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩], ⟨1860, 0⟩⟩, [0], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 42084⟩⟩, [1, 2, 8], [3, 4, 5, 6, 12, 13, 14]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨47, 0⟩, ⟨157, 0⟩, ⟨0, 0⟩], ⟨225372, 0⟩⟩, [1, 2], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨47, 0⟩, ⟨149, 0⟩, ⟨47, 0⟩], ⟨244944, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 17004⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨1860, 0⟩⟩, [7], [9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 18828⟩⟩, [7], [12, 13, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨112686, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [9, 12, 13], [10, 14]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩], ⟨244944, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 47⟩], ⟨0, 244944⟩⟩, [9, 10, 11], [12, 13, 14]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 7, 7, 7, 7, 7, 7, 7, 7], [9, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7], [10, 11, 11, 11, 12, 12, 12], [13, 13, 13, 4, 4, 4], [14, 15, 16, 16, 16], [15, 16, 16, 16], [16, 16, 16], [8, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949076385002847022236281456265530246737399589634048⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0440_fast : w150D6Packet0440.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0440_checked : w150D6Packet0440.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0440_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0440_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0440) 32651735040000000000000 5939324492400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0441 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5623, 5925, 6410, 7014, 8144, 10084], 12⟩, [⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 4, 8, 5], ![0, 9, 1, 2, 4, 6], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 4, 8, 5], ![0, 9, 10, 11, 2, 5], ![0, 9, 10, 1, 2, 5], ![0, 9, 10, 1, 8, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 85512⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩], ⟨0, 85512⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨51, 0⟩], ⟨85512, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨51036, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 1, 5, 5, 5], [1, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949076385177071593450764842241924592176152872747008⟩,
  ⟨⟨⟨![2821, 2974, 3110, 3688, 4189, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373698705715782715343163912973558558146028036423680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0441_fast : w150D6Packet0441.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0441_checked : w150D6Packet0441.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0441_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0441_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0441) 32651735040000000000000 560968131600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0442 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2821, 2872, 3008, 3790, 4291, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373697992091936362363381840155602362073646932951040⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0442_fast : w150D6Packet0442.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0442_checked : w150D6Packet0442.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0442_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0442_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0442) 32651735040000000000000 414030301200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0443 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7182, 7562, 8078, 8954, 10222, 12002], 15⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 7, 6, 8, 9, 1], ![0, 7, 6, 8, 9, 10], ![0, 7, 6, 8, 11, 10], ![0, 7, 12, 6, 11, 10], ![0, 6, 13, 14, 9, 10], ![0, 6, 13, 8, 9, 10], ![0, 6, 13, 8, 11, 10], ![0, 6, 13, 1, 2, 3], ![0, 6, 13, 8, 9, 1], ![0, 6, 13, 14, 1, 3], ![0, 6, 13, 14, 9, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 59⟩, ⟨0, 55⟩], ⟨0, 103464⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨138912, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 42084⟩⟩, [1], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨164772, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 164772⟩⟩, [2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨90, 0⟩, ⟨98, 0⟩, ⟨90, 0⟩, ⟨47, 0⟩], ⟨232368, 0⟩⟩, [3, 7], [4, 8]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨98, 0⟩, ⟨90, 0⟩, ⟨47, 0⟩], ⟨232368, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨43404, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨0, 39⟩], ⟨0, 9636⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 12⟩, ⟨0, 55⟩], ⟨0, 54660⟩⟩, [9], [11, 12]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 47⟩], ⟨0, 232368⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [11], [12]⟩]⟩,
    [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 7, 7, 7, 7, 7, 7, 7], [8, 6, 7, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 10], [8, 10, 10, 10, 10], [10, 10, 10, 10], [11, 12, 12], [13, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373698750317273112401874894844538644639757641973760⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0443_fast : w150D6Packet0443.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0443_checked : w150D6Packet0443.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0443_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0443_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0443) 32651735040000000000000 900902667600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0444Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7734, 8200, 8481, 9423, 10848, 12914], 16⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 9], ![0, 1, 8, 2, 10, 9], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 11, 12, 1, 8, 5], ![0, 11, 12, 1, 4, 5], ![0, 11, 12, 13, 8, 5], ![0, 11, 14, 13, 8, 5], ![0, 11, 14, 8, 7, 5], ![0, 11, 1, 8, 7, 5], ![0, 11, 1, 6, 4, 5], ![0, 11, 1, 6, 7, 5], ![0, 15, 1, 8, 3, 9], ![0, 15, 1, 8, 3, 5], ![0, 15, 1, 3, 4, 5], ![0, 15, 12, 1, 8, 5], ![0, 15, 12, 1, 4, 5], ![0, 15, 12, 13, 8, 5]], [
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨98, 0⟩, ⟨90, 0⟩, ⟨47, 0⟩], ⟨232368, 0⟩⟩, [0, 5], [1, 2, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 111576⟩⟩, [0, 1, 2, 3, 4, 5, 6], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨133422, 0⟩⟩, [1, 13], [2, 14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨12, 0⟩, ⟨55, 0⟩], ⟨54660, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [3, 4, 15], [5, 6, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨49, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [7, 18], [8, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 49⟩, ⟨0, 57⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 18, 19], [9, 20]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨86, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨147768, 0⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 147768⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 4⟩, ⟨31, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨57624, 0⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 4⟩, ⟨31, 0⟩, ⟨39, 0⟩, ⟨0, 12⟩], ⟨23148, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 57⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [15, 16, 17], [18, 19, 20]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [5, 6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [0, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [7, 8, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [8, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 12, 12, 12, 11, 11, 11, 11, 11, 11], [12, 12, 12, 11, 11, 11, 11, 11, 11], [13, 13, 11, 11, 11, 11, 11, 11], [4, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11], [6, 14, 15, 15, 15], [14, 15, 15, 15], [15, 15, 15], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0770 w150MassD6Chunk0770_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373698750491497683616358280820932990078510925086720⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_misc : w150D6Packet0444Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_vertices01 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_vertices02 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_vertices03 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_vertices04 : sliceAll w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_vertices_all : sliceLedger w150D6Packet0444Packet.geometry.vertices (fastVertexTest w150D6Packet0444Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_vertices01, w150D6Packet0444_vertices02, w150D6Packet0444_vertices03, w150D6Packet0444_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_vertices_all_standard : sliceLedger w150D6Packet0444Packet.geometry.vertices (w150D6Packet0444Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0444_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_planes01 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_planes02 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_planes03 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_planes04 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_planes05 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_planes06 : sliceAll w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_planes_all : sliceLedger w150D6Packet0444Packet.geometry.planes (fun G => G.check w150D6Packet0444Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_planes01, w150D6Packet0444_planes02, w150D6Packet0444_planes03, w150D6Packet0444_planes04, w150D6Packet0444_planes05, w150D6Packet0444_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_pairs01 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_pairs02 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_pairs03 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_pairs04 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_pairs05 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_pairs06 : sliceAll (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_pairs_all : sliceLedger (List.range w150D6Packet0444Packet.geometry.faces.length) w150D6Packet0444Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_pairs01, w150D6Packet0444_pairs02, w150D6Packet0444_pairs03, w150D6Packet0444_pairs04, w150D6Packet0444_pairs05, w150D6Packet0444_pairs06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes01 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes02 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes03 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes04 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes05 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes06 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes07 : sliceAll (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volumes_all : sliceLedger (List.finRange w150D6Packet0444Packet.masses.length) (w150D6Packet0444Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0444_volumes01, w150D6Packet0444_volumes02, w150D6Packet0444_volumes03, w150D6Packet0444_volumes04, w150D6Packet0444_volumes05, w150D6Packet0444_volumes06, w150D6Packet0444_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0444 : List (ChamberPacket 5) := [w150D6Packet0444Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_checked : w150D6Packet0444.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0444_misc w150D6Packet0444_vertices_all_standard w150D6Packet0444_planes_all w150D6Packet0444_pairs_all w150D6Packet0444_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0444_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0444) 32651735040000000000000 81068889600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0445 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4821, 5295, 5612, 5628, 6776, 7868], 10⟩, [⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 84600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 119076⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 141⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 266844⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317049209713320828181800695436739425031996545518204733465608738903501519481756188672⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0445_fast : w150D6Packet0445.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0445_checked : w150D6Packet0445.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0445_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0445_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0445) 32651735040000000000000 109209600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0446 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6783, 7437, 7812, 7860, 9480, 11028], 14⟩, [⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 1, 7, 8, 4], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5], ![0, 12, 13, 1, 2, 4], ![0, 12, 13, 1, 8, 4], ![0, 12, 13, 10, 2, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨50124, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 84600⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 141⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 266844⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 73884⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6744⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [7, 8, 9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 59⟩, ⟨0, 153⟩, ⟨0, 102⟩], ⟨0, 196176⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨69630, 0⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9], [4, 8, 8, 9, 9, 9], [8, 8, 9, 9, 9], [10, 11, 11, 11], [11, 11, 11], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨12, by decide⟩],
    161390602950985728260060282036102158317049209713320828181800695436739425031996719742775947948994715297846958235039301632⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0446_fast : w150D6Packet0446.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0446_checked : w150D6Packet0446.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0446_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0446_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0446) 32651735040000000000000 757094400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0447 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5114, 5499, 5695, 6915, 7535, 8842], 11⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 7, 8, 1, 2, 3], ![0, 7, 8, 9, 2, 3], ![0, 7, 8, 9, 10, 3], ![0, 7, 6, 1, 2, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 107928⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩], ⟨0, 46548⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨42084, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 4], [5, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961614395777417600642153947501827290986301339205632⟩,
  ⟨⟨⟨![2787, 2889, 2991, 3858, 4257, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961613682153571247662371874683871094913920235732992⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0447_fast : w150D6Packet0447.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0447_checked : w150D6Packet0447.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0447_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0447_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0447) 32651735040000000000000 1658539782000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0448 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6541, 7047, 7401, 8609, 9496, 11306], 14⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 4, 7, 8, 9], ![0, 6, 4, 7, 10, 9], ![0, 6, 4, 5, 10, 9], ![0, 6, 2, 3, 4, 5], ![0, 6, 11, 4, 8, 9], ![0, 6, 11, 4, 5, 9], ![0, 6, 11, 3, 4, 5], ![0, 4, 7, 8, 12, 13], ![0, 4, 7, 8, 9, 13], ![0, 4, 7, 10, 9, 13], ![0, 4, 5, 10, 9, 13]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 164772⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨78312, 0⟩⟩, [0], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [1, 2, 5, 8, 9, 10], [3, 6, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [1, 2, 3], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨111000, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 68172⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 6, 6, 6, 6], [3, 4, 5, 5, 5, 6, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6, 6], [7, 7, 7, 6, 6, 6, 6], [3, 8, 6, 6, 6, 6], [8, 6, 6, 6, 6], [6, 6, 6, 6], [9, 10, 3], [10, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961614440378907997700864929372807377480030944755712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0448_fast : w150D6Packet0448.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0448_checked : w150D6Packet0448.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0448_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0448_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0448) 32651735040000000000000 141283814400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0449 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6612, 7196, 7228, 8452, 9488, 11424], 14⟩, [⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 5], ![0, 1, 9, 10, 4, 5], ![0, 11, 1, 10, 4, 5], ![0, 11, 1, 2, 4, 5], ![0, 11, 1, 2, 5, 7], ![0, 11, 12, 1, 2, 7], ![0, 13, 1, 2, 8, 7], ![0, 13, 12, 1, 2, 7]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3648⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [0, 1, 8], [2, 3, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [0, 1, 2, 3, 4, 5, 6], [11, 12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 111000⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 200568⟩⟩, [7, 8, 9, 10], [11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [11], [12]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4], [1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4], [5, 2, 2, 2, 3, 3, 3, 3, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4], [0, 6, 3, 3, 3, 3, 4, 4], [6, 3, 3, 3, 3, 4, 4], [3, 3, 3, 3, 4, 4], [7, 7, 8, 9, 9], [1, 8, 9, 9], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961614440553132568915348315349201722918784227868672⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0449_fast : w150D6Packet0449.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0449_checked : w150D6Packet0449.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0449_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0449_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0449) 32651735040000000000000 11941171200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0450 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2748, 3324, 3364, 3380, 4064, 4720], 6⟩, [⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320828178509686322097012947686607153090032455643267172234359755058970624⟩,
  ⟨⟨⟨![3684, 4440, 4464, 4496, 5416, 6300], 8⟩, [⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 4, 5], ![0, 6, 7, 1, 2, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317049209713320828178509686322097012947686781377661246939029243566579798508342083584⟩,
  ⟨⟨⟨![2740, 3332, 3368, 3376, 4064, 4720], 6⟩, [⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨9, by decide⟩],
    161390602950985728260060282036102158317049209713320612498936349116978655611565910996044643358487886847654510926176976896⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0450_fast : w150D6Packet0450.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0450_checked : w150D6Packet0450.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0450_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0450_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0450) 32651735040000000000000 31334400 = true := by decide +kernel

end Goldbach.DS7.Finite
