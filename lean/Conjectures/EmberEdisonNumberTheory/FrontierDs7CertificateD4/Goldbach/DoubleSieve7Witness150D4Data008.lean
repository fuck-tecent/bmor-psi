import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD4.Goldbach.DoubleSieve7Data150MassD4Part003

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D4Data008 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0051 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5398, 5742, 7190, 10470], 8⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 676, 898, 1350], 1⟩, ⟨![674, 676, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 6, 4, 3], ![0, 6, 7, 4]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 39432⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 56⟩, ⟨0, 55⟩], ⟨0, 124536⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨175, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨176, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨177, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨178, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨179, by decide⟩],
    5708988133635416024969820396848918139543552000⟩,
  ⟨⟨⟨![6064, 6528, 7640, 12168], 9⟩, [⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 786, 786, 1356], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![676, 786, 788, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 6, 2], ![0, 5, 7, 6], ![0, 8, 4, 2], ![0, 8, 6, 2], ![0, 5, 2, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩], ⟨29868, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨52, 0⟩, ⟨55, 0⟩], ⟨84432, 0⟩⟩, [0, 1], [6]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨54, 0⟩, ⟨55, 0⟩], ⟨104820, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨16680, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 54⟩, ⟨0, 55⟩], ⟨0, 122964⟩⟩, [2, 3], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨54, 0⟩, ⟨55, 0⟩], ⟨122964, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 1, 2, 2, 3], [1, 1, 2, 2, 3], [4, 5, 5, 6], [5, 5, 6], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨180, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨181, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨182, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨183, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨184, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨185, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨186, by decide⟩],
    5708988133635416024969820101701013235068567552⟩,
  ⟨⟨⟨![5392, 5820, 6700, 10888], 8⟩, [⟨![676, 770, 786, 1368], 1⟩, ⟨![672, 786, 786, 1356], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![676, 676, 880, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![672, 774, 786, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨0, 220⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 228012⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 79292⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4260⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 30232⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨118044, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨187, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨188, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨189, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨190, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨191, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨192, by decide⟩],
    5708988133635416024969820101701013252247388160⟩,
  ⟨⟨⟨![4046, 4060, 5390, 8104], 6⟩, [⟨![676, 676, 898, 1350], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![674, 676, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3824, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨193, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨194, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨195, by decide⟩],
    5708988133635416024969820101701012960190726144⟩,
  ⟨⟨⟨![4044, 4248, 4908, 8400], 6⟩, [⟨![676, 676, 786, 1462], 1⟩, ⟨![672, 676, 786, 1466], 1⟩, ⟨![672, 774, 786, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![676, 676, 880, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨36048, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 34696⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨196, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨197, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨198, by decide⟩],
    5708988133635416024969819954127060662570975232⟩,
  ⟨⟨⟨![6738, 7202, 9050, 13010], 10⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![674, 676, 900, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![672, 676, 902, 1350], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 676, 912, 1340], 1⟩, ⟨![672, 786, 912, 1230], 1⟩, ⟨![676, 676, 912, 1336], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 786, 900, 1238], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 5, 6], ![0, 7, 6, 8], ![0, 7, 5, 6], ![0, 4, 6, 8], ![0, 4, 9, 8]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩], ⟨14412, 0⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨124536, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨110, 0⟩], ⟨137532, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨20, 0⟩], ⟨56532, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [1, 2, 3], [6, 7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨165096, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 55⟩], ⟨0, 45444⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨6, 0⟩, ⟨0, 55⟩], ⟨66096, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 1, 1, 2, 2], [3, 4, 5, 5, 6, 6], [7, 5, 5, 6, 6], [5, 5, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨199, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨200, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨201, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨202, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨203, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨204, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨205, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨206, by decide⟩],
    5708988133635415391144520282734217391191949312⟩,
  ⟨⟨⟨![2690, 2706, 3602, 5402], 4⟩, [⟨![672, 676, 900, 1352], 1⟩, ⟨![674, 676, 900, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![672, 676, 902, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨207, by decide⟩],
    5708988133635415391144519987586312211839123456⟩,
  ⟨⟨⟨![2700, 3140, 4052, 4508], 4⟩, [⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨208, by decide⟩],
    5708988133635415074231871996564298093133103104⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0051_checked : w150D4Packet0051.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0051_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0051) 1679616000000 1156416 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0052 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4720, 5350, 6946, 8184], 7⟩, [⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 4, 2], ![0, 5, 6, 2]], [
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨13554, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩], ⟨32820, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨209, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨210, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨211, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨212, by decide⟩],
    5708988133635415074231870815972677375721799680⟩,
  ⟨⟨⟨![6740, 7272, 9584, 12404], 10⟩, [⟨![676, 676, 912, 1336], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![676, 676, 1014, 1234], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![672, 786, 912, 1230], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![672, 676, 912, 1340], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 1, 4], ![0, 7, 8, 4], ![0, 9, 1, 3], ![0, 9, 6, 3], ![0, 9, 7, 1]], [
      ⟨⟨![⟨75, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨51816, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 3144⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨13, 0⟩, ⟨0, 55⟩], ⟨0, 78552⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 25248⟩⟩, [0, 1], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 14196⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 55⟩], ⟨0, 15684⟩⟩, [2, 3, 7], [4, 5, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36300⟩⟩, [2, 3], [6, 7, 8]⟩,
      ⟨⟨![⟨715, 0⟩, ⟨26, 0⟩, ⟨0, 110⟩], ⟨400596, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨19, 0⟩], ⟨0, 17148⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 8004⟩⟩, [6], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 6], [5, 5, 6, 6, 6], [7, 8, 8, 8], [8, 8, 8], [9, 10], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨213, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨214, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨215, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨216, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨217, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨218, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨219, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨220, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨221, by decide⟩],
    5708988133635415074231870225676867017016147968⟩,
  ⟨⟨⟨![4044, 4532, 6420, 6604], 6⟩, [⟨![672, 786, 1071, 1071], 1⟩, ⟨![676, 692, 1116, 1116], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩, ⟨![676, 786, 1069, 1069], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨40356, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨222, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨223, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨224, by decide⟩],
    5708988133635414915775549329218864332414189568⟩,
  ⟨⟨⟨![5392, 5900, 8540, 8968], 8⟩, [⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 7, 2, 3], ![0, 7, 5, 2]], [
      ⟨⟨![⟨102, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩], ⟨0, 18792⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨87744, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨141, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨183060, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨225, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨226, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨227, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨228, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨229, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨230, by decide⟩],
    5708988133635414915775546968035622897457364992⟩,
  ⟨⟨⟨![4048, 4402, 6390, 6760], 6⟩, [⟨![676, 782, 1014, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩], ⟨89568, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36504⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨231, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨232, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨233, by decide⟩],
    5708988133635414915775546968035622906045202432⟩,
  ⟨⟨⟨![6740, 7060, 10620, 11580], 10⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3], ![0, 7, 5, 8], ![0, 5, 9, 8], ![0, 5, 6, 9]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨14196, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 9024⟩⟩, [0, 1], [4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2468, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨41676, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32244⟩⟩, [2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨53, 0⟩], ⟨128100, 0⟩⟩, [2, 3], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨19, 0⟩], ⟨55680, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1792, 0⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [4, 5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨95856, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨32244, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3], [1, 1, 2, 2, 2, 3, 3], [4, 5, 5, 5, 6, 6], [5, 5, 5, 6, 6], [7, 8, 9, 9], [10, 9, 9], [9, 9], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨234, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨235, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨236, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨237, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨238, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨239, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨240, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨241, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨242, by decide⟩],
    5708988133635414915775545787444002188633899008⟩,
  ⟨⟨⟨![4044, 4128, 6156, 7272], 6⟩, [⟨![676, 676, 1014, 1234], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16224, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 14196⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨243, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨244, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨245, by decide⟩],
    5708988133635414915775545197148191829928247296⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0052_checked : w150D4Packet0052.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0052_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0052) 1679616000000 2926224 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0053 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4716, 4784, 7838, 7862], 7⟩, [⟨![672, 676, 1126, 1126], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![676, 692, 1116, 1116], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 2, 3], ![0, 5, 6, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 9228⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4276, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨7884, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 5612⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨1164, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨246, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨247, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨248, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨249, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨250, by decide⟩],
    5708988133635414836547384453771276507820392448⟩,
  ⟨⟨⟨![4048, 4076, 6716, 6760], 6⟩, [⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2916, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨251, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨252, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨253, by decide⟩],
    5708988133635414836547384453771276516408229888⟩,
  ⟨⟨⟨![4044, 4068, 6708, 6780], 6⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨254, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨255, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨256, by decide⟩],
    5708988133635414836547383273179655798996926464⟩,
  ⟨⟨⟨![2700, 3594, 3598, 4508], 4⟩, [⟨![676, 900, 900, 1124], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 898, 898, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨257, by decide⟩],
    5708988091100120159852514234814452917945303296⟩,
  ⟨⟨⟨![4044, 5178, 5318, 7060], 6⟩, [⟨![672, 864, 864, 1200], 1⟩, ⟨![676, 862, 862, 1200], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![672, 900, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 4512⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 9024⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨258, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨259, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨260, by decide⟩],
    5708988091100120159852513054222902844156018688⟩,
  ⟨⟨⟨![4048, 5172, 5392, 6988], 6⟩, [⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 18⟩], ⟨0, 29868⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩], ⟨17700, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨261, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨262, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨263, by decide⟩],
    5708988091100120159852513054222902569278177280⟩,
  ⟨⟨⟨![2700, 3590, 3594, 4516], 4⟩, [⟨![676, 898, 898, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 896, 896, 1132], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨264, by decide⟩],
    5708988091100120159852513054222832200533999872⟩,
  ⟨⟨⟨![6740, 8102, 8474, 12684], 10⟩, [⟨![672, 864, 864, 1200], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 862, 862, 1200], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 789, 789, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 9, 7], ![0, 8, 6, 7]], [
      ⟨⟨![⟨50, 0⟩, ⟨0, 6⟩, ⟨0, 13⟩], ⟨17184, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨4512, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 6⟩, ⟨0, 13⟩], ⟨0, 25152⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 6⟩, ⟨0, 31⟩], ⟨0, 52800⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 34⟩, ⟨0, 76⟩], ⟨0, 132000⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 109⟩, ⟨0, 34⟩, ⟨0, 184⟩], ⟨0, 261600⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 27936⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 77⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 55200⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨74, 0⟩, ⟨0, 76⟩], ⟨0, 2400⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨338, 0⟩, ⟨12, 0⟩, ⟨0, 13⟩], ⟨226272, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨12, 0⟩, ⟨0, 13⟩], ⟨0, 9600⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨77, 0⟩, ⟨0, 48⟩, ⟨52, 0⟩], ⟨55200, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨265, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨266, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨6, by decide⟩],
    5708988091100120159852512463927092485450366976⟩,
  ⟨⟨⟨![4048, 4838, 5392, 7322], 6⟩, [⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 2⟩, ⟨0, 21⟩], ⟨0, 34668⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 21⟩], ⟨0, 20472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨9, by decide⟩],
    5708988091100120159852512463927092210572525568⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0053_checked : w150D4Packet0053.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0053_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0053) 1679616000000 946800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0054 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4044, 4720, 4728, 8108], 6⟩, [⟨![672, 786, 786, 1356], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 789, 789, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨12, by decide⟩],
    5708988091100120159852512168779187306097541120⟩,
  ⟨⟨⟨![2700, 3596, 3644, 4460], 4⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨13, by decide⟩],
    5708988091100119526027216481882993595962687744⟩,
  ⟨⟨⟨![4044, 5368, 5452, 6736], 6⟩, [⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3828⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2256, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨16, by decide⟩],
    5708988091100119526027214120699822529750040576⟩,
  ⟨⟨⟨![4048, 5352, 5440, 6760], 6⟩, [⟨![676, 884, 912, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨19, by decide⟩],
    5708988091100119526027214120699822538337878016⟩,
  ⟨⟨⟨![4048, 5392, 5436, 6724], 6⟩, [⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1344⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨22, by decide⟩],
    5708988091100119526027214120699752161005863168⟩,
  ⟨⟨⟨![2700, 3592, 3604, 4504], 4⟩, [⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 904, 1124], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨23, by decide⟩],
    5708988091100119526027214120699752169593700608⟩,
  ⟨⟨⟨![5392, 6848, 7248, 9312], 8⟩, [⟨![672, 900, 900, 1128], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 7872⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 14568⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨29, by decide⟩],
    5708988091100119526027212940108201820926574592⟩,
  ⟨⟨⟨![5392, 6424, 7248, 9736], 8⟩, [⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![672, 786, 912, 1230], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨9396, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨5, 0⟩], ⟨1584, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩], ⟨0, 6984⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 7164⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨35, by decide⟩],
    5708988091100119526027212349812391462220922880⟩,
  ⟨⟨⟨![2700, 3596, 4050, 4054], 4⟩, [⟨![676, 900, 1012, 1012], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨36, by decide⟩],
    5708988091100119209114571147192126091432100096⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0054_checked : w150D4Packet0054.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0054_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0054) 1679616000000 197808 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0055 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4044, 5184, 5880, 6492], 6⟩, [⟨![672, 798, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![672, 900, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 49⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 31332⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36300⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨39, by decide⟩],
    5708988091100119209114566424825713590531063808⟩,
  ⟨⟨⟨![4048, 5392, 5774, 6386], 6⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨82200, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨42, by decide⟩],
    5708988091100119209114566424825643221786886400⟩,
  ⟨⟨⟨![5392, 6736, 7704, 8968], 8⟩, [⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![672, 798, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 7, 1, 2], ![0, 7, 6, 1]], [
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨32448, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨32628, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨130332, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32448⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨48, by decide⟩],
    5708988091100119209114564063642472155574239232⟩,
  ⟨⟨⟨![4048, 5018, 5774, 6760], 6⟩, [⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨51, 0⟩], ⟨90024, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 36048⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨51, by decide⟩],
    5708988091100119209114564063642472164162076672⟩,
  ⟨⟨⟨![5392, 6544, 7552, 9312], 8⟩, [⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨7164, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨29856, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 14568⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨36300, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 49⟩, ⟨0, 13⟩], ⟨0, 60432⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨57, by decide⟩],
    5708988091100119209114562883050851446750773248⟩,
  ⟨⟨⟨![4044, 4772, 5528, 7256], 6⟩, [⟨![672, 786, 912, 1230], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 5340⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨7164, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨60, by decide⟩],
    5708988091100119209114562292755041088045121536⟩,
  ⟨⟨⟨![5392, 6532, 8244, 8632], 8⟩, [⟨![672, 786, 1071, 1071], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![672, 798, 1014, 1116], 1⟩, ⟨![676, 786, 1069, 1069], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨40356, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨31986, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 8⟩], ⟨0, 54486⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 42588⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 41472⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨66, by decide⟩],
    5708988091100119050658241396297038403443163136⟩,
  ⟨⟨⟨![4044, 4736, 6104, 6716], 6⟩, [⟨![672, 786, 1014, 1128], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![672, 798, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨69, by decide⟩],
    5708988091100119050658239035113796968486338560⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0055_checked : w150D4Packet0055.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0055_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0055) 1679616000000 2125680 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0056 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4720, 6334, 6366, 7780], 7⟩, [⟨![672, 912, 912, 1104], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 904, 904, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![672, 906, 906, 1116], 1⟩, ⟨![676, 900, 912, 1112], 1⟩, ⟨![676, 912, 912, 1100], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 6, 2, 3], ![0, 6, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1584, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2928, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1824, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨74, by decide⟩],
    5708988069832471593468562515422080631477174528⟩,
  ⟨⟨⟨![4044, 5410, 5430, 6716], 6⟩, [⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![676, 904, 904, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![672, 906, 906, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨77, by decide⟩],
    5708988069832471593468560154238839196520349952⟩,
  ⟨⟨⟨![4720, 6348, 7050, 7082], 7⟩, [⟨![676, 900, 1012, 1012], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩, ⟨![672, 912, 1008, 1008], 1⟩, ⟨![676, 912, 1006, 1006], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4], ![0, 5, 4, 2], ![0, 5, 6, 2]], [
      ⟨⟨![⟨3, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨14400, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4500, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨16428, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2928, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨22512, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨82, by decide⟩],
    5708988069832471276555917180731213126946586880⟩,
  ⟨⟨⟨![5392, 7248, 7672, 8488], 8⟩, [⟨![672, 912, 912, 1104], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![676, 912, 912, 1100], 1⟩, ⟨![676, 900, 912, 1112], 1⟩, ⟨![672, 900, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨43, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨11568, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨25248, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 18672⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 6⟩], ⟨0, 50160⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2928⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 31104⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨88, by decide⟩],
    5708988069832471276555912458364730257301373184⟩,
  ⟨⟨⟨![6744, 9460, 9826, 9970], 10⟩, [⟨![672, 976, 976, 976], 1⟩, ⟨![672, 957, 957, 1014], 1⟩, ⟨![676, 955, 955, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩, ⟨![2028, 2924, 2924, 2924], 3⟩, ⟨![676, 912, 1006, 1006], 1⟩, ⟨![672, 912, 1008, 1008], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 43⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 28896⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨18016, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨13, 0⟩, ⟨32, 0⟩], ⟨65424, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 35⟩, ⟨0, 94⟩], ⟨0, 154800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 11728⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 6288⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨94, by decide⟩],
    5708988059198647310276590197500756644703830272⟩,
  ⟨⟨⟨![4044, 5560, 5736, 6260], 6⟩, [⟨![672, 912, 912, 1104], 1⟩, ⟨![676, 912, 912, 1100], 1⟩, ⟨![676, 955, 955, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![672, 957, 957, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 25248⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨28896, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨97, by decide⟩],
    5708988059198647310276585475134273775058616576⟩,
  ⟨⟨⟨![2946, 3054, 3108, 5292], 4⟩, [⟨![786, 786, 786, 1242], 1⟩, ⟨![750, 750, 750, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![732, 732, 786, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨98, by decide⟩],
    2854492748223497530503848686179329655537926144⟩,
  ⟨⟨⟨![5655, 6069, 6202, 10874], 8⟩, [⟨![676, 786, 786, 1352], 1⟩, ⟨![676, 778, 778, 1368], 1⟩, ⟨![744, 744, 744, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![750, 750, 750, 1350], 1⟩, ⟨![732, 732, 786, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 63⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 42588⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨47, 0⟩, ⟨55, 0⟩], ⟨122760, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2248, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 94⟩, ⟨0, 165⟩], ⟨0, 288750⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨54, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨123750, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨103, by decide⟩],
    2854492748223497530503848391031424476185100288⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0056_checked : w150D4Packet0056.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0056_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0056) 1679616000000 2601016 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0057 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4171, 4367, 4556, 8506], 6⟩, [⟨![676, 676, 676, 1572], 1⟩, ⟨![676, 676, 786, 1462], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩, ⟨![676, 778, 778, 1368], 1⟩, ⟨![744, 744, 744, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨42588, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 42588⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨106, by decide⟩],
    2854492748223497530503848243457471886508687360⟩,
  ⟨⟨⟨![3036, 3108, 3528, 4728], 4⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨107, by decide⟩],
    2854492748223496262853249048245738225483710464⟩,
  ⟨⟨⟨![4170, 4500, 5046, 7884], 6⟩, [⟨![676, 786, 788, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 678, 896, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨54, 0⟩, ⟨55, 0⟩], ⟨86460, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 37290⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨110, by decide⟩],
    2854492748223496262853248457949928141655900160⟩,
  ⟨⟨⟨![2874, 2982, 3252, 5292], 4⟩, [⟨![732, 732, 786, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![678, 678, 894, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨111, by decide⟩],
    2854492748223496262853248457949928158834720768⟩,
  ⟨⟨⟨![7094, 7388, 8798, 12720], 10⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![676, 676, 898, 1350], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 8, 9], ![0, 7, 4, 8], ![0, 7, 4, 6], ![0, 8, 2, 3], ![0, 8, 9, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨124536, 0⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [0], [5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨19, 0⟩, ⟨0, 55⟩], ⟨0, 73836⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 1⟩, ⟨0, 38⟩], ⟨0, 60564⟩⟩, [1], [5, 6]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1576, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 55⟩], ⟨0, 88032⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨73836, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨110, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 1, 1, 2, 2], [3, 3, 3, 4, 4], [5, 6, 7, 7], [8, 7, 7], [7, 7], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨118, by decide⟩],
    2854492748223496262853248457949927866778058752⟩,
  ⟨⟨⟨![4060, 4390, 5046, 8104], 6⟩, [⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![678, 786, 786, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 54⟩, ⟨0, 55⟩], ⟨0, 86460⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨54, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨37290, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨121, by decide⟩],
    2854492748223496262853248162802022962303074304⟩,
  ⟨⟨⟨![5515, 5827, 6600, 10858], 8⟩, [⟨![732, 732, 786, 1350], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![676, 676, 880, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 6, 3], ![0, 5, 1, 3], ![0, 5, 7, 6]], [
      ⟨⟨![⟨54, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨123750, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 62268⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 8268⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨1540, 0⟩, ⟨1316, 0⟩], ⟨2926596, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 56412⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨126, by decide⟩],
    2854492748223496262853248162802022979481894912⟩,
  ⟨⟨⟨![2706, 2708, 3584, 5402], 4⟩, [⟨![676, 676, 898, 1350], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨127, by decide⟩],
    2854492748223496262853248162802022687425232896⟩,
  ⟨⟨⟨![2751, 2845, 3238, 5566], 4⟩, [⟨![676, 676, 786, 1462], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩, ⟨![676, 676, 880, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨128, by decide⟩],
    2854492748223496262853248015228070389805481984⟩,
  ⟨⟨⟨![3126, 3138, 3636, 4500], 4⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![780, 780, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨129, by decide⟩],
    2854492748223495629027950114722658194543411200⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0057_checked : w150D4Packet0057.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0057_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0057) 1679616000000 30832296 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0058 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5250, 5418, 6348, 8184], 7⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![780, 780, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 7⟩], ⟨0, 6300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨13, 0⟩, ⟨7, 0⟩], ⟨17304, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨130, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨131, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨132, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨133, by decide⟩],
    2854492748223495629027948934131037477132107776⟩,
  ⟨⟨⟨![5614, 5990, 7248, 9948], 8⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 676, 912, 1336], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨7, 0⟩], ⟨6300, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨19, 0⟩, ⟨0, 55⟩], ⟨0, 73836⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨34, 0⟩], ⟨26544, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 7644⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨55, 0⟩], ⟨45444, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨28392, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨134, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨135, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨137, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨138, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨139, by decide⟩],
    2854492748223495629027948343835227118426456064⟩,
  ⟨⟨⟨![2991, 3093, 3954, 4362], 4⟩, [⟨![786, 786, 1014, 1014], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![735, 735, 1014, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨140, by decide⟩],
    2854492748223495312115302418848549255324434432⟩,
  ⟨⟨⟨![6516, 6956, 8816, 10112], 9⟩, [⟨![676, 786, 1014, 1124], 1⟩, ⟨![780, 780, 912, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![735, 735, 1014, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 5], ![0, 6, 1, 4], ![0, 6, 7, 8], ![0, 6, 1, 5], ![0, 6, 7, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩], ⟨42900, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨52, 0⟩], ⟨87204, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩], ⟨124248, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2476, 0⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨53, 0⟩, ⟨55, 0⟩], ⟨135960, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨1, 0⟩], ⟨0, 12348⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨130332, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩], ⟨50160, 0⟩⟩, [3], [5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 55⟩], ⟨0, 136620⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨901, 0⟩, ⟨1045, 0⟩], ⟨2422860, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 2, 3, 4, 4], [5, 2, 3, 4, 4], [2, 3, 4, 4], [6, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨141, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨142, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨143, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨144, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨145, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨146, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨147, by decide⟩],
    2854492748223495312115300057665307820367609856⟩,
  ⟨⟨⟨![7126, 7582, 9652, 11640], 10⟩, [⟨![780, 780, 912, 1128], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 2, 4], ![0, 6, 4, 5], ![0, 6, 7, 5], ![0, 8, 2, 4], ![0, 8, 6, 4], ![0, 8, 2, 3], ![0, 8, 9, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨31, 0⟩], ⟨28272, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨55, 0⟩], ⟨50160, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨29, 0⟩], ⟨52968, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨25116, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩], ⟨11832, 0⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 912⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1513, 0⟩, ⟨289, 0⟩, ⟨1537, 0⟩], ⟨2807304, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 52⟩], ⟨0, 87204⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 1⟩], ⟨12348, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨467, 0⟩, ⟨26, 0⟩, ⟨494, 0⟩], ⟨835068, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩], ⟨42900, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨637, 0⟩, ⟨13, 0⟩], ⟨546936, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4], [5, 2, 2, 3, 3, 4, 4], [2, 2, 3, 3, 4, 4], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨148, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨149, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨150, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨151, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨152, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨153, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨154, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨155, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨156, by decide⟩],
    2854492748223495312115298877073687102956306432⟩,
  ⟨⟨⟨![5519, 5857, 7628, 9796], 8⟩, [⟨![676, 676, 912, 1336], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 676, 1014, 1234], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 4, 2], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 31⟩], ⟨0, 28272⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 912⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨13, 0⟩, ⟨0, 55⟩], ⟨0, 78552⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 3144⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨55, 0⟩], ⟨50160, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩], ⟨15684, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨157, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨158, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨159, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨160, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨161, by decide⟩],
    2854492748223495312115298286777876744250654720⟩,
  ⟨⟨⟨![4182, 4520, 6351, 6547], 6⟩, [⟨![676, 786, 1069, 1069], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 52020⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 48876⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨162, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨163, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨164, by decide⟩],
    2854492748223495153658977390319874059648696320⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0058_checked : w150D4Packet0058.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0058_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0058) 1679616000000 28699512 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0059 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2889, 2991, 4158, 4362], 4⟩, [⟨![735, 735, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨165, by decide⟩],
    2854492748223495153658977390319874068236533760⟩,
  ⟨⟨⟨![4072, 4418, 6398, 6712], 6⟩, [⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨122220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨87744, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨166, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨167, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨168, by decide⟩],
    2854492748223495153658975029136632624691871744⟩,
  ⟨⟨⟨![6214, 6544, 9534, 10108], 9⟩, [⟨![735, 735, 1014, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 6, 2, 4], ![0, 6, 7, 2], ![0, 5, 6, 7], ![0, 5, 8, 7]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 55⟩], ⟨0, 136620⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 140676⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 49224⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 2397⟩, ⟨0, 3009⟩, ⟨0, 2891⟩], ⟨0, 6904884⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩], ⟨134796, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 137736⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 44256⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨0, 1003⟩, ⟨0, 1007⟩], ⟨0, 2345568⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨169, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨170, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨171, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨172, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨173, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨174, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨175, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨176, by decide⟩],
    2854492748223495153658975029136632633279709184⟩,
  ⟨⟨⟨![5480, 5624, 8452, 9244], 8⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2468, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨267, 0⟩, ⟨51, 0⟩, ⟨53, 0⟩], ⟨274116, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨53, 0⟩], ⟨128100, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 53⟩], ⟨0, 59148⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨177, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨178, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨179, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨180, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨181, by decide⟩],
    2854492748223495153658973848545011915868405760⟩,
  ⟨⟨⟨![2721, 2755, 4090, 4834], 4⟩, [⟨![676, 676, 1014, 1234], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨182, by decide⟩],
    2854492748223495153658973258249201557162754048⟩,
  ⟨⟨⟨![2712, 2736, 4472, 4480], 4⟩, [⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨183, by decide⟩],
    2854492748223495074430812514872286235054899200⟩,
  ⟨⟨⟨![4066, 4078, 6708, 6748], 6⟩, [⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨184, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨185, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨186, by decide⟩],
    2854492748223495074430812514872286243642736640⟩,
  ⟨⟨⟨![2706, 2710, 4468, 4516], 4⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨187, by decide⟩],
    2854492748223495074430811334280665526231433216⟩,
  ⟨⟨⟨![3042, 3447, 3549, 4362], 4⟩, [⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 849, 849, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨188, by decide⟩],
    2854492705688200397735944657098704080136634624⟩,
  ⟨⟨⟨![5856, 6870, 7090, 8984], 8⟩, [⟨![676, 900, 900, 1124], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![676, 898, 898, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 843, 843, 1128], 1⟩, ⟨![786, 849, 849, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 5, 7, 6]], [
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 55⟩], ⟨38532, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨137532, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2476, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨935, 0⟩, ⟨1155, 0⟩], ⟨2536044, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨133476, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨189, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨190, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨191, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨192, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨193, by decide⟩],
    2854492705688200397735942295915462645179810048⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0059_checked : w150D4Packet0059.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0059_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0059) 1679616000000 12547944 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0060 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2772, 3414, 3482, 4732], 4⟩, [⟨![676, 862, 862, 1200], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨194, by decide⟩],
    2854492705688200397735941115323912571390525440⟩,
  ⟨⟨⟨![5734, 6630, 7048, 9388], 8⟩, [⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 828, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 1, 2], ![0, 6, 5, 1], ![0, 6, 7, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨19, 0⟩], ⟨15672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨12, 0⟩], ⟨29868, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩], ⟨17700, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨54204, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩], ⟨51072, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 7⟩], ⟨0, 15732⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 36⟩, ⟨0, 55⟩], ⟨0, 77796⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨195, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨196, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨197, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨198, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨199, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨200, by decide⟩],
    2854492705688200397735941115323912296512684032⟩,
  ⟨⟨⟨![5916, 6740, 6900, 9244], 8⟩, [⟨![786, 843, 843, 1128], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![676, 898, 898, 1128], 1⟩, ⟨![786, 807, 807, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 5, 3], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨107664, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨110, 0⟩, ⟨0, 0⟩], ⟨134388, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 19⟩], ⟨0, 7872⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 134388⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 107664⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨201, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨202, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨203, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨204, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨205, by decide⟩],
    2854492705688200397735941115323841927768506624⟩,
  ⟨⟨⟨![5588, 6449, 6629, 10134], 8⟩, [⟨![676, 862, 862, 1200], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 5, 6, 7]], [
      ⟨⟨![⟨0, 76⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 146196⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 38⟩], ⟨0, 73098⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 92⟩, ⟨0, 17⟩, ⟨0, 92⟩], ⟨0, 156150⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 2090⟩, ⟨0, 17⟩, ⟨0, 38⟩], ⟨0, 1460250⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨37, 0⟩, ⟨0, 38⟩], ⟨0, 26550⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨206, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨207, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨208, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨209, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨210, by decide⟩],
    2854492705688200397735940525028102212684873728⟩,
  ⟨⟨⟨![5734, 6410, 6934, 9722], 8⟩, [⟨![676, 786, 900, 1238], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 6, 4, 3], ![0, 6, 5, 4], ![0, 6, 7, 3]], [
      ⟨⟨![⟨1197, 0⟩, ⟨110, 0⟩, ⟨1155, 0⟩], ⟨1935132, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩], ⟨89604, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨34668, 0⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨36, 0⟩, ⟨55, 0⟩], ⟨102132, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 7⟩], ⟨0, 15732⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨20472, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨36, 0⟩, ⟨55, 0⟩], ⟨77796, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨211, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨212, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨213, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨214, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨215, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨0, by decide⟩],
    2854492705688200397735940525028101937807032320⟩,
  ⟨⟨⟨![3102, 3207, 3249, 4842], 4⟩, [⟨![786, 807, 807, 1200], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![744, 828, 828, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨1, by decide⟩],
    2854492705688200397735940525028031569062854912⟩,
  ⟨⟨⟨![2706, 3145, 3147, 5402], 4⟩, [⟨![676, 786, 786, 1352], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨2, by decide⟩],
    2854492705688200397735940229880197033332047872⟩,
  ⟨⟨⟨![3132, 3588, 3636, 4044], 4⟩, [⟨![786, 900, 912, 1002], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨3, by decide⟩],
    2854492705688199763910649265350486192842408192⟩,
  ⟨⟨⟨![5742, 7172, 7268, 8618], 8⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 6, 7, 3], ![0, 6, 4, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 57816⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨103716, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5652⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2488⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3828, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨8, by decide⟩],
    2854492705688199763910644542984003323197194496⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0060_checked : w150D4Packet0060.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0060_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0060) 1679616000000 21562008 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0061 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4512, 5160, 5436, 6492], 6⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 20472⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 18900⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨11, by decide⟩],
    2854492705688199763910644542984003331785031936⟩,
  ⟨⟨⟨![2712, 3568, 3640, 4480], 4⟩, [⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨12, by decide⟩],
    2854492705688199763910642181800832256984547328⟩,
  ⟨⟨⟨![5734, 6810, 7264, 8992], 8⟩, [⟨![774, 786, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 786, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3], ![0, 6, 2, 3], ![0, 6, 7, 5], ![0, 6, 5, 3]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 122676⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨23124, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5856⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨81084, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 18900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 53304⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨54876, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨18, by decide⟩],
    2854492705688199763910642181800832265572384768⟩,
  ⟨⟨⟨![4072, 5380, 5436, 6712], 6⟩, [⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![684, 900, 900, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1344, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3828, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨21, by decide⟩],
    2854492705688199763910642181800761888240369920⟩,
  ⟨⟨⟨![5754, 6850, 7228, 8968], 8⟩, [⟨![786, 798, 900, 1116], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 786, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 6, 3, 4], ![0, 6, 7, 5], ![0, 6, 5, 4]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 21⟩], ⟨0, 102876⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1, 3], [2, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 30324⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 55⟩, ⟨0, 0⟩], ⟨0, 82404⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨131904, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 1], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨27, by decide⟩],
    2854492705688199763910642181800761896828207360⟩,
  ⟨⟨⟨![5680, 6560, 7248, 9312], 8⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨13, 0⟩], ⟨6984, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨107664, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 7872⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨54216, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 49⟩, ⟨0, 13⟩], ⟨0, 60432⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨33, by decide⟩],
    2854492705688199763910641001209211548161081344⟩,
  ⟨⟨⟨![4120, 4780, 5436, 7264], 6⟩, [⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩], ⟨0, 2928⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨13, 0⟩], ⟨6984, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨36, by decide⟩],
    2854492705688199763910640410913401189455429632⟩,
  ⟨⟨⟨![5946, 7070, 7743, 8041], 8⟩, [⟨![676, 900, 1012, 1012], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![786, 900, 912, 1002], 1⟩, ⟨![786, 900, 957, 957], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 5, 3], ![0, 6, 2, 3], ![0, 7, 1, 2], ![0, 7, 6, 2]], [
      ⟨⟨![⟨0, 2801⟩, ⟨0, 2750⟩, ⟨0, 2695⟩], ⟨0, 7095816⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 950⟩, ⟨0, 933⟩, ⟨0, 931⟩], ⟨0, 2424072⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨50, 0⟩, ⟨49, 0⟩], ⟨128388, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨143016, 0⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨88032, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩], ⟨17892, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨8100, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 3, 3], [4, 2, 3, 3], [2, 3, 3], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨42, by decide⟩],
    2854492705688199446997999208293135818666606848⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0061_checked : w150D4Packet0061.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0061_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0061) 1679616000000 9576984 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D4Packet0062 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4182, 5046, 5880, 6492], 6⟩, [⟨![676, 794, 1014, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 38532⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨45, by decide⟩],
    2854492705688199446997994485926723317765570560⟩,
  ⟨⟨⟨![2940, 3246, 3852, 4362], 4⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨46, by decide⟩],
    2854492705688199446997994485926723326353408000⟩,
  ⟨⟨⟨![5734, 7054, 7598, 8414], 8⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 2], ![0, 4, 5, 2], ![0, 4, 6, 1], ![0, 5, 2, 3], ![0, 5, 7, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨103716, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 2916⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 55⟩, ⟨0, 0⟩], ⟨0, 88032⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨53556, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 82200⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1576, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 153⟩, ⟨0, 102⟩, ⟨0, 4⟩], ⟨0, 198876⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 1, 1], [2, 3, 4, 4], [5, 4, 4], [4, 4], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨52, by decide⟩],
    2854492705688199446997994485926652949021393152⟩,
  ⟨⟨⟨![3042, 3348, 3750, 4260], 4⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨53, by decide⟩],
    2854492705688199446997994485926652957609230592⟩,
  ⟨⟨⟨![4072, 5038, 5778, 6712], 6⟩, [⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨130332, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨95856, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨56, by decide⟩],
    2854492705688199446997992124743481882808745984⟩,
  ⟨⟨⟨![5632, 6590, 7598, 8980], 8⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 130332⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨2499, 0⟩, ⟨2695, 0⟩, ⟨2805, 0⟩], ⟨6640644, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 131904⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨61, by decide⟩],
    2854492705688199446997992124743481891396583424⟩,
  ⟨⟨⟨![4180, 4840, 5596, 6984], 6⟩, [⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![774, 786, 912, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩], ⟨84768, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩], ⟨60432, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨64, by decide⟩],
    2854492705688199446997990944151861173985280000⟩,
  ⟨⟨⟨![2730, 3170, 3674, 4826], 4⟩, [⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨65, by decide⟩],
    2854492705688199446997990353856050815279628288⟩,
  ⟨⟨⟨![4174, 4834, 6147, 6445], 6⟩, [⟨![676, 786, 1069, 1069], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨88962, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨54486, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨68, by decide⟩],
    2854492705688199288541669457398048130677669888⟩,
  ⟨⟨⟨![2712, 3152, 4064, 4472], 4⟩, [⟨![676, 786, 1014, 1124], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨69, by decide⟩],
    2854492705688199288541667096214806695720845312⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0062_checked : w150D4Packet0062.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D4Packet0062_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0062) 1679616000000 41161368 = true := by decide +kernel

end Goldbach.DS7.Finite
