import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data039
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data040

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data082 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0451 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4572, 5580, 5600, 5608, 6768, 7872], 10⟩, [⟨![1368, 1682, 1682, 1682, 2028, 2358], 3⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 4, 5], ![0, 6, 7, 1, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨12, by decide⟩],
    161390602950985728260060282036102158317049209713320612498936349116978655611566085220615857841873863241999949679460089856⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0451_fast : w150D6Packet0451.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0451_checked : w150D6Packet0451.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0451_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0451_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0451) 32651735040000000000000 7987200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0452 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5645, 5818, 6100, 7779, 8144, 9714], 12⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 6, 4], ![0, 9, 1, 8, 3, 4], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 2, 6, 4], ![0, 9, 10, 11, 6, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 59244⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 51⟩], ⟨0, 82464⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368265436763575765425994499954127016430674183716864⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0452_fast : w150D6Packet0452.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0452_checked : w150D6Packet0452.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0452_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0452_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0452) 32651735040000000000000 60018624000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0453 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5708, 5802, 5990, 7826, 8254, 9620], 12⟩, [⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 55⟩], ⟨0, 51012⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 39756⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368264723139729412446212427136170820358293080244224⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0453_fast : w150D6Packet0453.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0453_checked : w150D6Packet0453.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0453_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0453_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0453) 32651735040000000000000 532840386000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0454 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5688, 5712, 6120, 7728, 8136, 9816], 12⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 4], ![0, 10, 11, 2, 3, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 59244⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 93720⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368265481365066162484705481825107102924403789266944⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0454_fast : w150D6Packet0454.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0454_checked : w150D6Packet0454.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0454_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0454_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0454) 32651735040000000000000 10626969600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0455 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4823, 4839, 4855, 6353, 6776, 8354], 10⟩, [⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨87744, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368265481539290733699188867801501448363157072379904⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0455_fast : w150D6Packet0455.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0455_checked : w150D6Packet0455.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0455_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0455_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0455) 32651735040000000000000 455270400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0456Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10213, 10657, 10935, 11491, 15972, 19932], 22⟩, [⟨![456, 456, 456, 656, 676, 900], 1⟩, ⟨![456, 456, 456, 644, 676, 912], 1⟩, ⟨![503, 503, 503, 503, 676, 912], 1⟩, ⟨![456, 456, 495, 495, 786, 912], 1⟩, ⟨![951, 951, 951, 951, 1572, 1824], 2⟩, ⟨![456, 482, 482, 482, 786, 912], 1⟩, ⟨![1368, 1556, 1556, 1556, 2028, 2736], 3⟩, ⟨![456, 456, 550, 550, 676, 912], 1⟩, ⟨![456, 456, 456, 534, 786, 912], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩, ⟨![506, 506, 506, 506, 676, 900], 1⟩, ⟨![1368, 1568, 1568, 1568, 2028, 2700], 3⟩, ⟨![456, 456, 556, 556, 676, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 5], ![0, 13, 2, 6, 7, 3], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 6, 3, 5], ![0, 13, 14, 6, 7, 3], ![0, 13, 14, 15, 7, 3], ![0, 13, 14, 15, 10, 3], ![0, 13, 14, 10, 3, 5], ![0, 13, 14, 10, 12, 5]], [
      ⟨⟨![⟨0, 165⟩, ⟨55, 0⟩, ⟨110, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 26364⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 110⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨0, 73956⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨152556, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 16], [4, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨50, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨50, 0⟩], ⟨134400, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨110, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 26364⟩⟩, [1, 9, 14], [2, 10, 15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩], ⟨0, 15720⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [6, 12], [7, 13]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨50, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨50, 0⟩], ⟨128928, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨209, 0⟩, ⟨121, 0⟩, ⟨165, 0⟩, ⟨183, 0⟩], ⟨457668, 0⟩⟩, [11, 18], [12, 13, 19]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 20⟩], ⟨0, 35784⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨41, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨50, 0⟩], ⟨128928, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨33, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩], ⟨35784, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 2, 9, 9, 9, 9, 9, 9], [4, 2, 2, 2, 9, 9, 9, 9, 9, 9], [2, 2, 2, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11], [8, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11], [4, 12, 12, 2, 2], [12, 12, 2, 2], [2, 13, 13], [13, 13], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0780 w150MassD6Chunk0780_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0781 w150MassD6Chunk0781_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0782 w150MassD6Chunk0782_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158316930638613941823137789752310173989336907252877452181199881460948792758833397104640⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_misc : w150D6Packet0456Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_vertices01 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_vertices02 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_vertices03 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_vertices04 : sliceAll w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_vertices_all : sliceLedger w150D6Packet0456Packet.geometry.vertices (fastVertexTest w150D6Packet0456Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_vertices01, w150D6Packet0456_vertices02, w150D6Packet0456_vertices03, w150D6Packet0456_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_vertices_all_standard : sliceLedger w150D6Packet0456Packet.geometry.vertices (w150D6Packet0456Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0456_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_planes01 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_planes02 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_planes03 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_planes04 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_planes05 : sliceAll w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 12 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_planes_all : sliceLedger w150D6Packet0456Packet.geometry.planes (fun G => G.check w150D6Packet0456Packet.geometry) 0 [3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_planes01, w150D6Packet0456_planes02, w150D6Packet0456_planes03, w150D6Packet0456_planes04, w150D6Packet0456_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_pairs01 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_pairs02 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_pairs03 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_pairs04 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_pairs05 : sliceAll (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_pairs_all : sliceLedger (List.range w150D6Packet0456Packet.geometry.faces.length) w150D6Packet0456Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_pairs01, w150D6Packet0456_pairs02, w150D6Packet0456_pairs03, w150D6Packet0456_pairs04, w150D6Packet0456_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes01 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes02 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes03 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes04 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes05 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes06 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes07 : sliceAll (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volumes_all : sliceLedger (List.finRange w150D6Packet0456Packet.masses.length) (w150D6Packet0456Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0456_volumes01, w150D6Packet0456_volumes02, w150D6Packet0456_volumes03, w150D6Packet0456_volumes04, w150D6Packet0456_volumes05, w150D6Packet0456_volumes06, w150D6Packet0456_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0456 : List (ChamberPacket 5) := [w150D6Packet0456Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_checked : w150D6Packet0456.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0456_misc w150D6Packet0456_vertices_all_standard w150D6Packet0456_planes_all w150D6Packet0456_pairs_all w150D6Packet0456_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0456_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0456) 32651735040000000000000 1539993510000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0457 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9249, 9549, 9725, 10077, 14266, 19134], 20⟩, [⟨![456, 456, 456, 456, 786, 990], 1⟩, ⟨![456, 456, 456, 456, 762, 1014], 1⟩, ⟨![456, 456, 456, 542, 676, 1014], 1⟩, ⟨![955, 955, 955, 955, 1352, 2028], 2⟩, ⟨![1368, 1454, 1454, 1454, 2028, 3042], 3⟩, ⟨![456, 456, 499, 499, 676, 1014], 1⟩, ⟨![456, 456, 456, 644, 676, 912], 1⟩, ⟨![456, 456, 456, 534, 786, 912], 1⟩, ⟨![456, 456, 495, 495, 786, 912], 1⟩, ⟨![951, 951, 951, 951, 1572, 1824], 2⟩, ⟨![456, 482, 482, 482, 786, 912], 1⟩, ⟨![503, 503, 503, 503, 676, 912], 1⟩, ⟨![1368, 1556, 1556, 1556, 2028, 2736], 3⟩, ⟨![456, 456, 550, 550, 676, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 11, 8, 9, 10], ![0, 6, 11, 12, 8, 10], ![0, 6, 11, 12, 13, 8], ![0, 6, 2, 3, 4, 5], ![0, 6, 11, 3, 4, 5], ![0, 6, 11, 12, 4, 5], ![0, 6, 11, 12, 13, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2610, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨43, 0⟩], ⟨134118, 0⟩⟩, [0], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 94⟩], ⟨0, 73884⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 94⟩], ⟨0, 174204⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 220⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 94⟩], ⟨0, 174204⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 165⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 94⟩], ⟨0, 174204⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨5170, 0⟩, ⟨5170, 0⟩, ⟨7975, 0⟩, ⟨2365, 0⟩, ⟨4042, 0⟩], ⟨12607092, 0⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 6050⟩, ⟨5170, 0⟩, ⟨7975, 0⟩, ⟨2365, 0⟩, ⟨4042, 0⟩], ⟨7490772, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨2365, 0⟩, ⟨0, 3245⟩, ⟨7975, 0⟩, ⟨2365, 0⟩, ⟨4042, 0⟩], ⟨7490772, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0783 w150MassD6Chunk0783_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0784 w150MassD6Chunk0784_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0784 w150MassD6Chunk0784_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0784 w150MassD6Chunk0784_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0784 w150MassD6Chunk0784_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0784 w150MassD6Chunk0784_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0785 w150MassD6Chunk0785_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0785 w150MassD6Chunk0785_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158316871353064252317245732883965849541128086378645303373231093258665780707311021457408⟩,
  ⟨⟨⟨![4147, 4233, 4276, 4362, 6170, 9212], 9⟩, [⟨![456, 456, 456, 456, 676, 1100], 1⟩, ⟨![456, 456, 456, 456, 762, 1014], 1⟩, ⟨![456, 456, 456, 542, 676, 1014], 1⟩, ⟨![955, 955, 955, 955, 1352, 2028], 2⟩, ⟨![1368, 1454, 1454, 1454, 2028, 3042], 3⟩, ⟨![456, 456, 499, 499, 676, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0785 w150MassD6Chunk0785_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158316841710289407564299704449793687317023675941529228969246699157524274681549833633792⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0457_fast : w150D6Packet0457.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0457_checked : w150D6Packet0457.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0457_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0457_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0457) 32651735040000000000000 4349289615000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0458 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2787, 2957, 3059, 3110, 4818, 4869], 6⟩, [⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 456, 888, 888], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0785 w150MassD6Chunk0785_checked ⟨3, by decide⟩],
    161390602950985728260060282036094201145266653127046348805933139865381275533088193401496640112128747782094357682976718848⟩,
  ⟨⟨⟨![2787, 2889, 2991, 3144, 4818, 4971], 6⟩, [⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 456, 888, 888], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0785 w150MassD6Chunk0785_checked ⟨4, by decide⟩],
    161390602950985728260060282036094201145266653127046348805933139865381278456091468063302476519459727588432728861251207168⟩,
  ⟨⟨⟨![2787, 2838, 2940, 3297, 4818, 4920], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 456, 888, 888], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨0, by decide⟩],
    161390602950985728260060282036094201145266653127046348805933139865381278455377844216949496737386909632236656480147734528⟩,
  ⟨⟨⟨![2787, 2838, 2991, 3093, 4818, 5073], 6⟩, [⟨![456, 456, 507, 507, 786, 888], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 456, 888, 888], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨1, by decide⟩],
    161390602950985728260060282036094201145266653127046348805933139865381278456136069553699535230441598568519222590856757248⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0458_fast : w150D6Packet0458.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0458_checked : w150D6Packet0458.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0458_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0458_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0458) 32651735040000000000000 2691196957800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0459 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5112, 5193, 5289, 5481, 8838, 9687], 11⟩, [⟨![456, 456, 456, 456, 876, 900], 1⟩, ⟨![456, 456, 456, 456, 888, 888], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 558, 786, 888], 1⟩, ⟨![456, 456, 507, 507, 786, 888], 1⟩, ⟨![456, 507, 507, 507, 786, 837], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 2, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28572⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨6, by decide⟩],
    161390602950985728260060282036094201145266653127046348805933139865381278456136243778270749713827574962864661344139870208⟩,
  ⟨⟨⟨![5556, 5612, 5696, 5864, 9600, 10872], 12⟩, [⟨![456, 456, 456, 456, 876, 900], 1⟩, ⟨![456, 456, 456, 456, 864, 912], 1⟩, ⟨![456, 456, 456, 534, 786, 912], 1⟩, ⟨![456, 456, 495, 495, 786, 912], 1⟩, ⟨![951, 951, 951, 951, 1572, 1824], 2⟩, ⟨![456, 482, 482, 482, 786, 912], 1⟩, ⟨![456, 456, 456, 546, 786, 900], 1⟩, ⟨![456, 456, 501, 501, 786, 900], 1⟩, ⟨![957, 957, 957, 957, 1572, 1800], 2⟩, ⟨![456, 486, 486, 486, 786, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨38748, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0786 w150MassD6Chunk0786_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨1, by decide⟩],
    161390602950985728260060282036094201145148082027667337021819403176732382038494495313973133776251170396840558299388575744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0459_fast : w150D6Packet0459.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0459_checked : w150D6Packet0459.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0459_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0459_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0459) 32651735040000000000000 566910932400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0460 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3231, 3257, 3296, 3374, 5580, 6462], 7⟩, [⟨![456, 456, 456, 456, 786, 990], 1⟩, ⟨![456, 456, 456, 456, 864, 912], 1⟩, ⟨![456, 456, 456, 534, 786, 912], 1⟩, ⟨![456, 456, 495, 495, 786, 912], 1⟩, ⟨![951, 951, 951, 951, 1572, 1824], 2⟩, ⟨![456, 482, 482, 482, 786, 912], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨2, by decide⟩],
    161390602950985728260060282036094201145088796477977831129762534832407933829673621081824325807462968113828506777012928512⟩,
  ⟨⟨⟨![6024, 6312, 6888, 7956, 7992, 8028], 12⟩, [⟨![540, 540, 540, 660, 660, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![528, 528, 528, 672, 672, 672], 1⟩, ⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 29700⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9900⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 24⟩, ⟨0, 9⟩], ⟨0, 39600⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 13200⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0787 w150MassD6Chunk0787_checked ⟨12, by decide⟩],
    161390602950985728260058146049113980439322149600567740247153346225030256582660444813937863251266657131177860885676818432⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0460_fast : w150D6Packet0460.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0460_checked : w150D6Packet0460.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0460_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0460_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0460) 32651735040000000000000 81194999400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0461 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5544, 6372, 7356, 7944, 7968, 8016], 12⟩, [⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 7, 4, 10, 5], ![0, 9, 8, 7, 4, 5], ![0, 2, 7, 4, 10, 5], ![0, 2, 3, 4, 10, 5], ![0, 2, 3, 10, 11, 6], ![0, 2, 3, 10, 5, 6]], [
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨5928, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 16488⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 16488⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨40296, 0⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 27864⟩⟩, [4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 27864⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 48984⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 44616⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4, 4, 4], [1, 2, 3, 3, 4, 4, 4, 4], [2, 3, 3, 4, 4, 4, 4], [3, 3, 4, 4, 4, 4], [5, 6, 6, 6, 6], [6, 6, 6, 6], [7, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨9, by decide⟩],
    161390602950985728260058146049113980439322149600567524567579996465708425550888570169860771113520282751753831530809524224⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0461_fast : w150D6Packet0461.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0461_checked : w150D6Packet0461.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0461_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0461_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0461) 32651735040000000000000 11589350400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0462 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4656, 5262, 6090, 6624, 6672, 6696], 10⟩, [⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 29232⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 25200⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 39792⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 7008⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨14, by decide⟩],
    161390602950985728260058146049113980439322149600567524567580009019911896324250097841439617528853114956455713259623809024⟩,
  ⟨⟨⟨![4704, 5268, 6060, 6624, 6648, 6696], 10⟩, [⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨1, 0⟩], ⟨0, 10608⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨6396, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 21600⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 13⟩], ⟨0, 10608⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨3, by decide⟩],
    161390602950985728260058146049113980439322149600567524567580009019911899247253372503245453936184094762794084437898297344⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0462_fast : w150D6Packet0462.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0462_checked : w150D6Packet0462.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0462_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0462_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0462) 32651735040000000000000 7558272000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0463Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7656, 8382, 9594, 10608, 10656, 10704], 16⟩, [⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 6, 7], ![0, 1, 3, 4, 5, 7], ![0, 1, 3, 8, 6, 7], ![0, 9, 1, 8, 6, 7], ![0, 9, 10, 1, 6, 7], ![0, 9, 10, 11, 6, 7], ![0, 9, 10, 11, 12, 7], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 4, 6, 7], ![0, 13, 1, 4, 5, 7], ![0, 13, 10, 1, 6, 7], ![0, 13, 10, 11, 6, 7], ![0, 13, 10, 11, 12, 7], ![0, 13, 14, 4, 6, 7], ![0, 13, 14, 4, 5, 7], ![0, 13, 14, 15, 5, 7], ![0, 13, 14, 15, 12, 7], ![0, 13, 14, 11, 6, 7], ![0, 13, 14, 11, 12, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 6396⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 15204⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨15204, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 10⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 26352⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [5, 8, 9, 10, 11], [6, 7, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 12, 14, 15, 18], [7, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 8⟩], ⟨0, 38844⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 10⟩, ⟨0, 11⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 17244⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨10, 0⟩, ⟨11, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩], ⟨17244, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 10⟩, ⟨0, 8⟩, ⟨0, 24⟩, ⟨0, 9⟩], ⟨0, 36252⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 12⟩], ⟨0, 20484⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 12528⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7812⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 9, 6, 6, 6, 6, 6, 6], [10, 9, 9, 9, 6, 6, 6, 6, 6, 6], [9, 9, 9, 6, 6, 6, 6, 6, 6], [6, 6, 11, 11, 11, 11, 11, 11], [7, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11], [12, 7, 7, 13, 13], [7, 7, 13, 13], [14, 15, 15], [15, 15], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨6, by decide⟩],
    161390602950985728260058146049113980439322149600567524567580009019911899246539748656892474154111276806598012056794824704⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_misc : w150D6Packet0463Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_vertices01 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_vertices02 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_vertices03 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_vertices04 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_vertices_all : sliceLedger w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_vertices01, w150D6Packet0463_vertices02, w150D6Packet0463_vertices03, w150D6Packet0463_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_vertices_all_standard : sliceLedger w150D6Packet0463Packet.geometry.vertices (w150D6Packet0463Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0463_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_planes01 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_planes02 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_planes03 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_planes04 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_planes05 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_planes06 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_planes_all : sliceLedger w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_planes01, w150D6Packet0463_planes02, w150D6Packet0463_planes03, w150D6Packet0463_planes04, w150D6Packet0463_planes05, w150D6Packet0463_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_pairs01 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_pairs02 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_pairs03 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_pairs04 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_pairs05 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_pairs_all : sliceLedger (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_pairs01, w150D6Packet0463_pairs02, w150D6Packet0463_pairs03, w150D6Packet0463_pairs04, w150D6Packet0463_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes01 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes02 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes03 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes04 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes05 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes06 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes07 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volumes_all : sliceLedger (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_volumes01, w150D6Packet0463_volumes02, w150D6Packet0463_volumes03, w150D6Packet0463_volumes04, w150D6Packet0463_volumes05, w150D6Packet0463_volumes06, w150D6Packet0463_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0463 : List (ChamberPacket 5) := [w150D6Packet0463Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_checked : w150D6Packet0463.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0463_misc w150D6Packet0463_vertices_all_standard w150D6Packet0463_planes_all w150D6Packet0463_pairs_all w150D6Packet0463_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0463_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0463) 32651735040000000000000 17523993600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0464 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3720, 3900, 5244, 5292, 5304, 5340], 8⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 7, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨9, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406601183814708172957431657134545559034197558476250268697624576⟩,
  ⟨⟨⟨![3744, 3852, 5232, 5292, 5328, 5352], 8⟩, [⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 7, 1, 3, 5, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6516⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨12, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018178946318959328713391974367029763178131997511909376⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0464_fast : w150D6Packet0464.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0464_checked : w150D6Packet0464.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0464_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0464_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0464) 32651735040000000000000 1231718400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0465 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4716, 4812, 6516, 6618, 6642, 6696], 10⟩, [⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 8, 2, 6, 5, 7], ![0, 9, 1, 3, 4, 5], ![0, 9, 1, 3, 6, 5], ![0, 9, 1, 6, 5, 7], ![0, 9, 8, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6516⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0, 1, 2], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 204⟩⟩, [3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1800, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [4, 5, 6], [7]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [4, 4, 4, 4], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨20, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018181869322233990519228381698009569516503175786397696⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0465_fast : w150D6Packet0465.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0465_checked : w150D6Packet0465.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0465_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0465_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0465) 32651735040000000000000 615859200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0466 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6186, 6246, 8388, 8622, 8658, 8700], 13⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 2, 8, 7, 6], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 3, 7, 6], ![0, 9, 2, 8, 7, 6], ![0, 9, 10, 3, 5, 6], ![0, 9, 10, 3, 7, 6], ![0, 9, 10, 11, 5, 6], ![0, 9, 1, 8, 7, 6], ![0, 9, 12, 1, 7, 6], ![0, 9, 12, 10, 7, 6], ![0, 9, 12, 10, 11, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨6540, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6540, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3600, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8772⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 8772⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8], [5, 9, 8, 8, 8, 8], [9, 8, 8, 8, 8], [8, 8, 8, 8], [10, 10, 10], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨3, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018181868608610144166248599625191613320430794682925056⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0466_fast : w150D6Packet0466.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0466_checked : w150D6Packet0466.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0466_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0466_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0466) 32651735040000000000000 1763596800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0467 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2838, 2850, 3948, 3966, 3978, 4020], 6⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨4, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018181869366835480916287092679880549602996905391947776⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0467_fast : w150D6Packet0467.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0467_checked : w150D6Packet0467.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0467_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0467_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0467) 32651735040000000000000 27993600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0468Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12108, 12588, 13548, 15936, 16032, 16188], 24⟩, [⟨![528, 528, 528, 672, 672, 672], 1⟩, ⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 9, 4, 5], ![0, 10, 11, 12, 2, 7], ![0, 10, 11, 12, 13, 7], ![0, 10, 11, 1, 2, 7], ![0, 10, 14, 2, 4, 5], ![0, 10, 14, 2, 7, 5], ![0, 10, 14, 12, 2, 7], ![0, 10, 14, 12, 13, 7], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 13, 7], ![0, 16, 14, 2, 4, 5], ![0, 16, 14, 2, 7, 5], ![0, 16, 14, 12, 2, 7], ![0, 16, 14, 12, 13, 7], ![0, 16, 14, 15, 7, 5], ![0, 16, 14, 15, 13, 7], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 7, 6, 5], ![0, 16, 17, 15, 7, 5], ![0, 16, 17, 15, 13, 7], ![0, 16, 17, 7, 6, 5]], [
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 41⟩], ⟨0, 0⟩⟩, [0, 3, 24], [1, 4, 25]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨147, 0⟩, ⟨141, 0⟩, ⟨135, 0⟩, ⟨100, 0⟩], ⟨381264, 0⟩⟩, [0, 1, 24, 25], [2, 26]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 144⟩, ⟨0, 144⟩, ⟨0, 135⟩, ⟨0, 100⟩], ⟨0, 381264⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨44976, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨0, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨129, 0⟩, ⟨123, 0⟩, ⟨123, 0⟩, ⟨82, 0⟩], ⟨332592, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 123⟩, ⟨0, 82⟩], ⟨0, 332592⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 8, 12, 13, 16, 18, 19, 22, 27], [9, 10, 11, 14, 15, 17, 20, 21, 23, 28]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨4416, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨102480, 0⟩⟩, [9, 14, 20], [10, 15, 21]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 102480⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨13248, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [12, 13, 18, 19], [16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨13248, 0⟩⟩, [14, 15, 20, 21], [16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8112⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨13248, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨134928, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [12, 13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [13, 13, 13, 13, 13, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [6, 8, 8, 14, 14, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 8, 14, 14, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [6, 8, 8, 14, 14, 16, 16, 16, 17, 17, 17], [8, 8, 14, 14, 16, 16, 16, 17, 17, 17], [11, 15, 15, 16, 16, 16, 17, 17, 17], [15, 15, 16, 16, 16, 17, 17, 17], [8, 16, 16, 16, 17, 17, 17], [16, 16, 16, 17, 17, 17], [0, 1, 18, 18, 18], [1, 18, 18, 18], [18, 18, 18], [8, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0792 w150MassD6Chunk0792_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨6, by decide⟩],
    161390602950985728260058146049113980438373580805535645974243452715839085241526457099556935750655420602985036527666462720⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_misc : w150D6Packet0468Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_vertices01 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_vertices02 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_vertices03 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_vertices04 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_vertices05 : sliceAll w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_vertices_all : sliceLedger w150D6Packet0468Packet.geometry.vertices (fastVertexTest w150D6Packet0468Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_vertices01, w150D6Packet0468_vertices02, w150D6Packet0468_vertices03, w150D6Packet0468_vertices04, w150D6Packet0468_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_vertices_all_standard : sliceLedger w150D6Packet0468Packet.geometry.vertices (w150D6Packet0468Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0468_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes01 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes02 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes03 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes04 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes05 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes06 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes07 : sliceAll w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 18 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_planes_all : sliceLedger w150D6Packet0468Packet.geometry.planes (fun G => G.check w150D6Packet0468Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_planes01, w150D6Packet0468_planes02, w150D6Packet0468_planes03, w150D6Packet0468_planes04, w150D6Packet0468_planes05, w150D6Packet0468_planes06, w150D6Packet0468_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs01 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs02 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs03 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs04 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs05 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs06 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs07 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs08 : sliceAll (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_pairs_all : sliceLedger (List.range w150D6Packet0468Packet.geometry.faces.length) w150D6Packet0468Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_pairs01, w150D6Packet0468_pairs02, w150D6Packet0468_pairs03, w150D6Packet0468_pairs04, w150D6Packet0468_pairs05, w150D6Packet0468_pairs06, w150D6Packet0468_pairs07, w150D6Packet0468_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes01 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes02 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes03 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes04 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes05 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes06 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes07 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes08 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes09 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes10 : sliceAll (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volumes_all : sliceLedger (List.finRange w150D6Packet0468Packet.masses.length) (w150D6Packet0468Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0468_volumes01, w150D6Packet0468_volumes02, w150D6Packet0468_volumes03, w150D6Packet0468_volumes04, w150D6Packet0468_volumes05, w150D6Packet0468_volumes06, w150D6Packet0468_volumes07, w150D6Packet0468_volumes08, w150D6Packet0468_volumes09, w150D6Packet0468_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0468 : List (ChamberPacket 5) := [w150D6Packet0468Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_checked : w150D6Packet0468.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0468_misc w150D6Packet0468_vertices_all_standard w150D6Packet0468_planes_all w150D6Packet0468_pairs_all w150D6Packet0468_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0468_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0468) 32651735040000000000000 33308928000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0469Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7336, 8420, 9820, 10600, 10640, 10784], 16⟩, [⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 9, 10, 3, 4, 5], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 6, 4, 7], ![0, 13, 14, 12, 4, 7], ![0, 13, 14, 12, 15, 7], ![0, 13, 14, 11, 3, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 4, 7, 8], ![0, 13, 6, 4, 8, 5], ![0, 13, 10, 11, 3, 4], ![0, 13, 10, 11, 12, 4], ![0, 13, 10, 3, 4, 5]], [
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨49716, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨62520, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨45, 0⟩], ⟨18696, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 18696⟩⟩, [2, 15], [3, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 13716⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [5, 8, 9, 12, 17], [6, 10, 11, 13, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [5, 6, 8, 9, 10, 11, 12, 13, 17, 18], [7, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨18696, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨46, 0⟩, ⟨48, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨138984, 0⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨27432, 0⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨27, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨82056, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨37992, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 88⟩, ⟨0, 92⟩, ⟨0, 135⟩, ⟨0, 90⟩], ⟨0, 295044⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨44, 0⟩, ⟨46, 0⟩, ⟨44, 0⟩, ⟨45, 0⟩], ⟨132012, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 6, 6, 9, 9, 7, 7, 7, 10, 10, 10], [6, 6, 9, 9, 7, 7, 7, 10, 10, 10], [11, 12, 12, 7, 7, 7, 10, 10, 10], [12, 12, 7, 7, 7, 10, 10, 10], [6, 7, 7, 7, 10, 10, 10], [7, 7, 7, 10, 10, 10], [13, 13, 14, 14, 14], [4, 14, 14, 14], [14, 14, 14], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨13, by decide⟩],
    161390602950985728260058146049113980438373580805535430294670102956517254209754582455479843612909046223561007172799168512⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_misc : w150D6Packet0469Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_vertices01 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_vertices02 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_vertices03 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_vertices04 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_vertices_all : sliceLedger w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_vertices01, w150D6Packet0469_vertices02, w150D6Packet0469_vertices03, w150D6Packet0469_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_vertices_all_standard : sliceLedger w150D6Packet0469Packet.geometry.vertices (w150D6Packet0469Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0469_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_planes01 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_planes02 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_planes03 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_planes04 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_planes05 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_planes_all : sliceLedger w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_planes01, w150D6Packet0469_planes02, w150D6Packet0469_planes03, w150D6Packet0469_planes04, w150D6Packet0469_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_pairs01 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_pairs02 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_pairs03 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_pairs04 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_pairs05 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_pairs_all : sliceLedger (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_pairs01, w150D6Packet0469_pairs02, w150D6Packet0469_pairs03, w150D6Packet0469_pairs04, w150D6Packet0469_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes01 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes02 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes03 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes04 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes05 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes06 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes07 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volumes_all : sliceLedger (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_volumes01, w150D6Packet0469_volumes02, w150D6Packet0469_volumes03, w150D6Packet0469_volumes04, w150D6Packet0469_volumes05, w150D6Packet0469_volumes06, w150D6Packet0469_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0469 : List (ChamberPacket 5) := [w150D6Packet0469Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_checked : w150D6Packet0469.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0469_misc w150D6Packet0469_vertices_all_standard w150D6Packet0469_planes_all w150D6Packet0469_pairs_all w150D6Packet0469_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0469_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0469) 32651735040000000000000 3272371200 = true := by decide +kernel

end Goldbach.DS7.Finite
