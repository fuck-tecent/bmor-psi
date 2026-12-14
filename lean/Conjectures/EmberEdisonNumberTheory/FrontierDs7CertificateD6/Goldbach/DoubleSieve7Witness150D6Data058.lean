import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data026
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data027

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data058 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0177 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5305, 5475, 5577, 5866, 6359, 11018], 11⟩, [⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085287383181038377021798441224812198800100319444336640⟩,
  ⟨⟨⟨![4883, 4934, 5036, 5393, 5716, 10038], 10⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085293229187587700633471255944800250818344876379209728⟩,
  ⟨⟨⟨![6302, 6421, 6608, 6846, 7611, 13012], 13⟩, [⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085193847076249199235033405396727282506456968936292352⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0177_fast : w150D6Packet0177.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0177_checked : w150D6Packet0177.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0177_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0177_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0177) 32651735040000000000000 269119695780 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0178 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6843, 6962, 7047, 7285, 8288, 13975], 14⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 7, 8, 5], ![0, 6, 2, 7, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847061248604250219685823184233097508423878897039797387264⟩,
  ⟨⟨⟨![2787, 3008, 3110, 3416, 3484, 5795], 6⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0244 w150MassD6Chunk0244_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359487329118509127536550466214845760889996795835318272⟩,
  ⟨⟨⟨![4815, 4934, 5036, 5546, 5818, 9851], 10⟩, [⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0244 w150MassD6Chunk0244_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766428875841564470694243296880510170307271052345999360⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0178_fast : w150D6Packet0178.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0178_checked : w150D6Packet0178.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0178_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0178_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0178) 32651735040000000000000 1235190398580 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0179 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4849, 4900, 5002, 5580, 5784, 9885], 10⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0244 w150MassD6Chunk0244_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434721848113794305916111600498222325515609280872448⟩,
  ⟨⟨⟨![4815, 4985, 5291, 5546, 5818, 9545], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0244 w150MassD6Chunk0244_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359393793013719949749785430386760844596353445327273984⟩,
  ⟨⟨⟨![7333, 7401, 7741, 8200, 8744, 14581], 15⟩, [⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0244 w150MassD6Chunk0244_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0245 w150MassD6Chunk0245_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766335339736775292907478261052425254013627701837955072⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0179_fast : w150D6Packet0179.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0179_checked : w150D6Packet0179.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0179_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0179_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0179) 32651735040000000000000 1269692923680 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0180 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4866, 4968, 5325, 5580, 5784, 9477], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0245 w150MassD6Chunk0245_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611848329045444834459226700139736130293848189222095159296⟩,
  ⟨⟨⟨![4883, 5053, 5257, 5512, 5852, 9443], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0245 w150MassD6Chunk0245_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346335448550187690436337936258087541985968793516188368896⟩,
  ⟨⟨⟨![7908, 7976, 8214, 8673, 9387, 15442], 16⟩, [⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5], ![0, 6, 7, 1, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0245 w150MassD6Chunk0245_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0245 w150MassD6Chunk0245_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0246 w150MassD6Chunk0246_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454742390096910745779495629088753206395386067772699049984⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0180_fast : w150D6Packet0180.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0180_checked : w150D6Packet0180.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0180_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0180_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0180) 32651735040000000000000 1380101004000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0181 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4934, 5036, 5291, 5546, 5818, 9375], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0246 w150MassD6Chunk0246_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611824383802618804945814850967436911435220629292956254208⟩,
  ⟨⟨⟨![2974, 3076, 3127, 3416, 3484, 5523], 6⟩, [⟨![524, 524, 524, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0246 w150MassD6Chunk0246_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869214500576991808424984119371905016560875490443618531651008593920⟩,
  ⟨⟨⟨![5710, 5880, 5982, 6577, 7121, 11930], 12⟩, [⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 2, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3600, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0246 w150MassD6Chunk0246_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0246 w150MassD6Chunk0246_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085287337509112210431082247359661176416255955196444672⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0181_fast : w150D6Packet0181.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0181_checked : w150D6Packet0181.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0181_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0181_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0181) 32651735040000000000000 1518111104400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0182 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5288, 5339, 5441, 6104, 6478, 10950], 11⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085293183515661534042755062079649228434500512131317760⟩,
  ⟨⟨⟨![6707, 6826, 7013, 7557, 8373, 13924], 14⟩, [⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 8, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085193801404323032644317211531576260122612604688400384⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0182_fast : w150D6Packet0182.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0182_checked : w150D6Packet0182.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0182_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0182_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0182) 32651735040000000000000 1062677773080 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0183 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7248, 7367, 7452, 7996, 9050, 14887], 15⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847061248558578293519232468039232357401495052675549495296⟩,
  ⟨⟨⟨![2770, 2821, 2923, 3501, 3603, 5982], 6⟩, [⟨![456, 456, 456, 609, 609, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085293274859513867224187448572011233916808965727977472⟩,
  ⟨⟨⟨![4764, 4934, 5342, 5546, 5920, 9494], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346356400637660466260573304283849357896972098095479259136⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0183_fast : w150D6Packet0183.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0183_checked : w150D6Packet0183.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0183_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0183_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0183) 32651735040000000000000 2111554536120 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0184 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4798, 4866, 5308, 5512, 5954, 9562], 10⟩, [⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454763342184383521603730997114515022306389372351989940224⟩,
  ⟨⟨⟨![4815, 4917, 5376, 5580, 5886, 9426], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611845335890091580770050218993198727346223933872247144448⟩,
  ⟨⟨⟨![4832, 5002, 5308, 5512, 5954, 9392], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346332455394834436747161455111550139038344538166340354048⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0184_fast : w150D6Packet0184.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0184_checked : w150D6Packet0184.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0184_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0184_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0184) 32651735040000000000000 2318569686720 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0185 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5373, 5441, 5781, 5985, 6597, 10423], 11⟩, [⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454739396941557492090319147942215803447761812422851035136⟩,
  ⟨⟨⟨![4883, 4985, 5342, 5546, 5920, 9324], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611821390647265551256638369820899508487596373943108239360⟩,
  ⟨⟨⟨![4645, 4764, 5104, 5410, 6209, 9868], 10⟩, [⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4260⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4260⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2130⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847082200646051069343467836064994173312498357254840385536⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0185_fast : w150D6Packet0185.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0185_checked : w150D6Packet0185.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0185_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0185_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0185) 32651735040000000000000 3222535844340 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0186 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5186, 5305, 5543, 5849, 6886, 10831], 11⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 7404⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7404⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3702⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847058255403225039830055986892694954453870797325701480448⟩,
  ⟨⟨⟨![2787, 2889, 3280, 3484, 3586, 5574], 6⟩, [⟨![456, 456, 592, 592, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869304489107491263967887245073311489692378549722273671529564733440⟩,
  ⟨⟨⟨![2804, 3042, 3144, 3348, 3722, 5540], 6⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746345566207624401492317982281597974984446535168605248552960⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0186_fast : w150D6Packet0186.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0186_checked : w150D6Packet0186.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0186_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0186_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0186) 32651735040000000000000 4128802170300 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0187 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2855, 2991, 3093, 3297, 3773, 5591], 6⟩, [⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771453973149171124547661139974428640648855952442861759234048⟩,
  ⟨⟨⟨![4645, 4866, 5019, 5325, 6396, 9749], 10⟩, [⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771846292007632792095400876813379119799862061427764609679360⟩,
  ⟨⟨⟨![2906, 2974, 3076, 3280, 3841, 5523], 6⟩, [⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771441713184844197436794273198211438175387002529884290416640⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0187_fast : w150D6Packet0187.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0187_checked : w150D6Packet0187.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0187_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0187_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0187) 32651735040000000000000 3358245776400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0188 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5203, 5305, 5458, 5764, 7175, 10695], 11⟩, [⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![490, 490, 490, 490, 626, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 6492⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6492⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6492⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3246⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771834032043305864984534010037161917326393111514787140861952⟩,
  ⟨⟨⟨![3226, 3600, 3702, 3753, 3787, 7132], 7⟩, [⟨![912, 1065, 1065, 1065, 1065, 2028], 2⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289312174197263271807245870758822477516019096952972941734182912⟩,
  ⟨⟨⟨![2821, 3042, 3144, 3195, 3280, 6118], 6⟩, [⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604204818530301213916515308181683506370247198244864000⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0188_fast : w150D6Packet0188.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0188_checked : w150D6Packet0188.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0188_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0188_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0188) 32651735040000000000000 1656121204800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0189 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5863, 6016, 6118, 6424, 6475, 12304], 12⟩, [⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210664536850537528188122901671558388491755179737088⟩,
  ⟨⟨⟨![5407, 5458, 5560, 5934, 5985, 11256], 11⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210663109602844822228321071548103203334212340940800⟩,
  ⟨⟨⟨![6404, 6506, 6659, 6914, 6965, 13352], 13⟩, [⟨![507, 507, 524, 524, 524, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 7, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210664626053518322309347817214203249683704500453376⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0189_fast : w150D6Packet0189.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0189_checked : w150D6Packet0189.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0189_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0189_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0189) 32651735040000000000000 158711615460 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0190 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9041, 9143, 9194, 9449, 9500, 18473], 18⟩, [⟨![2586, 2586, 2586, 2586, 2586, 5070], 5⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![507, 507, 524, 524, 524, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![507, 507, 507, 507, 507, 1065], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 8, 1, 2, 6, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210664626401967465711870250142272120910679128408064⟩,
  ⟨⟨⟨![3243, 3481, 3583, 3634, 4025, 7234], 7⟩, [⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923063280197848953653354258660834512479232101095309312⟩,
  ⟨⟨⟨![4815, 4934, 5036, 5291, 5546, 10378], 10⟩, [⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069126204398277265027073380822564497476658030182400⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0190_fast : w150D6Packet0190.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0190_checked : w150D6Packet0190.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0190_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0190_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0190) 32651735040000000000000 848762117460 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0191 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2821, 2923, 3025, 3110, 3535, 6186], 6⟩, [⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0255 w150MassD6Chunk0255_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923063278770601260947394456830711057294074558256513024⟩,
  ⟨⟨⟨![5339, 5390, 5492, 5849, 6172, 11358], 11⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0255 w150MassD6Chunk0255_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0255 w150MassD6Chunk0255_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069124777150584559067271550699109312319115191386112⟩,
  ⟨⟨⟨![4849, 4917, 5053, 5257, 5512, 10412], 10⟩, [⟨![490, 490, 524, 524, 524, 1048], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0255 w150MassD6Chunk0255_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069126293601258059148298296365209358668607350898688⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0191_fast : w150D6Packet0191.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0191_checked : w150D6Packet0191.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0191_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0191_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0191) 32651735040000000000000 731453532120 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0192 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3328, 3379, 3532, 3566, 4195, 7200], 7⟩, [⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0255 w150MassD6Chunk0255_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674922969742665812083160629421002626141000431207748468736⟩,
  ⟨⟨⟨![4900, 4968, 5002, 5206, 5461, 10463], 10⟩, [⟨![507, 507, 507, 507, 507, 1065], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0256 w150MassD6Chunk0256_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069126293949707202550820729293278229895581978853376⟩,
  ⟨⟨⟨![3362, 3413, 3464, 3498, 4263, 7200], 7⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0256 w150MassD6Chunk0256_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674899024499839782569748780248703407282372871278609563648⟩,
  ⟨⟨⟨![4764, 4883, 4985, 5342, 5546, 10480], 10⟩, [⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0256 w150MassD6Chunk0256_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217548250610446459459873184569979785111626842112⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0192_fast : w150D6Packet0192.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0192_checked : w150D6Packet0192.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0192_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0192_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0192) 32651735040000000000000 910866662640 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0193 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4798, 4849, 4951, 5376, 5580, 10446], 10⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0256 w150MassD6Chunk0256_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069216121002917740499658043061114794627568788045824⟩,
  ⟨⟨⟨![4798, 4866, 5002, 5308, 5512, 10514], 10⟩, [⟨![490, 490, 524, 524, 524, 1048], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0256 w150MassD6Chunk0256_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217637453591240580684788727214840977060947558400⟩,
  ⟨⟨⟨![4849, 4917, 4951, 5257, 5461, 10565], 10⟩, [⟨![507, 507, 507, 507, 507, 1065], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0257 w150MassD6Chunk0257_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217637802040383983207221655283712204035575513088⟩,
  ⟨⟨⟨![2770, 2872, 2974, 3161, 3637, 6186], 6⟩, [⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0257 w150MassD6Chunk0257_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923063233098675094356678262965560034910230194008621056⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0193_fast : w150D6Packet0193.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0193_checked : w150D6Packet0193.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0193_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0193_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0193) 32651735040000000000000 1407703024080 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0194 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2804, 2855, 2957, 3212, 3586, 6186], 6⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0257 w150MassD6Chunk0257_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069079105224417968351077685548086928474750943494144⟩,
  ⟨⟨⟨![3277, 3328, 3481, 3617, 4297, 7200], 7⟩, [⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0257 w150MassD6Chunk0257_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674922969696993885916569913227137475118616586843500576768⟩,
  ⟨⟨⟨![3311, 3362, 3413, 3549, 4365, 7200], 7⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0257 w150MassD6Chunk0257_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674899024454167856403158064054838256259989026914361671680⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0194_fast : w150D6Packet0194.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0194_checked : w150D6Packet0194.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0194_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0194_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0194) 32651735040000000000000 552040401600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0195 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3226, 3277, 3379, 3855, 4161, 7302], 7⟩, [⟨![456, 456, 456, 609, 609, 1014], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5172, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0258 w150MassD6Chunk0258_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0258 w150MassD6Chunk0258_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069170449076751149783464177910092410783204540153856⟩,
  ⟨⟨⟨![2770, 2838, 3042, 3144, 3348, 6458], 6⟩, [⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 524, 524, 524, 1116], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0258 w150MassD6Chunk0258_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217638847387815407719096658590551321794536538112⟩,
  ⟨⟨⟨![2821, 2889, 2991, 3093, 3297, 6509], 6⟩, [⟨![507, 507, 507, 507, 507, 1065], 1⟩, ⟨![456, 456, 524, 524, 524, 1116], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0258 w150MassD6Chunk0258_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217639195836958810241529586659422548769164492800⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0195_fast : w150D6Packet0195.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0195_checked : w150D6Packet0195.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0195_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0195_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0195) 32651735040000000000000 2346171706800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0196 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3243, 3294, 3498, 3600, 4365, 7200], 7⟩, [⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0258 w150MassD6Chunk0258_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674919976541640632227393432080600072170992331493652561920⟩,
  ⟨⟨⟨![3277, 3328, 3430, 3532, 4433, 7200], 7⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674896031298814602713981582908300853312364771564513656832⟩,
  ⟨⟨⟨![2787, 2906, 2974, 3076, 3280, 6577], 6⟩, [⟨![456, 507, 507, 507, 507, 1116], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 524, 524, 524, 1116], 1⟩, ⟨![507, 507, 507, 507, 507, 1065], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217639201281455911789110862762902145692138995712⟩,
  ⟨⟨⟨![2770, 2855, 2906, 3008, 3875, 6186], 6⟩, [⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674129783528381658284802409394725698720555402003421855744⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0196_fast : w150D6Packet0196.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0196_checked : w150D6Packet0196.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0196_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0196_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0196) 32651735040000000000000 1104080803200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0197 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4815, 4866, 4934, 5036, 5240, 11109], 10⟩, [⟨![2484, 2484, 2484, 2484, 2484, 5580], 5⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 524, 524, 524, 1116], 1⟩, ⟨![456, 507, 507, 507, 507, 1116], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 507, 1065], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217639201621405971711103097258050801358837121024⟩,
  ⟨⟨⟨![3277, 3311, 3362, 3464, 4586, 7200], 7⟩, [⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 490, 490, 626, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337661869819201454547417935633177523225251605489025953038336⟩,
  ⟨⟨⟨![8604, 8703, 8835, 9033, 9429, 20196], 18⟩, [⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![456, 456, 456, 456, 648, 1128], 1⟩, ⟨![456, 456, 456, 552, 552, 1128], 1⟩, ⟨![456, 456, 520, 520, 520, 1128], 1⟩, ⟨![2472, 2472, 2472, 2472, 2472, 5640], 5⟩, ⟨![456, 504, 504, 504, 504, 1128], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 524, 524, 524, 1116], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 5580], 5⟩, ⟨![456, 507, 507, 507, 507, 1116], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨42024, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨42024, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨20, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨42024, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨9936, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721782681109827993450275120588841957165433983052734945752626719704067331996000452608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0197_fast : w150D6Packet0197.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0197_checked : w150D6Packet0197.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0197_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0197_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0197) 32651735040000000000000 746679017880 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0198 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6600, 6678, 6782, 6938, 7250, 16152], 14⟩, [⟨![456, 456, 456, 456, 648, 1128], 1⟩, ⟨![456, 456, 456, 456, 576, 1200], 1⟩, ⟨![456, 456, 456, 516, 516, 1200], 1⟩, ⟨![456, 456, 496, 496, 496, 1200], 1⟩, ⟨![480, 480, 480, 480, 480, 1200], 1⟩, ⟨![456, 486, 486, 486, 486, 1200], 1⟩, ⟨![456, 456, 456, 552, 552, 1128], 1⟩, ⟨![456, 456, 520, 520, 520, 1128], 1⟩, ⟨![2472, 2472, 2472, 2472, 2472, 5640], 5⟩, ⟨![456, 504, 504, 504, 504, 1128], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩], ⟨19200, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨14, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨19200, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨19200, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨12360, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721775270416116805213768012045801401139331373773716344756528194418690825555703496704⟩,
  ⟨⟨⟨![2760, 2790, 2830, 2890, 3010, 7320], 6⟩, [⟨![456, 456, 456, 456, 456, 1320], 1⟩, ⟨![456, 456, 456, 456, 576, 1200], 1⟩, ⟨![456, 456, 456, 516, 516, 1200], 1⟩, ⟨![456, 456, 496, 496, 496, 1200], 1⟩, ⟨![480, 480, 480, 480, 480, 1200], 1⟩, ⟨![456, 486, 486, 486, 486, 1200], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721771565069261211095514457774281123126280069134207044258478931776002572335555018752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0198_fast : w150D6Packet0198.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0198_checked : w150D6Packet0198.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0198_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0198_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0198) 32651735040000000000000 978447237120 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0199Packet : ChamberPacket 5 :=
  ⟨⟨⟨![6948, 8406, 9162, 9540, 9936, 10008], 15⟩, [⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 1, 2, 3, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 9, 7, 5], ![0, 10, 11, 2, 3, 5], ![0, 10, 11, 2, 7, 5], ![0, 10, 11, 12, 3, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 12, 3, 5], ![0, 13, 11, 2, 3, 5], ![0, 13, 11, 2, 7, 5], ![0, 13, 11, 12, 3, 5]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 49896⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 30⟩], ⟨0, 49896⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15], [6, 7, 8, 9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [1, 4, 13], [2, 5, 14]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨5472, 0⟩⟩, [6, 9, 17], [7, 10, 18]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨5472, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩], ⟨41412, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [9, 10, 17, 18], [11, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [12, 13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 41412⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [6, 10, 9, 9, 9, 9, 9, 9, 9, 9], [10, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [0, 0, 11, 11, 2, 2, 2], [4, 11, 11, 2, 2, 2], [11, 11, 2, 2, 2], [2, 12, 12, 12], [12, 12, 12], [6, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901349404544622273694172350745004509375552617531053303809492693611092578410120051949568⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_misc : w150D6Packet0199Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_vertices01 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_vertices02 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_vertices03 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_vertices04 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_vertices_all : sliceLedger w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_vertices01, w150D6Packet0199_vertices02, w150D6Packet0199_vertices03, w150D6Packet0199_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_vertices_all_standard : sliceLedger w150D6Packet0199Packet.geometry.vertices (w150D6Packet0199Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0199_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_planes01 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_planes02 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_planes03 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_planes04 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_planes05 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_planes_all : sliceLedger w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_planes01, w150D6Packet0199_planes02, w150D6Packet0199_planes03, w150D6Packet0199_planes04, w150D6Packet0199_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_pairs01 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_pairs02 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_pairs03 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_pairs04 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_pairs05 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_pairs_all : sliceLedger (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_pairs01, w150D6Packet0199_pairs02, w150D6Packet0199_pairs03, w150D6Packet0199_pairs04, w150D6Packet0199_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes01 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes02 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes03 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes04 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes05 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes06 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes07 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volumes_all : sliceLedger (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_volumes01, w150D6Packet0199_volumes02, w150D6Packet0199_volumes03, w150D6Packet0199_volumes04, w150D6Packet0199_volumes05, w150D6Packet0199_volumes06, w150D6Packet0199_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0199 : List (ChamberPacket 5) := [w150D6Packet0199Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_checked : w150D6Packet0199.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0199_misc w150D6Packet0199_vertices_all_standard w150D6Packet0199_planes_all w150D6Packet0199_pairs_all w150D6Packet0199_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0199_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0199) 32651735040000000000000 90419328000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0200 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5832, 6768, 7200, 7416, 7968, 8016], 12⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 7, 6, 5], ![0, 10, 1, 8, 6, 5], ![0, 10, 1, 8, 9, 5], ![0, 10, 11, 7, 6, 5]], [
      ⟨⟨![⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 24⟩], ⟨0, 43200⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 24⟩], ⟨0, 43200⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨4416, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨13248, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 24⟩], ⟨0, 39852⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901349404544622273694172350757558712846325979058724882655908026443297280291848866234368⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0200_fast : w150D6Packet0200.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0200_checked : w150D6Packet0200.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0200_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0200_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0200) 32651735040000000000000 166281984000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0201 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6234, 6432, 6828, 7722, 7968, 8016], 12⟩, [⟨![540, 540, 540, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩, ⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 11, 7, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 4, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨39600, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨31020, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9900⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨31020, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩], ⟨38280, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0264 w150MassD6Chunk0264_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901349404544622273909799267948929552613235430391855545685470992437771727883847763755008⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0201_fast : w150D6Packet0201.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0201_checked : w150D6Packet0201.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0201_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0201_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0201) 32651735040000000000000 126251136000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0202 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6528, 7530, 8574, 9168, 9264, 9336], 14⟩, [⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 7, 2, 6, 5], ![0, 8, 2, 3, 4, 5], ![0, 8, 2, 3, 6, 5], ![0, 8, 3, 9, 4, 5], ![0, 8, 3, 9, 10, 5], ![0, 8, 3, 6, 10, 5], ![0, 8, 3, 6, 11, 10], ![0, 8, 3, 12, 9, 10], ![0, 8, 3, 12, 11, 10], ![0, 13, 7, 2, 6, 5], ![0, 13, 8, 2, 6, 5], ![0, 13, 8, 6, 10, 5], ![0, 13, 8, 6, 11, 10]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [0, 3, 5, 6, 9], [1, 4, 7, 8, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [2, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 27864⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 40296⟩⟩, [0, 1, 2], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 47664⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 48⟩], ⟨0, 74124⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨11, 0⟩, ⟨0, 30⟩], ⟨0, 31824⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨44616, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨16488, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨6588, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨14508, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [0, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [5, 0, 0, 6, 6, 1, 1, 1, 1], [0, 0, 6, 6, 1, 1, 1, 1], [7, 8, 8, 1, 1, 1, 1], [8, 8, 1, 1, 1, 1], [0, 1, 1, 1, 1], [1, 1, 1, 1], [9, 9, 9], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0265 w150MassD6Chunk0265_checked ⟨16, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694599170230782203658517211468593333246063392303854492896460800⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0202_fast : w150D6Packet0202.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0202_checked : w150D6Packet0202.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0202_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0202_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0202) 32651735040000000000000 24354432000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0203Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8904, 9852, 10740, 11328, 11952, 12024], 18⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 6], ![0, 1, 10, 2, 4, 5], ![0, 1, 10, 2, 9, 5], ![0, 11, 1, 2, 7, 8], ![0, 11, 1, 2, 9, 8], ![0, 11, 1, 10, 2, 9], ![0, 11, 12, 1, 7, 8], ![0, 13, 14, 11, 9, 8], ![0, 13, 14, 11, 12, 8], ![0, 13, 14, 15, 9, 8], ![0, 13, 1, 9, 6, 5], ![0, 13, 1, 9, 8, 6], ![0, 13, 1, 10, 9, 5], ![0, 13, 16, 15, 9, 8], ![0, 13, 16, 9, 6, 5], ![0, 13, 16, 9, 8, 6], ![0, 13, 11, 1, 9, 8], ![0, 13, 11, 1, 10, 9], ![0, 13, 11, 12, 1, 8], ![0, 17, 11, 2, 7, 8], ![0, 17, 11, 2, 9, 8], ![0, 17, 11, 12, 7, 8], ![0, 17, 14, 11, 9, 8], ![0, 17, 14, 11, 12, 8], ![0, 17, 14, 15, 9, 8]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 48⟩], ⟨0, 74124⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨12276, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 49860⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨12132, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 17460⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 99⟩, ⟨0, 130⟩, ⟨0, 112⟩, ⟨0, 121⟩, ⟨0, 99⟩], ⟨0, 329472⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 52⟩, ⟨0, 58⟩, ⟨0, 16⟩, ⟨0, 45⟩], ⟨0, 106236⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 143⟩, ⟨26, 0⟩, ⟨52, 0⟩, ⟨0, 109⟩, ⟨0, 143⟩], ⟨0, 188784⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨195, 0⟩, ⟨221, 0⟩, ⟨60, 0⟩, ⟨195, 0⟩], ⟨419616, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 169⟩, ⟨0, 195⟩, ⟨0, 56⟩, ⟨0, 0⟩], ⟨0, 244440⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 39384⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 26040⟩⟩, [8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨44568, 0⟩⟩, [12, 27], [13, 28]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 44568⟩⟩, [12, 13, 27, 28], [14, 29]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩], ⟨0, 30888⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [12, 13, 14], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 21456⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨14508, 0⟩⟩, [15, 19], [16, 20]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩], ⟨42084, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 24⟩], ⟨0, 39852⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩], ⟨49284, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 19224⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨66024, 0⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 44568⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨9240, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 12⟩], ⟨0, 35328⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [20, 21, 22, 22, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19], [21, 22, 22, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19], [22, 22, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19], [24, 24, 25, 25, 25, 19, 19, 19, 19, 19, 19], [20, 25, 25, 25, 19, 19, 19, 19, 19, 19], [25, 25, 25, 19, 19, 19, 19, 19, 19], [26, 27, 19, 19, 19, 19, 19, 19], [27, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [28, 29, 30, 30, 30], [29, 30, 30, 30], [30, 30, 30], [14, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0266 w150MassD6Chunk0266_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0267 w150MassD6Chunk0267_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694611724434252977020044883047439748578895597005736221710745600⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_misc : w150D6Packet0203Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_vertices01 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_vertices02 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_vertices03 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_vertices04 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_vertices05 : sliceAll w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_vertices_all : sliceLedger w150D6Packet0203Packet.geometry.vertices (fastVertexTest w150D6Packet0203Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_vertices01, w150D6Packet0203_vertices02, w150D6Packet0203_vertices03, w150D6Packet0203_vertices04, w150D6Packet0203_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_vertices_all_standard : sliceLedger w150D6Packet0203Packet.geometry.vertices (w150D6Packet0203Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0203_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes01 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes02 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes03 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes04 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes05 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes06 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes07 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes08 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes09 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes10 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes11 : sliceAll w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_planes_all : sliceLedger w150D6Packet0203Packet.geometry.planes (fun G => G.check w150D6Packet0203Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_planes01, w150D6Packet0203_planes02, w150D6Packet0203_planes03, w150D6Packet0203_planes04, w150D6Packet0203_planes05, w150D6Packet0203_planes06, w150D6Packet0203_planes07, w150D6Packet0203_planes08, w150D6Packet0203_planes09, w150D6Packet0203_planes10, w150D6Packet0203_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs01 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs02 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs03 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs04 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs05 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs06 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs07 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs08 : sliceAll (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_pairs_all : sliceLedger (List.range w150D6Packet0203Packet.geometry.faces.length) w150D6Packet0203Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_pairs01, w150D6Packet0203_pairs02, w150D6Packet0203_pairs03, w150D6Packet0203_pairs04, w150D6Packet0203_pairs05, w150D6Packet0203_pairs06, w150D6Packet0203_pairs07, w150D6Packet0203_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes01 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes02 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes03 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes04 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes05 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes06 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes07 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes08 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes09 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes10 : sliceAll (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volumes_all : sliceLedger (List.finRange w150D6Packet0203Packet.masses.length) (w150D6Packet0203Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0203_volumes01, w150D6Packet0203_volumes02, w150D6Packet0203_volumes03, w150D6Packet0203_volumes04, w150D6Packet0203_volumes05, w150D6Packet0203_volumes06, w150D6Packet0203_volumes07, w150D6Packet0203_volumes08, w150D6Packet0203_volumes09, w150D6Packet0203_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0203 : List (ChamberPacket 5) := [w150D6Packet0203Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_checked : w150D6Packet0203.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0203_misc w150D6Packet0203_vertices_all_standard w150D6Packet0203_planes_all w150D6Packet0203_pairs_all w150D6Packet0203_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0203_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0203) 32651735040000000000000 172720512000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0204 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5988, 6504, 7104, 7620, 7956, 8028], 12⟩, [⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 11, 8, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨12, 0⟩], ⟨20280, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨10140, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 1⟩], ⟨11928, 0⟩⟩, [1, 2, 7, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 1⟩], ⟨11928, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694611724434255900023319544853276155909875403344107399985233920⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0204_fast : w150D6Packet0204.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0204_checked : w150D6Packet0204.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0204_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0204_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0204) 32651735040000000000000 43809984000 = true := by decide +kernel

end Goldbach.DS7.Finite
