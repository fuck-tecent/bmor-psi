import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD7.Goldbach.DoubleSieve7Witness150D7Data004
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD7.Goldbach.DoubleSieve7Witness150D7Data005

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D7Data006 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0055 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6030, 6285, 6404, 6506, 6863, 7220, 7492], 13⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0025 w150MassD7Chunk0025_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606565542538921396868415746990091528335304395913135325988555286754982623898890802397867185012736⟩,
  ⟨⟨⟨![10964, 11219, 11355, 11559, 11831, 12562, 13310], 23⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0025 w150MassD7Chunk0025_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568088841662490544926498829194858879841985708224836482896566275197194544002462273645066584064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0055_fast : w150D7Packet0055.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0055_checked : w150D7Packet0055.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0055_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0055_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0055) 431982454579200000000000000000 3350333197310400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0056 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8936, 9191, 9327, 9633, 9905, 10432, 10976], 19⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0026 w150MassD7Chunk0026_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568088833891814976023582547202007919244825068821897569626735107292266431455630912893208231936⟩,
  ⟨⟨⟨![5996, 6251, 6438, 6540, 6863, 7186, 7526], 13⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0026 w150MassD7Chunk0026_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606567579574897731354502015435779931285713270345567889756957553530781568191378590603402027204608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0056_fast : w150D7Packet0056.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0056_checked : w150D7Packet0056.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0056_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0056_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0056) 431982454579200000000000000000 7226208856944000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0057 : List (ChamberPacket 6) := [
  ⟨⟨⟨![5050, 5339, 5390, 5492, 5849, 6138, 6342], 11⟩, [⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0027 w150MassD7Chunk0027_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606435172236435989758894566466033328233430729702127598289887204537546606153343635960095999787008⟩,
  ⟨⟨⟨![9984, 10273, 10341, 10579, 10783, 11446, 12194], 21⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0027 w150MassD7Chunk0027_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568096798834273101512773315309183724418106109481094271277487972115842098688780894315726503936⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0057_fast : w150D7Packet0057.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0057_checked : w150D7Packet0057.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0057_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0057_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0057) 431982454579200000000000000000 5025499795965600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0058 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7956, 8245, 8313, 8653, 8857, 9316, 9860], 17⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0028 w150MassD7Chunk0028_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568096791063597532609857033316332763820945470078155358007656804210913986141949533563868151808⟩,
  ⟨⟨⟨![7044, 7384, 7452, 7486, 7690, 8149, 8795], 15⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0028 w150MassD7Chunk0028_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568096798955689907276881274401863424992016862478184350639723997645502684135172487726611038208⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0058_fast : w150D7Packet0058.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0058_checked : w150D7Packet0058.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0058_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0058_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0058) 431982454579200000000000000000 6700666394620800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0059 : List (ChamberPacket 6) := [
  ⟨⟨⟨![17773, 17977, 18147, 18402, 19405, 20119, 21377], 37⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 3, 4, 8, 9, 6], ![0, 7, 3, 4, 8, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0029 w150MassD7Chunk0029_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0029 w150MassD7Chunk0029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0030 w150MassD7Chunk0030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0030 w150MassD7Chunk0030_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087726596238453861936553058570532131503650281579106102473933509374795420749134583576920064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0059_fast : w150D7Packet0059.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0059_checked : w150D7Packet0059.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0059_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0059_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0059) 431982454579200000000000000000 919699309065600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0060 : List (ChamberPacket 6) := [
  ⟨⟨⟨![15255, 15459, 15629, 15986, 16955, 17465, 18451], 32⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 8, 2, 3, 7, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0031 w150MassD7Chunk0031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0031 w150MassD7Chunk0031_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0032 w150MassD7Chunk0032_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087718825562884959020271065719571534343010878640192832642765604446682873917773831718567936⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0060_fast : w150D7Packet0060.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0060_checked : w150D7Packet0060.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0060_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0060_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0060) 431982454579200000000000000000 1708013002550400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0061 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11352, 11556, 11777, 11879, 12848, 13154, 13834], 24⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 2, 3, 4, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0032 w150MassD7Chunk0032_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0033 w150MassD7Chunk0033_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742552578459831479263437453159643642938002788287624632380163461189093748442796877464340537540608⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0061_fast : w150D7Packet0061.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0061_checked : w150D7Packet0061.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0061_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0061_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0061) 431982454579200000000000000000 2102169849292800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0062 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14343, 14547, 14785, 15040, 15601, 16281, 17403], 30⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 8, 1, 2, 3, 7, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0033 w150MassD7Chunk0033_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0034 w150MassD7Chunk0034_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0034 w150MassD7Chunk0034_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124762572572939948204998746973482540378082714142874504740709308319087908537340118419111936⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0062_fast : w150D7Packet0062.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0062_checked : w150D7Packet0062.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0062_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0062_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0062) 431982454579200000000000000000 1445241771388800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0063 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11825, 12029, 12267, 12624, 13151, 13627, 14477], 25⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0035 w150MassD7Chunk0035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0035 w150MassD7Chunk0035_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124754801897371045288716754122521943217443311203961234909541403390975361705979366560759808⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0063_fast : w150D7Packet0063.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0063_checked : w150D7Packet0063.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0063_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0063_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0063) 431982454579200000000000000000 2233555464873600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0064 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7922, 8126, 8415, 8517, 9044, 9316, 9860], 17⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0036 w150MassD7Chunk0036_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742554615495807813749523721605332045888411662720057196148565727964892692735284665669875379732480⟩,
  ⟨⟨⟨![7990, 8228, 8279, 8381, 9146, 9384, 9792], 17⟩, [⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0036 w150MassD7Chunk0036_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742422208157346072153916272635585442836129122076616904681495378971657730697249711026569352314880⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0064_fast : w150D7Packet0064.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0064_checked : w150D7Packet0064.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0064_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0064_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0064) 431982454579200000000000000000 3810182851843200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0065 : List (ChamberPacket 6) := [
  ⟨⟨⟨![10981, 11219, 11287, 11576, 11865, 12477, 13395], 23⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 4, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0037 w150MassD7Chunk0037_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0037 w150MassD7Chunk0037_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719744355496534479484861298327116498483970400662885662406226966642594855960789079031808⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0065_fast : w150D7Packet0065.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0065_checked : w150D7Packet0065.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0065_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0065_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0065) 431982454579200000000000000000 1708013002550400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0066 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8463, 8701, 8769, 9160, 9415, 9823, 10469], 18⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0038 w150MassD7Chunk0038_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132711973679927631563202868447366519337844567461749615831238322038530048024600037220679680⟩,
  ⟨⟨⟨![7078, 7367, 7435, 7469, 7707, 8115, 8829], 15⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0038 w150MassD7Chunk0038_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719865772302298587443953978027690409236967490742247898431756627228041247554199963566080⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0066_fast : w150D7Packet0066.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0066_checked : w150D7Packet0066.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0066_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0066_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0066) 431982454579200000000000000000 3810182851843200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0067 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6673, 6707, 6758, 6860, 7574, 7812, 8016], 14⟩, [⟨![963, 963, 963, 963, 1116, 1116, 1116], 2⟩, ⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0039 w150MassD7Chunk0039_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547740336283317579558401577384250654239605489520176889666724679760574726510662394409683901587914752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0067_fast : w150D7Packet0067.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0067_checked : w150D7Packet0067.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0067_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0067_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0067) 431982454579200000000000000000 1231740146070000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0068 : List (ChamberPacket 6) := [
  ⟨⟨⟨![13533, 13567, 13635, 14264, 14349, 14961, 16491], 28⟩, [⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 5, 6], ![0, 7, 8, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0039 w150MassD7Chunk0039_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0040 w150MassD7Chunk0040_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0040 w150MassD7Chunk0040_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217067591906321121640217218401020199287752071953312462238611219761904215695508876820480⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0068_fast : w150D7Packet0068.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0068_checked : w150D7Packet0068.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0068_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0068_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0068) 431982454579200000000000000000 1532832181776000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0069 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7619, 7653, 7721, 8248, 8299, 8707, 9353], 16⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0041 w150MassD7Chunk0041_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133209296916337418205358224367440423038648349133040042631070706291649357384334757018468352⟩,
  ⟨⟨⟨![8194, 8279, 8347, 8585, 8619, 9027, 10149], 17⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0041 w150MassD7Chunk0041_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217189008712085229599309898101594110040749162032674698264140880347350607288919761354752⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0069_fast : w150D7Packet0069.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0069_checked : w150D7Packet0069.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0069_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0069_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0069) 431982454579200000000000000000 2408736285648000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0070 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8701, 8752, 8871, 9075, 9109, 9517, 10775], 18⟩, [⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0042 w150MassD7Chunk0042_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196597262445484628056590552026692552789268365133382571368527196979511093152788250624⟩,
  ⟨⟨⟨![10729, 10780, 10831, 11035, 11069, 11477, 13279], 22⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0042 w150MassD7Chunk0042_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626905219887669236424390116458952518493072620500104378702393381486717363652919296⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0070_fast : w150D7Packet0070.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0070_checked : w150D7Packet0070.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0070_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0070_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0070) 431982454579200000000000000000 1576627386969600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0071 : List (ChamberPacket 6) := [
  ⟨⟨⟨![10423, 10627, 10729, 10780, 11783, 11987, 12871], 22⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0043 w150MassD7Chunk0043_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087726596238453861936553058570531935344221050745332232605514034135219917550526944075841536⟩,
  ⟨⟨⟨![10389, 10593, 10695, 10848, 11817, 12021, 12837], 22⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0043 w150MassD7Chunk0043_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087718825562884959020271065719571338183581647806418962774346129207107370719166192217489408⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0071_fast : w150D7Packet0071.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0071_checked : w150D7Packet0071.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0071_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0071_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0071) 431982454579200000000000000000 2364941080454400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0072 : List (ChamberPacket 6) := [
  ⟨⟨⟨![9882, 10086, 10239, 10341, 11310, 11514, 12228], 21⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0044 w150MassD7Chunk0044_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742552578459831479263437453159643642937806628858393798606293592769618508867293678856701036462080⟩,
  ⟨⟨⟨![7483, 7687, 7857, 7908, 8503, 8707, 9455], 16⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0044 w150MassD7Chunk0044_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124762572572939948204998746973482344218653483309100634872289833079512405338732478918033408⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0072_fast : w150D7Packet0072.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0072_checked : w150D7Packet0072.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0072_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0072_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0072) 431982454579200000000000000000 4926960584280000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0073 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7449, 7653, 7823, 7976, 8537, 8741, 9421], 16⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0045 w150MassD7Chunk0045_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124754801897371045288716754122521747058014080370187365041121928151399858507371727059681280⟩,
  ⟨⟨⟨![6942, 7146, 7367, 7469, 8030, 8234, 8812], 15⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0045 w150MassD7Chunk0045_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742554615495807813749523721605332045888215503290826362374695859545417453159781467062235878653952⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0073_fast : w150D7Packet0073.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0073_checked : w150D7Packet0073.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0073_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0073_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0073) 431982454579200000000000000000 12415940672385600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0074 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7956, 8194, 8245, 8347, 9180, 9384, 9894], 17⟩, [⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0046 w150MassD7Chunk0046_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742422208157346072153916272635585442835932962647386070907625510552182491121746512418929851236352⟩,
  ⟨⟨⟨![5557, 5795, 5863, 5948, 6339, 6543, 7155], 12⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0046 w150MassD7Chunk0046_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719744355496534479484861298326920339054739566889015793986751727067091657353149577953280⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0074_fast : w150D7Packet0074.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0074_checked : w150D7Packet0074.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0074_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0074_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0074) 431982454579200000000000000000 8211600973800000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0075 : List (ChamberPacket 6) := [
  ⟨⟨⟨![5523, 5761, 5829, 6016, 6373, 6577, 7121], 12⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0047 w150MassD7Chunk0047_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132711973679927631563202868447366323178415336627975745962818846798954544825992397719601152⟩,
  ⟨⟨⟨![5050, 5339, 5407, 5441, 5781, 5985, 6597], 11⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0047 w150MassD7Chunk0047_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719865772302298587443953978027494249807736656968378030012281387652538048946560462487552⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0075_fast : w150D7Packet0075.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0075_checked : w150D7Packet0075.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0075_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0075_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0075) 431982454579200000000000000000 11496241363320000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0076 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6639, 6673, 6724, 6826, 7608, 7812, 8118], 14⟩, [⟨![963, 963, 963, 963, 1116, 1116, 1116], 2⟩, ⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0048 w150MassD7Chunk0048_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547740336283317579558401577384250654239605293360747658832950809892155251271086891211076262086836224⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0076_fast : w150D7Packet0076.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0076_checked : w150D7Packet0076.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0076_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0076_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0076) 431982454579200000000000000000 3695220438210000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0077 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8109, 8143, 8211, 8636, 8823, 9027, 10251], 17⟩, [⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 4, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0048 w150MassD7Chunk0048_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0049 w150MassD7Chunk0049_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217067591906321121640217218400824039858521238179442593819135980186401017087869375741952⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0077_fast : w150D7Packet0077.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0077_checked : w150D7Packet0077.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0077_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0077_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0077) 431982454579200000000000000000 2737200324600000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0078 : List (ChamberPacket 6) := [
  ⟨⟨⟨![4679, 4713, 4781, 5104, 5257, 5461, 6005], 10⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0049 w150MassD7Chunk0049_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133209296916337418205358224367440226879219118299266172762651231052073854185727117517389824⟩,
  ⟨⟨⟨![6166, 6251, 6319, 6557, 6693, 6897, 7917], 13⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0050 w150MassD7Chunk0050_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217189008712085229599309898101397950611518328258804829844665640771847408681280260276224⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0078_fast : w150D7Packet0078.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0078_checked : w150D7Packet0078.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0078_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0078_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0078) 431982454579200000000000000000 7116720843960000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0079 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6673, 6724, 6843, 7047, 7183, 7387, 8543], 14⟩, [⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0050 w150MassD7Chunk0050_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196597262445484628056590551830533123558434591263514151893287621476312485513287172096⟩,
  ⟨⟨⟨![8701, 8752, 8803, 9007, 9143, 9347, 11047], 18⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0051 w150MassD7Chunk0051_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626905219887669236424389920299523287659298750631684903462817878288109724151840768⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0079_fast : w150D7Packet0079.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0079_checked : w150D7Packet0079.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0079_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0079_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0079) 431982454579200000000000000000 3941568467424000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0080 : List (ChamberPacket 6) := [
  ⟨⟨⟨![3699, 3733, 3784, 3886, 4396, 4600, 4702], 8⟩, [⟨![456, 456, 456, 456, 592, 592, 592], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![963, 963, 963, 963, 1116, 1116, 1116], 2⟩, ⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0051 w150MassD7Chunk0051_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547673586688445051118326732955932855736023958844424013433889964841910806904656246193888044521619456⟩,
  ⟨⟨⟨![7112, 7146, 7214, 7656, 7758, 7962, 9152], 15⟩, [⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0052 w150MassD7Chunk0052_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217067591906321121639374720067475582364937893957973230360584819423196624197834887921664⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0080_fast : w150D7Packet0080.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0080_checked : w150D7Packet0080.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0080_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0080_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0080) 431982454579200000000000000000 11541861368730000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0081 : List (ChamberPacket 6) := [
  ⟨⟨⟨![4172, 4206, 4274, 4614, 4716, 4920, 5498], 9⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0052 w150MassD7Chunk0052_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133209296916337418205357381869106878421725534955044703399192679891310649792837083029569536⟩,
  ⟨⟨⟨![6132, 6217, 6285, 6591, 6693, 6897, 7985], 13⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0053 w150MassD7Chunk0053_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217189008712085229598467399768049493117934984037335466386114480008643015791245772455936⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0081_fast : w150D7Packet0081.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0081_checked : w150D7Packet0081.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0081_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0081_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0081) 431982454579200000000000000000 16788161990880000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0082 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6639, 6690, 6809, 7081, 7183, 7387, 8611], 14⟩, [⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0053 w150MassD7Chunk0053_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196597262445484627214092218482075629975090369794150693342126858271919595478799351808⟩,
  ⟨⟨⟨![8667, 8718, 8769, 9041, 9143, 9347, 11115], 18⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0054 w150MassD7Chunk0054_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626905219887668393926056571842029704315077281268226352302054673895219689664020480⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0082_fast : w150D7Packet0082.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0082_checked : w150D7Packet0082.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0082_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0082_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0082) 431982454579200000000000000000 7883136934848000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0083 : List (ChamberPacket 6) := [
  ⟨⟨⟨![3699, 3750, 3920, 3988, 4090, 4294, 5059], 8⟩, [⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0054 w150MassD7Chunk0054_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196597262445429413243317893971776151928192153590531084470349495179478295285008957440⟩,
  ⟨⟨⟨![5727, 5778, 5880, 5948, 6050, 6254, 7563], 12⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1014, 1218], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0055 w150MassD7Chunk0055_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626905219832454423151732061542551657416861077648617480524691581453919495873626112⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0083_fast : w150D7Packet0083.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0083_checked : w150D7Packet0083.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0083_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0083_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0083) 431982454579200000000000000000 13795489635984000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0084 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7044, 7299, 7350, 7418, 7520, 7724, 9645], 15⟩, [⟨![2280, 2484, 2484, 2484, 2484, 2484, 3300], 5⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0055 w150MassD7Chunk0055_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626905205697677904924657424876171651473512951028746305519739916481069885532667904⟩,
  ⟨⟨⟨![7078, 7282, 7333, 7401, 7503, 7707, 9696], 15⟩, [⟨![490, 490, 490, 490, 490, 490, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2484, 2484, 3300], 5⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0056 w150MassD7Chunk0056_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626904979541253613291463238214091556379942925110807505440513276915476120077336576⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0084_fast : w150D7Packet0084.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0084_checked : w150D7Packet0084.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0084_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0084_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0084) 431982454579200000000000000000 13795489635984000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0085Packet : ChamberPacket 6 :=
  ⟨⟨⟨![9186, 9582, 9681, 9813, 10011, 10407, 13320], 20⟩, [⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 648, 672], 1⟩, ⟨![488, 488, 488, 488, 488, 488, 672], 1⟩, ⟨![2280, 2472, 2472, 2472, 2472, 2472, 3360], 5⟩, ⟨![456, 456, 504, 504, 504, 504, 672], 1⟩, ⟨![456, 456, 456, 520, 520, 520, 672], 1⟩, ⟨![456, 456, 456, 456, 552, 552, 672], 1⟩, ⟨![490, 490, 490, 490, 490, 490, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2484, 2484, 3300], 5⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨49776, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨47040, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨12, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨47040, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨47040, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩], ⟨23520, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0056 w150MassD7Chunk0056_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0057 w150MassD7Chunk0057_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0057 w150MassD7Chunk0057_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0058 w150MassD7Chunk0058_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0058 w150MassD7Chunk0058_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0059 w150MassD7Chunk0059_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146201257411050504835006002196834352632027575417676159002206920717048617751348471633237057632752446745703964732127028992485737207191514507911274546570804395507712⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_misc : w150D7Packet0085Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_vertices01 : sliceAll w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_vertices02 : sliceAll w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_vertices03 : sliceAll w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_vertices_all : sliceLedger w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_vertices01, w150D7Packet0085_vertices02, w150D7Packet0085_vertices03] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_vertices_all_standard : sliceLedger w150D7Packet0085Packet.geometry.vertices (w150D7Packet0085Packet.vertexTest witness150Geometry) 0 [4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D7Packet0085_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_planes01 : sliceAll w150D7Packet0085Packet.geometry.planes (fun G => G.check w150D7Packet0085Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_planes02 : sliceAll w150D7Packet0085Packet.geometry.planes (fun G => G.check w150D7Packet0085Packet.geometry) 3 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_planes_all : sliceLedger w150D7Packet0085Packet.geometry.planes (fun G => G.check w150D7Packet0085Packet.geometry) 0 [3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_planes01, w150D7Packet0085_planes02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_pairs01 : sliceAll (List.range w150D7Packet0085Packet.geometry.faces.length) w150D7Packet0085Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_pairs02 : sliceAll (List.range w150D7Packet0085Packet.geometry.faces.length) w150D7Packet0085Packet.pairTests 4 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_pairs_all : sliceLedger (List.range w150D7Packet0085Packet.geometry.faces.length) w150D7Packet0085Packet.pairTests 0 [4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_pairs01, w150D7Packet0085_pairs02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_volumes01 : sliceAll (List.finRange w150D7Packet0085Packet.masses.length) (w150D7Packet0085Packet.massTest witness150Geometry [3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_volumes02 : sliceAll (List.finRange w150D7Packet0085Packet.masses.length) (w150D7Packet0085Packet.massTest witness150Geometry [3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_volumes_all : sliceLedger (List.finRange w150D7Packet0085Packet.masses.length) (w150D7Packet0085Packet.massTest witness150Geometry [3, 4, 5]) 0 [3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_volumes01, w150D7Packet0085_volumes02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0085 : List (ChamberPacket 6) := [w150D7Packet0085Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_checked : w150D7Packet0085.all (fun row => row.check witness150Geometry [3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D7Packet0085_misc w150D7Packet0085_vertices_all_standard w150D7Packet0085_planes_all w150D7Packet0085_pairs_all w150D7Packet0085_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0085_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0085) 431982454579200000000000000000 8413413424416000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0086Packet : ChamberPacket 6 :=
  ⟨⟨⟨![11070, 11450, 11545, 11797, 11987, 12367, 16184], 24⟩, [⟨![456, 456, 456, 456, 456, 648, 672], 1⟩, ⟨![456, 456, 456, 456, 456, 644, 676], 1⟩, ⟨![1462, 1462, 1462, 1462, 1462, 1462, 2028], 3⟩, ⟨![2280, 2468, 2468, 2468, 2468, 2468, 3380], 5⟩, ⟨![456, 456, 503, 503, 503, 503, 676], 1⟩, ⟨![1368, 1368, 1368, 1556, 1556, 1556, 2028], 3⟩, ⟨![456, 456, 456, 456, 550, 550, 676], 1⟩, ⟨![488, 488, 488, 488, 488, 488, 672], 1⟩, ⟨![2280, 2472, 2472, 2472, 2472, 2472, 3360], 5⟩, ⟨![456, 456, 504, 504, 504, 504, 672], 1⟩, ⟨![456, 456, 456, 520, 520, 520, 672], 1⟩, ⟨![456, 456, 456, 456, 552, 552, 672], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨48, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨140352, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨43, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨44, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨137616, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0059 w150MassD7Chunk0059_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0060 w150MassD7Chunk0060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0060 w150MassD7Chunk0060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0061 w150MassD7Chunk0061_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0061 w150MassD7Chunk0061_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0062 w150MassD7Chunk0062_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146091420648488415079566291784049050340551264452873866115656609301701649060414109136403096678501863472824327991144765298757143255383519041610273362118146554593280⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_misc : w150D7Packet0086Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_vertices01 : sliceAll w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_vertices02 : sliceAll w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_vertices03 : sliceAll w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_vertices_all : sliceLedger w150D7Packet0086Packet.geometry.vertices (fastVertexTest w150D7Packet0086Packet witness150Geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_vertices01, w150D7Packet0086_vertices02, w150D7Packet0086_vertices03] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_vertices_all_standard : sliceLedger w150D7Packet0086Packet.geometry.vertices (w150D7Packet0086Packet.vertexTest witness150Geometry) 0 [4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D7Packet0086_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_planes01 : sliceAll w150D7Packet0086Packet.geometry.planes (fun G => G.check w150D7Packet0086Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_planes02 : sliceAll w150D7Packet0086Packet.geometry.planes (fun G => G.check w150D7Packet0086Packet.geometry) 3 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_planes_all : sliceLedger w150D7Packet0086Packet.geometry.planes (fun G => G.check w150D7Packet0086Packet.geometry) 0 [3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_planes01, w150D7Packet0086_planes02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_pairs01 : sliceAll (List.range w150D7Packet0086Packet.geometry.faces.length) w150D7Packet0086Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_pairs02 : sliceAll (List.range w150D7Packet0086Packet.geometry.faces.length) w150D7Packet0086Packet.pairTests 4 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_pairs_all : sliceLedger (List.range w150D7Packet0086Packet.geometry.faces.length) w150D7Packet0086Packet.pairTests 0 [4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_pairs01, w150D7Packet0086_pairs02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_volumes01 : sliceAll (List.finRange w150D7Packet0086Packet.masses.length) (w150D7Packet0086Packet.massTest witness150Geometry [3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_volumes02 : sliceAll (List.finRange w150D7Packet0086Packet.masses.length) (w150D7Packet0086Packet.massTest witness150Geometry [3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_volumes_all : sliceLedger (List.finRange w150D7Packet0086Packet.masses.length) (w150D7Packet0086Packet.massTest witness150Geometry [3, 4, 5]) 0 [3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0086_volumes01, w150D7Packet0086_volumes02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0086 : List (ChamberPacket 6) := [w150D7Packet0086Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_checked : w150D7Packet0086.all (fun row => row.check witness150Geometry [3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D7Packet0086_misc w150D7Packet0086_vertices_all_standard w150D7Packet0086_planes_all w150D7Packet0086_pairs_all w150D7Packet0086_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0086_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0086) 431982454579200000000000000000 2275756211680000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0087Packet : ChamberPacket 6 :=
  ⟨⟨⟨![11507, 11773, 11859, 12073, 12206, 12472, 18110], 25⟩, [⟨![456, 456, 456, 456, 456, 644, 676], 1⟩, ⟨![456, 456, 456, 456, 456, 534, 786], 1⟩, ⟨![469, 469, 469, 469, 469, 469, 786], 1⟩, ⟨![2280, 2358, 2358, 2358, 2358, 2358, 3930], 5⟩, ⟨![912, 912, 951, 951, 951, 951, 1572], 2⟩, ⟨![456, 456, 456, 482, 482, 482, 786], 1⟩, ⟨![456, 456, 456, 456, 495, 495, 786], 1⟩, ⟨![1462, 1462, 1462, 1462, 1462, 1462, 2028], 3⟩, ⟨![2280, 2468, 2468, 2468, 2468, 2468, 3380], 5⟩, ⟨![456, 456, 503, 503, 503, 503, 676], 1⟩, ⟨![1368, 1368, 1368, 1556, 1556, 1556, 2028], 3⟩, ⟨![456, 456, 456, 456, 550, 550, 676], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨264516, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 236⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 181⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 126⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 71⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0062 w150MassD7Chunk0062_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0063 w150MassD7Chunk0063_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0063 w150MassD7Chunk0063_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0064 w150MassD7Chunk0064_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0064 w150MassD7Chunk0064_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0065 w150MassD7Chunk0065_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146036502267207370201846436577656399194813108970472719672381453594028164714946927887986116201376571836384509620653633451892846279479521308459772769891817634136064⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_misc : w150D7Packet0087Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_vertices01 : sliceAll w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_vertices02 : sliceAll w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_vertices03 : sliceAll w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_vertices_all : sliceLedger w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_vertices01, w150D7Packet0087_vertices02, w150D7Packet0087_vertices03] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_vertices_all_standard : sliceLedger w150D7Packet0087Packet.geometry.vertices (w150D7Packet0087Packet.vertexTest witness150Geometry) 0 [4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D7Packet0087_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_planes01 : sliceAll w150D7Packet0087Packet.geometry.planes (fun G => G.check w150D7Packet0087Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_planes02 : sliceAll w150D7Packet0087Packet.geometry.planes (fun G => G.check w150D7Packet0087Packet.geometry) 3 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_planes_all : sliceLedger w150D7Packet0087Packet.geometry.planes (fun G => G.check w150D7Packet0087Packet.geometry) 0 [3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_planes01, w150D7Packet0087_planes02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_pairs01 : sliceAll (List.range w150D7Packet0087Packet.geometry.faces.length) w150D7Packet0087Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_pairs02 : sliceAll (List.range w150D7Packet0087Packet.geometry.faces.length) w150D7Packet0087Packet.pairTests 4 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_pairs_all : sliceLedger (List.range w150D7Packet0087Packet.geometry.faces.length) w150D7Packet0087Packet.pairTests 0 [4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_pairs01, w150D7Packet0087_pairs02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_volumes01 : sliceAll (List.finRange w150D7Packet0087Packet.masses.length) (w150D7Packet0087Packet.massTest witness150Geometry [3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_volumes02 : sliceAll (List.finRange w150D7Packet0087Packet.masses.length) (w150D7Packet0087Packet.massTest witness150Geometry [3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_volumes_all : sliceLedger (List.finRange w150D7Packet0087Packet.masses.length) (w150D7Packet0087Packet.massTest witness150Geometry [3, 4, 5]) 0 [3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_volumes01, w150D7Packet0087_volumes02] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0087 : List (ChamberPacket 6) := [w150D7Packet0087Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_checked : w150D7Packet0087.all (fun row => row.check witness150Geometry [3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D7Packet0087_misc w150D7Packet0087_vertices_all_standard w150D7Packet0087_planes_all w150D7Packet0087_pairs_all w150D7Packet0087_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0087_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0087) 431982454579200000000000000000 16815600413727500 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D7Packet0088 : List (ChamberPacket 6) := [
  ⟨⟨⟨![5485, 5563, 5602, 5628, 5667, 5745, 9510], 12⟩, [⟨![456, 456, 456, 456, 456, 456, 864], 1⟩, ⟨![456, 456, 456, 456, 456, 534, 786], 1⟩, ⟨![469, 469, 469, 469, 469, 469, 786], 1⟩, ⟨![2280, 2358, 2358, 2358, 2358, 2358, 3930], 5⟩, ⟨![912, 912, 951, 951, 951, 951, 1572], 2⟩, ⟨![456, 456, 456, 482, 482, 482, 786], 1⟩, ⟨![456, 456, 456, 456, 495, 495, 786], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0065 w150MassD7Chunk0065_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146009043076566847762986508974460073621944031229272146450743875740191422542213337263777625962813926018164600435408067528460697791527522441884522473778653173907456⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0088_fast : w150D7Packet0088.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0088_checked : w150D7Packet0088.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0088_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D7Packet0088_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0088) 431982454579200000000000000000 86209222144500 = true := by decide +kernel

end Goldbach.DS7.Finite
