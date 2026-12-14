import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D2Data001 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D2Samples0001Chunk01 : List (SampleRow 2) := [
  ⟨⟨![1116, 6084], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1332, 5868], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1348, 5852], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1462, 5738], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1686, 5514], 2⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1812, 5388], 2⟩, ⟨⟨7076924, 0⟩, ⟨8000000, 0⟩, ⟨7076922, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![1926, 5274], 2⟩, ⟨⟨7076924, 0⟩, ⟨8000000, 0⟩, ⟨7076922, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2130, 5070], 2⟩, ⟨⟨7076924, 0⟩, ⟨8000000, 0⟩, ⟨7076922, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2244, 4956], 2⟩, ⟨⟨8769230, 0⟩, ⟨8000000, 0⟩, ⟨8769230, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2328, 4872], 2⟩, ⟨⟨11692308, 0⟩, ⟨8000000, 0⟩, ⟨11692306, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2550, 4650], 2⟩, ⟨⟨11692308, 0⟩, ⟨8000000, 0⟩, ⟨11692306, 0⟩, ⟨8000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2718, 4482], 2⟩, ⟨⟨21230770, 0⟩, ⟨24000000, 0⟩, ⟨21230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![2940, 4260], 2⟩, ⟨⟨21230770, 0⟩, ⟨24000000, 0⟩, ⟨21230768, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3201, 3999], 2⟩, ⟨⟨11692308, 0⟩, ⟨0, 0⟩, ⟨11692308, 0⟩, ⟨24000000, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3315, 3885], 2⟩, ⟨⟨14307692, 0⟩, ⟨24000000, 0⟩, ⟨14307692, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3429, 3771], 2⟩, ⟨⟨19538462, 0⟩, ⟨24000000, 0⟩, ⟨19538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3519, 3681], 2⟩, ⟨⟨19538462, 0⟩, ⟨24000000, 0⟩, ⟨19538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩,
  ⟨⟨![3576, 3624], 2⟩, ⟨⟨19538462, 0⟩, ⟨24000000, 0⟩, ⟨19538460, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001Chunk01_first : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001Chunk01_second : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001Chunk01_third : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001Chunk01_fourth : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001Chunk01_fifth : w150D2Samples0001Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D2Samples0001 : List (SampleRow 2) :=
  w150D2Samples0001Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001_first {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001_second {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001_third {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001_fourth {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Samples0001_fifth {row : SampleRow 2} (h : row ∈ w150D2Samples0001) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D2Samples0001.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D2Samples0001, List.all_append, Bool.and_self,
      w150D2Samples0001Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD2Chunk0001 : List MassRow := [
  ⟨⟨3600, [[456, 660], [3144, 2940]], 17, 300⟩, 4, 4368329225620194575697, 4368337147052262394835⟩,
  ⟨⟨3600, [[660, 672], [2940, 2928]], 1, 300⟩, 1, 221084899671622867082, 221084915135311403957⟩,
  ⟨⟨3600, [[672, 676], [2928, 2924]], 1, 900⟩, 1, 73017897252266325480, 73017897373611384096⟩,
  ⟨⟨3600, [[676, 786], [2924, 2814]], 11, 360⟩, 3, 1891092973116476910661, 1891093018469122014494⟩,
  ⟨⟨3600, [[786, 900], [2814, 2700]], 19, 600⟩, 2, 1767930382595721898078, 1767932738269475205646⟩,
  ⟨⟨3600, [[900, 912], [2700, 2688]], 1, 300⟩, 1, 176995769171862550244, 176995772756451437401⟩,
  ⟨⟨3600, [[912, 1014], [2688, 2586]], 17, 600⟩, 2, 1447033122876691179147, 1447033602957612926849⟩,
  ⟨⟨3600, [[1014, 1116], [2586, 2484]], 17, 600⟩, 2, 1360900611404896546273, 1360900889013608412175⟩,
  ⟨⟨3600, [[1116, 1128], [2484, 2472]], 1, 300⟩, 1, 155379134962012139906, 155379136867909993861⟩,
  ⟨⟨3600, [[1128, 1200], [2472, 2400]], 1, 50⟩, 2, 914342052332549022820, 914342066815374698301⟩,
  ⟨⟨3600, [[1200, 1350], [2400, 2250]], 1, 24⟩, 2, 1823214763837627663803, 1823216367963342577454⟩,
  ⟨⟨3600, [[1350, 1368], [2250, 2232]], 1, 200⟩, 1, 212773980881265132995, 212773988000108686936⟩,
  ⟨⟨3600, [[1368, 1572], [2232, 2028]], 17, 300⟩, 3, 2348468301425727455520, 2348468370487034232634⟩,
  ⟨⟨3600, [[1572, 1629], [2028, 1971]], 19, 1200⟩, 2, 641266931287387660844, 641266932136421705177⟩,
  ⟨⟨3600, [[1629, 1686], [1971, 1914]], 19, 1200⟩, 2, 637382650594472804809, 637382651396083244009⟩,
  ⟨⟨3600, [[1686, 1743], [1914, 1857]], 19, 1200⟩, 2, 634819175784509778441, 634819176582897598067⟩,
  ⟨⟨3600, [[1743, 1776], [1857, 1824]], 11, 1200⟩, 1, 366862642186652685027, 366862732215087030687⟩,
  ⟨⟨3600, [[1800, 1776], [1800, 1824]], 1, 150⟩, 1, 266682462931294260158, 266682478588936471253⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD2Chunk0001_checked :
    w150MassD2Chunk0001.all (MassRow.check 2) = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D2Packet0001 : List (ChamberPacket 1) := [
  ⟨⟨⟨![1116, 6084], 2⟩, [⟨![456, 3144], 1⟩, ⟨![660, 2940], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨0, by decide⟩],
    72057585447993584⟩,
  ⟨⟨⟨![1332, 5868], 2⟩, [⟨![660, 2940], 1⟩, ⟨![672, 2928], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨1, by decide⟩],
    36028788429029616⟩,
  ⟨⟨⟨![1348, 5852], 2⟩, [⟨![672, 2928], 1⟩, ⟨![676, 2924], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨2, by decide⟩],
    18014389919547632⟩,
  ⟨⟨⟨![1462, 5738], 2⟩, [⟨![676, 2924], 1⟩, ⟨![786, 2814], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨3, by decide⟩],
    9007190664806640⟩,
  ⟨⟨⟨![1686, 5514], 2⟩, [⟨![786, 2814], 1⟩, ⟨![900, 2700], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨4, by decide⟩],
    4503591037436144⟩,
  ⟨⟨⟨![1812, 5388], 2⟩, [⟨![900, 2700], 1⟩, ⟨![912, 2688], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨5, by decide⟩],
    2251791223750896⟩,
  ⟨⟨⟨![1926, 5274], 2⟩, [⟨![912, 2688], 1⟩, ⟨![1014, 2586], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨6, by decide⟩],
    1125891316908272⟩,
  ⟨⟨⟨![2130, 5070], 2⟩, [⟨![1014, 2586], 1⟩, ⟨![1116, 2484], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨7, by decide⟩],
    562941363486960⟩,
  ⟨⟨⟨![2244, 4956], 2⟩, [⟨![1116, 2484], 1⟩, ⟨![1128, 2472], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨8, by decide⟩],
    281466386776176⟩,
  ⟨⟨⟨![2328, 4872], 2⟩, [⟨![1128, 2472], 1⟩, ⟨![1200, 2400], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨9, by decide⟩],
    140728898420848⟩,
  ⟨⟨⟨![2550, 4650], 2⟩, [⟨![1200, 2400], 1⟩, ⟨![1350, 2250], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨10, by decide⟩],
    70360154243184⟩,
  ⟨⟨⟨![2718, 4482], 2⟩, [⟨![1350, 2250], 1⟩, ⟨![1368, 2232], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨11, by decide⟩],
    35175782154352⟩,
  ⟨⟨⟨![2940, 4260], 2⟩, [⟨![1368, 2232], 1⟩, ⟨![1572, 2028], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨12, by decide⟩],
    17583596109936⟩,
  ⟨⟨⟨![3201, 3999], 2⟩, [⟨![1572, 2028], 1⟩, ⟨![1629, 1971], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨13, by decide⟩],
    8787503087921⟩,
  ⟨⟨⟨![3315, 3885], 2⟩, [⟨![1629, 1971], 1⟩, ⟨![1686, 1914], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨14, by decide⟩],
    4389456577329⟩,
  ⟨⟨⟨![3429, 3771], 2⟩, [⟨![1686, 1914], 1⟩, ⟨![1743, 1857], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨15, by decide⟩],
    2190433322801⟩,
  ⟨⟨⟨![3519, 3681], 2⟩, [⟨![1743, 1857], 1⟩, ⟨![1776, 1824], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨16, by decide⟩],
    1090921697073⟩,
  ⟨⟨⟨![3576, 3624], 2⟩, [⟨![1800, 1800], 1⟩, ⟨![1776, 1824], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨17, by decide⟩],
    541165887281⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Packet0001_checked : w150D2Packet0001.all (fun row => row.check witness150Geometry [1, 2, 3, 4]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D2Packet0001_volume :
    volumeSumCheck (packetsToGeometry w150D2Packet0001) 3600 1344 = true := by decide +kernel

end Goldbach.DS7.Finite
