import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D5Data010 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0265Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8080, 8096, 8848, 10184], 12⟩, ⟨⟨9230736, 0⟩, ⟨124000000, 0⟩, ⟨101999968, 0⟩, ⟨0, 89333330⟩, ⟨51737590, 0⟩⟩⟩,
  ⟨⟨![5328, 5384, 5400, 5504, 7184], 8⟩, ⟨⟨4615352, 0⟩, ⟨124000000, 0⟩, ⟨111538430, 0⟩, ⟨0, 91999996⟩, ⟨41720282, 0⟩⟩⟩,
  ⟨⟨![5328, 5392, 5400, 5488, 7192], 8⟩, ⟨⟨0, 32⟩, ⟨124000000, 0⟩, ⟨121076892, 0⟩, ⟨0, 94666662⟩, ⟨31702974, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265Chunk01_first : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265Chunk01_second : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265Chunk01_third : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265Chunk01_fourth : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265Chunk01_fifth : w150D5Samples0265Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0265 : List (SampleRow 5) :=
  w150D5Samples0265Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265_first {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265_second {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265_third {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0265_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0265) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0265.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0265, List.all_append, Bool.and_self,
      w150D5Samples0265Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0266Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5976, 6060, 6072, 6156, 8136], 9⟩, ⟨⟨0, 24⟩, ⟨124000000, 0⟩, ⟨121076898, 0⟩, ⟨0, 118666662⟩, ⟨35390154, 0⟩⟩⟩,
  ⟨⟨![6672, 6728, 6744, 6784, 9072], 10⟩, ⟨⟨125846130, 0⟩, ⟨248000000, 0⟩, ⟨251692284, 0⟩, ⟨0, 254666662⟩, ⟨22856820, 0⟩⟩⟩,
  ⟨⟨![4632, 4708, 4720, 4744, 6396], 7⟩, ⟨⟨125846130, 0⟩, ⟨248000000, 0⟩, ⟨251692284, 0⟩, ⟨0, 254666662⟩, ⟨22856820, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266Chunk01_first : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266Chunk01_second : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266Chunk01_third : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266Chunk01_fourth : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266Chunk01_fifth : w150D5Samples0266Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0266 : List (SampleRow 5) :=
  w150D5Samples0266Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266_first {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266_second {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266_third {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0266_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0266) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0266.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0266, List.all_append, Bool.and_self,
      w150D5Samples0266Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0267Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8080, 8096, 9474, 9558], 12⟩, ⟨⟨9230736, 0⟩, ⟨124000000, 0⟩, ⟨101999962, 0⟩, ⟨0, 73333342⟩, ⟨33994854, 0⟩⟩⟩,
  ⟨⟨![10656, 10792, 11724, 12116, 12312], 16⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨24000018, 0⟩, ⟨66516022, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267Chunk01_first : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267Chunk01_second : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267Chunk01_third : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267Chunk01_fourth : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267Chunk01_fifth : w150D5Samples0267Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0267 : List (SampleRow 5) :=
  w150D5Samples0267Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267_first {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267_second {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267_third {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0267_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0267) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0267.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0267, List.all_append, Bool.and_self,
      w150D5Samples0267Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0268Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8088, 8452, 8844, 9824], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨40000010, 0⟩, ⟨56760036, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268Chunk01_first : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268Chunk01_second : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268Chunk01_third : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268Chunk01_fourth : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268Chunk01_fifth : w150D5Samples0268Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0268 : List (SampleRow 5) :=
  w150D5Samples0268Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268_first {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268_second {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268_third {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0268_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0268) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0268.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0268, List.all_append, Bool.and_self,
      w150D5Samples0268Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0269Chunk01 : List (SampleRow 5) := [
  ⟨⟨![10656, 10784, 10912, 11792, 13456], 16⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076950⟩, ⟨37333344, 0⟩, ⟨45704268, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269Chunk01_first : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269Chunk01_second : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269Chunk01_third : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269Chunk01_fourth : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269Chunk01_fifth : w150D5Samples0269Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0269 : List (SampleRow 5) :=
  w150D5Samples0269Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269_first {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269_second {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269_third {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0269_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0269) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0269.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0269, List.all_append, Bool.and_self,
      w150D5Samples0269Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0270Chunk01 : List (SampleRow 5) := [
  ⟨⟨![9324, 9432, 9532, 9600, 12512], 14⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538490⟩, ⟨34666678, 0⟩, ⟨34648500, 0⟩⟩⟩,
  ⟨⟨![7320, 7420, 7462, 7514, 9884], 11⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 101333322⟩, ⟨24977346, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270Chunk01_first : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270Chunk01_second : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270Chunk01_third : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270Chunk01_fourth : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270Chunk01_fifth : w150D5Samples0270Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0270 : List (SampleRow 5) :=
  w150D5Samples0270Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270_first {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270_second {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270_third {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0270_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0270) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0270.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0270, List.all_append, Bool.and_self,
      w150D5Samples0270Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0271Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6636, 6736, 6778, 6814, 9036], 10⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 125333322⟩, ⟨28664526, 0⟩⟩⟩,
  ⟨⟨![5332, 5384, 5412, 5420, 7252], 8⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 261333322⟩, ⟨16477346, 0⟩⟩⟩,
  ⟨⟨![3304, 3364, 3382, 3386, 4564], 5⟩, ⟨⟨125846130, 0⟩, ⟨124000000, 0⟩, ⟨130615364, 0⟩, ⟨0, 261333322⟩, ⟨16477346, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271Chunk01_first : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271Chunk01_second : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271Chunk01_third : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271Chunk01_fourth : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271Chunk01_fifth : w150D5Samples0271Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0271 : List (SampleRow 5) :=
  w150D5Samples0271Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271_first {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271_second {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271_third {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0271_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0271) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0271.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0271, List.all_append, Bool.and_self,
      w150D5Samples0271Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0272Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8088, 8160, 9456, 9504], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076954⟩, ⟨53333334, 0⟩, ⟨34525206, 0⟩⟩⟩,
  ⟨⟨![10656, 11021, 11621, 12031, 12271], 16⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨32000022, 0⟩, ⟨46825008, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272Chunk01_first : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272Chunk01_second : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272Chunk01_third : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272Chunk01_fourth : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272Chunk01_fifth : w150D5Samples0272Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0272 : List (SampleRow 5) :=
  w150D5Samples0272Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272_first {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272_second {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272_third {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0272_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0272) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0272.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0272, List.all_append, Bool.and_self,
      w150D5Samples0272Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0273Chunk01 : List (SampleRow 5) := [
  ⟨⟨![7992, 8212, 8372, 8782, 9842], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨48000016, 0⟩, ⟨43632696, 0⟩⟩⟩,
  ⟨⟨![7992, 8132, 8172, 8822, 10082], 12⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076946⟩, ⟨0, 87999984⟩, ⟨32923082, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273Chunk01_first : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273Chunk01_second : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273Chunk01_third : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273Chunk01_fourth : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273Chunk01_fifth : w150D5Samples0273Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0273 : List (SampleRow 5) :=
  w150D5Samples0273Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273_first {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273_second {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273_third {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0273_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0273) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0273.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0273, List.all_append, Bool.and_self,
      w150D5Samples0273Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0274Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5328, 5418, 5448, 5468, 7138], 8⟩, ⟨⟨4615352, 0⟩, ⟨0, 0⟩, ⟨0, 9538486⟩, ⟨0, 223999984⟩, ⟨22213468, 0⟩⟩⟩,
  ⟨⟨![6648, 6774, 6790, 6822, 8966], 10⟩, ⟨⟨0, 32⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 359999984⟩, ⟨11503854, 0⟩⟩⟩,
  ⟨⟨![3312, 3384, 3390, 3402, 4512], 5⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 383999984⟩, ⟨15191034, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk01_first : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk01_second : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk01_third : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk01_fourth : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk01_fifth : w150D5Samples0274Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0274Chunk02 : List (SampleRow 5) := [
  ⟨⟨![5328, 5418, 5438, 6298, 6318], 8⟩, ⟨⟨9230736, 0⟩, ⟨0, 0⟩, ⟨0, 19076948⟩, ⟨0, 71999992⟩, ⟨28307694, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk02_first : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk02_second : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk02_third : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk02_fourth : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274Chunk02_fifth : w150D5Samples0274Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0274 : List (SampleRow 5) :=
  w150D5Samples0274Chunk01 ++ w150D5Samples0274Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274_first {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_first, w150D5Samples0274Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274_second {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_second, w150D5Samples0274Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274_third {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_third, w150D5Samples0274Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_fourth, w150D5Samples0274Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0274_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0274) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0274.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0274, List.all_append, Bool.and_self,
      w150D5Samples0274Chunk01_fifth, w150D5Samples0274Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0275Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4721, 4725, 4727, 4731, 6296], 7⟩, ⟨⟨517230736, 0⟩, ⟨496000000, 0⟩, ⟨493846120, 0⟩, ⟨0, 431999992⟩, ⟨36892264, 0⟩⟩⟩,
  ⟨⟨![6061, 6065, 6071, 6079, 8124], 9⟩, ⟨⟨517230744, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 455999992⟩, ⟨36892264, 0⟩⟩⟩,
  ⟨⟨![5384, 5392, 5400, 5868, 6756], 8⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999968, 0⟩, ⟨0, 59999984⟩, ⟨68252538, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk01_first : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk01_second : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk01_third : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk01_fourth : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk01_fifth : w150D5Samples0275Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0275Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3364, 3368, 3376, 3404, 4488], 5⟩, ⟨⟨265538428, 0⟩, ⟨248000000, 0⟩, ⟨232615354, 0⟩, ⟨0, 195999984⟩, ⟨58329460, 0⟩⟩⟩,
  ⟨⟨![3364, 3372, 3376, 3396, 4492], 5⟩, ⟨⟨391384582, 0⟩, ⟨372000000, 0⟩, ⟨363230740, 0⟩, ⟨0, 331999984⟩, ⟨48406382, 0⟩⟩⟩,
  ⟨⟨![5390, 5394, 5400, 5420, 7196], 8⟩, ⟨⟨517230736, 0⟩, ⟨496000000, 0⟩, ⟨493846126, 0⟩, ⟨0, 467999984⟩, ⟨38483304, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk02_first : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk02_second : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk02_third : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk02_fourth : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275Chunk02_fifth : w150D5Samples0275Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0275 : List (SampleRow 5) :=
  w150D5Samples0275Chunk01 ++ w150D5Samples0275Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275_first {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_first, w150D5Samples0275Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275_second {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_second, w150D5Samples0275Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275_third {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_third, w150D5Samples0275Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_fourth, w150D5Samples0275Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0275_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0275) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0275.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0275, List.all_append, Bool.and_self,
      w150D5Samples0275Chunk01_fifth, w150D5Samples0275Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0276Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6058, 6062, 6072, 6096, 8112], 9⟩, ⟨⟨517230744, 0⟩, ⟨496000000, 0⟩, ⟨493846132, 0⟩, ⟨0, 491999984⟩, ⟨38483304, 0⟩⟩⟩,
  ⟨⟨![4708, 4716, 4724, 5514, 5538], 7⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999962, 0⟩, ⟨0, 43999996⟩, ⟨45369204, 0⟩⟩⟩,
  ⟨⟨![8756, 8776, 9491, 9809, 9968], 13⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨38666698, 0⟩, ⟨88607680, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk01_first : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk01_second : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk01_third : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk01_fourth : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk01_fifth : w150D5Samples0276Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0276Chunk02 : List (SampleRow 5) := [
  ⟨⟨![6060, 6072, 6279, 6597, 7392], 9⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615410⟩, ⟨54666690, 0⟩, ⟨73711096, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk02_first : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk02_second : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk02_third : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk02_fourth : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276Chunk02_fifth : w150D5Samples0276Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0276 : List (SampleRow 5) :=
  w150D5Samples0276Chunk01 ++ w150D5Samples0276Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276_first {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_first, w150D5Samples0276Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276_second {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_second, w150D5Samples0276Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276_third {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_third, w150D5Samples0276Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_fourth, w150D5Samples0276Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0276_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0276) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0276.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0276, List.all_append, Bool.and_self,
      w150D5Samples0276Chunk01_fifth, w150D5Samples0276Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

open DS5Score (Lanes)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0277Chunk01 : List (SampleRow 5) := [
  ⟨⟨![6728, 6744, 6784, 7334, 8410], 10⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999974, 0⟩, ⟨0, 81333310⟩, ⟨62749558, 0⟩⟩⟩,
  ⟨⟨![5380, 5392, 5424, 5440, 7164], 8⟩, ⟨⟨265538428, 0⟩, ⟨248000000, 0⟩, ⟨232615358, 0⟩, ⟨0, 217333310⟩, ⟨51788020, 0⟩⟩⟩,
  ⟨⟨![4036, 4048, 4060, 4068, 5388], 6⟩, ⟨⟨391384582, 0⟩, ⟨372000000, 0⟩, ⟨363230744, 0⟩, ⟨0, 353333310⟩, ⟨42211096, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk01_first : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk01_second : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk01_third : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk01_fourth : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk01_fifth : w150D5Samples0277Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0277Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3366, 3370, 3382, 3386, 4496], 5⟩, ⟨⟨517230736, 0⟩, ⟨496000000, 0⟩, ⟨493846130, 0⟩, ⟨0, 489333310⟩, ⟨32634172, 0⟩⟩⟩,
  ⟨⟨![3362, 3366, 3382, 3386, 4504], 5⟩, ⟨⟨517230744, 0⟩, ⟨496000000, 0⟩, ⟨493846136, 0⟩, ⟨0, 513333310⟩, ⟨32634172, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk02_first : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk02_second : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk02_third : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk02_fourth : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277Chunk02_fifth : w150D5Samples0277Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0277 : List (SampleRow 5) :=
  w150D5Samples0277Chunk01 ++ w150D5Samples0277Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277_first {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_first, w150D5Samples0277Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277_second {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_second, w150D5Samples0277Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277_third {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_third, w150D5Samples0277Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_fourth, w150D5Samples0277Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0277_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0277) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0277.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0277, List.all_append, Bool.and_self,
      w150D5Samples0277Chunk01_fifth, w150D5Samples0277Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0278Chunk01 : List (SampleRow 5) := [
  ⟨⟨![4708, 4720, 4744, 5508, 5520], 7⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999970, 0⟩, ⟨0, 65333320⟩, ⟨46429898, 0⟩⟩⟩,
  ⟨⟨![11460, 11753, 12313, 12637, 13037], 17⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨32000036, 0⟩, ⟨69447008, 0⟩⟩⟩,
  ⟨⟨![8088, 8264, 8384, 8708, 9756], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615406⟩, ⟨48000030, 0⟩, ⟨61114098, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278Chunk01_first : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278Chunk01_second : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278Chunk01_third : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278Chunk01_fourth : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278Chunk01_fifth : w150D5Samples0278Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0278 : List (SampleRow 5) :=
  w150D5Samples0278Chunk01

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278_first {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278_second {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278_third {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0278_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0278) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0278.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0278, List.all_append, Bool.and_self,
      w150D5Samples0278Chunk01_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0279Chunk01 : List (SampleRow 5) := [
  ⟨⟨![5384, 5412, 5420, 5858, 6726], 8⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999978, 0⟩, ⟨0, 87999970⟩, ⟨50498714, 0⟩⟩⟩,
  ⟨⟨![3364, 3382, 3388, 3392, 4474], 5⟩, ⟨⟨265538428, 0⟩, ⟨248000000, 0⟩, ⟨232615362, 0⟩, ⟨0, 223999970⟩, ⟨39883330, 0⟩⟩⟩,
  ⟨⟨![3364, 3382, 3384, 3388, 4482], 5⟩, ⟨⟨391384582, 0⟩, ⟨372000000, 0⟩, ⟨363230746, 0⟩, ⟨0, 359999970⟩, ⟨29267946, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk01_first : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk01_second : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk01_third : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk01_fourth : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk01_fifth : w150D5Samples0279Chunk01.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0279Chunk02 : List (SampleRow 5) := [
  ⟨⟨![3364, 3382, 3386, 3932, 3936], 5⟩, ⟨⟨139692274, 0⟩, ⟨124000000, 0⟩, ⟨101999976, 0⟩, ⟨0, 71999978⟩, ⟨40742728, 0⟩⟩⟩,
  ⟨⟨![8211, 8376, 8651, 8761, 9201], 12⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨40000040, 0⟩, ⟨44230780, 0⟩⟩⟩,
  ⟨⟨![5463, 5573, 5628, 5738, 6398], 8⟩, ⟨⟨13846120, 0⟩, ⟨0, 0⟩, ⟨0, 28615404⟩, ⟨56000036, 0⟩, ⟨42461544, 0⟩⟩⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk02_first : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk02_second : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk02_third : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk02_fourth : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279Chunk02_fifth : w150D5Samples0279Chunk02.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D5Samples0279 : List (SampleRow 5) :=
  w150D5Samples0279Chunk01 ++ w150D5Samples0279Chunk02

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279_first {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .first = scoreAt witness150Grid (witness150Tables.get .first) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .first witness150D1Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_first, w150D5Samples0279Chunk02_first]
  exact SampleRow.check_sound witness150D1Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279_second {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .second = scoreAt witness150Grid (witness150Tables.get .second) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .second witness150D2Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_second, w150D5Samples0279Chunk02_second]
  exact SampleRow.check_sound witness150D2Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279_third {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .third = scoreAt witness150Grid (witness150Tables.get .third) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .third witness150D3Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_third, w150D5Samples0279Chunk02_third]
  exact SampleRow.check_sound witness150D3Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279_fourth {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .fourth = scoreAt witness150Grid (witness150Tables.get .fourth) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .fourth witness150D4Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_fourth, w150D5Samples0279Chunk02_fourth]
  exact SampleRow.check_sound witness150D4Bins_eq (List.all_eq_true.mp hc row h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D5Samples0279_fifth {row : SampleRow 5} (h : row ∈ w150D5Samples0279) :
    row.scores.get .fifth = scoreAt witness150Grid (witness150Tables.get .fifth) (some row.point) := by
  have hc : w150D5Samples0279.all (·.check witness150Grid witness150Tables .fifth witness150D5Bins) = true := by
    simp only [w150D5Samples0279, List.all_append, Bool.and_self,
      w150D5Samples0279Chunk01_fifth, w150D5Samples0279Chunk02_fifth]
  exact SampleRow.check_sound witness150D5Bins_eq (List.all_eq_true.mp hc row h)

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD5Chunk0001 : List MassRow := [
  ⟨⟨7200, [[1320, 1293, 1212, 1266, 1284], [1320, 1293, 1320, 1266, 1284], [1320, 1293, 1320, 1320, 1284], [1320, 1293, 1320, 1320, 1320], [1920, 2028, 2028, 2028, 2028]], 9, 102400000000⟩, 2, 2983575813875424, 2983579253293957⟩,
  ⟨⟨7200, [[1293, 1242, 1008, 1164, 1216], [1293, 1242, 1320, 1164, 1216], [1293, 1242, 1320, 1320, 1216], [1293, 1242, 1320, 1320, 1320], [2028, 2232, 2232, 2232, 2232]], 37349, 9331200000000⟩, 4, 144258404655866606, 144258483300045192⟩,
  ⟨⟨7200, [[1293, 1212, 1008, 1164, 1216], [1293, 1320, 1320, 1164, 1216], [1293, 1320, 1320, 1320, 1216], [1293, 1320, 1320, 1320, 1320], [2028, 2028, 2232, 2232, 2232]], 2873, 2073600000000⟩, 4, 49311954042334144, 49311975923461993⟩,
  ⟨⟨7200, [[1293, 1212, 1266, 1164, 1216], [1293, 1320, 1266, 1164, 1216], [1293, 1320, 1320, 1320, 1216], [1293, 1320, 1320, 1320, 1320], [2028, 2028, 2028, 2232, 2232]], 221, 460800000000⟩, 3, 16805421483901722, 16805428599978774⟩,
  ⟨⟨7200, [[1293, 1212, 1266, 1284, 1216], [1293, 1320, 1266, 1284, 1216], [1293, 1320, 1320, 1284, 1216], [1293, 1320, 1320, 1320, 1320], [2028, 2028, 2028, 2028, 2232]], 17, 102400000000⟩, 3, 5739484492399217, 5739484869090533⟩,
  ⟨⟨3600, [[621, 618, 492, 576, 604], [621, 618, 660, 576, 604], [621, 618, 660, 660, 604], [621, 618, 660, 660, 660], [1116, 1128, 1128, 1128, 1128]], 343, 583200000000⟩, 4, 21658065543410363, 21658070630688704⟩,
  ⟨⟨3600, [[621, 504, 492, 576, 604], [621, 660, 660, 576, 604], [621, 660, 660, 660, 604], [621, 660, 660, 660, 660], [1116, 1116, 1128, 1128, 1128]], 637, 1166400000000⟩, 4, 20163098233717228, 20163102839238089⟩,
  ⟨⟨3600, [[621, 504, 582, 576, 604], [621, 660, 582, 576, 604], [621, 660, 660, 660, 604], [621, 660, 660, 660, 660], [1116, 1116, 1116, 1128, 1128]], 1183, 2332800000000⟩, 4, 18637346455968993, 18637348358234377⟩,
  ⟨⟨3600, [[621, 504, 582, 608, 604], [621, 660, 582, 608, 604], [621, 660, 660, 608, 604], [621, 660, 660, 660, 660], [1116, 1116, 1116, 1116, 1128]], 2197, 4665600000000⟩, 4, 17254192876486639, 17254194439697167⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 474], [648, 642, 624, 660, 642], [648, 642, 660, 660, 642], [648, 660, 660, 660, 642], [1200, 1200, 1200, 1164, 1200]], 1, 28800000000⟩, 2, 1399936044465795, 1399936299974438⟩,
  ⟨⟨3600, [[492, 456, 456, 456, 474], [624, 642, 624, 660, 642], [624, 642, 660, 660, 642], [660, 660, 660, 660, 642], [1200, 1200, 1200, 1164, 1200]], 1, 9600000000⟩, 2, 4182128634182147, 4182133660197187⟩,
  ⟨⟨3600, [[540, 480, 480, 516, 516], [540, 600, 636, 600, 600], [660, 660, 660, 642, 624], [660, 660, 660, 642, 660], [1200, 1200, 1164, 1200, 1200]], 1, 2880000000⟩, 3, 13710526600758765, 13710535250560588⟩,
  ⟨⟨3600, [[540, 558, 480, 516, 516], [540, 558, 636, 600, 600], [660, 660, 660, 642, 624], [660, 660, 660, 642, 660], [1200, 1164, 1164, 1200, 1200]], 13, 28800000000⟩, 3, 17646880236589235, 17646900034403968⟩,
  ⟨⟨3600, [[540, 558, 558, 516, 516], [540, 558, 558, 600, 600], [660, 660, 642, 642, 624], [660, 660, 642, 642, 660], [1200, 1164, 1200, 1200, 1200]], 7, 28800000000⟩, 3, 9523641786141371, 9523642101186845⟩,
  ⟨⟨3600, [[540, 558, 558, 558, 516], [540, 558, 558, 558, 600], [660, 660, 642, 624, 624], [660, 660, 642, 660, 660], [1200, 1164, 1200, 1200, 1200]], 7, 28800000000⟩, 3, 9517347531828808, 9517347846874282⟩,
  ⟨⟨3600, [[456, 480, 480, 516, 516], [624, 600, 636, 600, 600], [660, 660, 660, 642, 624], [660, 660, 660, 642, 660], [1200, 1200, 1164, 1200, 1200]], 1, 7200000000⟩, 3, 5515832754102423, 5515833047237036⟩,
  ⟨⟨3600, [[456, 456, 480, 516, 516], [624, 660, 636, 600, 600], [660, 660, 660, 642, 624], [660, 660, 660, 642, 660], [1200, 1164, 1164, 1200, 1200]], 1, 7200000000⟩, 3, 5497228772558098, 5497229334103708⟩,
  ⟨⟨3600, [[456, 456, 474, 516, 516], [624, 660, 642, 600, 600], [660, 660, 642, 642, 624], [660, 660, 642, 642, 660], [1200, 1164, 1200, 1200, 1200]], 7, 28800000000⟩, 3, 9673870517258190, 9673871499963005⟩,
  ⟨⟨3600, [[456, 456, 474, 492, 516], [624, 660, 642, 624, 600], [660, 660, 642, 624, 624], [660, 660, 642, 660, 660], [1200, 1164, 1200, 1200, 1200]], 1, 7200000000⟩, 3, 5540768833994105, 5540769395539714⟩,
  ⟨⟨3600, [[618, 600, 480, 570, 600], [618, 600, 660, 570, 600], [618, 600, 660, 660, 600], [618, 600, 660, 660, 660], [1128, 1200, 1140, 1140, 1140]], 1, 230400000⟩, 4, 162836820859824398, 162836941365728537⟩,
  ⟨⟨3600, [[618, 492, 480, 570, 600], [618, 660, 660, 570, 600], [618, 660, 660, 660, 600], [618, 660, 660, 660, 660], [1128, 1128, 1140, 1140, 1140]], 7, 10368000000⟩, 4, 25181770570360745, 25181783220265300⟩,
  ⟨⟨3600, [[618, 492, 576, 570, 600], [618, 660, 576, 570, 600], [618, 660, 660, 660, 600], [618, 660, 660, 660, 660], [1128, 1128, 1128, 1140, 1140]], 49, 77760000000⟩, 4, 23383505159301928, 23383510703589884⟩,
  ⟨⟨3600, [[618, 492, 576, 604, 600], [618, 660, 576, 604, 600], [618, 660, 660, 604, 600], [618, 660, 660, 660, 660], [1128, 1128, 1128, 1128, 1140]], 343, 583200000000⟩, 4, 21753744626215482, 21753749261375524⟩,
  ⟨⟨3600, [[580, 600, 480, 570, 600], [580, 600, 660, 570, 600], [580, 600, 660, 660, 600], [660, 600, 660, 660, 660], [1200, 1200, 1140, 1140, 1140]], 1, 207360000⟩, 4, 183219834103554869, 183219907755990190⟩,
  ⟨⟨3600, [[580, 540, 600, 480, 570], [580, 600, 600, 660, 570], [580, 600, 600, 660, 660], [660, 660, 600, 660, 660], [1200, 1200, 1200, 1140, 1140]], 1, 622080000⟩, 4, 61756264367296845, 61756288918108619⟩,
  ⟨⟨3600, [[580, 540, 570, 600, 570], [580, 600, 570, 600, 570], [580, 600, 600, 600, 660], [660, 660, 660, 600, 660], [1200, 1200, 1200, 1200, 1140]], 1, 1866240000⟩, 3, 20732452544531122, 20732461347877646⟩,
  ⟨⟨3600, [[558, 600, 480, 570, 570], [558, 600, 660, 570, 570], [660, 600, 660, 660, 600], [660, 600, 660, 660, 660], [1164, 1200, 1140, 1140, 1200]], 1, 518400000⟩, 4, 73751755853965501, 73751784277561013⟩,
  ⟨⟨3600, [[558, 600, 480, 540, 570], [558, 600, 660, 600, 570], [660, 600, 660, 600, 600], [660, 600, 660, 660, 660], [1164, 1200, 1140, 1200, 1200]], 1, 1555200000⟩, 4, 24820084242305488, 24820093716837327⟩,
  ⟨⟨3600, [[558, 480, 600, 480, 540], [558, 636, 600, 660, 600], [660, 660, 600, 660, 600], [660, 660, 600, 660, 660], [1164, 1164, 1200, 1140, 1200]], 13, 7776000000⟩, 4, 64447124214026657, 64447148847809434⟩,
  ⟨⟨3600, [[558, 480, 516, 600, 540], [558, 636, 600, 600, 600], [660, 660, 642, 600, 600], [660, 660, 642, 600, 660], [1164, 1164, 1200, 1200, 1200]], 91, 51840000000⟩, 4, 68153096732650133, 68153111667155941⟩,
  ⟨⟨3600, [[558, 480, 516, 516, 540], [558, 636, 600, 600, 600], [660, 660, 642, 624, 600], [660, 660, 642, 660, 660], [1164, 1164, 1200, 1200, 1200]], 13, 43200000000⟩, 3, 11745087994991144, 11745097289909980⟩,
  ⟨⟨3600, [[558, 558, 600, 540, 570], [558, 558, 600, 600, 570], [660, 642, 600, 600, 600], [660, 642, 600, 660, 660], [1164, 1200, 1200, 1200, 1200]], 7, 10368000000⟩, 3, 26253931478100828, 26253936368412051⟩,
  ⟨⟨3600, [[558, 558, 558, 540, 570], [558, 558, 558, 600, 570], [660, 642, 624, 600, 600], [660, 642, 660, 660, 660], [1164, 1200, 1200, 1200, 1200]], 1, 8640000000⟩, 3, 4515329776439298, 4515329855947100⟩,
  ⟨⟨3600, [[558, 558, 558, 516, 540], [558, 558, 558, 600, 600], [660, 642, 624, 624, 600], [660, 642, 660, 660, 660], [1164, 1200, 1200, 1200, 1200]], 7, 43200000000⟩, 3, 6330982687110762, 6330982891585697⟩,
  ⟨⟨3600, [[558, 558, 516, 600, 540], [558, 558, 600, 600, 600], [660, 642, 642, 600, 600], [660, 642, 642, 600, 660], [1164, 1200, 1200, 1200, 1200]], 49, 51840000000⟩, 3, 36799455988901954, 36799481537567441⟩,
  ⟨⟨3600, [[558, 558, 516, 516, 540], [558, 558, 600, 600, 600], [660, 642, 642, 624, 600], [660, 642, 642, 660, 660], [1164, 1200, 1200, 1200, 1200]], 7, 43200000000⟩, 3, 6336229407563584, 6336229612038519⟩,
  ⟨⟨3600, [[456, 600, 480, 516, 516], [660, 600, 636, 600, 600], [660, 600, 660, 642, 624], [660, 600, 660, 642, 660], [1164, 1200, 1164, 1200, 1200]], 7, 21600000000⟩, 4, 12671239782054049, 12671250214735573⟩,
  ⟨⟨3600, [[456, 600, 480, 480, 516], [660, 600, 660, 636, 600], [660, 600, 660, 660, 624], [660, 600, 660, 660, 660], [1164, 1200, 1140, 1164, 1200]], 1, 3240000000⟩, 4, 11995960371845996, 11995971385696296⟩,
  ⟨⟨3600, [[456, 600, 480, 540, 516], [660, 600, 660, 600, 600], [660, 600, 660, 600, 624], [660, 600, 660, 660, 660], [1164, 1200, 1140, 1200, 1200]], 1, 1944000000⟩, 4, 20010419475247750, 20010437831664915⟩,
  ⟨⟨3600, [[456, 474, 600, 516, 516], [660, 642, 600, 600, 600], [660, 642, 600, 642, 624], [660, 642, 600, 642, 660], [1164, 1200, 1200, 1200, 1200]], 49, 86400000000⟩, 4, 22299710699876155, 22299728957068821⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD5Chunk0001_checked :
    w150MassD5Chunk0001.all (MassRow.check 5) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD5Chunk0002 : List MassRow := [
  ⟨⟨3600, [[456, 474, 600, 540, 516], [660, 642, 600, 600, 600], [660, 642, 600, 600, 624], [660, 642, 600, 660, 660], [1164, 1200, 1200, 1200, 1200]], 7, 12960000000⟩, 4, 21205794277516387, 21205811665318925⟩,
  ⟨⟨3600, [[456, 474, 492, 540, 516], [660, 642, 624, 600, 600], [660, 642, 624, 600, 624], [660, 642, 660, 660, 660], [1164, 1200, 1200, 1200, 1200]], 1, 10800000000⟩, 3, 3665156921759827, 3665159827622875⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 516], [648, 600, 570, 480, 600], [648, 600, 570, 660, 600], [648, 600, 660, 660, 600], [1200, 1344, 1344, 1344, 1284]], 1, 86400000⟩, 5, 508503446941560712, 508503545041530365⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 516], [648, 642, 570, 480, 600], [648, 642, 570, 660, 600], [648, 660, 660, 660, 600], [1200, 1200, 1344, 1344, 1284]], 1, 432000000⟩, 5, 99270876540855366, 99270896160849298⟩,
  ⟨⟨3600, [[456, 456, 456, 474, 516], [648, 642, 624, 642, 600], [648, 642, 660, 642, 600], [648, 660, 660, 642, 600], [1200, 1200, 1200, 1200, 1284]], 7, 86400000000⟩, 3, 3301713408668287, 3301714982362724⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 516], [648, 642, 624, 480, 600], [648, 642, 660, 660, 600], [648, 660, 660, 660, 600], [1200, 1200, 1200, 1344, 1284]], 1, 2160000000⟩, 5, 19382563585536909, 19382566461679832⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 516], [598, 600, 570, 480, 600], [598, 600, 570, 660, 600], [598, 600, 660, 660, 600], [1350, 1344, 1344, 1344, 1284]], 1, 2073600000⟩, 4, 21754527658317619, 21754535712113463⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 516], [598, 567, 570, 480, 600], [598, 567, 570, 660, 600], [598, 660, 660, 660, 600], [1350, 1350, 1344, 1344, 1284]], 31, 62208000000⟩, 4, 22539846743974543, 22539855669259099⟩,
  ⟨⟨3600, [[456, 456, 456, 549, 516], [598, 567, 474, 567, 600], [598, 567, 660, 567, 600], [598, 660, 660, 567, 600], [1350, 1350, 1350, 1350, 1284]], 327701, 37324800000000⟩, 4, 394591137844070736, 394591787234063542⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 516], [598, 567, 474, 480, 600], [598, 567, 660, 660, 600], [598, 660, 660, 660, 600], [1350, 1350, 1350, 1344, 1284]], 961, 1866240000000⟩, 4, 23399516618848278, 23399530193414563⟩,
  ⟨⟨3600, [[492, 546, 456, 456, 516], [624, 570, 570, 480, 600], [624, 570, 570, 660, 600], [660, 660, 660, 660, 600], [1200, 1254, 1344, 1344, 1284]], 1, 76800000⟩, 5, 558258806770339269, 558258859511963305⟩,
  ⟨⟨3600, [[492, 456, 456, 456, 516], [624, 642, 570, 480, 600], [624, 642, 570, 660, 600], [660, 660, 660, 660, 600], [1200, 1200, 1344, 1344, 1284]], 1, 144000000⟩, 5, 296880199349981520, 296880242631353853⟩,
  ⟨⟨3600, [[492, 456, 456, 456, 516], [624, 642, 624, 480, 600], [624, 642, 660, 660, 600], [660, 660, 660, 660, 600], [1200, 1200, 1200, 1344, 1284]], 1, 720000000⟩, 5, 57947347116637258, 57947353357679535⟩,
  ⟨⟨3600, [[492, 456, 456, 474, 516], [624, 642, 624, 642, 600], [624, 642, 660, 642, 600], [660, 660, 660, 642, 600], [1200, 1200, 1200, 1200, 1284]], 7, 28800000000⟩, 3, 9868487144968376, 9868491331894443⟩,
  ⟨⟨3600, [[530, 558, 558, 474, 474], [530, 558, 558, 474, 558], [530, 558, 558, 642, 558], [660, 660, 576, 660, 660], [1350, 1266, 1350, 1350, 1350]], 2401, 291600000000⟩, 4, 367655566440626047, 367655772514733694⟩,
  ⟨⟨3600, [[456, 558, 558, 474, 474], [567, 558, 558, 474, 558], [567, 558, 558, 642, 558], [660, 660, 576, 660, 660], [1350, 1266, 1350, 1350, 1350]], 343, 129600000000⟩, 4, 118465546323240376, 118465624574803493⟩,
  ⟨⟨3600, [[456, 456, 558, 558, 474], [567, 474, 558, 558, 474], [567, 660, 558, 558, 642], [660, 660, 660, 576, 660], [1350, 1350, 1266, 1350, 1350]], 1519, 518400000000⟩, 4, 131733018301166627, 131733135120972339⟩,
  ⟨⟨3600, [[456, 456, 549, 558, 558], [567, 474, 567, 558, 558], [567, 660, 567, 558, 558], [660, 660, 567, 660, 576], [1350, 1350, 1350, 1266, 1350]], 6727, 2073600000000⟩, 4, 144448106996127926, 144448259442269478⟩,
  ⟨⟨3600, [[456, 456, 549, 546, 516], [567, 474, 567, 570, 600], [567, 660, 567, 570, 600], [660, 660, 567, 660, 600], [1350, 1350, 1350, 1254, 1284]], 10571, 829440000000⟩, 4, 560240117015708173, 560241193565092644⟩,
  ⟨⟨3600, [[456, 456, 549, 546, 558], [567, 474, 567, 570, 558], [567, 660, 567, 570, 558], [660, 660, 567, 660, 660], [1350, 1350, 1350, 1254, 1266]], 29791, 6220800000000⟩, 4, 209865080540705589, 209865339420261996⟩,
  ⟨⟨3600, [[456, 456, 546, 456, 516], [567, 474, 570, 480, 600], [567, 660, 570, 660, 600], [660, 660, 660, 660, 600], [1350, 1350, 1254, 1344, 1284]], 31, 41472000000⟩, 4, 33203267657028698, 33203304979149989⟩,
  ⟨⟨3600, [[456, 546, 456, 456, 516], [567, 570, 570, 480, 600], [567, 570, 570, 660, 600], [660, 660, 660, 660, 600], [1350, 1254, 1344, 1344, 1284]], 1, 1382400000⟩, 4, 31980833724760170, 31980859958569714⟩,
  ⟨⟨3600, [[540, 480, 480, 516, 516], [540, 480, 600, 600, 600], [660, 660, 660, 642, 624], [660, 660, 660, 642, 660], [1200, 1320, 1200, 1200, 1200]], 1, 864000000⟩, 4, 47034512674287332, 47034519630485743⟩,
  ⟨⟨3600, [[540, 480, 558, 516, 516], [540, 480, 558, 600, 600], [660, 660, 621, 642, 624], [660, 660, 621, 642, 660], [1200, 1320, 1242, 1200, 1200]], 91, 51840000000⟩, 4, 71469479070099121, 71469497490599248⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD5Chunk0002_checked :
    w150MassD5Chunk0002.all (MassRow.check 5) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD5Chunk0003 : List MassRow := [
  ⟨⟨3600, [[540, 480, 558, 558, 516], [540, 480, 558, 558, 600], [660, 660, 621, 582, 624], [660, 660, 621, 660, 660], [1200, 1320, 1242, 1242, 1200]], 1183, 311040000000⟩, 4, 155758897903999568, 155758964816449630⟩,
  ⟨⟨3600, [[540, 558, 558, 516, 516], [540, 558, 558, 600, 600], [660, 642, 621, 642, 624], [660, 642, 621, 642, 660], [1200, 1200, 1242, 1200, 1200]], 49, 172800000000⟩, 3, 11236218421876056, 11236219096663380⟩,
  ⟨⟨3600, [[540, 558, 558, 558, 516], [540, 558, 558, 558, 600], [660, 642, 621, 582, 624], [660, 642, 621, 660, 660], [1200, 1200, 1242, 1242, 1200]], 637, 1036800000000⟩, 3, 24488249310848937, 24488256148282579⟩,
  ⟨⟨3600, [[540, 558, 558, 558, 516], [540, 558, 558, 558, 600], [660, 642, 624, 582, 624], [660, 642, 660, 660, 660], [1200, 1200, 1200, 1242, 1200]], 49, 172800000000⟩, 3, 11234262614554475, 11234264811662225⟩,
  ⟨⟨3600, [[456, 480, 480, 516, 516], [624, 480, 600, 600, 600], [660, 660, 660, 642, 624], [660, 660, 660, 642, 660], [1200, 1320, 1200, 1200, 1200]], 1, 2160000000⟩, 4, 18897272633871635, 18897283722272180⟩,
  ⟨⟨3600, [[456, 480, 558, 516, 516], [624, 480, 558, 600, 600], [660, 660, 621, 642, 624], [660, 660, 621, 642, 660], [1200, 1320, 1242, 1200, 1200]], 91, 129600000000⟩, 4, 28679900002986020, 28679941972495652⟩,
  ⟨⟨3600, [[456, 480, 558, 558, 516], [624, 480, 558, 558, 600], [660, 660, 621, 582, 624], [660, 660, 621, 660, 660], [1200, 1320, 1242, 1242, 1200]], 1183, 777600000000⟩, 5, 62453951681734955, 62453956840832997⟩,
  ⟨⟨3600, [[456, 456, 480, 558, 558], [624, 480, 480, 558, 558], [660, 660, 660, 621, 582], [660, 660, 660, 621, 660], [1200, 1344, 1320, 1242, 1242]], 169, 64800000000⟩, 5, 110707134373523963, 110707144123937276⟩,
  ⟨⟨3600, [[456, 456, 546, 558, 558], [624, 480, 570, 558, 558], [660, 660, 570, 621, 582], [660, 660, 660, 621, 660], [1200, 1344, 1254, 1242, 1242]], 13, 4320000000⟩, 5, 125217844715709261, 125217857858871523⟩,
  ⟨⟨3600, [[456, 456, 546, 516, 558], [624, 480, 570, 600, 558], [660, 660, 570, 600, 621], [660, 660, 660, 600, 621], [1200, 1344, 1254, 1284, 1242]], 7, 576000000⟩, 5, 509528940417451378, 509529004669673871⟩,
  ⟨⟨3600, [[456, 474, 558, 516, 516], [624, 642, 558, 600, 600], [660, 642, 621, 642, 624], [660, 642, 621, 642, 660], [1200, 1200, 1242, 1200, 1200]], 49, 172800000000⟩, 4, 11323381764547837, 11323382639078216⟩,
  ⟨⟨3600, [[456, 474, 558, 558, 516], [624, 642, 558, 558, 600], [660, 642, 621, 582, 624], [660, 642, 621, 660, 660], [1200, 1200, 1242, 1242, 1200]], 637, 1036800000000⟩, 4, 24639816492118733, 24639819960609848⟩,
  ⟨⟨3600, [[456, 474, 492, 558, 516], [624, 642, 624, 558, 600], [660, 642, 624, 582, 624], [660, 642, 660, 660, 660], [1200, 1200, 1200, 1242, 1200]], 7, 43200000000⟩, 4, 6485108831290724, 6485109565353167⟩,
  ⟨⟨3600, [[456, 474, 492, 546, 558], [624, 642, 624, 570, 558], [660, 642, 624, 570, 582], [660, 642, 660, 660, 660], [1200, 1200, 1200, 1254, 1242]], 1, 4800000000⟩, 4, 8394391830458500, 8394393114264125⟩,
  ⟨⟨3600, [[456, 474, 546, 558, 558], [624, 642, 570, 558, 558], [660, 642, 570, 621, 582], [660, 642, 660, 621, 660], [1200, 1200, 1254, 1242, 1242]], 91, 172800000000⟩, 4, 21273313282361801, 21273317311416865⟩,
  ⟨⟨3600, [[456, 474, 546, 516, 558], [624, 642, 570, 600, 558], [660, 642, 570, 600, 621], [660, 642, 660, 600, 621], [1200, 1200, 1254, 1284, 1242]], 49, 23040000000⟩, 4, 86612322655227858, 86612346883434653⟩,
  ⟨⟨3600, [[465, 480, 558, 558, 546], [465, 480, 558, 558, 570], [660, 660, 621, 582, 570], [660, 660, 621, 660, 660], [1350, 1320, 1242, 1242, 1254]], 169, 622080000000⟩, 4, 11601498291394453, 11601503772626034⟩,
  ⟨⟨3600, [[465, 480, 558, 546, 516], [465, 480, 558, 570, 600], [660, 660, 621, 570, 600], [660, 660, 621, 660, 600], [1350, 1320, 1242, 1254, 1284]], 91, 82944000000⟩, 4, 47168725790423156, 47168811664065512⟩,
  ⟨⟨3600, [[465, 480, 456, 546, 516], [465, 480, 480, 570, 600], [660, 660, 660, 570, 600], [660, 660, 660, 660, 600], [1350, 1320, 1344, 1254, 1284]], 1, 2073600000⟩, 4, 21366075521786105, 21366110394591212⟩,
  ⟨⟨3600, [[465, 558, 558, 558, 546], [465, 558, 558, 558, 570], [660, 567, 621, 582, 570], [660, 567, 621, 660, 660], [1350, 1350, 1242, 1242, 1254]], 403, 172800000000⟩, 4, 99195841836164453, 99195950854772754⟩,
  ⟨⟨3600, [[465, 558, 558, 546, 516], [465, 558, 558, 570, 600], [660, 567, 621, 570, 600], [660, 567, 621, 660, 600], [1350, 1350, 1242, 1254, 1284]], 217, 23040000000⟩, 5, 403436948098201540, 403436991244962255⟩,
  ⟨⟨3600, [[465, 558, 558, 558, 546], [465, 558, 558, 558, 570], [660, 567, 558, 582, 570], [660, 567, 660, 660, 660], [1350, 1350, 1266, 1242, 1254]], 961, 777600000000⟩, 4, 52841887305600957, 52841956685669644⟩,
  ⟨⟨3600, [[465, 558, 558, 546, 516], [465, 558, 558, 570, 600], [660, 567, 558, 570, 600], [660, 567, 660, 660, 600], [1350, 1350, 1266, 1254, 1284]], 31, 103680000000⟩, 5, 12871236389199805, 12871237895602808⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD5Chunk0003_checked :
    w150MassD5Chunk0003.all (MassRow.check 5) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD5Chunk0004 : List MassRow := [
  ⟨⟨3600, [[465, 558, 558, 549, 516], [465, 558, 558, 567, 600], [660, 567, 558, 567, 600], [660, 567, 660, 567, 600], [1350, 1350, 1266, 1350, 1284]], 5797, 4147200000000⟩, 5, 61164268168307273, 61164274834461757⟩,
  ⟨⟨3600, [[465, 558, 558, 549, 558], [465, 558, 558, 567, 558], [660, 567, 558, 567, 558], [660, 567, 660, 567, 576], [1350, 1350, 1266, 1350, 1350]], 217, 691200000000⟩, 4, 13900853240641982, 13900867766938393⟩,
  ⟨⟨3600, [[465, 456, 456, 546, 516], [465, 474, 480, 570, 600], [660, 660, 660, 570, 600], [660, 660, 660, 660, 600], [1350, 1350, 1344, 1254, 1284]], 1, 13824000000⟩, 4, 3229773826115483, 3229779057036250⟩,
  ⟨⟨3600, [[465, 456, 558, 546, 516], [465, 474, 558, 570, 600], [660, 660, 558, 570, 600], [660, 660, 660, 660, 600], [1350, 1350, 1266, 1254, 1284]], 31, 103680000000⟩, 5, 13010305198420198, 13010306460777409⟩,
  ⟨⟨3600, [[465, 456, 558, 549, 516], [465, 474, 558, 567, 600], [660, 660, 558, 567, 600], [660, 660, 660, 567, 600], [1350, 1350, 1266, 1350, 1284]], 5797, 4147200000000⟩, 5, 61774673161885478, 61774681713033713⟩,
  ⟨⟨3600, [[465, 456, 558, 549, 558], [465, 474, 558, 567, 558], [660, 660, 558, 567, 558], [660, 660, 660, 567, 576], [1350, 1350, 1266, 1350, 1350]], 217, 691200000000⟩, 4, 14029563935900637, 14029583653747509⟩,
  ⟨⟨3600, [[465, 456, 558, 558, 474], [465, 474, 558, 558, 474], [660, 660, 558, 558, 642], [660, 660, 660, 576, 660], [1350, 1350, 1266, 1350, 1350]], 49, 172800000000⟩, 4, 12816664195848144, 12816676358956266⟩,
  ⟨⟨3600, [[580, 600, 570, 540, 570], [580, 600, 570, 600, 570], [580, 600, 570, 600, 600], [660, 600, 660, 660, 660], [1200, 1200, 1230, 1200, 1200]], 1, 3732480000⟩, 3, 10521284280472378, 10521284918247217⟩,
  ⟨⟨3600, [[558, 600, 570, 540, 570], [558, 600, 570, 600, 570], [642, 600, 570, 600, 600], [642, 600, 660, 660, 660], [1200, 1200, 1230, 1200, 1200]], 7, 12441600000⟩, 3, 22098316163710780, 22098322906530248⟩,
  ⟨⟨3600, [[558, 558, 600, 570, 540], [558, 558, 600, 570, 600], [642, 582, 600, 570, 600], [642, 660, 600, 660, 660], [1200, 1242, 1200, 1230, 1200]], 7, 15552000000⟩, 3, 17811804728571022, 17811810581384193⟩,
  ⟨⟨3600, [[558, 558, 558, 516, 600], [558, 558, 558, 600, 600], [642, 582, 621, 642, 600], [642, 660, 621, 642, 600], [1200, 1242, 1242, 1200, 1200]], 4459, 3110400000000⟩, 3, 56863814352063962, 56863856361022805⟩,
  ⟨⟨3600, [[558, 558, 516, 600, 540], [558, 558, 600, 600, 600], [642, 582, 642, 600, 600], [642, 660, 642, 600, 660], [1200, 1242, 1200, 1200, 1200]], 343, 311040000000⟩, 3, 43457475413311594, 43457507727895319⟩,
  ⟨⟨3600, [[558, 558, 516, 516, 540], [558, 558, 600, 600, 600], [642, 582, 642, 624, 600], [642, 660, 642, 660, 660], [1200, 1242, 1200, 1200, 1200]], 49, 259200000000⟩, 3, 7481351084306393, 7481351372330227⟩,
  ⟨⟨3600, [[558, 558, 570, 540, 570], [558, 558, 570, 600, 570], [642, 624, 570, 600, 600], [642, 660, 660, 660, 660], [1200, 1200, 1230, 1200, 1200]], 1, 10368000000⟩, 3, 3799482061539368, 3799482239243866⟩,
  ⟨⟨3600, [[558, 558, 558, 570, 540], [558, 558, 558, 570, 600], [642, 624, 582, 570, 600], [642, 660, 660, 660, 660], [1200, 1200, 1242, 1230, 1200]], 7, 51840000000⟩, 3, 5359663691001819, 5359663966077667⟩,
  ⟨⟨3600, [[558, 558, 558, 516, 540], [558, 558, 558, 600, 600], [642, 624, 582, 624, 600], [642, 660, 660, 660, 660], [1200, 1200, 1242, 1200, 1200]], 49, 259200000000⟩, 3, 7476076661093797, 7476076949117631⟩,
  ⟨⟨3600, [[474, 600, 570, 558, 516], [642, 600, 570, 558, 600], [642, 600, 570, 582, 624], [642, 600, 660, 660, 660], [1200, 1200, 1230, 1242, 1200]], 49, 77760000000⟩, 4, 25008104215322122, 25008115379787673⟩,
  ⟨⟨3600, [[474, 600, 570, 540, 516], [642, 600, 570, 600, 600], [642, 600, 570, 600, 624], [642, 600, 660, 660, 660], [1200, 1200, 1230, 1200, 1200]], 7, 15552000000⟩, 4, 17746545835152615, 17746552080183818⟩,
  ⟨⟨3600, [[474, 600, 558, 516, 516], [642, 600, 558, 600, 600], [642, 600, 582, 642, 624], [642, 600, 660, 642, 660], [1200, 1200, 1242, 1200, 1200]], 343, 518400000000⟩, 4, 26177062876991973, 26177072879604173⟩,
  ⟨⟨3600, [[474, 600, 558, 558, 516], [642, 600, 558, 558, 600], [642, 600, 582, 621, 642], [642, 600, 660, 621, 642], [1200, 1200, 1242, 1242, 1200]], 4459, 3110400000000⟩, 4, 56990322284015208, 56990343956341639⟩,
  ⟨⟨3600, [[474, 546, 600, 570, 558], [642, 570, 600, 570, 558], [642, 570, 600, 570, 582], [642, 660, 600, 660, 660], [1200, 1254, 1200, 1230, 1242]], 7, 12960000000⟩, 4, 21615669654279607, 21615679654905711⟩,
  ⟨⟨3600, [[474, 546, 600, 558, 558], [642, 570, 600, 558, 558], [642, 570, 600, 582, 621], [642, 660, 600, 660, 621], [1200, 1254, 1200, 1242, 1242]], 637, 518400000000⟩, 4, 49255714021034306, 49255736772458691⟩,
  ⟨⟨3600, [[474, 546, 516, 600, 558], [642, 570, 600, 600, 558], [642, 570, 600, 600, 621], [642, 660, 600, 600, 621], [1200, 1254, 1284, 1200, 1242]], 343, 69120000000⟩, 4, 200419083115656842, 200419186277216724⟩,
  ⟨⟨3600, [[474, 492, 570, 558, 516], [642, 624, 570, 558, 600], [642, 624, 570, 582, 624], [642, 660, 660, 660, 660], [1200, 1200, 1230, 1242, 1200]], 7, 64800000000⟩, 4, 4312565445462289, 4312565698155540⟩,
  ⟨⟨3600, [[474, 492, 570, 540, 516], [642, 624, 570, 600, 600], [642, 624, 570, 600, 624], [642, 660, 660, 660, 660], [1200, 1200, 1230, 1200, 1200]], 1, 12960000000⟩, 4, 3061456406514021, 3061456529633665⟩,
  ⟨⟨3600, [[474, 492, 546, 570, 558], [642, 624, 570, 570, 558], [642, 624, 570, 570, 582], [642, 660, 660, 660, 660], [1200, 1200, 1254, 1230, 1242]], 1, 7200000000⟩, 4, 5588140085457311, 5588140429991916⟩,
  ⟨⟨7200, [[1125, 1200, 1140, 1116, 1092], [1125, 1200, 1140, 1116, 1140], [1125, 1200, 1140, 1164, 1140], [1125, 1200, 1320, 1320, 1320], [2700, 2400, 2460, 2484, 2508]], 1, 2073600000⟩, 3, 19758166535656403, 19758196861105247⟩,
  ⟨⟨7200, [[1125, 1200, 1116, 1032, 1116], [1125, 1200, 1116, 1200, 1116], [1125, 1200, 1164, 1200, 1242], [1125, 1200, 1320, 1200, 1242], [2700, 2400, 2484, 2568, 2484]], 637, 165888000000⟩, 4, 158331125154988918, 158331138437935905⟩,
  ⟨⟨7200, [[1125, 1200, 1116, 1092, 1032], [1125, 1200, 1116, 1140, 1200], [1125, 1200, 1164, 1140, 1200], [1125, 1200, 1320, 1320, 1200], [2700, 2400, 2484, 2508, 2568]], 7, 4147200000⟩, 4, 69798082942252190, 69798087256739398⟩,
  ⟨⟨7200, [[1125, 1116, 1140, 1116, 1092], [1125, 1116, 1140, 1116, 1140], [1125, 1116, 1140, 1164, 1140], [1125, 1320, 1320, 1320, 1320], [2700, 2532, 2460, 2484, 2508]], 13, 77760000000⟩, 3, 6951056405528989, 6951058832124162⟩,
  ⟨⟨7200, [[1125, 1116, 1116, 1032, 1116], [1125, 1116, 1116, 1200, 1116], [1125, 1116, 1164, 1200, 1242], [1125, 1320, 1320, 1200, 1242], [2700, 2532, 2484, 2568, 2484]], 91, 1036800000000⟩, 3, 3670148720582884, 3670153965141334⟩,
  ⟨⟨7200, [[1125, 1116, 1116, 1092, 1032], [1125, 1116, 1116, 1140, 1200], [1125, 1116, 1164, 1140, 1200], [1125, 1320, 1320, 1320, 1200], [2700, 2532, 2484, 2508, 2568]], 1, 25920000000⟩, 3, 1618612919183751, 1618614508218519⟩,
  ⟨⟨7200, [[1125, 1116, 1098, 1032, 1116], [1125, 1116, 1134, 1200, 1116], [1125, 1116, 1134, 1200, 1242], [1125, 1320, 1134, 1200, 1242], [2700, 2532, 2700, 2568, 2484]], 1309, 2764800000000⟩, 3, 20176427467195558, 20176455757554111⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD5Chunk0004_checked :
    w150MassD5Chunk0004.all (MassRow.check 5) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD5Chunk0005 : List MassRow := [
  ⟨⟨7200, [[1125, 1116, 1098, 1116, 1116], [1125, 1116, 1134, 1116, 1116], [1125, 1116, 1134, 1134, 1242], [1125, 1320, 1134, 1134, 1242], [2700, 2532, 2700, 2700, 2484]], 17, 153600000000⟩, 3, 4773224401429372, 4773226785337709⟩,
  ⟨⟨7200, [[1125, 1116, 1098, 1116, 1116], [1125, 1116, 1134, 1116, 1116], [1125, 1116, 1134, 1134, 1116], [1125, 1320, 1134, 1134, 1152], [2700, 2532, 2700, 2700, 2700]], 7, 460800000000⟩, 3, 668888260066837, 668888367028931⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 558], [598, 592, 558, 456, 558], [598, 592, 558, 660, 558], [598, 592, 660, 660, 558], [1350, 1368, 1368, 1368, 1368]], 4913, 1555200000000⟩, 5, 146457089822954227, 146457115628072065⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 558], [598, 567, 558, 456, 558], [598, 567, 558, 660, 558], [598, 660, 660, 660, 558], [1350, 1350, 1368, 1368, 1368]], 8959, 3110400000000⟩, 5, 133302565600760619, 133302589128956295⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 558], [598, 567, 474, 456, 558], [598, 567, 660, 660, 558], [598, 660, 660, 660, 558], [1350, 1350, 1350, 1368, 1368]], 16337, 6220800000000⟩, 5, 121550369409035586, 121550390861213997⟩,
  ⟨⟨3600, [[456, 456, 456, 558, 549], [598, 567, 474, 558, 567], [598, 567, 660, 558, 567], [598, 660, 660, 558, 567], [1350, 1350, 1350, 1368, 1350]], 29791, 12441600000000⟩, 5, 109085027652425482, 109085035407789023⟩,
  ⟨⟨3600, [[530, 524, 456, 456, 558], [530, 524, 558, 456, 558], [530, 524, 558, 660, 558], [660, 660, 660, 660, 558], [1350, 1368, 1368, 1368, 1368]], 4913, 1555200000000⟩, 5, 146160021771926608, 146160038292729218⟩,
  ⟨⟨3600, [[530, 558, 456, 456, 558], [530, 558, 558, 456, 558], [530, 558, 558, 660, 558], [660, 576, 660, 660, 558], [1350, 1350, 1368, 1368, 1368]], 2023, 777600000000⟩, 5, 119319747751330437, 119319758512299722⟩,
  ⟨⟨3600, [[530, 558, 474, 456, 456], [530, 558, 474, 558, 456], [530, 558, 642, 558, 660], [660, 576, 660, 660, 660], [1350, 1350, 1350, 1368, 1368]], 833, 388800000000⟩, 4, 98944702001992194, 98944896175161760⟩,
  ⟨⟨3600, [[530, 558, 474, 456, 474], [530, 558, 474, 558, 558], [530, 558, 642, 558, 558], [660, 576, 660, 660, 660], [1350, 1350, 1350, 1368, 1350]], 343, 194400000000⟩, 4, 80764507139643694, 80764569206505774⟩,
  ⟨⟨3600, [[456, 558, 456, 456, 558], [567, 558, 558, 456, 558], [567, 558, 558, 660, 558], [660, 576, 660, 660, 558], [1350, 1350, 1368, 1368, 1368]], 289, 345600000000⟩, 4, 38459716976740342, 38459782086383671⟩,
  ⟨⟨3600, [[456, 558, 474, 456, 456], [567, 558, 474, 558, 456], [567, 558, 642, 558, 660], [660, 576, 660, 660, 660], [1350, 1350, 1350, 1368, 1368]], 119, 172800000000⟩, 4, 31916818086991953, 31916857561585131⟩,
  ⟨⟨3600, [[456, 558, 474, 456, 474], [567, 558, 474, 558, 558], [567, 558, 642, 558, 558], [660, 576, 660, 660, 660], [1350, 1350, 1350, 1368, 1350]], 49, 86400000000⟩, 4, 26049663522617573, 26049675828067173⟩,
  ⟨⟨3600, [[456, 456, 558, 456, 558], [567, 474, 558, 456, 558], [567, 660, 558, 660, 558], [660, 660, 576, 660, 558], [1350, 1350, 1350, 1368, 1368]], 527, 691200000000⟩, 4, 35069182127223726, 35069241491898526⟩,
  ⟨⟨3600, [[456, 456, 558, 474, 456], [567, 474, 558, 474, 456], [567, 660, 558, 642, 660], [660, 660, 576, 660, 660], [1350, 1350, 1350, 1350, 1368]], 217, 345600000000⟩, 4, 29151848858520278, 29151884850061117⟩,
  ⟨⟨3600, [[456, 456, 549, 558, 558], [567, 474, 567, 558, 558], [567, 660, 567, 558, 558], [660, 660, 567, 576, 558], [1350, 1350, 1350, 1350, 1368]], 961, 1382400000000⟩, 4, 31513087529114136, 31513116731291086⟩,
  ⟨⟨3600, [[465, 558, 558, 549, 558], [465, 558, 558, 567, 558], [660, 567, 558, 567, 558], [660, 567, 558, 567, 576], [1350, 1350, 1368, 1350, 1350]], 31, 460800000000⟩, 4, 3035306079261191, 3035308862312825⟩,
  ⟨⟨3600, [[465, 456, 558, 549, 558], [465, 474, 558, 567, 558], [660, 660, 558, 567, 558], [660, 660, 558, 567, 576], [1350, 1350, 1368, 1350, 1350]], 31, 460800000000⟩, 4, 3060656729611728, 3060660495430162⟩,
  ⟨⟨3600, [[465, 456, 456, 558, 474], [465, 474, 456, 558, 474], [660, 660, 660, 558, 642], [660, 660, 660, 576, 660], [1350, 1350, 1368, 1350, 1350]], 7, 115200000000⟩, 4, 2842014410897487, 2842017062136600⟩,
  ⟨⟨3600, [[465, 456, 456, 558, 558], [465, 474, 456, 558, 558], [660, 660, 660, 558, 558], [660, 660, 660, 558, 576], [1350, 1350, 1368, 1368, 1350]], 17, 230400000000⟩, 4, 3413131002611035, 3413135463470877⟩,
  ⟨⟨7200, [[1125, 1116, 1098, 1116, 1116], [1125, 1116, 1134, 1116, 1116], [1125, 1116, 1134, 1134, 1116], [1125, 1116, 1134, 1134, 1152], [2700, 2736, 2700, 2700, 2700]], 1, 307200000000⟩, 2, 146195570542848, 146195571575053⟩,
  ⟨⟨3600, [[558, 524, 456, 507, 524], [558, 524, 558, 507, 524], [558, 524, 558, 558, 524], [558, 524, 558, 558, 592], [1368, 1504, 1470, 1470, 1436]], 83521, 27993600000000⟩, 4, 149413622977631509, 149413642792239415⟩,
  ⟨⟨3600, [[456, 524, 456, 507, 524], [456, 524, 558, 507, 524], [456, 524, 558, 558, 524], [660, 524, 558, 558, 592], [1572, 1504, 1470, 1470, 1436]], 83521, 13996800000000⟩, 5, 315746869243988643, 315746909355607583⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD5Chunk0005_checked :
    w150MassD5Chunk0005.all (MassRow.check 5) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150MassD5Chunk0006 : List MassRow := [
  ⟨⟨3600, [[456, 524, 456, 456, 507], [456, 524, 456, 558, 507], [558, 524, 456, 558, 558], [558, 524, 660, 558, 558], [1572, 1504, 1572, 1470, 1470]], 83521, 9331200000000⟩, 5, 490903866505309431, 490903918674424915⟩,
  ⟨⟨3600, [[558, 456, 456, 507, 524], [558, 456, 558, 507, 524], [558, 660, 558, 558, 524], [558, 660, 558, 558, 592], [1368, 1368, 1470, 1470, 1436]], 83521, 9331200000000⟩, 5, 437769685288173602, 437769744136282431⟩,
  ⟨⟨3600, [[456, 456, 456, 507, 524], [456, 456, 558, 507, 524], [456, 660, 558, 558, 524], [660, 660, 558, 558, 592], [1572, 1368, 1470, 1470, 1436]], 83521, 4665600000000⟩, 5, 926392617764303129, 926395418255727399⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 507], [456, 456, 456, 558, 507], [558, 660, 456, 558, 558], [558, 660, 660, 558, 558], [1572, 1368, 1572, 1470, 1470]], 83521, 3110400000000⟩, 5, 1442013273609593546, 1442017005824584100⟩,
  ⟨⟨3600, [[456, 456, 524, 456, 456], [524, 456, 524, 456, 558], [524, 558, 524, 456, 558], [524, 558, 524, 660, 558], [1572, 1572, 1504, 1572, 1470]], 83521, 6998400000000⟩, 5, 671903619910151493, 671903689468972137⟩,
  ⟨⟨3600, [[558, 456, 456, 456, 524], [558, 558, 456, 558, 524], [558, 558, 660, 558, 524], [558, 660, 660, 558, 592], [1368, 1368, 1368, 1470, 1436]], 83521, 4665600000000⟩, 5, 859566262626473563, 859566380322691220⟩,
  ⟨⟨3600, [[456, 456, 456, 456, 524], [456, 558, 456, 558, 524], [456, 558, 660, 558, 524], [660, 660, 660, 558, 592], [1572, 1368, 1368, 1470, 1436]], 83521, 2332800000000⟩, 5, 1820538331360850204, 1820543932343698743⟩,
  ⟨⟨3600, [[456, 456, 558, 456, 456], [592, 456, 558, 558, 558], [592, 660, 558, 558, 558], [592, 660, 558, 660, 558], [1368, 1368, 1368, 1368, 1470]], 83521, 4665600000000⟩, 5, 850182255542715543, 850182397717341364⟩,
  ⟨⟨3600, [[507, 456, 456, 456, 524], [507, 456, 524, 456, 524], [507, 558, 524, 456, 524], [507, 558, 524, 660, 524], [1572, 1572, 1572, 1572, 1504]], 83521, 13996800000000⟩, 5, 343904130387357319, 343904167984587207⟩,
  ⟨⟨3600, [[558, 524, 456, 456, 524], [558, 524, 456, 558, 524], [558, 524, 660, 558, 524], [558, 660, 660, 660, 592], [1368, 1368, 1368, 1368, 1436]], 83521, 6998400000000⟩, 5, 560997425456109758, 560997496076337160⟩,
  ⟨⟨3600, [[456, 524, 456, 456, 524], [456, 524, 456, 558, 524], [456, 524, 660, 558, 524], [660, 660, 660, 660, 592], [1572, 1368, 1368, 1368, 1436]], 83521, 3499200000000⟩, 5, 1188925903572781677, 1188928716313928465⟩,
  ⟨⟨14400, [[1824, 1824, 1824, 1824, 1971], [1824, 1824, 1824, 2020, 1971], [1824, 1824, 2118, 2020, 1971], [2640, 2412, 2118, 2020, 1971], [6288, 6516, 6516, 6516, 6516]], 2235331, 1194393600000000⟩, 4, 117406621701455012, 117406831471339872⟩,
  ⟨⟨14400, [[1824, 1824, 1824, 1824, 1971], [1824, 1824, 1824, 2020, 1971], [1824, 2232, 2118, 2020, 1971], [2640, 2232, 2118, 2020, 1971], [6288, 6288, 6516, 6516, 6516]], 775523, 298598400000000⟩, 5, 160087658438001655, 160087678478490995⟩,
  ⟨⟨14400, [[1824, 1824, 1824, 1824, 1971], [1824, 1824, 2096, 2020, 1971], [1824, 2232, 2096, 2020, 1971], [2640, 2232, 2096, 2020, 1971], [6288, 6288, 6288, 6516, 6516]], 269059, 74649600000000⟩, 5, 218431400343174546, 218431434198685610⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150MassD5Chunk0006_checked :
    w150MassD5Chunk0006.all (MassRow.check 5) = true := by decide +kernel

end Goldbach.DS7.Finite
